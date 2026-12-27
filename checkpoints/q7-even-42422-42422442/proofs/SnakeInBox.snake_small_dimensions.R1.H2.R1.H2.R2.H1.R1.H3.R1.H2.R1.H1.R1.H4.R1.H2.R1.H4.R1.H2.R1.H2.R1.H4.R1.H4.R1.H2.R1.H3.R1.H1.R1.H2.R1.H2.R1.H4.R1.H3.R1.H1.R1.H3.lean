import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s24964 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864785690750451742) (lf 57349) (lf 57349)) (node (lf 61026184060971) (lf 9371864833728054919240) (lf 61026184060971) (lf 61026184060971)) (node (lf 12544182333624451366932) (lf 11811651632) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3424553)) (node (node (lf 2885804043) (lf 774711497971826728) (lf 2885804043) (lf 2885804043)) (node (lf 105015642742935) (lf 14966423564) (lf 105015642742935) (lf 105015642742935)) (lf 1827023) (lf 3252619)) (node (node (lf 2080563219) (lf 7822338316140471222316) (lf 2080563219) (lf 2080563219)) (node (lf 7822338331541218279556) (lf 1728572) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1925291) (lf 864791194952532022)) (node (node (lf 26940786663461) (lf 7600923349557583544374) (lf 26940786663461) (lf 26940786663461)) (node (lf 1695823) (lf 96766553096206) (lf 1695823) (lf 1695823)) (lf 17114783987) (lf 918817891967942680))) (node (node (node (lf 7158066364012550996100) (lf 131948911902750) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 91277957943850287122137102) (lf 7822347340931912024140) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1728711) (lf 15973417070) (lf 1728711) (lf 1728711)) (lf 3473729)) (node (node (lf 13758472325) (lf 1144006672784932904) (lf 13758472325) (lf 13758472325)) (node (lf 9150449853405433495704) (lf 950349691261059092) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 1990891) (lf 3539327)) (node (node (lf 10268893333) (lf 9372026947921477763116) (lf 10268893333) (lf 10268893333)) (node (lf 99135754527527676485877828) (lf 6493992579054663139336) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 62129856700463) (lf 1117002669690388552)) (node (node (lf 128105521160359) (lf 9371864823832450269238) (lf 128105521160359) (lf 128105521160359)) (node (lf 8191291231262545068174) (lf 90169885884436) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 2089087) (lf 7527136356769936703512))) (node (node (node (lf 13221798021) (lf 1008911876090232862) (lf 13221798021) (lf 13221798021)) (node (lf 132503030833321) (lf 9150539936938691559502) (lf 132503030833321) (lf 132503030833321)) (lf 6510288921) (lf 3408207)) (node (node (lf 3288457229) (lf 9372062974519473537064) (lf 3288457229) (lf 3288457229)) (node (lf 69823216672815) (lf 14161313828) (lf 69823216672815) (lf 69823216672815)) (lf 16577847527) (lf 94568939094046)) (node (node (lf 10551960982613777367054) (lf 1080969471201902638) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 7969930299079227113608) (lf 78074720927756) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 62129856913489) (lf 756688302966554648)) (node (node (lf 8560118009301034107016) (lf 7527172407557188288576) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 62128917192781) (lf 765702100633337892) (lf 62128917192781) (lf 62128917192781)) (lf 3178761) (lf 8265060162915189489688))) (node (node (node (lf 4899151881) (lf 1144026463994478622) (lf 4899151881) (lf 4899151881)) (node (lf 4093943829) (lf 1004392885984198664) (lf 4093943829) (lf 4093943829)) (lf 680011) (lf 3514795)) (node (node (lf 12013723795) (lf 8855256905078282829868) (lf 12013723795) (lf 12013723795)) (node (lf 12953526449) (lf 116010288382000) (lf 12953526449) (lf 12953526449)) (lf 136904835915977) (lf 864785697394393132)) (node (node (lf 94569275629730) (lf 1008919572671741998) (lf 94569275629730) (lf 94569275629730)) (node (lf 44535388872717) (lf 96766418878476) (lf 44535388872717) (lf 44535388872717)) (lf 1085498367650955440) (lf 8264898033328603856920)) (node (node (lf 33538393350181) (lf 9150512907644345892928) (lf 33538393350181) (lf 33538393350181)) (node (lf 132506252353737) (lf 828759099599880230) (lf 132506252353737) (lf 132506252353737)) (lf 3522841) (lf 9150666008041444212760)))) (node (node (node (node (lf 1106053) (lf 954857684640038942) (lf 1106053) (lf 1106053)) (node (lf 34637904994319) (lf 9150512912042392404040) (lf 34637904994319) (lf 34637904994319)) (node (lf 729159) (lf 114361021104176) (lf 729159) (lf 729159)) (lf 3326251)) (node (node (lf 11476787339) (lf 7600833269868454576168) (lf 11476787339) (lf 11476787339)) (node (lf 9076626847213796245654) (lf 1004399483456716814) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 12986944728738600517712) (lf 3449251)) (node (node (lf 10268893319) (lf 7822347323339725979692) (lf 10268893319) (lf 10268893319)) (node (lf 5302198343) (lf 14161674320) (lf 5302198343) (lf 5302198343)) (lf 1974507) (lf 1080963977066709046)) (node (node (lf 57727649128487) (lf 9150449851752004452406) (lf 57727649128487) (lf 57727649128487)) (node (lf 100949364644900102929465358) (lf 936826793187835918) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16577781943) (lf 1080947480969199640))) (node (node (node (lf 2483134469) (lf 900819985864507422) (lf 2483134469) (lf 2483134469)) (node (lf 3288719401) (lf 9371873843126332932172) (lf 3288719401) (lf 3288719401)) (node (lf 2023647) (lf 15570108476) (lf 2023647) (lf 2023647)) (lf 3178821)) (node (node (lf 2080497675) (lf 8855301938875533361192) (lf 2080497675) (lf 2080497675)) (node (lf 1556658) (lf 14966489108) (lf 1556658) (lf 1556658)) (lf 1089999768120737954) (lf 878296495538143256)) (node (node (lf 12416393365) (lf 918834384642424878) (lf 12416393365) (lf 12416393365)) (node (lf 114912455614661) (lf 8560036922513145774088) (lf 114912455614661) (lf 114912455614661)) (lf 140203907735787) (lf 1008918477656555596)) (node (node (lf 128104984289445) (lf 9150512902146787754038) (lf 128104984289445) (lf 128104984289445)) (node (lf 44535523156041) (lf 7674647256766074994708) (lf 44535523156041) (lf 44535523156041)) (lf 14093884494345342271550) (lf 8855301930079440338968))) (node (node (node (lf 9597689991) (lf 918844280247222302) (lf 9597689991) (lf 9597689991)) (node (lf 131953275011240) (lf 9150666037728258162766) (lf 131953275011240) (lf 131953275011240)) (lf 15101272277) (lf 3539279)) (node (node (lf 5436219407) (lf 918828887084220460) (lf 5436219407) (lf 5436219407)) (node (lf 17114341567) (lf 1044957720237375526) (lf 17114341567) (lf 17114341567)) (lf 15503777959) (lf 107214597963806)) (node (node (lf 1843393) (lf 954873077803057198) (lf 1843393) (lf 1843393)) (node (lf 8560262142083443753096) (lf 6493992581253686394892) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1657386792662138960) (lf 864774695634059288)) (node (node (lf 10994736873683535806474) (lf 8855337980866691924032) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 6510223433) (lf 8560081973902582349860) (lf 6510223433) (lf 6510223433)) (lf 3326221) (lf 7822347312344609701912))) (node (node (node (lf 110512261111943) (lf 1117005965339246622) (lf 110512261111943) (lf 110512261111943)) (node (lf 11437512784544503578646) (lf 1071972718918615048) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1007643) (lf 3211625)) (node (node (lf 5704458261) (lf 7600923344060025405484) (lf 5704458261) (lf 5704458261)) (node (lf 1630403) (lf 950373882396278832) (lf 1630403) (lf 1630403)) (lf 136905372803241) (lf 1008900880973791267)) (node (node (lf 88859811120685952419553314) (lf 1008922871206674478) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12249052440094493458444) (lf 7674728317161321299980) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 1990869) (lf 7084324427007554584600)) (node (node (lf 97318390292621) (lf 9150539929242110165056) (lf 97318390292621) (lf 97318390292621)) (node (lf 1080987069898670284) (lf 11140562982) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 3473695) (lf 92362064068638)))) (node (node (node (node (lf 1597573) (lf 1144008871808172062) (lf 1597573) (lf 1597573)) (node (lf 61026049810471) (lf 9150539933640156676168) (lf 61026049810471) (lf 61026049810471)) (node (lf 974919) (lf 936846584397135922) (lf 974919) (lf 974919)) (lf 3359031)) (node (node (lf 1155085) (lf 9150359772062875484200) (lf 1155085) (lf 1155085)) (node (lf 101717107875993) (lf 116008006680590) (lf 101717107875993) (lf 101717107875993)) (lf 15101272273) (lf 3187075)) (node (node (lf 819738705199775878) (lf 8265096202707324796972) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 15503843527) (lf 15973638254) (lf 15503843527) (lf 15503843527)) (lf 1974445) (lf 927848738507571264)) (node (node (lf 57727112224777) (lf 8855337975369133785142) (lf 57727112224777) (lf 57727112224777)) (node (lf 131405666967755) (lf 104463134605326) (lf 131405666967755) (lf 131405666967755)) (lf 206716307161192) (lf 7379517368183718068248))) (node (node (node (lf 10000343173) (lf 1008906378532012062) (lf 10000343173) (lf 10000343173)) (node (lf 3288703017) (lf 9371900864724097204300) (lf 3288703017) (lf 3288703017)) (node (lf 2023575) (lf 127556503011396) (lf 2023575) (lf 2023575)) (lf 3342661)) (node (node (lf 5301985295) (lf 8855337967672552390696) (lf 5301985295) (lf 5301985295)) (node (lf 1564735) (lf 1004399484933111844) (lf 1564735) (lf 1564735)) (lf 1892455) (lf 900809545872900120)) (node (node (lf 14563877001) (lf 1080963973643681838) (lf 14563877001) (lf 14563877001)) (node (lf 128107132035269) (lf 96766150443016) (lf 128107132035269) (lf 128107132035269)) (lf 140203907735759) (lf 1117005970372755534)) (node (node (lf 101716705222793) (lf 9150539923744552026166) (lf 101716705222793) (lf 101716705222793)) (node (lf 53331750412361) (lf 936830091722719252) (lf 53331750412361) (lf 53331750412361)) (lf 140204243140798) (lf 7600959361861928157208))) (node (node (node (lf 10134610055) (lf 1080973869248479262) (lf 10134610055) (lf 10134610055)) (node (lf 1466419) (lf 9371954912317672259668) (lf 1466419) (lf 1466419)) (lf 15101272265) (lf 3539285)) (node (node (lf 5436219401) (lf 1080958476085477420) (lf 5436219401) (lf 5436219401)) (node (lf 1581121) (lf 122606955495466) (lf 1581121) (lf 1581121)) (lf 66528037642313) (lf 113262784528414)) (node (node (lf 352291) (lf 1144024264971190318) (lf 352291) (lf 352291)) (node (lf 13893214411) (lf 7674593209172499939340) (lf 13893214411) (lf 13893214411)) (lf 16175194345) (lf 954846689523646488)) (node (node (lf 1053936882281627786) (lf 7822338327135587500096) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 123709085573325) (lf 97867541135396) (lf 123709085573325) (lf 123709085573325)) (lf 3457297) (lf 9371873814539030609944))) (node (node (node (lf 756688309476966532) (lf 1117009263874179102) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 101717107957911) (lf 950349690724188172) (lf 101717107957911) (lf 101717107957911)) (lf 6510321749) (lf 3162479)) (node (node (lf 10268876933) (lf 9150449846254446313516) (lf 10268876933) (lf 10268876933)) (node (lf 46734143692805) (lf 116010422599730) (lf 46734143692805) (lf 46734143692805)) (lf 1117024664621465768) (lf 1080958479508570156)) (node (node (lf 127005875314855) (lf 1080987063388209198) (lf 127005875314855) (lf 127005875314855)) (node (lf 114912724082829) (lf 7674584203072756809742) (lf 114912724082829) (lf 114912724082829)) (lf 8523817079) (lf 7822194189957278826520)) (node (node (lf 11611234445) (lf 9371954901322555981888) (lf 11611234445) (lf 11611234445)) (node (lf 1745107) (lf 96768432144426) (lf 1745107) (lf 1745107)) (lf 3195173) (lf 927833887449874462)))) (node (node (node (node (lf 1204363) (lf 112155286683678) (lf 1204363) (lf 1204363)) (node (lf 61026049777679) (lf 9371954905720602493000) (lf 61026049777679) (lf 61026049777679)) (node (lf 1777875) (lf 12752191550) (lf 1777875) (lf 1777875)) (lf 3350935)) (node (node (lf 9887797121270128132100) (lf 927833887449923624) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 136901614182553) (lf 1004417075643023374) (lf 136901614182553) (lf 136901614182553)) (lf 1925351) (lf 3383707)) (node (node (lf 1261056275853262868) (lf 8855446056262632734764) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 57729796874309) (lf 6493893499862860808200) (lf 57729796874309) (lf 57729796874309)) (lf 1957999) (lf 1080971125838446656)) (node (node (lf 92919941079177) (lf 7822338321638029361206) (lf 92919941079177) (lf 92919941079177)) (node (lf 131405666967695) (lf 114358739402766) (lf 131405666967695) (lf 131405666967695)) (lf 136905775456441) (lf 8855256894083166552088))) (node (node (node (lf 11074117765) (lf 900825483422728222) (lf 11074117765) (lf 11074117765)) (node (lf 4362477609) (lf 9150666036628746534988) (lf 4362477609) (lf 4362477609)) (lf 8120901717) (lf 3375437)) (node (node (lf 113259295359110) (lf 9371873823335123632168) (lf 113259295359110) (lf 113259295359110)) (node (lf 35738356146207) (lf 122606552842276) (lf 35738356146207) (lf 35738356146207)) (lf 16040927463) (lf 1080971123154092056)) (node (node (lf 1212556) (lf 918839882200645678) (lf 1212556) (lf 1212556)) (node (lf 119311039013001) (lf 9127297032) (lf 119311039013001) (lf 119311039013001)) (lf 1080995317913796814) (lf 1080987066810892384)) (node (node (lf 8560118009301034123428) (lf 9371954895824997842998) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7583965263) (lf 828753601907441700) (lf 7583965263) (lf 7583965263)) (lf 3195139) (lf 9150485864056349065240))) (node (node (node (lf 13356032135) (lf 954875276826345502) (lf 13356032135) (lf 13356032135)) (node (lf 1089971177395601554) (lf 9150666047623862812768) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 16711884953) (lf 3408225)) (node (node (lf 1225023082331209736) (lf 7379517379178834346028) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 175926223011888) (lf 14966669354) (lf 175926223011888) (lf 175926223011888)) (lf 108807751488355205487820872) (lf 774711505823563816)) (node (node (lf 1466531) (lf 1080976068271767598) (lf 1466531) (lf 1466531)) (node (lf 13893197963) (lf 7674611223571009454092) (lf 13893197963) (lf 13893197963)) (lf 132507191877809) (lf 1143997876691779608)) (node (node (lf 26941055131661) (lf 9371864829330008408128) (lf 26941055131661) (lf 26941055131661)) (node (lf 132506252353743) (lf 936838887815741476) (lf 132506252353743) (lf 132506252353743)) (lf 3408153) (lf 9371900836136794882072))) (node (node (node (lf 900812294652502148) (lf 1144037459110920222) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 135802102669479) (lf 116007872462860) (lf 135802102669479) (lf 135802102669479)) (lf 778319) (lf 3457393)) (node (node (lf 954846693886673028) (lf 8265042159511796252716) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 117111747322053) (lf 1728696) (lf 117111747322053) (lf 117111747322053)) (lf 7449960491) (lf 107215269134382)) (node (node (lf 1035920284480454790) (lf 1144046255204073518) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912724033677) (lf 792711603769704462) (lf 114912724033677) (lf 114912724033677)) (lf 16712130803) (lf 9371720692151699734552)) (node (node (lf 11611185293) (lf 7600977402648716738632) (lf 11611185293) (lf 11611185293)) (node (lf 1744981) (lf 855785096081817648) (lf 1744981) (lf 1744981)) (lf 3162407) (lf 1116985074618007582))))) (node (node (node (node (node (lf 90117) (lf 900814488306286622) (lf 90117) (lf 90117)) (node (lf 34637904994343) (lf 7822347338732888768584) (lf 34637904994343) (lf 34637904994343)) (node (lf 14564368533) (lf 104465416306736) (lf 14564368533) (lf 14564368533)) (lf 3162411)) (node (node (lf 9597722763) (lf 6715389554328785485864) (lf 9597722763) (lf 9597722763)) (node (lf 7010591510958326464662) (lf 950349690858405902) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 2089183) (lf 3375481)) (node (node (lf 2080563207) (lf 8265060173910305767468) (lf 2080563207) (lf 2080563207)) (node (lf 918844288368394372) (lf 1826876) (lf 918844288368394372) (lf 918844288368394372)) (lf 16040943819) (lf 878307492667850806)) (node (node (lf 22542605918217) (lf 7822284278442500816950) (lf 22542605918217) (lf 22542605918217)) (node (lf 61028331806735) (lf 7674647253467540111374) (lf 61028331806735) (lf 61028331806735)) (lf 16577880247) (lf 927825091356901400))) (node (node (node (lf 872488965) (lf 136347495284766) (lf 872488965) (lf 872488965)) (node (lf 1450033) (lf 8265069198701746569292) (lf 1450033) (lf 1450033)) (node (lf 2023635) (lf 12751192124) (lf 2023635) (lf 2023635)) (lf 3506497)) (node (node (lf 13758734477) (lf 8264961092519480180776) (lf 13758734477) (lf 13758734477)) (node (lf 1116998273120665752) (lf 950357387842568212) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 1925315) (lf 89620398456856)) (node (node (lf 10268893321) (lf 9372062976718496792620) (lf 10268893321) (lf 10268893321)) (node (lf 99135164195684672269221896) (lf 8560027915313891016712) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 69826438094895) (lf 927853686511222860)) (node (node (lf 128104447402121) (lf 7822347328837284118582) (lf 128104447402121) (lf 128104447402121)) (node (lf 8781650092566125265038) (lf 6494019607249497178132) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 14093884496544902529118) (lf 7600923333064909127704))) (node (node (node (lf 7231862348606289805445) (lf 1080969471201902622) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 132504104607917) (lf 9371900865823608832078) (lf 132504104607917) (lf 132504104607917)) (lf 8120901705) (lf 3440975)) (node (node (lf 5435940877) (lf 819749693805674540) (lf 5435940877) (lf 5435940877)) (node (lf 69823216672799) (lf 14966620196) (lf 69823216672799) (lf 69823216672799)) (lf 16040911047) (lf 107213926793246)) (node (node (lf 86441664369572064459407374) (lf 1116998268757737518) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8560226109437932765320) (lf 6272559594774731063308) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 62129856913457) (lf 774702701744472088)) (node (node (lf 1400875) (lf 7600959383852160712768) (lf 1400875) (lf 1400875)) (node (lf 6510223437) (lf 93469494558756) (lf 6510223437) (lf 6510223437)) (lf 3178765) (lf 8855355973274968883224))) (node (node (node (lf 4899282953) (lf 954876376337989662) (lf 4899282953) (lf 4899282953)) (node (lf 169328817618964) (lf 1004393985495842824) (lf 169328817618964) (lf 169328817618964)) (lf 679963) (lf 3539297)) (node (node (lf 945853788350218387) (lf 9150404810258172526636) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 106115624272048) (lf 122607358148656) (lf 106115624272048) (lf 106115624272048)) (lf 136904835915945) (lf 878307491996762156)) (node (node (lf 92370051022980) (lf 1080977167783411758) (lf 92370051022980) (lf 92370051022980)) (node (lf 12249052440094493458500) (lf 101164465487884) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 2023667) (lf 9371702677753190219800)) (node (node (lf 26941055082509) (lf 9371873836529263165504) (lf 26941055082509) (lf 26941055082509)) (node (lf 8855446076609906966728) (lf 8560081975002093977638) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 3359007) (lf 9372026936926361485336)))) (node (node (node (node (lf 1138821) (lf 1008900880973791262) (lf 1138821) (lf 1138821)) (node (lf 61027123601455) (lf 9371873840927309676616) (lf 61027123601455) (lf 61027123601455)) (node (lf 974937) (lf 127555160834096) (lf 974937) (lf 974937)) (lf 3359023)) (node (node (lf 13624270987) (lf 7822194198753371848744) (lf 13624270987) (lf 13624270987)) (node (lf 9076653869361651826838) (lf 950357387439915022) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1585320401457348696) (lf 3473785)) (node (node (lf 12282175639) (lf 8265069181109560524844) (lf 12282175639) (lf 12282175639)) (node (lf 13893181639) (lf 14966980688) (lf 13893181639) (lf 13893181639)) (lf 1925325) (lf 1080971125167358006)) (node (node (lf 57727112241161) (lf 9371810780636921724982) (lf 57727112241161) (lf 57727112241161)) (node (lf 100949364644900102929432590) (lf 9529950222) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 9372063017957968363702) (lf 1116976278525034520))) (node (node (node (lf 4630618117) (lf 918834384642424862) (lf 4630618117) (lf 4630618117)) (node (lf 4362477615) (lf 8265096220299510841420) (lf 4362477615) (lf 4362477615)) (node (lf 1826967) (lf 15972810812) (lf 1826967) (lf 1826967)) (lf 3195205)) (node (node (lf 2080497671) (lf 9150449844055423057960) (lf 2080497671) (lf 2080497671)) (node (lf 1556650) (lf 1004393987374891044) (lf 1556650) (lf 1556650)) (lf 7047258181) (lf 107212584632344)) (node (node (lf 14563877013) (lf 927841584031383598) (lf 14563877013) (lf 14563877013)) (node (lf 110514274869385) (lf 91268592222216) (lf 110514274869385) (lf 110514274869385)) (lf 132507192090831) (lf 954876383787122766)) (node (node (lf 101716168319113) (lf 9371873831031705026614) (lf 101716168319113) (lf 101716168319113)) (node (lf 53331750412365) (lf 97866467393556) (lf 53331750412365) (lf 53331750412365)) (lf 115457101795695841518534718) (lf 9150449835259330035736))) (node (node (node (lf 10134560903) (lf 927851479636181022) (lf 10134560903) (lf 10134560903)) (node (lf 131954281685164) (lf 9372026966613175435342) (lf 131954281685164) (lf 131954281685164)) (lf 14564368585) (lf 3375445)) (node (node (lf 3288440841) (lf 927836086473179180) (lf 3288440841) (lf 3288440841)) (node (lf 140200686117047) (lf 14161330214) (lf 140200686117047) (lf 140200686117047)) (lf 9076870068535266164902) (lf 105564055535646)) (node (node (lf 15033958552) (lf 1008916274136809518) (lf 15033958552) (lf 15033958552)) (node (lf 1663051) (lf 738667308729532428) (lf 1663051) (lf 1663051)) (lf 1657386792661942320) (lf 900803493189894168)) (node (node (lf 10994736874783047434250) (lf 9150485886046581620800) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7583965257) (lf 96768029491236) (lf 7583965257) (lf 7583965257)) (lf 3375377) (lf 8265069170114444247064))) (node (node (node (lf 92919001325701) (lf 1144027563506122782) (lf 92919001325701) (lf 92919001325701)) (node (lf 11437512784544503480342) (lf 14161084424) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 1827019) (lf 3228009)) (node (node (lf 10268876947) (lf 7822284272944942678060) (lf 10268876947) (lf 10268876947)) (node (lf 1663171) (lf 1044957720908464176) (lf 1663171) (lf 1663171)) (lf 132506789159081) (lf 1008900885470511148)) (node (node (lf 88859811084653856798556166) (lf 1080980466318344238) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12249052438445024641036) (lf 8560226075896518934540) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 2040021) (lf 7379472332187444281368)) (node (node (lf 11879686315) (lf 9371900858127027437632) (lf 11879686315) (lf 11879686315)) (node (lf 1080987069898670280) (lf 127554489745446) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 3490079) (lf 864783491727163422)))) (node (node (node (node (lf 1138823) (lf 100059182383134) (lf 1138823) (lf 1138823)) (node (lf 61027123585067) (lf 9371900862525073948744) (lf 61027123585067) (lf 61027123585067)) (node (lf 581655) (lf 11945869362) (lf 581655) (lf 581655)) (lf 3424567)) (node (node (lf 5167489035) (lf 9371720700947792756776) (lf 5167489035) (lf 5167489035)) (node (lf 136901614297257) (lf 950363984509779982) (lf 136901614297257) (lf 136901614297257)) (lf 123709958062288) (lf 3219847)) (node (node (lf 1253401) (lf 8855392013067104190508) (lf 1253401) (lf 1253401)) (node (lf 13893165191) (lf 15973736558) (lf 13893165191) (lf 13893165191)) (lf 16174915757) (lf 1008911880586788928)) (node (node (lf 57727649128457) (lf 9150485880549023481910) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912858300559) (lf 7674728318260832927758) (lf 114912858300559) (lf 114912858300559)) (lf 206716307161176) (lf 7527091320773662916632))) (node (node (node (lf 11074084997) (lf 1080963973643681822) (lf 11074084997) (lf 11074084997)) (node (lf 4362477613) (lf 8855446073854818779212) (lf 4362477613) (lf 4362477613)) (node (lf 9076798002143725928598) (lf 127557308317776) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3375433)) (node (node (lf 43433863667727) (lf 9371846801737359360040) (lf 43433863667727) (lf 43433863667727)) (node (lf 35738356211759) (lf 950357388916310052) (lf 35738356211759) (lf 35738356211759)) (lf 7449944167) (lf 900827138058944536)) (node (node (lf 7969822186296669536392) (lf 1116992771199516718) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 114912455598217) (lf 101164197052424) (lf 114912455598217) (lf 114912455598217)) (lf 140203773485263) (lf 1144027568137027662)) (node (node (lf 128105521225897) (lf 9371900852629469298742) (lf 128105521225897) (lf 128105521225897)) (node (lf 5436465225) (lf 9932603412) (lf 5436465225) (lf 5436465225)) (lf 140203706269886) (lf 7822320290746845429784))) (node (node (node (lf 11208351879) (lf 1117002666804314142) (lf 11208351879) (lf 11208351879)) (node (lf 12282388627) (lf 9150666041026793046100) (lf 12282388627) (lf 12282388627)) (lf 16711950553) (lf 3424599)) (node (node (lf 1225023080049508360) (lf 1116987273641312300) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 175926223028284) (lf 950373881993625642) (lf 175926223028284) (lf 175926223028284)) (lf 66528037642281) (lf 131952334995486)) (node (node (lf 1351843) (lf 927853678659469358) (lf 1351843) (lf 1351843)) (node (lf 15772262603) (lf 6494019602851450667020) (lf 15772262603) (lf 15772262603)) (lf 16175194321) (lf 1008889885857398808)) (node (node (lf 1417261) (lf 8265060184905422045248) (lf 1417261) (lf 1417261)) (node (lf 132505178595533) (lf 101166076100644) (lf 132505178595533) (lf 132505178595533)) (lf 3522833) (lf 8265096191712208519192))) (node (node (node (lf 900803497552822404) (lf 1144030862041055262) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 135802102669491) (lf 1004392886252634124) (lf 135802102669491) (lf 135802102669491)) (lf 6510321741) (lf 3342703)) (node (node (lf 14295441557) (lf 9371810775139363586092) (lf 14295441557) (lf 14295441557)) (node (lf 97926681079912863791333380) (lf 116011228921918) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1080992019110232232) (lf 1080971124496269356)) (node (node (lf 127005875298439) (lf 1117015860944044078) (lf 127005875298439) (lf 127005875298439)) (node (lf 112713566560397) (lf 7674593210272011567118) (lf 112713566560397) (lf 112713566560397)) (lf 8121147447) (lf 8264916047727113371672)) (node (node (lf 97318390243469) (lf 9150666030031676768320) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728707) (lf 12349423658) (lf 1728707) (lf 1728707)) (lf 3227941) (lf 954855485616750622)))) (node (node (node (node (lf 1335435) (lf 113254932529182) (lf 1335435) (lf 1335435)) (node (lf 61027123585039) (lf 9150666034429723279432) (lf 61027123585039) (lf 61027123585039)) (node (lf 1827033) (lf 13154844740) (lf 1827033) (lf 1827033)) (lf 3375425)) (node (node (lf 11610988683) (lf 1008898681950552104) (lf 11610988683) (lf 11610988683)) (node (lf 864792845495894168) (lf 1071972719321268238) (lf 864792845495894168) (lf 864792845495894168)) (lf 1990887) (lf 3441023)) (node (node (lf 10330573011789929414664) (lf 9150593961442522431532) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 44535120437257) (lf 7674485120582419595272) (lf 44535120437257) (lf 44535120437257)) (lf 62129856929839) (lf 1144019869408149568)) (node (node (lf 101716705222823) (lf 8265060179407863906358) (lf 101716705222823) (lf 101716705222823)) (node (lf 113813078204559) (lf 127552879132686) (lf 113813078204559) (lf 113813078204559)) (lf 16712016057) (lf 9150404799263056248856))) (node (node (node (lf 13221601413) (lf 918839882200645662) (lf 13221601413) (lf 13221601413)) (node (lf 7583703081) (lf 9372026965513663807564) (lf 7583703081) (lf 7583703081)) (lf 5973385241) (lf 3391821)) (node (node (lf 13825597578) (lf 8265096200508301541416) (lf 13825597578) (lf 13825597578)) (node (lf 69823350956079) (lf 950373881590972452) (lf 69823350956079) (lf 69823350956079)) (lf 16577798375) (lf 1116982327987077144)) (node (node (lf 10551960965571011592206) (lf 927847081589604398) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 128107132035209) (lf 114358336749576) (lf 128107132035209) (lf 128107132035209)) (lf 1144046262788374734) (lf 1080987068958376032)) (node (node (lf 8560081976655523119240) (lf 9150666024534118629430) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 53331750395977) (lf 8560036937906308562980) (lf 53331750395977) (lf 53331750395977)) (lf 3252619) (lf 9371846792941266337816))) (node (node (node (lf 7305658333200028598407) (lf 1008918473160097822) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4094058533) (lf 9372026976508780085344) (lf 4094058533) (lf 4094058533)) (lf 761931) (lf 3440993)) (node (node (lf 1204243) (lf 7600878308063751618604) (lf 1204243) (lf 1204243)) (node (lf 106115691389105) (lf 950357389721616432) (lf 106115691389105) (lf 106115691389105)) (lf 108807456308923179341512744) (lf 878296496611885096)) (node (node (lf 3020234789) (lf 1117004865827602478) (lf 3020234789) (lf 3020234789)) (node (lf 15772246155) (lf 93467883945996) (lf 15772246155) (lf 15772246155)) (lf 16175145169) (lf 6346436649659320827928)) (node (node (lf 33538124898341) (lf 7822347334334842257472) (lf 33538124898341) (lf 33538124898341)) (node (lf 123709085556937) (lf 11006345252) (lf 123709085556937) (lf 123709085556937)) (lf 3424537) (lf 8855446045267516456984))) (node (node (node (lf 1138699) (lf 1117024657037197342) (lf 1138699) (lf 1138699)) (node (lf 105015642841255) (lf 122604942229516) (lf 105015642841255) (lf 105015642841255)) (lf 1040479) (lf 3482023)) (node (node (lf 1237015) (lf 8855337969871575646252) (lf 1237015) (lf 1237015)) (node (lf 117111478853765) (lf 1827000) (lf 117111478853765) (lf 117111478853765)) (lf 7181262891) (lf 123156241842222)) (node (node (lf 8486322021408760414342) (lf 1144050653250650158) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14027432077) (lf 7010555459613533536270) (lf 14027432077) (lf 14027432077)) (lf 17114800375) (lf 819738698689396760)) (node (node (lf 792728653582860428) (lf 8265060189303468556360) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12544200349672429731908) (lf 936849889374634032) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 3211559) (lf 1144006672784883742))))) (node (node (node (node (node (lf 90119) (lf 918828887084204062) (lf 90119) (lf 90119)) (node (lf 26941189316623) (lf 8265069196502723313736) (lf 26941189316623) (lf 26941189316623)) (node (lf 14295802005) (lf 107763951239216) (lf 14295802005) (lf 14295802005)) (lf 3195179)) (node (node (lf 11476770955) (lf 7084324435803647606824) (lf 11476770955) (lf 11476770955)) (node (lf 9076653869361651925158) (lf 1004392886386851854) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1843297) (lf 3408249)) (node (node (lf 3691241495) (lf 9150503889449974857772) (lf 3691241495) (lf 3691241495)) (node (lf 954875284410613892) (lf 950373883335802942) (lf 954875284410613892) (lf 954875284410613892)) (lf 16040943787) (lf 918834390481076278)) (node (node (lf 57727112241189) (lf 8265006136212335362102) (lf 57727112241189) (lf 57727112241189)) (node (lf 100949364644900102929465414) (lf 936849887092932622) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 17114783975) (lf 954846689523777560))) (node (node (node (lf 2483101701) (lf 139646432821278) (lf 2483101701) (lf 2483101701)) (node (lf 3288719405) (lf 8855365009061525962828) (lf 3288719405) (lf 3288719405)) (node (lf 1728663) (lf 13153894460) (lf 1728663) (lf 1728663)) (lf 3522881)) (node (node (lf 918828891447050372) (lf 7527136365566029725736) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12819259563) (lf 116008409333780) (lf 12819259563) (lf 12819259563)) (lf 1925283) (lf 107212584501272)) (node (node (lf 101715094462601) (lf 864791188308672558) (lf 101715094462601) (lf 101715094462601)) (node (lf 99135754527527676485877768) (lf 90169080578056) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 110621361578709332567834670) (lf 954875282128011340)) (node (node (lf 101716705222821) (lf 8265069186607118663734) (lf 101716705222821) (lf 101716705222821)) (node (lf 8781650092016033906830) (lf 96766955749396) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 14093884496544902398014) (lf 7822284261949826400280))) (node (node (node (lf 2617319431) (lf 1116998268757737502) (lf 2617319431) (lf 2617319431)) (node (lf 132504104607913) (lf 8855446074954330406990) (lf 132504104607913) (lf 132504104607913)) (lf 5973286937) (lf 3457359)) (node (node (lf 3288457225) (lf 864785690750468140) (lf 3288457225) (lf 3288457225)) (node (lf 69823216607263) (lf 1004399485067329574) (lf 69823216607263) (lf 69823216607263)) (lf 16040911015) (lf 13086605342)) (node (node (lf 1581209) (lf 1144019866924613678) (lf 1581209) (lf 1581209)) (node (lf 8560262138234951729288) (lf 6493920523659648335884) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 62129856716849) (lf 83565970964504)) (node (node (lf 10994466657705893576714) (lf 7822320312737077985344) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7583965261) (lf 828759099465662500) (lf 7583965261) (lf 7583965261)) (lf 3244301) (lf 9150503878454858579992))) (node (node (node (lf 79791760605869319544422404) (lf 1008919572671741982) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 169328146415636) (lf 1004399483054063624) (lf 169328146415636) (lf 169328146415636)) (lf 1007691) (lf 3228003)) (node (node (lf 1220629) (lf 7379562415175108132908) (lf 1220629) (lf 1220629)) (node (lf 565315) (lf 950363986791481392) (lf 565315) (lf 565315)) (lf 128108608430249) (lf 954857689941966892)) (node (node (lf 94569074278532) (lf 1117005965339246638) (lf 94569074278532) (lf 94569074278532)) (node (lf 100344237589254090412032012) (lf 12349177868) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1990835) (lf 774702701878804504)) (node (node (lf 33538393350157) (lf 8265096213702441074752) (lf 33538393350157) (lf 33538393350157)) (node (lf 1008921229322191048) (lf 96768163708966) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3408159) (lf 9372062965723380514840)))) (node (node (node (node (lf 1204357) (lf 1080958476085461022) (lf 1204357) (lf 1204357)) (node (lf 61026184060943) (lf 8265096218100487585864) (lf 61026184060943) (lf 61026184060943)) (node (lf 729111) (lf 130853695766576) (lf 729111) (lf 729111)) (lf 3457327)) (node (node (lf 13624500363) (lf 8264916056523206393896) (lf 13624500363) (lf 13624500363)) (node (lf 106115288719529) (lf 116010825924622) (lf 106115288719529) (lf 106115288719529)) (lf 1585320401457348688) (lf 3506553)) (node (node (lf 12282159251) (lf 9150512896649229615148) (lf 12282159251) (lf 12282159251)) (node (lf 15503794375) (lf 15570985064) (lf 15503794375) (lf 15503794375)) (lf 1925293) (lf 900825489529700416)) (node (node (lf 26940786647049) (lf 7600959378354602573878) (lf 26940786647049) (lf 26940786647049)) (node (lf 100949364644899552838074382) (lf 7674701296663068655630) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 2039929) (lf 1143997876691910680))) (node (node (node (lf 4630814725) (lf 927841584031383582) (lf 4630814725) (lf 4630814725)) (node (lf 62126769446959) (lf 8855392030659290234956) (lf 62126769446959) (lf 62126769446959)) (node (lf 2023623) (lf 130854635290686) (lf 2023623) (lf 2023623)) (lf 3227973)) (node (node (lf 3154370575) (lf 9371810772940340330536) (lf 3154370575) (lf 3154370575)) (node (lf 1458346) (lf 1004396186398179364) (lf 1458346) (lf 1458346)) (lf 7047258149) (lf 864780748853870616)) (node (node (lf 101715094446217) (lf 954863182198259758) (lf 101715094446217) (lf 101715094446217)) (node (lf 128106595147913) (lf 7674638242969750470664) (lf 128106595147913) (lf 128106595147913)) (lf 140203907735783) (lf 1008919579315667022)) (node (node (lf 128105521160357) (lf 8265096208204882935862) (lf 128105521160357) (lf 128105521160357)) (node (lf 62127843434573) (lf 101165002358804) (lf 62127843434573) (lf 62127843434573)) (lf 140204310388927) (lf 9371810764144247308312))) (node (node (node (lf 11208302727) (lf 954873077803057182) (lf 11208302727) (lf 11208302727)) (node (lf 131954281685160) (lf 9372062995410194464846) (lf 131954281685160) (lf 131954281685160)) (lf 16711885013) (lf 3391829)) (node (node (lf 5435924489) (lf 954857684640055340) (lf 5435924489) (lf 5435924489)) (node (lf 17114325175) (lf 14966636582) (lf 17114325175) (lf 17114325175)) (lf 1908841) (lf 109962102112286)) (node (node (lf 303139) (lf 1080973869248479278) (lf 303139) (lf 303139)) (node (lf 5302231115) (lf 7674584201973245181964) (lf 5302231115) (lf 5302231115)) (lf 13577312605488242360368) (lf 918817891967811608)) (node (node (lf 11611234443) (lf 9371846814931498893376) (lf 11611234443) (lf 11611234443)) (node (lf 7584096337) (lf 828760198977306660) (lf 7584096337) (lf 7584096337)) (lf 3408145) (lf 8855364980474223640600))) (node (node (node (lf 110511187370117) (lf 1008922871206674462) (lf 110511187370117) (lf 110511187370117)) (node (lf 105015777091763) (lf 14966390792) (lf 105015777091763) (lf 105015777091763)) (lf 1728715) (lf 3309929)) (node (node (lf 117108257235091) (lf 8265006130714777223212) (lf 117108257235091) (lf 117108257235091)) (node (lf 1613893) (lf 14161412144) (lf 1613893) (lf 1613893)) (lf 136904835670185) (lf 1008900880973979692)) (node (node (lf 88859811120682653817520134) (lf 1117009263874179118) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12249052440094493409292) (lf 114358605185036) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 16644980948) (lf 7527046284777389129752)) (node (node (lf 95119232770189) (lf 8855446067257749012544) (lf 95119232770189) (lf 95119232770189)) (node (lf 1080987069898653896) (lf 6567833617236861780010) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 3522847) (lf 900812289282998302)))) (node (node (node (node (lf 1204359) (lf 105557411610654) (lf 1204359) (lf 1204359)) (node (lf 61026049810447) (lf 8855446071655795523656) (lf 61026049810447) (lf 61026049810447)) (node (lf 974871) (lf 1507388) (lf 974871) (lf 974871)) (lf 3506487)) (node (node (lf 5167489029) (lf 864783491727212584) (lf 5167489029) (lf 5167489029)) (node (lf 136901614297241) (lf 1004407180038225934) (lf 136901614297241) (lf 136901614297241)) (lf 876647) (lf 3416479)) (node (node (lf 1261021641035644936) (lf 9150539918246993887276) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 15503777927) (lf 7674476113383164837896) (lf 15503777927) (lf 15503777927)) (lf 1679533) (lf 1008913531800387648)) (node (node (lf 10920940892388331929608) (lf 9371846809433940754486) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 131405666967751) (lf 8560226076996030562318) (lf 131405666967751) (lf 131405666967751)) (lf 1693419988264484952) (lf 7822239225953552613400))) (node (node (node (lf 13221568645) (lf 1116992771199516702) (lf 13221568645) (lf 13221568645)) (node (lf 62126769446957) (lf 9150593979034708475980) (lf 62126769446957) (lf 62126769446957)) (node (lf 6510288981) (lf 130855843250256) (lf 6510288981) (lf 6510288981)) (lf 3424585)) (node (node (lf 9597698182) (lf 9371864816135868874792) (lf 9597698182) (lf 9597698182)) (node (lf 35738356211743) (lf 122607895871524) (lf 35738356211743) (lf 35738356211743)) (lf 7047274535) (lf 927848735823216664)) (node (node (lf 2080595979) (lf 1144014369366392878) (lf 2080595979) (lf 2080595979)) (node (lf 119310502109321) (lf 1044936277747367944) (lf 119310502109321) (lf 119310502109321)) (lf 140203773452495) (lf 1144030862041055267)) (node (node (lf 128104984289417) (lf 8855446061760190873654) (lf 128104984289417) (lf 128104984289417)) (node (lf 62128917192783) (lf 114359142055956) (lf 62128917192783) (lf 62128917192783)) (lf 1148553160883421374) (lf 8265042148516679974936))) (node (node (node (lf 13355835527) (lf 1144024264971190302) (lf 13355835527) (lf 13355835527)) (node (lf 16308953267) (lf 9372026969911710318676) (lf 16308953267) (lf 16308953267)) (lf 16711885001) (lf 3318163)) (node (node (lf 1225023082331226124) (lf 1144008871808188460) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 1441187619047702576) (lf 1004417077522071594) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 62129453998121) (lf 136350381572126)) (node (node (lf 1368227) (lf 954875276826345518) (lf 1368227) (lf 1368227)) (node (lf 13758980235) (lf 6567806579146423091212) (lf 13758980235) (lf 13758980235)) (lf 16175194289) (lf 1080947480969068568)) (node (node (lf 26941055131685) (lf 8855355995265201438784) (lf 26941055131685) (lf 26941055131685)) (node (lf 123709085573321) (lf 1044936279626416164) (lf 123709085573321) (lf 123709085573321)) (lf 3358995) (lf 8855392002071987912728))) (node (node (node (lf 900812293645844612) (lf 1080987063388209182) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 105015777091751) (lf 950356287794053132) (lf 105015777091751) (lf 105015777091751)) (lf 6241820749) (lf 3375473)) (node (node (lf 117108257235077) (lf 7600959372857044434988) (lf 117108257235077) (lf 117108257235077)) (node (lf 97926681115941660810297348) (lf 122608298688574) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1117020816129196200) (lf 1116987276527599660)) (node (node (lf 819747502366670982) (lf 1144037459110920238) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 13758980237) (lf 7674611224670521081870) (lf 13758980237) (lf 13758980237)) (lf 8523800691) (lf 8855211858086892765208)) (node (node (lf 11879686309) (lf 9372026958916594040896) (lf 11879686309) (lf 11879686309)) (node (lf 1990867) (lf 11408998442) (lf 1990867) (lf 1990867)) (lf 3309861) (lf 1008898681950502942)))) (node (node (node (node (lf 1597579) (lf 116553870065694) (lf 1597579) (lf 1597579)) (node (lf 91276186993368266130636814) (lf 9372026963314640552008) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1777863) (lf 13960151120) (lf 1777863) (lf 1777863)) (lf 3408193)) (node (node (lf 13758472331) (lf 1080956277062221864) (lf 13758472331) (lf 13758472331)) (node (lf 1116998273120780456) (lf 14161133582) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 1892547) (lf 3473791)) (node (node (lf 1261056275853262856) (lf 9371954890327439704108) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 57729259970569) (lf 78074452492296) (lf 57729259970569) (lf 57729259970569)) (lf 69826572574799) (lf 918844288233209928)) (node (node (lf 97318121824393) (lf 8855355989767643299894) (lf 97318121824393) (lf 97318121824393)) (node (lf 131405532717199) (lf 828752501322055700) (lf 131405532717199) (lf 131405532717199)) (lf 136904835801273) (lf 9371765728147973521432))) (node (node (node (lf 11074183301) (lf 927847081589604382) (lf 11074183301) (lf 11074183301)) (node (lf 7583834161) (lf 9372062994310682837068) (lf 7583834161) (lf 7583834161)) (lf 6510288969) (lf 3457357)) (node (node (lf 13825597574) (lf 9371954888128416448552) (lf 13825597574) (lf 13825597574)) (node (lf 69823350956063) (lf 1004417077119418404) (lf 69823350956063) (lf 69823350956063)) (lf 15638257863) (lf 1144003925751349272)) (node (node (lf 10551960982613777399830) (lf 954868679756480558) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 128107668906121) (lf 127552476479496) (lf 128107668906121) (lf 128107668906121)) (lf 1144046262788341966) (lf 1144037461594194016)) (node (node (lf 8560118005452542083208) (lf 9372026953419035902006) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 62127843418185) (lf 91270471270436) (lf 62127843418185) (lf 62127843418185)) (lf 3514795) (lf 7600977376260437671960))) (node (node (node (lf 1122313) (lf 1080976068271767582) (lf 1122313) (lf 1122313)) (node (lf 4094058517) (lf 9372063005305799114848) (lf 4094058517) (lf 4094058517)) (lf 1007709) (lf 3473761)) (node (node (lf 82814444134824463330082835) (lf 7822239236948668891180) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12953575609) (lf 116010826203184) (lf 12953575609) (lf 12953575609)) (lf 136905372803303) (lf 819749701120606252)) (node (node (lf 88255274378863047984037892) (lf 1144026463994478638) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8634004080183119200394) (lf 6567833600744187363340) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16175145137) (lf 7527028270378879615000)) (node (node (lf 24741897609229) (lf 8265069192104676802624) (lf 24741897609229) (lf 24741897609229)) (node (lf 132505178579145) (lf 114360215797796) (lf 132505178579145) (lf 132505178579145)) (lf 3473689) (lf 9150593950447406153752))) (node (node (node (lf 1006739467) (lf 1144046255204073502) (lf 1006739467) (lf 1006739467)) (node (lf 105015642841239) (lf 1071972719187050508) (lf 105015642841239) (lf 105015642841239)) (lf 778271) (lf 3506545)) (node (node (lf 2080579607) (lf 9150485875051465343020) (lf 2080579607) (lf 2080579607)) (node (lf 117111747289221) (lf 116012436029500) (lf 117111747289221) (lf 117111747289221)) (lf 1958123) (lf 123158389325870)) (node (node (lf 1035927981061849222) (lf 7379562420672666271798) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13758931085) (lf 7674638246268285353998) (lf 13758931085) (lf 13758931085)) (lf 16712130791) (lf 864774695634190360)) (node (node (lf 26941189349415) (lf 8855355999663247949896) (lf 26941189349415) (lf 26941189349415)) (node (lf 102762089264516544363790356) (lf 1044936280431722544) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3227943) (lf 94561087356958))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 927836086473162782) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 61026184060967) (lf 8855365006862502707272) (lf 61026184060967) (lf 61026184060967)) (node (lf 972894631594852500) (lf 8781587024572645507120) (lf 972894631594852500) (lf 972894631594852500)) (lf 3244331)) (node (node (lf 13624254603) (lf 7527046293573482151976) (lf 13624254603) (lf 13624254603)) (node (lf 9076653869361651925142) (lf 950356287928270862) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 12986944728738600517712) (lf 3424633)) (node (node (lf 10268893331) (lf 9371864818334892130348) (lf 10268893331) (lf 10268893331)) (node (lf 1630279) (lf 14161526846) (lf 1630279) (lf 1630279)) (lf 15772246187) (lf 927848737836482614)) (node (node (lf 26940786663433) (lf 8855301946572114755638) (lf 26940786663433) (lf 26940786663433)) (node (lf 100948774286038799349235726) (lf 12349194254) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 17114783927) (lf 1008889885857529880))) (node (node (node (lf 4630585349) (lf 864791188308672542) (lf 4630585349) (lf 4630585349)) (node (lf 35737416622121) (lf 9150512914241415659596) (lf 35737416622121) (lf 35737416622121)) (node (lf 1827015) (lf 13959299132) (lf 1827015) (lf 1827015)) (lf 3547567)) (node (node (lf 1171471) (lf 8265006128515753967656) (lf 1171471) (lf 1171471)) (node (lf 12752142506) (lf 14161182740) (lf 12752142506) (lf 12752142506)) (lf 1990851) (lf 774708756306296856)) (node (node (lf 10268876937) (lf 900819985864507438) (lf 10268876937) (lf 10268876937)) (node (lf 99135754527527676485861384) (lf 6494001586253917896712) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 110620845065368920025317422) (lf 954875284275494988)) (node (node (lf 97318121808009) (lf 8855364996966898057270) (lf 97318121808009) (lf 97318121808009)) (node (lf 1712209) (lf 828760197903564820) (lf 1712209) (lf 1712209)) (lf 14093884496544365527102) (lf 8265006119719660945432))) (node (node (node (lf 2617368583) (lf 1144019866924613662) (lf 2617368583) (lf 2617368583)) (node (lf 105564995944616) (lf 9371954909019137376334) (lf 105564995944616) (lf 105564995944616)) (lf 8120901657) (lf 3490127)) (node (node (lf 5435940873) (lf 900814488306303020) (lf 5435940873) (lf 5435940873)) (node (lf 12953575607) (lf 122607895887910) (lf 12953575607) (lf 12953575607)) (lf 16577781927) (lf 100066497314846)) (node (node (lf 1843353) (lf 927851479636181038) (lf 1843353) (lf 1843353)) (node (lf 8560262142083443769480) (lf 6272631652368769122316) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 62129454063665) (lf 819738698689265688)) (node (node (lf 90068884478223274941366282) (lf 8265042170506912530496) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62128917192777) (lf 792723698397610020) (lf 62128917192777) (lf 62128917192777)) (lf 3293453) (lf 9371864807339775852568))) (node (node (node (lf 110511187370119) (lf 1080977167783411742) (lf 110511187370119) (lf 110511187370119)) (node (lf 1499191) (lf 122607895642120) (lf 1499191) (lf 1499191)) (lf 614427) (lf 3178857)) (node (node (lf 5704425491) (lf 7527136367765052981292) (lf 5704425491) (lf 5704425491)) (node (lf 1614019) (lf 1004407182319927344) (lf 1614019) (lf 1614019)) (lf 136905372803273) (lf 954870334929666092)) (node (node (lf 1368103) (lf 1144027563506122798) (lf 1368103) (lf 1368103)) (node (lf 12248998395249496195084) (lf 9395732492) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 2040051) (lf 6715389545532692463640)) (node (node (lf 33538124849165) (lf 8855392024062220468288) (lf 33538124849165) (lf 33538124849165)) (node (lf 1080978823360118984) (lf 1044936279760633894) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 3440927) (lf 774711497837576222)))) (node (node (node (node (lf 1335429) (lf 1116987273641295902) (lf 1335429) (lf 1335429)) (node (lf 25841409253391) (lf 8855392028460266979400) (lf 25841409253391) (lf 25841409253391)) (node (lf 778263) (lf 101167015624754) (lf 778263) (lf 778263)) (lf 3391797)) (node (node (lf 909820592747806859) (lf 8855211866882985787432) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 136902151184567) (lf 122607895691278) (lf 136902151184567) (lf 136902151184567)) (lf 1585320401457315920) (lf 3539321)) (node (node (lf 12282159239) (lf 9371873825534146887724) (lf 12282159239) (lf 12282159239)) (node (lf 13490512007) (lf 15571083368) (lf 13490512007) (lf 13490512007)) (lf 1974477) (lf 918839888039215168)) (node (node (lf 57727649128485) (lf 8265042165009354391606) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912858300615) (lf 8781505941087655018510) (lf 114912858300615) (lf 114912858300615)) (lf 1693419988264484952) (lf 7084369463003828371480))) (node (node (node (lf 9463472261) (lf 954863182198259742) (lf 9463472261) (lf 9463472261)) (node (lf 7583703087) (lf 9150539935839179931724) (lf 7583703087) (lf 7583703087)) (node (lf 1630359) (lf 114362363281476) (lf 1630359) (lf 1630359)) (lf 3293509)) (node (node (lf 5301854223) (lf 8265042157312772997160) (lf 5301854223) (lf 5301854223)) (node (lf 4362575917) (lf 950356289404665892) (lf 4362575917) (lf 4362575917)) (lf 6778560549) (lf 878307490654584856)) (node (node (lf 12416393353) (lf 1008906378532012078) (lf 12416393353) (lf 12416393353)) (node (lf 119311039013061) (lf 8560081958509419560968) (lf 119311039013061) (lf 119311039013061)) (lf 132507192058063) (lf 1080977173353726030)) (node (node (lf 128104447385737) (lf 8855392018564662329398) (lf 128104447385737) (lf 128104447385737)) (node (lf 5436465229) (lf 12349243412) (lf 5436465229) (lf 5436465229)) (lf 140204243271902) (lf 7527172385566955733016))) (node (node (node (lf 13355786375) (lf 1008916274136809502) (lf 13355786375) (lf 13355786375)) (node (lf 1080969475564863656) (lf 8855446078252865290324) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 14564368537) (lf 3473749)) (node (node (lf 5436219405) (lf 1008900880973807660) (lf 5436219405) (lf 5436219405)) (node (lf 139650863194294) (lf 1004399485335765034) (lf 139650863194294) (lf 139650863194294)) (lf 66528037642343) (lf 112161125400606)) (node (node (lf 319523) (lf 1117002666804314158) (lf 319523) (lf 319523)) (node (lf 5167996939) (lf 90169349013516) (lf 5167996939) (lf 5167996939)) (lf 1657386792259289136) (lf 927825091356770328)) (node (node (lf 15772000427) (lf 7600977398250670227520) (lf 15772000427) (lf 15772000427)) (node (lf 114912858317001) (lf 7674647265562168016932) (lf 114912858317001) (lf 114912858317001)) (lf 3440913) (lf 9150512885654113337368))) (node (node (node (lf 110512261243017) (lf 1080980466318344222) (lf 110512261243017) (lf 110512261243017)) (node (lf 101717107957927) (lf 1004380791624548364) (lf 101717107957927) (lf 101717107957927)) (lf 14899888330) (lf 3342697)) (node (node (lf 14295408787) (lf 8855301941074556616748) (lf 14295408787) (lf 14295408787)) (node (lf 46734412161093) (lf 14966718512) (lf 46734412161093) (lf 46734412161093)) (lf 1117024664621465800) (lf 1008913530458210348)) (node (node (lf 100616656707719) (lf 1144030862041055278) (lf 100616656707719) (lf 100616656707719)) (node (lf 14027432139) (lf 7674512145478718750734) (lf 14027432139) (lf 14027432139)) (lf 2023543) (lf 7600833261072361553944)) (node (node (lf 11611234469) (lf 9150593972437638709312) (lf 11611234469) (lf 11611234469)) (node (lf 696403) (lf 792726996932493354) (lf 696403) (lf 696403)) (lf 3178789) (lf 918826688060915742)))) (node (node (node (node (lf 1597575) (lf 109955994992670) (lf 1597575) (lf 1597575)) (node (lf 34637770711055) (lf 9150593976835685220424) (lf 34637770711055) (lf 34637770711055)) (node (lf 103367511432038938879508502) (lf 936853188446388286) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3522871)) (node (node (lf 5167751181) (lf 918826688060964904) (lf 5167751181) (lf 5167751181)) (node (lf 136902151184553) (lf 950373880114577422) (lf 136902151184553) (lf 136902151184553)) (lf 106994141370981130044981282) (lf 3359103)) (node (node (lf 10330573011789929414664) (lf 9371900847131911159852) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1646665) (lf 76974940848136) (lf 1646665) (lf 1646665)) (lf 131957100478636) (lf 1080969474624847936)) (node (node (lf 97318121824421) (lf 7600977392753112088630) (lf 97318121824421) (lf 97318121824421)) (node (lf 114912858267791) (lf 8781587005880947834894) (lf 114912858267791) (lf 114912858267791)) (lf 206716307046488) (lf 8264961083723387158552))) (node (node (node (lf 10000375941) (lf 1144014369366392862) (lf 10000375941) (lf 10000375941)) (node (lf 7583703085) (lf 9371954907919625748556) (lf 7583703085) (lf 7583703085)) (node (lf 5973385289) (lf 130857453863016) (lf 5973385289) (lf 5973385289)) (lf 3457353)) (node (node (lf 113259295359110) (lf 8855364989270316662824) (lf 113259295359110) (lf 113259295359110)) (node (lf 69823350956087) (lf 116009483075620) (lf 69823350956087) (lf 69823350956087)) (lf 7449927719) (lf 1080953530968047640)) (node (node (lf 1220749) (lf 900825483422728238) (lf 1220749) (lf 1220749)) (node (lf 128106595131529) (lf 12349145096) (lf 128106595131529) (lf 128106595131529)) (lf 1144046262788374758) (lf 1144030862041055299)) (node (node (lf 128105521160329) (lf 9150593966940080570422) (lf 128105521160329) (lf 128105521160329)) (node (lf 6510223439) (lf 6494001601647080685604) (lf 6510223439) (lf 6510223439)) (lf 3162371) (lf 8855337958876459368472))) (node (node (node (lf 11208417415) (lf 927853678659469342) (lf 11208417415) (lf 11208417415)) (node (lf 16308920467) (lf 9372062998708729348180) (lf 16308920467) (lf 16308920467)) (lf 14564270233) (lf 3375457)) (node (node (lf 1225023082331226120) (lf 7084369473998944649260) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 175926223028272) (lf 14161362986) (lf 175926223028272) (lf 175926223028272)) (lf 66527500509225) (lf 136352529055774)) (node (node (lf 1400995) (lf 1008918473160097838) (lf 1400995) (lf 1400995)) (node (lf 15772278987) (lf 765688906493804556) (lf 15772278987) (lf 15772278987)) (lf 132507192074449) (lf 1116976278524903448)) (node (node (lf 33538393350187) (lf 9150503900445091135552) (lf 33538393350187) (lf 33538393350187)) (node (lf 132505178595529) (lf 12349374500) (lf 132505178595529) (lf 132505178595529)) (lf 3375385) (lf 9150539907251877609496))) (node (node (node (lf 900812294652502150) (lf 1117015860944044062) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 101717107859607) (lf 1004399483322499084) (lf 101717107859607) (lf 101717107859607)) (lf 794719) (lf 3441009)) (node (node (lf 14295408773) (lf 7822320301741961707564) (lf 14295408773) (lf 14295408773)) (node (lf 97926681115943859833552900) (lf 127558315606120) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1117024664621220008) (lf 1116999921515298860)) (node (node (lf 1035927981128999074) (lf 1117024657037197358) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 14027432133) (lf 828759097989267470) (lf 14027432133) (lf 14027432133)) (lf 8523800631) (lf 9150359763266782461976)) (node (node (lf 11879686285) (lf 9372062987713613070400) (lf 11879686285) (lf 11879686285)) (node (lf 1728659) (lf 114360618450986) (lf 1728659) (lf 1728659)) (lf 3326245) (lf 1080956277062172702)))) (node (node (node (node (lf 1597587) (lf 123151745138718) (lf 1597587) (lf 1597587)) (node (lf 91277957943850287122169870) (lf 9372062992111659581512) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 2023641) (lf 15570763880) (lf 2023641) (lf 2023641)) (lf 3440961)) (node (node (lf 11610988677) (lf 1116985074618056744) (lf 11610988677) (lf 11610988677)) (node (lf 1116998273120780440) (lf 14966439950) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 1892515) (lf 3506559)) (node (node (lf 1261056275853246472) (lf 9150666019036560490540) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 57729796874249) (lf 6125057697579801018376) (lf 57729796874249) (lf 57729796874249)) (lf 69826572574767) (lf 927851487487967304)) (node (node (lf 128104984289447) (lf 9150503894947532996662) (lf 128104984289447) (lf 128104984289447)) (node (lf 8781650092566125297862) (lf 7674584206371291693076) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1121531562716496056) (lf 7379562404179991855128))) (node (node (node (lf 13221666949) (lf 954868679756480542) (lf 13221666949) (lf 13221666949)) (node (lf 106114751766697) (lf 8855392031758801862734) (lf 106114751766697) (lf 106114751766697)) (lf 8120967257) (lf 3359055)) (node (node (lf 1006739465) (lf 9372026945722454507560) (lf 1006739465) (lf 1006739465)) (node (lf 34638307647519) (lf 1044957720103157796) (lf 34638307647519) (lf 34638307647519)) (lf 15638257831) (lf 1144021517937393688)) (node (node (lf 10551960982613777399822) (lf 1008911876090232878) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8560262142083443769540) (lf 6272532573176966791180) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1974385) (lf 1144037463741677664)) (node (node (lf 8560118009301034123400) (lf 9372062982216054931510) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 5436448841) (lf 6494019616045590200356) (lf 5436448841) (lf 5436448841)) (lf 3547567) (lf 7822338305145354944536))) (node (node (node (lf 2751668233) (lf 1117004865827602462) (lf 2751668233) (lf 2751668233)) (node (lf 3422855189) (lf 9372063014101892137072) (lf 3422855189) (lf 3422855189)) (lf 761883) (lf 3490145)) (node (node (lf 12013707411) (lf 8264961094718503436332) (lf 12013707411) (lf 12013707411)) (node (lf 12953575601) (lf 122607895969840) (lf 12953575601) (lf 12953575601)) (lf 132506789404841) (lf 878301994438541356)) (node (node (lf 774711505958748292) (lf 954876376337989678) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1679437) (lf 792710504258076684) (lf 1679437) (lf 1679437)) (lf 16174948529) (lf 7822176175558769311768)) (node (node (lf 33538124898317) (lf 8855365002464456196160) (lf 33538124898317) (lf 33538124898317)) (node (lf 132506252353741) (lf 127554355527716) (lf 132506252353741) (lf 132506252353741)) (lf 3490073) (lf 9371954879332323426328))) (node (node (node (lf 2885787659) (lf 1144050653250650142) (lf 2885787659) (lf 2885787659)) (node (lf 135802505322675) (lf 14161117196) (lf 135802505322675) (lf 135802505322675)) (lf 1843423) (lf 3539313)) (node (node (lf 3691192343) (lf 9371846803936382615596) (lf 3691192343) (lf 3691192343)) (node (lf 954875284611965122) (lf 122609505796156) (lf 954875284611965122) (lf 954875284611965122)) (lf 1925323) (lf 131954482479150)) (node (node (lf 1384489) (lf 7527136373262611120182) (lf 1384489) (lf 1384489)) (node (lf 936861435992506508) (lf 8781442890692871716878) (lf 936861435992506508) (lf 936861435992506508)) (lf 16712130743) (lf 900803493190025240)) (node (node (lf 26941189349391) (lf 9150503904843137646664) (lf 26941189349391) (lf 26941189349391)) (node (lf 12544200349672429731860) (lf 12349472816) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 3326247) (lf 819749693805658142))))))
set_option maxRecDepth 524288 in
private def p24964 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x58444888830ae605240a2888d0fce1d6c21f810518a2356c6b64d6f98a235b623b86830d0e1a3434c86890cc2178c32d85df0282123c063811c9ad733043084d479a3a1a0a447c5810b0a12a2150c88f02c2051c1508d46911f223c4464d6988d2345a447c88511061f9c15a8161112211dc21f81051a7a0b5c11e888f0ae6143c2c988871acb1a1c23986891ac9359e23f83e108a2124a6b2c65b091534262388d088c4b189c3124d6399ea31326b0c22b05ad357e34e86458cf619126aec0610239351e6a388849ab70afc4404d598886355e26885949a4f11ec1628d26890f10f41e384869aab12140a54d5387ea11ba6a8c4bf09e5353e61f8020911731344454d4d88220c926a5c061022d352621e83c90911345630d86230d3219842f1865f1a2a04f2689cd1301fa198c09e85ed8c4e17b26a3c881048e08ac5ff46138d12184a6a2c1191a87196c2edc6890bb535062be8579095133c6678813c9a7f09441544d3d8c36188c34c86610bc6197c09e845f091533b667686969a6b14c41cf4d019a02178a694c5eb1a520b52630c6610cbd01e6630811880ef01dc0048078998712e46614d238a32153268ac40d09151b6e115888082c30584449857b090616c4158856b11161b6c3ad8d23110a051c4468c4d0cbe19843118d35111e222611e82d68db705844498d15111a114c2bd84830db21b6c2b58d31111616c42d7849309fa145c15883d1111211e469287e69a2b34f42388d149a7b110423b848b0cb21a54326856b111634ee1f78d3981d20ffa69bc22d05ad34d60b088930db21b6c698c57b0906159c2d78d2d8a5214b42544d278a3e169a30bc47b0c2d340634c86568c2f122c32b86990bc61a5c68041618ad6222c698875b1a4e185c36c8161028e22346848d2d1a6709845eb4d318ad6222c69188850fce34be15e847b1a49341621d83ef1a09185e3f38d23110a0af42b5888b08f634943ad8295110615ac445847b0fce348c44282bd1a4a1d6c6938577020a34b40a3888d1a12313412e866304d2189c30b4d2d8fce348c44282bd0ad6222c0a3888d189a0b4c695c65f1a5319843114d2788e2051c4464d2587de10ec07e80e90232175c2ec86990d2a178c326813d08be0ffa691c1450eb615ac44581491a162232690c45509ce167a68fc6571a3b1a6434b4d1b88f615dc15b85a49a33195c6264d1788f615dc16185a49a2b15ac4454d138882122a688c5a50d2e1a6430d82d29a1f03c407580209a1b0c2c1a34d0b8876341e1f7847101d2341a684c3ef086a341e1ff8c6f189934161ff81191a07193434a85d89a0304f420a85a499ff15ec67ec483059216c267dc4b90b5d33e62b384a899ef19842f54cf58b2633ce32f86610d1933c61698cef8bc633b634c861a99d71f9c15c888082bb00b40ae4ce98896101a673c2f9080d13260428ca4898f1324263843299cb141429b4ce38b0e16c263dc155099231ea670c68d19bf19842ef4cdd88aa10ca66dc55d097e067c2784cd989f2085404081c699af12fc0cf8cba990b107c6424cd5897214da107c081041e071a669c08903a119560ac856504b118be32a862e99a317e42f74ccf86ea11ba1b9c37308dd333625d84a899970b6c1264cc9861e0082663c07f013133162258432998715442794c7b80b205ea340c03f18f519ae340866a99831a6434145b78c0e16ec65140078b6e001a2dcc5b9000d0c16173837d060930f60a98c3c8bc304742dfc5bf0bc1058e0a98162997f0b9c1824cbd80b210ca65dc05302f117e634885f88bfb054c02081628b7716ec2fe4cb989fe11ba65bc2eb08dd32d6254802102e612a401085891967043c145416582a615940b2800d04b118162fd86930c0932c628081d0995f180c2e14cad85ce01041814cab82a60582301c6910c05171e32a85c699531714316c6810c59329e00a80190169057e0a9815e8be71a042f946658b86026224bc5bb0cca125a652c50503a1328e0a88047041e05aa650c5cb017b1a642f140bb8176004c05e4c9f8aca15b264ec26d053d326e64d8c9d13fa0ebc5034c9d878a0ee44fc4c9b87960efc1d98a249933011425a816a992f106c20c8c95811a11ba649c4a90a5e145a648c41b0832022c2374c8f89fa0bac1ba8c8d895214d41ae4c8b8836106461f8138991315c42ca8c8785ae1a1c344861e990b11fc2d74c8399061fb442984d310a118de33d86369907320c3fc84d10fed320e26a84d710f5320611e822b0f1131fe117822511dd31f623f83f1089210ca591c18903022c8a632c47f07a20d441d04349890231921a1c349083a0d0a63dc2e7080a0c1263cc15302c931c60568c7098ef140c2374c7586ae11ba639c457026531c63a280b10e9d31be32c8c6d8d2a1932635c34d06c9191e241846e8b7b16f4323440f882a103c2d24c6989020c2c1a883cf0741319e23f83d518cb0c2c1d1453d88fe0f6c249453b8a7a126429d4c63823a31862f186990bad317e2d28c5d8bd6198434f4c5b8b1212a262cc1d10a0e11ba62bc4b309f2149a62ac50b0951314e28684a8823703a408d4c51888e164a627c2b51891313623b843508e2122a625c47307861232624c1050279311e23983c306c9311623b83cd0882123a621c47308ee0f0c620c441090d30fe043846e987b00f40b24c3b81be096261cc14d02b9) (q (ReplayFast.packedGroup 6 0x11ea6fecc77073a0d726fdc30b074137e604e80209bef0d3463580bf070d37c6183830b1be10d561aa837e9beb03fc08e4df386120e1a6f8cddd11d137be01a83009bdb13446a648c5918a092c3388c089bd708bc4624b2d918a092c3388b2c98eb043c63a4de988a6124a1b1c2ef07fa0d8c31e864e9bcf11c46ec4de58b5e378e1c8846e8cfb0e142a485bd8b7a19f26f0c441091d35ae6b583fa9bbf0d441cf4ddd869a0e1a6edc467070d37662448c6f07fd32ce681811682df05bc65943218642163a6eacdd50239375e0208c789bab176c6cf4dd399e6123a190c4110641371626885969b3f196c2474d499a5a16ba64ccc9911d534f604883649a4b147c16085a89a2b045c68183fc99e3367c08b4c9981d21da2649c30b067d323e1d088e898ff00c401a8406809f013c2194c75821a008262cc363070a35ec31c447988f23712625c4fd192511de23b8c4a964711dc69e469988ee345234ac087191d1a4e0ab8c588d2311f46924689890231d2343c3d719e119ee23b8d4882bb12bc0ae420f829e083a339c187164519c61158c7e8b4b062c64c413f88fa04fa247c477091d05ae0a7816a82d3053c0b441c782a2071a0e2c151038907260a881c8839705440e542f385ca0bca17ac2e505e90bde17282f688030fbc200438788f20e1a1ffc3ef07fd123623b848c88f711ec2d2414388fa050a09dc47d0275050623e81408b4f11ec2d345a388f6168a2d5c47b0b550e3623c838c871711e41c5438588f20e121c4c479071116e634985b88c571a4c31545f18d2617c231ec67b0c79174633d85d0882f1a2420b46018d121802337c6890d0d18ee34a863a8c1f1a5430740dd8d320372305c6990c15186630c86728ca7186433746318c3218c2003c691000d17563488670882f194c20b40dd8baa03720b6c14f02d9121e23b84869ba3041409ec47d0279122623b84889b9f1594070827104b116a623d85a89b9b15cc6284c4f88fa313a67dc48319f5368622c8da099d30fc46744cd982a23362669c15719a532ee0aa8cba8993055c26442ff85ce0bfa071c3f701c505ee0aa817a82fb05540be449388fe124a0bcc15502f105de0aa817682eb05540ba440787e2101a1aec2eb06b90c06173830086070b9c18143a189020e820e8c15703a10e7e240839e874712041d143a589020e922d7c4830b5d16ce24185b284b3056412c4c3b82b230ea2dac4830b69335e0aa8cd68a7b114429e4dcb812203626e4c0e90231371e18684329b8b04ec23383869b871964326c6950c9a0fee1f783fa9883110423b811d1a8631022f0c5e10cc5367e0748d9e9a730fbc2388d389b83351c2c94dbf805e01c26dbcdb70ed136f602f81149b77126c2784d6581fe09aa67dc58519f5339e2b883f108ee339c4738d650b2534b62b48d2c9b7303a46824db781d2341407e88009b6b14244474db389020c2c2194db1847615326d7c10b026519866b585968bbf04742ef86610d1a165a245c477091536b608e8ce10b2936ae23e80fd027919e6241861f0c421a2433d86870cf216542a6856f0a3216ba6d4c5db0239330667682d68c7f330431f46358d1218d26d3cd430229369628484a88d2f1a6423d86970b49368e67985948c2f185c206840b0db536862bf82950b3d367e2b588ea9b3b14844624d9b8ae616521fec3ef07f935ce23e8d729b3310542ca4d9789fa223a618c2ef186136566bd85ca9b27153c33bc6870d1219da6c8c0af11d1363e2cf84bd0865363602e823b01ad312623e8d81189223cc6c5c2b10b61362663488e89a2711f46894ca582ae32926c3c0fd023136161aa846e9b07017c08e4d8188fa0b0c6244ce38906338a6bfc3ef01ca0ffa6bec0ad118934d62b785730866042c46b4cf1861634d2313ccf10d15174e31385d29af71a6431f4d7980be018c3b54cb188f615c46bc411f82ae32c208ac11f081a04526bcc51f0a9a16a468e86749aef176c30f4d6387e2339a688c6630c4a0b62678c54d18bf19ec33c45b1890615ec2d84893844e224615d82d6910b186c16b47e78c4a0b5a32fc3d70691183633d860c854311f4678416185420584449865f0eb711fc67141618cbe05240b046db88f6317a2f1c4471af105860b08891110a15c423d865f028e1f9c3ad82bd01fa178c34c861b0db60b5a446cd6b0b25220623d8d108cbf197c150888111260b2e1658d76910322340b08891087e197c2b887e7028a1d6c07e88810bd711dc16280ad0bc6050434c85eb0cae1984245869f08ba1692675c35108dd1b6607680208cbf197c36c8ceb11092dee1a5846e95cf028409c46d98db20aaa445c43f1ac51b663f388850db22204123822b015a2b9c5728b7b0112316232fc2a10cbe0b34449465f911a1f9c0b088910ae20ac421f84770cbe1d6c07e85e30d32221e34185928bc7178c34b813d08d2169232fc8810fce2214123822b015a197c24080bb1511197e440822b0cbe22043f380ad15ba2ddc23780bb06a20e4c44383c317f5197e150888104560ac436c812904da0b5c09c82ad0c4602143308c590cbe0fc44454d7982320a16670859285070a0c21882849a9b35342c74c5f98be04f26bbc5871aeb120c2d84ce3859a338a6b9c13d1ae333bc16b4d6d873202ea6b5cc6d0d09356e1f782ef07f5220e6b582688c231a6430842a18542) (ReplayFast.packedGroup 6 0x34c079844f02660174035832306060c2447484811af91b8606983e101e61b82371c8ed01a60f84079856b11e210fc227840705da1b8447283c909ae3532370c8ed01a615ac478843f07c2113c46b86e10dc6358c67388e711e611cc696848b0b5e196c2b78d998cde164a6bec8ed087a0f84069844f07e2101c1768323061237aa69ac42b085e34d42c948d787c2034c07988d689ab0f8414884d50b2523be185839e91af0f8406988ef089e23b42b5840711e20bb421f88d711ca0f1c2688d4d9892367a46bc8ed11de034c2b588f1087e0f842278d6311ce0f0423984890cb619bc69e816100de164c2b988d70522042c6394d3d89a6165a647c46506d131263378635064123ae22c84e90532167a0bec05302f911e61848e3081a7034c23c88e511d6312447588ed086a11c46e18c4c98930bbc711480180c6135c6a643279a021222183c57b0b5d034e476847911ca23bc1e388eb086a11c4244865918da35fc400830711da23ac23c88e511de01741e3843508e2122433185d3078e35f4069430791da11e447288ef078e23ac21a84710912196418388e705de1932183c8ed08f2239447783c711d610d423884890cba317c32d866f0cae35ec1f08307064e323c47884d11a7a04cc20c841b083a312467583ea9a47029c0628d23074935a62b8858e989335f462488e906a235a41cf4d3d87c20a446ab84d58ae6235a193c3e10dc21b8c0848107027202846fc430791da11e447288ef078e23ac21a84710912197462f86630ba6196c31a816100c6135411d8327064a035c2a682ef060e0c24053851911ce23a41a883a4991f116414c813298930c246ce447988f223b44758d3d07c201b402e8471086a049c400850f11ce0f0c24486570cc635ec2e98c49191e0f5c47480af01a7034c6c8c0910271323e09c8091014a034c0438083191d3636322865c9b13104c1c346618cc20ffa69ec8eb08e210d4400850f11ce0f0c244865918da35fc1e1843508e2122432c863b1a7a0f5c474834d027202441b44d3d878610d423884890cae35ec624865907c2115c1a082ed0c99323e0578c8e98930c2c6c88df0965b0bb469e447991da23bc47583cd08e210d41f084891002197462f8c4911e211e459683e91b1201bc0b0823b09a6153a6c4c30b11da23bc1e688f1086a11c4244865b0cde19641f084570c9a0bb41a284cd0b2d2cb6475847911da23bc1e6843508e2122433185d30cb231b431d86571af60f84596806f02c235f46c64b2d91ce23ac47783cd07c2115c2388435165a392c6f88d9888f323b447783cd086a11c424486630ba6195c6bd80bd07c2362471f8e3708f138fe1e788e91c9223cc2418d9d082604ec0a0846705620e2428c85b506de38f6211846e88f323b46c488ef079a23c421a84710912197462f865b0cde196463686571af602f423c88f31c922c2c5848deb99d623a223cc3e108ae11e4474830b06a20d1c1cf84cd1ad314646f54479890636241f084571ad2133423c8d9986820bb41fd4479860e366423c4d69868e0c1c2108b7b070d312647688ef079a10d423884890cb231b432b8d1d017a0f844008e3f11e638f462488d702160a546bf8c7306763682624cd69189138f647783cd086a11c42448657017a35ec33185d31c7a239c32c863b07c2390c0378e409c8723bc1e68b2d1c9637c47214e4b87c2115c05380af017e23a418583a106820d2c1768c469c7f35f471f4e3d91de0f341f08d891c7e23cc71e8e4911d20f3c71b8e429c931474723c38b0712104c722c4670275390e47783e108ae0d1c2768e4182c2093c11d8c089c7f16c41588141020a338c46b4e3d860e0c2c474851d071538ee18583e89c731334276854f0476058271bc06f1b1a0582700c4fd0a2d36766ce838a9bf701847004da9911a0ffa659c03b060523162ed86428ed30f5c6fd463399660ffa1f0c76907c2239422280610c6623141d38d5511da0f644748801061202bc07e8da90c850f8631988c507c2052a678c1710b12132a319ccf111d60fc43194db781fa111c1a680af0276179c2f4866f0c8a0e1c20885928c6718cc0a5847f1c5133c631988e708ea36da319c8c5029623bc1d3876907b60f4447288e900c211141848cf111e213443194cf1918a052c1ed88e507a223a41848769088a01841d3880101fa02bc32185db19e138d602480728c670c9431980bd1af62004719c0fd1c6302bc23c4e2f81622e02716cd750b5e0ac428c8141071238ae32285e89c5311bc27f85169c4f0dec0524e25888203a46f34deb9bd6153268ac119193310542c948c58296231470a88eb1c4a239c23a8d6711ca0bbc3b480611bd223c4223880101fa326468a4e258a1e2312711c50f11cd388668181149c2711942d148c591de2314709814a9c3f11a423d4e1d987e0292709c8e7078a384a70dc0bd1a3a38666b48d809c271da4249845111ca018470948c591de386447283cb1189386629e814a9b13029c0578d889c2f03a42f14e158892124a295c4a906ae14ac1cf4e1391ce23942498b3b089223ac1778def185d38462b885a29c1f02b4162814118ba11ea706cd171b37351c6e64ce19bea33846cd4e0b806201ca704c09d06a932960448ca48c87179c32184789c0f37d46708dcc9c0b223c2d74e03805e029400980729c0311046f64dff8ae2))) (q (ReplayFast.packedGroup 6 0x399e22e848a9ccb041407f8756897b10e422387d287ff11d41ff44bb897a12ec2194e6388e20ffa730c435087610dc3da4e5f82a207540ae4e5d83b607845f84e5b8a1e14440524d9d9b3a122272cc1f918f1395e21c8e5588ea36a2729c2ef07f939462c98cf30911393e2b885730f3939362b885731371392e1548e438aca30ea720ce39055938fe04081ff038938e60f8811e9c6f117c22e86da9c47073c2544e1786160f5c1a34e0d879a12326fcc2fb01ee33a26f5c41d092536fe353833e9b3b1a5c32b4d819a0203726bfc2c705e135be22a84e7067d3416162851f015636aa1b1c43706c5325e28f85a8923308bc28f854c91f701a401048e9858e0b8a36ec22f01ad02a6035814901510fbe715838a815302a403586dd07de1bde16386ed993e0aa21f7c6dd07de1bb448c43ef8dba0fbc376877487df1b7447483ef0dda244a1f7c3ef0ddb15fc14782c705560b8c284855d03a2325c2cf43ef88e2203407e857f051e0b1c155850101d20fbc319806111f51b76474867b0dba1dcc4888d0511bd1b7636e87710e861d9c37a87788dbb1b7440488dd122e244c07e857705861bb46b789148dbb1b7437b4d6981fa313432d85db1b911bde37b880f0ffe35346264ce18cde373237bc6f70a1e313432b80bd19c20aa42b286de99c30ac407e8dab028211a405688d31186383446a4cb7810a074237bc92111c21bd662686f39c36195a378c04d1b7d1b7637686dd10191bb62b3850f0a121b7c15686e983a2002c00c808501f204e236fcc3b04b204e400c800d01491b764908cf711c11aa607f8db88d4f00d465f467b89060b24200c5b3055635d427e8157084632dc44743ef88aa34842cf86f10de63602178c28d048a0b8a111c6630ba6035a08dc2c5191503762388488815301ac0a480a8815731742d440a980d623a4353811b0ee6244447c880b01fa19ec46f82cb123a385c03588df079614fc14780fd00c20fbc37686e9058e0aa415582e304a2140411180e90a2e18cc08b835f08be175c2ec85dd01ba02f463685d10276100406c80a901560bc4003467b80c219ec670891a8cf7202c33d8cf7123919ee2bd86a882371a9c474806b02360b2c36f876b0ee21de41e384710cf6196432d86630cba3674636866f0ba6317c36e877709a235a236ec2c70dba0b8c11183fb0dd70c742a746df8d4e23a4622865b0bb61bac40488f701fa357236ec28f1afe0b1c09c82e30122088c06c411b91d2046c3b587710ece0f1c23884890e86195c08280bd1a6a1d9208dc11b0dba1b7c6228deb12291b7e62686570cb602f468e86df0cde18d46fc8e2310051b7636e891511ee23740308e068dbb313436e86f4823733fc622865b0bb6046c3ff880300c237d208dcc450cae02f468e86f70cb6176c07e8e2300c2046a711c8d91c3223fa6fdc22f015a035a6fcc3cd1bf5367e0308ce189a2338269ac2bf191702b40a046a780d61a9c4748c8b0ee6202c07e84551236244420f8d3511be0b2c6fc891c9a6b24443548d059a0a2472354cd7505ba1aa2645c41f1a6a1dc43a18471189a195c32c80bd1a3a31b46cf876707fe03946454d9f9c3233f43bc4d3588aa34d43758809188a03f46f582cb122e15c46cf4deb8cae347405e86dd0ded0656269823b00be0652645c41b08320b1c155846f1916141c0e846dd8cb619bc32b80bd1b9a1b743ff4d358836106462286570dea1b7c1638d0788de0aac377c507011a074236fc6df11c51bae1e68e248d4f23a40358d350d4e341c3b98911123a202c07e8d0511be1bac37782c7055637ac70bc91b1bf315c470b4deb8afe167c2808d8189c233e2682c80b19ef03f407481191a0a175c22f80bd1b01185630a861319ee1a6e34d8e189a0f01ac3538d3511d2341c3bc8771189a1d0c32b8d1d017a38643b3865d18be0f346f587770ae2222a69cc03918f1341e68383cd188a196c32e866f18be34e448b8deb122a37c62b885929a73311432c8c6d1a7137ae2bf8e390b3d367e2f588cc9b2f13942544d07988a195c32c80bd1a3a31b469c86f7922e237470c88088dbf347405e89231c32203a353cd3511d21a9c37786eb1b2e1aa616f88cf045e2ffa353c6df0d4e1aa46cf46df9a0e1b9c3728d9e8dbb0b2c07e86f51b9a1b7436f8d970562050405688c28deb1bdc37a8d9f8592365e6ba8d970b6534d647482dd05c234d46ce8773123a202c07e8d9f11be0a34147816119ce246a6cfc2c3180608ec15481610aca0a5c2b64d9d9b3a1dc448b8c451012195c32d80fd017a34742ed811d1c32017c46e828d02c1367662686570cb602f468e866f1a0e1de43a18e190ece0a3414781611a7a1dda69ac2dd11d235d42d985850b0234d437786eb1b1313f42544d3585ba35d42b785b1059634d43b888dd122a35f66228d4d99e6373269ac471189a196432d8c6d0cde0ffc2c980e90eed34b602f8c4099cf017c69e868d19be0472332c09d0271001e003866491e702bc722838891e313b42cf48ed815e04ea474c8e90ee2110448848e9887610d43b948e784c22f2a472c6310bed235e29a853309511b8e290854a87c302bc6f9406b80d6051c1f046e19b1204ea26ac0ad1701034e2f6868e80d70f84069844f07e223b4079856b080e23c421f86e302c21b8447283c9091e196c337863509aa34d447282ed07c2) (q (ReplayFast.packedGroup 6 0xad407e8e071b9a1a0c34780bd0c4a345a150c2bd054211a44404d178282031416b407981fe046403c85d708d2347468b4c8f88ba323a78ec4751b713c6e2c4831118f93c6607780f70041221e22388869e2f15c415e82d71ae6186c23486969e2b365c47dc45107aa0c2c19f8347006a23ea789c2bd1bfe11a46d54f11817a347409f84691bfd2aae2238aaa9e1f15cc2b8898a9e1b0ba41f9843287df00641fb83ee9e170c0c5f14f09820e038a783c10900b53c161ac808e9e0722bc45e8f018ae2223277fc15902aa0a2277eccbf06813bee024802f00e9228e11c88a2951f10e42c94a8d951e2a3421945918b22102c2cb4ef98ae23bde28e8d6b8b52357c5e04d3d88ea10e46b546278c4e34f26b5c4d105de35ac2cb488d888611d4177888c9d37161c2c082589cab111c0748e549ca711d47294d83888e360a703c4471c0d37162238d3c9a2710f46e248b78a02344a44cc899116d2b261628ac89a4b15dc6924dd988e2376269ac1051a6937d62238df48de306743784e9989723a62748c0331d212efe2238bbe8d0f120c343415d829a05726fec449080d0e1628e83850b4d121e24383c70cba317c2a74cc587e233126f3c46f011637f262cc34d18b12eee240871e965f10fc6f34b298a6e0e9258fc4731d3519ce58f8b2f0ce62eec0c68b289b9711ec6b7c41502791c8e24183f305d2161c6e5471f85d60fcc237471d874e35bc287871d07560eec38f471d8e460ec438e4e9f88b60e225f1c44f1d3d2f2631e865c965f2c7c5978bc903062f8a6b7c2e705d235ba77ac1a91d7d113622684069de711641f982e90afe372e08584329b03360409e4d1383d6145a649ce3905590446088843295c70f5c6494ad19b9604e2567c4e309512ae624088cb100e02c43fe48cb815e02b446548f5890211fc47a890b076623e247ac3b7079223d2558c45d08d2344a30bc4670c2d2ab65588ab915a207845564ab983ae2ae2558cae31562076c5674ef18012004c052430580760c12777c9d3077e271a776cac3160607845774eeb95aa076c57f4ee995b2076c5814e95890211fc74a4ee780ba0362772c48108fe2c2c74a8a80950b02bc4b04a6f950a079c5374ac595022b145814ee39c720aaa770c1d105593b7e0ac8157055938e60428e388b4b0214156414f829e1692676c2d719da16a276ecb2305ad3b6e0428e409573075455c4ebf8072057a75ccd11189929ee25f817694ef0b3c1544a7395ee29dc53d81e114e52bde57b8ab103ca2ae257bc1e303ce2b8a562c1e715852ad60d18ac494cf2ad4533819115ed36b624c8516958f2b7c563818115692b1625f804d02f52aae07e8dac94cb13140bb4a6380a605d2530ca61158a29940c18ab094c3298c0c0818714c1298e531818d15552bae057893a95930af4161892487070e0c62b48bf9d722ad456f817f0302063456388bf14cd2afe0268178917f013425f8178917322e445f8aab031e2b2245fc18903022afa45ccab115d6061456248998902120c44c88b911411fc63f88ebe9173120424188b89133147c28e8898916f120424188bf113a148c45b48b98a4222e23f8c481016202b43f84a9581762a5245cc51f11713b660b982889daf01147634ed5833a3b4e02684c502f105b6022816c9da3120405d4ecf8902120c29d4ecd89f2071a765c5430966136a764c04704323b1e25b816a9d8b195c06e4ec385620aaa06ec43501b93b0668081409d7f12043f480af11313af629f853a9d77131465d4eb995ee2b7c0c78ab49d6f11642cf4eb5804a30e25e6c50103d6334a5d3c02918712e765ce8ba704c22f325cec25d04b62e72759c5230b4d3ac629083b507110386070827d04b13abe2978311073d3ab621e848e9d57028c09c4ea9888613446244ea7806a0cdc1814ea58a0207bc28b4ea389a613444574ea183de32aa2d1c5710b453a7e07984068803120c2004b27887e2c9c2474e9d98be1972593ce7f0cb92c8618b84ee854f055c0ac82a6963f2c840c7818903262c7a590cb21032206145934bb79d3a3a7c6004b21976e2c8274fcbcb03ce2d8274ece9d17b6078c5b34e9d83c207945a74e9b887e0f047284e998aa213c274bc14501513a561bd83e89bb310d46ec4d81886a3602749c3d109252ede0c58bb69d23069c0af417d898a05f2747c3c3079a1f0a746c43f09153a2e1c48e8988b61222743c4eb1c2d3a1623984889d0711041e48061091e350c6fa4e81807a01042034dd3820a15cc21f82c31c6e1bce379848a9aaf10fc1e38dd31aad39fe62f854a88c317a432285e708fa02bc184841708c20e1a6cfc4470231351e2238d9e870b11941c245a38b26351c2d14d638896358a73ec4ff06b900de01b803b080d35266da8d489cb300e472c4e7b810602e273cc441091539de27585609ceb12842b64e7391ca0bca6e8c2970ddb0b743764bef99ea122a5e3c39907d12f061a68388977f10e422187b296af290c290896e96a714642d7488d911a0fea5a5c4a10a2d0fbe1ae846e82870fbc0a14079820a01e46e84b498be617125a3cb4716962d245f781e716a52d2e0ea81e303c22d5a5a4c1db03ba2d7a5a3cb47178e2d240ef8bbe968f2d2c5a381e517812d2e0ec81d7169539c624d856c9cdf13446584e6d8016006407c44bd887e12f2735c0fd00f236aa734c03f197d) (ReplayFast.packedGroup 6 0x1f4c077865505520ab471c82dd16c91cfe04a81c1020a15cc2f1c0e50bc5070604a81c108e61cfc7278079012a070439f80e508e61d8c2b8843f17dd1d8e67182c7087e0bc415487630a22094424587790cb2056c3078264969f0214052473f887e0394621865b0bb6361a37bc1cd0555070604a807903821e5c163858d0dee0bc41f880f70ec2058c2888773012e056c5a78ac30e7d070603c835f038233f42118eda838301e404a80fd01ca07040728e838ae2200607e85e28383111c4dc82c702320bc415485d9117a1444128860f123a056c132409580f20254741857303821d4c09c8e0700be01843fa884f048a14444058e591caa3bb443683f1089600dc39fcc3f1cb507067418095038201e239ec0bd1a690706082857303821cf43ef82c302721854134825119251cf616488010a621e1c05d82bf18e22e420e0c67b0382338434d41c18ae6099c1af873f0e7a395452881390ad2381c28485111cb2017402f84a90dbe22f426f82a9048a0b740e0469b8bce1a6a546c53115192f0e5fa8bf103c22f0a771c2dd18293a0e04a8ee31d061e5a771c09500f219ec741835f1c9a39544d681390ad2144436f8c929c0b3c945284df7869a02bc7164d4386960d3434389a4812b0eec04a4c418c760d92546c68706ae3812400c2c90b65170669a878c877710fc2e082218ae633d204ac079044202545468747087e11cc3a583bb0912196c31a866f058e0bc44008740951b025403c8221087e11cc6a18c41087e0b2c6218a8d10a9350e21f8473105231061e18c4300c2196c620866f193116961308bdc812b01e411085a51d060252546c57119e902563c883bb08e60252459c43f08e636722d2c0790b4a08841658c430cb6176c07e843f023a01841638c430cb6176c33780fd087e360c6f882f1116516961108c4301fa11cc1e18c410cf6196c33786590c7610fc09c80910b2616442b88d43132908862d282210e8e0b2c3ac882d8ae210fc23983c31ca108862d2882d1dc633a4165844b087e11cc110843f08e60f0c621865b0cde164c2c8856f082a13346968c410ff60174122828d037e0bc470b8bff183a02ec14080c506522a32416c43f08e60f0c6218e250cae196432d882f1af618ec33785db089633a417685930b22105420884cd023a017470b8df710593c9e63a8db28b4b1694741c2c71d053b8e2c686f68b4b3b8c6fc835f027215a42888e5b0dbe1692771c4731dc6393e1e18095887e122c32b80bd0cf61e7472780949e03090c1714ee381fa11cc21f848b0cb619bc771843f1be13b8e78e867b13653b6e24182c90b6630b423785290a620d72741cee3027139e604b8d15815a089406a4c8b8a6236d42d74095812a1dea624c0fd19152b462b98e5489af10fc245865b0cde176c68a407980f227b44218e7918922b4421f847313920eec244865b02160d7c6ce89e709ae2f8a568ce7900f227b44218c49021610fc239845715a20fc41e1848b0cae196c05e8d7b0cde164c2b78415082236cc71889de95a301e44f38e7900f227b421f84730916196432d866318da19bc2e983ff07f603941768591099a115c4f6835f078638ec02e806f11522b4411489409c770d1471d83429893261c21f84730916195c05e8d351281135e22780f31e160bb463f8c490266135c14888a89cf301e40a54d4388e60eec6a14e45858a25026e1c5730b2536761dd82ef1b8612226a6c0e51b0d30b62418c95055522c603088b0982f0d2c6234079828a01e22e0c3c31d09133e2b9888a839307dc052407980f221d42398755088e122c32d866f088e19ec6f8887c80f3072403c867b0b8101e60e4867b00f2296c4de8d4d188501e607e84470ae2133c4da8615058609a403c825101ca1cee1568edb0271133e2b88c431ba6195c68e8c17058a24c20e4c1c91b3a0b1c154825504a60aac16584cf14b63c9452783f11bf2112c39d827104e636cc52289710a760b142918c2c8e771cec0ab8971058a2bd42378507011a32d2267c0fd088e0b2c62186570cb2196c05e863b0bb6133c7928d8714aa0394674813905da02444bc80ad1c8a311a6cec7db08e60b2c3f18571087e122c32b80bd1a3a1e24162847b18a311a4056813e839307243aa887510a2314474188329a870c741b64c5183921d54223887508e621441dd84890cb619bc165887d0ae2314260bcab108f507260e4867b0b82305c50a89b500c2381a60bc0fd088e11cc73c865b0bb604740308a1d1ba626422e0c7db0fc6374c3cc451b9a8639e20e4c2cb039228543db8a1d099f110423982218ae22fba0e4c3bf039108763f18f010fa9072622182c706be0fb416581c901fa018408e8b3b0bb601dc32d828d1d5a305c4b882c514b5072622187db0fc611cc75685710cae02f43c48095858a02b46ce8469027d019605683c5045a0ae46b882d7081a105408281030c36187c31080bd0c1619bc2e8813f0b2a356406a80d7026a134c2678097012a01942e085f90c0605b4110821d0a3607222dec5211e4616f42a54f259caa105478e4ced845a15c428f82bb19d93c8e2908bc09e43002400580b49a1b11441ea8d0c9ae302b415c8d7102812d4e30f86210cde317c2c9854b0ade2d4a644c2bd1e2e10346444f1f847208cc0b04f139b261652443c571110e02f468e8f129a2f0abc11982d89103)))) (q (q (ReplayFast.packedGroup 6 0x395615e822b015a0b5c788861a9c230504715869c8c7f110c1f0863f0b250c861fd864f18da18dc34283209bef321c2c94db78f3201943bd4c4198821642555c2bd155530b661682ab0a0f141c1ae4d9f875e31aa664c22b01a9310617684cd15c52ebe671877f16a61e423cac7850f2a2d4e11581051ae12aae15c878c921f02bc2de877c910302bc06a469d875e0e1a1f0c3bf069a0f8223cc2c50ef90a8e23f835f088e0a8c23c888108a2359c38f890f1dbe124c28683a7111e35d4158869d047a24ae5a982d6910311e415180fd0eb63cc4440869d0bbe249a34ec8810eb603f4798858d053e1a74498490f88fe23ee28b8e2909fa228621185ae8d3b03f47988f4301762e1c0578881125511e6151888701fa3cc434e82a301fa221c4408f31126a11fc1f8846f08f2111c15180fd110e243c673823d078a3cc476f871f11422aac07280ef1b3e20042eb85bf082202f46bd868f1c6216444b384cd11f52aae23f83f108de0d2c6fc81391bfa024461f856905da31d45558967015e36dc06a845f18821732555c3571e3612a2487c4791ace0a8c07e8f3112f1220e1748cc888f30a8c23c80fd047a3c5c79885df12a111e61518887054603f4798869d01fa0d7c1b680e51b3e175c6bd80bd01fa3cc444184790a2225e223cc92111fe0efc23c8e1507b2243a441c5db0c3e345a34ecf2512dd0a8e441845105461a7424983a707aa03f42c6856d1e8e158c6fb469d8546220c228847f06be0fc4237869d092613fc1ea83ef06ba195404682ac8d3b11fc1f8846f08a2161c1668f3f0b6a30b4155850506b916f61e2822f0b790a8e1518aab1106114407e835f175e15c434e8f4706160f5407e84471002164c072868d0272337c08e805d1dfa00ec1a0469d878a1a725d7cf2513d50a8e4418df907e211fc1af858d0e3e3b7c2378e111caa0ac415582a9011a141c1ae8ac904aa094c5d78f15054538464418e1115553a0e15f89449c230f141f8847f08de3b7c38f80fd1c22039407780fd1b3e16fc34785d71af602f42238ce71002165c4568411099a38cc4f188fb86b223ea708c3c507e211fc237834b027237f404882ed128a02b411780d50b96173405e863b0276117c1b2469d815e1a72555caab110536fe69a89449557359c4fa8e451ca9220e5558edf08fe0d7c2c6875b0e3e0a7c57c8c1508de13fc4478d750b5e0ac46df8f251106260a6dfcd491c2a0e441f34aab9b7e384479289c5155627aa708cdbf01fa0d7c1b680e50bbe3a0c4e64dbf81fa111c7928dbf138a27ac0308571050a04726dfc44706be36fc2b8836d01ca20026dfc0fd13ea27341df80611c2a04741ec85d713c602f46bd83091c652aae26880610ae22aaa1b6c139089200dc1b642a18ae20a8234ec51d1782192432285ed0d3a04ec2348e109a1b0f5418584511b7e34327a4cc75196236ca7a3cf2513b53d1630f82d698cf029c28c8c669e8714c41ec8c8509251da64e6876913c53d062c385ae9e7f0f5424945df888e018426885de9e7b07545ed4c95992a1a4a77cc2bd056a26e269fc2bd1df118561678d3f0c293cee798892e910715cc07e8dcd1106200279cc2b9056a24ba79bc0fd1e613cce4ba8f31845635c277cc2b912e9323615882a904aa1c54389893f058a27c42c385b50556141424183f1185a32342374e558ae2111c7984bf98ae214645fc4cc593e20b1449f4c0f99c2187a5e9c28d029519de2b48c528a93164433b8548975b31d46624b9d973a2f4c607825f17592ca617583591a1d128e24e82e909460bac594428d828a0a32702c4391b5130c60418bee910709744414bef809202d2146c14905191d7e031875e8c9b010465f464189a230c225ec64d0c810a3614684bd0b1a1bb225ecbef0cf61f7c14682d1012a12f42b887870a3e0b145fccdc10b512fbe5fc8bef051a381416f8c189c0b15c41628e5497f30a3433d8e0497df0b4404a8bf917de2ffa5fcc67b17f20a341688095097a3be230ac615058609a277cce4d1df234cc798c5930d0602f468e8e1f1b553be677c8bfe97f30a341688095058e19ec70285711caa08bc5fc4e559caa25a277cc22f12e9371602f8aaa996316242c18c52851b05241464adf89a23cc23e5c0fd1c1d05de0ba817700ae131a1b6c3031bf90a1e0bc8057050d0a361b680ef0f960a3416e8ade851b1f2c146867b06da039416880951b8a1f7c3b08bef0f0e0f1426982c51961371622380fd100204642b885bf117a1a3c6e247cb86da03bc16880950a7e0d7c3e588b716ef0ab415582c70ca91f2e168809506da19ec07780e507e223a43e58adf8caa0aa23e5ce4d056220045f78787078a2b7c0568bfb08de2ddc1c987ca97f30b145fc4cc5861e33123e5c7df1df21f2a1b6c2d106da0252699c2c5058624ba5d7c15904a632d21b6c1390a7e0d7c799851703e20aac16e8bae86cf0d9c22d836c975f39645d78d3318293cd62688c329e6713fc29f83f1012211bc1e28ee49e6308bc6584f2f86620c0a796c0ad045e0352795c30f00d20d12794c0af070d3b6e02480709d0b10e422387d49c9f07a45a7427f807632fa13ec27f04fa10ca67ec22f125d2fbe1178786941b106c23747638872110c50641c188963a1a04ac1c10776025239fc3ab1d0902560e0809500f21cfc2888773012e15cc13380e51cae) (q (ReplayFast.packedGroup 6 0x4146fc80f30c36058c308826904a22e7235cc321047210e479c892f0d5f15cc6fb469b8d5e35c2342cce306d518fe4b8853112c10dae1b5863f14320c8410e835f0d0a19e45284685888611d417783fb18da1a142c984151e6518fe31f836b06420af42b8821d06be19e43b185930d061a143378d1d18da1a6c23d89ad131e11746ad46ad96c22cc405f8b808c7f0c8415e86ad047215c41b5821d06be1ae431f87630b261a0c3428d1d1e2218ec23d80c10192323a35cc35f1e0619e445d46b180de3a1a357c4151bed1ab62b886ae8b1f10346fb43e18b12371a1b5c321043a0dac20684090b1e3be431c84571e620f8403789611d0e25d47988f170c8308f44b84639815e0d3470843e19e620f844ba458f88721034798897507c212f4079896887c33cc41f08f1686d70c842c7836b1df239342c98df70cde08f44da869b14b5189e1fa85830865163e10e845706420dac7268ef90b1e01bc2758e170b261a0c05e86271372291c08280af0281189e33786830d363c4405789a48b1f3be472685931bee19bc11c88a30d3622f21b5c321043a163c079836b14a239544b4436b8b1e03941ff86510c4a0c8472b836b0ae208ac4ba458f8642087425e86270b261a3c312858e8c4f10542b88f328b1f0dac282c22b07c308e444d436b9a7e0b5a190c21d051a0d7c1b5858f00f20f14190840d087227940798139012224fc056822f01aa172c05e8d35028232344c24321851a0c841b5858f00f20f1410e835f0a0a26142b983e10b25141622b87150e26161c16682a90b6a0aac12a85190a0a189c45384bd00de365c3408e3a8c4f134c11d86268b1f1c5438985110c82322c49f80bb00d636d41128b810aaa16ba1b5c28d043a0d7c4f885710b1e1ab44f28be301e60bb409c8091191a1ac42c9840d0c823c440a086390bda1a8423d845d08ca0daa359c1d31c391ac61af828d0b1e1ab44f28c8d13e21a0c3208f108d5b0a344f88571151e1ab43414641815a24fa2c7c28d13e215c42c7898487c319043414321851a271c1df84430e2a1c4c10e835f0d6219e44f2847505de0c841fd84d10c9627b46bd83e119162772358c28d138e110c10e835f13e219e44f2847505de0fec32586ad927e19f605682c51e2119e622780f31e1600dc09c4641817a34d449f463f889e03cc7858c7f0c290b4e341868f0c221894134825d05a50c8622183208c2b042c14881328b2f1324155458f820a185225ec10b00de0a44639421d851a08745e9436d815a1ac210ec4bd06da0a8c2c6821d0b1e18fc320859708a2124c1d3875b19021e5405d8db7053e10e415a8b87125602bc3e646419ace2eba31fcf431e36165e48787b68b1f0a8c1b684bd043a0d7c2c683170eb60bfc14f879505de306a10ec597043a19046b3858f0ae20af431f823d1e2a0b5c3e4861f0cde2a3a31fc5710f9a18fc3ea46418f761ec43d98571057a18fe0578a8f1e221a0a10ec21d0b2e19e42b8888d0c7e1f222cbc35f0c8219f43568d0d099a165c2b882bd18ce3224341823d1d0a16522cbc7d90fc610e41e2823d1b26165a356c7bb0f661edc2b882bd151e08f4643467d9ace0f645df87bb0f66124c2b882bd17f22a3c20e83a30d06029c7884641877e19f410ec641043919f618b835f07b2144417f8c27185e0abc1778770897b1ae470a86ad097a0db4151835f0b1a19f46b3875b017636dc14f8105170e3cc4358c0af0f0519f635986b10cf91ae6151836d0d5a12f435c876f0ae20af472a87a51e2a1e0a3d2ce551ace1e223b7c2a306da12f435686b91ace1dba35cc7bb0f621ae415e80af1e22144430d8d170ed51ab625e836d05461e943568e1507aa243e032877e8f4b0a8c1b684bd08f21ae43b782bd18ce186c64082d68edf0a8c1b6858f8b1e1f8a35cc7b70f7608f42b882bd0d5f0b5c78b861f081a366225ec44906da0a8c1af8317097a1abc1f384928d5f0a8c1b6847f0d5e1c7c76f8d488d5f12f422186790ae218fc2c9868f0c4a144468b876e8cf31f441f086490a22189468b8778897b0efc2218479097a1ab411e84d10cf20b5c1588d750ade3c4a356ce1508f20fc423f86b90d6e37942378357111d12f625e8641847a1344644858f80ca1e3225ec7e31caa1e2223cc3d91c290db6151836d0f3e11446b386ad09250db615184790f4a11d421c836d0f5a0bbc2c78f43097a1e8a2c7c7a5062e0d7c2c687a905fe163c32044798546385423c879f1ace1ab61ea87a9121e1e8a23cc2a306da1eb470a86ad0d5e0d7c18b84790cfb35241f34479862e0a8c1b687ad0b1a3d2c3d484d108f20a7c60f858f99f613ba23cce150b0e1df42d780ad0a6a0e642778b9a86db0a8c2b8858f0f4602bc1d7836d0f4a11e423a843905de12f625e83e086db0a8c2c787a3075e02bc2b8836d08f31e7c6b387a908f23bda1b6c3f10546163c3d183af069a11fc1af831706120db423781371e7e1ea428e84d10cf93cfe2888e1500d630f4284855f1e8d163e151835f1e7e1e947a6879f1a1a133415184390ae2163c341847918cd3cfe15184491e9a3cfc3cf4f4d85463d2c3d484d1078a15c46ac868b18be24643be4f4b86be359c1ec879f1c2a0efc3d282ef05fe30ba7a3c35d011a2d1a633c5711a3a3c4463385a89e37114479f4f15878a02bc77b4efd88be117409f8c5d1bfd) (ReplayFast.packedGroup 6 0xb1c15582f10a223a843ae876d0462056c5eb82e1179517ae1e4848e8b1f3184247428585f205140e0842d087e1214168853f012a15c46e980fd0b1e0b1c17885eb050a225a2c7c5eb12510a161428d82838312140a282d105f214fc04a81c10cf6143c3e344d787e212262408cea85fb0bf420341c1890a051416882f90a7e025433d842d038228a43b78509151110b628782f9828a10fc33d842d05f21f8c3c480ad058a19f432b8efd09150be607e8485028a0b442168095087e0be42b885eb091225642c785e3129912262b880fd087e17ac5d7896a85f303f4242814505a210b404a867b087e28ec5d78a550b1e28746b182f901ca292c26b845f09110be61a883cf05f1163e1e480611ba910b621f83cd091e195c3ce8145085a374c33e877b079a10fc2478657017a35ec216860b0cfa15c43ce8145058e163c1f88edf05561aac3c1848108de32541ac86bd1bf2112c7a446bd9aae1dfa305c0af1c91163e163842d0f3a10fc1e6848f0cae182c15581c316ee05143c28b2f01ca38e409c442d8cf61e7421f83cd091e195c05e8145085a19ec3ce8145087e0f34247865d18be198c2e986571af602f43ec858f0f7613443c6822f0a9d163e1f882c70552095415581450d7a1afc3c686ed1e5a1f440488481027232540e681cf18b6163a3ecc145087e0f3424786630ba61f6459780e502720244796878c96ef08bc05682c50a3e087a3cec67b087e1e74622865b0cde37c4622865b0bb610fc6c380e5079a198c2e9813901223cb467089348f3b19ec21f879d079a311432b865b0cc602f46bd866f0c6a176c2e98b771b0e039409c80911e5a37c4163895102720fc46fc844b19d20b9c2c9856f082238cc76f82ab12ce021479348f39bf232d22f1c5e31ac51e7633d843f079a311432d86630cde176c2e98baf1be2361c072813901223cb44b746e98a021ba22e0ce6d027110b62e0879c80b710b402d46e18dc223ca686c62b0cd123ce1db88f298e702bc7234b7780c237b239ec52f0a32152a376c0ad0a42391a370c413071514be1a883cf11dd122605783b701fa10fc370813b1476179c05e84890bb6195c18480dd143a29546a68d62891317a405e86450cae3a241c341c189021c7c28485111dbe143c07e81c1074e0f0c1e48a01091211b429786ed116a360c2eb80bd1a191bb61228e768a5f120476f8c73189512262408eaf1931070607e84810a2210fc2c681c108e6122432b8659017a18ec297846d06962ddc1b4809711a914be240871f0a123b7c2378c9908420fc42978eaf0dda0e942af82e3014e0ac40a041c181fa1204288850f0b1a1cf423681c11a1b25745bbc0ad192a3b0c0a041c18702143c21f80bd0cae122422f8d0d03811cf6240871f0a123b7c287846f19320fc475786ed1462157c47480dd1342257439e8656951311ac1ae83ef011a2dda3b7c5110a1e241c4ae80af076e03f411280bb0ede04ec69a814108be26841588d2d05e222d23b7c5e7017a176c32b8d8301ba22d4518824507e22a2423741c1887e03f409d85e7017a176c32b8d83091203742398a31145222d43b7805d00c207045004d0d815a257265ec5af1aea14641588c89027e117c23384891b1a0e22370c3b708e6122432b80bd1af61b8264ccd530951323622f84888dc30d3405786e085f30be46b1813706fd32262f480bd0c8a195c7454c878a2215b41fa8c738aca319e64a82ac98c7396409c4b2d965a33a2627c25301c5306e21281091a9d2fe61888432899f25fc26789d097a72cbc4c14bbf8a1607425d7c47101d2135a5d6c07913a92e7615a8a5097370f1c24747138d061c4c346451b9cd6361c22f851a970f0c0c2034a8f8cb619bc2c84a5185720af449a49a5887e2692021c45701ea010a4d2c61b0c461c4e68e8c610e2524ae15788fe8f5f01943d7490f887e13aa45dc03d02c5229e15c8d3691471dfc05987b086470c241d483228c9319242f6813a911b0d5c1cf47c99c8a27d23d2c9cd058a24da3cac88f08651dbe07e8c6302751c5665e8288839708540e547139cce37fa37ec2b5020a35ca35ccca101ad1a7611e82d48d0f0ae44b742fb987e0d72029c0530169010e17d8c7f006e3a04021468585f22f8a2cac42108dd163e6fc8bad1e3113ae6e186830d1a02f46308c4f08be122a1cac6190bed0dae21f8e508693103464c43218906161c08585b5072a10ca169c2b91ac10a3611c82d6843b0eac6ee41678a623d02032c21d028e0194190821d051a0414798816706be19e44b44167856a059a146c68509d60c82135c43908ea0fea0b3c1050ae610e423a8da905a6164a032c36b00ca1a1410e848306420d2479c828d09d60414798889b12d201bc1f88df901e611bc0b38233047a233c288897082cf041479886fd0df60b5c6fb861b081202f43088639028209ac1348961014e059c128830b06b23c1c784802089d70a3479c892f1e7608ac2c7434980ca1a1410e8457064210e479c828d1bee164c115823d0d06226c4978971017a01bc08284eb1c2e2a140a0428d882a15cc79d4065864208e4342821d08ae0dac089828d015a0ae46b8806505ae10342098415020a26d430d861f1a8635ec337869d0b2a269426685310d0e0d641eb8e1717de0d22146c321047205fc342821d051a163414e86b91e7224bc4b482d70ae6))) (q (q (ReplayFast.packedGroup 6 0x15dc3798ab108be1b6a267cc4d18de1f42253c5770db50f4e1628eb286cb005c00e82e9016a0e8217ccd7b017a02bc0a0813f0826376a16cc0fd028109ae240835107a616546ef40d385b2034c17c813d19c60d24487843f04d611cc24586630c4a0b4c21f84730916198c3128931078608f416b82b105520d942da83678a322c9a1b2c43f08e6122c32c863b0ade16044458c3b130224b2135c99d12520f3413588a6869316340adcedf09061c7c6a48c8681a704f416c809505f2034c671843f090a133c239848b0cae196432d8663017a31b433785d302b6370c1ff892501ca0f0c09c80911e5a34545d6851100d5034e76f84830e3e10fc24283f10cf203cc1768d4908de2eb41a580d308e60f042458bc90691034e4bf872301a6370a1a4cb2d02710bb624183f108de3b7c38f82cd1e8230b42b488d684d734ac247413d86ca0b6421f858d05f204f427587d904d61da42b684730aca2d2c24582ad055219640f882b118da1f44470426b887e2f8c07982ed0272024413584730916196431d83c306cd09ae21f8a3b13420f3411e810b0e2a123a09ec43f05b20d9417c8713094e04f43b484730916198c312865b0cde196463686571af602f422b888311161054208826b0b220bb42668ae307863cc47188966827b3b7c21f8be301e615a4176813909d6024429584730916195c32c865b017a18ec3378593069215bc09e810b1512367c7988966827b311c5288467027914ae21f84eb17c60b9c07983f108ae268408584bd116a08e438a848f074e0edc514848106160f842954715887e196c331866f0ba6164c178856f151228a2389c7d906c919f621f8712894f3b7c1b282d9012a163417c86790cfa129c2b683f50ac615945a582ad055207340f882cf0272042c094812b1a1e2bec38a467d8cf210fc33e84730916198c312882d110622cc44048839a2e144448b467d8cf219f43b4ca3111161054341cf3112b919f62b8888b1caa25521b2c2f905b202542c684851dbe0d945d6868308ae19f42b683f50ac615945a582a9055a07340f882cf0272042c09380f101d639a46d9888307d20d0233ec43f17c603cc1768139012219f423983c109162f241b34683890a2eb433c8afd132215c458f436585f20b6404a843f1666115c33e84730916195c32c865b017a35ec636866f06ca164c20a84110ae227ac1e18e3113c631041354365887e19f4239848b0cb619bc32c863b08ae0c5c76f83f117c603cc6fc82e705da04e404886830e0212f40b18591099a2d8c441802100ce385c1a380bb074e164c1b28c6b0ae20d2c3b44b63810a026c61f806b048e2ab2341c43f08e6122c32d866f1e1e164a33ec43f13b215c42c9867d0d052cce17c82d9012a19e457e8473132215c41e1836a932326444e64afd8cf22744626867d0cad2bde0568cc895a70ae40a0402389060aac64a84c9084616d2003c0d501ae008c0034a8987e2113c6d98678932322cc4f5467d93b219f449c498189060fc45f189810271056e0ad8982930311bc1768091182d1c8e49c8d3512fd165e15a82d685b3165c16c8485012a052c0858981025204ac39187038b0e3bfc1668f4105520954381828a93030b642cb8313862604e24acc1df17e1238621f896f04561a6a46dc23301a9165e2cb80950b1a17ae28781d08b1f0f342c7869e83a3142c28a856d07ea1594156824b03a2325471c800b011212045408a9f18f22bdc46541bf824e06fa2cbc2f90b2e10fc342850f0fb223842f586850fb223845f182ed0cb6198c46d86250a2a345c49048e1887e287444086bc8383070409c48db878e3aa246cc0911dcd220632d866f06923cc44a847d9887e15c415e87d90ae210fc67a47d9891611746e0847a8fa304e40728e628f3b04e407b80ef07e23b7c2b4840508060dfc704846b05d6008463a8c550b120c54219478d87920f344e44785876e276a3c1cafd03b62b4a3bdc09106ea0dec7728b0908dd129e253856c8edf0fd42b64703898a3152189cf41059a0c4a2cbc09505f2165c2c68703027203c4287851518f215b403583f50aca0ab41258a7319291c0e17c85970b1a02742b685651c811c061298f088b2f2f8c079837d02710c4e051859685f302546aa42d985b2243c17c843f06261af61e6848e86270b6421f822085f30b646e985730a1e02544fa84831116279c1f8846f06a2277c21f83b705f10b6628a83130a1e0b642878313090a02540a580e5026e049c07981290d7a0f3421f848f0cc618945978d1711b91af647089af055e2cbc59980cd16c50b6621f82d9079a123c33185d30d7a04e404880d5014e02bc21f83cd091e198c312865b0cde345c46d8c691a26236216cc6bd087e238415782d90c463184626848f135e0f246b189908627145404a850f130e0f34242814b0ede261c0358237087e0f3424786630ba61c0438181390122027405080d5015e26042408351038211bc18983f700411dbe07280f317a51d761a886bf8b2a0e92216c42d199d0c4e4c3806b13060f3411b8c4d0cc619742e98c5f01b2035405380af13020d441898c691a4613444be46bd847a08cc47046ab879a0edc4d3442d84962bb217cccf5091d0bc61db8880850b313432b80bd1b7d07061f8837317c5056e69a893c812b1214168814505f214fc04a81c11ba60a142168793028a) (ReplayFast.packedGroup 6 0x1ac1258101017624ec11b84d48207143c4c489f3079a29445694007800e14640508103026a042c09d850f0ad615fc14a853b050a0ac40e8826b189a20b4501896f14aa284c22f822b015a0f3409f85e918be1cf2135c0070a32040c05081350276143c2b5857f052a042c14282b103a2198c312851511121a1a0e8c2650c36195c62686ed12d608ac16a82af0a2a244a09dc0a1028a040c09d8934826b040c050814501a609ac4ed4103800e1464050814501a6040c08581d10a1e15ac305857f052a122414282b1081e04d44f58945189a02b4391440f8cae19d4626882d13ce24f44e283cd045e1cf209acd1d0dd2169c2d4893d026a2502142c2ab0516131467241d193ee2b1409dc48907e217aa081c0070a3202840a280d30206143c2b5877b027627ac142898a8277074432b8c4d0276260c22f845d05e3041425341d19a3a2bf43b485a70b5204d61e68469082a3602081c9f713122b1470d84890cae0fc462689e88203277c4f383b711663b12003c0a1028a1e340e884590a1e15ac135810b0afe0a541788481091214bc3ae8421014e1f246ef82b1074e001c626882d091a123c45a8a12800f0284085835f0cae1964331865d017a347463686250ba6317c0a0813f081a040c080845f08d204d420780070a2a1a1c11e82d501ae24ac02e813301ca1bac1fe468792f2248411588e0800f1cd439b8a55047a001c16a42f18ad6143c1788c4d0d0e2b8c5218a3f0ddb0f3470688b5091d1a1e15e868685e3143c32b86630c4a0bc43768a4b114e259a376c6ed0dd222244b146e9817a314437446ed857a0ae44b342f18cc6174c32b856b0a1e22cc15e82b912de10d44bc823d05e20244267426b8ad6143c376826b189a26ac5718a43134628fc2bb81051c6e38324d5c2b5057a26ca135c6570cc6189413589ab1482386c4448a4a948322244d349ab856a0af44d5426b8cae2e7445941d18f1a02840a28935091209ac1f881d0926b02840698935189a20b452082bd163d290652b8685143d24d605080d30cc624d43128a4d026e03cc5208435099d29367558d17121924d632b88b3057a24d24edca4d13b61bb6376848893b7276c32b8c4d105a2c7e5718a090d0a2902571c0af076e1f44247845f08b6102409f8e2b1e51276e45989da949b0ad415e89be93b7293470d89a88f1b02840a280d315c6143c2b5860b09021224297875d084a108c3c680a70dda0a543e482b10e46313475689c48e4702840a28657017a3474391813f028211a420a847b128a1454117824b15b91f26155828b0f0b02240294723817a27d43e48941027e11a437446ed8e2629da305c56b0a1e182c32b8c4d0e46279c4f589db0f0a117c22d851d091e192620686488c1702f468e860b13c6277c49d82c518a2349a305cd7b017a0edc45987c90c161bb44a24afd93ea386c4c34ae393ee2b14244852f08420fc44e58ddf13d210f41bd84ce958b27841db8ac515a7313475689e90d0a272a562c9e10cae22cc16289429563117c2464aa9857202b45494007855e001a324c0af0c920e22553c0af1d3e1b82544c4830b6a0ac424484210eba377c05383a71d821232370c0af076e1f4424682b10cae16d405e8d7b0a321b820a1cd75056202bc1db8cbd081a10247168467028529ce05e8d3512c9294632b80bd1a6a250a501cc4d1c1a29524c8c23d09a904ee4f38769079a04ea4c0ce1b027524d615c897a91c30abc16a48b5881a102c71b48b3876e0be2441c13f028211a4207482d87923ab23e8c3b7091a0be432b479d856a0ae449a477b95923a0c4c5476993d6386c4c14723989a1e142464715887a10d450140a18142121433d814a8bb3095456744e989d2167a050c485014214ae168814a84cb02f468e85a70b5211a46b74263857a186c3118b231a3a3184733840e814312140a580a10a1e098c2ec852b0a2a099473682c7177e0aaa132c1370a2a30f42b380a91876099237ac16303f51ba668e80bd058a103c08d45d98142143c09c8eab0a561ba42ec87690fc51ba616386e9055517663bd83cd0bb1183e2be859e8bb31f5437a87988a5715ac131c0d304c603942958d090fad14ae069826301de14ac28a83f1026e1ddc61e879d06de2b14237452b8a2a04dc3bb8c3d0caa0996154852b05be29ca131c7e1079a04e475580910eee09943eb8263189909963f083cd1ac61ee421e8b9b04c7198c2e98d150f1504ee32b848c822f34d4680848c803f007c00880f88143028409b80e50a1e110407e80d304c6045c2b584cf14aa3514622411781ca110407e8a5f079a311432b865b0cba176c62f811700c2287c4bd822f02761cf45264263814220b438a8515090a052c09b80e5088203f405485670232146c2ec82b10c1e0aa41288c3b04ca098c14781e716c914ae29582ac8e2b143c050882d026e110407e80d30e46195c32c80bd18da1f4438a488189c2167a416c0ef026e039422080fd0232146c2ed82b10cb6123c1d382a90f3a19523b4c3cd0ef5028609c8eab01421da463c882d04c22c0c5808cce905b2b0c5608cce8ed32aa45538cce8e47313424783cd14a504ee6bd80bd016604ec2338eb08e2b046c4b6471387ee0fd412c45a58b4a309a36dc9a7016624c21c2c5a908220e122cac0b315a50e1e6c683868a5732541f88e6d023d13ae22080fd0586)) (q (ReplayFast.packedGroup 6 0x118e11581b6882f0adc60782d684d709ac20b846311d929ce2228d4a918b02bc1d9830901fa23144904a579d0231e2528c80d1ace200a526c33b07d926f664f82ac937715f426e859e864f11cc1934495804e12524dacd3102b50e2e030830901620ecc06b8d95071526be5f3818f17c123c60b08485036e089c1ec80bb11e2232c0588806934f00c407c48e181d223824d2c30d134a04e4097827f068926960968681068926763b381050e85261e220805f04520edc05880d70b9617446bd865d1d1523c60b08d6700ee35e458c48e586f23cba1b9c03b06e63872419c1d31bad0496025812500e11f460cf8d508f33157428b470b806a0c0a341c1a5195504f64308683027a051c51b4325864a2482341c7c701fa1a0a384c2bd04c90c067858300871317b435085e90c8a02bc28e83888ddb11542bf829311e11b6e25782f511ca057231ac40b0239173e1e58dfb015a172c2e780bd0c6a0c940a046178286172c6fd45798af60c1c2b3859f09fa2b3a281c0f3089e04ca16ac22b05a9133e11589a505ad12de2b88702885335dc08a437f815a0b26162813e82030dfc080857b13760b240a389b501a620ca164c8330592261c2818798820326f441982c9130e0af4080837f085226ec25b89af08e215f421187090e161f444d3868919f110a60698101936a0b241bf842908461c2438581470f3204044ce82a3137615f42bc8c531c5104061bf82c9130e040452b437f906629344da837f135e12de2b584b686ff29344da82c9130e0fe421a847101a626ec2b386db137a0af46848c4d099e039432c8091060a396431d8883000e1b7c4ce837f0c2d1b6e52689b501a626ec2b387090e1635d42d782b10a32235c36d86ed134d185e1b48c8f0c2d293641982c9130e29344de82bd14a226bc0a387990592261c2b58a57910e26ea528c1470d221e62526c1470f3220cc6ba82b1149a1a444d74a4d906616bc0a3879901fa11fc384870b07e238542b483a711ae269c36d8b7b1c5924c607e8f168a0703f4798893086bb140c1ae46ab8bb63d12164c6ab028a1e6416489bd149a20ca164c2c914a210044de4a51906605143cc8149136a2936003899d1886195c0a189308dd711546d946ab829226d225bc0d313750dfe1d383c30d5626741a880a306fd0a0e0ac81550505125625586ea800b12dc27c82110009083e2fc860319461254107442f884e10742178421097606d419684f294972e5458d831d17251a6628f8699114d290e0698064948330ac5fa821117d1280e6d3848a93b7134c6d849b393e608bc4a149b1845625da4d5c9d51086234603289f284633c7c0358231046e22a2467cca9013123260838c1a836f233c0db81470ec9231e2698dc4836f233c4638149036e234c03587fd11860ad42b586911199231e3fe814900d606dc4698ce30ad6235469788cc836f05240db81130ffa0a8c28788c8836f044c0db88c905461ff20dbc06b11a2163429e88c709a2092c030823d17fe302c59881b709ed13c627984f10afe33720d4c1a9195526a61638c3a93471bdc010498b88b20a64478416d804a05b46688c388d33099430d4179845a39ba02cc05902f1098e30d82630d3234744c1c40b1c3d25b663f8b868b6f16dc1074967897e32ea0bdc1d30a2d015e63d817b00ae10ca4b2c013001601c249ac279156917fe2ff8609000b05ac00281c6925711442494921888a3572470ce21081d22d615e814304562212441c883116a2e8412e8bd0916b098412d8baa91072f6c5d9825f1825006e59c831d1849004600e80110149003e00d800f01491f261ab83a4838b08e411d894082d3071430281688f1b1e34605854118111e362a285431865053e255814f0ed30bcc3b1c62b0bf510360d8812f00e10c9620684130649123e21f848e8ebb14c4183473d8a020aaa39bc03302c51cd60c78ba6840b011c102816a8e472f145ea818917711c0e15d8c968c170acc69b432787860c9c69a438987160e242088e128b6b0edc3058657156216d22d5c141027e104c20a846708d20e346af85aa8ddb0edc45985eb0cae18ca375c31d05e51ba60f78c788dc3140466942878506126c2c182868c930af43244687821615fc14a8efe8c93347405e88828c67050409f840d1919182e6bd80bd18e517ae2f48c890c8a10241c545b5891a123c22d86488b5302bc05e8d7b05f20ac42da85191c8d160615e84d5876e0be432b8ae2894f0eb47914461886a398a216c43f0ec5103e21b8e528627111c673428589023792135c3b308c1074621d8cf6838310ec3194143858a1ba209ac0af12cd040676f84290afa15e438f8c5481431c4c7204007800e120c38f80a10202050c09a810b062604a4381414389061c7c2878edf028a15ec2b3851518aa33ec75b829902523c7c2168138826b040400384830e3e3b7c05080d3026a12241fa88d701a602840038101026a122421184830206050c2388c4d0a2a2a2433181050c4a345c47141358906040c09a814308e23134370865714e626a20a1c9b116a625b209dc0af015a259209ac4830e3e3b7c2c0858518a9040e07981c08203001c241871f0a1e3b7c050814501a604044f98103079a161c1668f4115a60aa428c865704aa35ec55389e10a6a3152080c4830e3e143c76f857b0b6215ac15883070a32159c28a814311ae) (ReplayFast.packedGroup 6 0x123a111c3cd044631122a7c3cd0a9d23ce68f8d2491e319d42a546a191361fd416288bc8bdb17b43508d2491c3070c5bb45a388ba168a461c65708ed02e60248399011202e237fc6ff11770aec15e88168dff254415c88548c3312b40c88c388c1301fc0c181dd0421146e0b8828a840b0ba400886ff0a620e920bec17d17d106260c48204837306e428d81608a4b13e440185430966182430c85249007080476647959a1a136a1cec3f107ee00cc1ce4777826e04ca3bac8bb0271081625a82048e6b12b40c284b509b51cc618b80768e3f12e41f94647825a269a013c31d004d0fce1fa83f31b11160e27e85388a6f0fc41fb8139006300c41cec12701f10e5e20c8a0c86cb04f44ec427d994237ea0e4c3c9079a27f2028c1c91ada01442d780bb03920e4c2408e3c83e710dc6ad4051817607241c9848100a2014e1f8846e80a307242af82df059e0144125824d04fa0e5c09c8731186207cc02981bd04da0d921cbcca71e4203e213ec2df049607240a3827d0a2a0fb213ec2df049a02ec1cb8d6d00a23c84297806f08ae32fc1a241c98392329c1ce8e9b04f90e760e4839d0b5d140e78580f31d550e760e482cd01760e74240846f0e2609f21acc3c5079a27ea0e4c2df01760d640a58e150926329c79080f9083204e4648848903910d6616f82cf021601446d0835904fa095429b85030ad914de618839b824e04e209ec13d14790d967558f210272393c156435985be0b3c136827d979a0ab202acf37129d01462ae82df049a06cc1258cd70176120402a82cf04fa055c04482a5039e02d438f80510b060a2213ec2df00aa0d9439a8137049a06d41258cd70176120413e846f06b22b5c03f8a7e86b305fc0e98a6b16222b5c1088aca84fb0b7c1678f210176120423682eb06b20d5c1cd8edf055a31d42c180df04fa04ac0a58c7d01f1015639a82cd00aa14ce72182ac80ab022405a805100aa0b7c12581cf1dbe02ec24087350e3e0d94299846d0a6e052c09587948a6f32143234533890222842374365817612046b6839d09720d9429b85331dbe326229bc4fd0a6d1cd616f824b03ee04e2399c27d0559191e323839309251cc604181388c0b1a0409c4303862e0c0a108c4f904221812397c57f0af60b3a302ced70c0a071a2c1c5831999190611586408e330c6435a4699857a1a62251c8d7060d00761ec8de8802f005c00e80b509451bfe00e801701691be65dd80108ab3156438c822f0df1156611e822b0dfd098e2ac8bc6829f0af41314027804e053a396c0d3036d1ad601686b48e5702245f746db805a1b6a391c1e30e690c8e239832285ef12bc17b436585d60d92251c4a300211c7601987748e2307cc77a450783f23afa046c08d0a0d1c1e115822500d50a0e14188f28dfb0a0c65a4321859a0c822dec0b10b790d8e23a836286cb0d9400842f7805a0bda368c1a3157d1b162e585d1017a19743194623847a1bf416b845f0c46318470641ad835a058a35ac4af1ce6057228dc6b50a361c8a35ac9af1771146e0c0818517f904fe05982b9027d0e261dc83888023005c00e80b70022146c54f871e8c6f11541a2451b815e146a164c0b30591146e05886c4864710d46ce40958c6e0c8a00fc0bf1671004600f872f0e661c1c35a80110e221cb422086d1057a221c28d873101d20252383c707028e1cb2383c7070e62034c36847078da20b9c5f1872b0e3a037432b80bd0e5e1ccc68e8e190e0e3bcc14a8afa8e5f120c38f40958ad61caa008c0110e62007c04a872c803f11fc38f4011802210ac38f4011803e1cbc383857f051e1ddc396801111d11dde23f84531e1900463688007027207dc008401f8ad6051400f4737835e1cda397c72f02921cb2397c72f19fe1cca397c56b0e5611c421a86f30da11c7638e83cd0e5d025604a86d08eeb06ac0b1476d81822e2a0d4c1f503511d9e21c8dc28d573184746467197d22994615411d81fe04721efc14907be19c40a386aa8ecb3cc40db46ab80d61aac3b380fd1e62230a355c4850d563cdc0db46ab820a14f67988764823b018422286ab02390f7e33887ff0a7a052403581470e86018407f8445023a176c30f83df101a08f46a382d7101e0ac415b85b110210f7e0a3874300c2381c4078de907be20142b5876b101114f652888030a7a203c6f483d50292201c29f848500d608f40db80bb049638ba345c23d056e0e14442453d8a7a051c3a1453d8ce20524089858d14a214fc401847f0a7a0a7c57c8e288ce319c43ad8485036e20440a381490ef23cdc035432580c213441e58d590d161a3431b8cdf06491dae03088e08ce32b3c338437f98ba0dfa338c76b0ce2051c3bb8de9029213a4478806a8ce31dac0a38485036e1ddc3ba8de9029219c4569476b958a051c24281b705a21684115876d0eea092c28f8c0d0a762b8c78d876a95c70f2c0bc476d828e12143a180650a1e1db2567c485036e2b1415d8acf088e15c41158df6959f2b1424281b70456044c1688485036e2b3c6f48ad315c613a4478c24711e12b8e45a880c95a7168423f853f0a3e092c6068aed0a760f447144acf890a06dc45a880e958b052403544e98afe0a4c2744179857605e2558c7091a312a9e15b8a899c362212274c45309d123b61dc88ec870b34746bd851d07720e12476c2bd071314741c480af0b55))))) (q (q (q (ReplayFast.packedGroup 6 0x18c0a4824b03a605b40cd41a5871e10ca0b6c26702da30520cdc063034a0a140cd82bf9e3602ec5758b8a850b0b3c611877b104e2054160884683372e54031814716022c0c2378297040a066a0d2c14716022c0c10a846f050a3c6c56982ad034a0a7e183835d00321952142cb01160608542378b95050a0a5e2d98d750722107c2494285972a085416881471602082210bc7af0e95085616882cf1846082e58f879d05f908260d282059bd21cbc14241a585a2066e14f8c1482db06c40d281b303362ce45ed8c2917d212b425a816c84072f345c5406380c614720bec02f0271018e10a8c0100c6052c338817d040a0b3c101872f052a23ac690850516ad080e5d0822b0405081610a8c0100c605f40a582050c7e3b7c5c58f2101762a34298867906020c1c6128ba104561a720bec81f04562102031c21502fa018c67182c718460b8c1478bad058a080a031c21502fa05147718c2305c6082414b806284132eac15f820392ae01944b9406380c6139c22a821717163c8405d8edb1c2d05f6600881f04521fd46bf881f18023b8c61182090406082c0be4215944219c40288b8b042a02b410a8a21029619044ab806512e615746d04215944219c40288b8b16022c0c40f8511192a15545fa8215185518fe056853f12ae019431f830712e5190633882cf0bbf081476f89b48a3b177c28e8c010c8227b4117893e8a3b177c33880510a3a2e2a338cc230ce21a846718b2d19891a8679c8ac9174216c44f84671903e210459682b319c620c228ec5df049a1474056814b12e2255c03283c512e6309c397898b07d914762ef8bb910ea207c28e88408bbf05145108c011736177c3388297182919c667f8c01042e2e2c7908edb16723b8c61182e30d420a3c0c38a6317d1085e67f8ee318460b8c1478bbb0436085c3384bbb903e34cc4ba4bb996022c0c7144a4783a60292031c06300ee2ce43dac05f0f6922be06180c716ce380c59c406380ee1d840318b388d3b255c4a582ef12d1147634e81eb115d0a86150851f0a390a86523852112e904f607e8065054204f23d7c7af0f7104ee05680af027601944a94aeb977202b45754bb9907a02c440a4bad946e019452e4bab933601944db4ba193a601944f748af842a2fd23dac061115d018e03187b48d3b0ac434e48d191a227525cec93900ca250a3d5c7a100ca1eaa34ec69d0c42317c11e8c010a9601440fb8b8b01862d9a5abc9c713a615ac17f8b5713c90ffe074843b07fd177e5ce80650bbd2e76519822f12ad2e6e43a822f103d2e5664d83e7184d2e4e03b8b8f81962ce25bfccaf10052dee3e0875300ca1f7245fc1d30495147628e896085e322fc02c40ab858a0b2429180aa85870b0c1784135815a04d2517c51d145d177e52c822f12e50c9619284150bbd2dde29183af016235aa28dc5890a352cb669f8b2d10f105f6615817d171518fe05680af0c7d06fe09481be96cb1e44177879296c708ac44e4b6183d60aaa4d9c2a718a525e611e822b12f1089e11381c491cb388c1554619936226ca0b6c18302d9162e260858a870715041c14025804a1862341c1f50d051c8e256872281eb113c07a452d80762392294c3070a5214b43ae801119f1269622b89a491930aec267442b88562322151c11305450e0e10a838296b703a47024af3847a2bca58ec0c11639215e40c80b110ad03b60768700962312042c48bf88e4f0d3458842eb85d20bac3934623856a188a106c20d0c912c461d48df285fb2c4415b82b3104903d607a82fc95c70adc5714b5785de309247ec2ef11f92cce0e781cd095200842c48ed88d63115c3584b2d85760af440f4b1f85762c7a16ac2bb05a91c262918b7e841b08343844b1f85a20adc56488128f931f241f34b1b8a7602ec2918b8e80b310cc263805896330d343e14b11906e0aec4094afd8a3239fa4d8c23d13612bd62d7850d111d0816175820494ab126c52a4af38456208256fc0b11d610ec61d887b694ab128429c4a3f857225c2518c51107bd1abe115844705661aba1bfc2c506fd28be1d68bc092bf28c45178a3f0a3e257a518cb5714a928be291851d12d5129624f84a50a7128ae25c859e86ff0dfc64b4a2185c230524e8c3cb15bd266621f8afc822f0f3408b49559a6a340435e4859976e1efe71c8ac48e4f0e940084265858a147c132472590b22c4451889550e4e27443928a21145621640698a2f051e0b1c57a8af305560b8c0f58d068e4b21644cc8b1114622884515872513a2051427587be9623216458c867b13a12bf635e8a2d9a5622224aac2c512a9288642c8afd02922742480c23d1a211c9e42c8725945a2bf45158b1914620af426a8a21163628bc588899905a21c9c39285111202159c2848da504660abc62584dd062233c41238c0096372bf40698a2a945b28b44aa8b190d3228c258ccb1119c6266257ec14715fa1efa588cb5312a92bf679b895495c7330468d4ad3811a11ba567cb4703f60582565cb3917b606446144a038882280a4b6c44f025a25b22c5c5ad0ac6162a4acca65180225645b04a6594ca2fd40f28b5a958b2f0c5628f3d18012b1672e81d717950e7e1cf8abf994a1bbc1d041f388ea07ca532c1d914af075c5b349bb88b226ec67c4a51806631e2506c44f14ad26be27e855119a9137626e8cf886c70d341b149a799e6) (q (ReplayFast.packedGroup 6 0x2d3c5fa8201041230aa0ffc485048230a40c783a70122074c0f88bf5040230ac2a98bc707da2e2c18b833303fe02046128e5f0db61ad42f7847101ba180c32c81c70c7613ec1b44201848230a4256818f04020c5c1998ecb184a19a42f88e5e840308041208c290a86063c1f2870b0702309462b83951cbd09062ad8a4c827b2c04581813d048200e40fb8e1c84832f6c1318c29095a2b2c1208c27167204f40fb8b01160609e41a1803b1c3909e618f8485027632cc1ac8555184a30ac25984db0cd218ac1e1849484c704f40fb8b01160632e43cc4241827a157c0fb8bb8827b396409e42098aa6380209ecb39180204f4060418d84ea308a09ecb3918022f6c242813d1852082418b818d0f7e00920c6c4ad031a17dc32980c504c508265ed84ad167230040c683ed0aa630ac6598c2500363b2c33485f102ba03140e98ac50dc22e2a09ecbdb1802156c10481d3027908262968c25095e12142ad83ed062e0e9c0c680911d6a1b6c35a85ef08e203743018659018a18ec5c5836904820d3c61588031c722fd20e4c279086505d60648b8a82770f0c0e440d183fa12d426d86530bfd03060688c2681272d9c04980c1184a04ec1998c2702ea0a04104420383fe07f45c58be903323aea0bacb6716022c0c5ed817503a6077464a8bf482eb0304612813b1d4e30a45b380930666309c01a8059041212b45b3802900fa05d42e285f31872061460a8be9009a10320bac3c30131054605f8b66818304ec0ba8033052e024c09d831702ea0a7c5b38c01057e0cec61484ab074e0b9402c848505822fd40a8807f040611cc0608b8b048230ac2a1820109f212cc40185250c0e19ac24b84d90aea0daa160c0330dd10afe6008b67019e309a14fc17502760a060fa8e9082eb04ec5b38093062e01642428bdb095e05d460080cf184e0cec6148723031e17dc32980c104c73b2c5c58c2b0483154c5e3417596ce2f6c5808b0302ea07745fa8bcd1716030c613855f048105d65b38093027601f45ed84af062e01642428b011606080c1b08c270abe0cec19c8c2904822fd41318c2b053e2c045818049050205fc0c28c1517d232ec0ba8277098d0a0627c8b01160605742f785f90c0600140e38be90426067465d8a6318460a04263429f985612bc5b3802b1716336430381390c5a039468482f484c7098c76a8b8b17d2061410785ef02b909060f58e28840700ac46782f282772d9c59c82030276064e3418c1482772ce45b38b0116062f6c0668c270abe04ec0b6c1d31c5104ee03e8059090a04ec61480250bde180c05f8b8b04c62f346158bf500a213e46118213038d04ee2af8059090a22dc5fa80bf07d22e2c1cc8cd70275024e5b3816d1802064c0498c251bde00d478580c11c6a2e2a049c19302da30045b3824101250a5e0e98c78848300cc0608b8b009201d40d5c1ab1829085618c82f2812708545b3819302da30045db82310bde17d430185c7019e309c2a98c2b01822e2c14b80931006090214bc02b050b03045c5809900fe09063958bf484632f6c0ae872302fe06046148c1517d212fc2cd84f4842b08546138059090a0fb2113c1991da506be25c81ae842b2d9c0b68209819e30020d7c1af09e508160658b668407032c600419382da30045c78b6682db064c3858c2503262d9c101855f184e05b42ae8c2900fa00ac18c84ab01860bcc5c58631179a08142e48bf517b6077404c4205834e0e6c03b420383262d9c02c848507da309c0b681c883272d9c59c81930abe061a03ec07f00fa080c5fa419396722d9c02c848507da061e0668c2682db0d843858c24827b145c2808ac4827730ac3048be880c72ce45ed8acb03061f445f440578b32015a02cc063028e04ec09e8d6700ee2ce40b68187180201640b081931c72141c5624193828e08220c3c149048d05b6031813b0a2204f202ccb011606061c0c98be9182a30a453d84bf04ee09e427a845300b104f609e824918020524118413d828e2c0458181d3027a30040b68bf5197208541028077172a2ce437c82ad1dbe159425484b1044e17bc1428bdb031a0902142c5070ee909065ed8acf02ba32cc612422796022c0c23783810c06175471f8b8b1bce0e4c6158c27040213e42a28526842b051c10a82411e3602ec5c581ff044d090610a8c8100ee2ce411e88b0844f08f444e421585a2089a0b6c13d180207c45b3814702da2e4a104cb9316cd08160a482be82db2c045818f1b15a504f60a4824c8277018c09d813d0a2208140a4806b18022c045818c9502d908162888b0116063254288813d1802118c0b6ca651cb22b1209ec24116022c0c68382411ace051c0288b8b0abe22bc613413b80c605240b68c0100c6051c1028f1b01762e2c5758c8115e604ec67186ed027a26c209dcf1b01762e2c5758af316022c0c10a846f011a0ab414f813a840b05b4600855900c62c045818b95040a082414282a705fa0b04229857f0526167c23782a906ae1762142cce3172a1564158828508a615fc149859f09c62c04581846f06ae3b7c67c42858c320b0441c881510862744423420999c630040a38c8112f22bcc4438c1505261862102cb9502da30040318b0116060824142846f052e081416082fd902a08bc42142c191a208bc5ce4209972a018c0a38b01160608542378209052d066e3d2883882db) (ReplayFast.packedGroup 6 0x40c9801100021554001835f16022c0c5ed801b02fe305400f8b391daa2fa40c28c29085e330c74c8317067a0cdc2cc8c250866004c01684af05e62fd431885c9004a2d9c0ee8058804b00bc092401f97b613f42aa805d03062b2c0318be90972335c052401b97b60044000800306be006c59c801317ea007c5b3802903ba01642e285f3187205742568c25185206d419b8cc2803f3b545f48bdb03ee30c45c5801f185212d402287631945007e2aa803280370044000801b184e007c0668b66803f15540fb8a210495006e5ed800306be0ddc1bd8c2516ce12bc0098bf503ba01645a48eb4802700045808b0303d63252008c00100060d7c615801105022ce40098c29003e2fa40c5801b16ce02fc5c58bcd1482009c6128377030d006e2598b3906be0dec1be8c27184a006c2a084ab0f2a125200fc00100220a0459c81f5032e141c5b380cd004a309a009c00103520046615800100062f6c0098011185200ac5f4801f17162f345fa81dd16ce0dec1be8045184e30943178541063219b439a401f97b60044614802b17d206140a68c2b0002000c1af80471d9217ec315804516ce01f4014801f0186309c1bb8c2505ca0bdc2dc83f901b6039c0188bb2808b12b41af837b06fa309c612802d042900ae6158011185212cc5ed84ad00260004001835f008a2fd40ee8b6706f60df46138c250a8200b418c82f30c5218bc2ea866d0706136c5c5802b159501165ed807500022f345c58e3916ce007c0ce80c1004b157c124401180262f6c03a8c2b0002000c1af855d00222fa40498bf5148207745b3837b06fa309c6128025167200ce0da8248804b12bc0168183008a0c6c3b48ec6802315745808b0319ae067c25f87d1171614bc008802517ea07745b3837b184e031c59c842f156a1bc408584f0804b336c25f81550a0233e2009cbdb00060d7c05c8c29095a004c5fa802517d206140198b6700b22d245d3403386be0dec1be8033184d00960128b39185613e4000800306be067460a804d16ce01f402c85c30c0633640e38b8b04260634531404d809a00bc206402580060d7c01285f50b8e18bc02c849500f5004e5ed80b900ea004a03dcc2506fa2d9a009cbdb185212b4000800306be38e408f8b670026002c03d8029013217142f98c391596103460a40b997b601d400080030aba024c05c817f049102e65fa8c2b02c206d40cf8b3917d229043048ed716ce17ec1be85f102ba3092049c0010aba2f6c03a8093036a02e460a40c18186309a05cc2e1049d024e0008bcd17162ce40a88001179a2e2c001837b018e309a03acc2b0002000c1af81d303ee07ac2898b6717ea01f427c80590b8a170c2f98603038e336452082131716308c66b8c29095a2e9c0bf8ccb182901660148cc6805706740248e7b0a5e3bea002c1e9196d0006600802b184e01d46148059000a024c00180c11802151c1af837d0a0e30940bf819909560c645f481ed096a2fd426d82030cce19a42fc862b02d600041794075835e016642c8bdb180201d4614818f0056309c001835f00b101d65ed800509fa00ac00184b90aa201d40e98bb7158a32941ba81570a7231a41d084ef05d233e203acc010006024c002802b184e02e45fa80c1180201d45f4818106fa30940ae85ef041e04f205cc02b184e300471c80c080eb12e43684005812600140e98a5110b100160158c27180230ac2a28093000600140d78c2900ea2fd427c80c106fa141c612817f03320c6425580d117d101d600282c1012500160158c271802000c1af8bdb000a30a40c78059819e2d9c1be80338e323092002cbdb0056309c60081750056309c6008c2b0126000c1af803317d206040678b6706fa38e46128bf50d6a0c5c00240338346024a015c00306f62d9c600876d0056074c001837b00ea3002015c1ff0126000c1bd8b6706ee30940158c0106be00cc6158059185202e45fa807f013217142dd822717d206246b68b8a8173024c0198c2b00060dec5b380b9180100ce0ff80930066000c1bd8b6706ee30940158c0106be08045fa81ef0356057a100c07f16fe02620ffc00306f62edc5ed8b6706ee3094015809318020d7c1008c2903fe1c8a100c00306f62edc5b38377184a00ac0498c0106be0cec11881ff8bea171c14241a38346259a05cc0b90ed907b60f684c8835f1cdc04940598676016209ecc31171503060678b6681272ce460080930181029663485388127000c1bd820480eb1b8453240598aae06ba001c05901262c0c580800303ee04f40178e1c800704f400181f9005e2c045818e1c800704f40ff8c27180200bc00180a5010605d2001c13d03fe309c5ed8c0103a607c404d8bf500ea30a42a3818f000613f4104831704023094173830504822fa40aa84c50ad212a2120c18f03fa12b425a87350cce19a42fc85f102d6000461c4209805e396c09d4003985212b4600818f184e30ac2b0813b062e3b2c33386690c0617c44018003187101d60f88bf503a600bc5808b031d4e309403a8c2b0aa204ec196833d048205fc74c8c150b320822120c13b062e3a9c1008c2480eb00bc5808b0300ea0c5c196833d040205fc0c08c1517d224d4104c125086508061e186b480eb00bc002817f030201d40268be8800b397c2f785f90c06001466c8be91716068c77d41ff97b63004017848503fe))) (q (q (ReplayFast.packedGroup 6 0x12ec0df8b8680ff05fc0e9826715022bbc56c8acd00fe07f40b4418182be145428880430216113c1f8818107c23c2a0c0c1f103a612c45618aef15b23b3c58984f9030a12fc56681810b6e3b4454f41859626109c6788b0f031e22620afc0f3027103d641d80d313ad010e02180f50cf1054600b824881930734156409383561f8203bc57d145500a60568a84802f01dc00b8cff0a2a15ac0648149028a1be476f85110ace314c10c820905be0bfc1f6809300520544436875110de207415f882e82a339840af8151031238920afc1850ea500a6014872502be26b40e2892c82bf15dc70d865708ee25a43e98279149d00a60af81010052302461782231c4a2d920afce1b0cae31340a8c24f1839024e1f68c1d0276098a03bc017030e0b1c5b040178292005c03b8973002e01dc43b814503320b2c52e87dd01fa046c2f4860d058e144415588e114b101de00b81990596032403b8243047e05140498757104621fc43d87f9079a147c0a88c1d15f22bec6108de310d1024e0a28093032e001c0af407783320b1c03b4197800e06ba0afc15f12ee071451c415f81fa110435e865704ca07fc44f4093800e090200bc199058e005c11f807781920b8a00bc199058e0664165814502be032478081c9002e1bdc0cb82a90556094c0e781dd10ea1d4c0498077050621b20eec0c91e02051416881dd0a2a08a20eec57103ba1d8413c889a83bb15c4463823083931f7c43c8a5b117a03f4189415f828a034c0cc80c905a20b1c37c86f7032e144415482ab04a6073c0af81c90eaa080441087f7175e054443784d710cd07262b8843f0d7a0f3432e8c5f03da1d043f48baf12321fcc1418c8282bf0514069819905960724143882502be07720d1c44f1d02058a0ccc1490332068c41a8199034620c413b88371026144408083cd045e147c593427790621b1c36482d10a2a1444409818904ee08020ccc149051e068c14f8511033221ec43b887f10460afe22082be83330a3c28881a3028a06640d1829f0a2235f4143422184421af215fc8f30d790a7e14781a3028a1d5c3a9843f0a2206163aa858f03090a3e0a4840105be14540d181450a220a3c14f887b10ee1b5c36a88230882062435e8af5045e2bf432e429f81920a1c6e68bff0d1a08bc630881f08ee2062147c5110e8a1a945bd8e8f0eae1a8c3aa8277845e0d9c57a41a3851e068c0a28277029226da13bc1490cf61e5c72680fd04ed0a3e14781a3028a052433d81050fba25cc52e85771c1e14442348d0514b10a3e0d1867b0ae604140a4827780ca144428a8a371466255c13b8e0e8347051406981a30f36001c4cf84770cae02f449980fd023619ec4df41a38cf6034c0038241088213ac0d1421981922d84171419588ba0b0a0afcc450cba317c32d8601079a276c0af821903290a1e168851504010a162f68d3484fb04ec12742798f9609de234837e84d71ae416c42638066296a12ac2c70555093e0148a15077e28ca10ac0ad079a1b1410a4241828a07243c581c50f8908c616380c90f0e0b1460c40778b1a13dc03b87b51d462cd2114c0791465032e13e8d34818b02bc51740c38d5a030c06280cb1681068e0d18a3c844f138c307422399fa040210ac3cd0db9084e6818a72841315f422a8880840f2eb443c41af835e0772102c47308e21c92101c0e91405080603c885c835f1f940d78a3c83ff110402f85e1188906261e1818883df318424741ed887e134c6d186bc83d336ec2b6409390f221d440f809310ed032616e82e10a223b7c37c86f705560aa42b28dcf0a2a26cc0f88149027230ec1478cb10ada0fc478c8403062a2c4421980bb07d22a7c57780c91615078e186831107cd020e04187e48127147c04940a5815e02920eec7fb01a623020e3c1c7027107263ac80d30fc9071e37a803d03f506be07e8473035d07160a188c2835f0f0c69641ab80f21f0a0d1c32712f506663a98831103e21e443a8d9b1a49065e12a828683270a9c4d1418d91c61bcc4914185830a1d620c4c3cd10b9061e14788e8830b1d543a38d250e8905ae11d816a82eb0a644dd416b845e22520afc05f0476088a0aac155076a0ec20aac7cd078e1ec2091c1550782048a0aac7c3076a1ef20a8c523130d025e1d780968007068400140b9875202e20a7c3f708dd053637c89b4827b0df4659413182ae2cca092c57d1b1d048e1d587cc81cf08bc2a740d7857a035a06dc3b7139d035e30d814f017a347422f845d1b9503461e483c31381033e21d8d3a819b06c42cf40c79a5234d205cc2ef08ea02e203ec0b1075e37d42eb85dd0c2235ec2e8807d1782081c06b4097815e0be42e5809711b5030e58e8b168183061459540b986123162052c309088611f4082857304d6190a04cc8511e6e2532049c4470ae2168c5ad40838eb201943e3405b80b627da03ec5731ac901ee4538cef0b2901d614a8dae80c70ee417c405b908e01944ec40598f561d2202bc1430c360b52027c04f16b2031c59f404f817e03345ba404d84ee0722025c3af07862772023cab715c2078c53c404583f2020c7134033878a28da018c43100b500b618b83ec8057012c027402987960d62013c57f04ea167a012cc770021007e09881230865006e00d82290389006e5b188a8802730445ec825f1761004617d846e800712fc2ce80568003) (ReplayFast.packedGroup 6 0x1ac4b886ef044a0b14056829f057e1224212842315262b943c282491ba20a2a15fc87512e202b452d82c51636291214fc05309ae2a52147c875053e296c147806b0e720afc1608a590af60c1c2b585670a2a146452781dd041a28cc3488cfb148a1f6c75b89a501722852160c28f00d6019428a8a32857f28fc4f6429f90ea27b445a8970818f0acc063428f93da0a261578000850f082427089a483af145403541d595ae0a1c0eb81d5156d0a1e57081db155d0a0e13a825d1746077c5a2427784ba2d0a13ac27516ba075c5aa427583ca077c5f6426f802e32aa131c0171dc105a637c816884b31be433b40ed8df203b20c9c6f90325094e37c88e4849f1be457a424b8df21372121c6f91a81090637c84a2847f1be46d242318df215e2114c6f90855088e37c8c9884431be464542198df232c2106c6f911ad081637c8d0e84031be467c41ff8df2223a0fec6f90df907b637c8c5483bb1be462941cf8df212a2010c6f90041072660f8bd703222cda0dfc017196d06e656b8aed03b229fa0cdc6ff033506de24083e903322c2a0d7cabb157a11ba0ccc1a303320ebc1db8a3283470ee41e283cd1445066652283c31449065e288806a831b035c15e88888313240435e41718d960a9c0ab815303120b6c0b84189802e01ac0ab81531589060e30f85db0c36347405e8dab1306361a0b8c01700d62f5c60a81db17e5058615e80d705ad0536056826a8153081424640a786f6124a035c0a719c6058403581830152238c003890508ee195c05e814c82c30634054c0a90ffd053669a81708153060c035880f087e1b0c36080a70ae6222c0b08d4904422032035c06b031202a40a68743133a14f20a6c06b014e060c0cb818502c205344068d8b03550536360814c832f029c0c1818502c2065c0728d08832f029c0c18189090604e400381971c3a00340cc8259094200443ae85168333120c63341978af61c4c15684c90b5d061624183f117c603cc0c2406b814e33fc035418999c6029e05480a703061de440880d3028a248c03580a701521de40c48197120e15ac0b081830786342407286630ba604e40488af711a9065e0038182831b034c0c14189814e060c6268477105a0584483868511fd061e2728cf08153060c24280a902eb044c0a540ff81fe3722054c67b0152029c40840a9822619ec16880a7030602a4069856b1245029e0c18175014e1d0c2208187101e37c43468c6108ee3114402850f1019029e0ba80a702c203cc5f183f10306061c0c2880f090210fc4038df1076e269a0bac18301a6061c0038174830f029c2b5816082eb24140e28170814f029c0c1843508e2122c3318625031201ac0cc87fc814f060c21a847109161964636846101ca0fec0cb81750216195c0c4806b057a2ac43248519014e061c14a868708b204cc05382eb0306001c38081391de200bc010808711962ae435f41878306034c21a84710916195c0d588b3000e247c48689050cbe23f20bac18900d6068c0c1843508e2122c32d866f0b4205d40c380d30319061e0c387fe83470af415b87fe82eb065c0c1843508e2122c32c8c6d031201ac0ba81a3035710d42388a2d0915068e0c1843508e20404379880c82eb3b7c37c81830a1e159c28484610dbe05d40728cab1105066615d870705ad065e0c184850312052a0c7c4351ad106261fc82d11d2d061e3b3880e83070f7c0c1418586e604e20c1c1830ee60514035880b030a237c0828764830b06dc035880b19c622d448e41838226061c0c1867b1239060e0898183022606140c3c52b00d5061648d857102260b44054880b00ca03f448185e311f2231426b890a830715ac16880a882e70f4c62e85aa82c305841ef891082c320240b9891702c2237470d8657000e11dc392416182e6245c0b087710152035c15e80070e4a310c32b82d7041a23320b0c18302e6245c06b80d3122a0a5422c857f0dce1b946d08567099a058447582270dda23344898c5511ee08b4102848682c3058444988cc82e705cc054817303070514035417381a6245467188dd020a1b9c372814d1226159c466807b094624220b8c72d11a505a62b48d8882630ee41d989c881db055c711407f80fe05140768291048e07ac155826d055903b60a2816900fe03b4506824702e201bc27281bc81db010c03f816907e2113c08583e101da05140b9830d0b12127424d813104f6144476784cb09ca09320b9c589093a042c28d828b02e6064c1234181967a060c5f54169828a05a2098c131055905a6021850300fe092c227804301e6143c5c3413d95862c3c0c88a6c825b1e346068c370a8e30d203fc5890086042c22783f100fe2834096816905160a240c083e1097610cc0dc8315054a127c24e844f07e204f45a341818b12042c1f8844f02d20a241458b1108fe2b1c0c081610372137c27288f507d62c2a0c0c2a5155905a62c484c702e20bc40c2412d825a09d413782a8825b0a4414a807f141a113c0b48181030e298445c812d066e101a0c3c07f141a0a440c28168830328340c081859dda05820c0ca61117225b428784f682d3010c1f8844f02160f842c48433062a127c24e8169027b04f461f86d9080d05a603f829107e2113c08584bb141a04e40968673176e058203fc44f07e2042c25880430a2214540c081a31d4a07e40b8807f07c2)) (q (ReplayFast.packedGroup 6 0x104006811103f6075c0dcc48315a5044608884530af6167c0b1830719f6160a088c56b08a6124c0068edf02c61c742cd81d7060e159c145864d07ce130c1a24041801a114c76f816307ea2284249820d022201040eb83e6822322842298edf07e601dc262871f07e20fdc08881bb0c8e04e2088c149028e338c14d400d88a615ec76f816309060c1c2b382dd03da029c03b84c3001a011e172800b001f003c02381e503ce2aba006c26303ba0a4c14c8297001200340dc811083b30d3405983ad1c590596322838c82c73b7c294415395e22adc12f8aa4828b2a44545825b150503e62878004807b051401e83f103ae1932020c3f1007a19341ed83dd079e0ccc1bc81630082054c1fa83f7083217f42b6823102ca039407c806b0a7602ec0f081d914f907861508d0912bd076653480bf1535059601e883307e20b0c3264163807a01041f8864d0842106438e81ad06ee0d1a0a2c833007902c604d8020811f023c010403d9cb204e41fa83f10842106401e839d068a058c276856c800b02c40b288b702ca02c40ec8017023e09140a2896500022f34137850105c600140f083f105ca29bc53387f083c3005c0588145023e00142e041d985c20596002801702ca074e15f813882cb005c0028bb6801f003c02340b1800a01c40ee8017057e05940e98275016209dc00b81d300e200140ee82bf02ca079414141d397ea02c600280170162295c0588071000a077400b82bf02ca0a0c5af4165802e09540b240b1802e01c40ef81d9180101c616f82aa80732b04561846e801f29d40f08a70800b001471c80170466003c35980391589003e72c8aac800b005c007800503a63964152807108de02c4580400585be142400282aa81632b5c0ed8ac080e31204235847f03323a5457f81af03b62b52014c029103e02c4432402b805601c209ac13510d602c441242a589fe05ea147c55f03b90a1e1cb849284d300640068a4684a7094c562400b823e002c374426385820772129ce5912b108fe24c823e84a30644560423f894208fa127c2bd1c36186c14642339cb20752092c34d07560ae40598125028218cc2098386844b10a416b421f81fa0af416b8d730c36187c2348d1d0bb618d423d40a58766029210ec3a906c503fe21d80fe808b00e402241dd968e07ea0acc1590aca073a0e5c2a704a5025632780950c9e18f43258d7b05de11d46cf80bf0e4d04ee177813a82e702cc291817281130234044850f08fe065c119855f0a122bb40088ad312b102360448493083237a470a850f08fe11bc04689bc8113022400e84791379070e0a1894e82fb31c41b68744811311fc1ec817d011228c416a828f08420b9a0bec3d90926070c20e82e9146101ce705817d00e5070e6f583a282d313e404081ca82770ea4617412987220d72092c0bd0cae17a4322873f08120872091c3c3078a06fa090c3cd07922142071c8bf15d9035e0718020818f0d4c23740938eaa024c3f180c70cf61ea2063c78901ae040409287e10ae6024c3f18123037e1adc09487cd1e361edc6408d35018e1794157812118da093c3e1853503e605a43ea4129856a041405985950bce17a4309860d04d2094415681c30a0207fc2d78c810a32087a092c0930fc6048c0df80d70202041435b83070af637a42b38c81074e08343c4836d018e1f340908b191c59048e06b810101261f8c35b890f0fc20c1c2b5857b0faa10d43c48567041a1f340598cbd000e048a06bc09319c61f8a049c7550126035c3d44093802e0494049856702f6140439e82ad058e0a92049c225090a0b4404941258eaa001c11240d7916a1e22035c145028e000403581bf024a01e406b812901a621f2094c43f0fb237c442e868d08e61aaa06bca5f10f6035c15e861905ad01e64ea807913e504960eb82af000e210a090c2af03ad01ae0df856b024227d44f3806b086a11c408086f3108504861448567037e3b7c22c81d7051606dc0ee813b07da2c241318bb5024204a4092426381ca318c2d241dd8ace3b7c14581d70ad60a1a035c84312820b14035800713a901ae056871706460f0c4e486c51cf2077403541d383a6098a178c1d311f506160e9818481930324035425984b201aa076c0ed00d5071e0e3806a85d71bdc0354193832601aa00bc01700d5094e129806a849f093c035411f83a6047a174c1d3157d0b9e0e9839e85cb074c64a42e383a61e6216ec1d31c010b6e0e98d3885ab074c37742cb83a6341a007c1d3001d008e0e980228433086403542c39d5601aa160c1d319550afe0e98c3c854b074c36f416583a6059214fc50d00d507e60fc806a83eb07d403541f783ee01aa0f8c1f100d5028e051806a813f027c03541eb83d601aa04dc09b00d5091e0e982468493074c12441fb83f601aa147c1d30d2507360e6806a83bb0a54104856703b90a2e0ee806a844b05240dfc739051e005c0df822504c601ac1558e5905be2b12131cdad169614040e74225851e06fc00b806b044a3a945db8225037e22da112c28f037e005c09c82ad05562d2c4d441bf851e0a7c16f828f10ea0a7c4b880ad002e01ac112828b0cf6296c0df82ad0e261224522853b01761c220dfc501002e1bbc152806b04c606fc3328089187a2de45378a8708dd0a7e147867b05160aa43898489057d0a2e14782c7055619ec52d8875002e) (ReplayFast.packedGroup 6 0x4de098810f031a051c0618131047a04c467689310efd043e0988853116a253a071c089035d030e00281310112214411e85a10336205c16b8ced0c36214c1c28187028e04c400684530ad63a4c03980c30e962124426847507fe36e432584151a3a1c0c40b4073828e01cc5098a0108ea1eec07e8db88187003442a4073838a04c411e893100e637a434c894e80e704c411e81c5057a24c4476818703aa038c23f81130a7e16840b6846f07260e3c24880051dbe11fc09b813903f60864219810f00e6030c0a981eb0e6504de098823d026e39640fb8c0111ce2e920b6c00508da10845838aed03ea07ac02881f7055a0e9409c8e4304f614dc4d7824d03c606f2071c00503ca14fc071847f02d90276210846d160a027457441e587a212242108b0515d2014463241d5874e0f146f489ff06a20a1a0e2c1c500f6051c098874b047a04c415e8147110a09943bf41c5800a12140a58131090a05a2098c1c50bbe0014098807b1392071441c81d5138211cc49b811719c625f20eac005026201ec0038838838b001441c813100f6001c00289cd026220e403d89c1038a24da098c005026227040a3879f107203f40ea856b1e3a27120eac0050262270441c81470f3e0a8c4e5413182620d441e882868263001441c850f13921c340c3813103aa27340eb82370a1607fc2d785a90a3223c20eac0051072143c4e48187000a16840cd838882d301ec0ea81690ad621344a481c5000e1c920b4c103031a05a442941d580f61684081806b117606aa0c6c18d00f6034c21f86bd0cae347425b88168387034c03d418d838601ec21f8df10cfa0aec4a6416980f605a43ec8a1a82d3063403d4103838614fc76f85df0206143c2b5819705fe1424125820109620abc5818b01184a30a416582e5095613645fa82530cce15543018c2b02d201445c541c38b1a0d240e1810300f6075437f84cf102d07560e181030fb201ea0e1c10300f6034c42a410380f6287c4298581030e040c0e186568207313423b8a1109ae27fa03dc0050296001403d8a17138e213c0ea84830bbe06fc03289fb020608f4216894b000a271c03d8a1705721a6a03dc005138e01ec0ea884e80f700144a589c70bbe338c42781bf131e0444082807b030d077e07281388163027c05841d583aa252a0eec00502e9075645a8a1883a7001445f4187800a061c50281470f62212c4e18f37128d061e42581d31416061c0698a0883a7001c4fc81c5128d061e0e981d5030e1ec20eac163140e16c41668947131a001c0028105138608b433c87151db9074e00281d31385061e00289c3030e074e15c8946830f001407e844102c6281c4e18b23114e251a0abc22d0dc5036e002814a8097001402583c301b505461578eb882930ae415e897b01a634fa07cc0fd1241037e002856b1dbe159c14584e1041226940a540a1890622842d78cb903fd01de76f830708b201dc0f2409d80a20e82022c34d15bd005e4bb887b01662922002c00505c2028404e8016800b05240a88157000a028400b81390cf603e42858039008a0b7c15480df1c8615940ac82410ada122407b840503fa09146c2824903a60fac213818682af00140508e39007105460a880a1002e0014285803902ae089c20c841b05c90546050801702a2027604e8e39008a04e20a8c0f902a1028600b8005057e2b9c14b409d80720012038cbf703be2db201cc1d50072075c28788be807300e403881dc8073075c1ba809d1dd200e204ec09d06ea0aac23782c70141075656281d6835f051c049400380060a72022c2bf176e0afc3df403d835e142c002829f0a02142474a8cb903aa108427e8045007a1f220d7ce59035e11fc2858005053e14042848cb903ab22fc0ea41af8a1613fc14f84fd0a1207b447782db035d004e1198012835f066427f8501035e1e0c7758cb883db39642858509053e140413e81db97ba309c0ed8bf6806f113c01b822883a70b74244853a82530dc4094417b852607b20a9c1eb0555011e0288b9680230a4c0a9400f808e00440e980470a0237a4008817b06de002c0a4847f08de22fc00741d39bd214041bd817a808f00440a488bf04a500466f48011008e074c1474047802237a423f855f008d00466f4850f04ba3b7c16d823f07b200340a4825f09d2091c71c847f03aa004212fc1490caa29da12ec50f04d1089e113820084ab15a40e74245810a0d52025c04b13a506564c0845f032909061f8876e846708cc5d48261179d08ce12e825b173d08c61ad8052840715a403f81ce83f70b3c72541ed88a6089c2b3828a826304c44ef83cb1385079e27e81fe82e70b140b941e589fa08020f1c26d0555078665c8ccf002106d64e780af107503d607a89d283172f740f38b6c82a715fc229859e828b07fc2d740d1878603642e8865d08ed03362388202814f0344777404197be2ef40c58b24803703a46de400d829204442b58de908a6003476f81630af60c1c45f856703ae0a2c1268cfb098607dc1f3801b068a39a409c402f82a600bc5518261156500be12e825b1541006e0da80cc801b052476f816308a6120c0068493022201040fc80a707ce15ac2d883070ace0a2c13f80bb0d2a33ec03b81e3068a00bc097846f07ee026c0108f2b053609b40f0801b047a2bac0a241e195c22b6c12d8aae82233b7c2b382408083)))) (q (q (ReplayFast.packedGroup 6 0x2cea020c04103020644060406f821a313a02bc4ed000d012e76f817a807b00040cb40238a46008a01ac00103ad00ae1ed8006803f000434081f90271002e00581271dbe000400580350602019c09c80b107ee0cac19a833300de051c753829f032e1a9c0fb81f1040615ac0db82ab003e162c0ff812d00d5002e38583330d4e001670a80da800300140008858800b0a1c000c00b005600140e980010abe01c2005c00b005600140e9855f0316309a015c02b010a047a015c02b046e09fc00281db007a0b8c00281a700962cec0038cad007330cc18e8c2e8057396401c400584f600ac00383b3077e0f240468a2304fa00143948221146e255c144805710b50a26015828d011b0e9c04681d2805709ec015404b8e2220cc1a1402b83a6359c11b802b03a6359c144804a84df2da458a8b6b068609ba147c3d5000d084e222821307f90a361578004850f396400589588507115c00341298c6e001a043c087025109fe2af81d284f7143c0e94277868a001a13acf1b000d05ae11e816a80571ac406d401f803e00aa137c31d000d01a6034800684d3039425e800684cb0c2c003425f8dd6001a12ec451000d094e6fb82d70ade187c31085af0cde317c28c85910a961344126c3a7049724ac00341e78246086c1e6821e814f35d40f385b2800b00140534003800a000a0b5c00502d506d600281b481eb001407a4249800a26aa03cc00500f1016e002805a80b3001402c4247800a0d92122c005054509060028c9c847f001438b4237800a091a11ac005049908ce00289d8845b0014452422b800a273a114c0051075089e00289d6844b00144bf421f800a275210dc00513a50866002870e842f00144f04209800a277a0fec00513c507ee002893a83db00143d141e5800a20f20f1c00513b9075600289ea838b00144f241c3800a27a20dec0050fd5066e00288aa831300144564187800a1e820c2c0050f4d060e002878e82eb00143d64173800a1c6a0b7c005127105b6002893c82d3001449f4167800a25020b2c0051249058e002877c82b700144224155800a21020a8c0051085052e0028826827f001441f4131800a2052090c005108d043e00287488207001416740e3800a27da063c0051311030e00289ee816700144f340ab800a251204cc00513e9025e00289f0811300144c2407b8686001a039c06f000d015615c80b3076a14842f58141027e18cc2098467070d008e0b98469016605cc16480ab08ca17a42088164803b00144a1400f87963cd2003c01d037a007403d800f10a2001c0078089143a120c1788022803b003c098801d028e0264049401d800a008c04481310a1e01545008073003a061c42a819b012d01ce002850f0112015450081470f76287c151807280ab00340ad40238046003c09880c30131008e0078089004612140a387bb0126003428782168047003c098807b004601544a68851000e27f4092818701a6044450d4055804604c403d834902c61ee4429894f000e19e44ff8a11024a31340c3865702ce02f469a89928047003c04480c31439003e002800f02ea031a007c00f0262031c0118055001a205c42980d5981e182a063c0c7001e015409888170e960acc0a3807b01c60b0c07980d481c70154098800f102e0acc0a3807b0cf203560d5884c818f04c406382af0046051c03d8055030a213421a81890261031e06381310046003403d823500aa15ac0a8884c818f04c411a800f00aa1d2c42984470ae6205c1598df6801f003c41480558262015406380d500f6051c5a9877e81ab031c3118130818f003c493800f004601543c8814700f604c415c84d5030e04444cc899280ab04c4007805500f6311432b80bd0c46249c15c8c4880ab04c400780551e6e031c4448c0f124d031e0988f37001e0ad449340558046003402a8130804704c4044802300f6051c3dd80731e6e2542039c08910a9008e0448131001e26543118854801f02240118131018e003c03d856b14261bfc0d5400f8112008c06388550ad6003c0eb8072818f008c0988089143e21544a886ff1e6e266403d81470f75008e002875b02ea1d6c06380d500ee008c42980ad129d008e03b858700f614fc21f81c302421b3407186bd0cc619743128c5f102e040c148810f056205bc09c8701004602c2087c131133201ea081c131047a14fc64187ed0a9a086c14640d580f61d2c06981031145031e2c3807b0a7e043c098807b0a7e031c090823d00ee214c071848f0cc6174c6c880d4818f01ec069848300ee1c840a58a1107e2113c07982030086031c5c3414b826201ec4a782b90355043e3a580d30f72040c2b5818702aa1ecc21a8cbc820704443dc4077852a01da071c0e501e6342442640c3826228c40814089826205a4044823d026208ac4a64089826202240618102811300140718113029605b40718131057a043c044856b0d22283a071c13101c605b60b4823d026105a60b6881702da05a43bf8131021e0af416b81830ad603a44a4418d80be087a0b4c131028e05a20b6c131031a05b4071c0e302d2040c04941bd820604c20c6c13102da063403d8161020621420c6c13101123cdc428416d82620aec28f816d0b4e1c0c22e840b031a198c245807b0d32030a0c6c7e7026105b609882bb198104de0748224821f04c4087818d011204dc428888701c5) (q (ReplayFast.packedGroup 6 0x20640c08896802300d40c5800d047a00cc008810100be21840a88892820300d402587ee8023062c11e8033015a0ae41358061051e02ec0808057002104060c581a7132103e60c58035012600cc0ee80f9133e217c3ad824712b623b430b8197144d03e60ee80f9031608f4080818b006a03543ad8ced10c1040601a89310eb6091a07cc03510563cdc49440938226036c01a818b012603e4123823d0eb61c144cf80a7088e0ac412940f9831600d4049803303ba03e442f88ed144e040430b814300c219d412e82651232133408d4101806a256c07cc18b047a33b449880d5806a2062049c1131bd2036a019c18b006a0f141e68033028e024c4cd885b12ae062c01a83c5079a051c0828f31043500ce06d818b006a035401983c5001a089c42f87c51e6e256a06ac18b006a024c1e683c501f2086c4cd87c101aa255a07cc18b07960932049cce30067062c1d383cb0496062c01a83cd07960f141d381a301f200cc13281010236062c01a821b0126071e2b380b3003504060c58035078a0f3410d83cb00f2024e51a8ced12ad01a60498406802f01e4034808d0202005c0034023804600720ddc2ef01d2084a0dccdf102b505de01a81b919c614ca052c0350612029415a81050c721f120b5c19b048a06f20afc0c302a905160f280d3042d04f6555874505761d62092c1cd1e09030e01a821b00ca030a091cedf0141040602b808d04ed014e29f8052805b14fc01640ff8a7e0fa207cc53f0245038629f8b20813314fc25240878a7e07a2040c53f0a71014e25c8582807700ec0d7404d96e602fc5a8403f9dbe0512015c03f002e0a3c05d802b08fe03e402681e10c0901361f883050249010642b80ad015e254a017c713005d00f601a8680806f03cc734401786ee005c1828604802f005c0fb81ae802f00fc01e81010902010407f80e101f2026400f804d002e0e4c029401783e20fc400b84810d123b7c0298087006e06ec0b58bf116622e045f28c0d0102084201bc3f1006e036a026c3770c0900f61bb803d07d100de0af8037098e10cc2b181ce808300fc07f80f9003e010400f803f013203e407080ff02fe072409e804d161a0944535404d809a05da0d7c15f01b5049653f8a6b017e2a7201fc37700760c0c01f81388147049429a80a0807700ec0514199806a0c0a06fc0df0331007e01a801e81533b7c00d407b806a02a201cc03900f5048e00b8123079a1ca2064c08501be09da00cc0190caa0322036c06d035d06fe132888c836f09741328158835f019c01041a78a7e08d20c6c1090319068611e822f03f5041e084810701610666042800680730f2c01c417b816605ea08dc11b0016001a0cbc061051d064601e82b104a6005a03fc07f1dbe049203ac45900e9063604684328147028c181418b807a005a0a8c61f0c42176c2e8811502a203620c0c239031905ee042811a82cf01e4132800682b332fc08641518122077a04ac437012904ee525807a80070684001412d8002054a092c00104b1012e000804a81930004064411f80020a7a003c347000d046e19f8006821b0d04003410187ae001a07fc331000d03e6199800681c30ca400340df89ca001a059c4e1000d0266197800680cf019c003406d80da001a049c44b000d02361878006810b0c34003407988aa001a035c263038d006e000828a802f005c11f801b000202140358147037e075c05080790a3204440464085802e08fc04c80db014e0ac400d809301c202cc2f48645047e028428c800103ae087c0b38085015a083410483af178102ce16c80ad02cd026600d80170126026432b80f9090a192c0598035049102ce000856b03ae02cc1ff821e8133026404980fd017a037a070c5db0cb6005c00080e1028e06fc0eb8477043d038607085db0cb6024c00b800101f212140eb824881f300040df8c4303ae087a070c5db0cb6175c05e801701c2040407f800d006a03e207fc0170036386c04c40f98ad6079c0df80dd01650386070809300ee01aa070c017003603f4671809901bf046c0b340858126295478d80f9000d005e00b806b010a030624280da810b005c03580930036000404281d700d6024c79b80c112d615ac4bb40c181fa1a446dc82bd08ea28ea042c0010b1a221c03281d7048d005e00d8017010a034c76f800103ae029c15881bf028e019404986910e49021600b8edf003602140df800d014e294c1588691035d021600b8edf0002075c00d8085060e159c28c820d011b12140cc83e9017616d45cc80ad12c5021652980719ce239d468480e502b21cea00bcedf0002075c241801b07e215ac12c85690142130426185351aea2b4c0388a3912ee292400b834d010a04940df40859c2a31f41d380fb1c5901c606981bf18fa0384156401b803601c443d401b8036000400680350ad6044442e80df10de219c00382ff07c604ea038c071020215cc042886f011a222c0df408d810a21bc03881010002051c0eb809315a22172042c0710202006c41086d302a2120c02986af012603cc05085690d2a04e2038cce3003701c4042810100d6024c0a8887d0002208457982bb05ae187c2ed856b10de342c00d81bf00961fda042c06b0126054443e82b70aee15ac43780ff0d52175c22e869680e301ac049887d10f6111c2b8859302a221f4347862510422bcc44840398072) (ReplayFast.packedGroup 6 0x17c01080230192099412e811b021a027c14481388193017407a4021801e290c010405f801e033c00d801108ea017c52180fd004606ec147405f801e033c00d8011007b3c940ad40218246007200dc00f019e00042248edf0202017402f8061004200ac2b4801b019205aa010c00f0202018402f805d1dbe1124067847f007a290c0cd80df0042003c080805d0892018402f80cf007a290c0cd80df000207e408980ee807b003c080806100be01740678449000207e408981bd01be00f4077c407003e15a460e80130482072a01ec10100ba1124030805f037a037c76f847f004300f407780f7021a095404682310041040600780cf03f2045459d800b020104560678001005604066fe80e50202056c08a84470b7e1a3c0dc4101801e290c07ac18f0039033e00084531bd200ac2b58edf01c2033c09f818f02d9038602e80610151033e0078edf000237a4015845301d2033c1ff80a90ca201742df8114819f1dac007402382b6008c10b4011801e070c122813e801f004407a8187045200cc08c823f001e086c0c08de10466197462f818a801f004407a8187023208fc114800f0466033c0d2822d00be0402067c011001e08cc07a818704520644112400f8022086400680a1019e0894249825d01c2003a080c01101ea061c119818f02010696008804b03a208820c7c033032e02b4162826a819f004407a81870452086400680a7044a0ac4067828f00c2076c1538100819f004410c80a7014216b415880f5030e046411f8229006603f40da822b05f238b4325845b019d04660c784490232124a0c8c57104f2040208cc01101ea061c0c7856b044a111c2248229006603f4000802b080e039440082970232104414785db036a190c115418f81b603d60088147031e08fc2b580f4831f00440a3821b03d2037432e8c5f04520604119818b8202004410d81e90432065c02a41818022086c0f480dd0cae050c080416f8506056209bc519053104a6266828a824701840ef82ac80d300b40158068818300b4060411d823e0802070c4fd09720804070411b851e06da054c1c704ee02160428567015103e623681a5059103560d38bfa818303fc01582650251018e13280fe80ab0284029c51903c100d60088035056a0acc1dd8822806b004423b86630c4a08f416b40118022018c01a8055059e014a02ac2b505660352029c2c3047100d6019801104ce015403180350416014a03dc12d1805018e02a8063002100d608880ff017600d45cc4063846e2d4c08d405580c6003402a823d028e08d40e48239014e111c0c8406380aa004411e8063048e051c0e484170471018e02a825900aa004411e81470ad608fc0e486a908ba2b8a02ac14700aa004411e807b0182015400882b5047a047455382d70c3637a4031828f0499030615a8a8903a501ee553824680ab004411e8033024614640f0867f0c4a165a008c01100aa01ec0608253039203e43ad81d281f308f4019816f04f603360a1867503c103060a382370182092c45a811a8183051c03b8251046e08f4152811b047e0ae421c869a80f7087c0a3822e80ab01ec124805504c60af406080538ad6014a02ac249030201540f381110183034c113407b847a00cc060807f047e01ec33185d300e23424072813911b201d2049c0e503e204e2029c1ab047d004604980f9002200b407f8001005615ac11f8053031e3cdc08d40538ad608fc03c8265019a075c02b827700ba014a066c05f00a7033411b401181f2024c11e800d0022098c2b58249047e0af416081e7051e018409b404180a6062a01ac035008100de01a803683b307640c541a18342062a016c035005a062a07fc18b006a03fa022c045031500e601c818a81c303840c54159806a0562005c035001506de01a81b680ab01540c5415782ae062a167c9990315003e007818a859725540c541b5806a06d207ac03501e90a16142818a813302640c542c9806a39f20d5c1ab0315085610a818a84f309e40c54087810e062a062c0c50315032e065818a840f00d41034083806a020a073c0e70315018e031818a80b700d402d4059806a0162012c0350049069e0d3818a85430a840c542c7896e062a08bc1170315091e01a82468587188c0c542c191da062a15fc68b03150aee1c4818a856f0e140c5417982f2062a157cced03150ab630b818a854f173c0c542a5806a0bb2151cdfb03150a7e796818a853b34f40c5429b8b7a062a14cc54903150a5e192818a852700d41f74291894e062a146c0351bcd0a2e48c818a851300d473442879c1a062a13fcebd031509f6269818a847708ec0c5423d847a062a13dc51f0315098e01a89a084b300d44304233806a08ca116c0350459094e01a87c084a300d451a424d806a28a2115c0350455092e01a8a36849300d4415423f806a1c92114c035045108e601a885e846f00d442d4235806a1b3a117c0350f25089e01a899e844b00d41134221806a089210fc0351335086e01a821a843300d410c4213875a062a108c3bd031508261e0818a83f30f140c541e9879a062a0f3c035132d0206040818a83c3152c0c541df8796062a0edc4d10315075e01a87ee830f00d40c341d3806a1f1a0e4c0350e99068e290818a832f08bc0c54181806a24a20b7c0350f01046e01a8956820300d40b74011806a0034008895d0096))) (q (q (ReplayFast.packedGroup 6 0x9c01a8019000a00b4032801b003204444b98283000a04440328041136e3d0419082cd073202d2020c10501010066000801b0906019402186fb12e6258422c856b060e01dc4b48519023a047c0208019098602e4149806d000d010e00d8483007b00e401980ad01fe02ec54b80218086007c034401b812e006c13f82a1007a065c01980ad01fe008405d8047171900f600d89750192258200dc065000a00f44b989750092006c0d3889b01de24bc085857f052a2b7402f403d800200f41038459000a0e9c2408097015a018c016801b034e02ac30d8621017a174469a814105460a7c4dc80fb00ba0244313800700d602cc076403d800200141d38063005a050c15682830cea017401e4035804e036a00dc001005a01cc00d4027806a009c0a3848500ca003435d875b0f161e6c69a80a50bca1f3c63680a301961f5a01ac027028e1214032800d0d76047c0ff827500661f3c02b80af1c5a39943ad879a804f051c242809d00f6097413a80bb04fe0db401a8edf038e047c0428b91023a090c013407b8106051c04e804b800237a4015856b0092051c03d81030096069c3988c051662016c3af408383be1214032814701061e2c13d8197019900d6032808301921f3a008c035002102960528010808b04f4008400f808a003a068c0d1001d025604a800e822b055c008410f82c20042080c149002103de464801081eb087400740ef849e0042074c1ab002102e605c800e81c72ddc00740df84160042067c2c70021032e0f9800e81930b0400840c7857e0042062c1790021030e1578010816b2aa400840ab85a6004204ecaab0021026614d800e80cb019400740979a7e0042044c291001d0206798801080fb2f0400740799ae6004202dc2ef001d01661b4800e80af0d34007404f88ea003a026c473001d012611e80108077084c00740398572004201bc2d70021008e000814700762f8a002c0050022003c0fc800103ea015a002c023007200dc00282888073016400081f70271008e02c8011001e07e411e80010046027415881528047000401c81f7034e008c0ce80488047000401c81eb1d86069c0bf81f70902008c0d381b1001e07e460e4049801e07e40cf813b04de02fc59d4023801e07e459d800f03f2013c0268043001e07e405f820f0bde008a01cc0510072012417580b48073003c0fc8039034e06cc60e4043801e07e45c6805b16e22e24021825b04c22e0c7218b6e80b7003c0fc8b7100b62e22034c00f002208f40fc8b7d03520a0409d405b8206096c5c2826d17050166008800f03f2015e11e8c088087003c0fc8f41059a0a345c6403f903e068c432401d87ee02c41cd401b805a015c060401788ee003a008c001001e005c008801b001a15ec6718111011205a40aa81e3020a076200dc00f1dbe004400d8097028e114c2b58de902ea04840ea802b01fa11d407480e10381005e007801d002e12141048011022205dc07f8b08803b005c2418011023e04e46718111052619546494017801e016c2428209003600fc0088059089a075406e86590c76010c03c8173000211cc08f813901220da407f8063069612040a78223016202cc003801700ba007202dc0590022010c03c801b02e605ec08e4059807e0164182813880b315ac0084043807e00040218199013e04e2021c00f007e004400d844d0646075201fc01b00020394055800f090a006c23b865d18be198c2e9865918da0484104801105360a8c14f80e703fa017404884cd018206bc0b3840f03a90076068823b0311004600780111486006c0718ce3001e031c008803f0422010c2428147003a0162021c03f0022030c21e8043018d00fe00780c7002200fc061847300b500fe13a803e803b0184065801c80b7045c00e404385960072008c15b001e004401f801b02be05c409082090086043c71280a3027d010e0088001003604840b8815f007e016c0a5807d027e03cc5f180430ad2080c0348199041a06fa03ec00f0022057c02d814b04120a740648269165d016e1dd800e8023006c242805b001e051c0ad810f00fa1124008825c80fb003c0a3803f02b605c40878493051e028c008c29d002100fe00080cf028e121400d805b023e00fc0408519013201042c284c3014e0ac4077807d03da037c02e806101e901f600781f9090a006c02d8147069a01f40578e2d01fa04140c1407d801e051c0ad814b021e04c403e81970716031207ac25d000d03be067848500361d6c02d40df801e07e40f281ed03f606840a640cf82be003c0a284770cae35ec022813114860072064c15502b606f406e827d151d031612e805d000d018e016806280bf00b412f80fe807b04a4003401b801e006c76f805f000207e40648169026211dc0ca8a430cae059400e8d7b021601fc2bf80c502da07ec191825f007a0fdc07280750272026c03640c9801e006c0fc805f000203240af81550ad60ab414282c502860aec0e2805d0112192c33a81e300ea0a2c07284cd081e03040b340c9801e065c13d81f908ee197462f81e08037003c02f801b02c6061423b86570286043a02fc01b028e058c007819704f607e40a3801b019a043a013c4cb004e040a01ecdd902d9008600781f901fe09fc6034007800e00ac13b401b83ba003c067801b0022008401e4023969a05745b44021801e033c00d8a430002) (ReplayFast.packedGroup 5 0x124019800901be2ffc138827318122bb424880f908dd002e01580e080130124601400788fe001606d81130007001400580170006001c3ab87590ae200143a78745008a038a002c0170006001c3ab86a3000a0e9c0068759001209d405081db026d003600283a7002e000c00387570e8a031406782750d3e07bc3a9400b802e000c3a7803b0d46028428c800b0cea35ec0be807c8017000c00b86a300920152003c009000e000c00b8745008a026402582750e9d002600180da800f000c00b800d022215ac3a987450e9e1d440f480dd1d3a0452001c0170006051c0168005001e2194011801110d9000e00c80150012002c0198283011a000c0b7810d01e601fc00f86550025000e0008019011a002c1418007099a3b7c007814700562f8c436800301ca006c05488768037013c21c8660800700040158be3028e03fc0468283000e000c30a8075010d000e000808d0506001c0048109026606b40178001090202341418007031a11bc001839300610066000800b1dbe003c0a38019003604e404f81070162035c1fb806f04ae20c4010802d05060072010c00101620fdc019800510ca02dc063887909060094014803f172d00760008edf01fe018c240800708de12ec1ab81ce8037000404d81388033051c0078edf01d603c41028019000202c40c981cd024a0ac404780ff08da11ac0148020803300040a3800f1dbe0394079886d0032081409580f101d6002c024808b003603fc240846f03260144576401b82b21084213846e803300b407a800510c9002e000800f028e002c5f1886d00ba3b7c00c8481000a00b4033801d08de013c76f804900660d2c5948139012203642e6863b00b100660058147001e2f8c436886501fe00440398049006604bc06a4011809e10dc02d809507f5003e02682871dbe197462f804903d20154007804d050e198c312804901be00da007c001009a0a1c32b8d7b0022003c76f865d18be07a40a3807f0032006c22c8295007204e407281271a12218c439800505161334060401b80e221c407b887280330134143865d18be01240f480468023004403f80188023010400888128033000440e80e905620aac0498d08802f009c00c801b006a012400b865d18be07a401e8043008f014c7a040438086012400b86630c4a040401b4043807a3b7c02484590ad60a5403b803902720394684810f12dd00f601e804180820ac42d880de8083012400b86630c4a00da01ec01101a624ca01cc0010092024408380d100ba1dda00dc019004e036c0f4801b015a03fc05d8a990079006e0008005002e00e432e8c5f005a0a0c132821500ba001c26680e68033)) (q (ReplayFast.packedGroup 2 0x3c006800b1bd1003e00280030066012476f8007056200dc3108c5f00aa054403082750c3635ec004800f10d6209409a8088801f0ac406182b71035003643482b710fd002600382b1000603f40248033006e01e430d861d02a2117c23380bd0c760b6405f8058800f04b40008005000e3b7c05382a905d6) (ReplayFast.packedGroup 1 0x5000600040048edf000e0ac40248033006e186c310815118be018413a825d00aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24964 : (runProg 6 (evenMask 217) (s24964,get4 s24964 0) p24964).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h28 h64 h78 h79 h80 h87 h90 h93 h126 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u29 := (R u93 Z1466 93)
  have u94 := (R u126 (R u93 (R u78 Z1555 78) 93) 126)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u122 := (R (R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126) u128 128)
  have u118 := (R (R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126) u128 128)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u114 := (R u122 (R u118 (R u113 Z2553 113) 118) 122)
  have u54 := (R u118 Z2734 118)
  have u58 := (R u122 Z2946 122)
  have good : Claims4 f s24964 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5212 u79 79),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1152,Z5795,Z1152,Z1152⟩,⟨(R Z2179 u58 58),(R (R (R Z7659 u64 64) u94 94) u128 128),(R Z2179 u58 58),(R Z2179 u58 58)⟩,Z3510⟩,⟨⟨(R u1 Z206 1),(R Z5313 u87 87),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1403,(R (R Z6100 u64 64) u128 128),Z1403,Z1403⟩,(R u109 (R u107 Z2419 107) 109),Z3854⟩,⟨⟨(R u43 Z525 43),Z5482,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1779,(R (R (R Z6598 u64 64) u94 94) u128 128),Z1779,Z1779⟩,(R u118 (R u113 Z2714 113) 118),Z4474⟩,⟨⟨Z990,Z5665,Z990,Z990⟩,⟨Z1996,(R (R Z7117 u64 64) u128 128),Z1996,Z1996⟩,(R u107 Z3037 107),(R Z4971 u87 87)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5231 u79 79) u87 87),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1173,Z5817,Z1173,Z1173⟩,⟨(R u107 Z2232 107),(R (R (R Z7767 u28 28) u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3617⟩,⟨⟨(R u78 Z291 78),(R Z5339 u87 87),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1464,Z6174,Z1464,Z1464⟩,(R u113 Z2515 113),Z3886⟩,⟨⟨(R u80 Z592 80),Z5505,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1858,Z6781,Z1858,Z1858⟩,Z2797,Z4610⟩,⟨⟨Z1024,Z5686,Z1024,Z1024⟩,⟨Z2044,(R (R Z7201 u64 64) u128 128),Z2044,Z2044⟩,Z3211,Z5013⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5272 u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1240,Z5840,Z1240,Z1240⟩,(R u43 Z2249 43),Z3682⟩,⟨⟨(R u8 Z356 8),Z5416,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1590,(R (R Z6346 u64 64) u128 128),Z1590,Z1590⟩,(R u113 Z2612 113),(R Z4194 u79 79)⟩,⟨⟨(R Z749 u16 16),(R Z5547 u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1885,(R (R Z6900 u64 64) u128 128),Z1885,Z1885⟩,Z2846,(R Z4921 u79 79)⟩,⟨⟨Z1041,Z5753,Z1041,Z1041⟩,⟨Z2063,(R Z7414 u94 94),Z2063,Z2063⟩,Z3351,Z5031⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z5291 u79 79),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u26 Z1324 26),Z5972,(R u26 Z1324 26),(R u26 Z1324 26)⟩,(R u45 Z2306 45),Z3763⟩,⟨⟨(R u65 Z446 65),Z5450,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u80 Z1668 80),(R Z6458 u94 94),(R u80 Z1668 80),(R u80 Z1668 80)⟩,Z2662,Z4330⟩,⟨⟨(R (R Z931 u90 90) u114 114),(R Z5567 u87 87),(R (R Z931 u90 90) u114 114),(R (R Z931 u90 90) u114 114)⟩,⟨Z1956,(R (R Z6981 u64 64) u128 128),Z1956,Z1956⟩,(R Z2891 u128 128),Z4947⟩,⟨⟨Z1106,Z5771,Z1106,Z1106⟩,⟨Z2092,(R Z7502 u28 28),Z2092,Z2092⟩,Z3439,Z5051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5216 u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1156,Z5799,Z1156,Z1156⟩,⟨(R u43 Z2212 43),(R (R Z7677 u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3525⟩,⟨⟨(R u65 Z232 65),Z5320,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1410,Z6124,Z1410,Z1410⟩,(R Z2457 u16 16),Z3861⟩,⟨⟨(R u107 Z547 107),Z5488,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u43 Z1789 43),(R (R Z6670 u64 64) u128 128),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u126 (R u118 Z2762 118) 126),Z4498⟩,⟨⟨Z996,Z5669,Z996,Z996⟩,⟨Z2020,(R Z7139 u94 94),Z2020,Z2020⟩,(R u107 Z3045 107),(R Z4975 u87 87)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5249 u79 79),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u8 Z1207 8),Z5822,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u107 Z2236 107),(R (R (R Z7790 u64 64) u94 94) u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3632⟩,⟨⟨(R u8 Z302 8),Z5378,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R (R (R u93 (R Z1515 u77 77) 93) u94 94) u125 125),(R (R Z6232 u64 64) u128 128),(R (R (R u93 (R Z1515 u77 77) 93) u94 94) u125 125),(R (R (R u93 (R Z1515 u77 77) 93) u94 94) u125 125)⟩,(R (R u113 Z2521 113) u114 114),Z4064⟩,⟨⟨(R u80 Z603 80),(R Z5524 u87 87),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1864,Z6801,Z1864,Z1864⟩,Z2815,Z4630⟩,⟨⟨Z1028,Z5690,Z1028,Z1028⟩,⟨Z2050,Z7242,Z2050,Z2050⟩,(R Z3236 u64 64),Z5017⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5277 u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1250 u72 72) u87 87),Z5847,(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,(R u107 Z2269 107),Z3688⟩,⟨⟨(R u8 Z363 8),(R Z5423 u87 87),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u93 Z1602 93),Z6384,(R u93 Z1602 93),(R u93 Z1602 93)⟩,(R u113 Z2617 113),(R Z4208 u79 79)⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R Z5553 u87 87),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1889,Z6934,Z1889,Z1889⟩,(R (R Z2861 u54 54) u64 64),(R Z4927 u79 79)⟩,⟨⟨(R Z1067 u29 29),Z5757,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R u8 Z2067 8),Z7429,(R u8 Z2067 8),(R u8 Z2067 8)⟩,Z3380,Z5036⟩⟩,⟨⟨⟨Z177,(R Z5295 u79 79),Z177,Z177⟩,⟨(R Z1383 u28 28),Z6018,(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u45 Z2311 45),Z3794⟩,⟨⟨(R u26 Z475 26),Z5466,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6470,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2672,Z4349⟩,⟨⟨Z958,(R Z5572 u87 87),Z958,Z958⟩,⟨(R Z1967 u54 54),Z7016,(R Z1967 u54 54),(R Z1967 u54 54)⟩,(R u126 (R u122 Z2978 122) 126),Z4956⟩,⟨⟨Z1124,Z5776,Z1124,Z1124⟩,⟨(R Z2099 u72 72),(R (R (R Z7538 u64 64) u94 94) u128 128),(R Z2099 u72 72),(R Z2099 u72 72)⟩,Z3464,(R (R Z5194 u79 79) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5221 u79 79),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1161,Z5804,Z1161,Z1161⟩,⟨(R u43 Z2222 43),(R Z7699 u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3572⟩,⟨⟨Z247,Z5324,Z247,Z247⟩,⟨Z1447,(R Z6134 u94 94),Z1447,Z1447⟩,(R u80 Z2479 80),Z3866⟩,⟨⟨(R Z559 u79 79),Z5494,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u107 Z1827 107),(R (R Z6706 u64 64) u128 128),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u126 (R u118 Z2775 118) 126),Z4564⟩,⟨⟨Z1005,Z5676,Z1005,Z1005⟩,⟨Z2025,(R (R Z7151 u64 64) u128 128),Z2025,Z2025⟩,(R (R (R Z3074 u28 28) u58 58) u64 64),Z4993⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5253 u79 79),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u8 Z1213 8),Z5827,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u107 Z2240 107),(R (R Z7826 u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3641⟩,⟨⟨(R u8 Z310 8),Z5386,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1572,Z6304,Z1572,Z1572⟩,Z2575,Z4086⟩,⟨⟨(R u80 Z609 80),(R Z5528 u87 87),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨Z1875,(R (R Z6828 u64 64) u128 128),Z1875,Z1875⟩,Z2821,Z4664⟩,⟨⟨Z1032,Z5695,Z1032,Z1032⟩,⟨Z2054,(R Z7259 u94 94),Z2054,Z2054⟩,(R (R Z3260 u125 125) u128 128),Z5022⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5281 u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1254,Z5856,Z1254,Z1254⟩,(R u107 Z2273 107),Z3715⟩,⟨⟨(R u8 Z372 8),(R Z5427 u87 87),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1625,(R Z6416 u94 94),Z1625,Z1625⟩,Z2645,(R Z4228 u79 79)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5558 u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u109 Z1918 109),Z6953,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u118 Z2867 118),(R Z4931 u79 79)⟩,⟨⟨(R Z1091 u87 87),Z5762,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2077,(R (R Z7443 u64 64) u128 128),Z2077,Z2077⟩,Z3395,Z5041⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z5300 u79 79),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1389,Z6042,Z1389,Z1389⟩,(R u45 Z2330 45),Z3818⟩,⟨⟨(R u78 Z496 78),Z5470,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1746,(R Z6498 u94 94),Z1746,Z1746⟩,(R Z2676 u114 114),Z4354⟩,⟨⟨Z971,(R Z5577 u87 87),Z971,Z971⟩,⟨Z1973,Z7076,Z1973,Z1973⟩,(R u43 Z3005 43),Z4960⟩,⟨⟨(R u118 Z1131 118),Z5782,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7577 u64 64) u128 128),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3489,(R Z5201 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5227 u79 79) u87 87),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1167,Z5810,Z1167,Z1167⟩,⟨(R u107 Z2226 107),(R (R (R Z7747 u28 28) u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3613⟩,⟨⟨(R Z272 u14 14),(R Z5333 u87 87),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1459,Z6148,Z1459,Z1459⟩,(R u113 Z2511 113),Z3881⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z5499,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1849,Z6736,Z1849,Z1849⟩,Z2787,Z4576⟩,⟨⟨Z1018,Z5681,Z1018,Z1018⟩,⟨Z2032,(R (R Z7162 u64 64) u128 128),Z2032,Z2032⟩,Z3087,Z4998⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5268 u79 79),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u8 Z1218 8),Z5832,(R u8 Z1218 8),(R u8 Z1218 8)⟩,(R u43 Z2245 43),Z3671⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z5402,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1580,(R Z6316 u94 94),Z1580,Z1580⟩,(R u113 Z2602 113),Z4108⟩,⟨⟨(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110),(R Z5543 u87 87),(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110),(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110)⟩,⟨Z1881,(R (R (R Z6855 u64 64) u94 94) u128 128),Z1881,Z1881⟩,(R Z2836 u87 87),Z4694⟩,⟨⟨Z1037,Z5701,Z1037,Z1037⟩,⟨(R u8 Z2059 8),(R Z7401 u28 28),(R u8 Z2059 8),(R u8 Z2059 8)⟩,Z3319,Z5026⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5286 u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1304 u90 90),Z5863,(R Z1304 u90 90),(R Z1304 u90 90)⟩,(R u107 Z2278 107),Z3759⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z5445,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R Z6448 u64 64) u128 128),(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,Z2649,Z4254⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5562 u87 87),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 Z1931 109),Z6965,(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2876,(R Z4936 u79 79)⟩,⟨⟨Z1098,Z5767,Z1098,Z1098⟩,⟨Z2083,(R Z7455 u94 94),Z2083,Z2083⟩,Z3433,Z5046⟩⟩,⟨⟨⟨(R Z193 u72 72),(R Z5306 u79 79),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1395,(R Z6066 u94 94),Z1395,Z1395⟩,(R u45 (R u43 Z2393 43) 45),Z3829⟩,⟨⟨(R Z509 u90 90),Z5476,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1768,(R (R (R Z6566 u28 28) u64 64) u128 128),Z1768,Z1768⟩,(R u49 Z2694 49),(R Z4384 u87 87)⟩,⟨⟨(R Z985 u87 87),(R Z5583 u87 87),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1982,(R Z7109 u94 94),Z1982,Z1982⟩,(R u107 Z3028 107),Z4965⟩,⟨⟨(R u118 Z1140 118),Z5789,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2155,(R Z7644 u28 28),Z2155,Z2155⟩,Z3498,(R Z5205 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5213 u79 79),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1153,Z5796,Z1153,Z1153⟩,⟨(R u122 Z2197 122),(R (R Z7666 u64 64) u128 128),(R u122 Z2197 122),(R u122 Z2197 122)⟩,Z3517⟩,⟨⟨(R u65 Z221 65),Z5315,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1407,Z6110,Z1407,Z1407⟩,(R u109 (R u107 Z2420 107) 109),Z3858⟩,⟨⟨(R u43 Z530 43),Z5483,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R Z1780 u114 114),(R (R (R Z6600 u64 64) u94 94) u128 128),(R Z1780 u114 114),(R Z1780 u114 114)⟩,(R u113 Z2719 113),Z4476⟩,⟨⟨Z992,Z5666,Z992,Z992⟩,⟨Z2006,Z7122,Z2006,Z2006⟩,(R u107 Z3041 107),(R Z4972 u87 87)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5232 u79 79) u87 87),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1201,Z5818,Z1201,Z1201⟩,⟨(R u107 Z2233 107),(R (R (R Z7775 u64 64) u94 94) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3618⟩,⟨⟨(R u78 Z293 78),Z5358,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R Z1465 u90 90),Z6190,(R Z1465 u90 90),(R Z1465 u90 90)⟩,(R u113 Z2516 113),(R Z4054 u79 79)⟩,⟨⟨(R u80 Z596 80),Z5507,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1859,Z6788,Z1859,Z1859⟩,Z2807,Z4624⟩,⟨⟨Z1025,Z5687,Z1025,Z1025⟩,⟨Z2047,Z7215,Z2047,Z2047⟩,(R Z3232 u64 64),Z5014⟩⟩,⟨⟨⟨Z87,(R Z5273 u79 79),Z87,Z87⟩,⟨Z1242,Z5842,Z1242,Z1242⟩,(R u43 Z2250 43),Z3683⟩,⟨⟨(R u8 Z357 8),(R Z5419 u87 87),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1591,(R (R Z6348 u64 64) u128 128),Z1591,Z1591⟩,(R u113 Z2613 113),(R Z4196 u79 79)⟩,⟨⟨Z750,(R Z5548 u87 87),Z750,Z750⟩,⟨Z1886,Z6904,Z1886,Z1886⟩,Z2847,(R Z4922 u79 79)⟩,⟨⟨Z1042,Z5754,Z1042,Z1042⟩,⟨(R u8 Z2064 8),(R (R Z7422 u64 64) u128 128),(R u8 Z2064 8),(R u8 Z2064 8)⟩,Z3372,Z5032⟩⟩,⟨⟨⟨(R u8 Z160 8),(R Z5292 u79 79),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R (R (R u26 Z1330 26) u28 28) u58 58),Z5976,(R (R (R u26 Z1330 26) u28 28) u58 58),(R (R (R u26 Z1330 26) u28 28) u58 58)⟩,(R u45 Z2308 45),Z3764⟩,⟨⟨(R Z455 u77 77),Z5451,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R (R Z1673 u94 94) u128 128),(R Z6460 u94 94),(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,Z2663,Z4332⟩,⟨⟨(R (R Z933 u90 90) u114 114),(R Z5568 u87 87),(R (R Z933 u90 90) u114 114),(R (R Z933 u90 90) u114 114)⟩,⟨(R Z1964 u54 54),(R (R Z6992 u28 28) u94 94),(R Z1964 u54 54),(R Z1964 u54 54)⟩,(R u122 (R u113 Z2921 113) 122),Z4951⟩,⟨⟨Z1107,Z5773,Z1107,Z1107⟩,⟨Z2096,Z7507,Z2096,Z2096⟩,Z3460,Z5053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5217 u79 79),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1157,Z5801,Z1157,Z1157⟩,⟨(R u43 Z2213 43),(R (R Z7681 u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3536⟩,⟨⟨(R u65 Z233 65),Z5321,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1411,Z6126,Z1411,Z1411⟩,(R (R Z2458 u16 16) u64 64),Z3862⟩,⟨⟨(R u107 Z548 107),Z5489,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u107 Z1815 107),(R (R Z6672 u64 64) u128 128),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u126 (R u118 Z2768 118) 126),Z4500⟩,⟨⟨Z999,Z5671,Z999,Z999⟩,⟨Z2021,(R (R (R Z7144 u64 64) u94 94) u128 128),Z2021,Z2021⟩,Z3047,(R Z4976 u87 87)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5250 u79 79),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u8 Z1209 8),Z5823,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u107 Z2237 107),(R (R (R Z7795 u64 64) u94 94) u128 128),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3633⟩,⟨⟨(R u8 Z305 8),Z5379,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R (R (R u93 (R Z1516 u77 77) 93) u94 94) u125 125),Z6296,(R (R (R u93 (R Z1516 u77 77) 93) u94 94) u125 125),(R (R (R u93 (R Z1516 u77 77) 93) u94 94) u125 125)⟩,(R u49 Z2525 49),(R Z4068 u87 87)⟩,⟨⟨(R u80 Z604 80),(R Z5525 u87 87),(R u80 Z604 80),(R u80 Z604 80)⟩,⟨Z1867,(R (R Z6805 u64 64) u128 128),Z1867,Z1867⟩,Z2816,Z4652⟩,⟨⟨Z1029,Z5692,Z1029,Z1029⟩,⟨Z2051,(R (R Z7247 u64 64) u128 128),Z2051,Z2051⟩,Z3237,Z5018⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5278 u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1251 u72 72) u87 87),Z5849,(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,(R u107 Z2270 107),Z3707⟩,⟨⟨(R u8 Z365 8),(R Z5424 u87 87),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1605,(R (R Z6398 u64 64) u128 128),Z1605,Z1605⟩,Z2626,(R Z4214 u79 79)⟩,⟨⟨(R u80 (R (R Z828 u72 72) u79 79) 80),(R Z5554 u87 87),(R u80 (R (R Z828 u72 72) u79 79) 80),(R u80 (R (R Z828 u72 72) u79 79) 80)⟩,⟨Z1890,(R Z6937 u94 94),Z1890,Z1890⟩,(R (R Z2864 u54 54) u64 64),(R Z4928 u79 79)⟩,⟨⟨(R Z1068 u29 29),Z5758,(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨(R u8 Z2068 8),(R (R Z7433 u64 64) u128 128),(R u8 Z2068 8),(R u8 Z2068 8)⟩,Z3392,Z5037⟩⟩,⟨⟨⟨Z181,(R Z5297 u79 79),Z181,Z181⟩,⟨(R Z1385 u28 28),(R (R Z6026 u64 64) u128 128),(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R u109 Z2319 109),Z3795⟩,⟨⟨(R u78 Z486 78),Z5467,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6476,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2673,Z4350⟩,⟨⟨Z959,(R Z5573 u87 87),Z959,Z959⟩,⟨(R Z1968 u54 54),Z7022,(R Z1968 u54 54),(R Z1968 u54 54)⟩,(R u126 (R u122 Z2984 122) 126),Z4957⟩,⟨⟨(R u118 Z1125 118),Z5778,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R Z2100 u72 72),(R (R Z7560 u64 64) u128 128),(R Z2100 u72 72),(R Z2100 u72 72)⟩,Z3465,(R Z5198 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5223 u79 79) u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1163,Z5806,Z1163,Z1163⟩,⟨(R u43 Z2223 43),(R (R (R Z7704 u64 64) u94 94) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3575⟩,⟨⟨(R u8 Z251 8),Z5326,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1448,Z6138,Z1448,Z1448⟩,(R (R Z2482 u110 110) u128 128),Z3868⟩,⟨⟨Z565,Z5495,Z565,Z565⟩,⟨(R u107 Z1828 107),(R (R Z6708 u64 64) u128 128),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u118 Z2776 118),Z4570⟩,⟨⟨Z1008,Z5677,Z1008,Z1008⟩,⟨Z2026,Z7152,Z2026,Z2026⟩,(R (R (R Z3075 u28 28) u58 58) u64 64),Z4994⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5254 u79 79),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u8 Z1215 8),Z5828,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u107 Z2241 107),(R (R Z7836 u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3652⟩,⟨⟨Z320,Z5389,Z320,Z320⟩,⟨Z1577,Z6306,Z1577,Z1577⟩,(R u49 Z2576 49),Z4088⟩,⟨⟨Z615,(R Z5529 u87 87),Z615,Z615⟩,⟨Z1876,(R (R Z6839 u28 28) u94 94),Z1876,Z1876⟩,Z2827,Z4672⟩,⟨⟨Z1033,Z5697,Z1033,Z1033⟩,⟨(R u8 Z2056 8),(R (R (R Z7264 u64 64) u94 94) u128 128),(R u8 Z2056 8),(R u8 Z2056 8)⟩,(R (R Z3261 u125 125) u128 128),Z5023⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5282 u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1292 93),Z5857,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u107 Z2274 107),Z3719⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z5428 u87 87),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),Z6426,(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,Z2646,(R Z4238 u79 79)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5559 u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u109 Z1924 109),Z6959,(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u118 Z2869 118),(R Z4932 u79 79)⟩,⟨⟨Z1095,Z5763,Z1095,Z1095⟩,⟨Z2078,(R (R Z7444 u28 28) u94 94),Z2078,Z2078⟩,Z3399,Z5042⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z5302 u79 79),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1390,Z6044,Z1390,Z1390⟩,(R u45 Z2331 45),Z3825⟩,⟨⟨(R u78 Z498 78),Z5472,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1754,(R Z6538 u28 28),Z1754,Z1754⟩,(R Z2677 u114 114),Z4356⟩,⟨⟨Z982,(R Z5578 u87 87),Z982,Z982⟩,⟨Z1976,Z7089,Z1976,Z1976⟩,(R u43 Z3009 43),Z4961⟩,⟨⟨Z1133,Z5783,Z1133,Z1133⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R (R Z7596 u28 28) u64 64) u128 128),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3491,(R Z5202 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5228 u79 79) u87 87),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1168,Z5811,Z1168,Z1168⟩,⟨(R u107 Z2227 107),(R (R (R Z7753 u28 28) u64 64) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3614⟩,⟨⟨(R u78 Z281 78),(R Z5335 u87 87),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R Z1460 u90 90),Z6158,(R Z1460 u90 90),(R Z1460 u90 90)⟩,(R u113 Z2512 113),Z3883⟩,⟨⟨(R Z589 u28 28),Z5500,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1850,Z6742,Z1850,Z1850⟩,Z2791,Z4586⟩,⟨⟨Z1020,Z5682,Z1020,Z1020⟩,⟨Z2035,(R (R Z7166 u64 64) u128 128),Z2035,Z2035⟩,(R u122 Z3093 122),Z4999⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5269 u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u8 Z1220 8),Z5834,(R u8 Z1220 8),(R u8 Z1220 8)⟩,(R u43 Z2246 43),Z3672⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),Z5403,(R (R (R Z350 u72 72) u79 79) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨Z1581,Z6326,Z1581,Z1581⟩,(R u113 Z2603 113),Z4110⟩,⟨⟨(R Z746 u16 16),(R Z5544 u87 87),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1882,(R (R Z6873 u64 64) u128 128),Z1882,Z1882⟩,(R Z2837 u87 87),Z4696⟩,⟨⟨Z1038,Z5702,Z1038,Z1038⟩,⟨Z2060,Z7406,Z2060,Z2060⟩,Z3322,Z5028⟩⟩,⟨⟨⟨Z139,(R Z5287 u79 79),Z139,Z139⟩,⟨(R u26 Z1312 26),Z5865,(R u26 Z1312 26),(R u26 Z1312 26)⟩,(R u45 Z2299 45),Z3760⟩,⟨⟨Z406,Z5447,Z406,Z406⟩,⟨Z1656,Z6450,Z1656,Z1656⟩,Z2651,Z4256⟩,⟨⟨(R u26 Z894 26),(R Z5563 u87 87),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u109 Z1936 109),(R (R Z6970 u64 64) u128 128),(R u109 Z1936 109),(R u109 Z1936 109)⟩,(R u118 Z2878 118),Z4937⟩,⟨⟨Z1100,Z5768,Z1100,Z1100⟩,⟨Z2086,(R (R (R Z7460 u64 64) u94 94) u128 128),Z2086,Z2086⟩,Z3434,Z5047⟩⟩,⟨⟨⟨Z194,(R Z5307 u79 79),Z194,Z194⟩,⟨Z1397,(R Z6068 u94 94),Z1397,Z1397⟩,(R u45 (R u43 Z2394 43) 45),Z3830⟩,⟨⟨Z512,Z5477,Z512,Z512⟩,⟨Z1772,(R (R (R Z6568 u28 28) u64 64) u128 128),Z1772,Z1772⟩,(R u49 Z2700 49),(R Z4402 u87 87)⟩,⟨⟨Z986,(R Z5585 u87 87),Z986,Z986⟩,⟨(R u118 Z1985 118),Z7110,(R u118 Z1985 118),(R u118 Z1985 118)⟩,(R u107 Z3031 107),(R Z4967 u87 87)⟩,⟨⟨(R Z1142 u94 94),Z5791,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R Z2176 u58 58),(R Z7646 u28 28),(R Z2176 u58 58),(R Z2176 u58 58)⟩,Z3500,(R Z5207 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5214 u79 79),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1154,Z5797,Z1154,Z1154⟩,⟨(R u122 Z2201 122),(R (R Z7672 u64 64) u128 128),(R u122 Z2201 122),(R u122 Z2201 122)⟩,Z3519⟩,⟨⟨(R u65 Z226 65),Z5317,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1408,Z6112,Z1408,Z1408⟩,Z2435,Z3859⟩,⟨⟨(R u43 Z531 43),Z5485,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1782 u114 114),Z6606,(R Z1782 u114 114),(R Z1782 u114 114)⟩,(R u113 Z2720 113),Z4482⟩,⟨⟨Z993,Z5667,Z993,Z993⟩,⟨Z2017,(R Z7131 u28 28),Z2017,Z2017⟩,(R u107 Z3042 107),(R Z4973 u87 87)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5234 u79 79) u87 87),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u8 Z1204 8),Z5819,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u107 Z2234 107),(R (R (R Z7781 u64 64) u94 94) u128 128),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3619⟩,⟨⟨(R Z296 u72 72),Z5374,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1503 93),(R Z6198 u94 94),(R u93 Z1503 93),(R u93 Z1503 93)⟩,(R u113 Z2517 113),(R Z4056 u79 79)⟩,⟨⟨Z599,(R Z5522 u87 87),Z599,Z599⟩,⟨Z1862,(R (R Z6792 u64 64) u128 128),Z1862,Z1862⟩,Z2809,Z4626⟩,⟨⟨Z1026,Z5688,Z1026,Z1026⟩,⟨Z2048,(R (R Z7237 u64 64) u128 128),Z2048,Z2048⟩,(R Z3234 u64 64),Z5015⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5274 u79 79),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1245,Z5843,Z1245,Z1245⟩,(R u43 Z2251 43),Z3684⟩,⟨⟨(R u8 Z359 8),(R Z5421 u87 87),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1592,Z6356,Z1592,Z1592⟩,(R u113 Z2614 113),(R (R Z4200 u79 79) u87 87)⟩,⟨⟨(R u80 (R u78 Z815 78) 80),(R Z5550 u87 87),(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨Z1887,Z6905,Z1887,Z1887⟩,Z2850,(R (R Z4923 u79 79) u87 87)⟩,⟨⟨(R Z1063 u29 29),Z5755,(R Z1063 u29 29),(R Z1063 u29 29)⟩,⟨(R u8 Z2065 8),(R Z7424 u28 28),(R u8 Z2065 8),(R u8 Z2065 8)⟩,Z3375,Z5033⟩⟩,⟨⟨⟨Z165,(R Z5293 u79 79),Z165,Z165⟩,⟨(R (R (R u26 Z1331 26) u28 28) u58 58),Z5984,(R (R (R u26 Z1331 26) u28 28) u58 58),(R (R (R u26 Z1331 26) u28 28) u58 58)⟩,(R u45 Z2309 45),Z3769⟩,⟨⟨Z459,Z5464,Z459,Z459⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6462,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2664,Z4346⟩,⟨⟨(R (R Z934 u90 90) u114 114),(R Z5569 u87 87),(R (R Z934 u90 90) u114 114),(R (R Z934 u90 90) u114 114)⟩,⟨Z1965,(R (R (R Z7000 u28 28) u64 64) u128 128),Z1965,Z1965⟩,(R u122 (R u113 Z2928 113) 122),(R Z4952 u87 87)⟩,⟨⟨Z1109,Z5774,Z1109,Z1109⟩,⟨(R Z2097 u72 72),(R (R Z7511 u64 64) u128 128),(R Z2097 u72 72),(R Z2097 u72 72)⟩,Z3462,Z5055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5218 u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1158,Z5802,Z1158,Z1158⟩,⟨(R u43 Z2214 43),(R (R Z7686 u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3540⟩,⟨⟨(R u65 Z239 65),Z5322,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1444,(R Z6130 u28 28),Z1444,Z1444⟩,(R (R Z2459 u16 16) u64 64),Z3863⟩,⟨⟨(R u107 Z554 107),Z5491,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u107 Z1818 107),(R (R Z6686 u64 64) u128 128),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u126 (R u118 Z2769 118) 126),Z4554⟩,⟨⟨Z1001,Z5673,Z1001,Z1001⟩,⟨Z2022,Z7146,Z2022,Z2022⟩,Z3052,(R Z4978 u87 87)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5251 u79 79),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1210,Z5824,Z1210,Z1210⟩,⟨(R u107 Z2238 107),(R (R Z7816 u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3635⟩,⟨⟨(R u8 Z308 8),Z5381,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R (R (R u93 (R Z1517 u77 77) 93) u94 94) u125 125),Z6300,(R (R (R u93 (R Z1517 u77 77) 93) u94 94) u125 125),(R (R (R u93 (R Z1517 u77 77) 93) u94 94) u125 125)⟩,(R u49 Z2526 49),Z4082⟩,⟨⟨Z605,(R Z5526 u87 87),Z605,Z605⟩,⟨Z1873,Z6823,Z1873,Z1873⟩,Z2818,Z4656⟩,⟨⟨Z1030,Z5693,Z1030,Z1030⟩,⟨Z2052,(R (R Z7248 u28 28) u94 94),Z2052,Z2052⟩,Z3255,Z5020⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5279 u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1252 u72 72) u87 87),Z5851,(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,(R u107 Z2271 107),Z3708⟩,⟨⟨(R u8 Z366 8),(R Z5425 u87 87),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u93 Z1611 93),(R (R Z6400 u64 64) u128 128),(R u93 Z1611 93),(R u93 Z1611 93)⟩,Z2628,(R Z4218 u79 79)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5555 u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u45 Z1892 45),Z6940,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R Z2865 u64 64),(R Z4929 u79 79)⟩,⟨⟨(R u93 Z1076 93),Z5760,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u8 Z2069 8),(R Z7434 u28 28),(R u8 Z2069 8),(R u8 Z2069 8)⟩,Z3393,Z5038⟩⟩,⟨⟨⟨Z182,(R Z5298 u79 79),Z182,Z182⟩,⟨Z1387,(R (R Z6028 u64 64) u128 128),Z1387,Z1387⟩,(R u109 Z2322 109),Z3799⟩,⟨⟨Z489,Z5468,Z489,Z489⟩,⟨Z1731,(R (R Z6490 u64 64) u128 128),Z1731,Z1731⟩,Z2674,Z4351⟩,⟨⟨Z960,(R Z5574 u87 87),Z960,Z960⟩,⟨(R Z1969 u54 54),(R (R Z7026 u64 64) u128 128),(R Z1969 u54 54),(R Z1969 u54 54)⟩,(R u122 (R (R Z2996 u90 90) u114 114) 122),Z4958⟩,⟨⟨Z1127,Z5779,Z1127,Z1127⟩,⟨(R Z2101 u72 72),Z7567,(R Z2101 u72 72),(R Z2101 u72 72)⟩,Z3467,(R Z5199 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5225 u79 79) u87 87),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1164,Z5807,Z1164,Z1164⟩,⟨(R u43 Z2224 43),(R (R (R (R Z7740 u28 28) u64 64) u94 94) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3578⟩,⟨⟨(R u8 Z260 8),(R Z5330 u87 87),(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1449,Z6140,Z1449,Z1449⟩,(R u49 Z2495 49),Z3875⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z5496,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u107 Z1830 107),Z6725,(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u126 (R u118 Z2780 118) 126),Z4572⟩,⟨⟨(R Z1014 u28 28),Z5679,(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z2028,Z7158,Z2028,Z2028⟩,(R (R Z3077 u28 28) u64 64),Z4996⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5255 u79 79),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1216,Z5829,Z1216,Z1216⟩,⟨(R u43 Z2243 43),(R (R Z7841 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3654⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),Z5396,(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨Z1578,(R Z6312 u28 28),Z1578,Z1578⟩,(R u49 Z2579 49),Z4096⟩,⟨⟨(R u45 Z633 45),(R Z5531 u87 87),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1878,(R Z6843 u28 28),Z1878,Z1878⟩,Z2830,Z4689⟩,⟨⟨Z1034,Z5698,Z1034,Z1034⟩,⟨Z2057,(R (R Z7282 u64 64) u128 128),Z2057,Z2057⟩,(R Z3262 u128 128),Z5024⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5284 u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1293 93),Z5859,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u107 Z2276 107),Z3756⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R Z5430 u87 87),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R (R Z1649 u16 16) u64 64),Z6428,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,Z2647,(R Z4242 u79 79)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5560 u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u109 Z1925 109),Z6960,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u118 Z2870 118),(R Z4933 u79 79)⟩,⟨⟨Z1096,Z5764,Z1096,Z1096⟩,⟨Z2080,(R Z7448 u28 28),Z2080,Z2080⟩,Z3401,Z5043⟩⟩,⟨⟨⟨(R Z190 u72 72),(R Z5303 u79 79),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1391,Z6054,Z1391,Z1391⟩,(R u45 Z2334 45),Z3826⟩,⟨⟨Z500,Z5474,Z500,Z500⟩,⟨Z1755,(R Z6540 u28 28),Z1755,Z1755⟩,(R Z2678 u114 114),Z4358⟩,⟨⟨(R Z983 u87 87),(R Z5580 u87 87),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u118 Z1979 118),Z7101,(R u118 Z1979 118),(R u118 Z1979 118)⟩,(R u43 Z3011 43),Z4962⟩,⟨⟨(R u118 Z1134 118),Z5785,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R (R Z7604 u64 64) u94 94) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3495,(R Z5203 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5229 u79 79) u87 87),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1169,Z5813,Z1169,Z1169⟩,⟨(R u107 Z2228 107),(R (R (R Z7758 u28 28) u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3615⟩,⟨⟨(R u78 Z282 78),(R Z5336 u87 87),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R Z1461 u90 90),(R (R Z6166 u64 64) u128 128),(R Z1461 u90 90),(R Z1461 u90 90)⟩,(R u113 Z2513 113),Z3884⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z5502,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1853,(R (R Z6747 u64 64) u128 128),Z1853,Z1853⟩,Z2795,Z4592⟩,⟨⟨Z1021,Z5683,Z1021,Z1021⟩,⟨Z2038,(R Z7192 u28 28),Z2038,Z2038⟩,Z3098,Z5001⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5270 u79 79),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u8 Z1221 8),Z5836,(R u8 Z1221 8),(R u8 Z1221 8)⟩,(R u43 Z2247 43),Z3675⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),Z5411,(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨Z1582,Z6328,Z1582,Z1582⟩,(R u113 Z2604 113),Z4118⟩,⟨⟨(R Z747 u16 16),(R Z5545 u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1883,(R (R Z6877 u64 64) u128 128),Z1883,Z1883⟩,(R Z2838 u87 87),Z4706⟩,⟨⟨Z1039,Z5704,Z1039,Z1039⟩,⟨Z2061,(R (R Z7410 u64 64) u128 128),Z2061,Z2061⟩,Z3337,Z5029⟩⟩,⟨⟨⟨Z141,(R Z5288 u79 79),Z141,Z141⟩,⟨(R u26 Z1313 26),Z5867,(R u26 Z1313 26),(R u26 Z1313 26)⟩,(R u45 Z2300 45),Z3761⟩,⟨⟨Z429,Z5448,Z429,Z429⟩,⟨(R u80 Z1657 80),(R Z6454 u28 28),(R u80 Z1657 80),(R u80 Z1657 80)⟩,Z2659,Z4322⟩,⟨⟨Z906,(R Z5565 u87 87),Z906,Z906⟩,⟨Z1939,Z6971,Z1939,Z1939⟩,(R u118 Z2879 118),Z4944⟩,⟨⟨Z1101,Z5769,Z1101,Z1101⟩,⟨Z2087,(R (R Z7478 u64 64) u128 128),Z2087,Z2087⟩,Z3436,Z5048⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5309 u79 79),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1398,Z6090,Z1398,Z1398⟩,(R u45 (R u43 Z2395 43) 45),Z3831⟩,⟨⟨(R u43 Z519 43),Z5478,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1775,(R Z6578 u94 94),Z1775,Z1775⟩,(R u118 (R u113 Z2708 113) 118),(R Z4404 u87 87)⟩,⟨⟨(R Z988 u87 87),Z5663,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u118 Z1988 118),Z7112,(R u118 Z1988 118),(R u118 Z1988 118)⟩,(R u107 Z3033 107),(R Z4969 u87 87)⟩,⟨⟨Z1149,Z5792,Z1149,Z1149⟩,⟨Z2177,(R Z7647 u28 28),Z2177,Z2177⟩,Z3501,(R (R Z5208 u79 79) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5215 u79 79),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1155,Z5798,Z1155,Z1155⟩,⟨(R Z2203 u110 110),Z7675,(R Z2203 u110 110),(R Z2203 u110 110)⟩,Z3521⟩,⟨⟨(R u65 Z227 65),Z5319,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1409,Z6122,Z1409,Z1409⟩,(R Z2456 u64 64),Z3860⟩,⟨⟨(R u107 Z542 107),Z5487,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1784,(R (R Z6626 u64 64) u128 128),Z1784,Z1784⟩,(R u113 Z2726 113),Z4488⟩,⟨⟨Z995,Z5668,Z995,Z995⟩,⟨Z2018,(R (R (R Z7136 u28 28) u64 64) u128 128),Z2018,Z2018⟩,(R u107 Z3044 107),(R Z4974 u87 87)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5248 u79 79),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1206,Z5820,Z1206,Z1206⟩,⟨(R u107 Z2235 107),(R (R (R Z7786 u64 64) u94 94) u128 128),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3620⟩,⟨⟨Z300,Z5377,Z300,Z300⟩,⟨(R (R (R u93 Z1514 93) u94 94) u125 125),(R (R Z6230 u64 64) u128 128),(R (R (R u93 Z1514 93) u94 94) u125 125),(R (R (R u93 Z1514 93) u94 94) u125 125)⟩,(R u113 Z2518 113),Z4062⟩,⟨⟨(R u80 Z602 80),(R Z5523 u87 87),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1863,Z6794,Z1863,Z1863⟩,Z2810,Z4628⟩,⟨⟨Z1027,Z5689,Z1027,Z1027⟩,⟨Z2049,(R Z7238 u28 28),Z2049,Z2049⟩,(R Z3235 u64 64),Z5016⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5276 u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1248 u72 72) u87 87),Z5846,(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,(R u43 Z2252 43),Z3686⟩,⟨⟨(R u8 Z360 8),(R Z5422 u87 87),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u93 Z1599 93),(R Z6364 u28 28),(R u93 Z1599 93),(R u93 Z1599 93)⟩,(R u113 Z2616 113),(R Z4206 u79 79)⟩,⟨⟨(R u80 (R u78 Z816 78) 80),(R Z5552 u87 87),(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨Z1888,Z6933,Z1888,Z1888⟩,Z2859,(R Z4925 u79 79)⟩,⟨⟨Z1065,Z5756,Z1065,Z1065⟩,⟨Z2066,(R Z7425 u94 94),Z2066,Z2066⟩,Z3378,Z5035⟩⟩,⟨⟨⟨Z176,(R Z5294 u79 79),Z176,Z176⟩,⟨Z1360,(R Z5992 u28 28),Z1360,Z1360⟩,(R u45 Z2310 45),Z3793⟩,⟨⟨(R u26 Z469 26),Z5465,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6464,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2671,Z4348⟩,⟨⟨Z936,(R Z5571 u87 87),Z936,Z936⟩,⟨(R Z1966 u54 54),(R (R (R Z7008 u64 64) u94 94) u128 128),(R Z1966 u54 54),(R Z1966 u54 54)⟩,(R u126 (R u122 Z2973 122) 126),Z4954⟩,⟨⟨Z1112,Z5775,Z1112,Z1112⟩,⟨(R Z2098 u72 72),(R Z7526 u28 28),(R Z2098 u72 72),(R Z2098 u72 72)⟩,Z3463,(R Z5193 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5219 u79 79),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1160,Z5803,Z1160,Z1160⟩,⟨(R u43 Z2221 43),(R (R Z7688 u28 28) u94 94),(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z3564⟩,⟨⟨(R Z244 u77 77),Z5323,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1446,(R Z6132 u28 28),Z1446,Z1446⟩,(R (R Z2460 u16 16) u64 64),Z3864⟩,⟨⟨(R u107 Z558 107),Z5493,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u107 Z1819 107),(R (R Z6688 u64 64) u128 128),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u126 (R u118 Z2774 118) 126),Z4558⟩,⟨⟨Z1002,Z5675,Z1002,Z1002⟩,⟨Z2023,Z7149,Z2023,Z2023⟩,(R (R Z3073 u58 58) u64 64),Z4992⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5252 u79 79),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u8 Z1211 8),Z5825,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u107 Z2239 107),(R (R Z7822 u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3639⟩,⟨⟨(R u8 Z309 8),Z5385,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u26 Z1530 26),Z6302,(R u26 Z1530 26),(R u26 Z1530 26)⟩,(R u49 Z2532 49),Z4084⟩,⟨⟨(R u80 Z608 80),(R Z5527 u87 87),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1874,Z6824,Z1874,Z1874⟩,Z2819,Z4660⟩,⟨⟨Z1031,Z5694,Z1031,Z1031⟩,⟨(R u8 Z2053 8),(R (R (R Z7256 u28 28) u64 64) u128 128),(R u8 Z2053 8),(R u8 Z2053 8)⟩,(R (R Z3258 u125 125) u128 128),Z5021⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5280 u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1253 u72 72),Z5853,(R Z1253 u72 72),(R Z1253 u72 72)⟩,(R u107 Z2272 107),Z3712⟩,⟨⟨(R u8 Z369 8),(R Z5426 u87 87),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R (R Z1623 u79 79) u87 87),Z6404,(R (R Z1623 u79 79) u87 87),(R (R Z1623 u79 79) u87 87)⟩,Z2633,(R Z4222 u79 79)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5556 u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u45 Z1899 45),(R (R Z6945 u64 64) u128 128),(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R (R Z2866 u54 54) u64 64),(R Z4930 u79 79)⟩,⟨⟨(R u93 Z1077 93),Z5761,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2076,Z7438,Z2076,Z2076⟩,Z3394,Z5039⟩⟩,⟨⟨⟨Z187,(R Z5299 u79 79),Z187,Z187⟩,⟨Z1388,Z6032,Z1388,Z1388⟩,(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),Z3800⟩,⟨⟨(R u78 Z492 78),Z5469,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1742,(R (R Z6492 u64 64) u128 128),Z1742,Z1742⟩,(R Z2675 u114 114),Z4352⟩,⟨⟨Z970,(R Z5576 u87 87),Z970,Z970⟩,⟨(R u118 Z1972 118),Z7047,(R u118 Z1972 118),(R u118 Z1972 118)⟩,Z2999,Z4959⟩,⟨⟨(R u118 Z1128 118),Z5780,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7569 u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3488,(R Z5200 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5226 u79 79) u87 87),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1165,Z5808,Z1165,Z1165⟩,⟨(R u43 Z2225 43),(R Z7742 u28 28),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3579⟩,⟨⟨(R u8 Z263 8),(R Z5332 u87 87),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1457,Z6146,Z1457,Z1457⟩,(R u49 Z2505 49),Z3880⟩,⟨⟨(R Z587 u16 16),Z5498,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1837,(R (R Z6730 u64 64) u128 128),Z1837,Z1837⟩,(R u118 (R Z2783 u114 114) 118),Z4574⟩,⟨⟨Z1016,Z5680,Z1016,Z1016⟩,⟨Z2029,Z7160,Z2029,Z2029⟩,(R (R (R Z3078 u28 28) u58 58) u64 64),Z4997⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5257 u79 79),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u8 Z1217 8),Z5831,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u43 Z2244 43),(R (R Z7847 u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3656⟩,⟨⟨(R (R Z348 u72 72) u79 79),Z5399,(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,⟨Z1579,(R Z6314 u94 94),Z1579,Z1579⟩,(R u49 Z2588 49),Z4106⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R Z5542 u87 87),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1879,(R (R (R Z6847 u28 28) u64 64) u128 128),Z1879,Z1879⟩,(R Z2835 u87 87),Z4691⟩,⟨⟨Z1035,Z5699,Z1035,Z1035⟩,⟨(R u8 Z2058 8),Z7399,(R u8 Z2058 8),(R u8 Z2058 8)⟩,Z3317,Z5025⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5285 u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1299 93),Z5861,(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u107 Z2277 107),Z3758⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z5444,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R Z6446 u64 64) u128 128),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,Z2648,(R Z4244 u79 79)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5561 u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u109 Z1930 109),(R Z6962 u94 94),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2872,(R Z4934 u79 79)⟩,⟨⟨Z1097,Z5765,Z1097,Z1097⟩,⟨Z2081,(R (R (R Z7452 u28 28) u64 64) u128 128),Z2081,Z2081⟩,Z3432,Z5044⟩⟩,⟨⟨⟨(R Z192 u72 72),(R Z5304 u79 79),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1394,Z6056,Z1394,Z1394⟩,(R u45 (R u43 Z2383 43) 45),Z3828⟩,⟨⟨(R u78 Z503 78),Z5475,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1756,(R Z6552 u28 28),Z1756,Z1756⟩,(R Z2680 u114 114),Z4360⟩,⟨⟨(R Z984 u87 87),(R Z5581 u87 87),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u118 Z1981 118),(R Z7108 u28 28),(R u118 Z1981 118),(R u118 Z1981 118)⟩,(R u43 Z3018 43),Z4963⟩,⟨⟨(R u118 Z1137 118),Z5787,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7622 u64 64) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3496,(R Z5204 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5230 u79 79) u87 87),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1172,Z5815,Z1172,Z1172⟩,⟨(R u107 Z2229 107),(R (R (R Z7762 u28 28) u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3616⟩,⟨⟨(R u78 Z290 78),(R Z5337 u87 87),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R Z1462 u90 90),(R (R Z6168 u64 64) u128 128),(R Z1462 u90 90),(R Z1462 u90 90)⟩,(R u113 Z2514 113),Z3885⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z5503,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1856,Z6779,Z1856,Z1856⟩,Z2796,Z4596⟩,⟨⟨Z1022,Z5684,Z1022,Z1022⟩,⟨Z2043,Z7196,Z2043,Z2043⟩,(R Z3103 u128 128),Z5012⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5271 u79 79),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1238,Z5839,Z1238,Z1238⟩,(R u43 Z2248 43),Z3680⟩,⟨⟨(R u8 Z354 8),Z5414,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1589,Z6332,Z1589,Z1589⟩,(R u113 Z2605 113),Z4120⟩,⟨⟨(R Z748 u16 16),(R Z5546 u87 87),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1884,Z6888,Z1884,Z1884⟩,Z2840,Z4708⟩,⟨⟨Z1040,Z5706,Z1040,Z1040⟩,⟨(R u8 Z2062 8),Z7411,(R u8 Z2062 8),(R u8 Z2062 8)⟩,Z3339,Z5030⟩⟩,⟨⟨⟨(R u8 Z158 8),(R Z5289 u79 79),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u26 Z1315 26),Z5870,(R u26 Z1315 26),(R u26 Z1315 26)⟩,(R u45 Z2301 45),Z3762⟩,⟨⟨(R u65 Z440 65),Z5449,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u80 Z1659 80),(R Z6456 u28 28),(R u80 Z1659 80),(R u80 Z1659 80)⟩,Z2661,Z4324⟩,⟨⟨(R Z930 u90 90),(R Z5566 u87 87),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1943,(R Z6973 u94 94),Z1943,Z1943⟩,(R u118 Z2882 118),Z4946⟩,⟨⟨Z1103,Z5770,Z1103,Z1103⟩,⟨Z2089,(R (R Z7482 u64 64) u128 128),Z2089,Z2089⟩,Z3437,Z5050⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5311 u79 79),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1399,(R (R Z6098 u64 64) u128 128),Z1399,Z1399⟩,(R u109 (R u107 Z2409 107) 109),Z3832⟩,⟨⟨(R u43 Z522 43),Z5480,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1778 u114 114),(R Z6580 u94 94),(R Z1778 u114 114),(R Z1778 u114 114)⟩,(R u118 (R u113 Z2713 113) 118),(R Z4408 u87 87)⟩,⟨⟨Z989,Z5664,Z989,Z989⟩,⟨(R Z1991 u110 110),Z7115,(R Z1991 u110 110),(R Z1991 u110 110)⟩,(R u107 Z3035 107),(R Z4970 u87 87)⟩,⟨⟨Z1151,Z5793,Z1151,Z1151⟩,⟨(R Z2178 u58 58),(R (R (R Z7651 u28 28) u64 64) u128 128),(R Z2178 u58 58),(R Z2178 u58 58)⟩,Z3506,(R Z5210 u79 79)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24964 ok24964)
