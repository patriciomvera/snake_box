import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s25089 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954870336271843392) (lf 57349) (lf 57349)) (node (lf 92919941079177) (lf 9371810780636921724982) (lf 92919941079177) (lf 92919941079177)) (node (lf 7315497029) (lf 101166881308684) (lf 7315497029) (lf 7315497029)) (node (lf 1153054011731837104) (lf 8781713156148537688168) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 13490004101) (lf 7600815242275805528080) (lf 13490004101) (lf 13490004101)) (node (lf 16040468647) (lf 8265069198701746569292) (lf 16040468647) (lf 16040468647)) (node (lf 2023641) (lf 1098959680723976212) (lf 2023641) (lf 2023641)) (lf 17248952513)) (node (node (lf 96767761850504) (lf 8855193846986918133790) (lf 96767761850504) (lf 96767761850504)) (node (lf 1387172460931465236) (lf 1004399485067329574) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 1892515) (lf 8560081973902582349860) (lf 1892515) (lf 1892515)) (lf 3342661)) (node (node (lf 8191210140627843104910) (lf 864783495485456424) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 141300197744801) (lf 765686707470549000) (lf 141300197744801) (lf 141300197744801)) (node (lf 16846266603) (lf 140748897353770) (lf 16846266603) (lf 16846266603)) (lf 89619862323216))) (node (node (node (lf 1335443) (lf 954875282128011340) (lf 1335443) (lf 1335443)) (node (lf 6789194545579406164104) (lf 7527172407557188288576) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1071978770998018190) (lf 107756703416332) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 8121147447)) (node (node (lf 42334217707533) (lf 7084369458605781860368) (lf 42334217707533) (lf 42334217707533)) (node (lf 1450033) (lf 8855446074954330406990) (lf 1450033) (lf 1450033)) (node (lf 8120901705) (lf 801737501433020464) (lf 8120901705) (lf 8120901705)) (lf 3326221)) (node (node (lf 1237139) (lf 8855256897381701435422) (lf 1237139) (lf 1237139)) (node (lf 12953526455) (lf 1071972721200316458) (lf 12953526455) (lf 12953526455)) (node (lf 6778560549) (lf 1044925280483246116) (lf 6778560549) (lf 6778560549)) (lf 3539297)) (node (node (lf 15101075617) (lf 1008898683561574440) (lf 15101075617) (lf 15101075617)) (node (lf 1613893) (lf 1071931485487333384) (lf 1613893) (lf 1613893)) (node (lf 132507057823949) (lf 1044931877553012784) (lf 132507057823949) (lf 132507057823949)) (lf 927831144039825438))) (node (node (node (lf 13221666949) (lf 1080980471888609364) (lf 13221666949) (lf 13221666949)) (node (lf 33538124898341) (lf 9371873836529263165504) (lf 33538124898341) (lf 33538124898341)) (node (lf 6510190609) (lf 747675607495917582) (lf 6510190609) (lf 6510190609)) (lf 2056427)) (node (node (lf 9731956871) (lf 7527172381168909221904) (lf 9731956871) (lf 9731956871)) (node (lf 16174686381) (lf 122607895642120) (lf 16174686381) (lf 16174686381)) (node (lf 1728667) (lf 129753110380604) (lf 1728667) (lf 1728667)) (lf 3227943)) (node (node (lf 12416360585) (lf 8265060166213724373022) (lf 12416360585) (lf 12416360585)) (node (lf 4362592311) (lf 738665108095467528) (lf 4362592311) (lf 4362592311)) (node (lf 16577798375) (lf 1153018272770555942) (lf 16577798375) (lf 16577798375)) (lf 3408249)) (node (node (lf 774711505958748292) (lf 7527172396562072010796) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8412670172895966150788) (lf 81367887151116) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 132507192058063) (lf 1071954575231516722) (lf 132507192058063) (lf 132507192058063)) (lf 1008913530189774888))) (node (node (node (lf 7305658333200028598407) (lf 6346391609265000529936) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 97318390292645) (lf 7822347338732888768584) (lf 97318390292645) (lf 97318390292645)) (node (lf 102762974726248130400632852) (lf 1153011674492731412) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 141304358985975)) (node (node (lf 1140973581) (lf 927820696129224720) (lf 1140973581) (lf 1140973581)) (node (lf 100067571941522) (lf 122605076447246) (lf 100067571941522) (lf 100067571941522)) (node (lf 1585320401457348696) (lf 8560036937906308562980) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3359031)) (node (node (lf 1269899) (lf 7600833269868454576168) (lf 1269899) (lf 1269899)) (node (lf 12819292319) (lf 6493992579054663139336) (lf 12819292319) (lf 12819292319)) (node (lf 132506789404873) (lf 1153018273038991402) (lf 132506789404873) (lf 132506789404873)) (lf 878288798419763216)) (node (node (lf 8486322021408760414342) (lf 8855392013067104190508) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 110514274869385) (lf 1062939679260966924) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584210993) (lf 140750240546878) (lf 7584210993) (lf 7584210993)) (lf 900827140072210486)))) (node (node (node (node (lf 1106053) (lf 1080971125838446656) (lf 1106053) (lf 1106053)) (node (lf 128105521160359) (lf 900819989085880374) (lf 128105521160359) (lf 128105521160359)) (node (lf 130305886871749) (lf 1044931877552914444) (lf 130305886871749) (lf 130305886871749)) (lf 16443662515)) (node (node (lf 13490266249) (lf 756683910288834576) (lf 13490266249) (lf 13490266249)) (node (lf 12819194023) (lf 954875279242330188) (lf 12819194023) (lf 12819194023)) (node (lf 1728663) (lf 792723705108496420) (lf 1728663) (lf 1728663)) (lf 3195139)) (node (node (lf 12013707411) (lf 7084324430306089467934) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091763) (lf 1044957720237375526) (lf 105015777091763) (lf 105015777091763)) (node (lf 1990851) (lf 801730897652367396) (lf 1990851) (lf 1990851)) (lf 3391829)) (node (node (lf 10805829777) (lf 8265042157312772997160) (lf 10805829777) (lf 10805829777)) (node (lf 141300197630113) (lf 828759097586614280) (lf 141300197630113) (lf 141300197630113)) (node (lf 16040943819) (lf 8707908131370195288106) (lf 16040943819) (lf 16040943819)) (lf 1143993478645571600))) (node (node (node (lf 872488965) (lf 1080976073842098252) (lf 872488965) (lf 872488965)) (node (lf 8560118009301034107016) (lf 8855337980866691924032) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 7583948877) (lf 134148203708428) (lf 7583948877) (lf 7583948877)) (lf 17114783975)) (node (node (lf 9887797121270329483274) (lf 8264961079325340647440) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 35737416605713) (lf 8855446078252865290324) (lf 35737416605713) (lf 35737416605713)) (node (lf 15101272265) (lf 140749300826160) (lf 15101272265) (lf 15101272265)) (lf 3293455)) (node (node (lf 10671546515) (lf 8265006123018195828766) (lf 10671546515) (lf 10671546515)) (node (lf 4228358195) (lf 116010288382000) (lf 4228358195) (lf 4228358195)) (node (lf 15638241445) (lf 140748494700580) (lf 15638241445) (lf 15638241445)) (lf 3342697)) (node (node (lf 303139) (lf 8264961094718503436332) (lf 303139) (lf 303139)) (node (lf 117111747322053) (lf 8781695088973470040072) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676941) (lf 1153025970023153712) (lf 15906676941) (lf 15906676941)) (lf 1008895937332641822))) (node (node (node (lf 1006706695) (lf 1080987066810892384) (lf 1006706695) (lf 1006706695)) (node (lf 59927477723179) (lf 9371900858127027437632) (lf 59927477723179) (lf 59927477723179)) (node (lf 7583899665) (lf 1044913185855340558) (lf 7583899665) (lf 7583899665)) (lf 17249034477)) (node (node (lf 13892722831) (lf 8855337954478412857360) (lf 13892722831) (lf 13892722831)) (node (lf 12953460881) (lf 140752454746120) (lf 12953460881) (lf 12953460881)) (node (lf 1126021966727823514) (lf 1062953976402378814) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 3162411)) (node (node (lf 14564139169) (lf 8265069173412979130398) (lf 14564139169) (lf 14564139169)) (node (lf 69823350956087) (lf 855758700151930888) (lf 69823350956087) (lf 69823350956087)) (node (lf 16040911015) (lf 9002812839971183280166) (lf 16040911015) (lf 16040911015)) (lf 3506553)) (node (node (lf 1026915284114751620) (lf 8855337969871575646252) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15503794375) (lf 10737909772) (lf 15503794375) (lf 15503794375)) (node (lf 16175194319) (lf 8707718984583891894322) (lf 16175194319) (lf 16175194319)) (lf 878301994438541356))) (node (node (node (lf 79791760605864921497911300) (lf 7526983229984559317008) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 96768634470564) (lf 9371873840927309676616) (lf 96768634470564) (lf 96768634470564)) (node (lf 1098997070630109380) (lf 765693304540315668) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 9445881521099734106334)) (node (node (lf 26939175837705) (lf 9371900831738748370960) (lf 26939175837705) (lf 26939175837705)) (node (lf 4094058533) (lf 17181597856) (lf 4094058533) (lf 4094058533)) (node (lf 140752589668512) (lf 6494019616045590200356) (lf 140752589668512) (lf 140752589668512)) (lf 3522871)) (node (node (lf 10738679956) (lf 774711502937882664) (lf 10738679956) (lf 10738679956)) (node (lf 1144019871287656606) (lf 8560027915313891016712) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 128108474212521) (lf 8707664936990316838954) (lf 128108474212521) (lf 128108474212521)) (lf 864780748316999696)) (node (node (lf 57727112241189) (lf 1008900882584829996) (lf 57727112241189) (lf 57727112241189)) (node (lf 972888033719779464) (lf 792726996127137804) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7584161841) (lf 140750239547452) (lf 7584161841) (lf 7584161841)) (lf 954863187500105782)))) (node (node (node (node (lf 1597573) (lf 1144021520621748288) (lf 1597573) (lf 1597573)) (node (lf 128104984289445) (lf 8265069186607118663734) (lf 128104984289445) (lf 128104984289445)) (node (lf 129756131049668) (lf 101167015542796) (lf 129756131049668) (lf 129756131049668)) (lf 9224480056519836713138)) (node (node (lf 2885787659) (lf 7379472327789397770256) (lf 2885787659) (lf 2885787659)) (node (lf 16040583339) (lf 9371954907919625748556) (lf 16040583339) (lf 16040583339)) (node (lf 2023623) (lf 1062939682751217700) (lf 2023623) (lf 2023623)) (lf 3211529)) (node (node (lf 14295408787) (lf 7822194193255813709854) (lf 14295408787) (lf 14295408787)) (node (lf 135802505339063) (lf 950357389318963242) (lf 135802505339063) (lf 135802505339063)) (node (lf 7315726437) (lf 101166076100644) (lf 7315726437) (lf 7315726437)) (lf 3391835)) (node (node (lf 15100813471) (lf 8855355982071061905448) (lf 15100813471) (lf 15100813471)) (node (lf 1153027620231053472) (lf 801715504489578504) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1941613) (lf 9002812845468741419056) (lf 1941613) (lf 1941613)) (lf 878296495940796446))) (node (node (node (lf 2483134469) (lf 1008919577168183374) (lf 2483134469) (lf 2483134469)) (node (lf 15772000427) (lf 7822338327135587500096) (lf 15772000427) (lf 15772000427)) (node (lf 5302198289) (lf 1071986461069115404) (lf 5302198289) (lf 5302198289)) (lf 1693419988264583272)) (node (node (lf 43432789811215) (lf 7379562399781945344016) (lf 43432789811215) (lf 43432789811215)) (node (lf 62126769446953) (lf 1080987063925211232) (lf 62126769446953) (lf 62126769446953)) (node (lf 761883) (lf 12349341756) (lf 761883) (lf 761883)) (lf 3522847)) (node (node (lf 12282159239) (lf 7600959365160463040542) (lf 12282159239) (lf 12282159239)) (node (lf 11584834534455200006170) (lf 127558315606120) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 16443547845) (lf 8707908128071660404772) (lf 16443547845) (lf 16443547845)) (lf 3309933)) (node (node (lf 1351843) (lf 7379562415175108132908) (lf 1351843) (lf 1351843)) (node (lf 117111478853765) (lf 765690004797243404) (lf 117111478853765) (lf 117111478853765)) (node (lf 1957999) (lf 8781713125362212110384) (lf 1957999) (lf 1957999)) (lf 89620801847326))) (node (node (node (lf 10134560903) (lf 1144037461594194016) (lf 10134560903) (lf 10134560903)) (node (lf 59926672416805) (lf 1080969471739166784) (lf 59926672416805) (lf 59926672416805)) (node (lf 680003) (lf 801728704534691860) (lf 680003) (lf 680003)) (lf 17181917428)) (node (node (lf 10671480967) (lf 7822338300747308433424) (lf 10671480967) (lf 10671480967)) (node (lf 97318390276241) (lf 122606955347980) (lf 97318390276241) (lf 97318390276241)) (node (lf 794719) (lf 140753058922600) (lf 794719) (lf 794719)) (lf 3326251)) (node (node (lf 972878685320429716) (lf 8855446048566051340318) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 8523341855) (lf 639585917903945736) (lf 8523341855) (lf 8523341855)) (node (lf 1908841) (lf 140748628918310) (lf 1908841) (lf 1908841)) (lf 3416479)) (node (node (lf 12282306727) (lf 8265060173910305767468) (lf 12282306727) (lf 12282306727)) (node (lf 15503777927) (lf 765702099425329164) (lf 15503777927) (lf 15503777927)) (node (lf 17114718415) (lf 104465953177660) (lf 17114718415) (lf 17114718415)) (lf 954857689941966892))) (node (node (node (lf 9731907719) (lf 8855148803294062952464) (lf 9731907719) (lf 9731907719)) (node (lf 129753983303844) (lf 9371900862525073948744) (lf 129753983303844) (lf 129753983303844)) (node (lf 974937) (lf 801722101559345172) (lf 974937) (lf 974937)) (lf 9408965512754617893054)) (node (node (lf 97316511015049) (lf 1080943083460100112) (lf 97316511015049) (lf 97316511015049)) (node (lf 7852154917) (lf 1004399484933111844) (lf 7852154917) (lf 7852154917)) (node (lf 1892581) (lf 7010528450110397169700) (lf 1892581) (lf 1892581)) (lf 3375425)) (node (node (lf 1310868) (lf 819747499211669544) (lf 1310868) (lf 1310868)) (node (lf 175926223028284) (lf 6494001586253917896712) (lf 175926223028284) (lf 175926223028284)) (node (lf 8855486620552901755048) (lf 1098979475557613610) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 927820693310562320)) (node (node (lf 26940786647049) (lf 1144008871808794668) (lf 26940786647049) (lf 26940786647049)) (node (lf 1044953874296242312) (lf 855777391849848844) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 132507192074417) (lf 1062977062656868412) (lf 132507192074417) (lf 132507192074417)) (lf 1080971125167358006)))) (node (node (node (node (lf 1597575) (lf 1080973874818842696) (lf 1597575) (lf 1597575)) (node (lf 101716705222793) (lf 1008906380142968886) (lf 101716705222793) (lf 101716705222793)) (node (lf 131405532717199) (lf 129754720993292) (lf 131405532717199) (lf 131405532717199)) (lf 16443547861)) (node (node (lf 13624270987) (lf 8264916043329066860560) (lf 13624270987) (lf 13624270987)) (node (lf 16040583311) (lf 8265096221399022469198) (lf 16040583311) (lf 16040583311)) (node (lf 6510288981) (lf 792727003643379754) (lf 6510288981) (lf 6510288981)) (lf 3178765)) (node (node (lf 14295408773) (lf 9371720695450234617886) (lf 14295408773) (lf 14295408773)) (node (lf 9076653869361651925142) (lf 950363986388828202) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7315693637) (lf 1098979475154960420) (lf 7315693637) (lf 7315693637)) (lf 3408225)) (node (node (lf 1581217) (lf 9371873823335123632168) (lf 1581217) (lf 1581217)) (node (lf 614467) (lf 140749837500424) (lf 614467) (lf 614467)) (node (lf 16175177963) (lf 1098979475960266800) (lf 16175177963) (lf 16175177963)) (lf 878307491057238046))) (node (node (node (lf 10000343173) (lf 1144027568137027662) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131685) (lf 9371864829330008408128) (lf 26941055131685) (lf 26941055131685)) (node (lf 6510190665) (lf 1062937482520002574) (lf 6510190665) (lf 6510190665)) (lf 2056315)) (node (node (lf 87420906365067) (lf 8265006115321614434320) (lf 87420906365067) (lf 87420906365067)) (node (lf 11216124835161333661712) (lf 1004392885984198664) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 2056415) (lf 134152767930484) (lf 2056415) (lf 2056415)) (lf 3309861)) (node (node (lf 12416376969) (lf 900806794946347038) (lf 12416376969) (lf 12416376969)) (node (lf 4362575917) (lf 134154579509308) (lf 4362575917) (lf 4362575917)) (node (lf 7449944167) (lf 1153055656032239652) (lf 7449944167) (lf 7449944167)) (lf 3342703)) (node (node (lf 1351717) (lf 8265006130714777223212) (lf 1351717) (lf 1351717)) (node (lf 8412670172896167502018) (lf 1062927584632881164) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13503584177088541540430) (lf 1098979476094484530) (lf 13503584177088541540430) (lf 13503584177088541540430)) (lf 819747502097350696))) (node (node (node (lf 11208351879) (lf 1144046257687216240) (lf 11208351879) (lf 11208351879)) (node (lf 33538124849165) (lf 7822338331533634011208) (lf 33538124849165) (lf 33538124849165)) (node (lf 1728659) (lf 828752501322055700) (lf 1728659) (lf 1728659)) (lf 2089087)) (node (node (lf 7600770206283894702214) (lf 9371864802941729341456) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 132504104607889) (lf 14965768204) (lf 132504104607889) (lf 132504104607889)) (node (lf 1827023) (lf 6494001601647080685604) (lf 1827023) (lf 1827023)) (lf 3309873)) (node (node (lf 1269787) (lf 9372026940224896368670) (lf 1269787) (lf 1269787)) (node (lf 140200686117047) (lf 101165808287752) (lf 140200686117047) (lf 140200686117047)) (node (lf 66527500509225) (lf 792726996932493354) (lf 66527500509225) (lf 66527500509225)) (lf 3441023)) (node (node (lf 127005875314855) (lf 7822347323339725979692) (lf 127005875314855) (lf 127005875314855)) (node (lf 4899512329) (lf 90163980304396) (lf 4899512329) (lf 4899512329)) (node (lf 7584211053) (lf 134152767569980) (lf 7584211053) (lf 7584211053)) (lf 1080958479508570156))) (node (node (node (lf 13490004103) (lf 6715371526736136437776) (lf 13490004103) (lf 13490004103)) (node (lf 11879669903) (lf 1080973869785677896) (lf 11879669903) (lf 11879669903)) (node (lf 103367511432038938879508502) (lf 101165002358804) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 141304358904033)) (node (node (lf 87970662170760) (lf 6715371534432717832222) (lf 87970662170760) (lf 87970662170760)) (node (lf 7852236821) (lf 1044957720103157796) (lf 7852236821) (lf 7852236821)) (node (lf 1876131) (lf 1153014974101405732) (lf 1876131) (lf 1876131)) (lf 3547567)) (node (node (lf 10551960982613777367054) (lf 7600923341861002149928) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 106115691389105) (lf 8707610875103090622472) (lf 106115691389105) (lf 106115691389105)) (node (lf 7449976939) (lf 1044928579018129450) (lf 7449976939) (lf 7449976939)) (lf 1008885487811190800)) (node (node (lf 10920940892388331929636) (lf 7822284278442500816950) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 13893197963) (lf 1071950177184858124) (lf 13893197963) (lf 13893197963)) (node (lf 141303419347121) (lf 1071986461069115452) (lf 141303419347121) (lf 141303419347121)) (lf 918839888039215168))))) (node (node (node (node (node (lf 90117) (lf 1008911880586788928) (lf 90117) (lf 90117)) (node (lf 128104447402149) (lf 7822320307239519846454) (lf 128104447402149) (lf 128104447402149)) (node (lf 5167947789) (lf 96761050169356) (lf 5167947789) (lf 5167947789)) (node (lf 1153054011731804336) (lf 1153051262549065832) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 11342585993) (lf 7822176171160722800656) (lf 11342585993) (lf 11342585993)) (node (lf 12819243151) (lf 8855365009061525962828) (lf 12819243151) (lf 12819243151)) (node (lf 1777815) (lf 140747420958740) (lf 1777815) (lf 1777815)) (lf 17248821441)) (node (node (lf 3422724115) (lf 756691606870229022) (lf 3422724115) (lf 3422724115)) (node (lf 1499191) (lf 122607895887910) (lf 1499191) (lf 1499191)) (node (lf 1990891) (lf 8707655926492527198244) (lf 1990891) (lf 1990891)) (lf 3211601)) (node (node (lf 8191210140627843072142) (lf 9371810772940340330536) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115288670369) (lf 7231889363602151653384) (lf 106115288670369) (lf 106115288670369)) (node (lf 15906726091) (lf 8707718980185845383210) (lf 15906726091) (lf 15906726091)) (lf 79172890812432))) (node (node (node (lf 1597587) (lf 954875284275494988) (lf 1597587) (lf 1597587)) (node (lf 8560118009301034123428) (lf 7600959383852160712768) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8781650092016033906830) (lf 127550328635404) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8523800631)) (node (node (lf 9887652990688889487364) (lf 7379517363785671557136) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 35737416605737) (lf 1008919574282502222) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101272277) (lf 96767761154096) (lf 15101272277) (lf 15101272277)) (lf 3162383)) (node (node (lf 1302679) (lf 9371765731446508404766) (lf 1302679) (lf 1302679)) (node (lf 12416639145) (lf 1098994318964588586) (lf 12416639145) (lf 12416639145)) (node (lf 15906709733) (lf 1062939679261163556) (lf 15906709733) (lf 15906709733)) (lf 3178857)) (node (node (lf 12953329809) (lf 9371954888128416448552) (lf 12953329809) (lf 12953329809)) (node (lf 46734412161093) (lf 140746615652360) (lf 46734412161093) (lf 46734412161093)) (node (lf 16175177933) (lf 1062946276330930224) (lf 16175177933) (lf 16175177933)) (lf 927848736225869854))) (node (node (node (lf 13221798021) (lf 116559172272212) (lf 13221798021) (lf 13221798021)) (node (lf 24741897609229) (lf 8265096213702441074752) (lf 24741897609229) (lf 24741897609229)) (node (lf 7583932433) (lf 765690006005432334) (lf 7583932433) (lf 7583932433)) (lf 17114816755)) (node (node (lf 113809185431687) (lf 7600959357463881646096) (lf 113809185431687) (lf 113809185431687)) (node (lf 12953460905) (lf 116007604027400) (lf 12953460905) (lf 12953460905)) (node (lf 2056395) (lf 134151156957244) (lf 2056395) (lf 2056395)) (lf 3309863)) (node (node (lf 14563844233) (lf 8855355976573503766558) (lf 14563844233) (lf 14563844233)) (node (lf 4362592287) (lf 765686706262343688) (lf 4362592287) (lf 4362592287)) (node (lf 15638257863) (lf 828760199111524390) (lf 15638257863) (lf 15638257863)) (lf 3424633)) (node (node (lf 1026915284316102818) (lf 7600959372857044434988) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1630279) (lf 90170691190796) (lf 1630279) (lf 1630279)) (node (lf 16175194343) (lf 1098976173398392882) (lf 16175194343) (lf 16175194343)) (lf 1080956280485314600))) (node (node (node (lf 1122313) (lf 6715326490739862650896) (lf 1122313) (lf 1122313)) (node (lf 130304007577771) (lf 8265069196502723313736) (lf 130304007577771) (lf 130304007577771)) (node (lf 102762974708232082422267924) (lf 6567788569145960087572) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 141304358985967)) (node (node (lf 26939175854089) (lf 8265096187314162008080) (lf 26939175854089) (lf 26939175854089)) (node (lf 133053122240674) (lf 1004407180038225934) (lf 133053122240674) (lf 133053122240674)) (node (lf 140752589668568) (lf 8707610890496253411364) (lf 140752589668568) (lf 140752589668568)) (lf 3408183)) (node (node (lf 10671579283) (lf 7822194198753371848744) (lf 10671579283) (lf 10671579283)) (node (lf 17114325175) (lf 828752500516749320) (lf 17114325175) (lf 17114325175)) (node (lf 132506789404841) (lf 828760199379959850) (lf 132506789404841) (lf 132506789404841)) (lf 819744752043212816)) (node (node (lf 1384489) (lf 954857687056285740) (lf 1384489) (lf 1384489)) (node (lf 128107668906181) (lf 1071946878649925644) (lf 128107668906181) (lf 128107668906181)) (node (lf 7584194665) (lf 140750643200068) (lf 7584194665) (lf 7584194665)) (lf 918834390481076278)))) (node (node (node (node (lf 1138821) (lf 105564055994432) (lf 1138821) (lf 1138821)) (node (lf 128104447402121) (lf 7822338321638029361206) (lf 128104447402121) (lf 128104447402121)) (node (lf 129756131049668) (lf 1062946276330831884) (lf 129756131049668) (lf 129756131049668)) (lf 16846348531)) (node (node (lf 7379454313395251101828) (lf 9371702673355143708688) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11476983951) (lf 9371900864724097204300) (lf 11476983951) (lf 11476983951)) (node (lf 1827015) (lf 801730904363253796) (lf 1827015) (lf 1827015)) (lf 3252619)) (node (node (lf 12013723795) (lf 7379472335485979164702) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957927) (lf 140752454991910) (lf 101717107957927) (lf 101717107957927)) (node (lf 1990819) (lf 7010564478907416199204) (lf 1990819) (lf 1990819)) (lf 3490133)) (node (node (lf 12953329823) (lf 8855337967672552390696) (lf 12953329823) (lf 12953329823)) (node (lf 869299194036617376) (lf 792708305234821128) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16040943787) (lf 1153051258388316202) (lf 16040943787) (lf 16040943787)) (lf 1144021517400522768))) (node (node (node (lf 2483101701) (lf 112163273244748) (lf 2483101701) (lf 2483101701)) (node (lf 1400875) (lf 900825486644019264) (lf 1400875) (lf 1400875)) (node (lf 5302231057) (lf 17180360716) (lf 5302231057) (lf 5302231057)) (lf 17114783927)) (node (node (lf 9887797121270128132100) (lf 8855256889685120040976) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 62126769446957) (lf 9371954912317672259668) (lf 62126769446957) (lf 62126769446957)) (node (lf 1843417) (lf 101167016443954) (lf 1843417) (lf 1843417)) (lf 3326223)) (node (node (lf 12282159251) (lf 8855301933377975222302) (lf 12282159251) (lf 12282159251)) (node (lf 4228358187) (lf 122607358148656) (lf 4228358187) (lf 4228358187)) (node (lf 16443613413) (lf 8707718976887310499876) (lf 16443613413) (lf 16443613413)) (lf 3178861)) (node (node (lf 319523) (lf 8855256905078282829868) (lf 319523) (lf 319523)) (node (lf 125907840344261) (lf 1153055654153191432) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676909) (lf 8707908134668730171440) (lf 15906676909) (lf 15906676909)) (lf 1008913529518686238))) (node (node (node (lf 2617319431) (lf 1080987068958376032) (lf 2617319431) (lf 2617319431)) (node (lf 59926403964941) (lf 8855446067257749012544) (lf 59926403964941) (lf 59926403964941)) (node (lf 7584096273) (lf 1062927584633257998) (lf 7584096273) (lf 7584096273)) (lf 16846332141)) (node (node (lf 10671480971) (lf 900799098364952592) (lf 10671480971) (lf 10671480971)) (node (lf 16174817457) (lf 116009482878988) (lf 16174817457) (lf 16174817457)) (node (lf 6510321749) (lf 1071961175657136190) (lf 6510321749) (lf 6510321749)) (lf 3195179)) (node (node (lf 14564139145) (lf 8855364983772758523934) (lf 14564139145) (lf 14564139145)) (node (lf 69823350956063) (lf 882780298318807048) (lf 69823350956063) (lf 69823350956063)) (node (lf 16577781927) (lf 101166210318374) (lf 16577781927) (lf 16577781927)) (lf 3539321)) (node (node (lf 1368103) (lf 900814491527741484) (lf 1368103) (lf 1368103)) (node (lf 13490512007) (lf 104464342564876) (lf 13490512007) (lf 13490512007)) (node (lf 17114718443) (lf 9002866889763781591090) (lf 17114718443) (lf 17114718443)) (lf 864785697394393132))) (node (node (node (lf 9740205152082650513412) (lf 7600770206279531741200) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1062946280693907620) (lf 8265096218100487585864) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 972894631594852500) (lf 828759098391920660) (lf 972894631594852500) (lf 972894631594852500)) (lf 9445881521099733975230)) (node (node (lf 1140957193) (lf 8855446040869469945872) (lf 1140957193) (lf 1140957193)) (node (lf 4094058517) (lf 1004393987374891044) (lf 4094058517) (lf 4094058517)) (node (lf 843877) (lf 6567806592340562624548) (lf 843877) (lf 843877)) (lf 3359035)) (node (node (lf 10738679956) (lf 9371720700947792756776) (lf 10738679956) (lf 10738679956)) (node (lf 1581121) (lf 8707601867903835865096) (lf 1581121) (lf 1581121)) (node (lf 132506789159081) (lf 1153019372550635562) (lf 132506789159081) (lf 132506789159081)) (lf 864770297789153296)) (node (node (lf 26940786663433) (lf 9371954890327439704108) (lf 26940786663433) (lf 26940786663433)) (node (lf 1044945627757707400) (lf 801734195516096524) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132507192107241) (lf 1044942872669356092) (lf 132507192107241) (lf 132507192107241)) (lf 1008906383028650038)))) (node (node (node (node (lf 1138823) (lf 918844288233209928) (lf 1138823) (lf 1138823)) (node (lf 101716168319113) (lf 8265096208204882935862) (lf 101716168319113) (lf 101716168319113)) (node (lf 15839371460) (lf 97860561813516) (lf 15839371460) (lf 15839371460)) (lf 2007157)) (node (node (lf 2885804043) (lf 7527046280379342618640) (lf 2885804043) (lf 2885804043)) (node (lf 16040419471) (lf 1080976068808933452) (lf 16040419471) (lf 16040419471)) (node (lf 1630359) (lf 1098968479770247204) (lf 1630359) (lf 1630359)) (lf 3227913)) (node (node (lf 14295408787) (lf 8264916051025648255006) (lf 14295408787) (lf 14295408787)) (node (lf 101717107859607) (lf 116010826154026) (lf 101717107859607) (lf 101717107859607)) (node (lf 7047258181) (lf 855785095276511268) (lf 7047258181) (lf 7047258181)) (lf 3490139)) (node (node (lf 123705863954577) (lf 918826691014000680) (lf 123705863954577) (lf 123705863954577)) (node (lf 1153027619828400288) (lf 8560090965708674318344) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 62129722466349) (lf 101166881407024) (lf 62129722466349) (lf 62129722466349)) (lf 819744752982736926))) (node (node (node (lf 4630618117) (lf 1008919579315667022) (lf 4630618117) (lf 4630618117)) (node (lf 129204227498123) (lf 8265060184905422045248) (lf 129204227498123) (lf 129204227498123)) (node (lf 7584096335) (lf 140753326931980) (lf 7584096335) (lf 7584096335)) (lf 1693419988264583256)) (node (node (lf 9961376916589078724614) (lf 7527136352371890192400) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 62125695639569) (lf 9372026976508780085344) (lf 62125695639569) (lf 62125695639569)) (node (lf 1007643) (lf 104465953980478) (lf 1007643) (lf 1007643)) (lf 3178789)) (node (node (lf 10805764245) (lf 7822320294045380313118) (lf 10805764245) (lf 10805764245)) (node (lf 11585104751533025017882) (lf 129757338239036) (lf 11585104751533025017882) (lf 11585104751533025017882)) (node (lf 16443547813) (lf 8781695104366632828964) (lf 16443547813) (lf 16443547813)) (lf 3342701)) (node (node (lf 1368227) (lf 7527136367765052981292) (lf 1368227) (lf 1368227)) (node (lf 125908377247941) (lf 792711602964119564) (lf 125908377247941) (lf 125908377247941)) (node (lf 69826572574799) (lf 1153051258790969392) (lf 69826572574799) (lf 69826572574799)) (lf 107212987891742))) (node (node (node (lf 11208302727) (lf 1144037463741677664) (lf 11208302727) (lf 11208302727)) (node (lf 33538393350157) (lf 9372026958916594040896) (lf 33538393350157) (lf 33538393350157)) (node (lf 1745107) (lf 101165808386068) (lf 1745107) (lf 1745107)) (lf 17181917420)) (node (node (lf 113810124955783) (lf 8265060158517142978576) (lf 113810124955783) (lf 113810124955783)) (node (lf 106114751766673) (lf 116010288283660) (lf 106114751766673) (lf 106114751766673)) (node (lf 1040479) (lf 140753327358060) (lf 1040479) (lf 1040479)) (lf 3178801)) (node (node (lf 972878684649324680) (lf 1008893186003435550) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 69823216672799) (lf 7010402333927667777544) (lf 69823216672799) (lf 69823216672799)) (node (lf 66528037642313) (lf 8707908129171172032550) (lf 66528037642313) (lf 66528037642313)) (lf 3359103)) (node (node (lf 11342766215) (lf 8855355984270085161004) (lf 11342766215) (lf 11342766215)) (node (lf 8486430125394151096454) (lf 792723697592205324) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9372026984762366017742) (lf 107764488110140) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 954870334929666092))) (node (node (node (lf 92918464454791) (lf 711647914015047696) (lf 92918464454791) (lf 92918464454791)) (node (lf 129754184655012) (lf 8855446071655795523656) (lf 129754184655012) (lf 129754184655012)) (node (lf 729111) (lf 7010564470111323176980) (lf 729111) (lf 729111)) (lf 17249067249)) (node (node (lf 97317584773263) (lf 9372026932528314974224) (lf 97317584773263) (lf 97317584773263)) (node (lf 7852154901) (lf 122607895871524) (lf 7852154901) (lf 7852154901)) (node (lf 1925349) (lf 8560054952304818077732) (lf 1925349) (lf 1925349)) (lf 3440961)) (node (node (lf 1302559) (lf 9371765736944066543656) (lf 1302559) (lf 1302559)) (node (lf 1441187619047702576) (lf 6567788562548890320904) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1049465172316979368) (lf 140749837778986) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 927848735286345744)) (node (node (lf 57727649128485) (lf 7379562420672666271798) (lf 57727649128485) (lf 57727649128485)) (node (lf 13893214411) (lf 882798990016725004) (lf 13893214411) (lf 13893214411)) (node (lf 141303419363505) (lf 1071984262045827132) (lf 141303419363505) (lf 141303419363505)) (lf 1144021519950659638)))) (node (node (node (node (lf 1204363) (lf 109962102505544) (lf 1204363) (lf 1204363)) (node (lf 128105521225897) (lf 9371954895824997842998) (lf 128105521225897) (lf 128105521225897)) (node (lf 1071978770998051014) (lf 134152767569932) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 134706416615636)) (node (node (lf 11476885643) (lf 8855211853688846254096) (lf 11476885643) (lf 11476885643)) (node (lf 1071961176731369638) (lf 8855392031758801862734) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 8120901717) (lf 93469226270762) (lf 8120901717) (lf 8120901717)) (lf 3195149)) (node (node (lf 14295408773) (lf 7084369466302363254814) (lf 14295408773) (lf 14295408773)) (node (lf 9076626847213796245654) (lf 950367284923760682) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7315693605) (lf 140749837729828) (lf 7315693605) (lf 7315693605)) (lf 3440993)) (node (node (lf 1843361) (lf 8265096200508301541416) (lf 1843361) (lf 1843361)) (node (lf 1614019) (lf 882780298319200264) (lf 1614019) (lf 1614019)) (node (lf 15906726093) (lf 140749837828144) (lf 15906726093) (lf 15906726093)) (lf 900809546275553310))) (node (node (node (lf 11074084997) (lf 1008922875703066708) (lf 11074084997) (lf 11074084997)) (node (lf 33538393350187) (lf 7822347334334842257472) (lf 33538393350187) (lf 33538393350187)) (node (lf 7583932489) (lf 140748226936846) (lf 7583932489) (lf 7583932489)) (lf 1040507)) (node (node (lf 9731956875) (lf 8855301925681393827856) (lf 9731956875) (lf 9731956875)) (node (lf 11879686313) (lf 1004393985495842824) (lf 11879686313) (lf 11879686313)) (node (lf 1826971) (lf 17181376672) (lf 1826971) (lf 1826971)) (lf 3326245)) (node (node (lf 10805747849) (lf 9371846796239801221150) (lf 10805747849) (lf 10805747849)) (node (lf 499757) (lf 17181597756) (lf 499757) (lf 499757)) (node (lf 7047274535) (lf 765703200144965670) (lf 7047274535) (lf 7047274535)) (lf 3482023)) (node (node (lf 3020234789) (lf 8855301941074556616748) (lf 3020234789) (lf 3020234789)) (node (lf 7822338331541218279556) (lf 765693303332175884) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 140203907735787) (lf 855781789896507442) (lf 140203907735787) (lf 140203907735787)) (lf 864783498371137576))) (node (node (node (lf 13355835527) (lf 1144046259834699888) (lf 13355835527) (lf 13355835527)) (node (lf 59927477723173) (lf 8265060189303468556360) (lf 59927477723173) (lf 59927477723173)) (node (lf 1744981) (lf 738671706776043540) (lf 1744981) (lf 1744981)) (lf 14093884496544902398014)) (node (node (lf 1187857) (lf 7822347307946563190800) (lf 1187857) (lf 1187857)) (node (lf 8855301943827363070096) (lf 122608297689100) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 2089183) (lf 6567788577942053109796) (lf 2089183) (lf 2089183)) (lf 3375413)) (node (node (lf 253979) (lf 1144001175227400222) (lf 253979) (lf 253979)) (node (lf 12953575583) (lf 855771899257929736) (lf 12953575583) (lf 12953575583)) (node (lf 108807456308923179341512744) (lf 7231916403891613597738) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3506559)) (node (node (lf 12282290311) (lf 8265069181109560524844) (lf 12282290311) (lf 12282290311)) (node (lf 57729259970569) (lf 855774093314916364) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129856946225) (lf 17181376572) (lf 62129856946225) (lf 62129856946225)) (lf 94568939716652))) (node (node (node (lf 110512261111943) (lf 7084306408210998558736) (lf 110512261111943) (lf 110512261111943)) (node (lf 16040468651) (lf 9372026963314640552008) (lf 16040468651) (lf 16040468651)) (node (lf 1777875) (lf 1098979474081218580) (lf 1777875) (lf 1777875)) (lf 141304358904001)) (node (node (lf 96766755192968) (lf 7084306415907579953182) (lf 96766755192968) (lf 96766755192968)) (node (lf 7852040213) (lf 1062972118612672548) (lf 7852040213) (lf 7852040213)) (node (lf 1925351) (lf 828759099465662500) (lf 1925351) (lf 1925351)) (lf 3195205)) (node (node (lf 86441664369572064459407374) (lf 7822284270745919422504) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 141300197744825) (lf 8781397851398063046664) (lf 141300197744825) (lf 141300197744825)) (node (lf 7315742763) (lf 1062942977796046890) (lf 7315742763) (lf 7315742763)) (lf 1008913528579162128)) (node (node (lf 10920940892388331929608) (lf 8265006136212335362102) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 8634004080183119200394) (lf 1098971775351734284) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 141303419314353) (lf 140753326932028) (lf 141303419314353) (lf 141303419314353)) (lf 918841539252813888))))) (node (node (node (node (node (lf 90119) (lf 1008913531800387648) (lf 90119) (lf 90119)) (node (lf 101716705222823) (lf 8265042165009354391606) (lf 101716705222823) (lf 101716705222823)) (node (lf 7315496973) (lf 855780690384781324) (lf 7315496973) (lf 7315496973)) (node (lf 1153054011597586608) (lf 1153052362060709992) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 13490069641) (lf 8264898028930557345808) (lf 13490069641) (lf 13490069641)) (node (lf 16040583345) (lf 8265096220299510841420) (lf 16040583345) (lf 16040583345)) (node (lf 1728711) (lf 1153025968144105492) (lf 1728711) (lf 1728711)) (lf 141303419248833)) (node (node (lf 10134659219) (lf 9371702681051725103134) (lf 10134659219) (lf 10134659219)) (node (lf 34638307680295) (lf 116009617293350) (lf 34638307680295) (lf 34638307680295)) (node (lf 1925315) (lf 1153018272636338212) (lf 1925315) (lf 1925315)) (lf 3244369)) (node (node (lf 8191210140077751713934) (lf 7527172394363048755240) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 141300197695665) (lf 8560054936911655288840) (lf 141300197695665) (lf 141300197695665)) (node (lf 15906726059) (lf 1153025969620500522) (lf 15906726059) (lf 15906726059)) (lf 107212048367632))) (node (node (node (lf 7158066364012550996100) (lf 1008918477656555596) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8560081976655523119240) (lf 7822320312737077985344) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 5302231113) (lf 129749620326412) (lf 5302231113) (lf 5302231113)) (lf 17114783987)) (node (node (lf 9887797105876965343236) (lf 7527091316375616405520) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 26941055115281) (lf 1080977168320561230) (lf 26941055115281) (lf 26941055115281)) (node (lf 14564368585) (lf 855780696961564720) (lf 14564368585) (lf 14564368585)) (lf 3211535)) (node (node (lf 1237127) (lf 7379562407478526738462) (lf 1237127) (lf 1237127)) (node (lf 12953526441) (lf 140751649718314) (lf 12953526441) (lf 12953526441)) (node (lf 16443580645) (lf 1071946878650122276) (lf 16443580645) (lf 16443580645)) (lf 3228009)) (node (node (lf 15100813457) (lf 7084369473998944649260) (lf 15100813457) (lf 15100813457)) (node (lf 97926681079912863791333380) (lf 8707745983091911983112) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16175177901) (lf 1098975073886765104) (lf 16175177901) (lf 16175177901)) (lf 954852741804097566))) (node (node (node (lf 882795696851320965) (lf 1144030864524427348) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 59926403964965) (lf 8855392024062220468288) (lf 59926403964965) (lf 59926403964965)) (node (lf 7584096329) (lf 855761998687207438) (lf 7584096329) (lf 7584096329)) (lf 17114816747)) (node (node (lf 10671497359) (lf 7822320286348798918672) (lf 10671497359) (lf 10671497359)) (node (lf 11879653521) (lf 122604673794056) (lf 11879653521) (lf 11879653521)) (node (lf 1663131) (lf 17181179964) (lf 1663131) (lf 1663131)) (lf 3326247)) (node (node (lf 14564139157) (lf 918821193455861790) (lf 14564139157) (lf 14564139157)) (node (lf 8523358271) (lf 792708304429219848) (lf 8523358271) (lf 8523358271)) (node (lf 15638257831) (lf 801731997163995174) (lf 15638257831) (lf 15638257831)) (lf 3449251)) (node (node (lf 8412490009117514285188) (lf 7822320301741961707564) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5302198343) (lf 93469226123276) (lf 5302198343) (lf 5302198343)) (node (lf 140203907735759) (lf 140749434224690) (lf 140203907735759) (lf 140203907735759)) (lf 1080971124227833896))) (node (node (node (lf 9740061023700435124228) (lf 7084261372214724771856) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 130303739125925) (lf 8855365006862502707272) (lf 130303739125925) (lf 130303739125925)) (node (lf 134704738771141) (lf 6494019607249497178132) (lf 134704738771141) (lf 134704738771141)) (lf 141304358953199)) (node (node (lf 1140973577) (lf 8855391997673941401616) (lf 1140973577) (lf 1140973577)) (node (lf 1089971177395601554) (lf 116009886548010) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 123709958062240) (lf 8781397866791225835556) (lf 123709958062240) (lf 123709958062240)) (lf 3424567)) (node (node (lf 10671579275) (lf 8264916056523206393896) (lf 10671579275) (lf 10671579275)) (node (lf 140200551833759) (lf 738665109706276872) (lf 140200551833759) (lf 140200551833759)) (node (lf 128108608430249) (lf 801734196187250730) (lf 128108608430249) (lf 128108608430249)) (lf 819734301515366416)) (node (node (lf 26940786663461) (lf 9371900847131911159852) (lf 26940786663461) (lf 26940786663461)) (node (lf 128106595131529) (lf 140748494503948) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129722695729) (lf 140753864425588) (lf 62129722695729) (lf 62129722695729)) (lf 918841538581725238)))) (node (node (node (node (lf 1204357) (lf 107215269593152) (lf 1204357) (lf 1204357)) (node (lf 101716705222821) (lf 8265060179407863906358) (lf 101716705222821) (lf 101716705222821)) (node (lf 13758972100) (lf 1098975073886666764) (lf 13758972100) (lf 13758972100)) (lf 16577880243)) (node (node (lf 1138699) (lf 6715389541134645952528) (lf 1138699) (lf 1138699)) (node (lf 16040419495) (lf 8855446073854818779212) (lf 16040419495) (lf 16040419495)) (node (lf 2023647) (lf 101166076919844) (lf 2023647) (lf 2023647)) (lf 3350935)) (node (node (lf 1220629) (lf 7527046288075924013086) (lf 1220629) (lf 1220629)) (node (lf 135802102669491) (lf 950356289807319082) (lf 135802102669491) (lf 135802102669491)) (node (lf 8929278100447367282850) (lf 9002812838871671652388) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3539285)) (node (node (lf 15100813471) (lf 7822338313941447966760) (lf 15100813471) (lf 15100813471)) (node (lf 1153027620231119024) (lf 8560081958509419560968) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15772246187) (lf 828760199782613040) (lf 15772246187) (lf 15772246187)) (lf 756694358199435294))) (node (node (node (lf 4630585349) (lf 1144026468625399884) (lf 4630585349) (lf 4630585349)) (node (lf 10994736873683535806474) (lf 9371846814931498893376) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 6510207049) (lf 1062953972912341004) (lf 6510207049) (lf 6510207049)) (lf 16577781943)) (node (node (lf 9887797121270329483268) (lf 819734305072136208) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 62125695672337) (lf 9372026969911710318676) (lf 62125695672337) (lf 62125695672337)) (node (lf 1777865) (lf 97867272781874) (lf 1777865) (lf 1777865)) (lf 3359007)) (node (node (lf 10671546503) (lf 864777997927317534) (lf 10671546503) (lf 10671546503)) (node (lf 4094058539) (lf 1044957720908464176) (lf 4094058539) (lf 4094058539)) (node (lf 15906676933) (lf 1153025969217847332) (lf 15906676933) (lf 15906676933)) (lf 3195245)) (node (node (lf 352291) (lf 819749698234925100) (lf 352291) (lf 352291)) (node (lf 112713432342661) (lf 87970459795468) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906480301) (lf 8781695110963702595632) (lf 15906480301) (lf 15906480301)) (lf 1080953531370700830))) (node (node (node (lf 2617368583) (lf 123156242038880) (lf 2617368583) (lf 2617368583)) (node (lf 33538393350181) (lf 1008911877701107776) (lf 33538393350181) (lf 33538393350181)) (node (lf 12396716463577138528272) (lf 140747018305550) (lf 12396716463577138528272) (lf 12396716463577138528272)) (lf 17248985325)) (node (node (lf 113810124955787) (lf 9371846788543219826704) (lf 113810124955787) (lf 113810124955787)) (node (lf 16174686353) (lf 122606552645644) (lf 16174686353) (lf 16174686353)) (node (lf 6510321741) (lf 140750240350270) (lf 6510321741) (lf 6510321741)) (lf 3244331)) (node (node (lf 828750302433935496) (lf 8265096195010743402526) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 4228309023) (lf 720654014831771656) (lf 4228309023) (lf 4228309023)) (node (lf 15503777959) (lf 1044936279760633894) (lf 15503777959) (lf 15503777959)) (lf 3187075)) (node (node (lf 10847144904496058220550) (lf 9371846803936382615596) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15503843527) (lf 129753110380556) (lf 15503843527) (lf 15503843527)) (node (lf 17114718439) (lf 1153025970157371442) (lf 17114718439) (lf 17114718439)) (lf 878307491996762156))) (node (node (node (lf 9740205152083120300038) (lf 7822131135164449013776) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1062946280693907620) (lf 8855392028460266979400) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1098997070630109332) (lf 792714902304587796) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 9445881521099197104318)) (node (node (lf 3288473613) (lf 1008885489422041104) (lf 3288473613) (lf 3288473613)) (node (lf 7852236851) (lf 950352990869733412) (lf 7852236851) (lf 7852236851)) (node (lf 876645) (lf 828755800930730020) (lf 876645) (lf 876645)) (lf 3391803)) (node (node (lf 1310874) (lf 7084369471799921393704) (lf 1310874) (lf 1310874)) (node (lf 35738356260913) (lf 8781388844198808289288) (lf 35738356260913) (lf 35738356260913)) (node (lf 1080992019110461640) (lf 101166478753834) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 878307490117713936)) (node (node (lf 57727649128487) (lf 1080958476622889004) (lf 57727649128487) (lf 57727649128487)) (node (lf 8560262138234951729288) (lf 101166478606348) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132507192107185) (lf 1062957271447273532) (lf 132507192107185) (lf 132507192107185)) (lf 1008913531129298998)))) (node (node (node (node (lf 1204359) (lf 1008916278633300040) (lf 1204359) (lf 1204359)) (node (lf 128105521160357) (lf 8855392018564662329398) (lf 128105521160357) (lf 128105521160357)) (node (lf 1695823) (lf 12348522508) (lf 1695823) (lf 1695823)) (lf 8121131093)) (node (node (lf 10403045515) (lf 7600833256674315042832) (lf 10403045515) (lf 10403045515)) (node (lf 16040583335) (lf 9372026965513663807564) (lf 16040583335) (lf 16040583335)) (node (lf 2023575) (lf 140748495519780) (lf 2023575) (lf 2023575)) (lf 3293449)) (node (node (lf 1220741) (lf 8855211861385427648542) (lf 1220741) (lf 1220741)) (node (lf 7010591510958326464662) (lf 116009885728810) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7047258149) (lf 1044936279626416164) (lf 7047258149) (lf 7047258149)) (lf 3318163)) (node (node (lf 123708011454623) (lf 9371864816135868874792) (lf 123708011454623) (lf 123708011454623)) (node (lf 565315) (lf 101164197052424) (lf 565315) (lf 565315)) (node (lf 110016382146554406048989228) (lf 1044936280431722544) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 878301993499017246))) (node (node (node (lf 4630683653) (lf 1080977171206242382) (lf 4630683653) (lf 4630683653)) (node (lf 1053936882281627786) (lf 8855355995265201438784) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 6510206993) (lf 792721504877281294) (lf 6510206993) (lf 6510206993)) (lf 1693419988264484952)) (node (node (lf 9961593089371192508422) (lf 7600923328666862616592) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 62126769446929) (lf 1144037459111116896) (lf 62126769446929) (lf 62126769446929)) (node (lf 104576584825608356753915930) (lf 107764488863812) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3195173)) (node (node (lf 12416376981) (lf 8265042151815214858270) (lf 12416376981) (lf 12416376981)) (node (lf 11585104751533024952346) (lf 130856044576828) (lf 11585104751533024952346) (lf 11585104751533024952346)) (node (lf 15369543845) (lf 8781713118765142343716) (lf 15369543845) (lf 15369543845)) (lf 3162479)) (node (node (lf 1400995) (lf 7600923344060025405484) (lf 1400995) (lf 1400995)) (node (lf 117111747289221) (lf 78069352218636) (lf 117111747289221) (lf 117111747289221)) (node (lf 13503521126143666995278) (lf 1153052358302613552) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 1144003926154002462))) (node (node (node (lf 13355786375) (lf 131952335061104) (lf 13355786375) (lf 13355786375)) (node (lf 59927477755949) (lf 1144019866925072448) (lf 59927477755949) (lf 59927477755949)) (node (lf 1728707) (lf 87970862825492) (lf 1728707) (lf 1728707)) (lf 16779215084)) (node (node (lf 13892706439) (lf 8855355968876922372112) (lf 13892706439) (lf 13892706439)) (node (lf 132504104607917) (lf 122607358050316) (lf 132504104607917) (lf 132504104607917)) (node (lf 778271) (lf 140753461575790) (lf 778271) (lf 778271)) (lf 3211569)) (node (node (lf 972878685320429704) (lf 9371954882630858309662) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 12953575607) (lf 666607515668217864) (lf 12953575607) (lf 12953575607)) (node (lf 66528037642281) (lf 8781695105466144456742) (lf 66528037642281) (lf 66528037642281)) (lf 3383707)) (node (node (lf 15503532199) (lf 918828890037256236) (lf 15503532199) (lf 15503532199)) (node (lf 1646665) (lf 801730896981164044) (lf 1646665) (lf 1646665)) (node (lf 1974385) (lf 129754720993340) (lf 1974385) (lf 1974385)) (lf 1008900885470511148))) (node (node (node (lf 110510650499207) (lf 9371657637358869921808) (lf 110510650499207) (lf 110510650499207)) (node (lf 11879669927) (lf 1008916275747618888) (lf 11879669927) (lf 11879669927)) (node (lf 778263) (lf 9002812830075578630164) (lf 778263) (lf 778263)) (lf 17249067233)) (node (node (lf 97317584773257) (lf 1143993478646005776) (lf 97317584773257) (lf 97317584773257)) (node (lf 4093943829) (lf 116009483075620) (lf 4093943829) (lf 4093943829)) (node (lf 1990885) (lf 8707628904894762926116) (lf 1990885) (lf 1990885)) (lf 3506497)) (node (node (lf 10551960982613777399830) (lf 7379562412976084877352) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 175926223028272) (lf 747672308961034248) (lf 175926223028272) (lf 175926223028272)) (node (lf 1080992019110232232) (lf 855777391849996330) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 954852740864573456)) (node (node (lf 57727112224777) (lf 7527136373262611120182) (lf 57727112224777) (lf 57727112224777)) (node (lf 15772262603) (lf 1044928579017981964) (lf 15772262603) (lf 15772262603)) (node (lf 141303419347177) (lf 1099005860212703292) (lf 141303419347177) (lf 141303419347177)) (lf 900825489529700416)))) (node (node (node (node (lf 1335435) (lf 109964249989192) (lf 1335435) (lf 1335435)) (node (lf 128104984289417) (lf 1080963974181027894) (lf 128104984289417) (lf 128104984289417)) (node (lf 999912930287337614) (lf 17181376524) (lf 999912930287337614) (lf 999912930287337614)) (lf 2023543)) (node (node (lf 13624500363) (lf 774698308798349328) (lf 13624500363) (lf 13624500363)) (node (lf 1071961176731369614) (lf 954876378753957966) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 6510288969) (lf 1062942981286101034) (lf 6510288969) (lf 6510288969)) (lf 3244301)) (node (node (lf 1237015) (lf 7379517371482252951582) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 1044951123436044330) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7852564549) (lf 855774093315112996) (lf 7852564549) (lf 7852564549)) (lf 3490145)) (node (node (lf 12953329809) (lf 8855392010868080934952) (lf 12953329809) (lf 12953329809)) (node (lf 1630403) (lf 1044909887320457224) (lf 1630403) (lf 1630403)) (node (lf 15906726061) (lf 855780690384879664) (lf 15906726061) (lf 15906726061)) (lf 900827138461597726))) (node (node (node (lf 13221568645) (lf 1008922877850550356) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131661) (lf 8265069192104676802624) (lf 26941055131661) (lf 26941055131661)) (node (lf 5167980561) (lf 738668408241160206) (lf 5167980561) (lf 5167980561)) (lf 2089211)) (node (node (lf 113809185431691) (lf 864770301345923088) (lf 113809185431691) (lf 113809185431691)) (node (lf 12953460909) (lf 950352988990685192) (lf 12953460909) (lf 12953460909)) (node (lf 1728715) (lf 104464342564924) (lf 1728715) (lf 1728715)) (lf 3162407)) (node (node (lf 12416458901) (lf 7600977379558972555294) (lf 12416458901) (lf 12416458901)) (node (lf 4362575917) (lf 639585914816921608) (lf 4362575917) (lf 4362575917)) (node (lf 7449927719) (lf 828759099599880230) (lf 7449927719) (lf 7449927719)) (lf 3252619)) (node (node (lf 88255274378863047984037892) (lf 864785694508711980) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412634141899923931268) (lf 792714901499052044) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16175194347) (lf 1044932977064640562) (lf 16175194347) (lf 16175194347)) (lf 927848736896958504))) (node (node (node (lf 11208417415) (lf 139648916504696) (lf 11208417415) (lf 11208417415)) (node (lf 59926403915789) (lf 8855355999663247949896) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327135043605) (lf 7010501419716539875348) (lf 64327135043605) (lf 64327135043605)) (lf 14093884496544365527102)) (node (node (lf 9346855575561) (lf 8265069165716397735952) (lf 9346855575561) (lf 9346855575561)) (node (lf 1466419) (lf 950352989393338382) (lf 1466419) (lf 1466419)) (node (lf 1826975) (lf 828753601907441700) (lf 1826975) (lf 1826975)) (lf 3391797)) (node (node (lf 1302683) (lf 6715389554328785485864) (lf 1302683) (lf 1302683)) (node (lf 17114341567) (lf 140748226887688) (lf 17114341567) (lf 17114341567)) (node (lf 108807751488355205487591464) (lf 8707655929791062081578) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3539327)) (node (node (lf 15503646887) (lf 927836089292013612) (lf 15503646887) (lf 15503646887)) (node (lf 7047028745) (lf 882795691481792524) (lf 7047028745) (lf 7047028745)) (node (lf 7584211049) (lf 1044939579503476798) (lf 7584211049) (lf 7584211049)) (lf 1144008874291871788))) (node (node (node (lf 9731907717) (lf 7379454313390888255504) (lf 9731907717) (lf 9731907717)) (node (lf 12819243175) (lf 1144024264971583560) (lf 12819243175) (lf 12819243175)) (node (lf 1827033) (lf 855765297222090772) (lf 1827033) (lf 1827033)) (lf 141304358772929)) (node (node (lf 96767761850510) (lf 7379454321087469649950) (lf 96767761850510) (lf 96767761850510)) (node (lf 1387141673934684180) (lf 140752454975524) (lf 1387141673934684180) (lf 1387141673934684180)) (node (lf 1990887) (lf 792723698397610020) (lf 1990887) (lf 1990887)) (lf 3227973)) (node (node (lf 8191075032088930599054) (lf 8265006128515753967656) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115691323553) (lf 1153012773199069192) (lf 106115691323553) (lf 106115691323553)) (node (lf 7449960491) (lf 1071950177185005610) (lf 7449960491) (lf 7449960491)) (lf 1080943082922860560)) (node (node (lf 97318121824421) (lf 8855301946572114755638) (lf 97318121824421) (lf 97318121824421)) (node (lf 1679437) (lf 140748897206284) (lf 1679437) (lf 1679437)) (node (lf 9445818464107210014896) (lf 140753461166140) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 927848738507571264))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1080969474624847936) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128104984289447) (lf 8855337975369133785142) (lf 128104984289447) (lf 128104984289447)) (node (lf 59928551661581) (lf 882802288551657484) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577896691) (lf 1153052362329145452) (lf 16577896691) (lf 16577896691))) (node (node (lf 110512261177481) (lf 8855193839290336739344) (lf 110512261177481) (lf 110512261177481)) (node (lf 16040468623) (lf 8855392030659290234956) (lf 16040468623) (lf 16040468623)) (node (lf 2023635) (lf 765702107344224292) (lf 2023635) (lf 2023635)) (lf 1157564758318907584)) (node (node (lf 10403094675) (lf 6715389548831227346974) (lf 10403094675) (lf 10403094675)) (node (lf 11437512784544503578646) (lf 122606687060006) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1925283) (lf 828760198977306660) (lf 1925283) (lf 1925283)) (lf 3375445)) (node (node (lf 1319071) (lf 7822320299542938452008) (lf 1319071) (lf 1319071)) (node (lf 141300197695649) (lf 8707628889501600137224) (lf 141300197695649) (lf 141300197695649)) (node (lf 16846282987) (lf 8560172049193664806954) (lf 16846282987) (lf 16846282987)) (lf 1144003925214478352))) (node (node (node (lf 1089541) (lf 1008918479804039244) (lf 1089541) (lf 1089541)) (node (lf 8560118009301034123400) (lf 8265042170506912530496) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 6510207053) (lf 130849266171916) (lf 6510207053) (lf 6510207053)) (lf 16577880247)) (node (node (lf 81000834017446539126980612) (lf 7822239221555506102288) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 62125695672361) (lf 1144027563506466894) (lf 62125695672361) (lf 62125695672361)) (node (lf 1777877) (lf 1062946279820984368) (lf 1777877) (lf 1777877)) (lf 3244303)) (node (node (lf 1499287) (lf 7527136360068471586846) (lf 1499287) (lf 1499287)) (node (lf 105565532897448) (lf 122607895969840) (lf 105565532897448) (lf 105565532897448)) (node (lf 15638241477) (lf 1098968476816998436) (lf 15638241477) (lf 15638241477)) (lf 3309929)) (node (node (lf 15101075617) (lf 7822239236948668891180) (lf 15101075617) (lf 15101075617)) (node (lf 97926681115943859833552900) (lf 8707908112678497615880) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 132507057627309) (lf 140749300006960) (lf 132507057627309) (lf 132507057627309)) (lf 954870333990141982))) (node (node (node (lf 1105927) (lf 1144030866671910996) (lf 1105927) (lf 1105927)) (node (lf 33538124898317) (lf 954868682172563520) (lf 33538124898317) (lf 33538124898317)) (node (lf 6510157841) (lf 882783596854083598) (lf 6510157841) (lf 6510157841)) (lf 17249034485)) (node (node (lf 113810124972175) (lf 8265042144118633463824) (lf 113810124972175) (lf 113810124972175)) (node (lf 16174686377) (lf 1044957718224109576) (lf 16174686377) (lf 16174686377)) (node (lf 2056347) (lf 1044939577892864062) (lf 2056347) (lf 2056347)) (lf 3457321)) (node (node (lf 12416458889) (lf 9371864810638310735902) (lf 12416458889) (lf 12416458889)) (node (lf 35738356211743) (lf 74770817318920) (lf 35738356211743) (lf 35738356211743)) (node (lf 16577847527) (lf 8560090982201348735014) (lf 16577847527) (lf 16577847527)) (lf 3473785)) (node (node (lf 1026913085091496068) (lf 8265042159511796252716) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 13893181639) (lf 96767761055756) (lf 13893181639) (lf 13893181639)) (node (lf 17114734831) (lf 8560145031993947045938) (lf 17114734831) (lf 17114734831)) (lf 819749701120606252))) (node (node (node (lf 9740205138888510980100) (lf 7379409277394614468624) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130304007577765) (lf 927851482454802504) (lf 130304007577765) (lf 130304007577765)) (node (lf 134704470204565) (lf 828755799856988180) (lf 134704470204565) (lf 134704470204565)) (lf 141304358887615)) (node (node (lf 3288473615) (lf 954842293893496848) (lf 3288473615) (lf 3288473615)) (node (lf 133052920774802) (lf 14161281084) (lf 133052920774802) (lf 133052920774802)) (node (lf 1153045214564909216) (lf 1153012775078117412) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3506487)) (node (node (lf 10805797013) (lf 8855211866882985787432) (lf 10805797013) (lf 10805797013)) (node (lf 17114325151) (lf 7231862342004387381256) (lf 17114325151) (lf 17114325151)) (node (lf 132506789388489) (lf 8560090984400371990570) (lf 132506789388489) (lf 132506789388489)) (lf 878301992559493136)) (node (node (lf 22542605918217) (lf 8855446056262632734764) (lf 22542605918217) (lf 22542605918217)) (node (lf 1044953874296258756) (lf 91263491948556) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7584194609) (lf 1062953972912341052) (lf 7584194609) (lf 7584194609)) (lf 927848737836482614)))) (node (node (node (node (lf 1335429) (lf 1144019869408149568) (lf 1335429) (lf 1335429)) (node (lf 97318121808009) (lf 8855355989767643299894) (lf 97318121808009) (lf 97318121808009)) (node (lf 15839371466) (lf 140749299908620) (lf 15839371466) (lf 15839371466)) (lf 16846315699)) (node (node (lf 1006739467) (lf 7084324422609508073488) (lf 1006739467) (lf 1006739467)) (node (lf 12819193999) (lf 1008918474770874444) (lf 12819193999) (lf 12819193999)) (node (lf 1826967) (lf 90170691387428) (lf 1826967) (lf 1826967)) (lf 3178761)) (node (node (lf 1220755) (lf 7600833264370896437278) (lf 1220755) (lf 1220755)) (node (lf 105015777091751) (lf 1004399485335765034) (lf 105015777091751) (lf 105015777091751)) (node (lf 1876069) (lf 1153019372147982372) (lf 1876069) (lf 1876069)) (lf 3490135)) (node (node (lf 10805829777) (lf 8265060171711282511912) (lf 10805829777) (lf 10805829777)) (node (lf 1153027620231119008) (lf 1153018270757289992) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 9224444023324234301610) (lf 801737494722134064) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 774708756708950046))) (node (node (node (lf 1409392645) (lf 954876383787122766) (lf 1409392645) (lf 1409392645)) (node (lf 11611234443) (lf 7600977398250670227520) (lf 11611234443) (lf 11611234443)) (node (lf 7583948873) (lf 1062977062656868364) (lf 7583948873) (lf 7583948873)) (lf 1144050111280365750)) (node (node (lf 1171471) (lf 9371765723749927010320) (lf 1171471) (lf 1171471)) (node (lf 35737416572945) (lf 1144030862041350228) (lf 35737416572945) (lf 35737416572945)) (node (lf 1007709) (lf 1098976176351641650) (lf 1007709) (lf 1007709)) (lf 3490079)) (node (node (lf 12282224791) (lf 9371810767442782191646) (lf 12282224791) (lf 12282224791)) (node (lf 4228276267) (lf 1062972119417978928) (lf 4228276267) (lf 4228276267)) (node (lf 15906676901) (lf 8560172045895129923620) (lf 15906676901) (lf 15906676901)) (lf 3244397)) (node (node (lf 417827) (lf 9371765739143089799212) (lf 417827) (lf 417827)) (node (lf 125908377215173) (lf 738668406630367244) (lf 125908377215173) (lf 125908377215173)) (node (lf 8855504637150434525356) (lf 1153049059767681072) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 1080971123556745246))) (node (node (node (lf 9597689991) (lf 123158389522528) (lf 9597689991) (lf 9597689991)) (node (lf 26941055082509) (lf 9371954901322555981888) (lf 26941055082509) (lf 26941055082509)) (node (lf 696403) (lf 738678309751390228) (lf 696403) (lf 696403)) (lf 140754267570412)) (node (node (lf 13892706443) (lf 7600977371862391160848) (lf 13892706443) (lf 13892706443)) (node (lf 106114751766697) (lf 116009885581324) (lf 106114751766697) (lf 106114751766697)) (node (lf 6241820749) (lf 140750643003460) (lf 6241820749) (lf 6241820749)) (lf 3309867)) (node (node (lf 972865490509791368) (lf 8855392005370522796062) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 8523341879) (lf 6493893499862860808200) (lf 8523341879) (lf 8523341879)) (node (lf 9076870068535266164902) (lf 1062940778772791334) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3219847)) (node (node (lf 10847144912192639614982) (lf 7600977387255553949740) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13893165191) (lf 17181179916) (lf 13893165191) (lf 13893165191)) (node (lf 16040911055) (lf 1153055656971763762) (lf 16040911055) (lf 16040911055)) (lf 927848737165393964))) (node (node (node (lf 9740205152083120300036) (lf 8264852992934283558928) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 129754184655018) (lf 954873080219074632) (lf 129754184655018) (lf 129754184655018)) (node (lf 1098995421161226388) (lf 828760197903564820) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 9445881518900173848766)) (node (node (lf 3288473609) (lf 9371954874934276915216) (lf 3288473609) (lf 3288473609)) (node (lf 3422855189) (lf 950356289404665892) (lf 3422855189) (lf 3422855189)) (node (lf 876647) (lf 765702100633337892) (lf 876647) (lf 876647)) (lf 3350935)) (node (node (lf 1261716) (lf 8264961092519480180776) (lf 1261716) (lf 1261716)) (node (lf 1441187619047702576) (lf 1153011673687425032) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1080992019110461608) (lf 1062950678538584106) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 918841536031588368)) (node (node (lf 57727112241161) (lf 9372026947921477763116) (lf 57727112241161) (lf 57727112241161)) (node (lf 1044953874296258696) (lf 93462515236876) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 141303419363561) (lf 140750642249788) (lf 141303419363561) (lf 141303419363561)) (lf 1080963977066709046)))) (node (node (node (node (lf 1335431) (lf 1008916280780783688) (lf 1335431) (lf 1335431)) (node (lf 128104447385737) (lf 8855446061760190873654) (lf 128104447385737) (lf 128104447385737)) (node (lf 7449731087) (lf 104465953177612) (lf 7449731087) (lf 7449731087)) (lf 16443662549)) (node (node (lf 11476787339) (lf 7822194185559232315408) (lf 11476787339) (lf 11476787339)) (node (lf 16040386703) (lf 1144026463994839116) (lf 16040386703) (lf 16040386703)) (node (lf 9076798002143725928598) (lf 140748629737510) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3326217)) (node (node (lf 1745045) (lf 774706005379743774) (lf 1745045) (lf 1745045)) (node (lf 9076653869361651925158) (lf 122606955495466) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7852630117) (lf 1062950678135930916) (lf 7852630117) (lf 7852630117)) (lf 3375457)) (node (node (lf 1319057) (lf 8265069178910537269288) (lf 1319057) (lf 1319057)) (node (lf 581699) (lf 1044936277747367944) (lf 581699) (lf 581699)) (node (lf 13429734148749316948012) (lf 1062950678941237296) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 864780749256523806))) (node (node (node (lf 4630814725) (lf 113262784872526) (lf 4630814725) (lf 4630814725)) (node (lf 1417261) (lf 918839885153534016) (lf 1417261) (lf 1417261)) (node (lf 7583948817) (lf 101165808336910) (lf 7583948817) (lf 7583948817)) (lf 1693419988130267224)) (node (node (lf 9961593097067841052682) (lf 7822284257551779889168) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 11216124826914660876304) (lf 1144046255204139120) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1827019) (lf 127555698163816) (lf 1827019) (lf 1827019)) (lf 3227941)) (node (node (lf 12416458903) (lf 8855337962174994251806) (lf 12416458903) (lf 12416458903)) (node (lf 532541) (lf 130856849883196) (lf 532541) (lf 532541)) (node (lf 1892455) (lf 1153051257985663012) (lf 1892455) (lf 1892455)) (lf 3211631)) (node (node (lf 1466531) (lf 7822284272944942678060) (lf 1466531) (lf 1466531)) (node (lf 125908377182341) (lf 855761998686830604) (lf 125908377182341) (lf 125908377182341)) (node (lf 13503584177088541573198) (lf 101167015624754) (lf 13503584177088541573198) (lf 13503584177088541573198)) (lf 1144021518340046878))) (node (node (node (lf 10134610055) (lf 131954482544752) (lf 10134610055) (lf 10134610055)) (node (lf 59926672416781) (lf 7600977402648716738632) (lf 59926672416781) (lf 59926672416781)) (node (lf 1990867) (lf 6567779561946705330196) (lf 1990867) (lf 1990867)) (lf 17181868268)) (node (node (lf 13892837519) (lf 918813496874467344) (lf 13892837519) (lf 13892837519)) (node (lf 132503030800529) (lf 14160461836) (lf 132503030800529) (lf 132503030800529)) (node (lf 1843423) (lf 140753864228980) (lf 1843423) (lf 1843423)) (lf 3244337)) (node (node (lf 972878685320413320) (lf 1080950780041494558) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 106115691372703) (lf 792721504474628104) (lf 106115691372703) (lf 106115691372703)) (node (lf 62129453998121) (lf 6567833617236861780010) (lf 62129453998121) (lf 62129453998121)) (lf 3408255)) (node (node (lf 100616656707719) (lf 9371864818334892130348) (lf 100616656707719) (lf 100616656707719)) (node (lf 7047028805) (lf 101166075904012) (lf 7047028805) (lf 7047028805)) (node (lf 62129856946281) (lf 130854232637500) (lf 62129856946281) (lf 62129856946281)) (lf 1008913530458210348))) (node (node (node (lf 11342520455) (lf 6346436645261274316816) (lf 11342520455) (lf 11342520455)) (node (lf 12819243179) (lf 9371954905720602493000) (lf 12819243179) (lf 12819243179)) (node (lf 974871) (lf 1153019371074240532) (lf 974871) (lf 974871)) (lf 17249067201)) (node (node (lf 792721505079378056) (lf 6346436652957855711262) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 7852236837) (lf 122606552842276) (lf 7852236837) (lf 7852236837)) (node (lf 1876163) (lf 8781415881189735350308) (lf 1876163) (lf 1876163)) (lf 3522881)) (node (node (lf 10551960982613777399822) (lf 7527136365566029725736) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 175926223011888) (lf 8560036922513145774088) (lf 175926223011888) (lf 175926223011888)) (node (lf 1080992018976014504) (lf 882798990016872490) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 954870333050617872)) (node (node (lf 57727649128457) (lf 7600923349557583544374) (lf 57727649128457) (lf 57727649128457)) (node (lf 13758980235) (lf 1062942977795899404) (lf 13758980235) (lf 13758980235)) (node (lf 132507057856689) (lf 140753058463804) (lf 132507057856689) (lf 132507057856689)) (lf 900827140743299136)))) (node (node (node (node (lf 1597579) (lf 1144024269602144328) (lf 1597579) (lf 1597579)) (node (lf 128105521160329) (lf 9372026953419035902006) (lf 128105521160329) (lf 128105521160329)) (node (lf 1071978770998050958) (lf 104457765879820) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 8523817079)) (node (node (lf 909820593553129611) (lf 9371720687753653223440) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 1071961176731336846) (lf 9371900865823608832078) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 8120967257) (lf 140748898172970) (lf 8120967257) (lf 8120967257)) (lf 3293453)) (node (node (lf 3691241495) (lf 8264961087021922041886) (lf 3691241495) (lf 3691241495)) (node (lf 9076653868811560468630) (lf 1062965521945559082) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7852564517) (lf 882795691481989156) (lf 7852564517) (lf 7852564517)) (lf 3514795)) (node (node (lf 15100813457) (lf 8855446054063609479208) (lf 15100813457) (lf 15100813457)) (node (lf 1663171) (lf 1062924286098374664) (lf 1663171) (lf 1663171)) (node (lf 16175177957) (lf 882802288551755824) (lf 16175177957) (lf 16175177957)) (lf 918841536971112478))) (node (node (node (lf 11074183301) (lf 1080980469741125716) (lf 11074183301) (lf 11074183301)) (node (lf 59926672416811) (lf 8855365002464456196160) (lf 59926672416811) (lf 59926672416811)) (node (lf 7584096333) (lf 8707601871202370748430) (lf 7584096333) (lf 7584096333)) (lf 2056435)) (node (node (lf 87420906365063) (lf 9371810759746200797200) (lf 87420906365063) (lf 87420906365063)) (node (lf 11879686289) (lf 1004399483054063624) (lf 11879686289) (lf 11879686289)) (node (lf 2056403) (lf 127554087092284) (lf 2056403) (lf 2056403)) (lf 3211559)) (node (node (lf 14563942549) (lf 7822338308443889827870) (lf 14563942549) (lf 14563942549)) (node (lf 1564735) (lf 87970057125896) (lf 1564735) (lf 1564735)) (node (lf 16040927463) (lf 8560081975002093977638) (lf 16040927463) (lf 16040927463)) (lf 3375481)) (node (node (lf 95119098552453) (lf 9371810775139363586092) (lf 95119098552453) (lf 95119098552453)) (node (lf 8412670170696942895236) (lf 101165002031116) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 140203907735783) (lf 1062947375842558002) (lf 140203907735783) (lf 140203907735783)) (lf 1008898686447255592))) (node (node (node (lf 13356032135) (lf 6198817656675055681552) (lf 13356032135) (lf 13356032135)) (node (lf 59927477723149) (lf 9371864833728054919240) (lf 59927477723149) (lf 59927477723149)) (node (lf 102762974726248130400632900) (lf 9002749779680795328532) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 14093884494345342271550)) (node (node (lf 26939175854093) (lf 8855364976076177129488) (lf 26939175854093) (lf 26939175854093)) (node (lf 450611) (lf 116008006680590) (lf 450611) (lf 450611)) (node (lf 1843297) (lf 747687702123823140) (lf 1843297) (lf 1843297)) (lf 3506485)) (node (node (lf 1269907) (lf 7084324435803647606824) (lf 1269907) (lf 1269907)) (node (lf 140200686117023) (lf 6125057697579801018376) (lf 140200686117023) (lf 140200686117023)) (node (lf 108807751488355205353373736) (lf 9002803834970951778346) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 711647910458277904)) (node (node (lf 15503515783) (lf 8265096202707324796972) (lf 15503515783) (lf 15503515783)) (node (lf 128106595147973) (lf 1044925280483049484) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129856913457) (lf 1062953978012991550) (lf 62129856913457) (lf 62129856913457)) (lf 1144021519279570988))) (node (node (node (lf 110510650499205) (lf 7527028265980833103888) (lf 110510650499205) (lf 110510650499205)) (node (lf 11879637135) (lf 7822347340931912024140) (lf 11879637135) (lf 11879637135)) (node (lf 1777863) (lf 1062930883168141332) (lf 1777863) (lf 1777863)) (lf 17248952545)) (node (node (lf 792721505079378056) (lf 8264898036627138740254) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 1387172460931465252) (lf 950352991003951142) (lf 1387172460931465252) (lf 1387172460931465252)) (node (lf 1892547) (lf 7010555471708161441828) (lf 1892547) (lf 1892547)) (lf 3293509)) (node (node (lf 8191210140627843104918) (lf 8855301938875533361192) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 141300197744817) (lf 6494019600652427411464) (lf 141300197744817) (lf 141300197744817)) (node (lf 16040960235) (lf 1098971775351881770) (lf 16040960235) (lf 16040960235)) (lf 1080971122617221136)) (node (node (lf 101716168335525) (lf 864791192066850870) (lf 101716168335525) (lf 101716168335525)) (node (lf 5167996997) (lf 801737494051029004) (lf 5167996997) (lf 5167996997)) (node (lf 1085498367919587504) (lf 140753863868476) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 954868685058244672))))))
set_option maxRecDepth 524288 in
private def p25089 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x55e7a1819b12ca3d0c0cb887712be25740c388f7068e25a4268849f023e3ba41ba82b512ce055c339896b1e9e1d5435687531c1a3b8e2598ee29e9f25a424f895d0c421cfc38b86331c22184c4b18f4d88a6045c7a5c4a708d9055e4af895d12d23d0c0c388f7093e188478981570d5a25ac3aa863d0e7e19447a4c6130c653d1e3a184cd0e8a3d1a271c4d70952138a7a3c71b09c13d0e7a1896509ae12ac2738f3d11ee25744af867502ae25aa7a1c95d12be3cf447b834712d2135408f849f1dd20dd43108f3f1e8625ac339896702da056470b86ad0eaa1cfc2f486349e8b0ba46464f4382ae25727a0c10d0df3132c30a8ed28def1be437b4f3f864e32ea79ec15d02d93cee31d865a9e73168c2074f378b8a0f1c1f9841a9c3b188470e4f358d06139a799c67509cd3cc626b818d1e4d3b360ae8ecc9e5f15142b84f2d92c63c2e2298f0a9e5700e40388f299c7205b2793c12f06c2383a75dc355071d0d5e31f865082c713741ab8163009e060a0b1c4dd06ae3b3475d816300493c9638f875b1dc53c060648e328e3b1bc437a87550e3e1ab438e8f0102e91ac637c86b09e470bdc68746e58e8a1b92096c3710c76056c37887550259055e31d8f1302ae3b8a761cec302e93ba637886f50eaa1c7c356871d02ea12c42704edd86923b747744ebf9d7e1d4a790c3f30b8a106a78fc4db06be05fc263866a9e3b136c1af8e0e9deb3bd43564f1b8c8a190c2864f1988ae190c3084ecf8d5e3b3c1b94f1788a611b278ac3f308193c4e08f8ed49e2304bc782446988a611a2787c63d0ca13c3638f871c9df7136c31e8efa9e17045c2364f098afe17ac7574f0782120b82782c1891c1d3c0e31e84db06ce19aa74ac53f0a463a52780c47309c13bfe16f8dc49dfb172c2e6850c9df7171c3344ef98c7a19aa77bc2df1b7516ee2dd85bf0a19059626981649deb1d5438b412d89a604b2766c4dd06ae04bc0bf416589c21c5c3aa812d8d5a1d4c76640bf825a02fa05cc165017205f2374c6f90dd13bce70883711de31c74767c71f0de91c2676787089ddf1c5c776c7550ea53bae2d186529dd3134c31183490cb53b9e38b8e109dcb045c0b54ee389a6188c1a9865a9dc3077418f4edf8cb63b763a987550de20dc276dc115021e009276cc4d709cd3b5e1e383ee9c6b38d42304ed589aa0d0c0ad81749da7113c24c84611da338d47084ecf8ea21d5a766c17508ee196a765c53f0cd13b2638f86ae9d8f0b7c6554ec58c661c7438f87489d870dc4760c6ad1d7f1d543784ebd824e18ac18c4e5789ae395a75dc16502fd06f601b81bc9d7312942354eb7875211aa35ec0690d7a1d343474eb58a9a152c24b4eb38c5619aa02fc1b30a9a017a758c5270c1615ca757c5230b5d3ab604d84c89d5717dc2918545040e15ba399c1b70e653aa62be8ea49d4f015c24b4ea5812608b2751c1b70c120b9237fc7150dfd3a861e483ee9d3f15042864e9d8796009274dc09101553a6625284969d2f148c2b74e958bd615c202fc05f03c138f60208e3c8e4b1cf4392469b8e9e1a6a749c7550e7d1a26366868b1ca9001e3448006874f0e5428e845d074d382e0d88e0a9d2310242644e8f8986103a0e3c1b10a52071a746c52f1d1706c40e343c187360f02744c69b0e9e1b52743c533038706c40e14e5b8362396a399c1091cc11a3634687329d0b1d3435e4e838362010c29a81c68d8314fc2b7468b8d161b02740c5810b06132273fc6bd0e9a1b4a73ec6bf0d971d3c36541c98362072273dc6c90d3139e61cd80430a6a0ef273bc39b008614d41df4e75836214a40e146c98e9a1b22739c5850b5d39c61cd83c1004a39be1fb840e9cdb0f2c25683ee9cd738e40b74e698156399e398869f8e2a1a7a732c4a508d9398e34e86fd8e7a1bf2730c60905cd07060d881c09cbf06c4021853503891ade39e86b69cbb163404e82349cb714cc30482e7001a072272cc5950d921d343954e578946139272ac1ad009a0732728c7550d59393e72a8e511c9e10ec21288de9cab395472788c90852230a72ace5514ba10ac5324e55888610dc52b4e53836e057c1734e51889210f42188a829c9f233c46a842f11813936025853b0399392e23e847b1c93058404e84c89c8f187c31a83751c8b1d0c3a286f28aaf155c47e89390aaa24da481c4d7095213922bbc019001214c41df40bf817e39022abc5571206154c48045578aae15644ab45758aee13c42ba4e4383da07945b44e4182ba05f271fc4d91c61182e1f183df092d0fc624b84c90c161434322862e825304a40c2816500490fae1f8847f07d538f61cd84670a620f022c4c1b10a6a07222c3c5890b0e132271dc4ad02a538e60af8161004938de25681549c6b1c642afc7510e1115762af84eb0ab911d623b84750cb538ce26c83c707e61072718c3c7084138be26b84e29c5b0fcc205460f8c1e0b9a715c4d502b618ec0bb8e298cb6055e357871f0eb505360ab848302991c0e37d874f0e0504a609481630309389e292856c9c4b0cdc1b84e238b3616a42864e218b3a16ac2864e1f8682387616f83069c3702241f64e1985be0cdc1804e17868e383270ac5dd0bb237c2709c14f02a2020c1934e1189a2126426584e09c1f05740bf4e0d823e05d2705c03f039138260d481bc97bb2f74018802b16952f765ee802916cd) (q (ReplayFast.packedGroup 6 0x5740b44f978a2a38227c7c1d106393de60e882268b13010c2c44f2b8c7a19a2774c5bb0cd13b4e30a84609d4b154431b4e7180820ef2726c3f70049390e35c8e2b8d3e02b244dc039007a11aa3aac1310ea3015424b412b825600923a7c0411ce11d360cb8f2a82c704bc0b1474589a23ba238ec4d10e3904a626e81288e8712b47c7473d82b63de239dc4cb1da51ce60cc8f3c8e6b0d44715472d85f23e5a38fc2a3113506f629081bc8cb706ac75243a583d6390a116c1ef1c9905de26a8176839b06ac0e641cf8356073a0d6c1ad04590e561ca83a488c7113c2314461889e118222fc44f08bd134e269865a82f713540bd417989aa05e232ec4d30cb912d638f84b488f31c7c23c46938e7a1a4a003c74f000d1bee3a786fa8d6b1d3c35a47298e9e1cb2363c73b0d8d1c563a287428e1f1d4438746dd8ea21b72375c7550dd51bbe37787388e271bbc39447018dde1c02354c7150d511a5638a86948e231d3439a46a38e9a1a8a25ac71309691c3e38884b488f31c3c23c49638c76056c4b14fb3823e05d626a81749f63006c1734faf82ba061c79ac12302fd197e269865e9c2f135470b4eb789b63ada0c7c4ad031d383e31e8e0e9e3b062c78e4f07836e3c1a75cc4531d713cce26d8f32874f135c79a4035806a0e9a754c1ad1d5102fe26e80be9c8313747204e61836e3982307c1b70c1d0ee61cd83b8877f0e6c1df461188ae18420e2c1b1038907860d981e089d3135c274446f88a611ba235c45308d50fee1cf83fa87770e6c1dd43bd87360ef220ec4d908390f4e1ce83d2846b06d411a441f89b2107a20dc4d90835108626c842088471364211467189b619c2334c4db0cd119b626d866c85cf06dc17342e5836e0b92170c1b705c10b8e0db82e2830713740c1417d89ba05f20bfc4dd02fd060626e81808cd7136c335466f89b619ba766c18b1d993c663128f189cbb06d472e4fad804a3b6c7d5c121029d3ea626b819f0cfe13a27d3c12f06c2061626e81849e0b137409783611e093e966f28d1b05ee376a79bc4db1e6d3e8e1e484969e4310e421689b31e4226d27d0c3f3081d3e7e7a786329e23136c1b28f109e8f11144dd4ecb89fa15ba75bc6291d9511b630f845309a23adc236861313663d1c31945bb8c32185c2dd4f9d8c3e38a22ccc5991e853e6e2a085729f3313641e384969f2f0bec6884cdf83de337a05cc4dd01713e561d083e889cb135c2724f938a5215c27c8cf570c6d138626884e09f1f02147c6c14f09260fba7c5ce4506dd3afe75f83749ebb187c269863b068a3d727c4c4730d593d761588f5c9f0f1bc41b94f858c8218fc2864f83898e19520c7c123031e02140a74e318b9238c27b2c4d31ec93bee3398efa9f0310944e84f7f8c7a0d9c7074f658c763d92273c4d70cfe139a3a9c6350e7e1d5426987530cb53df631d84d3069e188c32d416582ca11cc23883169ef7136c2e28669092203242104f79893e18ec1a881649eef188431a4eb389ba0d947594e3189ba035c7184f7589ba12ac0c884e69ec713547b146ad89aa0dd437886f30eaa1d14356874302ea11dc31a4f738afe3d0a7b8c43f088a10cc4d989b11c6626d27a5c4531e953dbe16680fe9c1b13541a98e0c9e6f10d422089b51e6e26ca7b6c14d1ed7053c093832696f7124c0a7470b8e3e1c2a5b6cba916da07a45bd489b85620abc44d4edf8cfe138a707c4db1c1d3b562298eb69d871c84760c6f706ed383e33985c70cd925ae2d1864e92d31354761496786e23b0476a496386a20c5e269896282af055c0cd831692cb3d5c319496189a63b7a47bc35911ed055e0ab8199062d0e3634082cb0719257e1f984c8871f0444012415792ca383c1c781570c56136c31e86710cd619cc4b385d1086625821c7c96912ca257c268896b0c3e18ec1a2838e9ed30fcc79c4f2d822e05ba714c49f1c2218547624e0f82ae383c1b1896a9c1f0cfc4b4896512be2576268861f0c760e3e7b4865a862f383c4ae838e862b0c5424a831692c738a40ba48f78c563be21c7cf2d1c1e055c76688f702b625944b4849f06420e3c33b896b06a218ec0b284cb12c63c9e08b8f269e5b383c1aa81569e4f049c25381509df3136c33b8ef89c1f3c9c47b8e0f12be25a425583431c4a1bc437987550e8a1ab43a18ed508e611dc31986130c2a3cb2793ce0f09ae3c9c0ab4e0f9c1e259279dc10d02e1383e70788f712be13441a1815b1e76129c4b184cb0e3a389279dc15b12be0d0c4b4849f09a238943798ee90e3a1d1423b84cb0e86258c3198453022e184c2364e0f92be13440ab84dd025e383c19f8f3b1ed31d4c3aa8f678de238927b2c61f068a3b7a7b1c1751ec33b041ba4f5f89a6187c1a2863b056a3d7632d8ebf06e53cee0ab8969067e0d944b5861f1e753d6e0428e369eb338e40b44f578abe1d027aac07d00e200927a9c68105b20e4a792c6150c6539962298e648ddb0ccc37186e18ea21bb2357c7550dc1055e0ab81990d5d172e2e58f428d5f055c357896512bb135c2558f348d5f055c357896b0cee18f443b88f702ae25741a6835d19991abe2688f3d11ee1abc0b5810d12d2127c77289631c6b113c2658e110c2a38d2357c95d06a6056470686af0c763c927a8c6331d273a4c3704f4f9dda1cfa7a1c6250c52143243bc18b09b63c741af84950cd5) (ReplayFast.packedGroup 6 0x383427045bb8b763ba4300508b8ca63ba4328508987f2009276ac4a51da9421e2c183faa10b13ec2b65083823605c2840c07320ff030407b4ee98c7a1664774507d9e8619ba83dc0bb0182009283ccf1b0b9719ac2e5866ca0ef13d417150758e261aea839c48309260fb2838c40b098625aa77acef51f65417600682e4995b140c30d4c8b810e4172628c61f206d1b7e62886df05de0bac6474c5198a232b417a8c8a986b047c374cf7d0dd230d2837c4c702dd41b61a6811f1fea056c3738ec902f53b1676284e0a0d716b432950698b5a1042833c55b00d2419634a8726a0c716943294c559fea31547fc4f1f898619b20c0c0c503011bb616f834d0dda3fd2639c2e918e519f633e8ed90902120c78f47cd8f9a18d24b2c96508bd3fd608f8ff4a0c3140c2d74c559d921b9a627c15f02d51b7e62a82e9189d0c0623086df0601417e35b869ca0bb15ac1f5505b8b4a09ca82bd05720ba416c6ac825917d1417611c824f049a2fba82dc2410486300a82bd05719fa2f4c1238ce8a0af415c5e8825319dd416612082451b45415e11e823b17b1357e6d28c0d048e357a82ac03f20a714cc0e44f219e1e18f477c86530c0e3c82828c6151425413e2d2826aa09b01041e0504b895e1382824c4cf08c1411e2a18541092d410e821841ca08b132c23050438532106a813c5330c353d5e7ab84608b9f173c20f4f238a4a409a6e7c241049a358269ccd391b9e3c8c6e24dcf85da0bc46944d399a72373c6ff4cc3a066330a81ac615206d40ce81982ed2069410630f8621115d40de2658fea9987330c81b8caea07f126c81ec6152077133c7f550398c3e188450d503785d2324a81ac2f7191540ce65682f1191d0c5e25884af062d373e1748dce8dd31ba43ae46df8e161b7a61ac34f1c391b2e36586d4975b18847cf8f7c969b2eb45a680e9186940c61a3811f0e8a0dc2817c0890646049c71b4eb98762046c75c502d8d1a1652815c5a31d1e3baa716c5a31c5940a62d1840aa04f148c32b502589961cf21c6c355071938367068716a047110422389c0a0430e7c264501f8b8e19ba80ec3a108193bd677a8e10a03712540c250199c220d340ad87171ca23eca7dbc4cb1f1b056c1a8863b02c93dce30f86328ad315942b4850c9e6f3c3c31e86770ca614ac77c8f730cd93c3e33b8f0e9e4314ac30d4ec78afe14326cdc287083526fe0058e6a937b398c1ca49bb8dfa0e524dcc1f11b3526ce78b84690c9e04644d8c52d07791f2e08f8fb688db1f2c23689a589561392447c7150c691f3623c87488f97066c236474f8a620ee2236c74f1366129c08b8f170c2e11b479389a505c63b1a236c74f094e045c78b861308da26c44dc87cd0f9626ec44789bd093e0c8c79b89a50e7e3bb47be89bf09b618f433985bb0cd21244790488f8e9e26cc25389b90f961f3408b8f6d113640644d88f8d088e223a80cc74f094e26cc08b8f6d11361f2c3e680791c723b9280bc749202b3c342705013824a022a7c6c1171f193f4e2d1859f077911b63a7811708d926ce4dc874f022e065c4478fd308db26e43a789bd093e129c78b861313761f2c3e68ed508da26cc4df84cd0c7a19cc2dd84e10cd21c6c30e87150c65404624883ee93771d3c08b89ba9e6f0c8c79b8632a01f049c0aa5009878e106a4ddc9bb1372402422289b0a01b01dc805c125029d40264dc89bb0e9e129c76a843f1365401e2aa8636a00b065c042814c8b33167c2cc50038b461812800c49502a13ffe262840e9ffb14c41df4ffb818600927fbc041077d3f8e78a83f31e8f0efc296840e936b032c06880248e9f1d3c4d889b9136a10e44d949b59e8e1d3c4d889b90b4610b47d089b49f8b0fcc7e24fcf9fc619527a3c9b90e9e3d1c4d84f9183a601827c6c0711eb13dc6041814c8173048c05c80bf1db53cde31089a4936f14d41e049098c4238a23a7cf7113721f2c3e6874f0102021403c888f121226dc76d8fcf1d4b168c73749b78f961f347ac49098f961f3404080791c7204ec0b7474f8f9624242b589b71fee168c3a749b7895a3e342568197111e0fbc1e38435136924264db84cb093224247c88f37021a26dc2658499137a1854230855f0e823a947fbc9b3095a0fbc1e3842713693cde4848f369f2326dc3e585a31e6e04343a78551137a18547c884608e9f043c1f58e6d07561d3a79bc4ad1ed924264db8197111e061c48484cb137a3cdc7fb4f71937626e47b8844b111d3fe61a6815b1f653eb60928fac9fef1cf44df4f719ee226ea7fac34d1c393f0e2bf85ae9ee3065c3e587cd08663dc421f89b51366030c05e8edb1f853fce24884229fe318f43398fd49fdf0d940bf4fed898619527f5c96508c1034e0698e409fd31d5c2af84609fcf0574097836102fd3f960978e409fc7130c2084fe183b218b42a74fb782b63eda7efcf8509913f7623b86329fb70fd42864ee38966134a706ce511dda3b8c7064fd98cea3f5e31e8fd58c560d8c3354e4d9c9a13227cacf9508bd3f4e22389b09fa300f42094fcf888226ca7e6c63b0b0f187c26944198b0e10641fd4fcb878e10727e4c3f7081904ae098812a9f8f032420f40ff819203fa7e2c5c9083d3f0e78a8169075a38e27e0ceef09c112d625a875a9f7f14c41de4fbd9eae117a7ddc67f09d13ee61f9841a9f6f18ec1a683169f6b))) (q (ReplayFast.packedGroup 6 0x6240ae818086bb0d7431250d790a6188c3f642c9873634fc28484f70c360b2286ac39b073e1032164d0d50592066400884f71d16020c08050d58a12008c1738199198533961cf839d019210725b6c39b073a13fc27b84a907ce0fa4043856e96bf2d7c5b681ef03ea3392869c39b073e10426aac39b073e10fc205876e9a6720a421c8b331031338610781c4975305b45bbc4c70ca52d7e5d48d5503ce34ca597c84f0fda1ba442943a596be2cbc1d28ce103e22dda868c351219f134c866c47702e9423e0dc8cef04b6429a70dc4ad07360e742b58e1aa053136c22a839d161718ac5854d4587360e7c8144d3f894e423a680c63d09b62e361cf845502ba1322599c39b073a021425683e8965f2d7c5c68d0103ce34fa585c127092d2c2613185ae95fb3a4c7fa4afb817a0fe420e4af988ce0efa578ceef1ef92bae26c84d715d62bc44ed8431138d2bc621a844713852bae26c84d711322254216889095932ccc564824d04b62cba564caf104aa2bea2e1c43d144d16f62e185bd0a192b1e0e8831a8b1f163c286422d809a35120d5c1ab04592aee5628af703ce2c1a55ccab90bf62c2c57e81e715912ae655d8aeb15f207bc55c4abb96122aec0f48ac69613079c0fa8b08a19706d411a850500492cce5998b2b04a22bda761cec31c2143260ab8acda1922b5456c824d159943268648af104a62bda864c24f04b22caa863c529042e00ec0e250bb841642ea862c6950d71430627d85ae8d9708f436550b3846208bc86090b303c1430e2a28af2964f15240f04af38bea3a5a560cb2715e607c456050c189fe077c01250bf868621d285ec34d125d2c0e5938b0303ca2bca85dc5452173014c0f04b018af606b255fd0b916022afc0f38af0a17342e40f281eb157142e655d81f115d542de2bc8594965b00e404547cb8f962cb457581f316112cb60f681e515f11f2e5788b2d03d22c02311c6230f9542d682f80a2a167006428650b18d3e028a857c351130524161a28904a15b012c77c50a58d6a1b5415b509b812606b284bc3dd0ab5424e2be81ac9e6f013477c4f21809a073277cc53d03993ba6026853b039939fe0e6855b0e261b126e3c881084e21fa598cb31164e07cc5794b8983e607d45c44dbd80660e5473180a49b4300ac70446cb81221b2a6b3c0311c111b2e2be82b70d9606b26a3c04d1a8d359615b8e89014d351e29d8d45856e39fc0e64d438e021a5a67fc091035931be67f8c6f05ea341a67fc2eb05d23162675c19902e1336e25581a509c9336641188210049069e25581a702a1304e16481a3071517062e08a5d085a2a0a52bc43f14ad3016214842f14b5295e219844514ad1706213843914c916862e083cd08350ece1f985a10766102a083c19b12050256083809500492dce253807d0232053a5b8cc0319fa09746d14b61807a149c1f283bc8fb3161429782650b5d1f1e2aa855313111ee613290908c4b19dc850862509b61ee479b839f1df2121c31e84c90736141427b84810cee19b4790846b19fe17b415e85ae8c4b18f433b87b91e6e3be427b866d0b5a425c3dc8f371df2008c31288f705ca301433b8d6b1b8a0cac6e647b9980a19dc31e866d036e06c40da87b917aa171c3e347b9836a06c413482371df218a433b82cf05aa426c3dc47c78f8e1f643ed8c051df218a433b909b02ae15545b0487787aa15b23e3c1b7180a19dc6e688f70f8e19dc1a6878f05863ba23dccc0516c206dc31e867711ee2dc45b987b910ee424c3c64b73836206cc0db81f303da336a5b8cc05036a06dc0d88b7316e242946844b73836e30140ab8c1316e60af46c74c13836e301433b8dcc96e706d40db832b057a355a5b8cb61036606dc0f48b731a8a350c0a08c1296c306d40db8dbd1b8e0cac6b34b5f96c207cc0f681f716bd2d865b081f503d22dc2631cc6319d6369a5b0ccd916c133ae6828259181d318e6318d29049e30aa631c24d04a62f92604cc091a42308c1278da09813318c604824d17bd318e12c82531a01304e17a8c62972716a43294b73972607d40f48b729727351c0f38b9297ab2f546098d6504b22faa609c2410486304a5eacceb1a12091c5ea50aba15633e45fe82591b0142ae855824704822f92855d09d1a5142a65e78259192933be8548cef17de09145ec4cef849633ba854cc251a46090c6bd50a7a14e091c12c8cf4a14f2fdc1208be0a14b342c1958ceaa14717ac74b5097836a162c84b8234a14318f43294d85865a361284fc84b102e10bc4195097803e3d0a602cef9090e120433b863d0cda136c7908c05036a3cdc1cf839b099211ac13d8cff8cee059c1c84c058cee23dc6028ef909023c8484b8f3719fe06c415e8268a12f0e6c847c11708d533fe16f87c6980b3be433b863d0cda08dc329908f180a425c6c086770c7a19b4329857f036a08d400f8f36980b0ca41968cff049a0964602827b17e133fe5ed8cf104a609ec67f509d9856090c6c043a7834e0e9a84dcf230add42665e282411785425e11b832f183e092c1218de7211e3472677c25d19dd423e2bf852f211e0722608c23d182133660f78cd8a12b083c0e05093869a3732198c15b1fea0d3419850918a5e070a847c00f00223d0a198c6e30dc20cc2846c49f09c13ba60c583909c1b15ac76b4353807e010c2354317823e188424f8353062e) (q (ReplayFast.packedGroup 6 0x14042b741fb8cee460467581fb063240ec1bf836b0d02063c0cc918b1436304c86b8d1300f235a487c4d13822a0ff471b812522123ca2609c36b031e15542ba8ddc86330b0c81d41fba0760dfc1508ceb022a043c086918106d61a040c786770332049c80081cb05860c6471b8063057a0704609855503f61b1c3a386310c2a2aac4ef83510376344a609c9a31336126c2678fe88633043c09390010332410418c848102aa014c6098b2ca083043c093900103320b9c28481db230d40ee8c4868106d6063c67590410cee40e48c1914700f206646b4903aa31725bc08f918aa3070b24038874d003a40ea87cc10d230643e424d84cf08c21c1c2af8eed0e82401c7e689a2a3130664675836b0d02063c33b904102da05848c48e370202451a8c5c9a30dd225ba8c4d039024a40ee086918321f2126c81d5187836e46166b48edaa307185487c5181833243a28bfc49b1fd541060cc9040a2fb40e481f8aaa9f1f3e3c08781d120030c7418a862705cd3e3e09390011f1d45ee0428100859f0c941678392a2f3154c8b749b7808626da8bbc55522dd08a61dd83b91cf200f42938228a2eb15648b75173899e0e8c2ac86151f7945c60d08683072545be30f863b06a21d4a8b6c4f322d713ec2b75169807e3a2a172c15f05c9459e3748a12a2cb00fc7fd410982120b9a8b1c62d0c4e38828b0c4431109141e27c85070b5d19063208234a2bf03dc057906ca2bb1834317515b87961062830c4f520c145662c28234a2af06c40da8268a2ab0ba468c4a1b86a20d3450d51539ca605ba8a8cd9305d636324c3c555130d453e0ed831ea29b4204794514b85aa0e4a8a4c2bd2081451e21d914688fb11f426451478886231a8a2ce610dbd450e24d84a114d545061e583ee9ff714bc0e440bd817a3fea89fc5331d1544a67329128a27b36046b0824d19f144ee2ac84cf07463ef289cc0d50049449e3109126a26b06740b8513384723252893c49f0c6541261a88fcca0830d541c54f1d8882109c46d4ec585960e42699c5c50c7a19a441ac5990ca5063e7628835100e292c404818f017244d20c7c439088228a40c788ba906b048c7668f1d2092188474c810d022e449c08b810d030e048c72083fd0882109c8208d33018e20d405c50499d9a285c3f787f10872110450388ab0172063a7cec427147d3b167ce8a4b22663e745258ec52092045c89b9135888222ea824cf9d148a18547ce8a4b093e133427087190e36157c38a904908be04341d086310aa244d289bc197205e3daa89ac3eb010201e440388091cd53b164fe9133095a3b143098f0b0c2a2912762c621093e13347625133887228a2898c52d209944be3108632a25339e42374fe986a2187c31d86151fd2134a820c8e5208240fa891c43911913e760cc9123064223dc793912912a225647ce894ea25306641908f2711ee44a45598aa9225b187c1a8863b2257134c3ac87151e4944a62669129021a33aa894c49f09c21c642af8f8d1da62ab2891d12312a22484266849f0c42138438d87151c5218cc4a791258c263d32891d1252245449e81f8aa8a24b133424f84e10e2e394439e835d1ff2287a891cc55142d448608b9111223f226c0a7511d866e3d9288dc61521e53e260ad83431f123d8a88cc71f0552055a82cc2b10556055a7b1c15b06863d8a08dc1130236009275fc3451d7e43726e4cd0320b235726c1c6210c3e28026b4c16102d90cb66b48d831b920cb46f34d69a23235ec1948d68a2330cbc1958dbea22f0e7422a84969f57129c0888faa9f7b126c7de51159d2e148c8605113850209f4338470f95561c3c50951119a7e129c7df8f0a9f5b120c7d6510fa1ba2aaa886c0c103b643f2709c481092a18ac7094c0d981a11745de500189024002885c12500c13e4606083cb1f21442627c8501209a44227b5c4ad010a3dac80251098ade41ca883c2cd01fd441684881c30a66193a881c9891346187c4b25101836e06cc18d50ff898e05b2636cd9f1b4a11746364b7b88fe2dea87ec3cb00c1248e1a18922a1f70fbc1f48527078143e608b883b107a3b6a7cac4ad029e054404483269e4b126c79248dd888610fc21488dc8e1f437431d833705be1d5c37083328c6f113c267870e80df126c30a903d0c6604343a0814f0abe124c7ca406d80da000403746318c6211c431b50f78b92402287aceed21b943ce267849b0aa60e8c7decfbd0c6d3d463108f511fe92dce69f8f0b16e63efa878c62112c943be093808306460552876c3630c56049c1918f8e8f2b1e4c3ca8024a1d7049403c814ea1d3045c0b849658942133c1d1861512c93c0e76c84811e0532b62798caca1cf0ce4155836ea1cb0ce41b7417d89ca11fc241841d098a05f2491c341068a248a871c16d0b4a3e0a840c2c521012ae655c8abea1c3065c7724d4783da351a628c49f18a10cc616f83308ddb056c376502b8cfe40aa05cc18901712c262c28b08a1bf08f467f45c194ae1702602c4331809428e29286c0a0b308e482c4af98a622be284ac53f21453fbe01d9094837b04bc7f741a9835206f233ec19b09d10e9e25583a6832b065433e40bf831202fa86ec63b068a161a0d3c321024e069a86dcecf02ed4226210841f079e422274cc15d030e05aa20cc4531d3102662648099083143660cf890287a701541f083d28303) (ReplayFast.packedGroup 6 0x1662267c49b099e117a4cdc99b12c601bc0fd85c31532047c3098f4d0c2a20f441d8f63056a16645544a998c263d34828499b92c6170c3098f4d153218544cd4a998b86184c7a6896300de07ec1578d2d1ec23e2405780b10aaa2a645558e3e9a5b18542e14c858c7a463a4cdd0ed13352aae2e385d11541258e0fd91ab12c607ec5558b2f8c2a468a4b1d11d03f522a60448e0c8b87468c0fd45938c5a3e8a0fdc1fb12c6164c52191090b8612b40fd806f024e18ac454459383f6170c2568b2f0936164c7a889fa8b27258c876862b03f6170c2568b2f00de25f46428d2d01b611b419d82a51fae1934339818f05b6164c6d14c85990a34b687c8443031d321606d846d067606ec1528c8505b636924b1c1fb0b8612b45978a4f1fd2258a597c6130c2a3c2c52149638c76161c3ac87150c3e18cc23989628b8707ec2e1806e9153114c7cc842b147905ee44d815280df05ec03788e30c2a07ec8d188b880df01bc0bd81fb117212b48d4406f82f607ec45c88c700de22148d5917311c51b8e29683b880df01bc0bd88c703f622e41fe86e311c643b487888a88dc7231c25084a7022e3c2c8888613113625944548621068e047c371863292cb049c191815282f705ec037470d832e045c7b542fd895a065c08b8eb921d60cc20bdc2fd010a12b40cb81fb07fa2cbc7b58117022a05ec1938f5b092643ea0bdc1fb05fa065c5978f6b021a25940428d2d0936185481e8477099e118438686f70e0e39440ad8343066e05ec1b780af232d34b6315812705fa07ec0cb8b2f1ed6045c2568115021e136c41d816d1ad21304609ce9d092d2cbe17e8085095a065c1fe902f235a46bc086811504522cbc24d903d0c3a18845088efb0852285a597c197107a20ec8a643319a7e0e6c8d942fda35e045c8a1810d12ca0bf41988b2f0c2a40f43108a05227625ba597d14314d6284c4cd8621068e047c2ac86350dc71cfc3578e1c86630bf44b291af022e450c08681fb0662133c30a84610e1a157c37b87410c621f1c59790f90dc52cbe4cf913b14e51b8e30a8de322763aec19b89c705460dba198c2fd12ca46bc08b8a6b066243e469643318c562cba17ec96507fa46bc08b81150776450c0868197010643b417e903d0c42304c3399167199d0bf650982fd13be0b448af42fd867a047c1a38e1d05be0cc437186af0dba1bc417e823906dd378e4c4911b1fe2267a597ca6b13be266c0dd855905462cbc37987150c62184c6428d2d88762aa2642c63d0ce619a48828d050bda193a609ca052236285a4b2c19703f6259460981171486133c24d810d0c2a11842af8741010a18f41fe903f0c6218842a889fb205e25f42aa8a4b0ce60fac8268e3d0b3e193a609c085095a2014401819721d6053c08e812702d227ec71c8621069a3ae470e8a430d5e46924b2c1fb144e0ff44b2810d022e045452183bb207e133c30a83a3223618847de8a4b13f61564339897d0646378a4b2c197144e46b452184cf0c2a0e8c4b28fbd0c4215644fd8cb512f92cbe1a190e484530f1c87d406fa36201bc1144743824e02241918e3a8e1f0a8c4424229a23a23ba037c1fb032e46b4114806f0c3e0d2c3a18b2f021a40fc554903f221e056c19b875d0e1e1bdc817836f0562266a597c687010a12b40cb817321d63dac89b9005029e304c1b4811d0242321459782e11b9a05a41778e391a5a085402190728e870214256819707fa2ccc3a1810d022a40fc87d883b1ee11d0e0cb8f6b0ad61d0a037c3fd03f646b455584cf10a2214c1148085095a065c0379039226e045487d8f7187963ca2114d1ad032e08a430f8f7114d63c947bcd0f50e7d3dc60cb91ad0452187c8a189651ee245e45544f719ee230d45094f71a2de15442ac899b01060b5c1918f78996b0c8c7b8422987fa2aac53b861507462594879910320722acc19182d7045232d28d9ce3921c146c60fd88b9149e07ec8d68a430c3e46bc086903ea35f065c0b851ad832e43a2881c3d5099e0e8c88185591f7946ae25391a99e16469e30991a2a34b1cfc79251a382b60d0c19b8fdd08e625a27eec34302b60cdc71289691fba1bca8d0c553056a3e228ccc0b12331467e2509178a33b1a2c34e519b8cea13a27b0c15b06863d840bb458d8aaa18c21fdc58d07f53f7638a8fdca333187c39a5197854203da74ec39d1d394656155833d06ed435e7c290d6a32714b429183e6a3231a6c348518f8c560d8c338501f8c560d8c80f518d8c5619a28c5c2391a5115b6291856ca3130ac42aa8f88a30f047c4b451838356012c35e517d8d2a01a28b3c3a10746322c50240c3818600928adc4c502dd451e30c8f16a22f18642d58654906b18f433988351df5442662a89fa8b3318f477d86730b32193a87cc63d0ce6418a061c12b03ae01cc06183cf00c1435e32986510c2e3882820c161099140ee04383ee9fd30d0c1a88a4e9d7715641a18a269c6f04ac8ad4d199bb20bd468c4c6f98de34446db82ef18f107ee1d381fa9bbb13dc27f856e9a2713fc284862f222d286e05d8eda8eab058426081272202445c3aa8eda83f733ac08b81fb06ba043481c8a1b22fa18ec2c387590dca40fc7fa8a129827214461a87ea83f707ec0cc83211d7507ee33b81fb06420c941b58681031e462c2aa8ceb021a045c8be916f08e6126c8b3431989f2)))) (q (q (ReplayFast.packedGroup 6 0x26cc7bc870c87ff047451689630c3e047451084d500fa444451286151e4a1d042af84cf07fe056c31d863692c704745108999023a109c8838a2285af0474198811d05ae020c0428963064e32ec339899892c7047416b80851fe2266216bc11d05ae28844b18cb316b227d43108cc71c5228c2663c7f90ff638341628f50996704744b18a35095a1fe44bb8f6d021a2ba417e8a3095d3127c26586151eae16324b1cae9205e258a5acd02f13312bee193811702990b5e16b8af9823a26ce21f87c49333266451445bb887e3e7216bc11d15d20b5c7f889630fee1fd44f985bb198628922ddc6730c7a129c2dd89b295d319cc7f88f3e949f293c7f48fcc955315547bb41758c3a11dc310817513ea0cfc33885d1084e27da501c63d0ce63baa4d1c3d50d0e40f24cec63b0c3e44aa4ccc445087e28824cac6e1066925a631e8ff1231e28a42e8888f885a28fa41ec52d07811f160c78a348f8719cc31e8f7a8d5b0474525897d0662168c79c868f082639742368e8303762f5c68b824b19d9193e86c87c28b2f091464d433180de28ca061cafb01850476198864f023a165c2a984a10d59165e66d806f109621245468e37165e2aa2198c11d088a165c327811d0f8a020c25087c7060e0cc40ad83432346185450a832316b20cdc1ee888e8663129c08b8d3f21de40341da87ef06611f1e8d186130c2a3d3454347c5887204723e1c16d098a3d1a3dfc04115f11cde3438cc48c9f3f5c2cb45bf88d63efc78b45978b7e165c08e84a107aa193c66d899f0f8e1ab60ad834312d1193e22284390f861f144c88e37165e26722dfc5970b7e04741ea864f1f761efc3e0896f00de188c4c789a31c6e25aa327c5bf1ede16fc08e859706863eec0b983690c9e1ab465983dd02722d6a2dfc597023a16fc0938fbb0d5a44744d146ad9f760d0c327855109420f5421684390d5a187c709837505421cdc2d185ff0b62197c3ac87150c66184c32a84c31e711cde41e8f8d09962632356c9991ed22652327c4a10c9e45bc4d1464f8942405c216864f1ed22662327c4a1202e10e44ca45bf823a136c31e86730c563dec33485bf0c9e334409386ad19751ca6037898e8d5b2ba41ee83d716ba333c0a583d3092d193e1ea864e8b2f04741ea85970aea1cdc08e855919a2336c343459794061cdc08e817306d20d0c2ea85590942333466385ef0bea17ec6658cc90b2e3f7465245978af2156425090170d5a0a8c21684390b6e1ca42cb4a038e6e04742ac84a10686280c7c48fdd9f760a841518fdd22de27aa501c55909423fdc356c6ad14060dd27fbc4a10ab2049c1ea82a105463fda4b4c337111f38944b4888f0de5405e30f87530c6a12bc80b4ff7907a3f748b78b2f13c93f760b890e30b4a43d23a9c61f0ea53e4601f81c0996f05b40b885ad098a045432a8af90821193e339863d0c9d1cde08e855907aa1cdc2ba8cb71f220c9a7d5c15902d91cde31e867319a2193e75b85730b3e149432747298e521cda7c8c34306c6331a08eccdb02393de616b917a9ee32d7464a81e7192d3dbe3398f3e9ea302147d58eb91ee20092706c0851c19384e24f8e129de33bc47084e138de21bd47768f0d1ef1383e0db81b3063d38360928f909987126c30a8f5092c73bec24a903b12c51a3e0b685ad1ffd0476347811d19861a1c19b8cc499870d0c0ad80851ede02bc7064a6d8c36330a08ec34302b629b419b8969023a3d6c818832694db0d0c1b183371979280e37a84b1202925ae31e86731e72168c4b584c5082614c47fb81688d1f1a3c8d591a3223a1854538483d894e045c5b9881582d2131479c468f8d1e280c40b8815223238dc62a9143107a2812501c49f107a31547ee86130c2a3d34501483d94da0d0c1b190ed0aea3f7466386130c2a3d3441e4a6d9fba184c30a8f4d14d91a3e06d85d5059a3fc470786730b8e3bec65d8ca919aa384c193814103c62d74036868f0d2a3a1436c90ad056e325c14481ff2266327a88cc06f14b5443e2b58686a21b086c1f7510983d642b2882cfa31e71385e15885551c2d40c604382c502012a660988a9893371c8437b899a9c1b05dc72886f113350c1e24f8347206238341768306a20704c488650f584e643ce01f913ea1e3185c78550e18ce618f44b5507b850619c2839c5270add41660939120a0a3137c037405980b20782826c52d0a5611a281dc491090215ac81d503d8aea334480ec5530ab225fa54dd01d088a10b454d501d94da10cc5304fd781063f5a385c70b203a117a4bdc97b0b1a2912805c2cd02013f5e16b81009f4713140b64ea7a0f603da02dc05b1d4d3de682585869ee302ec07b4f479e8e103238fc71f223241644434045876a226c1a980449ec33b3c0ba4f0b9dfa463a760c5590c613aee1d48d3e9c6f438425381171a7e05840af83b5004a3d548054e1d8d163be270bcf8b0c611b9e1d48ed51f921b9a6f1c2b50162436a373ceb91c6e046a183c621023e0c1c3738f0d1d92378a706d12f0e7e1d247288f0d1bc7385c25884e09b4b086c2ba4d2d8b1a0ac43a5cec10e952a66315914e94d717448c7488f88ee223a4cdc3431c49261e157837492c70c9c7ad483d8aa6261a037c06f107712ac0cd84e48b87187c7bc863283f719d433e406f8b86184c7a6899b1a5a29ac4b1806f03f64684554883d1076) (q (ReplayFast.packedGroup 6 0x115c726488d911a27ec26787490c7a463c2e8899b1c22049c31583631c1e19ac26d816f098213140b0815f081a27dc54d84ad075a304a4fdc7491fe2133a04fc3f7013d27de7a6864d081d27ce2d682709367115481049ab848e35824b1d0ed0d8d1d2644681971356258c3a489b3134627ca3a4c9631356065c446874913672cbc47447499356258c2d189b31c221c642af84cb093e1854230845f021a0e843a449f388962ab24d9c4351f422a7a4d5d1ab1119268e4cd8e109333184c82249638e1622324afc34b06e122364468e110332065c4af85a3111e3aec4b1495f8826103c1f989a312be0ea44588995886a288a4afc95f116d223e4478983916225ee2258a2892bf10d451d488d92f618f444683d5032e133c0cc8a0312be184c32a85ad08da43b480e857521220b6c604495f83321c6c446897b14061c544af84cf21da25ee446871b0e2a1c642af87171dda133c0cc849f09be26644ae861508be41147608983021a0e840b7815f078a168c2d48687132a398430d862712f5268e223842d116926660cc87171dda2664446871b0e2a133c7a684a71a7e045c1da861307363b044c189691cd52666824880e932b18c46f283db028e2eaa4c1d049130525ee0938323158d25ae27b85090c3525a603b896492bf4074318488f888e111445d488d832e1c6c38a87190abe1c5c77684cf033222344478ff112be18544b1c8b7089629124afc49f21da25ec822810d21da127c0b784c502c225ec22f83a1082216a42cd85ad046a11b416d81c320ad223e0cc84cf0e2e3bb4446871b0e2a1c642af849f111e2574265861508c2117c1d0810d0e86257c2d1841292bf41245299007130525768248a489213115c30d488fa09228b2446cf4d1a7e185c298839b07521fd48248a2d0c7a3c2a40ac0791c751fee1f9841e8ff316b432a47c38c2a44ba267cc55032e133a3ddc4cb1da51d1e209840f08ce3fb236ecfff02dd133e24f87bb0e8e1b74267810d022e38d445346dd8dba1f0c086811708961f3624f8e3514291f0e3a387bb099f469c26747478f761b743a388ab111a465437a8f0d1c2211144538ebb11451d1e3dd86dd0f86112c3a347c38dba1eec09d813d089626ac19e8b9501d630523a3c74713560cf41bb86f51e1a384450a84471daa281a3ddc1990dba27f422588a08e930f140b7445f8996117a3a3c2b5055226aa386c1d322151b7636e8f390986168c8d386548e170d2c4ae46dd98aa065c0cc86dd0c3a3bec6c146dd8332228436e8a0314011b7639a8435015e3f144fb46c785520abc0ab46ad8b4e3ffa31bc4a507cd156626c895e89ab0fcc87b41f987e607e2067c0cf2271133e2d6844f9f0605ba1e2c4c508210cc6248806085ff0fcc80442d79e4617f20fcc3a90819072e62a89f481ff194c328859f0c35030e8ad840c810b03fc08e80c3010a01f403880830396336c0fc814112fa15641ea83c50d5a11b40e085d5037615d468a41f999b6200c4028f58839743a407f807100fa0214061811d039607e41ea807d09a907e61ea85a31e72351420983f7077e13e476d41cba1d203fc03e80850186047440a83d509a903fe66d811d0662133c52180ff198627ea07fc0ff023a0cc465a8cdb1006201408a810f05ad03fe08e80c319b60cc42678a430c2a113c042900b1496154c1ea897d01fe16344fd873f0e821d1c0938eed0dba1b1c1e28a4f08da0cec31581bb054e0bfc0fc82dd03960d8c18f44cf8186047466d83311006201471b43318662402c042811d088a03e405784ce86630cc465a900b010a0f5487784a70186047431b4331a01602141ea80c3023a0cc4193814d15f618de08a84d59fc60f36222888e878b05b42638cb68787130c8c74331823a021480583d519b6268c222896881ff02142a98621023e12840618cdb023a13543e683c3078a28f41f98fb9083a0a1c07f42d7858a3a9a05dc9950ead021666d811d05ae18dc04289fb1986290a042c637079a2ccc042833105ae047408080f90e16043408a90310175133e83689fc8177021419384cf1eb602ec7d6470b895a02148028f6d16f6443231bc3cd19b6047438588030c6d1c2e1e68085095a049c0a7810d205e0cc416b811d099e18de04284ad024e053c59980f92206286a267c7ff0f762ba440343cd85ae047451283cd198627ca1e6c11d066228a416b8a250186336c51383cd022a3f8c1ffc43314450f3630a8cdb144e132c24f8cb502d225d4262858d0e161d22198c331010a402a198c11d0186336c51382d7144a132c24f896b145a187c30a8feb021a205216bc0c31d76030c08e87f70fea38da061c11d01860b5c4d28a3285af030c0374229879a125a061c11d05ae030c1ff89f5121228c2061c4df045204741ff87fb0ff20cc451c84cf12ee43bc65a847f022a043c21680c3145d133e24f9174866311142168a350f8628ba16bc49f023a0b5c1ff89f50c422bf419843ff89be10e411443319e923d3216bc4a709be08a41ea90588453047419882d7023a0ffc26782290c6e27d46618a308c6f133c1148af9010a3f5c25683271eda055424990fb00820fa2114c4cf095a021424f811d024e053c0868229147228c430f90348453133c04284ad024e053c086811d022a08a431b861f207e109c51d4637884e2902267c11d099e1fe417e44cf823a) (ReplayFast.packedGroup 6 0x125a334c51b04ba359a1c5c63d02ba13740c68f330cea11ec24084830cd20264720435b86b63b120d0c35b03160e2a0c1c86d0dda22dc0c18321034223441c687768307060c471486d914e21b43768739116d0e4e15e8392914f229c62a88e68eef10fc47246ed83061ddc37688e88eef239c3bb88a70306238c183889710d91dde3bb88e51a863fc447447778eee350c47447778c7a236c19f817d03061ddc47148db91b61c8437b8e2491b7236c0c188e309c2127c47348db8306238c26688da9a1f11c480a4967868a0dc20c1c8e70306236e0d088d0830705fc828886c82ff063479e4095832212ac0c1809502fd231619b8966912f0d9c7d7488385060a643014749893e3f0486e44758de211d438e8eed08e23b8a376c8e30dda1d24472477595e213823a4c1a111a2133478e8439118a3e34718886c8ddb238c0d0843f11a106863ba88e911b6225c0d088e50dda22dc1558ebf11cd1bb647381a111ca1dd447483a711c6236c24f8199112e0cec376873910d91bb631d916f0dda15542a988a7118a40bc44141a18eea441468788b70316068443688e30e92239a687c77511d2236c44b8339068a18ec68788e69a8744744734d0f8c3e25825c9cdfb1a5209146c048db8b5a2e4c46d88e72056238c3ba88e90e9221b40c58d0e91b71a3c46d819b11c5236e47285ad11b52e4e7ff816c91b710cc20783f311b51dd63ba81fb11c51dd63ba85c711ca1dde2e88d548eeb18f43bb8775172622dc8c788a71a8619d447188e71ac20c1c4364d618c7a350c33a88e30ce623940ae83671a82035c6aac43311b5350e31e918f114e19b4473836718aa21b25c9c63d0cee2e4c2cd8652972718f433b8b931e863caa6a0d01b0ce1343e88e88b69a073b3c7d94cef913616fa344c6890cb5163e22a8457097a12fc2c742f99962314c17c8cb899db149c1df4ccb8af6426a649c40107b20e52640c2370b5d31d62ec841708990c4e241831300b931c617782f31925017e2a2805d80be078402e849698bf17dc74b422d8a7a07941164c5b84ca431a62bcc57199631c417b82e918e9315e62b8c5b1a4e0bcc6844c5b85d60be46864c5798ae316c1768c5e98e3332c63882f11901332e17d82f505de370a664ccef214e097c1248bd0998f176c85b4cb78bb242da659c04f1f5e036263dc141028e05aa5cac02d172a01a2368c0931d5202d435486ce8d8b1b143688c79839a00140d64c778a4e15ca327c4ad1d3a009403c83e886bf0d7c0b68171098a0104206435f9cae193a0a8c35f0c4905360a8901302992dce25382fd032e2bec5b94c6186c23eba62cc1e703e23502609cc1318b231841758d0e98b30bd41748c76982734a464182ef1b8930265d183db1bdd2eae1e483ec8bbf177c2f28e06972b43140d44b8d9d063a2c29483ec96f7064c48141559a860e5204ac15502a2013c01c809496e317842ee8dae96b3129c08c911e95fb18241714afb832e38da57cc049005203740344ae98a2606ac37dc3950df61afa523ca47051e09a2523c03f1d1a0a3c137470b948e1c2a563cdb922aa3762553c4dd17192a9608a8cea953f06641908f26953b00ec0e34a9b8b2a38ac3984a4f83e6359a524ccfb1a2a07b466e4a47948e2924126824f184929265238c0b04b22dc2523c25b04ba0944601470b948e1c2c5e9825f16e11c2e12a870a948f340c5f082531a45290e0ae818902d905f63158670818f031c0be4a4186423d6a51dc1a11db1060e09181910305280e1ed839493ff09947fd47bb98f231ec17b8c588e8b056c1a181768b1b05d42c68199088e38443a2458d83321c5c728816502ea3fe44ff858d0ba232122c6c1750f8a29520b2c0db02ea059421a8a030b19059621a8175033228ec0ad8aa70c7605942658a9d088e1eea51dc351068629524fcc6751e0505f60c9817c88bf126422f49f7895a43aa4cdc5ef214526660d990b292bb420c79447e3893640da3e3c44b1aa919be7f9866e8f8b056c7768e510c7643423ddcebb14cd1d165238ebb1455197e2d384108cbb17d420944b39ca23bb432e865f0966433223ac34b0de21bd43a28eed1e1a412c23a470b84ae2f622ccd05522ca19522c6caa5089623821ffc48508390bfe719828705fd0f361ff83cd14510ffe22283fe899f12644cc4175893e133c385863d02ea065c2c68ff113ee1f1c8c785d1089610cc467458d893e16344fb8307114a112c3e3458d860e127c4cd84e1099a1f8c3f291a30c2616620e5c49f0f7505d638584cf033205d40e5863d231e3fc42e885ba8397072c26f8a311c22185438d871521da3fc44bb858d0f89072e093863d1e9a129c30c8617205218ac1b18e0f1e1505d60cc84cf0e1618f424f81cb099a138438b8e5112ba27e40ad81751c5125760cc84cf0e16127c0e584cd09c21c5c728871b0e2a18f47a6861302b605d4319470b899e127c4ae870b13ee286e8d186130c2a3d3454549f7899a266c270470b8e1625762678199093e065c50d89f7099a138438b871b1dda1c544ae86151475286e24f8f4d0c26286c26684e10e361c5451dc6330c3e110445f4a1b893e28e430f8f9f2091151e2a3862e93f712b481449f99ff227e24fbca391f6e28c2446c34706e9133e26787490c7a223408a810f027a059c09f9029024e18ac88084db06c63af418e82e703b6))) (q (q (ReplayFast.packedGroup 6 0x1f023f0c63503c24354213843310511f063ca8d010fe518d63e080c50cf2078431a911d1fe243542138a168f8318d433c8193018a11541ce84ad020e386c59988db0f821dec42982af1d7d18d60c980c50c6a12b40838e1b16661fb43e0877b055e18dc4bf87aa8c6f13740918faf06ce344a31ac679032603140f08635084e43543f246358c42127c1cd801100460e7400f801921aa1f2437986f50e2a3c3431a8e11084e154431b8cd88f930d04712478587360e7c3f290690f9119e633c884f0edf078421390d5105519e60c98edf16da1e140f0843710ad10c63d5806f104d064e0c9883b03c210c440b8433103110c60f0842d1076427c0c9c1930cf23ea46a281e1084a10c43b7479da23a1eda33cc193018a207426f86790f3a01bc6a288128cf320740c68fe70fc20d04406867906ce3332406d11d103d064e0f08193102e109c86a88128ffb34043c5419383c210b40c947f79b02369c11f8dfa8327064c271d0d5104d064e21281e0818b0314271876c818b1fdc40280c503261e640d2880c818b20343fb88050ffa135c09184ab018a344a3fec1a50f311fde4068a4311561e62271c4e303c210dc40444e3901a0784008801909c620443fb91990f3223440c6816c8fef10d4402465f87360e7c32f44e38fce201433c81e109c610c43fb47e7886a07823e7d08f19911dde563877705e1116e0ad83030c46116a3dec435086623223d1c177086e1d9a3b9ce7b160118e6158836e88b7214c4238ef50fe50b3e0ad8ef483c307843fe82cf1072447441b42cf859e07ec41942cf83c21ff41cd8d3f105e132c41b82cf1072136c680863d0f4626cc08e815906861dcc77a871d130e1f9c87687bc859f0e6c69f882f09960b3c7c687a2859f20dc30f839b1a7e20bc7d78aa7067e18e489541e183c23b8c41741e1804614241738837002213fc27b801908b618544b582cf0fce0b7c6dc83250f7a07847458d491a1a07940dd8d91057a1f3a167c0230a120b9c19088f71072116c4b588370c2a3b3416787a30d063edc41942cf8022195c5638ffb1d1a06641674a9d842e2a722cbc597190d3b8e1cd8d3e9db312fc25c84968b73074416d45b78b6e13bc2dc46ab8af21aaa769c26119c13b3e2bd90de899f04342674ec581be2cfa760c63b0b0e3bbc84645b38b66335275ec49b1efa3d3c3e149f9a0ee3a2a0c9c19313f11d4e2a987529d5f19d42714ead87de0fac1d68e9c9cff035c7e24e6386ce060272bc6150c421f8a51dc321201d12ce2598ee68d0b12ac3428a3a9cab1f147c34d5582463552436d0dd0eb21c54436489386a6414a448d023112610e44484e1f8d5e387a726ccab1e8a32c26a6c1a31ea534f66a681f31a7939068488e870cad38ee1a08ef69c6f18f484549c1938210b47c049c1938e109c4e04e35809a395405986a90d851c8e2bf85ed0b5d1bbe29c855b19b61c8a355c5d90a7a105c05a85b50dde1aaa718c7110b6938ae25384688b2316445e24e0d846e1622659c283196532660f4853b009a39fa103c2071e5d2f1664c8bc9178a09245e64c87990e32441248c8e9c17135c26d8686993b0a147954597993a096c2cb4c9d993a09046604e078bee3aba670c03b19c137ce01e89b0940700a42018a02993737cc6438259193537ce1238243191d3796106909099b73a140d54c99993232741238cc09933097c1258c9a943b100c4604a1b943a286a50fc52f1c1644a250eca1d04a608f464d4a1d979208ec5e24a1b99322f1c1238ca2942f285c50d8946834b069404240c58326031250bc17f15223ebc19f818702ba3b9419b8ef3151512ce1a584b2942b44441dd4a0f8d02418a062c0c51fc904760cb811c940f045c253815293fb0d0c7678ff88e93132c3a44967830e05747724921830e048c06b8e408cdf3c7c33748ab82ea021205cc18901711fc619b83768fdf048c6aa82831f5d05de0bb89210fde1fc439ece990246355408a810f13691c1e778833712cd05de383817713fa28740fd911d143d1c1e3838a1682ef05dc39c892082ef1cf41d38a17141e3aec5038177088e22aa507ca150e7224841d38a171c221c5c3e2835d143d1f366ac837f1b011cf6507873d09be0dac0c78a1c8e7b01bc50e417783321fbc3f880b902ee248205cc15d017205a20bbccdb02ee285a383c7cd143905de50e8175010a1fbc3f88aa502ee0bf657d82fd222105de50e8175010a056c3f787f1142a132c39e8a1f0c4a0cfc0b8810d0e9a072c3838e5102ee02bc07c47cd82ea05c408681170f9936de2d68fce9b073e8c208409582460252501c513140531e629e857d18f1196e74286c91caa13bc32d4d61843615c26aac1871c812f760168bdc9a8705d40374d198752102a0c2c36701ae19c426184c70846124c0c240d3824a034a683ce5d0b0a3ab411a4ce980622cb62bd809101562c2e73d81ac92ff047c7b141bd82ba06f2474c05316591c7e16f8920854f0aa43bf42a58e3e11b4152897f055a21ea152c2a5054e22ea473c86500de22ca472cbc701ba2d5a471ce630155236e26d8b0a91a305743cc87971c7122de1258ce8914f18540c1486d8c3e3c92305c5410c1615d23ddce151be6178c6fc472d8f761cb468c477785ee341a376c2ed158d0bc668882f11b6d183e1088e7486b30d643158ebd0c1e19aa09bc149026e) (ReplayFast.packedGroup 6 0x2b74072856d014e148c2938b1f08162c6c1f4840107b22302053c455157a029c0f38aff0a8a06cc1048b0d043e0c2415e8536861317dc2f8858e814f15b455e836d15ba03940248485097a10741048b0d1626115410d80a700560c2444088850d7210b48be456d843e082415f8b0c86db2af41048b0d04fe2bfc0f3802b06d914de55e81e715fe082458680a7097e121c88986871649115655e8b1d07ba2c7455e802b03ea0c2435c869508aa2b74024806a88ab08245868b1d157a00ac0fa836d86121acc74287ec84132af4015821f046e07c418486b50daa03bc1048b2104db178415b4209957a00ac0f883090d761c4c35c869504122c7428a85e907ba156c3f3853b15ba0a5c57f4209957a03bc01581f106121ae434a84530a7e082422a81b3001e2bfc025806907aa0f646768b1a84130a8410f81b904d9029e1b68abd161a00ac0f883090d721a5434f86b31d0a087c11b84bd08a611ec71780ef0e062c7410483d507b22c6c29383b907fa103c56785f50ada029c29b8545000a073457f4209962603bc01581f106121ad436a86b90d2a087c11b87e700d22b740258aff0412151414b8af316422c7c2ec82b68e0703bc0f883dd00d90db655e802b16260db438181e3043608141848b1d15fe1ae4025869507ba1dbc567436d805617541b68b1f0a361d5458e81f506121aec3898b250be62c8429c90968eab11ec2fd8e2e8e071d543814309843e08dc1844703957a00ac10f82370e061ff4184ce090a3e1454591830916391ff625e84850d661ae474286950fda2b7420e804901ca2204443842f00d11fb6143827f164242b457f4755857e087a381cabd090a11ec0fa81e7163a2bfc2ba854520e60fa210fc21f05ee2c52287c3db0ea9087e591821f0c9a2c921b6c47b0bf238ba10fc21f0e062c52184c45708a61dfa10fcb23163e146c22b84530c3614942988b1d06122c6c01b8b1d043e2c4c0ab8e09043208143598abd19b62bfa184cb1303ea2af4174c14715c9087e5868b13162a093410f8b1d03e6055c192846d06da2c64589845905d20bdc5888b2306123a8a10fcb15049a2c94589845708a61fb457f81e502ae087c1928abd08da00ac1b68b190ffa2c8488486bf0d6a382417b850f0c362c8a3fec5ef0cce1fce41d86868fdb2c541268b130412055c0f88abd21760c2c1748b1088ab115c22a85231d8d1f9e02480e300d11c0e12d8241163d11f623d847c889b0e54381844c8fcb1a6c05246ab81c21aaa3f0c04d082e1f2679b86c30d5202d23e1c3d9080621fc2b588c08f8308ec61247a38f461f045f4824918051f0612f824b1ab11e8e6058d5d048e368a11cc239049e095c11e8cf484731e8c5f0823917ed1e8e11f825117a11e7e223844b14b91e7622984c88f17289c515817512491e1625680891dad1dde3bb8443087e231a3bbc8c10896296a376ce47142d0bc637682f1158d1bb637687768eff149430d477b8afa42b473e81ac8edf00a407580688d57013404786aa8ecf189c74f4761981a301a3aec1bb133d11d61a58474862712541894755805a2ba2386c0770e191ac628c8c928d0b093c527465f803e197a33dc23f1995018e0318bdc81a7061c069467986c62a621fdcce50189027604e83fa8cdf12ec3aa46618ce634ca32fc01d137d18de24d87c28c6b1314772431d83ba0c722d9c215227d16462c8905f0cd11646018840501c2029a284c5910a1229222c8cd3d19b914260f281e91b29138e21388de8383070c0e0845b89e6002c11a43598a363682040c4ad0102053a0f0ce0909d63c820c2c4f51d95041e1b385d101ae19bc0c286611a81031608380c503c20e9c42741e1820e1dba0c9c4ad07360e741f383e901123772083c0c505920d641cd8d3f020e05cc06281e1003e006406c819308b60e9c27180b10642066461b44e389c61e2a22dc3a703260e6c69f87a3069a116a1acc0c503c214241ac81930f164354599882d084a207a1acc509018a1a1408381e1004602c43f388530cf60d6483687ec86b30c841ac4509818a1a141cd8d3f020e05cc0f0801f0032142406c84e3086a02c434281990a0a007c21588270cbe08d43eb85a30b2230e2284c2c90189138e3bd90250305064e1cd8d3f0a1213dc30d8f0e820f064c08380c503c2138c86a8fa90f3e109c3d544e38ec21a1421a87aa8327064c083435b842a45a20c9c0c50d02062c1ad4107818a0e9c0f081070f5610cc3d741078e7203163f08679032603140f0863709c616cc05887450d621d7486e810713f6214a2d9c6370cf2064c06285b3095218d47f38f330f3918d62d984e30c6e18d433c80c5031a1ebc15a8ebf1fb21eda2d9c4e30fc218d433c80c510961eac15a8ebf0fc9138e31b87e10c6a19e40c981e10a0a13fc3bf84e30ece1eac3bd8f110312174c42986870b651d9e5b68f310ec1138e037810709c518de3f086350cf2064c06281e10c6e1e1403784e316da1d9c3118b6d1d5e1e2a3c2c78518aa05da3c2c0b10e8a3944378834300de0ad4873888d0f0918de3f086350cf2064c062863702ee1fb45b68767056a3afc3e046378fc218d40c987c90f5e212c25486368f9303140c986790c6a1f843e4843703c11f263e487ab16da1d823e4c7c90de23bb486e87fd16da1f9668088528eff1dfc5b6884a8f830044011801f0032)) (q (ReplayFast.packedGroup 6 0xd8c0bb4b1b9bf61b8c6f74b1986860d1443a4b1396260d441a18a52962b0d441a18a38962724ac1a28958962301bc5584b0f9cf6424a586c2370caa19043e74b01849e323a49fccc1127e323a57fcc151a2209746ea4af183d6339a572c23715c90c76316831c95db160c8044ae99a4a309c1218d7c95cb1c2c82b904d1ce52b761c2838319892b56118827095a32a745d14acf86f60dfc6c94ac79b26093c6884abd8c3243c2555c64d1b82176c6df4aa981622aaa54cc9b104e52a2e2ce8e210ad22eaa31ccaa91c8a18e2544cf8b225d1d2e3a586328cdf05043374a8793f642220c5c681031520ae288882a8b23023c2c8431389120c4a40ec02b103920a62038828950b099c6f246b1805a1ac2342c5150d09197e009865e808b129c0224a7f81e232ca377c1ef0ddd19be0a1866e8127024c71a4a598a2a326208ec36b023923965a688e501c63b12327ce9d07dd04462d181111a3108a626c862d045104461fb8ed5075204443274a318ce638da505cab512a623b4322c2b51319058e1ce839f02c5172e32285ca939f0d0c7b041d787c2022a098c13103ae0c6a4cfcf551d4d011608c8044883b107406248a9895a22a24c6c34b1ca924fe12e8bc88abb1574832806c9207104c20783ab1fb5220e13c8d80908f2bc470848238a5a0faa410c7c11b4d1bb631e86708db73cac2ce8f428b3f0a146d344ab8ba2031477e4473a1da05da211c2df1c320c0436d847308e2387a1c6c3471a050e2e60a838718550d867308dfe86930d0419b82df06de0d8419941a7908e211401241958896060a0c5c2d50721058e21180c4818f369c1c38ca2812b02540638a30812b025449f818b012a3cf449f4095832a282c1908095150a058c0c1844b071a2a1a0b1c1951416058c5458095150a03fc3598a8714b212748bc8a88832b058c3118a8a82c7058c49f81a706ba28c20c8c1991989058e06381511461031e19b859e812b065454583a7146212ac04a893f14163dd40c883490cfe2a245438163074e28c4255893f1eea19fc54380c716f629fc2178a58832b0e2c0ca88f7127e2a2462a8a0a871728c4255838b127d167e255893f0b3e2a2c3768e6303051bb62cf8a8b095624fc0ae810714fe267c21a8a8489cf061c66244ab9512069c88e8a8a834f2a240d38a0b09ce2a1c8c484aa89cf069c7f88a0a895743b44c641a586d606920d3c1fb150a0c1c544409583360dac04a893f09563ccc2738a8b150e2a241a5888302c7060c15a890314b212842a986ec812b208c410816314620cdc04a8323151226340c884ab1e66139c5458f5d150d025641088230129058e0c884ab1476058c01c81a6933f07ec2cf8a8a91070694544459f9eca2a222b6c56d0b3e348412f8bde8b3f096c12e8c228adb30bc69882591be10b6666f8b6483472e8c69481f51bed052e266856c81ff068c16c8101110635341928a99139e167c2b9854309fa3e6c4cf868100fa050409c814b1db216fc07f4aa7894e050467748838d02068c16c8391110603f2317c6070c5d267e6a6832515320b6434090030b46267c2b98c770a4a41c254cc2d9034645ea52dc61b1a71293e08b8c1294933fec82986569483012c29d906693571f046d389ab181d1f063e08d8104a62ff24dccd1b13722e62354c6a90db1285e89e8a172316369a50bcdcf047634124fdc39d073e106c06249cf833a1a045d449c39386273c60082551831273e12f82531b2d270e6c98c1504ae37524e0c6410ca526fe11a809b02d926ce0da85bc933f180429f8604932327044ed89cf0872270a2dec5c9018a16f24b0cd5f12c230a411e8d7e92c3094c11d8bfa91a3454463547c1847a08ec61547a38f462cac56a8247161d1e8e3d18b1704a62b423d1c23d04762b6211fc7a3047e234411e87c091a308fc6bd825317ed08fe12a8257047e2fba45bc03b1ff511a625384689067049c7c74239847220ca234c58908d1224e1a88910911b08f4635485798ce35c41798d6288d3224c23448339066215c12e88b690af2f4c1228be89097411c2b9483d9f6208d2321c2031ce90be632186070ce10bb617682f9107a1ccc42542f985f20bb66588cab1c9a0bac1768c5321e632e2425ccb1191a0bd4629483d996232e417b8c8c89eb13d4443843f10fd13d6225844113210be627a82f91cc2003489f44f5807e042427a8e8a902b049440a48399b2a07c468a483785b20402419c2391b91164612e8590905f16a4208482d82b60d0c38e83709057175c85b48298a3200cc1ca481f8a5e099c670881e8d231f94348481f84ce39dc72f821107dd207628a81f51c11206602581e700d1205e27890c0843f16b410f48138052460a406c529042215c22e9c0c520f2174a322c6430c8a3bf483e47ed9bd21fb46e247fd836606d414d47ed865e36023aac2df05c63712381c70305e11c4e1e481368e0704f462b46bb8a4e149423446b5801a022a359c1a3024e29022c7c2971aa10d8637586f0812b0d8404a456d8c760d141b889611a1e1bd222dc3bb08b60ee229bce89056d11560f68ee887d3088c284815686db013405943098e021a8405642e9898204ec0b641c7842a071a053cb1508ae11641738b11014e2bb422982ed204e2c8a053cb1305d2029a10fc03d1079082628a81e90a76156a053c4bd090a11ec55e845506da) (ReplayFast.packedGroup 6 0x19c17d8def18560c2470683588d2f0bec6f78535008630ac014806707aa2cac34e869315f2078c745435985f637bc6158067061214d40218ba300520f540758405015a1a743498e8b03c607f43b7804b1aa10c265d1802907aa34a412e83091b4e03a40f88359080f1ae41cac69f0d2a028c0028068861334a412e851b174600a407584050b9e02b46fe869d0d6e38240f181a30a4e17c436042fb80ce0bec1ea8309072a30ac6d38697080e37ea301c03b13fd101e6d38c2b01da101c11b8821218e1f646fb86030dc60a4c0478c4c880f100c0768033080e02b427685130d3237dc3648c5b0dff33fc6c0469787aa146412b8406872b0c2417d83951bf6167e297857384ce33821cac30905f6019c1ea8c2b080a0e5411b824b218e36046fb8279189a023c2b9439590521bfc3988519072a32dc048808f1bfa2ccc6c043099856019c1ea8d290a420c246d38c63080f00cc0768403137a02b2184cc2b00ce0c246fd8d29040e101c11b82431b02161413c8e07189a37dc2b9c0e10dc5101e6158067040e34a429083d508060e5601988e307290c26694803307aa1014414825d0e021a8405680ab0122023c6c08c4d01da09e46d342fb8742019c1ea8c2b17460bec6d380e90ae60c246fd859f10421f6420383ea8b1f012c2c78c4c8b3f30ac03382fb1b4e0f545d1857307aa2e8c07483091bf600cc1d083eb080602b434e86990dfa1b241ca84ed19fe36043ec84078ad61ee2184c03304ae101c18488288ae730ac6d380e9006634a463181f103522e5435c800521610bee17d8573150a376a2b9c2fb174630ac019806707aa37ec28c840710521bfc38087270d421a5c2b982370496360413a8d510c1e37dc0f7853b15f2156c62685d7052637f22b9cb2b01563134048888285f72e8c615806707aa34a4290820701d6100c6de421784fe3132033cc2b00ce369c17d82171bde39e45b08d2918c637dc0188a030d09085e17d80671b4e30ac2cf82170ae600ec4e48a5d846e3fea50ec2131bb527260198b7b13921a7434c86fd0d9228746fb851307ae0e5250ec5eb18b637f4387cd810122424a2b9c59f185600cc17d80671b4e318c5018d2903521a140f181e51bee354429185450ae5085e2cf8c2b05f6019c6d3870f0fb236043e08091006603b44e486e30d3237dc3648217212637f2387cc2b0066369c6948c630e1e280e35c869f139303b45bd80ac8e1f06a434281e303ca37dc6a885231e5d085e29f82168b3f30ac6fd84070a32019c6d3825700660bec09684df01da179c2e780ad1bfa1a7437e882907ae37dc29f859f153a30ac6d38dfb04ae09cc2e489908b3f274c1398217842e3e4a17dc2fb00ce065c08042fb80ce2e8c17d859e86c3429434242fb9b4e30ac074870f1bde39e429689b11a5239c40068c8305f60d84609498b973210fc891470f87b228722cfcba300ce04b46158da71bf6095c07484051122230413983d90e1d019e2cf80669193051c0a081708dc70f5c37145cf815a399c65b459f998a051c6ed40679856019c2cf8dfb059a173a371c4030a2636f22e7cba301d617dc6fb83dd1182100c6f78e7903460b1c43e459f974603ac202859f059a23022cfc40501d6175401483dd07b237dc6f785f11cf237f4694857904ba146c54d40679856167c10380671bee2e8c09685c101d60f742e7843f08062c6c4648def1cf214b44d88e7102de2d3484184c5131603cc20f82d11f85173e1ee80eb0052297405285dd0d3a37f435b86fd140637bc73c852d1a523f0c11b881c840f02440478b6c80cf148c5848d81174604b40758067087e10e420188c91bde39e46948b4d0486262c16889c880cf2e8c0758523040e35440258b091b020244014812d014a1a7434c86931732019c6f78e790dc626c46948b4d2106090c32d80f31899019e5d183d900cd167e5d18c2b1bf610142cf8df70bc60f7452e459f825a17046fd859f046e09741258d291b02203413c8e5d0b9d167e202812d1752036c01480ad0d3a1adc37e86b11bde39e42938d29040e146c2cf8d66975303ac2028b9991aa11144604b7b880a100c6fd8df31bdd2db64418c4c969b2e8c69481a303ce148c1038d5096670a4c6264b2b811e0374051470f9cf237ba363c6c70e1e2262505ca0b12512c6e20284031635139e6a38d50825b139c0964b25846e0b6a590cc0514c610ec54049fd8876234a2cfc1e71aa106460c78ab0825b167c0c8867d13fa2c847f48a0b025a2c8a394c72913412c8e548806f15692c864fe892912aa44744a949fd93fa056c80f8a0b0686461c58fca0d00de2862505ca3300de29324fec7a90f5620d24e8c06f11a5273e0ad89ce904f3d944a94755848630aa335c2811aa1167e33e859f032233140cb866b104e350c5198a910eaa2632413ca4d14162ac23aaca33151a0ad4469466b925225444aa89531ebe21ba2cfc67d032218f432986510a56167c8308fc3231a1d546628197185619ac54788ed014227a2335cd4314662a344e88a0d055627f22cfc63d0ca61944295866b198a065c2cf8d43104a209c5468b1f0ba21b6a2cfc63d0ca619442958a4d1562213442788ed0db6172c15a859e8cd718f4329859d0ca214ac3d587a90db63d0c33583630f5218f432986510a56247c25586091dfd1d563aa891e963f234c21b8a80963b))))) (q (q (q (ReplayFast.packedGroup 6 0x37fc6f780351f22320a128cdfd008e0ff441587310d3e1cac742825103563542128c02b008e0ff413a8d811856024401480aa841737f402383fd10561cac3648e85005634a41058d811d52313413f8d5103d231e2116c0311d35082e02383fd10561cbc35b8d29016e35440f48669185507866fd81e115a200ac615804707fa00a4105821104c239d20f0cdfb008e0ff46948c2b00620784105cb2d1b0107c63b980aa83c3011c0158dfd1bf634a428d857907fa09e413a8c4d1aa214f42ec8cb7082e38c439540b784ea00ae01581f103c200ec29780b7046e09420f6c001039902de6d3820b1bee17a40f080b703e200ac02383fd185603b41168d81012202a434f86d9056e078c0f68d511bb6014c593829506161fb2116c52f0076099414981c5189a0804273420b872a07866318d291b4e07846fb804707fa09b20f0cd2918c6369c023802b03e202dc1058d5103ca0ff40f08d81185600c407680ad0d3a1a6435b86c91c1213b486f420b8bd614fc291857f0366082c74a829706c1078605b8da7008e0ff4615803101da02b434e86b70d160a4c626828d1aa207940f040b783e200ac05b8209846e22dc63140b79b4e37f402383fd041202dc0f88603005508266c0857d185633fc076809109c61b3a05bcda7008e0ff469483091a52369c6fe85e10412313407380b7045a354205bcd29041200ac85d80b7053a0c3c6ed40b79bfa369c626841701ce178402383fd051237a4615808f01521a6434f86a30e221b6405b85b706960ae2104cda71bfa178402383fd041235440f28c2b006203b429b80ac841337f402383fd051636046158031041113ae79b919d0149094650e81c48413024458780aa83e3369c02383fd1bf607c46fb85e50a2230ac12b80ed09d637f41048d5103da14ec6a3825089d7144441585cf0e62000c271c69f015108266fd8da7052e31341468d810fee0822203c5330b7907c60f88395953a00aa184cdf704db30ac07680311c861a12128cc4d052636042bd902d0d8907c66fd8da70bce34a4128851b008e0ff461580ed006202b42e7869d0d4237f435b868d0cd216540f2857b03e23542104c57b1cb219ea0f8c28d1b0100ae6d3804707fa2e8c0f880ef18561f040158df703ee0f740328c4d0516204c6a840658052023c3488af880572e8c0238da7005607c411b8c2b00521f0407783fd0c86354402581eb041237f41498c4d011e029434e869300c908260f5804b1856442436186950ede0f646f78e5f042a376a0f8c1f100562e8c6d3804707fa03bc6158029015a1a7434c868b0d261b2413683091bee07dc1ee876f0412163a184c047005607c46d38ba3185600a41fe80ef015a1a7434586990d9209b41848d8119fe13bc1ca8d51009607ac0e643958bd614fc2bf852f03620a5c1018e9506c338cc14a85d2861307c4023802b1b4e2e8c615802907fa03bc056869d0d161a64364826d0d4609941498c4d01f60a34024808f1aa220ec0f58899041210b405a426d98562e8c6d38dfd221235443878dfd1b4e2e8c07782650516313407d87fb082e22520f8c02b1746369c6fd8c2b04ae00a402383fd01d202b4350868d0d321a7434586930d923b3c6c083fd04ae07c46fe80e900520a4c6268049051a35440f5806483e3331c884882b0a32145c6a88df71bde37fc1018043227d00ae5d18da7008e0ff4694802b03e230ac63180e9015a1a7434c869f0d6e1a2c36486d91b4213ac276826d1bfa1bfc149828d189a3c846a8426d81d209b217dc02b216a20720f9c5c5119904b64c580e388821e7a04bc4e311a9019e07182b6808f30ac03383d505f637bc023852d012e00f45b08df7025a27fc6c080910ae6369c07685e9080e208415b86d70da61c9436481ad09da13bc2ad412d85f637bc04b8b611bee019c023852d07aa30ac694812d046e318c12187231b0237f413c85dd189a09d452c8d50825b0bec6f7809716c237dc615803d073604b41848da701da07cc2f48360861314546158031040e0c2434e86b71c1207a46ed8d510366014c1acce3918f50c2605184410155025e17d8def008e025c02183591b4e27fc3e080471746025c17d8def00860d646d38407185603a4033802907aa04b418486d9072a1a74349876f1d1a012c6ed81ff1aa1101e0f18e8c872b02b421f82b686b30bec6f78097008e099c2c4409798562e8c01482fb1bde011c03383d51a52025c6d38c6301d207c42038d291c12147c6ff8e3d182618248a9430980520e52104c029165646443f3409798562e8c29683d5041203ac04b42099a522e8c11b82430e4636046fe858504f22c247038c4d0baa37dc0d185150a722be4832855a812f30ac1038d290052028c34e86990d6e1a4c364881d1bee025c626827f1032354204bc5f7161236046948c2b15f23aa40f38096808f0bec6f7806707aa30ac6fd804716c210146fb85e304120c246d3860501da23540438e828613083c741402f812215ec6418595005e39a2104cdf71bf6178c6158d2904ba08246a8830904e618144e943098612085a104c1e9041241d4334430984ba00c428880e10b22173c0f480978cd637f2023cba31856019c17d8def1bf60c241ac8da704ae1a5c62680e90a6a010c4db81b100520e6c1ea8405015a1a743498e8b0b12078c137876f012e011c08d8e6a86b3) (q (ReplayFast.packedGroup 6 0x11044a346e3899a132c04a46db889605da233c5ad1b0605b40b884671f0518fe2208a9685af1bec47642d5831e2352159ce8f20d5062e0cc82b305aa1a042d28a0f03162ddc32b826f0c7e3b9414882d70c350ace15e835d154a1b6c192832103320e9c36286ef0e1a0b7c371810d022e1bfc55888ed13420acc65046ff8e1a40e437f8941207e2532386cb1f123d1bfe61a8b228df7274443746ef864a0c840cc86ef021a045c37f81770df6127c2258863115e45dc43c46ff8dfe1c044a2843f12ad1c060ad834d0c463bd455746ff8dfe395c62a844b129d1bfe72b81828df7112c45646ef8d8a1b8e0b586e3227e1b7a371cf831d1a315a36dc199064a05b42d68ceb21ea3e0a36cd135033a050433d45f78bee2ad2364c1171d721b22369c43f10d11b264fb8e388d8b3c1c62782e08d1b110434644e789ce27e235fcd851b991ae60c2877e8af301042bc41e583ca1ae462c8af083cb1ae45b781e516f91ae65c78c591a091ad639488fe85df34741778dba8d4326cc2ff4697802a1ad2346c44b1285035606a868c8d232b3c6ed468d879e1c32344c435147d1a16340914a8cf7291c07b45799cf22a62063cadd018d14561a2857880cb037403241119a8a0442212c5150849094606d8250876f18641db4313891e0c4a335d0d31205108e19b84228cd303ac3e14111808a0442321c1ef1481181619188328c070cdc71d40d781ae03144da446fa0ae456438543b7876e11ba2e9c34b0ba511d61a584748bef188c50c45f1925e05d452a45eb855223aa2e9c37308eb1bc423a8e511dda12c425790ce8b9f0d947d745c586820dc22dbc4470882288228bc51702ed0d3e491834e866b18ec19a45b5a1da22821e1c5d10786106a2cac4f3210903a66528bcb01d22d6a2c8d0af11f5163e47388bc817718ec05d434f869e42f4500457f8af222fa2bdc8a7117915e61a88864869f0d441a744a189421d4a1a7c34f123515ce1a391868ab7039c0768b3c8a2303ac5d9426d8a2209b229cc44110f914de04b88ea8a3f310c1218c3c89df13bc5a3451b96ca2d541778b908a3310ac2208a3c8353174406281b50351145e5288c55125510962e08a73151a1094550410b82160b8228aca57164113be5c0824316c913b66bc82431a4113ae0ae8368883b0e741cf841c89cf003417044e395ea2ca41278ad6882b2f04610845d1851101e0758c02872b348461182431af10d8668e8d750486307a198cc9b17910c262d586da857311044bb42a788862a4214ec49506610a5e31e906a80a301443a8429597022e7c1258b4684a311243bb422d845a37ac1ee8b9a845b0f5c1ec8b9c843b10f42208988835706ac6f842179f220e0c0b8420798962ed412e8c3c83e3097460f41ab9a4209146bc41a98522172a056c1b1080d02a60218410800702a400180ac816f0a9c40440ab805201a2046c85f110a05d444440478d9231e201ac147198100be1ea83bc805700ac01a802f011a167c1338ba30c1e37dc02381ef0cd5011e0158035005e0234133860f1bee167c5d1804707fa30ac10380290502354402580eb07ba02948c88068811b00d4015802f1a5202340f182811aa207a484a8df6811b34a401780350056011c1fe808d1746085c6c08c2b0062090c116869d0d6e38240d485151bde37dc10e83e51d2902366948035005600bc2f6804707fa02346a8804b042e36046158243045a02ac34e8df70d26148c29f876f07aa35846ed402f8056011c1fe8dfb016e37dc2888c2b04a207c40f181ab1746104c2f185351cbe3b4c8b48237005e36020f8c02b006a37ec05b8df718560a046a8853b050235441438c4d04f636042bd824b0d1106ae05b8df7011a35440238c2b00520ff40f88c4d011e0374052869d0d1606aa0f8c02b050e00d205bcdfb006a00ac02385f10a7e30ac128880d016e00ac01a827b1b02092c048804707fa00a40f84251808e30ac6fd83fd1a52097410b8ce91b01085e015827b006902de5d183e50825023601a8281005500d6015804707fa37f401a808d0b3e2e8c05b8df7042e35440f78c2b040e00a485686bf0d3603ac0524217816e37dc0158035011a167c5d18267008e0ff40fe8e5f185637bc60482070a2636f406e8216816f00ac01a808d04ce183a046c02b1a52023405b8c4d04f2427205bcd2904a237dc05b8d5103d237f4015804707fa3cdc35f869b1856081c01880e1014902de694808d016e4272128c08d1a52094484e40378a4200dc0f3804b07b21bec77c4251808e00ac01a8d291d5635446fe83fd04f231340268c2b040e00c407080a50d321a8c20b80b483c3012407280b48157011c1fe881d03c21ae2046cd291bfa00ac02383fd015602320f0c69f045a30aa055c02b1a5237f402383fd04f2313413a8d51009a30ac103803101561a64351841701c202d2046cc2b1b02081c2be8b0b045900d60158035011a08dc7f78dfb03c234a2046c035046e37f46fd8251011a36041258c2a84db0f74377408d974600ac02383fd04ea35441368df703de30ac014808d189a037404784ea84db183c01542519a5200d4105cdfb03c30974615408d84f200aa01acdfd1bf615e4015804707fa07846fb85390bae20ac395872f0d921c4437e820b04a22e8c01a8d811d52424c2da8c4d011a105453f4035841e3b4c13085330a6a) (ReplayFast.packedGroup 6 0x544236863b066e3b72114c15108da0b9c114891285cf054423689eb04430d143e28f6682a3088448989671d9a054407f89a913d63df43ac87150c6e27a2110c9e9044226a454f88f701fe44b44f54221823e1ba411042519e9a03fa114c9e9030e06f488e89ea84430d744f540bb86a202ec7e641d9896212bc19941579fa23ab205fc0bf12b903fe07f883b13bd03fe0ab818301fe10d44ec40ff81fe2484488415781fe24443e987d1017103fe4f1815701fe0d0c236415782ae03fe0ec80fe82af03fc23688ab0306056c71291a308961c7430989e121c21b8a07fc9e501fe060c18b89a70452384c110846d130e055c0ba902f088e2712110c22113c908a64f28173112503fe07f88aa8443187c11080ff030508867c684350dc61cd422389d9015e38cc4e240ff82e607644f288931f9a1d6437280ff1fea27844d3919f0d6627120ecc8f71e1e269c3098ff51d26449a0bdc5e902f505365c9814d1a6e092467c414d8482096c6c5410995c6038456d40ad815a114c253812708c6164a056c4fd008a02b4173801504a102b6093862d1dc204240ec8221015a01140a682db04523f4c69f4229815a07640a68277057a129c229812704521f3c41d899106b31d1c36e414d829a0c3c0ec80ad0c5a011416082850aea0e3c2a7431d8bba1764698818b9aa6079c5d3414d8c5a049c1db410983b20884056862d09fa011409384a706420c741be81091476062c0a6431d8642049c18e410986fa04240a641d9894e13f4191862d024e076418d810912d2140427f80451cd50886093850109fe2dca08ccb711b6a17a470240ad8c5a13f427d8127094e114c05684690232077418d8221208e0fa441e9056844307745818acd02ae0fa4110856501062baa08cc1dd06460c840568469094e04641ac83d108ce2afc3e5814107ca11aa233c0ad08d20c8c864811887a311a48648abf0f962a9c2d1857486b312ec25c84db09ae2b2432981570d0e31ec55c4119864602b4234862d0a0213fc0228127094e114c823849707a20464385815706b20e9208cc045015a0c8c22984a7024e411c316849707a23d3432684690a0213fc7358141074a318c0ab40ad8c5a13f42788127094e114c08c80ad1e96195408484b91d6a0c6c191916904e50ede0ee831a815b0edc09681190972194c705848b09fa416c15e8563015a3f821dbc4a708a6049c3168045092e0e3e1e882518a0213fc08b8e6a8347068c6d585d91b59068e2f185dd1b6105ee2f085e71c0104662538453024e08a431685a50b5a046415e832303b205ec18d81a30b26411c11380831c9d068e25d873302dd04662d68269023205ee2d685a5025a049c25384531e9638ac2bc85930972382c3284119808a192c23184a708a6049c114809d0c5a140427f8593092e13242df83d101360e3a022c127094e114c08c80451d720d4c7a5817b034608a41db905b04a219347178424876f068c0938453094e08a40bd80451d720edc1608e4e876f0afc0bd41a3894e003c008835302320edc7a5861702f614347108ad482f7046475c812702f63d2c1908b59008a0044007819b16e6068c2368467112227ac88e89e8834704647a586171d7201147968e53094e049c007801116e605ec1918e9916b2066c1db845308c6212c309832106a6226c00585f708de28c41508471093a0cf40d1864d0f9e15b413a81bb19be146a24ec78b141617c424e863f099a188a31fc92702ea28da311c4e10e361c547b98f8d125911c635a847112ee26046a188fa88e30cf41bb86230dea11c478684e1099a21fc22389848c47188c44484411325188e24f874a8c0b2f642028d228bef0b6c57244678c7a2af2231c4bb1e590e9e1d38baf04be30fa1d3c25b04b22ee21aac35504b609645e643559786097c648433184762eec22e8bf285c7094c1238c6508ba356a16bc3550c090b4e5e38bc9049a2f0a0bdc4a702f50b2664d90990661058e13d827902c5062e474831a82f704640bd412d831606740b6815f05a6455c6b482c9154a267a071c0e3025a231c4fe88ea85ab2bf41ab82e2856716b415942bd894e3a0c1a9913f1c5509461a98272831706640c541a198aa1b620c5c25103160af416a82d70342254a1c9c73912a10b5612882bd0342062c8a483a7123e0e4c8c08677129a3af44aa42bd83161a1412882bd03421a3c34642bd84a2062c16a82bd034245c443742d584a2062c34281a10d1e1b4c4384251831645240c582d704a20b541ae85f684a309440c586850db6188c12882d506ba1c04233863e85ab062c16a82d7857a45c216ac35d02e60b5437f82d70e1a16b423390ff02e219546c18a13021a184c1d0849b20921c2423146ff84a2062c34286db05ab0d740c5868506d61bfc0c782d5062e1a3c54a46ff84a20d74225862305af1a3c59142518dfe062c342836b05ae1a3c12842d785ae23b43478711887e235a16bc35d02e61a3c16b8711062e10fc46c4711887e229237fc68307251b663118ab685ab188c559425185aa23c2071c0e304a229cc21e8a8c8d931b24772439383160e4a356c6ad02dd06860c582bd03410e461788f070e5901ee03d914083170c940c5819d05a61bfc36c83908e1f2c8c4aa46ff83160b4c89a819d1ad2455c0b684bb02be19dc0ce8321154a051409a8d13133d062e39c818a8ddf))) (q (ReplayFast.packedGroup 6 0x86122849f030200843da861f21ba1d6438a8f25025e3dca010c245066e008488e89671de6211215dcf4d030506566388cae830306541a18337048a005c15d885d08ea060215dc017036206dc3398a4f048a3bcc4214195866e091400b911d23461854416861323561b8c8708844830306d40d8837106ea0ce4150904f01fd04be89287a480430cfc7d74017802e091401184df066e1cdc19b8021036a06c40be864d005500860d881b70e05007628581b109f206dc4b38a5a802f091415d8181002e0cdc8d587ad025e05440bb4017857606040ca8337036606dc7a686132346005c31581270636383c191833f1c2e1e3200bc2450576184c8d18337093e0084007801d002e04443ca41958c7a136c0ae879d030e18d20c0c50b09f2186c12282bb036e060441f83370996185441687ad025e05dc1a082df06ce372a0c0c50b09f2186c31e82450046060425884af09961b8c3fc80ff05560d243f4812f0f4a22ac0ca4181866e142c27c861b048a127c22582bf025e060417e81110fd1060619f834103021d8a17ecef304890afe19b882d0c7a0084007801d036e005c3d28615057e1e5416f8dc2857f0cdc416918f0ba210cc3d042bb848a215419b82bb1086132c15f882d0f610afe2258e630f010aee0d881b708961e040cb81170dbd09c619e906301fd0916138824505761fac1b1862b036606dc093831e825f18ac0d981b706ca04bc18f42bb84e20914426889718aa1ea2138c1fb048909ae36f81170c35094615d80fe848b20ec011880310a20d14011880304720a8442883370c760dbc3788eed0b0e213211cc1b50362455c0ecd05701fd069e135823901fd008e0d381b503620764150837f06f2008a0ecc12d01fe06d40d88239142e06c40db837b04e1069e09680ff036a06c40db833b034e07641288d09048a0cb43f6838504e31934178425183b204b407f833b065e37441c28de883b304b407f833b036a06dc6b683850fd9069e09680ff036a06c482b4193831a3ed20b1d0910379031612c8cf2816f00440b68171022a38e2011c12d01fe346c34882411ae5007e24f8bac8033059c16440119dc620ec0b182ad04e200443d987990f4e1edc3a487aa8023058c13880110046007c00c80b710a620444d181a6816f058c05b88011f6e201205bc1d902c60fec138834b018a0e7c1ce841d13f6410c2e482870d0e36a405b80ff032616b407141d982c60fec1568271018a076412887c713f616c42e488090f5e216c259884083b30e6c0628e2d02c609c4343896b0cad05360a682390712165a0b1c0190046007c008812d2196435409680ff0a0a13dc0b185af0d020b2c4d54163825a004427b81bd03b2058a156c1871e7909c606285d113f50946218884e847f0afc07f4229852606f20ecc2c30389058e07f817d02c61c2a0dec23f04de03fa05bc0b7055a0aac3b6417d84e21f3c07f4151893e04461a085c505be1bc437a86eb1e1a076427040ff82fa04440a880ff113e06f4430822902ea2272114c17d01fe0edc44e40ff82220544128819704521f7c3ee81f901fe384438b87191ca2157c7fc89af13e222ac0e58321021a32d4176422982a246b407f8e110e32157c17e819702a223dc33b8aa50d8a292411442fd84a2054423691ad134603fa167c33710590946167811104a21f740de878e859f04443ef8d010f21094605c815104a203fc70887190abe46bc08681cb122d09460cb8a4321061e443c782fc83f3065c1be417d82fa07e40dec63d02a2061c4b38e99037a03fc08685990d8a40cc39d41f982fa04443ef87dd0e7905f60be84db02a207e412889070c5623dc2368337059e1bd47868e110882111c1c780fe859f258c1bb425182a2245c3c8878f02fa188471480ff14620cca0fcc25102a20f444d6834d059e10d407f89dd0882111c4ea81f913950f460a88175076f05440b8810d022e1be407f425182a2112c0be88f708da3fc44f691a30c261854128438f8f1e1e4448686e7121505f60888151123205f40888919076e275c0a8838f087227321c7c11112320e3c38b8e510fba1f7c36480ff07a204444fb87dd0fbe05ac71c8ff90102049c4d743d182a204441c787190abe0fa21dbc111071e1c642af87171ca205441db80ff07a205c41f4c10d039627c21e8c11102a216340b28745089602bc7e289ee876f044475d89cd088e05421c7c11102a23844220844701fe275c75d89cc8667112c48a417d82ea27c2088c17d01fe045c088431788ea257a088c17106660c5c0be80ff02a20444430844712161104225890d122a10d41d48e2d121d0446199817d01fe05440ba889d0fb63e3422584cd13da111c4ea811113950df684182fc86670ccc0cb816b02fa03fc7a681970666057c2349144866705f408b80fe862f05f44b380fe82fb05440be870708d905f60cc817d1f6e05420bec3171d9a05f448b4317862e211c0a8431782a2132c7c68f3d120d08a669c84cf182505f630f8e2902a320ec0a888990faa1f5c05c891302a222640cb87d50fae05f408b80ff13d202143a688371986279c4d486b311ee271c8cf89ea82fb05448d7889882a3054444b822882a305442368913066e0c5c4d4815108da0d0c0ad822901b60d8c87686c721b602c44ed85d10c7a05f218bc15108da0d0c173c11f118908a64f582291352) (q (ReplayFast.packedGroup 6 0x456227fc2370b7113e611b8f9089ef08dc73a44d3846e287a257c2371c0d118611b8fc2884708dc39143fb9b6e03fa1e8d0f901fd0e6e11b860e872708dc7434385846e19021c0c23720a50dfe11b916486d708dc8304367846e141a1aac3d101fd0d4611b9114866b08dc863432d846e432a180c99901fd0b7611b909085b708dc82a42d1a0b603fa160c2371cbd0abe11b8e5c853308dc72d427386ce03fa137c59d01fd099e13380fe837f06fc07f41c9846e0722132c26501fd098613080fe84c7098c07f4231846203fa117c22f01fd08ce11980fe838708dc0e141c5846e0712134c2c101fd08d62d380fe845708dc11a41d984e603fa0c9c5ab01fd064613480fe82f30b4407f40bd8ff203fa05dc5ad01fd02c605e8a86810720ec03ec083151a01f41b5819081330b0c0e0408380fa04b407f833b01061ce4312895115660d440ad8de9156202ec04c8d9d070a374204cc23d183d020e03e812d01fe0cec19f8083005619dc1c08ab115663f343ab86e1013202c4115833502b60e4a058c12d03b102660968354810701f409680ff06760dfc015407d80fa0cdc525407d81622acc31e807d01fe020c04c87f9055d02660418a4b0326020c0bc8a4b013209bc0bb815b230d09be0588c851565026604188eb02f201f407f80b115662aa413782991bd2193404c426f989a199c62241798686292a04cc287052609ba041c07d01fe02c45598a4b109225440ae863d09b6020c6aa90a120d62cec04c83088163292c88e8ab080fb01f452580b10326254203eca4b067a02c44a8807d11d60aa40bc90ed131a2aca0bcca4b11d60aa419e823705b61d741968cfc8163318403eca4b067201f44a88a4b1f5e355400f8a43050617ac6d3407d82ee047c525884901622a84157807d02f223aa157cb11151905e61548339139d01f60cb80c91e020fec7f1807d01f102c60bb811f14960d1c15788eb055202c40bc8e510de24392157ca4b03270474558413193e603fa00fc01f18c2020c00f873914a205dc3108faf067e259c5228f250c2a1cfc776813103f6064c529810d09a612bc8bf4131803e020c39c8a5102ee259c5228123030e292c72b810d14863e54447401f810624ac00f868312a1007e041892b0cee25644ab813102ee007c309861509ed04c654f894f19d6043430a8c508107035c44b80d703f625443d682af10e207e44a784cb032e255c24f83370c2a020c0868423060211843f1817705ba157c30e87410c6215441cd83331cda155c191813081070cdc4ab819712a2127c1b5861509f232d4041817706822a24150810089f3255c30a84cb032e24047b589370aae44ec7de842d12860e8478a894a855f035c4ab84f9055e253a27cc1fb12a23d343d6863d066e05442358176855f07ec4a88e110e421bdc38d8715055e18dc0bb42afa1da240415787f089ef3d344a740d789ee25646aa88591d32045408780d689ef0dac32c868702fe13dc874894f10da255a27bc65906d6066c343449d841a12741c3823702e243fc2cc44e188ba0bac63282471779133e1758bba893b08dc524800b082a26aa127c49d038204b407f824f096309641298cfa893b04b407f824f04b20704129849d070e3222127c12d01fe070463181c1049e04b407f870b20ae16144df83871b25093e09680ff049e12740e0812d01fe415c38585851a220e1c4df449d825a03fc0e08c6284ab2f1c12a8bcc88bb11745ff823b17d5117612982471aad0cc6198825304762d0a20ad15913810cc65a2824716fd070609680ff1c8242440e08bc5071206f2171c96105c631b420a823d18d211746bb42e385c60cc43b040bf9f2205c2023ce85008d004600880be88e30044364446d8022435a067c011019d11ae0088abc88cf0044545430980220c22218c0110b9510be00887668857004451840bd802202f220ec01116e50fee0088afa87e3004441a43e9802219821e8c01122c5046e008811a8257004409543cd80223f7a1dbc01112b90e7e0088568873b00447c2439b80221d321c7c0111db50df60088f4286f7004478d4379802239aa1bbc0111c710dd600883f082530044094436f8022388a1b3c0111c410d96008850c804b0044012435582e245942c48d8286930e1485543338022461205cc011017107e600881f8865f0cbc69882411b110cbe12d824919e50cb60e08162806f00dc6a5431b84b6097c5eb42fd82fa09ec38542f387aa15c215fc3cd144e28f42178a4a84e303b4365412f90ae09c4179812e84e322345df426b99ee09645fc424584d609141208754848b34a41238be48417082c6948be504be34da105c20b04b60912135c37f054204b407f8bfd19f209643e6424584b230ca0cac355127d025e096809683030a2c07b412f9822363204bc2c30381008604b8021025e10ac21a8a8c825f14dc04bc8dd012e10cc21b88d2812f2374467802388962a02010caa1012e1104541401d8b4a03fa00bc0170046202c01180170a1613e400e802112ce186a010cf4d0ffe3ebc19f8897133a203a00ec023002e1e5c1228175004200747a686150ffd008628581b109f206dc135401d836206dc0ba8f4d0ffe065439d40178302142c0d884f9036e005c3d8818712ce29b200bc021002e04bc339801c825f0084122849f0302005c31e867304e209140888ff10f25) (ReplayFast.packedGroup 6 0x7c410585fb0ada081c2ea8673067a181458c80a1087a29645f3425b82ba06ae7d381aa8373167485541ab85960b1c19382e28317096c0d58275031607d40f48b788357096c12081b9035607d45c3432584f205f215cc2cd05960b1c4be887b086a111c15c897909aa25d2174c20b04d107c62f381f104be096c5ed41f183e23472171c01704d20b2c3f783f1069e0da46e882e31bbe17e46f042e384be305a16cc44713290ae615c897c85770b640fa81e916e909266718d3103de2daa123c2470492092c12f8d6c84932fb412485c4848f35bc60c82471ba90a6613d817c84b3091c64f424d849a138c129825915dd08ee3c182bb0f120a6411d84d108a20e6417181830996056c31d84b520910b8e15d87890c3e08ec24f82e30ed60a642688451072e2a7c3b2811f08f21d6c7be42e385761e2414c823b08ea0d2c71242bb8f060d743b582992346184c30a82ba85330a643b8823b05c610cc3be42e385c63dfc3af42e38f060b8c3b5911d0f110b8e39c875e853324843af423b90761de20ccc23b08a6066429a8908847706647068453136e12fc05e4199898205bc0d884bf08ae114c242847b007e0ba41f68b8d0a52072430d84670ca9029e053819915ae08ec5694199848e08f4594418983121934063859b025a0664115861c833305840cc816c849f188c67882590c110626063859b025a06241618191033215420c4c12d03122b341278191049a141c3248c62831302fc7d240c7825a031c2c28189017e0a643ec8551070617da14cc2cb0313031c0c483a7001627fa0c4c189096204b2126c24d09c5062614c80c70b0a04b42a883870312318a14cc1c1025a318c09681c1070e0b4a138d06f02de06762608506818f183c0c8819d025a0b6c138829908ba031c267812d0532183c0ce819105b609c412984e08533031c3078191033a04b416d81711b020e1c6b640c78c1e06440ce812d05b605c4063829904760e2a14cc0c70c1e06440ce812d05b609c42708c0284e30a6409640c7825a183c0c8819d05b6091c11e80c7053223420cec12d0c1e164c307812d0322134c4db82e3012a05c40ce8183014204b413883250b5904be09788570c6208f46cc4631825e306a316c21b18bd188e1b082470c111876855812c8c1f02fc09682c3038242aa304c36117e209045ed424d95a6093456545f79bb6307412c8d1a896317dc2588ac68bef300460a824d17ad09ae574826b048e09045f145f196d209045c245eb886a24f22f4c0bf0321179e6958c2d04b2379a2ddc5e30bba16ea2e2cdd50496305227ac17121fe0b6c32a438989ea01f48b0898e817f0b0c1c4812d017e17142ecc52f0bb1171605f8389025a17141c482c9025917662e581c48b8b16142a840bf8b8a0b0c1c480bf0259172e01f81708b8b0e240ca812c80c311fc24180608b7305c40b6803906ed147e28f85b8872b14bc01f81c4865f0cbc5fa825f1b110cbe1248247185d0c6e18d8afe818b0e540628247065d16ee6188df904b234d22dccbb1175e09045da432f84822f7a0d5c32f035516b65f68c010476305218dc31b1832096468b449d8592141c0ca40c5818a2fd21d3c5850b59081e1d3820684e3058c0c84217841a085a06bc5e104e100b601680d6831312740964011831200422d7c017073916b6115812c8323415c0c845ab86ee05b22d3c1b70c120d922d2c3770991085e10b812c88d718f42354503a23a24e20ecc67f0cf9055e38581d8801b002c007800d02ad13ee0da84fb0a061614335459da0ae17e40be4599807e29742094593837a0dfc82b458d881e0abc3e7458987ae0f745c1824116cd0d7e0cf835e8a27197c0b78fff0bf211ba23bce3f0d2e2a1a0dfc1bf03b1039e23b80e70a262d3a23bc0e508ed0b4e2c482d304a62c022c4c2d31946096464442658a0a099211bc52f046d161e05d84128ab7012c35e91088a2703bc2ad4111866e0442226c04d0f9100ce1eb80330a26100c22643a3830622c41d188b286f70dec3384579864e0504112451182ea22f2073c0e701c22d1223bc0ef0a21034641c80d103ea33ea0b4c62b063d03460fb8838819705746aa818701a2032c0b4445f88be22e4221807c88bf110421f88ba86e30c8434488ba86430c8451e843711710c86225843311690bb603e85bb146905a61c7816885af44940c141a3858a07120bdc17b034508de29485fe8343153c1b240d78a260f6c32140b99da2117a042c0b9003e02140d08176810b0214190819905ae0bb205cc085025a0cec015408581ae20ec03e8085032e061c45d892b0b1a063a042c0d7046e22ec05c808514a102e606b8807017224aa11bc83b00fa035c52982371256057479a8967067e291452884cb1d8108de7c684cb099a291451a8ebb088e28a206bc23701ae05cc2bc819b21d22c4c19b88c506e211dc37886f30f8a1c5455b8f25155915e634382378cfa00ac11b8337031f28d40c78a50846f0cec15940bf846e02fa20ac2370829058e11b816281ff445c07f446f846e11ba236c46d01fd0ace15980fe8ad31ab407f45578cf603fa096c12d01fd085e11b82168aa308dc4df4297852e03fa29bc2371e1111a611b846888cf119c07f4309861203fa28dd06b01fd143611b8a488a1708dc40b421f843e03fa283c2371a0d116e11b845a854b08dc1524505846e)))) (q (q (ReplayFast.packedGroup 6 0x221a002c0010066353c0028da30bc2009c03380b3173e375410a802c8167353c01380df0065019e0338da2804f00146d1802700cf03b46124027806600041608ded000a368c2f080070b620ecc44385ff046e0cd40e28b9f004e0f642ad400580020ecc10c80010066019c0028b9f042238540164067800a2e7c0758c24800b000401983b301690006612800101d60e9a000c067000205146a74001806602cc5cf8c25000e0ecc0008261041e35ec02386990006096c41d83fd0711000661280071b46178415b86d70daa1a2c34d8ef90002001405140b3984a001c019802902d2353c0598da30bc2156c1b883d507b20ff473c8dec816700cc13080b31af505a60338145828a09fc6d1414580ce0a840a24067984a001c01985b10766312c047841701c211346a78169173e01243688d7b04c2368c2f080670d5207820b4c1b1007608040b44145851606f2081cdfb033a375206fc2131ba902d610782188167001c3bd80911849001e0a28c4b03c60ecc00380b5063600cc61282611af600d675486cf0d3e023c20b80e10146000436840079baa001c01a8b9e800f05146258da3184a037c0de81e3006601240fb81eb005237546f88d4f0a521514144835b038631fc0f18145189630940478033036216c4096823106ca001c18584e6800f379c1d9823b1b7e06bc08180070d4a02cc0b981f105f23c620a2c399173e05146d1836303790516019839903c605146ea81ad0a52096c2b741ad876600cc10b831b173e09fc6a7804b064a309427e8279050635ec6f3857d012206b4366868b039e0c0c1828dbf20ba071a0a2c399173e37c40f7814487db051c6ea43258a7a051613f8d4e806705146d1832500650f3e20b81e08067348c0ab803302f9086618d80b5817e37ea052c3d50f7d00ce0da8c4b184a16c40708417079e2e7c0528df10f7600cc6f680b51ba905a623b8880816b00f41d9821908ee096c46f40a5879e2e7c6258c2501c2105c018808f04ea353c02680b51baa1a9434d81691bda100c052416987ca05a46fd43cf98963094070808f07da079c1e743ed98961f841e7c2751a9d05561ec840302aa2be21d9c19719810e9e5cf8399919237521cbc1ff1ba90e4e3df8170871714fc3438e270cc619521c3ce79136e095c20c43719aca0adc0028e1d0dad00b66f8802d1c1a37b21b1c1eb0516353a10ec28d1a9d068624381a08163109405880e2837308740dc887f088e263a0cec3870339062e0c5815686c308ac00581c881a303441b042d38886110403e426584ca381470185db1b5d09962ef8db30bae17946da42578902404212ac17b0109094e30b861906c9067605f812d143604b405f819d05a605b40b08264833b06746608ca704a62f320cec19d04be09520cecca304ae2f22063c0c7033a04b41bf8e0d018506761b180bf025a17a40ce816d070e12c20cec4c7097606721b1c0bf02ad0c8601d8a5c85bb2e0c1258b4a8343121422b81a083af0dc4190807c829f065c16e4055824e114c08b8d3f1e4e129c20e88db16b20c8c0a7805503ad0d865cb8b8916c5060613a818086bb17ec10d8b24859b0df433841698bf636920a2c2a102ad04d610a84f681ab035409a820d04a2005c09e8117195a05042a882cc828314ac326843106fa327209ac0d50c7a0c9c09a862b06c6444c0a040d58c7a03548798327026a3f548c783630c9a069c14681418e6605a206ac1450c9a06f40a2864d0c7a0d7406a828f0526463c17c81170c36409c292857881ab051432686730cea0d7400b8141026a04f408b81151ad23e8c1c780d521fa3d1c212435d86ba055a0d4c28f05261bb20a2c017027a051409a84db2142045c087811507e214ac656861b06fa115c7958497035217442c980bb1ad20e3c74e90811c9d02b630c8617015a0d921aec1ff21e50c6e12d8b24849f093c1b042e9836206d40d342cd8b2e0942165c2cd10ca228416588bd1fea1abc39f88b9093e188466182d70c650b3644b819a859707ec0cdc2cb030622f40cd90e885970b3445c849909960b2a16ec19b11790b36166902b05b90b8e22983f3076616841e642cd89be0b3216ec8bb117a1da40cd82dd117202dc17189f7088a22c2171c8bf117a0b7445c810d022e15ec628818285bb066c4d242cd82fe163a0cdc187033621940ba88b8859722fc45c8f8d0eea219463088a0858f08ac11f42bb8cea4282134c4c3083d087610e81b90872221212dc2c704d2062c16e825a857313cc115425b858e09a412d818a819f033c543425b872613e422741f18a2a42fc2bf41b9931214e44c2418b907609a40c581b8835730ec0708bce831706ac0c581f105960b3413d827904b6161413485a30aa2092428c88b90a222192124c63f1465062e174827504f209ec0f882cd04d20b2c2fc85fb04b6081c2b682b90636232415d8b5f0316105c12488b504be03945a041ab84d20574171859d04f206aa171c26902ba0b8c0d541f184d207c42fc82e30bda0b34163825b067a30ac6948dfd189a03840dd84171101096e00b825a85c709e485541f182fa06d413d827903e2096e20f8421098a0fe41e7838f02dd07c6134820b03e23ffc289816d027a0c6a0f8c17d04ee09e412d826903e20b34171819506ba0d0c2f5894086bb234c434817511ad0b8e0be8269059a09dc13c827504b6) (q (ReplayFast.packedGroup 6 0x440ce81bf1146070408381a51411070604b81af033a06fc45188ab141106fe0ce8011068e06fc18388cb1036065c0fc8a6f1f563bd20dfc11d037307ec083411d831a034c0df801101a6290c08e893a835f06bc06981b912763c14466819d907606720dcc83b020e06bc06981b9037f112c46641b9802206bc069811d823a29f20d7cfd90c7a041c5358433031106b6433879b03f224ca0cec44b020d034e069818d9076041a069c011223a034c0c68fb721d229ba0c6c18d0a0600420a2c2ab0289063679e80d38022061c0698939066e063418b8106831b034c0088337030e24e40ec819f14f2191446540d3a23a004604b883b033a041c06987f5031a28940088982833b025c41d81070fea063451280d309ba057400888b1012e0b6417185b6831b025c515883b020e384438c855f0396034c0868e9881a7025c06988b1124a20ec083818d145a112c7c68a29099a10d45108f690311063604b80d3116220ec08387f507e225ea069c097124a20ec08388ab145503366aa80d31d3203341c7410794ea025c0838935144e047404b8a27118e0cdc04b8107126a289c0ce8a770c7a056c1a18573140a3fc4535807d1bc60622083c1ad033a29dc0ae81af0ce6041c0c68188835f025c5138337033a29dc31e8eb305aa3bfc50241ad833a398c53b419d812e289c88e8a74831b1ef403e8437118d06260c4883b14c5062653381891262259c74c8f4114c1062604b8a23066e06245348a67115605d44618cc5089619cc5324189812e288c88e8a66828f17d40a3416997160f646cf403b8076055a0a6c23502ad05261178190828f37bc1ec8ba28283050443c8147148623e20a3c0971076050443c896f115625c20a2c33d0ba5050604b814102ee05141e8897312e244744b64145812e25b406d82a90636025c4b68327067a364a0a0c83b089625ba096c16d018f02ec7ff40bf836206d40334099826605ba04bc12d017e031c04c8415012e026c0b683830312050204cc0bf0c3a0264063c0bf025a26ac05f812d082a002c2868c62817f067405f812d018e270a0a0c0bf025a0b0c0e0820a8263195416d816e8207007c1a6817681c7023c22640df87ee410206ac4ab001902d62c88343120902ce1a78369049d024e090802480cf019c855813080cf024c0be85a300ce1fca056c4ef013f039428f409382620534098819106920622033c0670c4a024c09886770489024e0338677142e04c2033c19100ce0b24098406780ce005c0be859b02820e4409e816f02be0b84381406d82c2027a033c13100ce065c1644067826243b418d402d805a0bbc63e404d815a0c9a016c02d18ba0bac685402d85ea31ca013c31d16bd00361be86ec800f14ec35b868b03da3e5a002cbe7049634ea000c0011bf2001414882850379001600282bb1bce001401383b3020633040c681f0800b040c66080270766001c002818710c90016003802d1b4600146fd80011bf20aac00685c7003d003601383b3001a23bc7b288ec801b00140168da305560a8c00382e91bf6009c0008df90766007c2f785c9030e217c435842d084e219c43484ad1d4a01ec0068033871e0de2003c0011bf2001c6f3802d052206f2003c3b3005a368c0028dfb004e00046fc804d0066001c0a7834b1baa171c09e81470292222c4b288ae809b0ecc0138303068e0b2a019c2a500660aac1a5847311e500b60028dfb004e00046fc83b306360a146f3802d069a0d0c019c5b5033500b60008df907660a1c625827b1af60a046a7831b03c6009c049853b1be20d746ea4005830e0012003c001000e37e2002c02d1bf600046fc8005000f17cc2f78da3000e37c2002c3b3005a009c0008df9000a066c04282b11b460a140f88de6800b00140008df907661744010402d876600146fd80011bf200b4071838900421e142e8910e805b0ecc0c380051bf6009c0008df90be617bc6f8802d037206fc50a91111bda060c1d183d710ce23044638427096607cc461402d800237e46fd85ef1be217541d9802707aa00b401988850df602242ae8b9e80670f5401383b31b8e02245cf855d02ea21ac2138868805b22a40464005804e0ff4002802d184a000c34e86b70d2600cc0338d2303620f54013806d173e04ec01d807906f100ce1fe8027184a000c34c86a30d3a1a2c01680011bf2001c6d1828500660a1c1408de71896353c026853b069a073a003c1f7000d00ce01380011bf209ec14382811af6312c6a7809106d900b601680011bf237ec6f88005004e0ecc019910f0cc619547ff816f01aa3752019c5ef110e22142198fa1110100b60008df91bf637c40f1899b0bde1b0429383fa800b00046fc800503c6104c741829902ad00160168da300660ff401380011bf23094001869d0d321adc0338d23050209846a78d7b0cb60012033c0311f2d00ce0008df91bf600b46d185f3071637c2016cdfb000237e40168df10bde0e2a016c2a1005a312c00082291bf100b615083fd004e00046fc8c25037a000c34e868b08aa0872013c067000237e40028c2501ba0e9a003c3ed173d00161438c4a80030ecc0198001000a001c0138066800f001400080330766001c013c1fd0431001e00380271b45001e0028001000e00cc2d883b30bfe180419a8203173e0b04612865d0cd237b2013c5e1000a001c01983b3072e) (ReplayFast.packedGroup 6 0x29c2fa808c814f142c2b8403f822206440b18137024e04ac0748111032214bc05387a3047208546458c8106d6160c264802b0c9a169401f8e53025d04de07480c101f504ae0408127832a0446088852f0b0a0d82088c02b0c92138c5668506811b00446318e79011904365618ac500561924283410b870a195207bcacd099103a602280e901de101a074cb8b01da2d1a069c671063e0a42065d07f008900e60b880390b9605b426390f31d1a195201cc23902e200e406980cb01820cca065c239107606440b680cb05a2055c2c281930072034c07b8171021a042c79e804501d202d40e381e481ef0df40d440d381ee034a01cc16d0196055c0c981910b0a130425d823902e200e41bb811106fa050c028411182da08e40b880cb02ae0b4441d8f3d038e04441aa866e8223092c14882851bc104362ab828f01a5042e0c0828b01a7239402240cb82c205c423785cb072a071415c81bc818f071c31e865480bf120c095805e8153079c582408d828e08b2040c3eb045a0042022c0a9021620ec00b80c7008a07c40a781ef010210e40084045818e3a64054883b028a032c19b86fb093e04340c1845301a634fc8748f4d094e05d4309811110e2218c696804511b602342df83e112c904360a2883b0152031c74c83370df6127c00b810b09961854416886908720044040811110c61d0c0dc81d6810305ac4fb808106ed031e00b80c7107607c405481ef0196109c15283e903c1031e00b80cb112e20ec19b8145022e060c05480cb0df6132c4168869087e109c43883e910d502a641d8145026e053c0c380a9021a045c0c186150df2468c43740a98196136c0548127018e05ba093c06704e21632054c65f033605bc0658137029e051419b802b0c7a13140548469024e38340c1882f078a18540e1864d041a2582054c137029e05140c3883b066e032c31e80bb017a02a4309913f23460c8c437815110c5066e32f80bf0216032c31e816f098a066c05d80bd082202a489f837700ee20545038576833704dc0a78145066e032c6ed863d08d2049c0c182ab048d02360c3883b011904de06580bf016e18f4874812d00260024093806714ba0e0432a41278a0a08ac65686548217005c0cd8137022a049c08581f30dbd04de0f98127092a124c24480cb09b604cc09b810b18dd07ce065849509261224241814509b606c40cd811506a6172c0c1814f026e05bc26281f3015202ec19c802b0557193430a8dd883e7051424181b103360d4c0c1849b0b96053c41d8123024e1bec0ba811110c5066e0928377013205b2065c14503e6066c43a87870195066e41d88ef03360d0c0a2833723463bcc16b423b8176055a0f9d11d033507b61e3801083af05d4761885f056221c20dcc01703ae0fc41258017019606e41488dd083af31840eb883b03d6468c4378875093e170a0f5c01707e1075e0cd823b07e20aac0cd862b03da07ac2aa81f3167237d42ba8127107612b47cc81d683e707b40cd81eb0aaa08ec0f9814f197d07ce23586b8831b12a40084145907623b40a288f1031a07cc43982c311ea3e347db84cd0306235c08b8568858706340a283d111e107ce3c080ca831b1e040a288f103e60fc447a818d115a3df43ad80cb1d923c4c439418d8f02051447883f111ea23b463088731f1a3edc266818311ae063469f414591da0b0c38b8e51028a0ab443988ad1e2607ca0a2c5d5028a173c43988ed05861c8437b81f306860b2a161c4451c220b0a165c5d5028a0b2c0f98373066e07ca165c8f103e60ac48768888828b23d40e388ed11e21e040f9843311c20334439814505661c42161c183002210fc75d88d6854b0a940fb81ef089607ea15fc42315da12ba149c293050e064215bc01f0055025e12d8096845308b419783d707ba0b745d24097845217fa026c097009902ce04b80b2829f025c0a7419b812e066a124c09704910aae04b82ca8553025c17642a5812e117a0c7c097031d075e04b81d68547025c15f4299812e145a148c097069d02d604b80b4850b025c2754261812e2c5212cc09709fd093e04b8e0a8497025c1934245812e201a11dc0970ed108de04b831a843b025c51c4219812e25da10bc097145d084e04b89268407025c51b4201812e27d20fdc097146907de04b8a3283e7025c45e41f1812e22e20f7c097116507b604b887a83d7025c45d41e1812e22d20e7c0971479072e04b88fa838f025c34341c1812e24a20dfc097125506e604b8368835f025c52841ad812e29320d2c097148906767068156833309645e741959c1a064206bc331168e2e2c5c080d7174106362d18e0d0315062607a819482ff114c0cc8e76823b130c32941078462094a069c017085500460bf801101a6047444b8936802320ec08e817f14f20044083811d02fe0d0c0698175066e315458e8cbc82ff005c1f880d3831a034c008817f06860cdc0c48ef314e10626069817f00223d3430991a314f905fe069893b02fe290c466417f81a624ec069811d14f6110452f84351cfe062208ec17f112e04720bfc17f034a0674433417f823a06e40088337034a06fc06d81ad032e06bc08e8939093e00440bf8341005618e447e82c50d8a0b7c30a86031b86363c3338aaa82ff06bc0d2891d02fe06fe731811c82ff05fc08381af0896228a0bfc1af034a05fc48e41a5835e))) (q (q (ReplayFast.packedGroup 6 0xcf41548433085207da03fc33d0552085c21f81ce8033130425d84c7093a0084022825b00ea00641b584bb02ce09c4855864d1ca6315a00cc161098e436412d820b02fa0bf413b82c7058a006203ac25b00fe03d403a8d6902da057c1bb832d03620d9c0be402181b6096c040883b0041020606d8237078e0204256878523260afa040c08d01b602040be408d84f209ec71f4081878e136411b806b041e08441c384831dad01ee2dd856c80d708dc107821107d501a6118819080cb1bb40e3811880c712b4008406181ea2f1201fc1890ada00041f5801107ba0f5c5a5825f174900de8548cc480570d041a681ca800b00142c380050b32030a009ce8f0ca90016002800d9ffe065c0b640058176010c52e4001800a00340548063011a00040308069006e347c61e802b0102148c04f826b0806023c06e8013079d00ae0008061001a01a40548037187a023c0028d1f00c600fc1ec840304f600ac692864d079e349c353851d137500de000800d000a00fc032858500d609d413d8081095e0ff46e980371bad01ae032806900c20034002803f00d6011411b80bf01ba028410d82051882143c624406b80d2065c07c406580c20004054800d007e01ac0fa81e709da3aac032406b80c2003403480a90a3e090c0028d770a42018c0aa40698152000401f827900c202340068005010203ac02282c500ce0d42030c03f00c22ed413f803f00c22ed40028c2101522f64006806317ce012c0f3806918460f6c1438c27215a1b0c34a806a80d300340548bd917ce079c025803f00c22ed40028c2100c60a4c613853d039a1b0c34a806900f608da034c0db07b201a204fc06708c101ee10d8c1480c300340728045015e03e4024c1970089000600680050152018c01f800102fa03141ec806104f2027c0244061800205f403080eb0d621bf438283d9080231d403d406184f2081a024c20700922f640be800104ea09ec5f3806103ce1af485640c7858a15d2062cc2104ba347a05fc04501ba09e462340b3830a071c8b680d4801b003427780a9800a00fc1cd808080271f94352400d821a2d1c000803f04ea2dd413d827901522e82002c03f001a00040098045046e00145a3829504ba2d940fe80b2800b00fc009800d000a00fc0098045001a000413a80b384f609e40594005800208dc0be81fd000a0844022809f01d60a1c6118c270f7609b2059c09f168e2e845ba80a98d562d4204fc0e501d62ed2009c03f04b6004a03dc27b00c3309c12e8d248027003401f80130016010402182fd02fa05c483780f3033e00ac2c682af0456107c13b82c5084a00660e3867122da095a009c00d0026006403083c10a624364063802a80c33ffc74781310b19006673b83bb1ffa019c737810a8027003401f8013003203cc0cf83591cf205f47df84250caa09ec13440199ad20e4c7068b0c8027003401f802b1c1a005c86c83a9094a0ebc0be80c71c7a05bc04d815f0456193c162916a801b14b4046801308a600340548c8100f613bc0308e81013e26c4015864d0032399204fc3b10022165404f407b807e01ec056c2c5058102a603d800d002614b401f83b50346019a04fc3dd018901ee046803f046e003400984530a5a01ec706806700c2108c1b58c8104d63a040ae8e53015202cc12c809f05060c5410d85dd0189027e277809f008902a6009803f015201140068e0d015902a631e8287050619b4053c64d1e9901ee03d803f011a0034009852d014e0ed40e48066814f18f426d84530a5a0a84211836b1902463c740817705ca05640ae8e0d05322f541c6871e80f70234042400d80260234296803f036a161458483a9002201ec022844904ee09ec006808480f7004c01f827908a6036c015864904ea09ec16282c10a0e2b640748ae115762cdc0718b06802714b40098e77077e0ee4005807a80cb34ec1218be680c32b6458b824315ed004e053803f05fe029c03281610a0a057c1d6803f00260a0403381b106ee3a7440f828700c1004e0538065011a00ac1d6803f0026137c05481b101be0dda054c06502c201ee282806680cb02340158649007e3834204847d00560ff41ea8067036a09e41278e91090a115c5618af515ae2b7c1f7836f01520192009c0bf011a029c0158649075a10241fe83d5007e04440da82790b0a01ec0098e0d08fa035c2648ac515b22b8457b81bb00c9035e242845715862bd406b83ef06de265c054c5450151044609380a6802712ec26083ad081201ec00988310b4902fe04680a700560eb401f80bf0c92004c08881279c1a019a088c1b504f20ddc0748e91166a105c56f40e9966e105c57040138b36004c06f822b00cd037e1e58649075a14b40e281fd103e1204030907b038d02fe01583ad081200fc03dc35f046e12a426b859b0c9202fc06b85a501be01ec282821100cd035e2428457073e0fba053c08d0a5a00fc211850b19022c2489889b70b0609ac804802b0c9a029c2ee80c51d2e086c39640a7814e46bc01040a789be020a046c25b007f00fc046808102ae04d44e1408d833a00fe08881911c1a00fc088819106fe030a01fc12b022206442978239024e00fc0468581073a00442b08c80811b05a405383d9168e08f45c0403f825614dc0888127007e00440b4808d03c6035c1ec80a7984208f46bb408d807e04ac08881910a5e) (ReplayFast.packedGroup 6 0x112001c0031952001c0768bce800f000c11c804501e2013c2dc400381d6096c0038b5d00062f3c079802904f2327c06f809101ca099c0518c950d3a1a6417d869319a2148c13f8c971ee2011c02580ab19aa14fc179400381d6096c0068cd30bc633440038b5d198a2f3c0b88fa304be101420780e500061a7437e86b1199e010471e852719ae3a2c17b8c94800f03ac6628bcf000e334c12f80e8800f2f3c0718c3b011e167c64a80370062098c0518c9f0d3a00d466a8281192e001c668853f0c5a32ea075c0f70892110c22584e9086e03ac54081ed1f46366c0d540eb998a3cf45e78fa3035635a420680eb04f22d7464f804f010e0cac06c904319990206040804482132cfc5ab80ed0089002e0058044820f078c01c410382f617fc00640a181ce022a008c0a100320042080c1ed0785022e0c684e480a3014424b808b010d03fe79d86f881fb14c405640cb81d2032a07dc055092d03e60f5800c81ef096c00640f59d06055a06dc1ed08410036156800c8117036c04540d981b60362022c101008903ce07c804481e303f4022408181020112074c23f00890326064804481cf067c02240e582f20112039c07300890306060804480e301c402240e381e20112070ca430089037e0cc8cc481bb000409640d7816e0d62003c1e9000d035600082b2818f000411d40c58002161a061c00105a102fe05b840e817b000410f40b98ca602de00080ba803b000400e40b18002064a045c3d5011502be1ea83b8815b0f541df40a987aa15d2008c3ef002102861f38010813f0ec4008409b87520042046c3ad002102261f18010810f0f84008408587be0042041c56b00210206043801080ff1584008407d8756004203dc567002101e61f2801080ef129400840558796004200fc1f90089003600f8001010a18f441d800d0a36063a00fc085003e19d4006401f810a020c00f805500020a5c03ac6e3059d007e00b80010c7a03fc23685cd003d01560df8337056d007e000830921410036042800d0c7a00040d78245003e05cc03e807702ea02f40b680bb0532184c262841100aa0e8405c81a4801b0214000807d003e01dc05d800d008a01d47d0816480eb005c000863d017a02dc0b887330cf201d203bc07d003e01dc167818e80ef13343718a9302ea43a203ac01f02ee040c173406b80d62d240708b5280d703940758bb6807f0a2c01dc0e7004303ec022401b936e39e402181b1057a006c010820d102a0de2010c019008605fc4db8e790a6a006c01091290c2e0af425281b10076054c40a848f024200940de80011c9208cc31e86470b5e0e7c1138549007d00ee00d803b00c312ec0b7403b803206c4021817f136e39e415e801b2252008401d85b303fe01840de8617094a259403a858b0a8e01aa03ac0190362010c0bf89b71cf20af400d9129004200ec2d981ff00c217fc12a4061837a0004850806109b6162c332806b8e26094a030c107079218a42a7403f8bfa0994042403b936e39e40d88470804344a430b81b1000209cc25282bd04de0e7c750401b822e26da00cc03d142a01e400c813b021e005c6b48024803300f450a8079002e0de2000c0190002055c27a806b00760ba409d906f06f2195403b8533038900660358001041200642c2822b01360abc000806b0c920c8412680f6803300040c8832100d5002e5ab80eb178d001625e817f0815000641d8019002200040228449088e096c03e4001803609e400580f900160004002825b003200440cf802100fa10e419e81fa804310ec222833d03ed002e005801b0b0a03d42a8401b8036002c00c80110042148c296803f01ea0b2201fc001007e01841ec8d2f0482361a030c5f1000100fe2c480008043001400584230036096c640858300323f1c212819f0591006e162800b000a096c2978c810b06108c00c8fc7084a067c2ec400b800a0064008800b02fa39e41cd80610451002e13d801b000a006412d800b070a195429982c50385006e03a8019004200fa005c1b50016006c058819f1ad101d60da800504b6006403a8655161a130c005801b04f6116c7e383bd0162128c2e086bb00f6020a03ac00500321d3c7df8465113601ae19d8000800b00640028e6f00d6042c7ff84130f7e05ba035c06b000a00640338075041e019c0088e0d045101d603382c1082501ae00c802184b6031a002c25b0042131c261801906be00140b6806b01ea0a8c19c800080d7019c13d8fc68043096c00c802100d600041af800500ce09e403a833d054501d62ac83f307fd01ae07a816c8043166c0108005058e019a010c4c50136103405680668033008400c8e0d00d5006600c806709f601d47e4822a80eb00642c685a900ce06d42048505013601d4242848b07920f3203ac019004208dc2c6806709f609e42d184090a0a09ec13a82770b520114040807509ba123c24684b901a6042203ac0670a0a026c13d82750b5206d411b8075011201fa040c65f0e66022404d81b500fe0e7c03a824f06ad01fe0da825707de153c1ce8e4a80eb0e7c2b284570799008600c800500ce13ec0cb855080330084022807500320e6c70683ea803300840228075003205b4079808102fa01fc046809c80ff00840228075003205b4079825b00fd0206010804504b602042c1807e81033204257882280ff000486c8fcb00fe)) (q (ReplayFast.packedGroup 6 0x6c69f8f4d022e129c8a38617000e000a00dc00500ea004a00cc0050026006400580f904421c3a00cc00b003203e44aa401980260cdc009800b104d004e0058013000a006400484410425006600280f70016006412490e9020e1b8c04a82191f1a4064014821c80331104004c00101ee002402480f70472172c00c80cb0b55006602480f70072172c11c80730b55005604080388027070400281f700de06b2008c5d50061003e2ea8044801b1754011400b83b20032004c0c30019001e2de800c8007001c005825b001a0944074801b0892110c22580030a5a149c03e898f0032009a001c00704b6003407484490012000c0078023078207b403b8010801f001c00782790036019a001c00704b6003c1418251002a004c0014015802a001c007828304f2002c004825b04a203a4010866d008600d40068449011201e400e8377098212ec0b3805700b6182c0a9830d22b9007604c801c8043001c12d800f05060944009401d808605bc09e810f20023c1a00ac00704b600340748449010a003c13c801b0986106c033802280270c64059400f801e20ec003825b001a09440748449086e112c06d81cf1292265c8c48aa2801f1fbc003400b800e096c006825101d209fc13e844901b6002c00990b91076003a009c00704fe096c00680e90892036c13a81b30012076c41d802300da00ca007c00d089610dc0e7804b068201aa005c00704fe096c00680e90892036c13e81b300120a840ef81dd0016048c094400b801a112c21b883b039e25244bf804a8013001c074825b001a0104224808d001207b48ad841a8013112c21b844310762a02003c01b000e0024005803d00560e92005c01b000e0024005800f03ba005403d8037002500560f1824b1661004e004807b000e078c00584fd0036003c0ee80130a96077c2a68501092e0644180810506f1004e00d845906020642007c01b074a040c05b80188017002400381e300f6006c034800b0f960e94284800f006e04e400980170341004e24b8051010e0f4c01780c90ff5003e03d824b0622189c3fe83648017001c0f1807b003601a40d983650016189c02c90b90075002e00d80070012002c007800d00f601a40d9836508ae040c0f180150026017408c80bb073a193400c86110616034200ac00d007e0192007c00d03c6135c2468b3100ca0c3c125400b802a002600381e300f6006c0348009003a2d841e0802f08a60224042800f001606cc1b28021005a123c189805f137208bc86181a6805b06cc22981e31d623b64560824b061601343084021885e1834303824b05e1002e0f180850112006c0348abf03ca2bcc17481a706ca0e74117800b092e181c32a400b957e12540058092801f002403d801d005e2d8441d800703c6006c280800e803b001c0f1801b003a0534054401d8036001c0f1807b003a05342b7401d80f208e400d883b000e078c03d800f8a8a01fc0f280530165002641d800703c601ec00d800f007a00ac0ab805303ca17d40594007800e040c0048015001a029c08c4015803a040a004c02101060a6c003810300f61ff414f822f003601a400a8039011e00b483782cd008e02bc1e08009003a003408c81c7031a039c00881ed01b1011e05d8102805b001c081801b00c1005600d822311920892003c02101060a6c3fe829f045e001c060838f000e01240b84007811e0084041829b045e0a7c3fe807b003601a404b802d010a013c22980070136027c00a8025019e015c0238091091a1504217805506ea059c78b409188a6118c02d404f810a006c0ab804f00c3031c898404f80f6006c0ab915b0836036400480bb078100b600d8157011e0084041829b045e0a7c03d802d015e024411a854310ed00b603d802101060a7c14d822f011e025c00d87fd00d2013c030906f1e2e05bc262805501b2106c24984910a86169c069802c80ab114c02b805b208e0df4217862e809f010402a4007876e013c003409788fe02242538091815e02b47dc800901b1023e7d7808380a6006400d80c680a7006c0c8828f0075008600d802b004200fe1448190805700f401f8190804300ac0d9801b03220a2c010837900a600ea010c01b029206cc01081d3071d008600d81910516055c0a481b30072020c0108053023602f2041c13b00d500ae19f8faf010607740ea802b0281020e19f81b300f6006c0348083016a0744148408386fa0dea03dc52d0a4e040a02ac005005d005600a811306f1006e002801a806318f433a80308087010c3f6404b886e112c5084047813a421c0de4045801a0b4c225833703ed010e02186be806b06dc0da87ed006a010e19583291ad500d60db81b50d7e1fb2011c00d05a610dc0114013831a128c0564005816e011400280bf023a004c2b18034802702dc022800509fa13c412d86a10379001605b8013008a02dc00b8005018a02fc1fa825301fa010c0c54005808a005c002807b01060e7405c80358bf6011a002c045016e096c0818001002e15a406e80c7081e06f404b8005096e0fdc1468034808f02dc07a80c4808b02dc7ff816f081e3fb406280a500c602dc2078fed01ae0314298861b0c0e3e8c7ff816f026602941fb84bd01aa093c00b849700aa0e3a01bc063094e02b201ac13f02760e3c14e800a80633adc43b4029a1da0802005c12501f5001e084800b01de) (ReplayFast.packedGroup 4 0xe000c00680011ad205b40b8815f022a005c0028024800f000c0068048800b01c406540038006002c00380e1000a001c004800100290026001800b0012004a005c003000e039c005919b0051002e00180070142006407080310041000e00380e100160074005802d0036001c00180a10056004431d802e801700b441d800f004e001c00f8b2f0045000e15d80b10cea001c07380a10016000c668402d800e00cc01680228067268c00e8007009203fa016c017003d0056074801480230d14016802a800700440014005800a0922018d19f000500be2508002805b0014130402b800a251a014c0050439009e0028a8e8047001404a4021800a084a00ec0051289006e0028940803300141014013800a07da007c0051049003622180028017154c0014009888a000a003c003000a001c22584430012061c41d894103ee283408f82b51ec5002641d8009000a000c22481010019002641d8003000a112c22182a7000a07dc88e8a8e800f000c224806300060014224808b002e003c5738003000a110c22581f7056a112400681ed019a2504322815b15220e3446d8a0c80070ab40098019066e0014001801301f2001c4a2814b12b5001e00280f9000600240098f650ddd000e00b800b0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25089 : (runProg 6 (evenMask 217) (s25089,get4 s25089 0) p25089).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1.H4 := by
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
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
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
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
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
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
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h26 h28 h29 h40 h64 h70 h76 h78 h87 h90 h94 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u93 := (R u29 Z1466 29)
  have u104 := (R u40 Z2049 40)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s25089 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4568,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1018,Z5671,Z1018,Z1018⟩,⟨(R u40 Z1955 40),(R (R Z6972 u28 28) u70 70),(R u40 Z1955 40),(R u40 Z1955 40)⟩,⟨(R Z2890 u104 104),Z7843,(R Z2890 u104 104),(R Z2890 u104 104)⟩⟩,⟨⟨(R u76 Z182 76),Z4792,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u87 Z1181 87),Z5818,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u107 Z2229 107),(R Z7263 u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u126 Z3305 126)⟩,⟨⟨(R (R Z405 u70 70) u104 104),Z5204,(R (R Z405 u70 70) u104 104),(R (R Z405 u70 70) u104 104)⟩,⟨(R (R u26 Z1330 26) u28 28),Z6356,(R (R u26 Z1330 26) u28 28),(R (R u26 Z1330 26) u28 28)⟩,⟨(R u113 Z2514 113),Z7429,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3641⟩,⟨⟨Z774,(R Z5379 u124 124),Z774,Z774⟩,⟨Z1661,(R Z6809 u94 94),Z1661,Z1661⟩,⟨(R u113 Z2712 113),(R (R Z7604 u64 64) u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩,(R Z4038 u124 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4626,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1036,Z5753,Z1036,Z1036⟩,⟨(R Z2047 u104 104),(R (R Z7002 u70 70) u94 94),(R Z2047 u104 104),(R Z2047 u104 104)⟩,(R u43 Z3009 43)⟩,⟨⟨Z263,Z4839,Z263,Z263⟩,⟨Z1201,Z5843,Z1201,Z1201⟩,⟨(R u43 Z2250 43),(R Z7332 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3380⟩,⟨⟨(R u107 (R u76 Z542 76) 107),Z5254,(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R u76 Z1445 76),Z6438,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u49 Z2532 49),(R Z7456 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3764⟩,⟨⟨(R u78 Z819 78),(R Z5409 u124 124),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1731,(R Z6853 u94 94),Z1731,Z1731⟩,⟨Z2772,(R Z7655 u94 94),Z2772,Z2772⟩,Z4226⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4680,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1100,Z5773,Z1100,Z1100⟩,⟨(R u40 Z2064 40),(R Z7086 u94 94),(R u40 Z2064 40),(R u40 Z2064 40)⟩,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨(R u87 Z332 87),Z4868,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1231 87),(R Z5992 u28 28),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u109 Z2324 109),(R (R Z7366 u16 16) u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3501⟩,⟨⟨(R u76 Z605 76),Z5287,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u29 Z1573 29),(R Z6716 u70 70),(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u113 Z2603 113),(R Z7511 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3859⟩,⟨⟨(R Z930 u90 90),Z5473,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1782,(R (R Z6908 u70 70) u94 94),Z1782,Z1782⟩,⟨Z2819,(R Z7702 u94 94),Z2819,Z2819⟩,Z4296⟩⟩,⟨⟨⟨Z139,Z4769,Z139,Z139⟩,⟨Z1122,Z5796,Z1122,Z1122⟩,⟨Z2178,(R Z7201 u64 64),Z2178,Z2178⟩,Z3238⟩,⟨⟨(R u40 Z357 40),(R Z4886 u124 124),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R (R Z1301 u90 90) u93 93),(R Z6136 u94 94),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7406,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3572⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z5320,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u87 Z1615 87),Z6781,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨Z2660,(R Z7577 u64 64),Z2660,Z2660⟩,Z3984⟩,⟨⟨Z986,Z5495,Z986,Z986⟩,⟨Z1867,(R Z6942 u70 70),Z1867,Z1867⟩,⟨(R u40 Z2850 40),(R (R Z7747 u28 28) u64 64),(R u40 Z2850 40),(R u40 Z2850 40)⟩,Z4480⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4576,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1024,(R Z5677 u124 124),Z1024,Z1024⟩,⟨Z1975,(R Z6977 u70 70),Z1975,Z1975⟩,(R u113 Z2928 113)⟩,⟨⟨(R u76 Z187 76),(R Z4796 u124 124),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u87 Z1185 87),(R Z5825 u124 124),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u107 Z2234 107),(R Z7295 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3319⟩,⟨⟨(R u65 Z440 65),Z5212,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1387,Z6384,Z1387,Z1387⟩,⟨(R u113 Z2518 113),(R Z7435 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3708⟩,⟨⟨(R u78 Z805 78),Z5385,(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1671,(R Z6819 u28 28),Z1671,Z1671⟩,⟨(R u113 Z2719 113),Z7623,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4047⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4636,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1041,Z5757,Z1041,Z1041⟩,⟨(R u40 Z2052 40),(R (R Z7007 u70 70) u94 94),(R u40 Z2052 40),(R u40 Z2052 40)⟩,(R u107 Z3042 107)⟩,⟨⟨(R Z271 u14 14),Z4844,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1215,Z5853,Z1215,Z1215⟩,⟨(R u107 Z2273 107),(R (R Z7342 u16 16) u64 64),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3388⟩,⟨⟨(R u107 Z551 107),Z5272,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u29 Z1467 29),(R Z6458 u94 94),(R u29 Z1467 29),(R u29 Z1467 29)⟩,⟨(R u113 Z2552 113),(R (R Z7460 u64 64) u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3800⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5449,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1768,Z6875,Z1768,Z1768⟩,⟨(R u126 Z2777 126),(R Z7666 u64 64),(R u126 Z2777 126),(R u126 Z2777 126)⟩,Z4234⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4694,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1104,Z5778,Z1104,Z1104⟩,⟨(R u40 Z2068 40),(R Z7140 u94 94),(R u40 Z2068 40),(R u40 Z2068 40)⟩,(R u126 Z3186 126)⟩,⟨⟨(R u87 Z336 87),Z4872,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1235 87),(R Z6028 u64 64),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z7373 u16 16),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,Z3517⟩,⟨⟨(R u76 Z610 76),Z5293,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1579,(R Z6723 u70 70),Z1579,Z1579⟩,⟨(R u113 Z2614 113),Z7520,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3863⟩,⟨⟨(R Z934 u90 90),Z5477,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u107 Z1818 107),(R (R (R Z6923 u16 16) u70 70) u94 94),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u87 Z2823 87),Z7708,(R u87 Z2823 87),(R u87 Z2823 87)⟩,Z4324⟩⟩,⟨⟨⟨Z164,Z4776,Z164,Z164⟩,⟨(R (R Z1142 u70 70) u94 94),Z5801,(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨(R Z2202 u110 110),(R Z7218 u94 94),(R Z2202 u110 110),(R Z2202 u110 110)⟩,Z3258⟩,⟨⟨Z365,Z4893,Z365,Z365⟩,⟨(R u26 Z1312 26),(R (R Z6290 u16 16) u64 64),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R (R Z2485 u104 104) u110 110),Z7411,(R (R Z2485 u104 104) u110 110),(R (R Z2485 u104 104) u110 110)⟩,Z3579⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u110 110),(R Z5324 u124 124),(R (R u78 (R Z719 u70 70) 78) u110 110),(R (R u78 (R Z719 u70 70) 78) u110 110)⟩,⟨(R Z1621 u93 93),Z6788,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨Z2670,Z7584,Z2670,Z2670⟩,Z4010⟩,⟨⟨Z993,(R Z5500 u124 124),Z993,Z993⟩,⟨(R Z1885 u104 104),(R Z6959 u70 70),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R u40 Z2859 40),(R (R Z7775 u64 64) u94 94),(R u40 Z2859 40),(R u40 Z2859 40)⟩,Z4490⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4588,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1028,Z5688,Z1028,Z1028⟩,⟨(R (R Z1994 u70 70) u110 110),(R (R Z6982 u28 28) u70 70),(R (R Z1994 u70 70) u110 110),(R (R Z1994 u70 70) u110 110)⟩,Z2942⟩,⟨⟨(R u1 Z200 1),Z4804,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1189 87),Z5831,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u107 Z2238 107),(R Z7303 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3352⟩,⟨⟨(R u76 Z489 76),Z5216,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1393,Z6406,Z1393,Z1393⟩,⟨(R u49 Z2523 49),(R (R Z7444 u28 28) u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3735⟩,⟨⟨(R u76 Z810 76),Z5393,(R u76 Z810 76),(R u76 Z810 76)⟩,⟨(R Z1675 u94 94),(R Z6830 u94 94),(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨Z2734,Z7641,Z2734,Z2734⟩,Z4196⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4654,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 Z1072 87),Z5762,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u40 Z2056 40),(R Z7031 u70 70),(R u40 Z2056 40),(R u40 Z2056 40)⟩,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨Z309,Z4859,Z309,Z309⟩,⟨Z1219,(R Z5863 u124 124),Z1219,Z1219⟩,⟨(R u45 Z2301 45),(R (R (R Z7353 u16 16) u28 28) u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3467⟩,⟨⟨(R u107 Z558 107),Z5278,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u29 Z1487 29),(R Z6552 u28 28),(R u29 Z1487 29),(R u29 Z1487 29)⟩,⟨(R u113 Z2556 113),Z7479,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3816⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5464,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1772,(R Z6888 u70 70),Z1772,Z1772⟩,⟨Z2787,Z7682,Z2787,Z2787⟩,(R Z4242 u124 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4706,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1108,(R Z5783 u124 124),Z1108,Z1108⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z7177 u16 16),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩,⟨⟨(R u87 Z343 87),Z4877,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1239,(R Z6052 u70 70),Z1239,Z1239⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7391 u16 16) u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3525⟩,⟨⟨(R u76 Z614 76),Z5303,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨(R u29 Z1588 29),(R Z6739 u94 94),(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨Z2628,(R (R Z7538 u64 64) u94 94),Z2628,Z2628⟩,Z3875⟩,⟨⟨(R u87 Z967 87),Z5483,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u107 Z1830 107),(R Z6933 u70 70),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u87 Z2833 87),(R (R Z7733 u28 28) u94 94),(R u87 Z2833 87),(R u87 Z2833 87)⟩,Z4346⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4780,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R (R Z1146 u70 70) u94 94),Z5806,(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨(R u43 Z2213 43),(R Z7239 u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3263⟩,⟨⟨Z385,(R Z4898 u124 124),Z385,Z385⟩,⟨(R u26 Z1316 26),Z6304,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u113 Z2506 113),Z7415,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3614⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110),(R Z5360 u124 124),(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110),(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),Z6794,(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨Z2677,(R Z7595 u28 28),Z2677,Z2677⟩,Z4023⟩,⟨⟨Z1001,(R Z5507 u124 124),Z1001,Z1001⟩,⟨(R Z1889 u104 104),(R Z6963 u70 70),(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨Z2873,(R Z7787 u94 94),Z2873,Z2873⟩,Z4500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4608,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1032,(R Z5699 u124 124),Z1032,Z1032⟩,⟨Z2038,(R (R Z6997 u28 28) u70 70),Z2038,Z2038⟩,(R u126 Z2989 126)⟩,⟨⟨(R u65 Z233 65),Z4808,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1194 87),Z5838,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u43 Z2243 43),(R Z7320 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3372⟩,⟨⟨(R u76 Z500 76),Z5221,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1409,Z6418,Z1409,Z1409⟩,⟨(R u49 Z2528 49),(R Z7451 u28 28),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3759⟩,⟨⟨(R u78 (R u76 Z815 76) 78),Z5402,(R u78 (R u76 Z815 76) 78),(R u78 (R u76 Z815 76) 78)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z6847 u28 28) u64 64),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u126 Z2762 126),(R Z7650 u28 28),(R u126 Z2762 126),(R u126 Z2762 126)⟩,Z4216⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4672,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1096,Z5767,Z1096,Z1096⟩,⟨(R u40 Z2060 40),(R Z7064 u16 16),(R u40 Z2060 40),(R u40 Z2060 40)⟩,Z3105⟩,⟨⟨Z328,Z4863,Z328,Z328⟩,⟨(R Z1225 u23 23),Z5972,(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨(R u109 Z2320 109),(R (R Z7360 u16 16) u28 28),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3495⟩,⟨⟨(R u76 Z599 76),(R Z5282 u124 124),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u29 Z1521 29),(R Z6594 u94 94),(R u29 Z1521 29),(R u29 Z1521 29)⟩,⟨(R u49 Z2576 49),(R Z7488 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3825⟩,⟨⟨Z883,Z5468,Z883,Z883⟩,⟨Z1778,(R Z6897 u70 70),Z1778,Z1778⟩,⟨(R Z2812 u23 23),(R Z7695 u28 28),(R Z2812 u23 23),(R Z2812 u23 23)⟩,Z4266⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4718,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1112,Z5790,Z1112,Z1112⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7192 u28 28),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3211⟩,⟨⟨Z348,Z4882,Z348,Z348⟩,⟨Z1247,(R (R Z6068 u70 70) u94 94),Z1247,Z1247⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7399,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3550⟩,⟨⟨Z618,Z5309,Z618,Z618⟩,⟨Z1605,(R (R Z6769 u16 16) u28 28),Z1605,Z1605⟩,⟨Z2648,(R Z7569 u94 94),Z2648,Z2648⟩,Z3883⟩,⟨⟨Z971,Z5488,Z971,Z971⟩,⟨(R u40 Z1850 40),(R (R Z6937 u70 70) u94 94),(R u40 Z1850 40),(R u40 Z1850 40)⟩,⟨(R u40 Z2843 40),(R (R Z7739 u28 28) u94 94),(R u40 Z2843 40),(R u40 Z2843 40)⟩,Z4354⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4787,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u87 Z1177 87),(R Z5811 u124 124),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u43 Z2225 43),(R (R Z7248 u28 28) u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3298⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z5196,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R u26 Z1326 26),Z6332,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u113 Z2510 113),(R Z7422 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3620⟩,⟨⟨(R Z749 u16 16),Z5375,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1656,Z6802,Z1656,Z1656⟩,⟨(R u49 Z2682 49),(R Z7600 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4031⟩,⟨⟨(R Z1011 u28 28),Z5666,(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨(R u109 Z1931 109),(R Z6968 u70 70),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2881,(R Z7791 u94 94),Z2881,Z2881⟩,Z4558⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4570,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1019,Z5674,Z1019,Z1019⟩,⟨(R u40 Z1956 40),(R (R Z6973 u70 70) u94 94),(R u40 Z1956 40),(R u40 Z1956 40)⟩,⟨(R Z2891 u104 104),(R Z7845 u64 64),(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨(R u76 Z184 76),Z4793,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u87 Z1182 87),Z5819,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u107 Z2230 107),(R (R Z7264 u64 64) u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u1 Z414 1),(R Z5205 u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1360,(R Z6364 u28 28),Z1360,Z1360⟩,⟨(R u113 Z2515 113),Z7430,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3690⟩,⟨⟨Z775,Z5381,Z775,Z775⟩,⟨Z1668,Z6811,Z1668,Z1668⟩,⟨(R u113 Z2713 113),Z7608,(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R Z4039 u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4628,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1037,Z5754,Z1037,Z1037⟩,⟨Z2048,(R (R Z7004 u70 70) u94 94),Z2048,Z2048⟩,(R u43 Z3018 43)⟩,⟨⟨(R Z268 u14 14),Z4840,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1212,(R Z5844 u124 124),Z1212,Z1212⟩,⟨(R u107 Z2269 107),(R (R Z7334 u16 16) u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3382⟩,⟨⟨(R u107 (R u76 Z545 76) 107),Z5257,(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨(R u76 Z1447 76),Z6442,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u113 Z2549 113),(R Z7457 u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3793⟩,⟨⟨(R u76 Z820 76),Z5411,(R u76 Z820 76),(R u76 Z820 76)⟩,⟨Z1742,(R (R Z6855 u64 64) u94 94),Z1742,Z1742⟩,⟨(R u126 Z2774 126),(R Z7656 u94 94),(R u126 Z2774 126),(R u126 Z2774 126)⟩,Z4228⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4682 u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1101,Z5774,Z1101,Z1101⟩,⟨(R u40 Z2065 40),(R Z7098 u94 94),(R u40 Z2065 40),(R u40 Z2065 40)⟩,(R u109 Z3143 109)⟩,⟨⟨Z333,Z4869,Z333,Z333⟩,⟨(R u87 Z1232 87),(R Z5994 u94 94),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u109 Z2325 109),(R (R Z7368 u16 16) u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3505⟩,⟨⟨(R u76 Z606 76),Z5288,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u29 Z1575 29),(R Z6718 u70 70),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u113 Z2604 113),(R Z7512 u28 28),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3860⟩,⟨⟨(R Z931 u90 90),Z5474,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1784,(R (R Z6917 u16 16) u70 70),Z1784,Z1784⟩,⟨(R u87 Z2820 87),(R Z7703 u94 94),(R u87 Z2820 87),(R u87 Z2820 87)⟩,Z4298⟩⟩,⟨⟨⟨Z141,Z4772,Z141,Z141⟩,⟨Z1125,Z5797,Z1125,Z1125⟩,⟨Z2179,Z7204,Z2179,Z2179⟩,Z3239⟩,⟨⟨Z359,Z4889,Z359,Z359⟩,⟨(R (R Z1302 u90 90) u93 93),Z6140,(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨(R (R Z2482 u104 104) u110 110),Z7407,(R (R Z2482 u104 104) u110 110),(R (R Z2482 u104 104) u110 110)⟩,Z3574⟩,⟨⟨(R u109 Z657 109),Z5321,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u87 Z1616 87),(R Z6783 u28 28),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨Z2661,(R Z7578 u28 28),Z2661,Z2661⟩,Z4002⟩,⟨⟨Z989,(R Z5496 u124 124),Z989,Z989⟩,⟨Z1877,(R Z6943 u70 70),Z1877,Z1877⟩,⟨(R u40 Z2852 40),(R (R Z7753 u28 28) u64 64),(R u40 Z2852 40),(R u40 Z2852 40)⟩,Z4482⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4578 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1025,Z5681,Z1025,Z1025⟩,⟨(R (R Z1990 u104 104) u110 110),(R Z6978 u70 70),(R (R Z1990 u104 104) u110 110),(R (R Z1990 u104 104) u110 110)⟩,(R u113 Z2930 113)⟩,⟨⟨Z190,Z4798,Z190,Z190⟩,⟨(R u87 Z1186 87),Z5827,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u107 Z2235 107),(R Z7296 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3322⟩,⟨⟨(R u65 Z446 65),Z5213,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1388,(R Z6400 u64 64),Z1388,Z1388⟩,⟨(R u113 Z2519 113),Z7436,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3713⟩,⟨⟨(R u78 Z806 78),Z5386,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R Z1672 u94 94),(R Z6820 u94 94),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u113 Z2720 113),(R Z7629 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4048⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4640 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1042,(R Z5758 u124 124),Z1042,Z1042⟩,⟨(R u40 Z2053 40),(R (R (R Z7008 u64 64) u70 70) u94 94),(R u40 Z2053 40),(R u40 Z2053 40)⟩,(R u107 Z3044 107)⟩,⟨⟨(R Z272 u14 14),Z4845,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1216,Z5856,Z1216,Z1216⟩,⟨(R u107 (R u76 Z2275 76) 107),(R (R Z7343 u16 16) u28 28),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,Z3390⟩,⟨⟨(R u107 Z554 107),Z5273,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u29 Z1468 29),(R Z6460 u94 94),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2553 113),Z7464,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3810⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5450,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1769,(R Z6883 u64 64),Z1769,Z1769⟩,⟨(R u126 Z2778 126),Z7678,(R u126 Z2778 126),(R u126 Z2778 126)⟩,Z4236⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4696,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1105,Z5779,Z1105,Z1105⟩,⟨(R u40 Z2069 40),(R Z7141 u94 94),(R u40 Z2069 40),(R u40 Z2069 40)⟩,(R u126 Z3189 126)⟩,⟨⟨(R u87 Z340 87),(R Z4873 u124 124),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1236 87),(R Z6042 u70 70),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u45 Z2330 45),(R Z7374 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3519⟩,⟨⟨(R u76 Z611 76),Z5294,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1582,(R Z6724 u70 70),Z1582,Z1582⟩,⟨(R u113 Z2616 113),(R (R Z7522 u28 28) u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3864⟩,⟨⟨Z936,(R Z5478 u124 124),Z936,Z936⟩,⟨(R u107 Z1819 107),(R (R Z6924 u16 16) u70 70),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u87 Z2828 87),Z7710,(R u87 Z2828 87),(R u87 Z2828 87)⟩,Z4330⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4777,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1143 u94 94),Z5802,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R Z2203 u110 110),(R Z7228 u28 28),(R Z2203 u110 110),(R Z2203 u110 110)⟩,Z3260⟩,⟨⟨(R u40 Z366 40),Z4894,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u26 Z1313 26),Z6296,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u49 Z2490 49),Z7412,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3589⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),Z5326,(R (R (R u78 Z720 78) u94 94) u110 110),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨Z1625,Z6789,Z1625,Z1625⟩,⟨Z2673,(R Z7587 u64 64),Z2673,Z2673⟩,Z4011⟩,⟨⟨Z995,Z5502,Z995,Z995⟩,⟨(R Z1886 u104 104),(R Z6960 u70 70),(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨Z2867,(R Z7777 u94 94),Z2867,Z2867⟩,Z4494⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4592,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1029,Z5693,Z1029,Z1029⟩,⟨(R (R (R Z1995 u70 70) u104 104) u110 110),(R (R Z6983 u70 70) u94 94),(R (R (R Z1995 u70 70) u104 104) u110 110),(R (R (R Z1995 u70 70) u104 104) u110 110)⟩,Z2946⟩,⟨⟨(R u1 Z206 1),Z4805,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1190 87),(R Z5832 u124 124),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u107 Z2239 107),(R Z7305 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3353⟩,⟨⟨(R u78 Z492 78),Z5217,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1394,(R Z6410 u28 28),Z1394,Z1394⟩,⟨(R u49 Z2525 49),(R Z7445 u28 28),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3739⟩,⟨⟨Z812,(R Z5394 u124 124),Z812,Z812⟩,⟨(R Z1677 u94 94),Z6834,(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨Z2750,(R (R Z7643 u28 28) u94 94),Z2750,Z2750⟩,Z4206⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4656,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1078,Z5763,Z1078,Z1078⟩,⟨(R u40 Z2057 40),(R (R Z7033 u64 64) u70 70),(R u40 Z2057 40),(R u40 Z2057 40)⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨(R Z321 u23 23),Z4860,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1220,Z5865,Z1220,Z1220⟩,⟨(R u45 Z2311 45),(R (R Z7354 u16 16) u28 28),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3488⟩,⟨⟨(R u76 Z592 76),Z5279,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u29 Z1489 29),(R Z6588 u94 94),(R u29 Z1489 29),(R u29 Z1489 29)⟩,⟨(R u113 Z2557 113),Z7480,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3817⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5465,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1774,(R Z6889 u70 70),Z1774,Z1774⟩,⟨Z2795,(R Z7684 u64 64),Z2795,Z2795⟩,(R Z4244 u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4708,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1109,Z5785,Z1109,Z1109⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7178 u16 16) u28 28),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩,⟨⟨Z344,Z4878,Z344,Z344⟩,⟨Z1241,(R Z6054 u70 70),Z1241,Z1241⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7394 u16 16) u64 64),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3545⟩,⟨⟨(R u76 Z615 76),(R Z5304 u124 124),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1591,Z6740,Z1591,Z1591⟩,⟨Z2645,Z7557,Z2645,Z2645⟩,Z3880⟩,⟨⟨(R u87 Z968 87),Z5484,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1833,(R Z6934 u70 70),Z1833,Z1833⟩,⟨Z2834,(R (R Z7734 u28 28) u94 94),Z2834,Z2834⟩,Z4348⟩⟩,⟨⟨⟨Z173,(R Z4781 u124 124),Z173,Z173⟩,⟨(R (R Z1147 u70 70) u94 94),Z5807,(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨(R u43 Z2214 43),Z7240,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u126 Z3292 126)⟩,⟨⟨Z387,Z4900,Z387,Z387⟩,⟨(R u26 Z1317 26),(R Z6312 u28 28),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u113 Z2507 113),Z7418,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3616⟩,⟨⟨Z724,Z5362,Z724,Z724⟩,⟨(R (R Z1649 u16 16) u64 64),Z6795,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R Z2678 u124 124),(R (R Z7596 u28 28) u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z4024⟩,⟨⟨Z1002,Z5663,Z1002,Z1002⟩,⟨(R u109 Z1918 109),(R Z6964 u70 70),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2875,(R Z7788 u94 94),Z2875,Z2875⟩,Z4512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4610 u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1033,Z5701,Z1033,Z1033⟩,⟨(R Z2043 u104 104),(R (R Z6999 u28 28) u70 70),(R Z2043 u104 104),(R Z2043 u104 104)⟩,(R (R Z2996 u90 90) u124 124)⟩,⟨⟨(R u65 Z237 65),Z4809,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1196 87),Z5839,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u43 Z2245 43),(R (R Z7323 u16 16) u94 94),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3373⟩,⟨⟨(R u78 Z503 78),Z5248,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1410,Z6422,Z1410,Z1410⟩,⟨(R u49 Z2529 49),(R (R Z7452 u28 28) u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3760⟩,⟨⟨(R u78 (R u76 Z816 76) 78),Z5403,(R u78 (R u76 Z816 76) 78),(R u78 (R u76 Z816 76) 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6849 u94 94),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u126 Z2768 126),(R (R Z7651 u28 28) u64 64),(R u126 Z2768 126),(R u126 Z2768 126)⟩,Z4218⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4674,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1097,Z5768,Z1097,Z1097⟩,⟨(R u40 Z2061 40),(R (R Z7067 u16 16) u64 64),(R u40 Z2061 40),(R u40 Z2061 40)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u87 Z329 87),Z4864,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1228 87),Z5976,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R u109 Z2321 109),(R (R (R Z7361 u16 16) u28 28) u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3496⟩,⟨⟨(R u76 Z602 76),Z5284,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u29 (R u26 Z1524 26) 29),(R (R Z6598 u64 64) u94 94),(R u29 (R u26 Z1524 26) 29),(R u29 (R u26 Z1524 26) 29)⟩,⟨(R u49 Z2579 49),(R Z7492 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3830⟩,⟨⟨(R u26 Z894 26),Z5469,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1779,(R Z6904 u70 70),Z1779,Z1779⟩,⟨Z2815,(R Z7697 u94 94),Z2815,Z2815⟩,Z4274⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4720,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1113,Z5791,Z1113,Z1113⟩,⟨Z2155,(R Z7193 u94 94),Z2155,Z2155⟩,(R Z3234 u64 64)⟩,⟨⟨Z353,Z4883,Z353,Z353⟩,⟨Z1253,(R Z6072 u70 70),Z1253,Z1253⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7400,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3563⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5311 u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u87 Z1606 87),(R Z6771 u16 16),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨Z2651,Z7571,Z2651,Z2651⟩,Z3885⟩,⟨⟨(R u87 Z979 87),Z5489,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1853,(R Z6938 u70 70),Z1853,Z1853⟩,⟨Z2844,(R (R (R Z7740 u28 28) u64 64) u94 94),Z2844,Z2844⟩,(R Z4358 u124 124)⟩⟩,⟨⟨⟨Z177,Z4789,Z177,Z177⟩,⟨(R u87 Z1178 87),Z5813,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u107 Z2226 107),(R Z7255 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3299⟩,⟨⟨(R (R Z402 u70 70) u104 104),Z5198,(R (R Z402 u70 70) u104 104),(R (R Z402 u70 70) u104 104)⟩,⟨(R u26 Z1327 26),Z6336,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u113 Z2511 113),(R Z7424 u28 28),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3633⟩,⟨⟨Z750,Z5376,Z750,Z750⟩,⟨Z1658,Z6803,Z1658,Z1658⟩,⟨(R u49 Z2688 49),(R Z7601 u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z4032⟩,⟨⟨(R Z1014 u28 28),Z5667,(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1939,(R Z6969 u70 70),Z1939,Z1939⟩,⟨Z2884,(R (R Z7793 u64 64) u94 94),Z2884,Z2884⟩,Z4560⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4572,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1020,Z5675,Z1020,Z1020⟩,⟨(R u40 Z1959 40),(R Z6974 u70 70),(R u40 Z1959 40),(R u40 Z1959 40)⟩,⟨(R Z2892 u104 104),(R Z7847 u64 64),(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨(R u76 Z185 76),Z4794,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u87 Z1183 87),Z5823,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u107 Z2232 107),(R Z7271 u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3310⟩,⟨⟨(R u65 Z434 65),Z5207,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1371,(R Z6366 u94 94),Z1371,Z1371⟩,⟨(R u113 Z2516 113),(R Z7433 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3691⟩,⟨⟨Z776,Z5382,Z776,Z776⟩,⟨Z1669,Z6813,Z1669,Z1669⟩,⟨(R u113 Z2714 113),(R Z7611 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,(R Z4040 u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4630,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1038,Z5755,Z1038,Z1038⟩,⟨(R u40 Z2050 40),(R (R Z7005 u70 70) u94 94),(R u40 Z2050 40),(R u40 Z2050 40)⟩,(R u107 Z3037 107)⟩,⟨⟨(R Z269 u14 14),Z4841,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1213,(R Z5847 u124 124),Z1213,Z1213⟩,⟨(R u107 Z2270 107),(R Z7335 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3384⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z5268,(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R u76 Z1456 76),(R Z6446 u64 64),(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u113 Z2550 113),(R Z7458 u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3795⟩,⟨⟨(R u76 Z821 76),Z5444,(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z1754,Z6865,Z1754,Z1754⟩,⟨(R u126 Z2775 126),(R Z7658 u94 94),(R u126 Z2775 126),(R u126 Z2775 126)⟩,Z4230⟩⟩,⟨⟨⟨(R Z87 u70 70),Z4690,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1102,Z5775,Z1102,Z1102⟩,⟨(R u40 Z2066 40),(R Z7137 u94 94),(R u40 Z2066 40),(R u40 Z2066 40)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u87 Z334 87),Z4870,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1233 87),(R Z5996 u94 94),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u109 Z2326 109),(R (R (R Z7369 u16 16) u64 64) u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3506⟩,⟨⟨(R u76 Z607 76),(R Z5289 u124 124),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u29 Z1576 29),(R Z6719 u70 70),(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u113 Z2605 113),(R Z7513 u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3861⟩,⟨⟨Z932,Z5475,Z932,Z932⟩,⟨(R u43 Z1789 43),(R (R Z6919 u16 16) u70 70),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2821,(R (R Z7704 u64 64) u94 94),Z2821,Z2821⟩,Z4300⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4774,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1128,Z5798,Z1128,Z1128⟩,⟨Z2195,Z7215,Z2195,Z2195⟩,Z3242⟩,⟨⟨(R u40 Z360 40),Z4890,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R Z1304 u90 90),(R Z6242 u16 16),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R (R Z2483 u104 104) u110 110),Z7408,(R (R Z2483 u104 104) u110 110),(R (R Z2483 u104 104) u110 110)⟩,Z3575⟩,⟨⟨(R u109 Z659 109),Z5322,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1617,(R Z6784 u94 94),Z1617,Z1617⟩,⟨Z2664,(R Z7579 u94 94),Z2664,Z2664⟩,Z4003⟩,⟨⟨Z990,Z5498,Z990,Z990⟩,⟨Z1879,(R (R Z6945 u64 64) u70 70),Z1879,Z1879⟩,⟨Z2853,(R (R Z7768 u28 28) u64 64),Z2853,Z2853⟩,Z4484⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4580 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1026,Z5682,Z1026,Z1026⟩,⟨(R (R (R Z1991 u70 70) u104 104) u110 110),(R Z6980 u70 70),(R (R (R Z1991 u70 70) u104 104) u110 110),(R (R (R Z1991 u70 70) u104 104) u110 110)⟩,(R u113 Z2934 113)⟩,⟨⟨Z194,Z4801,Z194,Z194⟩,⟨(R u87 Z1187 87),Z5828,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u107 Z2236 107),(R (R Z7297 u16 16) u28 28),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3328⟩,⟨⟨Z459,Z5214,Z459,Z459⟩,⟨Z1390,Z6402,Z1390,Z1390⟩,⟨(R u113 Z2521 113),Z7442,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3715⟩,⟨⟨(R u78 Z807 78),Z5391,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R Z1673 u94 94),Z6824,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2726 113),(R Z7633 u28 28),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z4190⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4648,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1065 u23 23),Z5760,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u40 Z2054 40),(R Z7012 u70 70),(R u40 Z2054 40),(R u40 Z2054 40)⟩,(R u107 Z3045 107)⟩,⟨⟨(R Z273 u14 14),(R Z4846 u124 124),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1217,Z5859,Z1217,Z1217⟩,⟨(R u107 (R u76 Z2277 76) 107),(R (R Z7344 u16 16) u94 94),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,Z3460⟩,⟨⟨(R u107 Z556 107),(R Z5274 u124 124),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u29 Z1471 29),Z6476,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u113 Z2554 113),(R Z7467 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3811⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5451 u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1770,(R (R Z6885 u16 16) u70 70),Z1770,Z1770⟩,⟨(R u126 Z2780 126),Z7679,(R u126 Z2780 126),(R u126 Z2780 126)⟩,Z4238⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4698 u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1106,(R Z5780 u124 124),Z1106,Z1106⟩,⟨(R u40 Z2072 40),(R (R Z7144 u64 64) u94 94),(R u40 Z2072 40),(R u40 Z2072 40)⟩,(R u126 Z3195 126)⟩,⟨⟨Z341,Z4875,Z341,Z341⟩,⟨(R u87 Z1237 87),(R Z6044 u70 70),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R u45 Z2331 45),(R (R Z7376 u16 16) u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3521⟩,⟨⟨(R u76 Z612 76),Z5298,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u29 Z1584 29),(R Z6732 u16 16),(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u113 Z2617 113),(R Z7526 u28 28),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3866⟩,⟨⟨(R Z959 u23 23),Z5480,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u107 Z1827 107),(R (R Z6928 u16 16) u70 70),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u87 Z2831 87),(R Z7711 u64 64),(R u87 Z2831 87),(R u87 Z2831 87)⟩,Z4332⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4778,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1144 u70 70),Z5803,(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨(R Z2204 u110 110),(R Z7229 u94 94),(R Z2204 u110 110),(R Z2204 u110 110)⟩,Z3261⟩,⟨⟨(R u40 Z369 40),(R Z4895 u124 124),(R u40 Z369 40),(R u40 Z369 40)⟩,⟨(R u26 Z1314 26),Z6298,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u49 Z2491 49),(R Z7413 u28 28),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3591⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110),Z5353,(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110),(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110)⟩,⟨Z1627,Z6790,Z1627,Z1627⟩,⟨(R Z2675 u124 124),(R (R Z7588 u28 28) u94 94),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z4012⟩,⟨⟨Z996,(R Z5503 u124 124),Z996,Z996⟩,⟨Z1887,(R (R Z6961 u28 28) u70 70),Z1887,Z1887⟩,⟨Z2870,(R Z7778 u94 94),Z2870,Z2870⟩,Z4496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4602,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1030,Z5694,Z1030,Z1030⟩,⟨Z1996,(R (R (R Z6992 u28 28) u70 70) u94 94),Z1996,Z1996⟩,(R u26 Z2962 26)⟩,⟨⟨(R u65 Z231 65),Z4806,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1192 87),Z5834,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u107 Z2240 107),(R (R Z7306 u16 16) u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3357⟩,⟨⟨(R u78 (R u76 Z496 76) 78),Z5218,(R u78 (R u76 Z496 76) 78),(R u78 (R u76 Z496 76) 78)⟩,⟨Z1407,(R Z6414 u94 94),Z1407,Z1407⟩,⟨(R u49 Z2526 49),(R Z7448 u28 28),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3756⟩,⟨⟨Z813,Z5396,Z813,Z813⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6839 u28 28) u94 94),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2757,(R Z7647 u28 28),Z2757,Z2757⟩,Z4208⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4658,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1093 u93 93),Z5764,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u40 Z2058 40),(R Z7056 u16 16),(R u40 Z2058 40),(R u40 Z2058 40)⟩,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨(R Z323 u23 23),Z4861,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1221,(R Z5867 u124 124),Z1221,Z1221⟩,⟨(R u45 Z2312 45),(R (R Z7355 u16 16) u28 28),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3489⟩,⟨⟨(R u76 Z594 76),Z5280,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u29 Z1490 29),(R Z6590 u94 94),(R u29 Z1490 29),(R u29 Z1490 29)⟩,⟨(R u113 Z2558 113),Z7483,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3818⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5466,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1775,(R (R Z6892 u70 70) u94 94),Z1775,Z1775⟩,⟨(R Z2810 u23 23),(R Z7686 u64 64),(R Z2810 u23 23),(R Z2810 u23 23)⟩,Z4250⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4710 u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1110,(R Z5787 u124 124),Z1110,Z1110⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7179 u16 16) u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩,⟨⟨(R u87 Z345 87),Z4879,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1242,(R Z6056 u70 70),Z1242,Z1242⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7396 u16 16) u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3546⟩,⟨⟨(R u76 Z616 76),Z5306,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨(R u87 Z1603 87),(R Z6755 u94 94),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨Z2646,Z7558,Z2646,Z2646⟩,Z3881⟩,⟨⟨(R u87 Z969 87),(R Z5485 u124 124),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1837,(R Z6935 u70 70),Z1837,Z1837⟩,⟨Z2840,(R (R Z7737 u28 28) u94 94),Z2840,Z2840⟩,Z4350⟩⟩,⟨⟨⟨Z174,Z4783,Z174,Z174⟩,⟨(R u87 Z1175 87),(R Z5808 u124 124),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u43 Z2221 43),Z7246,(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u126 Z3293 126)⟩,⟨⟨Z396,(R Z4902 u124 124),Z396,Z396⟩,⟨(R u26 Z1324 26),(R Z6314 u94 94),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u113 Z2508 113),Z7419,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3618⟩,⟨⟨(R Z747 u16 16),Z5373,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z6797 u94 94),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R Z2679 u124 124),(R Z7597 u94 94),(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z4026⟩,⟨⟨Z1005,Z5664,Z1005,Z1005⟩,⟨(R u109 Z1924 109),(R Z6966 u70 70),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2877,(R Z7789 u94 94),Z2877,Z2877⟩,Z4554⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4612 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1034,(R Z5702 u124 124),Z1034,Z1034⟩,⟨(R Z2044 u104 104),(R (R (R Z7000 u28 28) u64 64) u70 70),(R Z2044 u104 104),(R Z2044 u104 104)⟩,Z2999⟩,⟨⟨(R u65 Z239 65),(R Z4810 u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1198 87),(R Z5840 u124 124),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u43 Z2247 43),(R Z7328 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3375⟩,⟨⟨Z512,Z5249,Z512,Z512⟩,⟨Z1411,Z6430,Z1411,Z1411⟩,⟨(R u49 Z2530 49),(R Z7453 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3762⟩,⟨⟨(R u78 Z817 78),Z5404,(R u78 Z817 78),(R u78 Z817 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6851 u94 94),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u126 Z2769 126),(R Z7652 u94 94),(R u126 Z2769 126),(R u126 Z2769 126)⟩,Z4220⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4676,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1098,Z5769,Z1098,Z1098⟩,⟨(R u40 Z2062 40),(R Z7073 u94 94),(R u40 Z2062 40),(R u40 Z2062 40)⟩,(R u126 (R u109 Z3134 109) 126)⟩,⟨⟨Z330,(R Z4865 u124 124),Z330,Z330⟩,⟨(R u87 Z1229 87),Z5978,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u109 Z2322 109),(R (R Z7362 u16 16) u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3498⟩,⟨⟨(R u76 Z603 76),Z5285,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u26 Z1530 26),(R Z6713 u70 70),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u49 Z2588 49),(R Z7502 u28 28),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3854⟩,⟨⟨Z906,(R Z5470 u124 124),Z906,Z906⟩,⟨Z1780,(R Z6905 u70 70),Z1780,Z1780⟩,⟨(R u87 Z2817 87),(R Z7700 u94 94),(R u87 Z2817 87),(R u87 Z2817 87)⟩,Z4288⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4726 u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1114,Z5792,Z1114,Z1114⟩,⟨Z2175,Z7194,Z2175,Z2175⟩,(R Z3235 u64 64)⟩,⟨⟨Z354,Z4884,Z354,Z354⟩,⟨Z1254,Z6118,Z1254,Z1254⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7401 u28 28),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3564⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z5315,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u87 Z1607 87),(R (R Z6778 u16 16) u64 64),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨Z2653,Z7574,Z2653,Z2653⟩,Z3886⟩,⟨⟨(R u87 Z980 87),(R Z5491 u124 124),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u40 Z1856 40),(R Z6939 u70 70),(R u40 Z1856 40),(R u40 Z1856 40)⟩,⟨(R u40 Z2846 40),(R Z7743 u28 28),(R u40 Z2846 40),(R u40 Z2846 40)⟩,Z4366⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4790,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u87 Z1179 87),(R Z5815 u124 124),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u107 Z2227 107),(R Z7257 u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3300⟩,⟨⟨(R (R Z403 u70 70) u104 104),Z5199,(R (R Z403 u70 70) u104 104),(R (R Z403 u70 70) u104 104)⟩,⟨(R (R u26 Z1328 26) u28 28),(R Z6348 u64 64),(R (R u26 Z1328 26) u28 28),(R (R u26 Z1328 26) u28 28)⟩,⟨(R u113 Z2512 113),(R Z7425 u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3635⟩,⟨⟨Z772,Z5377,Z772,Z772⟩,⟨Z1659,(R Z6805 u64 64),Z1659,Z1659⟩,⟨(R u49 Z2694 49),(R Z7602 u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z4035⟩,⟨⟨Z1016,Z5668,Z1016,Z1016⟩,⟨Z1943,(R (R Z6970 u64 64) u70 70),Z1943,Z1943⟩,⟨Z2888,(R (R Z7795 u64 64) u94 94),Z2888,Z2888⟩,Z4564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4574,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1022,Z5676,Z1022,Z1022⟩,⟨Z1962,(R Z6975 u70 70),Z1962,Z1962⟩,⟨(R u113 Z2921 113),(R Z7850 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z186,Z4795,Z186,Z186⟩,⟨(R u87 Z1184 87),Z5824,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u107 Z2233 107),(R Z7294 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R Z3315 u124 124)⟩,⟨⟨(R u65 Z437 65),Z5210,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1383 u28 28),(R Z6368 u94 94),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u113 Z2517 113),(R Z7434 u28 28),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3707⟩,⟨⟨(R u78 (R u76 Z804 76) 78),Z5384,(R u78 (R u76 Z804 76) 78),(R u78 (R u76 Z804 76) 78)⟩,⟨Z1670,Z6814,Z1670,Z1670⟩,⟨(R u113 Z2718 113),Z7613,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z4046⟩⟩,⟨⟨⟨Z35,Z4632,Z35,Z35⟩,⟨Z1040,Z5756,Z1040,Z1040⟩,⟨(R u40 Z2051 40),(R (R Z7006 u70 70) u94 94),(R u40 Z2051 40),(R u40 Z2051 40)⟩,(R u107 Z3041 107)⟩,⟨⟨Z270,Z4843,Z270,Z270⟩,⟨Z1214,(R Z5851 u124 124),Z1214,Z1214⟩,⟨(R u107 (R u76 Z2272 76) 107),(R Z7339 u16 16),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,Z3385⟩,⟨⟨(R u107 (R u76 Z548 76) 107),Z5269,(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z6456 u28 28),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u113 Z2551 113),(R Z7459 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3799⟩,⟨⟨(R u76 Z822 76),Z5448,(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1756,Z6874,Z1756,Z1756⟩,⟨Z2776,(R (R Z7659 u64 64) u94 94),Z2776,Z2776⟩,Z4232⟩⟩,⟨⟨⟨Z88,Z4692,Z88,Z88⟩,⟨Z1103,(R Z5776 u124 124),Z1103,Z1103⟩,⟨(R u40 Z2067 40),(R Z7138 u94 94),(R u40 Z2067 40),(R u40 Z2067 40)⟩,(R u126 Z3185 126)⟩,⟨⟨Z335,Z4871,Z335,Z335⟩,⟨(R u87 Z1234 87),Z6012,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u109 Z2327 109),(R Z7372 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3512⟩,⟨⟨(R u76 Z608 76),Z5291,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1578,(R (R Z6722 u70 70) u94 94),Z1578,Z1578⟩,⟨(R u113 Z2612 113),Z7517,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3862⟩,⟨⟨(R Z933 u90 90),Z5476,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u107 Z1815 107),(R (R Z6920 u16 16) u70 70),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u87 Z2822 87),Z7707,(R u87 Z2822 87),(R u87 Z2822 87)⟩,Z4322⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4775,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1134,(R Z5799 u124 124),Z1134,Z1134⟩,⟨Z2201,(R Z7217 u28 28),Z2201,Z2201⟩,Z3246⟩,⟨⟨(R u40 Z363 40),(R Z4891 u124 124),(R u40 Z363 40),(R u40 Z363 40)⟩,⟨(R (R Z1305 u90 90) u93 93),(R (R Z6258 u16 16) u94 94),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R Z2484 u110 110),(R Z7410 u64 64),(R Z2484 u110 110),(R Z2484 u110 110)⟩,Z3578⟩,⟨⟨(R u78 Z698 78),Z5323,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u87 Z1618 87),Z6786,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨Z2666,Z7583,Z2666,Z2666⟩,Z4004⟩,⟨⟨Z992,Z5499,Z992,Z992⟩,⟨(R Z1884 u104 104),(R (R Z6950 u70 70) u94 94),(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨(R u40 Z2856 40),(R Z7772 u94 94),(R u40 Z2856 40),(R u40 Z2856 40)⟩,Z4488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4586,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1027,Z5683,Z1027,Z1027⟩,⟨(R (R (R Z1993 u70 70) u104 104) u110 110),(R (R Z6981 u64 64) u70 70),(R (R (R Z1993 u70 70) u104 104) u110 110),(R (R (R Z1993 u70 70) u104 104) u110 110)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u1 Z195 1),Z4803,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1188 87),(R Z5829 u124 124),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u107 Z2237 107),(R (R Z7298 u16 16) u94 94),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3351⟩,⟨⟨(R u78 (R u76 Z486 76) 78),Z5215,(R u78 (R u76 Z486 76) 78),(R u78 (R u76 Z486 76) 78)⟩,⟨Z1391,Z6404,Z1391,Z1391⟩,⟨Z2522,(R Z7443 u64 64),Z2522,Z2522⟩,Z3722⟩,⟨⟨(R u76 Z808 76),Z5392,(R u76 Z808 76),(R u76 Z808 76)⟩,⟨(R Z1674 u94 94),(R Z6828 u64 64),(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨Z2731,(R Z7634 u94 94),Z2731,Z2731⟩,Z4194⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4652,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u87 Z1071 87),Z5761,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u40 Z2055 40),(R Z7027 u70 70),(R u40 Z2055 40),(R u40 Z2055 40)⟩,(R Z3047 u124 124)⟩,⟨⟨Z300,Z4848,Z300,Z300⟩,⟨Z1218,(R Z5861 u124 124),Z1218,Z1218⟩,⟨(R u45 Z2300 45),(R Z7351 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3465⟩,⟨⟨(R u107 Z557 107),Z5276,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u29 Z1477 29),Z6480,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2555 113),Z7469,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3813⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5453,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1771,(R Z6886 u70 70),Z1771,Z1771⟩,⟨Z2783,(R Z7681 u64 64),Z2783,Z2783⟩,Z4240⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4700 u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1107,Z5782,Z1107,Z1107⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7173 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u126 (R Z3205 u110 110) 126)⟩,⟨⟨(R u87 Z342 87),Z4876,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1238,(R Z6050 u70 70),Z1238,Z1238⟩,⟨(R u45 Z2334 45),(R (R Z7382 u16 16) u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3524⟩,⟨⟨(R u76 Z613 76),Z5299,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R u29 Z1585 29),Z6736,(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨Z2626,(R Z7535 u94 94),Z2626,Z2626⟩,Z3868⟩,⟨⟨(R Z962 u23 23),Z5481,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u107 Z1828 107),(R (R (R Z6931 u16 16) u64 64) u70 70),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u87 Z2832 87),(R Z7732 u64 64),(R u87 Z2832 87),(R u87 Z2832 87)⟩,Z4344⟩⟩,⟨⟨⟨(R Z167 u12 12),Z4779,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R (R Z1145 u70 70) u94 94),(R Z5804 u124 124),(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨(R Z2206 u110 110),(R Z7238 u28 28),(R Z2206 u110 110),(R Z2206 u110 110)⟩,Z3262⟩,⟨⟨(R u40 Z372 40),Z4897,(R u40 Z372 40),(R u40 Z372 40)⟩,⟨(R u26 Z1315 26),Z6302,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u49 Z2495 49),(R Z7414 u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3613⟩,⟨⟨(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110),Z5358,(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110),(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110)⟩,⟨(R (R Z1647 u28 28) u64 64),(R Z6792 u64 64),(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R Z2676 u124 124),(R Z7593 u28 28),(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z4020⟩,⟨⟨Z999,Z5505,Z999,Z999⟩,⟨(R Z1888 u104 104),(R (R Z6962 u70 70) u94 94),(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨Z2871,(R (R Z7781 u64 64) u94 94),Z2871,Z2871⟩,Z4498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4604,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1031,Z5698,Z1031,Z1031⟩,⟨(R u40 Z2006 40),(R (R Z6993 u28 28) u70 70),(R u40 Z2006 40),(R u40 Z2006 40)⟩,(R u126 Z2978 126)⟩,⟨⟨(R u65 Z232 65),Z4807,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1193 87),(R Z5836 u124 124),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u107 Z2241 107),(R (R Z7319 u16 16) u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3359⟩,⟨⟨(R u78 (R u76 Z498 76) 78),(R Z5219 u124 124),(R u78 (R u76 Z498 76) 78),(R u78 (R u76 Z498 76) 78)⟩,⟨Z1408,(R Z6416 u94 94),Z1408,Z1408⟩,⟨(R u49 Z2527 49),(R Z7449 u28 28),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3758⟩,⟨⟨(R u78 (R u76 Z814 76) 78),Z5398,(R u78 (R u76 Z814 76) 78),(R u78 (R u76 Z814 76) 78)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z6843 u28 28),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R Z2758 u62 62),(R Z7648 u28 28),(R Z2758 u62 62),(R Z2758 u62 62)⟩,Z4214⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4664 u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1095,(R Z5765 u124 124),Z1095,Z1095⟩,⟨(R u40 Z2059 40),(R (R Z7058 u16 16) u28 28),(R u40 Z2059 40),(R u40 Z2059 40)⟩,(R (R Z3078 u28 28) u64 64)⟩,⟨⟨(R Z324 u23 23),Z4862,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R Z1224 u23 23),(R Z5870 u124 124),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨(R u109 Z2319 109),(R (R Z7357 u16 16) u28 28),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3491⟩,⟨⟨(R u76 Z597 76),Z5281,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u29 (R u26 Z1520 26) 29),(R Z6592 u94 94),(R u29 (R u26 Z1520 26) 29),(R u29 (R u26 Z1520 26) 29)⟩,⟨Z2575,(R Z7485 u64 64),Z2575,Z2575⟩,Z3820⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5467,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1777,(R Z6893 u70 70),Z1777,Z1777⟩,⟨(R Z2811 u23 23),(R (R Z7688 u28 28) u94 94),(R Z2811 u23 23),(R Z2811 u23 23)⟩,Z4252⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4712 u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1111,Z5789,Z1111,Z1111⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7191,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩,⟨⟨(R u87 Z346 87),(R Z4880 u124 124),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1246,(R (R Z6066 u70 70) u94 94),Z1246,Z1246⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7397 u16 16) u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3547⟩,⟨⟨(R u76 Z617 76),(R Z5307 u124 124),(R u76 Z617 76),(R u76 Z617 76)⟩,⟨Z1604,(R Z6767 u16 16),Z1604,Z1604⟩,⟨Z2647,Z7567,Z2647,Z2647⟩,Z3882⟩,⟨⟨Z970,Z5487,Z970,Z970⟩,⟨(R u40 Z1849 40),(R (R Z6936 u28 28) u70 70),(R u40 Z1849 40),(R u40 Z1849 40)⟩,⟨Z2841,(R (R Z7738 u28 28) u94 94),Z2841,Z2841⟩,Z4352⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4784,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u87 Z1176 87),Z5810,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u43 Z2224 43),(R Z7247 u64 64),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u126 Z3294 126)⟩,⟨⟨(R Z400 u70 70),Z5193,(R Z400 u70 70),(R Z400 u70 70)⟩,⟨(R u26 Z1325 26),(R Z6316 u94 94),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u113 Z2509 113),Z7420,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3619⟩,⟨⟨(R Z748 u16 16),Z5374,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),Z6801,(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R Z2680 u124 124),(R Z7598 u94 94),(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z4028⟩,⟨⟨Z1008,Z5665,Z1008,Z1008⟩,⟨(R u109 Z1925 109),(R Z6967 u70 70),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2879,(R (R Z7790 u64 64) u94 94),Z2879,Z2879⟩,Z4556⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4620,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1035,Z5704,Z1035,Z1035⟩,⟨(R Z2046 u104 104),(R (R Z7001 u70 70) u94 94),(R Z2046 u104 104),(R Z2046 u104 104)⟩,(R u43 Z3005 43)⟩,⟨⟨(R Z244 u70 70),Z4812,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u87 Z1199 87),Z5842,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u43 Z2248 43),(R (R Z7331 u16 16) u64 64),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3378⟩,⟨⟨(R u43 Z531 43),Z5253,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1412,Z6434,Z1412,Z1412⟩,⟨(R u49 Z2531 49),(R Z7454 u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3763⟩,⟨⟨(R u78 Z818 78),Z5408,(R u78 Z818 78),(R u78 Z818 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6852 u94 94),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u126 Z2771 126),(R Z7653 u94 94),(R u126 Z2771 126),(R u126 Z2771 126)⟩,Z4224⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4678,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1099,Z5770,Z1099,Z1099⟩,⟨(R u40 Z2063 40),Z7078,(R u40 Z2063 40),(R u40 Z2063 40)⟩,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨Z331,Z4867,Z331,Z331⟩,⟨(R u87 Z1230 87),Z5984,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R u109 Z2323 109),(R (R Z7365 u16 16) u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3500⟩,⟨⟨(R u76 Z604 76),Z5286,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1572,(R (R Z6715 u16 16) u70 70),Z1572,Z1572⟩,⟨(R u113 Z2602 113),Z7507,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3858⟩,⟨⟨Z921,Z5472,Z921,Z921⟩,⟨Z1781,(R (R Z6907 u28 28) u70 70),Z1781,Z1781⟩,⟨Z2818,(R Z7701 u94 94),Z2818,Z2818⟩,Z4294⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4768,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1115,Z5795,Z1115,Z1115⟩,⟨Z2176,Z7200,Z2176,Z2176⟩,(R Z3236 u64 64)⟩,⟨⟨Z356,Z4885,Z356,Z356⟩,⟨(R u29 (R u26 Z1255 26) 29),(R Z6134 u94 94),(R u29 (R u26 Z1255 26) 29),(R u29 (R u26 Z1255 26) 29)⟩,⟨Z2435,(R Z7402 u94 94),Z2435,Z2435⟩,Z3569⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z5317,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1608,Z6779,Z1608,Z1608⟩,⟨Z2654,Z7576,Z2654,Z2654⟩,Z3983⟩,⟨⟨(R u87 Z981 87),Z5494,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1866,(R Z6941 u70 70),Z1866,Z1866⟩,⟨Z2847,(R Z7744 u28 28),Z2847,Z2847⟩,Z4368⟩⟩,⟨⟨⟨Z180,Z4791,Z180,Z180⟩,⟨(R u87 Z1180 87),Z5817,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u107 Z2228 107),(R Z7261 u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u126 Z3304 126)⟩,⟨⟨(R Z404 u104 104),Z5203,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R (R u26 Z1329 26) u28 28),Z6350,(R (R u26 Z1329 26) u28 28),(R (R u26 Z1329 26) u28 28)⟩,⟨(R u113 Z2513 113),Z7426,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3639⟩,⟨⟨Z773,Z5378,Z773,Z773⟩,⟨Z1660,Z6806,Z1660,Z1660⟩,⟨(R u113 Z2708 113),(R Z7603 u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4036⟩,⟨⟨Z1017,(R Z5669 u124 124),Z1017,Z1017⟩,⟨(R u40 Z1944 40),(R Z6971 u70 70),(R u40 Z1944 40),(R u40 Z1944 40)⟩,⟨(R Z2889 u104 104),(R (R Z7796 u64 64) u94 94),(R Z2889 u104 104),(R Z2889 u104 104)⟩,Z4566⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25089 ok25089)
