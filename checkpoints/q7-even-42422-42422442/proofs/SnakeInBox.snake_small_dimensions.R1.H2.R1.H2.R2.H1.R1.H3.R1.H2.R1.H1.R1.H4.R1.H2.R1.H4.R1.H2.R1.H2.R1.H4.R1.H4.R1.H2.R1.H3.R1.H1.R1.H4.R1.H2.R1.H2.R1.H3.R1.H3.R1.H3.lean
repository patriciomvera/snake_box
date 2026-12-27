import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s30236 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162479) (lf 57349) (lf 57349)) (node (lf 3020251173) (lf 7600923349557583544374) (lf 3020251173) (lf 3020251173)) (node (lf 8560262142083443769540) (lf 1153022668803866632) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13282160193960348811304) (lf 9002866889763781591090) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 1138699) (lf 1080966176089964602) (lf 1138699) (lf 1138699)) (node (lf 4094107685) (lf 8855355999663247949896) (lf 4094107685) (lf 4094107685)) (node (lf 6510223437) (lf 6936741465019331723284) (lf 6510223437) (lf 6510223437)) (node (lf 7584211025) (lf 1153055660864077932) (lf 7584211025) (lf 7584211025))) (node (node (lf 10330573028832560988168) (lf 7379535382582227583000) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 103916399648939) (lf 122606956314666) (lf 103916399648939) (lf 103916399648939)) (node (lf 5973385289) (lf 1071954578587369522) (lf 5973385289) (lf 5973385289)) (lf 1153056760108089528)) (node (node (lf 15100813471) (lf 927841584031383592) (lf 15100813471) (lf 15100813471)) (node (lf 141300197744825) (lf 1062965523153518652) (lf 141300197744825) (lf 141300197744825)) (node (lf 141302345441441) (lf 8707691955289546227748) (lf 141302345441441) (lf 141302345441441)) (lf 3211559))) (node (node (node (lf 1597579) (lf 3539327) (lf 1597579) (lf 1597579)) (node (lf 15906218149) (lf 7822284280641524072506) (lf 15906218149) (lf 15906218149)) (node (lf 59928820162629) (lf 738678309348737038) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726091) (lf 1153049060304551992) (lf 15906726091) (lf 15906726091))) (node (node (lf 1171471) (lf 13423108168) (lf 1171471) (lf 1171471)) (node (lf 93694038668630720082395158) (lf 131955086458956) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1008921229322191048) (lf 7010609506107596963860) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 1085498367919587536)) (node (node (lf 7969714099905612644488) (lf 112160387203096) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4094124077) (lf 1004393987374891044) (lf 4094124077) (lf 4094124077)) (node (lf 1007709) (lf 1098981673909780540) (lf 1007709) (lf 1007709)) (lf 141304358985975)) (node (node (lf 3020234789) (lf 1080969471201902632) (lf 3020234789) (lf 3020234789)) (node (lf 46734412161093) (lf 140752455336016) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892547) (lf 8560226089090658467876) (lf 1892547) (lf 1892547)) (lf 3522871))) (node (node (node (lf 1613957) (lf 878301993499017246) (lf 1613957) (lf 1613957)) (node (lf 130854635782286) (lf 9371900854828492554298) (lf 130854635782286) (lf 130854635782286)) (node (lf 8707854109071898132676) (lf 7010510423617259749390) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057823917) (lf 8707908141265799938108) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12013756563) (lf 1144037463741677664) (lf 12013756563) (lf 12013756563)) (node (lf 135802505322663) (lf 9372026976508780085344) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311307415701) (lf 846766900637040676) (lf 119311307415701) (lf 119311307415701)) (lf 8523800691)) (node (node (lf 12550627467) (lf 1144001175226744862) (lf 12550627467) (lf 12550627467)) (node (lf 69823216705567) (lf 1098994318561935396) (lf 69823216705567) (lf 69823216705567)) (node (lf 1728715) (lf 1071984265401319528) (lf 1728715) (lf 1728715)) (lf 17248952545)) (node (node (lf 1035927981061849222) (lf 1080977167783411752) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1630279) (lf 855771899257929736) (lf 1630279) (lf 1630279)) (node (lf 7315693605) (lf 8560136018197622521894) (lf 7315693605) (lf 7315693605)) (lf 3424585))) (node (node (node (lf 11208417415) (lf 131954482479144) (lf 11208417415) (lf 11208417415)) (node (lf 133603213598867) (lf 7822347334334842257472) (lf 133603213598867) (lf 133603213598867)) (node (lf 8191291231262545068174) (lf 936836693356052500) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203907735783) (lf 1153049060707205182) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10268893331) (lf 864774695634141208) (lf 10268893331) (lf 10268893331)) (node (lf 3825541145) (lf 140752454795278) (lf 3825541145) (lf 3825541145)) (node (lf 1777875) (lf 801734202898137130) (lf 1777875) (lf 1777875)) (lf 17249001657)) (node (node (lf 10551960965571011592206) (lf 105563719991326) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 17114325179) (lf 1098994318964588586) (lf 17114325179) (lf 17114325179)) (node (lf 1810637) (lf 6789167521225479897124) (lf 1810637) (lf 1810637)) (lf 3375385)) (node (node (lf 3825541129) (lf 8855355984270085161004) (lf 3825541129) (lf 3825541129)) (node (lf 114912455614661) (lf 7010510420318724866056) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449927719) (lf 9002857878166480322602) (lf 7449927719) (lf 7449927719)) (lf 3440993)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926403964965) (lf 109963377180726) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560262142083443769480) (lf 8707709954294892953608) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638257865) (lf 1153051258925187122) (lf 15638257865) (lf 15638257865))) (node (node (lf 1400971) (lf 1144021520219095098) (lf 1400971) (lf 1400971)) (node (lf 7852204069) (lf 116561655005256) (lf 7852204069) (lf 7852204069)) (node (lf 7583965257) (lf 6789203541226405904404) (lf 7583965257) (lf 7583965257)) (lf 132507192107241)) (node (node (lf 88520954929289) (lf 7379562404179991855128) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015911211163) (lf 122607895838776) (lf 105015911211163) (lf 105015911211163)) (node (lf 5973286937) (lf 936849888300892216) (lf 5973286937) (lf 5973286937)) (lf 17114816755)) (node (node (lf 15100813465) (lf 864793387331960872) (lf 15100813465) (lf 15100813465)) (node (lf 141300197728417) (lf 140751649865788) (lf 141300197728417) (lf 141300197728417)) (node (lf 9445746397716005191840) (lf 7010609514903689986084) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3195179))) (node (node (node (lf 1409359877) (lf 878301993096364056) (lf 1409359877) (lf 1409359877)) (node (lf 11476983951) (lf 9371810782835944980538) (lf 11476983951) (lf 11476983951)) (node (lf 14027432139) (lf 828750301896310798) (lf 14027432139) (lf 14027432139)) (node (lf 16040943787) (lf 8707718990081450033212) (lf 16040943787) (lf 16040943787))) (node (node (lf 10671480967) (lf 13691543628) (lf 10671480967) (lf 10671480967)) (node (lf 93696104730989123407757334) (lf 9371900865823608832078) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1080987069898653896) (lf 1153024868632461332) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 16577896691)) (node (node (lf 7969822190145161560200) (lf 116558433779736) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12685107373) (lf 1004400584444756004) (lf 12685107373) (lf 12685107373)) (node (lf 1007691) (lf 1071961175657136190) (lf 1007691) (lf 1007691)) (lf 140204578824383)) (node (node (lf 125355869642914) (lf 927851479636181032) (lf 125355869642914) (lf 125355869642914)) (node (lf 117111747322053) (lf 720654014831771656) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925283) (lf 1153049058962374692) (lf 1925283) (lf 1925283)) (lf 3350935))) (node (node (node (lf 1105927) (lf 1008913529518686238) (lf 1105927) (lf 1105927)) (node (lf 7583834157) (lf 131953878499386) (lf 7583834157) (lf 7583834157)) (node (lf 100948774286038799349235726) (lf 7674692289463813898254) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1080994218402152620) (lf 9003074060844199149628) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 5704458261) (lf 16107724912) (lf 5704458261) (lf 5704458261)) (node (lf 9076626847213796245654) (lf 950349690455752712) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9003002018649834406036) (lf 1044925284241702948) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2089207)) (node (node (lf 12684845205) (lf 8264961087021922041886) (lf 12684845205) (lf 12684845205)) (node (lf 106115691405471) (lf 950352991003951142) (lf 106115691405471) (lf 106115691405471)) (node (lf 1663131) (lf 1099008062188847212) (lf 1663131) (lf 1663131)) (lf 3187075)) (node (node (lf 57727112241189) (lf 14227767336) (lf 57727112241189) (lf 57727112241189)) (node (lf 13490512007) (lf 1098966279136378888) (lf 13490512007) (lf 13490512007)) (node (lf 15638241477) (lf 1153025969352065062) (lf 15638241477) (lf 15638241477)) (lf 3440975))) (node (node (node (lf 2751668233) (lf 1080971124496269356) (lf 2751668233) (lf 2751668233)) (node (lf 1089973376418857106) (lf 9371873836529263165504) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1712209) (lf 140748226986004) (lf 1712209) (lf 1712209)) (node (lf 17114734831) (lf 1153035866970128452) (lf 17114734831) (lf 17114734831))) (node (node (lf 10671546515) (lf 954846689523728408) (lf 10671546515) (lf 10671546515)) (node (lf 12416639129) (lf 950357387842568212) (lf 12416639129) (lf 12416639129)) (node (lf 1777815) (lf 936842191719497770) (lf 1777815) (lf 1777815)) (lf 17248985273)) (node (node (lf 86441664369572064459407374) (lf 8855355976573503766558) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 140200551833759) (lf 1004407182454145074) (lf 140200551833759) (lf 140200551833759)) (node (lf 778271) (lf 9002776810074652622884) (lf 778271) (lf 778271)) (lf 3522841)) (node (node (lf 1400875) (lf 116559775957036) (lf 1400875) (lf 1400875)) (node (lf 114912455614601) (lf 6789167505832317108232) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577798375) (lf 1153055656434892842) (lf 16577798375) (lf 16577798375)) (lf 3162467)))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (node (lf 7315365933) (lf 9371873831031705026614) (lf 7315365933) (lf 7315365933)) (node (lf 5167996939) (lf 7674701293364533772296) (lf 5167996939) (lf 5167996939)) (node (lf 16175145161) (lf 8707709980683172020280) (lf 16175145161) (lf 16175145161))) (node (node (lf 11476885643) (lf 1008913531800387648) (lf 11476885643) (lf 11476885643)) (node (lf 7852236821) (lf 131954818023496) (lf 7852236821) (lf 7852236821)) (node (lf 132505178595533) (lf 9002812830075578630164) (lf 132505178595533) (lf 132505178595533)) (lf 132507192074449)) (node (node (lf 101715631349909) (lf 105563317338136) (lf 101715631349909) (lf 101715631349909)) (node (lf 7010609527555859234970) (lf 122609506451536) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 14564368537) (lf 1098979474886524984) (lf 14564368537) (lf 14564368537)) (lf 16846250171)) (node (node (lf 319523) (lf 1080966172666970152) (lf 319523) (lf 319523)) (node (lf 1153027620231151776) (lf 1099000917376532542) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 106994141370981130044981282) (lf 8707709969688055742500) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326257))) (node (node (node (lf 4630683653) (lf 1080971123154092056) (lf 4630683653) (lf 4630683653)) (node (lf 16040419471) (lf 9371846811632964010042) (lf 16040419471) (lf 16040419471)) (node (lf 130306155323589) (lf 936836692953399310) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129722466349) (lf 8560172059089269456956) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 122889) (lf 13825761358) (lf 122889) (lf 122889)) (node (lf 135802102669491) (lf 131955220676686) (lf 135802102669491) (lf 135802102669491)) (node (lf 1990867) (lf 1153049057888632852) (lf 1990867) (lf 1990867)) (lf 16577880243)) (node (node (lf 1302683) (lf 131951596797976) (lf 1302683) (lf 1302683)) (node (lf 35738356244535) (lf 1004406082002976804) (lf 35738356244535) (lf 35738356244535)) (node (lf 1827037) (lf 1098986071956291652) (lf 1827037) (lf 1827037)) (lf 9445881521099197104318)) (node (node (lf 10846928731713944436742) (lf 13422362664) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 117111478853765) (lf 7010429355525432049672) (lf 117111478853765) (lf 117111478853765)) (node (lf 8929278100447367282850) (lf 1153055656032239652) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3506497))) (node (node (node (lf 4765048839) (lf 1144021518340046878) (lf 4765048839) (lf 4765048839)) (node (lf 925761) (lf 8855337980866691924032) (lf 925761) (lf 925761)) (node (lf 131405666967755) (lf 8707800029585975410702) (lf 131405666967755) (lf 131405666967755)) (node (lf 1080994217999302828) (lf 7674728344649111994430) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 14295441557) (lf 711652306692849688) (lf 14295441557) (lf 14295441557)) (node (lf 4362543159) (lf 950362884595482632) (lf 4362543159) (lf 4362543159)) (node (lf 729159) (lf 140748495519780) (lf 729159) (lf 729159)) (lf 16577880247)) (node (node (lf 1548449) (lf 8264979101420431556638) (lf 1548449) (lf 1548449)) (node (lf 140200686117047) (lf 1044957720237375526) (lf 140200686117047) (lf 140200686117047)) (node (lf 6510321749) (lf 140753864228980) (lf 6510321749) (lf 6510321749)) (lf 3293443)) (node (node (lf 31338833174537) (lf 16107044904) (lf 31338833174537) (lf 31338833174537)) (node (lf 8486430125394151096454) (lf 6936714436824497684488) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906676901) (lf 6936804527508742930474) (lf 15906676901) (lf 15906676901)) (lf 3391829))) (node (node (node (lf 110511187370119) (lf 878307492667850806) (lf 110511187370119) (lf 110511187370119)) (node (lf 3825623061) (lf 8855446067257749012544) (lf 3825623061) (lf 3825623061)) (node (lf 53331750412361) (lf 6936714443421567451156) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114718415) (lf 8781713142954398154832) (lf 17114718415) (lf 17114718415))) (node (node (lf 12282159239) (lf 7822194189957278826520) (lf 12282159239) (lf 12282159239)) (node (lf 34638710399027) (lf 950363984912433172) (lf 34638710399027) (lf 34638710399027)) (node (lf 1827015) (lf 1098971778305130538) (lf 1827015) (lf 1827015)) (lf 17248887001)) (node (node (lf 105014031999119) (lf 123155906297886) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362592317) (lf 1004417078461595704) (lf 4362592317) (lf 4362592317)) (node (lf 1826975) (lf 7010564478907416199204) (lf 1826975) (lf 1826975)) (lf 3473695)) (node (node (lf 12550774955) (lf 7084387493895012302902) (lf 12550774955) (lf 12550774955)) (node (lf 114912455598217) (lf 1153019370268934152) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911015) (lf 9002839868166017318962) (lf 16040911015) (lf 16040911015)) (lf 3228009)))) (node (node (node (node (lf 1335431) (lf 3408255) (lf 1335431) (lf 1335431)) (node (lf 130303739125925) (lf 131953610063926) (lf 130303739125925) (lf 130303739125925)) (node (lf 15772278987) (lf 8707800026287440527368) (lf 15772278987) (lf 15772278987)) (node (lf 7449960491) (lf 8560226100085774745656) (lf 7449960491) (lf 7449960491))) (node (node (lf 1417349) (lf 13087801408) (lf 1417349) (lf 1417349)) (node (lf 1499191) (lf 8855365009061525962828) (lf 1499191) (lf 1499191)) (node (lf 123709085556937) (lf 7674674278363839266836) (lf 123709085556937) (lf 123709085556937)) (lf 141303419347153)) (node (node (lf 119307817394313) (lf 109961363914776) (lf 119307817394313) (lf 119307817394313)) (node (lf 9224218816401005428890) (lf 129757338665068) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1777865) (lf 936852087324147772) (lf 1777865) (lf 1777865)) (lf 14093884496544902398014)) (node (node (lf 1368227) (lf 918839882200645672) (lf 1368227) (lf 1368227)) (node (lf 1614019) (lf 1062965524495695952) (lf 1614019) (lf 1614019)) (node (lf 1876163) (lf 7674701308757696561188) (lf 1876163) (lf 1876163)) (lf 3359031))) (node (node (node (lf 11074084997) (lf 1144021517937393688) (lf 11074084997) (lf 11074084997)) (node (lf 16040583311) (lf 113262180548666) (lf 16040583311) (lf 16040583311)) (node (lf 130306960629957) (lf 1098966279539032078) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057873101) (lf 8560226102284798001212) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 149538950201352) (lf 14228676692) (lf 149538950201352) (lf 149538950201352)) (node (lf 101717107859607) (lf 131955623329876) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974726248130400632900) (lf 747687708834709540) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16443662549)) (node (node (lf 10671579283) (lf 927828389891735582) (lf 10671579283) (lf 10671579283)) (node (lf 69823350956087) (lf 1044951123033391140) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810587) (lf 1071971071261786192) (lf 1810587) (lf 1810587)) (lf 17249067233)) (node (node (lf 12282290311) (lf 1080976068271767592) (lf 12282290311) (lf 12282290311)) (node (lf 7822338331541218279556) (lf 765699906710355976) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047258181) (lf 8560118003799113007142) (lf 7047258181) (lf 7047258181)) (lf 3227973))) (node (node (node (lf 13355786375) (lf 107215269134376) (lf 13355786375) (lf 13355786375)) (node (lf 92487031319406406267060242) (lf 8265060184905422045248) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 131405666967695) (lf 765699907515662356) (lf 131405666967695) (lf 131405666967695)) (node (lf 13503521126143666995278) (lf 9002947961154144174142) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 1237015) (lf 8855148807692109463576) (lf 1237015) (lf 1237015)) (node (lf 35737953558553) (lf 140752454746120) (lf 35737953558553) (lf 35737953558553)) (node (lf 974919) (lf 936839992696242214) (lf 974919) (lf 974919)) (lf 17249001717)) (node (node (lf 14832607381) (lf 7379562407478526738462) (lf 14832607381) (lf 14832607381)) (node (lf 12819325111) (lf 950362886877184042) (lf 12819325111) (lf 12819325111)) (node (lf 15101305037) (lf 8560036937906308562980) (lf 15101305037) (lf 15101305037)) (lf 3178761)) (node (node (lf 7046766629) (lf 100067101294636) (lf 7046766629) (lf 7046766629)) (node (lf 57729259970569) (lf 8781388844198808289288) (lf 57729259970569) (lf 57729259970569)) (node (lf 9003074085041038983332) (lf 7231970447087142141994) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3391835))) (node (node (node (lf 109960357789828) (lf 12215148598) (lf 109960357789828) (lf 109960357789828)) (node (lf 7852236851) (lf 9372026958916594040896) (lf 7852236851) (lf 7852236851)) (node (lf 7583965263) (lf 9002749779680795328532) (lf 7583965263) (lf 7583965263)) (node (lf 62129856946257) (lf 1153051262549065832) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 31337759285257) (lf 7379517368183718068248) (lf 31337759285257) (lf 31337759285257)) (node (lf 94905178124558541550665754) (lf 116009483894820) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1630359) (lf 855781796473192498) (lf 1630359) (lf 1630359)) (lf 1153056760913527000)) (node (node (lf 8191210140627843072142) (lf 139648580960286) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115691421881) (lf 950367286131720252) (lf 106115691421881) (lf 106115691421881)) (node (lf 1585320401457348696) (lf 6936804524210208047140) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3195173)) (node (node (lf 12550758539) (lf 8264979114614571089974) (lf 12550758539) (lf 12550758539)) (node (lf 128107668971721) (lf 7674674271766769500168) (lf 128107668971721) (lf 128107668971721)) (node (lf 1908841) (lf 8707709977384637136946) (lf 1908841) (lf 1908841)) (lf 3195245))))) (node (node (node (node (node (lf 90117) (lf 3211631) (lf 90117) (lf 90117)) (node (lf 4094009387) (lf 8265006136212335362102) (lf 4094009387) (lf 4094009387)) (node (lf 7969930299079227113608) (lf 7231970428395444469768) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13282160193960214593576) (lf 1153025970157371442) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 2885804043) (lf 1080971125435793466) (lf 2885804043) (lf 2885804043)) (node (lf 4094107669) (lf 8855365006862502707272) (lf 4094107669) (lf 4094107669)) (node (lf 7583965261) (lf 8707628896098669903892) (lf 7583965261) (lf 7583965261)) (lf 7584194665)) (node (node (lf 10330573028832560971784) (lf 7822257240352062128152) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 138001394393267) (lf 116010423418930) (lf 138001394393267) (lf 138001394393267)) (node (lf 5973385241) (lf 1098976176351641650) (lf 5973385241) (lf 5973385241)) (lf 1153055660596461752)) (node (node (lf 106113677910169) (lf 1008906378532012072) (lf 106113677910169) (lf 106113677910169)) (node (lf 141300197744801) (lf 1062972120223285308) (lf 141300197744801) (lf 141300197744801)) (node (lf 141302345375905) (lf 8781478931584518651940) (lf 141302345375905) (lf 141302345375905)) (lf 3227943))) (node (node (node (lf 1335443) (lf 878288798956634136) (lf 1335443) (lf 1335443)) (node (lf 15906349229) (lf 8265006138411358617658) (lf 15906349229) (lf 15906349229)) (node (lf 12249124497688531386436) (lf 747685508603494414) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 15906726059) (lf 1153051259327840312) (lf 15906726059) (lf 15906726059))) (node (node (lf 5301854223) (lf 13423370312) (lf 5301854223) (lf 5301854223)) (node (lf 93696104730989123407855654) (lf 139651667968076) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1080978823360118984) (lf 7674692292762348781588) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 1153054011731837136)) (node (node (lf 7969822190145161576596) (lf 8855364980474223640600) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4362575917) (lf 950352990869733412) (lf 4362575917) (lf 4362575917)) (node (lf 761883) (lf 140750106132540) (lf 761883) (lf 761883)) (lf 141304358985967)) (node (node (lf 6778363941) (lf 12885426216) (lf 6778363941) (lf 6778363941)) (node (lf 97926681079912863791333380) (lf 140753059438696) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892515) (lf 8707800041680603316260) (lf 1892515) (lf 1892515)) (lf 3359035))) (node (node (node (lf 11074183301) (lf 878307491057238046) (lf 11074183301) (lf 11074183301)) (node (lf 130854635749518) (lf 8855446063959214129210) (lf 130854635749518) (lf 130854635749518)) (node (lf 1695823) (lf 6936741461720796839950) (lf 1695823) (lf 1695823)) (node (lf 132507057627309) (lf 8781695117560772362300) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7748434236364146507923) (lf 16107044899) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 139653010145376) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704470204565) (lf 855774099891798052) (lf 134704470204565) (lf 134704470204565)) (lf 8523800679)) (node (node (lf 10805797013) (lf 94568603549726) (lf 10805797013) (lf 10805797013)) (node (lf 69823216672799) (lf 1099000915631702052) (lf 69823216672799) (lf 69823216672799)) (node (lf 2056403) (lf 1099005863165591656) (lf 2056403) (lf 2056403)) (lf 17248952513)) (node (node (lf 2751782949) (lf 13825065000) (lf 2751782949) (lf 2751782949)) (node (lf 5302198343) (lf 882793497022201864) (lf 5302198343) (lf 5302198343)) (node (lf 6778560549) (lf 8707709970787567370278) (lf 6778560549) (lf 6778560549)) (lf 3391821))) (node (node (node (lf 13356032135) (lf 1335336) (lf 13356032135) (lf 13356032135)) (node (lf 837769598262853778) (lf 8265069192104676802624) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8781650092566125297806) (lf 1044923084413141012) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192058063) (lf 8781713133058793504830) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10671562903) (lf 900803493189976088) (lf 10671562903) (lf 10671562903)) (node (lf 35737953443865) (lf 950349691261059092) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827033) (lf 828755800662409258) (lf 1827033) (lf 1827033)) (lf 16577798329)) (node (node (lf 10551960982613777399830) (lf 9371810767442782191646) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 140200551866527) (lf 140751649718314) (lf 140200551866527) (lf 140200551866527)) (node (lf 794719) (lf 6936741473815424745508) (lf 794719) (lf 794719)) (lf 3408153)) (node (node (lf 7046897705) (lf 112161729380396) (lf 7046897705) (lf 7046897705)) (node (lf 128106595147973) (lf 8560036922513145774088) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986798631) (lf 1153024870108856362) (lf 7986798631) (lf 7986798631)) (lf 3490145)))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (node (lf 59927477723179) (lf 112162400469046) (lf 59927477723179) (lf 59927477723179)) (node (lf 8560262142083443753096) (lf 8781496930589865377800) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16175145189) (lf 1153055656971763762) (lf 16175145189) (lf 16175145189))) (node (node (lf 1663115) (lf 900827140743299136) (lf 1663115) (lf 1663115)) (node (lf 7852204053) (lf 9371900862525073948744) (lf 7852204053) (lf 7852204053)) (node (lf 7584096337) (lf 6936777493816350752788) (lf 7584096337) (lf 7584096337)) (lf 141303419363565)) (node (node (lf 101715631349911) (lf 7527136356769936703512) (lf 101715631349911) (lf 101715631349911)) (node (lf 138001528610987) (lf 116011094507580) (lf 138001528610987) (lf 138001528610987)) (node (lf 15101272277) (lf 1044936279357980728) (lf 15101272277) (lf 15101272277)) (lf 17114816747)) (node (node (lf 15101075617) (lf 900822184887795752) (lf 15101075617) (lf 15101075617)) (node (lf 141300197695649) (lf 140750105600060) (lf 141300197695649) (lf 141300197695649)) (node (lf 9445746397716005126304) (lf 7231970443788607258660) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3244331))) (node (node (node (lf 2483101701) (lf 900827138058944536) (lf 2483101701) (lf 2483101701)) (node (lf 16040419495) (lf 7600959380553625829434) (lf 16040419495) (lf 16040419495)) (node (lf 130305886871749) (lf 846764700405825550) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846250155) (lf 9002866895261339729980) (lf 16846250155) (lf 16846250155))) (node (node (lf 13892706439) (lf 13691805772) (lf 13892706439) (lf 13892706439)) (node (lf 105015777091763) (lf 8855446074954330406990) (lf 105015777091763) (lf 105015777091763)) (node (lf 696403) (lf 7674701299961603538964) (lf 696403) (lf 696403)) (lf 16846332147)) (node (node (lf 2080595987) (lf 8855446045267516456984) (lf 2080595987) (lf 2080595987)) (node (lf 12953559213) (lf 950360687451242532) (lf 12953559213) (lf 12953559213)) (node (lf 614427) (lf 140750240350270) (lf 614427) (lf 614427)) (lf 140204310388927)) (node (node (lf 125355399856260) (lf 954873077803057192) (lf 125355399856260) (lf 125355399856260)) (node (lf 125907840344261) (lf 6789041405042750504968) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990851) (lf 8781713118765142343716) (lf 1990851) (lf 1990851)) (lf 3375425))) (node (node (node (lf 1006706695) (lf 1080971123556745246) (lf 1006706695) (lf 1006706695)) (node (lf 925741) (lf 139650460008506) (lf 925741) (lf 925741)) (node (lf 100949364644900102929465358) (lf 8560136005003482988558) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8855504637150434525356) (lf 1153051259596275772) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10268876947) (lf 1144046259834699888) (lf 10268876947) (lf 10268876947)) (node (lf 9076653869361651826838) (lf 1004392885984198664) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9002984002601856041108) (lf 1062939682751217700) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2023655)) (node (node (lf 1548443) (lf 100066161770526) (lf 1548443) (lf 1548443)) (node (lf 140200686117051) (lf 950362886608748582) (lf 140200686117051) (lf 140200686117051)) (node (lf 2056347) (lf 140753327358060) (lf 2056347) (lf 2056347)) (lf 3252619)) (node (node (lf 3825541159) (lf 1080987063388209192) (lf 3825541159) (lf 3825541159)) (node (lf 15503843527) (lf 140748226887688) (lf 15503843527) (lf 15503843527)) (node (lf 15638241445) (lf 8560226090190170095654) (lf 15638241445) (lf 15638241445)) (lf 3457359))) (node (node (node (lf 4899151881) (lf 11544059948) (lf 4899151881) (lf 4899151881)) (node (lf 8929061901273685835922) (lf 8855392024062220468288) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 44535523156041) (lf 6272631656766815633428) (lf 44535523156041) (lf 44535523156041)) (node (lf 16175194319) (lf 8707908152260916215888) (lf 16175194319) (lf 16175194319))) (node (node (lf 12282159251) (lf 1008889885857480728) (lf 12282159251) (lf 12282159251)) (node (lf 12953526425) (lf 1004403881905946644) (lf 12953526425) (lf 12953526425)) (node (lf 1728711) (lf 1044928582776586282) (lf 1728711) (lf 1728711)) (lf 16443580633)) (node (node (lf 88521357582479) (lf 112160789856286) (lf 88521357582479) (lf 88521357582479)) (node (lf 17114325151) (lf 1099000916571226162) (lf 17114325151) (lf 17114325151)) (node (lf 1843423) (lf 1153014974101405732) (lf 1843423) (lf 1843423)) (lf 3359007)) (node (node (lf 10994520700901422022666) (lf 123156845821996) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 128106595147913) (lf 6936741458422261956616) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257863) (lf 6936804531906789441586) (lf 15638257863) (lf 15638257863)) (lf 3342691)))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 1597573) (lf 1597573)) (node (lf 59927477723173) (lf 116560447045686) (lf 59927477723173) (lf 59927477723173)) (node (lf 13893214411) (lf 8560145008904202862600) (lf 13893214411) (lf 13893214411)) (node (lf 1080992019110461640) (lf 9002857885863061717048) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 13624500363) (lf 1080969474624847936) (lf 13624500363) (lf 13624500363)) (node (lf 7852040213) (lf 9372026963314640552008) (lf 7852040213) (lf 7852040213)) (node (lf 123709085573321) (lf 1153019371074240532) (lf 123709085573321) (lf 123709085573321)) (lf 141303419363537)) (node (node (lf 101715094446217) (lf 7600959361861928157208) (lf 101715094446217) (lf 101715094446217)) (node (lf 9224227824150620029098) (lf 127557510103144) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101272265) (lf 140749837697080) (lf 15101272265) (lf 15101272265)) (lf 1144052310303654074)) (node (node (lf 352291) (lf 12482723880) (lf 352291) (lf 352291)) (node (lf 1153027620231119008) (lf 140752455188542) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1892581) (lf 8781496945983028166692) (lf 1892581) (lf 1892581)) (lf 3277107))) (node (node (node (lf 4630814725) (lf 10939990040) (lf 4630814725) (lf 4630814725)) (node (lf 12819161231) (lf 112162668904506) (lf 12819161231) (lf 12819161231)) (node (lf 14027432133) (lf 1044923084010487822) (lf 14027432133) (lf 14027432133)) (node (lf 13429734148749317144620) (lf 8707746011679214305340) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 5435940873) (lf 13826023502) (lf 5435940873) (lf 5435940873)) (node (lf 105015777091751) (lf 9372026966613175435342) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728659) (lf 9003074038853966594068) (lf 1728659) (lf 1728659)) (lf 16846315699)) (node (node (lf 1269907) (lf 139648178307096) (lf 1269907) (lf 1269907)) (node (lf 35738356244511) (lf 1004407181514620964) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810643) (lf 140750643003460) (lf 1810643) (lf 1810643)) (lf 9445881518900173848766)) (node (node (lf 10847144912192706764834) (lf 1144024264971190312) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 125908377247941) (lf 7674512142180183867400) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876069) (lf 6936741474914936373286) (lf 1876069) (lf 1876069)) (lf 3522881))) (node (node (node (lf 9597689991) (lf 107214597963816) (lf 9597689991) (lf 9597689991)) (node (lf 1369155863667114024) (lf 109964048269376) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 114912858300559) (lf 8781587005880947834894) (lf 114912858300559) (lf 114912858300559)) (node (lf 1957999) (lf 8560172060188781084734) (lf 1957999) (lf 1957999))) (node (node (lf 117108257235077) (lf 7379409281792660979736) (lf 117108257235077) (lf 117108257235077)) (node (lf 3825655849) (lf 1004406080123928584) (lf 3825655849) (lf 3825655849)) (node (lf 974937) (lf 801732003874881574) (lf 974937) (lf 974937)) (lf 17114783975)) (node (node (lf 1810593) (lf 8855274911780210950174) (lf 1810593) (lf 1810593)) (node (lf 12953575583) (lf 140752454991910) (lf 12953575583) (lf 12953575583)) (node (lf 6510321741) (lf 6789149506826970382372) (lf 6510321741) (lf 6510321741)) (lf 3326211)) (node (node (lf 57727112241161) (lf 1144046255204073512) (lf 57727112241161) (lf 57727112241161)) (node (lf 1646665) (lf 7674584199774221926408) (lf 1646665) (lf 1646665)) (node (lf 16443547845) (lf 8707691958588081111082) (lf 16443547845) (lf 16443547845)) (lf 3359063))) (node (node (node (lf 110511187370117) (lf 900827140072210486) (lf 110511187370117) (lf 110511187370117)) (node (lf 7852204083) (lf 123158187999296) (lf 7852204083) (lf 7852204083)) (node (lf 5436465225) (lf 7010501419716539875348) (lf 5436465225) (lf 5436465225)) (node (lf 9372026984762366017742) (lf 1153052360450097232) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 6715326495144419672198) (lf 8264916047727113371672) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638710399019) (lf 1004417076045676564) (lf 34638710399019) (lf 34638710399019)) (node (lf 2023647) (lf 140748898172970) (lf 2023647) (lf 2023647)) (lf 17248886969)) (node (node (lf 8191075032088930599054) (lf 9371954882630858309662) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4362592313) (lf 1044957721445335096) (lf 4362592313) (lf 4362592313)) (node (lf 1843297) (lf 8707664933691781955620) (lf 1843297) (lf 1843297)) (lf 3490079)) (node (node (lf 11611234443) (lf 7379535399074901999670) (lf 11611234443) (lf 11611234443)) (node (lf 128107668906181) (lf 6936804508817045258248) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577781927) (lf 1153022671622438962) (lf 16577781927) (lf 16577781927)) (lf 3309929)))) (node (node (node (node (lf 1597575) (lf 3441023) (lf 1597575) (lf 1597575)) (node (lf 12684992683) (lf 139650191573046) (lf 12684992683) (lf 12684992683)) (node (lf 13893197963) (lf 9002947931467330224136) (lf 13893197963) (lf 13893197963)) (node (lf 7181262891) (lf 8707800052675719594040) (lf 7181262891) (lf 7181262891))) (node (node (lf 1679493) (lf 1144021520621748288) (lf 1679493) (lf 1679493)) (node (lf 34638441930791) (lf 116561923440716) (lf 34638441930791) (lf 34638441930791)) (node (lf 132505178579145) (lf 8707691946493453205524) (lf 132505178579145) (lf 132505178579145)) (lf 141303419314385)) (node (node (lf 119309428072601) (lf 9371846792941266337816) (lf 119309428072601) (lf 119309428072601)) (node (lf 9224227823600260169882) (lf 134155385176180) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14564270233) (lf 1044938478381236284) (lf 14564270233) (lf 14564270233)) (lf 14093884496544365527102)) (node (node (lf 1400995) (lf 927847081589604392) (lf 1400995) (lf 1400995)) (node (lf 1630403) (lf 1071972723750453328) (lf 1630403) (lf 1630403)) (node (lf 1876131) (lf 8707718976887310499876) (lf 1876131) (lf 1876131)) (lf 3408183))) (node (node (node (lf 13221568645) (lf 107212987236382) (lf 13221568645) (lf 13221568645)) (node (lf 104465014505614) (lf 9371873833230728282170) (lf 104465014505614) (lf 104465014505614)) (node (lf 14832738501) (lf 140748226936846) (lf 14832738501) (lf 14832738501)) (node (lf 132507057873069) (lf 8707800054874742849596) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10134659219) (lf 1080987068958376032) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669479) (lf 9372026969911710318676) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762089264516544363790356) (lf 765702107344224292) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16443547861)) (node (node (lf 10671579275) (lf 1008893184392364062) (lf 10671579275) (lf 10671579275)) (node (lf 69823350956063) (lf 1044957720103157796) (lf 69823350956063) (lf 69823350956063)) (node (lf 1827019) (lf 1098992669026058320) (lf 1827019) (lf 1827019)) (lf 17249067201)) (node (node (lf 15503646887) (lf 13690830888) (lf 15503646887) (lf 15503646887)) (node (lf 8412634141899923931268) (lf 801728703729385480) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258149) (lf 8781478932684030279718) (lf 7047258149) (lf 7047258149)) (lf 3293509))) (node (node (node (lf 10134610055) (lf 112163272884264) (lf 10134610055) (lf 10134610055)) (node (lf 102816619585683) (lf 8855355995265201438784) (lf 102816619585683) (lf 102816619585683)) (node (lf 113813078204559) (lf 801728704534691860) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203907735787) (lf 1153035866567475262) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 2080579607) (lf 86871619387416) (lf 2080579607) (lf 2080579607)) (node (lf 31339772715033) (lf 87970460360718) (lf 31339772715033) (lf 31339772715033)) (node (lf 581655) (lf 1044926383753330726) (lf 581655) (lf 581655)) (lf 16577896681)) (node (node (lf 1810621) (lf 7527136360068471586846) (lf 1810621) (lf 1810621)) (node (lf 105015911309471) (lf 1004406082405629994) (lf 105015911309471) (lf 105015911309471)) (node (lf 1843421) (lf 8781397866791225835556) (lf 1843421) (lf 1843421)) (lf 3293449)) (node (node (lf 31338833158153) (lf 102266124582956) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729796874249) (lf 1153011673687425032) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892455) (lf 7674692304856976687146) (lf 1892455) (lf 1892455)) (lf 3318163))) (node (node (node (lf 900803497552822404) (lf 13087719478) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 3422855189) (lf 139650862661696) (lf 3422855189) (lf 3422855189)) (node (lf 53331750395977) (lf 1153011674492731412) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584211053) (lf 1153052362060709992) (lf 7584211053) (lf 7584211053))) (node (node (lf 10330428896601853558792) (lf 8264961083723387158552) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 94905178124558541550600218) (lf 122606553661476) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2023575) (lf 936846589766008882) (lf 2023575) (lf 2023575)) (lf 1153056760913526968)) (node (node (lf 8191210140077751713934) (lf 11543085096) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115691421857) (lf 950373883201585212) (lf 106115691421857) (lf 106115691421857)) (node (lf 1585320401457348688) (lf 7010591500505180471332) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3227941)) (node (node (lf 15772115115) (lf 8855274924974350483510) (lf 15772115115) (lf 15772115115)) (node (lf 119311039013001) (lf 8560117987306438590472) (lf 119311039013001) (lf 119311039013001)) (node (lf 13282160193960349040712) (lf 9002857882564526833714) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3244397))))) (node (node (node (node (node (lf 90119) (lf 3244399) (lf 90119) (lf 90119)) (node (lf 7315234859) (lf 105565330604086) (lf 7315234859) (lf 7315234859)) (node (lf 8560226109437932765320) (lf 7674692286165279014920) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16175145191) (lf 1153035865762168882) (lf 16175145191) (lf 16175145191))) (node (node (lf 1171595) (lf 12483584058) (lf 1171595) (lf 1171595)) (node (lf 7852236857) (lf 113263120072776) (lf 7852236857) (lf 7852236857)) (node (lf 62128917192777) (lf 9002776801278559600660) (lf 62128917192777) (lf 62128917192777)) (lf 7584194641)) (node (node (lf 88520954929301) (lf 8855274908481676066840) (lf 88520954929301) (lf 88520954929301)) (node (lf 138001394393259) (lf 122607493185586) (lf 138001394393259) (lf 138001394393259)) (node (lf 6510288969) (lf 140749435043890) (lf 6510288969) (lf 6510288969)) (lf 2056315)) (node (node (lf 123705863954585) (lf 12214255656) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115557171361) (lf 1098994320172548156) (lf 106115557171361) (lf 106115557171361)) (node (lf 9445746397716005191888) (lf 9002839860469435924516) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3326247))) (node (node (node (lf 1597587) (lf 107212584583192) (lf 1597587) (lf 1597587)) (node (lf 1062952877763674276) (lf 8855301948771138011194) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12249124504285802504266) (lf 765699907113009166) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 16846282987) (lf 1153055657374416952) (lf 16846282987) (lf 16846282987))) (node (node (lf 10671480971) (lf 1144024269602144328) (lf 10671480971) (lf 10671480971)) (node (lf 93696104730989123407855638) (lf 8265096221399022469198) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1080987069898670284) (lf 8707709960891962720276) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 1153054011731804368)) (node (node (lf 7969822186296669536392) (lf 113259898847256) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115557187757) (lf 1004396186398179364) (lf 106115557187757) (lf 106115557187757)) (node (lf 1007699) (lf 936853186835775550) (lf 1007699) (lf 1007699)) (lf 141304358985919)) (node (node (lf 88255274378863047984037892) (lf 1144019866924613672) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681115941660810297348) (lf 140753327874156) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990891) (lf 1153035864822644772) (lf 1990891) (lf 1990891)) (lf 3391803))) (node (node (node (lf 13221666949) (lf 900827138461597726) (lf 13221666949) (lf 13221666949)) (node (lf 368681) (lf 123157785346106) (lf 368681) (lf 368681)) (node (lf 61028331806735) (lf 7010591488410552565774) (lf 61028331806735) (lf 61028331806735)) (node (lf 130307497500845) (lf 1153049060572987452) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1220629) (lf 16107462768) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 139654083887216) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002018649834406084) (lf 882795697656070180) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 8523800631)) (node (node (lf 1319067) (lf 6863008537417445982238) (lf 1319067) (lf 1319067)) (node (lf 106115691405495) (lf 140751649669156) (lf 106115691405495) (lf 106115691405495)) (node (lf 1728667) (lf 140753058922600) (lf 1728667) (lf 1728667)) (lf 17248821441)) (node (node (lf 31338833174565) (lf 1144027563506122792) (lf 31338833174565) (lf 31338833174565)) (node (lf 13893181639) (lf 936836692550746120) (lf 13893181639) (lf 13893181639)) (node (lf 15906709733) (lf 8781496947082539794470) (lf 15906709733) (lf 15906709733)) (lf 3359055))) (node (node (node (lf 7305658333200028598407) (lf 1597480) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1089973376620322978) (lf 8855365002464456196160) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8781650092566125265038) (lf 1062937482922655764) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194343) (lf 1153052359242137662) (lf 16175194343) (lf 16175194343))) (node (node (lf 10268893319) (lf 918817891967893528) (lf 10268893319) (lf 10268893319)) (node (lf 106115288719513) (lf 1004392886789505044) (lf 106115288719513) (lf 106115288719513)) (node (lf 1777863) (lf 846770199171924010) (lf 1777863) (lf 1777863)) (lf 17248985321)) (node (node (lf 10551960982613777399822) (lf 8855337962174994251806) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819292319) (lf 950362887414054962) (lf 12819292319) (lf 12819292319)) (node (lf 778319) (lf 7674611236765148987428) (lf 778319) (lf 778319)) (lf 3424537)) (node (node (lf 7046766601) (lf 113261241024556) (lf 7046766601) (lf 7046766601)) (node (lf 110514274869385) (lf 8781397851398063046664) (lf 110514274869385) (lf 110514274869385)) (node (lf 6912794663) (lf 8707718980185845383210) (lf 6912794663) (lf 6912794663)) (lf 3514795)))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 1138821) (lf 1138821)) (node (lf 4094009381) (lf 8265069186607118663734) (lf 4094009381) (lf 4094009381)) (node (lf 5302231115) (lf 1153024867827154952) (lf 5302231115) (lf 5302231115)) (node (lf 132506789388489) (lf 7010609525898806263864) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11476787339) (lf 918841539252813888) (lf 11476787339) (lf 11476787339)) (node (lf 4093943829) (lf 8855446071655795523656) (lf 4093943829) (lf 4093943829)) (node (lf 114912858317001) (lf 7010564470111323176980) (lf 114912858317001) (lf 114912858317001)) (lf 132507192107217)) (node (node (lf 101715094462601) (lf 7600923333064909127704) (lf 101715094462601) (lf 101715094462601)) (node (lf 102816351084699) (lf 122608164274236) (lf 102816351084699) (lf 102816351084699)) (node (lf 14564368585) (lf 1062950677867495480) (lf 14564368585) (lf 14564368585)) (lf 17114816699)) (node (node (lf 1008911880453079192) (lf 927843783054671912) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 869299194305118368) (lf 140752455172156) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 843877) (lf 7674692301558441803812) (lf 843877) (lf 843877)) (lf 3326251))) (node (node (node (lf 4630585349) (lf 918841536568459288) (lf 4630585349) (lf 4630585349)) (node (lf 12819193999) (lf 8855337977568157040698) (lf 12819193999) (lf 12819193999)) (node (lf 13758980293) (lf 855771899660582926) (lf 13758980293) (lf 13758980293)) (node (lf 15772246187) (lf 1153025970828460092) (lf 15772246187) (lf 15772246187))) (node (node (lf 13892837519) (lf 1080977171206242382) (lf 13892837519) (lf 13892837519)) (node (lf 101717107957927) (lf 123159127523406) (lf 101717107957927) (lf 101717107957927)) (node (lf 1745107) (lf 1153025968144105492) (lf 1745107) (lf 1745107)) (lf 16443662515)) (node (node (lf 2080595979) (lf 123155503644696) (lf 2080595979) (lf 2080595979)) (node (lf 105565801365676) (lf 1004403882979688484) (lf 105565801365676) (lf 105565801365676)) (node (lf 1007643) (lf 936856485370658884) (lf 1007643) (lf 1007643)) (lf 9445881521099734106334)) (node (node (lf 1026915284114751620) (lf 1008916274136809512) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 112713432342661) (lf 6936615357632695353352) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990819) (lf 9003074047650059616292) (lf 1990819) (lf 1990819)) (lf 3408193))) (node (node (node (lf 2617319431) (lf 10940039198) (lf 2617319431) (lf 2617319431)) (node (lf 532521) (lf 7600959383852160712768) (lf 532521) (lf 532521)) (node (lf 100949364644900102929432590) (lf 8707709957593427836942) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1080994218401956012) (lf 1153052359107919932) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 14295408787) (lf 17046986878) (lf 14295408787) (lf 14295408787)) (node (lf 9076653868811560468630) (lf 1004393985495842824) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002017000365523092) (lf 1071946882005975076) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2023607)) (node (node (lf 1319061) (lf 9371765731446508404766) (lf 1319061) (lf 1319061)) (node (lf 12953575607) (lf 1004406082137194534) (lf 12953575607) (lf 12953575607)) (node (lf 9224371956932425629850) (lf 1099009161700474990) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3260675)) (node (node (lf 2751782921) (lf 15033172008) (lf 2751782921) (lf 2751782921)) (node (lf 13893165191) (lf 6125057697579801018376) (lf 13893165191) (lf 13893165191)) (node (lf 16443613413) (lf 6936777505910978658346) (lf 16443613413) (lf 16443613413)) (lf 3539279))) (node (node (node (lf 4899282953) (lf 13087637548) (lf 4899282953) (lf 4899282953)) (node (lf 4094107699) (lf 116561118134336) (lf 4094107699) (lf 4094107699)) (node (lf 53331750412365) (lf 6567779561946705330196) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114718443) (lf 8781695128555888640080) (lf 17114718443) (lf 17114718443))) (node (node (lf 10671546503) (lf 10200875032) (lf 10671546503) (lf 10671546503)) (node (lf 105565532897432) (lf 950362885400789012) (lf 105565532897432) (lf 105565532897432)) (node (lf 2023635) (lf 1062942981286101034) (lf 2023635) (lf 2023635)) (lf 16443580601)) (node (node (lf 105014166282391) (lf 113260301500446) (lf 105014166282391) (lf 105014166282391)) (node (lf 9371810785588751548574) (lf 140752455090226) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1827023) (lf 6789203550022498926628) (lf 1827023) (lf 1827023)) (lf 3408159)) (node (node (lf 10994736881380184383522) (lf 131952938975276) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 119311039013061) (lf 7674611221371986198536) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638257831) (lf 7010591508201761865778) (lf 15638257831) (lf 15638257831)) (lf 3178857)))) (node (node (node (node (lf 1138823) (lf 3359103) (lf 1138823) (lf 1138823)) (node (lf 103915460059301) (lf 123157516910646) (lf 103915460059301) (lf 103915460059301)) (node (lf 15772262603) (lf 1153025967338799112) (lf 15772262603) (lf 15772262603)) (node (lf 7449976939) (lf 1153024871048380472) (lf 7449976939) (lf 7449976939))) (node (node (lf 1417355) (lf 1080971125838446656) (lf 1417355) (lf 1417355)) (node (lf 11363716799950966112292) (lf 139651399532616) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 132505178595529) (lf 6936804515414115024916) (lf 132505178595529) (lf 132505178595529)) (lf 141303419347177)) (node (node (lf 119309428007061) (lf 7822320290746845429784) (lf 119309428007061) (lf 119309428007061)) (node (lf 9224227824150620029082) (lf 127558315409512) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843417) (lf 855787294031331388) (lf 1843417) (lf 1843417)) (lf 2089087)) (node (node (lf 417827) (lf 1144016568389681192) (lf 417827) (lf 417827)) (node (lf 1153027620096901280) (lf 950373883738456132) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 1925349) (lf 9002857874867945439268) (lf 1925349) (lf 1925349)) (lf 3391797))) (node (node (node (lf 1122437) (lf 13087473688) (lf 1122437) (lf 1122437)) (node (lf 16040583335) (lf 7822347331036307374138) (lf 16040583335) (lf 16040583335)) (node (lf 14832771277) (lf 1062937482520002574) (lf 14832771277) (lf 14832771277)) (node (lf 110016382146554406048989228) (lf 8781532987974186729532) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 663567) (lf 1008922877850550356) (lf 663567) (lf 663567)) (node (lf 105015777091735) (lf 139651802185806) (lf 105015777091735) (lf 105015777091735)) (node (lf 1744981) (lf 1153051256911921172) (lf 1744981) (lf 1744981)) (lf 9224480056519836713138)) (node (node (lf 1269899) (lf 837756396002148382) (lf 1269899) (lf 1269899)) (node (lf 69823350956091) (lf 950373881590972452) (lf 69823350956091) (lf 69823350956091)) (node (lf 1810635) (lf 1044949473497514064) (lf 1810635) (lf 1810635)) (lf 9408965512754617893054)) (node (node (lf 10847144904496058220550) (lf 927853678659469352) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 117111747289221) (lf 738678308946083848) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315726437) (lf 6936777503711955402790) (lf 7315726437) (lf 7315726437)) (lf 3547567))) (node (node (node (lf 10134560903) (lf 102265520603176) (lf 10134560903) (lf 10134560903)) (node (lf 1466419) (lf 9371846814931498893376) (lf 1466419) (lf 1466419)) (node (lf 131405666967751) (lf 738678309751390228) (lf 131405666967751) (lf 131405666967751)) (node (lf 69826572574799) (lf 8560226103384309628990) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14295408773) (lf 7600770210677578252312) (lf 14295408773) (lf 14295408773)) (node (lf 3825655833) (lf 1044951121154342920) (lf 3825655833) (lf 3825655833)) (node (lf 729111) (lf 828753601639153702) (lf 729111) (lf 729111)) (lf 17114783927)) (node (node (lf 1548437) (lf 102265185058846) (lf 1548437) (lf 1548437)) (node (lf 17114341567) (lf 950357389318963242) (lf 17114341567) (lf 17114341567)) (node (lf 6241820749) (lf 6936723459416915230756) (lf 6241820749) (lf 6241820749)) (lf 3350935)) (node (node (lf 3825541157) (lf 17046683688) (lf 3825541157) (lf 3825541157)) (node (lf 57729796874309) (lf 8560027915313891016712) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547813) (lf 9002839863767970807850) (lf 16443547813) (lf 16443547813)) (lf 3424599))) (node (node (node (lf 83572078723204) (lf 918841538581725238) (lf 83572078723204) (lf 83572078723204)) (node (lf 4094058533) (lf 9371954901322555981888) (lf 4094058533) (lf 4094058533)) (node (lf 62128917192783) (lf 7674584206371291693076) (lf 62128917192783) (lf 62128917192783)) (node (lf 1974385) (lf 1153055658985029712) (lf 1974385) (lf 1974385))) (node (node (lf 1253401) (lf 94568200896536) (lf 1253401) (lf 1253401)) (node (lf 33539064487979) (lf 1099000914557960212) (lf 33539064487979) (lf 33539064487979)) (node (lf 1826967) (lf 828760198708920370) (lf 1826967) (lf 1826967)) (lf 17248755897)) (node (node (lf 8191210140627843104918) (lf 131951999451166) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4362575929) (lf 1099000916973879352) (lf 4362575929) (lf 4362575929)) (node (lf 12986944728738600517712) (lf 9002812838871671652388) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3522847)) (node (node (lf 15772000427) (lf 7600896327959819272246) (lf 15772000427) (lf 15772000427)) (node (lf 119310502109321) (lf 7010591485112017682440) (lf 119310502109321) (lf 119310502109321)) (node (lf 15503777959) (lf 7010609522600271380530) (lf 15503777959) (lf 15503777959)) (lf 3342697)))) (node (node (node (node (lf 1204363) (lf 3473791) (lf 1204363) (lf 1204363)) (node (lf 15906218155) (lf 7379562422871689527354) (lf 15906218155) (lf 15906218155)) (node (lf 8634004080183119200394) (lf 1153035862943596552) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040960235) (lf 1153035866164822072) (lf 16040960235) (lf 16040960235))) (node (node (lf 1679533) (lf 918844288233209928) (lf 1679533) (lf 1679533)) (node (lf 34638307680295) (lf 8855446073854818779212) (lf 34638307680295) (lf 34638307680295)) (node (lf 132506252353741) (lf 9002839851673342902292) (lf 132506252353741) (lf 132506252353741)) (lf 9445818464107210014928)) (node (node (lf 119309428007049) (lf 8265060162915189489688) (lf 119309428007049) (lf 119309428007049)) (node (lf 1548349) (lf 17181597856) (lf 1548349) (lf 1548349)) (node (lf 1777817) (lf 1062952876890751036) (lf 1777817) (lf 1777817)) (lf 14093884494345342271550)) (node (node (lf 1466531) (lf 954868679756480552) (lf 1466531) (lf 1466531)) (node (lf 1663171) (lf 1099000918584492112) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 9002866882067200196644) (lf 1925351) (lf 1925351)) (lf 3424567))) (node (node (node (lf 1220741) (lf 878296495940796446) (lf 1220741) (lf 1220741)) (node (lf 130854635782310) (lf 8855392020763685584954) (lf 130854635782310) (lf 130854635782310)) (node (lf 15906480325) (lf 6936714440123032567822) (lf 15906480325) (lf 15906480325)) (node (lf 130307900154029) (lf 8781587031169715273788) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12013707411) (lf 15033720928) (lf 12013707411) (lf 12013707411)) (node (lf 105015642841255) (lf 139652204838996) (lf 105015642841255) (lf 105015642841255)) (node (lf 102762974726248130400632852) (lf 801730904363253796) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 134706416615636)) (node (node (lf 12550660251) (lf 1080950779504033822) (lf 12550660251) (lf 12550660251)) (node (lf 34638576148511) (lf 1062965521542905892) (lf 34638576148511) (lf 34638576148511)) (node (lf 2056415) (lf 140751448309840) (lf 2056415) (lf 2056415)) (lf 141304358904033)) (node (node (lf 15503515783) (lf 1144026463994478632) (lf 15503515783) (lf 15503515783)) (node (lf 8412670170696942895236) (lf 828750301493657608) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852630117) (lf 7231970444888118886438) (lf 7852630117) (lf 7852630117)) (lf 3342661))) (node (node (node (lf 11208351879) (lf 116561319460904) (lf 11208351879) (lf 11208351879)) (node (lf 133603213631667) (lf 112163071557696) (lf 133603213631667) (lf 133603213631667)) (node (lf 131405532717199) (lf 828750302298963988) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507192090831) (lf 8707908142365311565886) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 3691192343) (lf 819738698689347608) (lf 3691192343) (lf 3691192343)) (node (lf 4362543145) (lf 122606285078542) (lf 4362543145) (lf 4362543145)) (node (lf 974871) (lf 1098969579281874982) (lf 974871) (lf 974871)) (lf 16577896633)) (node (node (lf 990895282853200020) (lf 7822284265248361283614) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 140200551866551) (lf 1044951123436044330) (lf 140200551866551) (lf 140200551866551)) (node (lf 14832804045) (lf 1153012775078117412) (lf 14832804045) (lf 14832804045)) (lf 3326217)) (node (node (lf 57728185999397) (lf 105564659515436) (lf 57728185999397) (lf 57728185999397)) (node (lf 99135164195684672269221896) (lf 6789149491433807593480) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449944167) (lf 8560136020396645777450) (lf 7449944167) (lf 7449944167)) (lf 3375457))) (node (node (node (lf 109961364447366) (lf 1144021519950659638) (lf 109961364447366) (lf 109961364447366)) (node (lf 7852154917) (lf 7600977402648716738632) (lf 7852154917) (lf 7852154917)) (node (lf 5436448841) (lf 6936723450620822208532) (lf 5436448841) (lf 5436448841)) (node (lf 62129856913489) (lf 1153055660595642472) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10330573011789929414664) (lf 100065759117336) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105016045559987) (lf 116009618112550) (lf 105016045559987) (lf 105016045559987)) (node (lf 9076798002143725928598) (lf 1044932980823097394) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 1153056760913395896)) (node (node (lf 10805829785) (lf 837769590141796392) (lf 10805829785) (lf 10805829785)) (node (lf 141300197744829) (lf 1004417078730031164) (lf 141300197744829) (lf 141300197744829)) (node (lf 1585320401457315920) (lf 7674674287159932289060) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3326245)) (node (node (lf 8633913990596238000266) (lf 102266795671606) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128107132035209) (lf 8707691939896383438856) (lf 128107132035209) (lf 128107132035209)) (node (lf 13282160193960349040680) (lf 1153024870645727282) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3309933))))) (node (node (node (node (node (lf 548875) (lf 3342703) (lf 548875) (lf 548875)) (node (lf 33538124898341) (lf 9371810780636921724982) (lf 33538124898341) (lf 33538124898341)) (node (lf 8560262138234951729288) (lf 8560136001704948105224) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789404873) (lf 9003074055346641010738) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1269899) (lf 13087752250) (lf 1269899) (lf 1269899)) (node (lf 3825508373) (lf 9371873840927309676616) (lf 3825508373) (lf 3825508373)) (node (lf 6510223433) (lf 1153014973027663892) (lf 6510223433) (lf 6510223433)) (lf 7584161873)) (node (node (lf 101715094462613) (lf 102264782405656) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015911276715) (lf 116010826072120) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510288921) (lf 846777895753318456) (lf 6510288921) (lf 6510288921)) (lf 8523833403)) (node (node (lf 12953329817) (lf 1144014369366392872) (lf 12953329817) (lf 12953329817)) (node (lf 141300197728441) (lf 140750105501756) (lf 141300197728441) (lf 141300197728441)) (node (lf 8302034753247350751392) (lf 1153022670682914852) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3162411))) (node (node (node (lf 7158066364012550996100) (lf 819744752580083736) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12819194023) (lf 105565599039546) (lf 12819194023) (lf 12819194023)) (node (lf 12249124504285802504260) (lf 801728704132038670) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 16040943819) (lf 8560145037491505184828) (lf 16040943819) (lf 16040943819))) (node (node (lf 13892706443) (lf 1008918479804039244) (lf 13892706443) (lf 13892706443)) (node (lf 93696104703966975552176150) (lf 116562057658446) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1080987069898670280) (lf 9002857866071852417044) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 1153054011597586640)) (node (node (lf 7969822190145161576584) (lf 9371873814539030609944) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12953559227) (lf 950357388916310052) (lf 12953559227) (lf 12953559227)) (node (lf 679963) (lf 1044939577892864062) (lf 679963) (lf 679963)) (lf 140204578889919)) (node (node (lf 94569074278532) (lf 918844280247222312) (lf 94569074278532) (lf 94569074278532)) (node (lf 97926681115943859833552900) (lf 140753462091886) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925315) (lf 8707908128071660404772) (lf 1925315) (lf 1925315)) (lf 3506491))) (node (node (node (lf 13221798021) (lf 954870333990141982) (lf 13221798021) (lf 13221798021)) (node (lf 532525) (lf 9371954898024021098554) (lf 532525) (lf 532525)) (node (lf 100949364644900102929465414) (lf 7231970431693979353102) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1080994218402152652) (lf 8781713131959281877052) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1677893637) (lf 16107044931) (lf 1677893637) (lf 1677893637)) (node (lf 9076653869361651925142) (lf 116009215262728) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8117540287063797563540) (lf 936838893184614436) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 2023667)) (node (node (lf 1269909) (lf 7084369466302363254814) (lf 1269909) (lf 1269909)) (node (lf 12953575611) (lf 140752454975524) (lf 12953575611) (lf 12953575611)) (node (lf 2056395) (lf 1071986464424575084) (lf 2056395) (lf 2056395)) (lf 1157564758318907584)) (node (node (lf 22542605918217) (lf 1080980466318344232) (lf 22542605918217) (lf 22542605918217)) (node (lf 15503794375) (lf 1044923083607834632) (lf 15503794375) (lf 15503794375)) (node (lf 16443580645) (lf 1153024869840420902) (lf 16443580645) (lf 16443580645)) (lf 3408207))) (node (node (node (lf 1122313) (lf 927848737165393964) (lf 1122313) (lf 1122313)) (node (lf 1089971177395601554) (lf 113262583201856) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8781650092016033906830) (lf 1098966279941685268) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203907735759) (lf 1153055657777070142) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 12282175639) (lf 927825091356852248) (lf 12282175639) (lf 12282175639)) (node (lf 12953526455) (lf 950352989795991572) (lf 12953526455) (lf 12953526455)) (node (lf 2023641) (lf 855777398426681386) (lf 2023641) (lf 2023641)) (lf 17248985305)) (node (node (lf 10551960982613777367054) (lf 109961766567966) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 17114325175) (lf 950363986925699122) (lf 17114325175) (lf 17114325175)) (node (lf 1040479) (lf 8707628904894762926116) (lf 1040479) (lf 1040479)) (lf 3490073)) (node (node (lf 57728185999369) (lf 8265096202707324796972) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107132035271) (lf 1153012773199069192) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040927463) (lf 9003074050948594499626) (lf 16040927463) (lf 16040927463)) (lf 3539297)))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (node (lf 7315234853) (lf 113261912113206) (lf 7315234853) (lf 7315234853)) (node (lf 7181279307) (lf 7231979435594699227144) (lf 7181279307) (lf 7181279307)) (node (lf 15638241481) (lf 7674692312553558081592) (lf 15638241481) (lf 15638241481))) (node (node (lf 13624270987) (lf 954870336271843392) (lf 13624270987) (lf 13624270987)) (node (lf 7852236837) (lf 123158724870216) (lf 7852236837) (lf 7852236837)) (node (lf 123709085573325) (lf 8707664924895688933396) (lf 123709085573325) (lf 123709085573325)) (lf 141303419363561)) (node (node (lf 88520954912905) (lf 8265006119719660945432) (lf 88520954912905) (lf 88520954912905)) (node (lf 138001260109995) (lf 116012436684880) (lf 138001260109995) (lf 138001260109995)) (node (lf 1777877) (lf 1071957877122252856) (lf 1777877) (lf 1777877)) (lf 16846315707)) (node (node (lf 303139) (lf 1008908577555300392) (lf 303139) (lf 303139)) (node (lf 1153027620231151800) (lf 1098994320306765886) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 876647) (lf 8560136017098110894116) (lf 876647) (lf 876647)) (lf 3178801))) (node (node (node (lf 2483200005) (lf 1008913529116033048) (lf 2483200005) (lf 2483200005)) (node (lf 16040583339) (lf 109963645616186) (lf 16040583339) (lf 16040583339)) (node (lf 15906480331) (lf 882793497424855054) (lf 15906480331) (lf 15906480331)) (node (lf 1941613) (lf 7674728343549600366652) (lf 1941613) (lf 1941613))) (node (node (lf 927828394254614662) (lf 1080977173353726030) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 101717107957911) (lf 9371954909019137376334) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728707) (lf 1153035863748902932) (lf 1728707) (lf 1728707)) (lf 16846348531)) (node (node (lf 3959676955) (lf 9371954879332323426328) (lf 3959676955) (lf 3959676955)) (node (lf 1564735) (lf 950362886474530852) (lf 1564735) (lf 1564735)) (node (lf 104576584825608356753915930) (lf 1062957274937262148) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 9445881521099733975230)) (node (node (lf 1368103) (lf 1080973869248479272) (lf 1368103) (lf 1368103)) (node (lf 125908377215173) (lf 6789068426640514777096) (lf 125908377215173) (lf 125908377215173)) (node (lf 1597603) (lf 1153051257985663012) (lf 1597603) (lf 1597603)) (lf 3440961))) (node (node (node (lf 2617368583) (lf 13087522846) (lf 2617368583) (lf 2617368583)) (node (lf 925737) (lf 8265042170506912530496) (lf 925737) (lf 925737)) (node (lf 100949364644899552838074382) (lf 1153024868229808142) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1067481769849749676) (lf 1153055657642852412) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10268876933) (lf 17047249022) (lf 10268876933) (lf 10268876933)) (node (lf 1515577) (lf 1004403881100640264) (lf 1515577) (lf 1515577)) (node (lf 729171) (lf 1098968479770247204) (lf 729171) (lf 729171)) (lf 17114783987)) (node (node (lf 12684894357) (lf 7084387480700872769566) (lf 12684894357) (lf 12684894357)) (node (lf 106115691372703) (lf 950373881725190182) (lf 106115691372703) (lf 106115691372703)) (node (lf 1810525) (lf 140753461575790) (lf 1810525) (lf 1810525)) (lf 3285391)) (node (node (lf 7046766631) (lf 1144037459110920232) (lf 7046766631) (lf 7046766631)) (node (lf 15503777927) (lf 6789140484234552836104) (lf 15503777927) (lf 15503777927)) (node (lf 15906676933) (lf 8707664936990316838954) (lf 15906676933) (lf 15906676933)) (lf 3375445))) (node (node (node (lf 79791760605869319544422404) (lf 1144021519279570988) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3825623077) (lf 9371900858127027437632) (lf 3825623077) (lf 3825623077)) (node (lf 5436465229) (lf 6789140490831622602772) (lf 5436465229) (lf 5436465229)) (node (lf 17114718439) (lf 1153049061915164752) (lf 17114718439) (lf 17114718439))) (node (node (lf 12282224791) (lf 1143997876691861528) (lf 12282224791) (lf 12282224791)) (node (lf 1531963) (lf 1004406080929234964) (lf 1531963) (lf 1531963)) (node (lf 1728663) (lf 1071950180540858410) (lf 1728663) (lf 1728663)) (lf 16443449529)) (node (node (lf 105014166282383) (lf 116558836432926) (lf 105014166282383) (lf 105014166282383)) (node (lf 1581121) (lf 1004407182856798264) (lf 1581121) (lf 1581121)) (node (lf 2089183) (lf 6936777502612443775012) (lf 2089183) (lf 2089183)) (lf 3440927)) (node (node (lf 10994736873683535806474) (lf 139649520484396) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 128107132035269) (lf 7674647250169005228040) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911047) (lf 8707691962986127622194) (lf 16040911047) (lf 16040911047)) (lf 3211625)))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (node (lf 11611234469) (lf 9371954895824997842998) (lf 11611234469) (lf 11611234469)) (node (lf 13758980235) (lf 8560226073697495678984) (lf 13758980235) (lf 13758980235)) (node (lf 7315742763) (lf 1153025970560024632) (lf 7315742763) (lf 7315742763))) (node (node (lf 1679499) (lf 12886237248) (lf 1679499) (lf 1679499)) (node (lf 11363716799950966112276) (lf 8265069198701746569292) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 132506252353743) (lf 7010591491709087449108) (lf 132506252353743) (lf 132506252353743)) (lf 132507057856721)) (node (node (lf 101715631349897) (lf 8265042148516679974936) (lf 101715631349897) (lf 101715631349897)) (node (lf 9224227824150619963546) (lf 129756533358700) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101272217) (lf 882808891795603516) (lf 15101272217) (lf 15101272217)) (lf 14093884496544902529118)) (node (node (lf 1351843) (lf 900825483422728232) (lf 1351843) (lf 1351843)) (node (lf 565315) (lf 1044951125986181200) (lf 565315) (lf 565315)) (node (lf 1990885) (lf 1153024869706203172) (lf 1990885) (lf 1990885)) (lf 3506485))) (node (node (node (lf 10000343173) (lf 1144003925751349272) (lf 10000343173) (lf 10000343173)) (node (lf 16040386703) (lf 8855364999165921312826) (lf 16040386703) (lf 16040386703)) (node (lf 15906513101) (lf 1071944681774759950) (lf 15906513101) (lf 15906513101)) (node (lf 13429720636300764741676) (lf 1153029269363392572) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 663561) (lf 14228414548) (lf 663561) (lf 663561)) (node (lf 135802505339063) (lf 123159530176596) (lf 135802505339063) (lf 135802505339063)) (node (lf 64327135043605) (lf 1153055654958497812) (lf 64327135043605) (lf 64327135043605)) (lf 2007157)) (node (node (lf 1532059) (lf 864777994169024542) (lf 1532059) (lf 1532059)) (node (lf 35738356211743) (lf 1004417077119418404) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056413) (lf 1062963872007028816) (lf 2056413) (lf 2056413)) (lf 17249067249)) (node (node (lf 88859811120682653817520134) (lf 1008918473160097832) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412670172896167502018) (lf 747685508200841224) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852597349) (lf 7674674288259443916838) (lf 7852597349) (lf 7852597349)) (lf 3195205))) (node (node (node (lf 11208302727) (lf 105564055535656) (lf 11208302727) (lf 11208302727)) (node (lf 3959873587) (lf 7600977398250670227520) (lf 3959873587) (lf 3959873587)) (node (lf 114912858267791) (lf 747685509006147604) (lf 114912858267791) (lf 114912858267791)) (node (lf 13503584177088541573222) (lf 8781587032269226901566) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 954846693886673028) (lf 8264852997332330070040) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35737953558569) (lf 1044957718224109576) (lf 35737953558569) (lf 35737953558569)) (node (lf 778263) (lf 846768000148668454) (lf 778263) (lf 778263)) (lf 16577781943)) (node (node (lf 1810581) (lf 9371783745845017919518) (lf 1810581) (lf 1810581)) (node (lf 140200686117023) (lf 950360687853895722) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101305045) (lf 7674593222366639472676) (lf 15101305045) (lf 15101305045)) (lf 3547567)) (node (node (lf 2751766537) (lf 8855256905078282829868) (lf 2751766537) (lf 2751766537)) (node (lf 44535120437257) (lf 8707601867903835865096) (lf 44535120437257) (lf 44535120437257)) (node (lf 15369543845) (lf 1153022671085568042) (lf 15369543845) (lf 15369543845)) (lf 3473751))) (node (node (node (lf 900803497552822404) (lf 1008913531129298998) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 4094058517) (lf 131954281152576) (lf 4094058517) (lf 4094058517)) (node (lf 6510223439) (lf 8707601874500905631764) (lf 6510223439) (lf 6510223439)) (node (lf 62129856946281) (lf 8781713156148537688168) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13745439023113) (lf 7084369463003828371480) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638576115755) (lf 140752454844436) (lf 34638576115755) (lf 34638576115755)) (node (lf 2023623) (lf 846774597218435122) (lf 2023623) (lf 2023623)) (lf 15638143161)) (node (node (lf 8191210140627843104910) (lf 9372026940224896368670) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1441187619047702584) (lf 1004407183125233724) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 12986944728738600517712) (lf 1153019372147982372) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3178789)) (node (node (lf 129205167038635) (lf 7822257256844736544822) (lf 129205167038635) (lf 129205167038635)) (node (lf 128106595131529) (lf 7231952413996934955016) (lf 128106595131529) (lf 128106595131529)) (node (lf 9076870068535266164902) (lf 8560136024794692288562) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3178861)))) (node (node (node (node (lf 1335435) (lf 3506559) (lf 1335435) (lf 1335435)) (node (lf 12684992677) (lf 7600923351756606799930) (lf 12684992677) (lf 12684992677)) (node (lf 1679437) (lf 1153049057083326472) (lf 1679437) (lf 1679437)) (node (lf 16846266603) (lf 8707908139066776682552) (lf 16846266603) (lf 16846266603))) (node (node (lf 112161729888388) (lf 1008916280780783688) (lf 112161729888388) (lf 112161729888388)) (node (lf 34638307581975) (lf 123158993305676) (lf 34638307581975) (lf 34638307581975)) (node (lf 132506252353737) (lf 1153022669609173012) (lf 132506252353737) (lf 132506252353737)) (lf 1153054011731837160)) (node (node (lf 6789122479188201341064) (lf 8855355973274968883224) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4362575931) (lf 17181696160) (lf 4362575931) (lf 4362575931)) (node (lf 761931) (lf 1071960076145508412) (lf 761931) (lf 761931)) (lf 115457101795695841518534718)) (node (node (lf 1351717) (lf 1008911876090232872) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 140751650029648) (lf 1613893) (lf 1613893)) (node (lf 1990887) (lf 1153025969217847332) (lf 1990887) (lf 1990887)) (lf 3506487))) (node (node (node (lf 1351813) (lf 819744752982736926) (lf 1351813) (lf 1351813)) (node (lf 130853293572238) (lf 116560715481146) (lf 130853293572238) (lf 130853293572238)) (node (lf 15906611405) (lf 1153011674090078222) (lf 15906611405) (lf 15906611405)) (node (lf 132507057823949) (lf 1153035866433257532) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 12013723795) (lf 15033983072) (lf 12013723795) (lf 12013723795)) (node (lf 135801968418983) (lf 131956428636256) (lf 135801968418983) (lf 135801968418983)) (node (lf 134704738771141) (lf 828752502127525924) (lf 134704738771141) (lf 134704738771141)) (lf 2023543)) (node (node (lf 12550627475) (lf 10603528222) (lf 12550627475) (lf 12550627475)) (node (lf 69823216705591) (lf 1062972118612672548) (lf 69823216705591) (lf 69823216705591)) (node (lf 1826971) (lf 1062977066146562152) (lf 1826971) (lf 1826971)) (lf 141304358904001)) (node (node (lf 127005875298439) (lf 1008919572671741992) (lf 127005875298439) (lf 127005875298439)) (node (lf 8412670172895966150788) (lf 846764700003172360) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693637) (lf 7674692302657953431590) (lf 7315693637) (lf 7315693637)) (lf 3375433))) (node (node (node (lf 13355835527) (lf 123158389325864) (lf 13355835527) (lf 13355835527)) (node (lf 133602945163411) (lf 9371864829330008408128) (lf 133602945163411) (lf 133602945163411)) (node (lf 8781650092566125297862) (lf 846764700808478740) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175194347) (lf 8781695118660283990078) (lf 16175194347) (lf 16175194347))) (node (node (lf 3691241495) (lf 837753097467265048) (lf 3691241495) (lf 3691241495)) (node (lf 4362543129) (lf 1004406080526581774) (lf 4362543129) (lf 4362543129)) (node (lf 103367511432038938879508502) (lf 140748629737510) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 17249001705)) (node (node (lf 1302559) (lf 8855301933377975222302) (lf 1302559) (lf 1302559)) (node (lf 12819325087) (lf 1062965521945559082) (lf 12819325087) (lf 12819325087)) (node (lf 1810645) (lf 6567806592340562624548) (lf 1810645) (lf 1810645)) (lf 3522833)) (node (node (lf 57727112224777) (lf 109962706092076) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754527527676485877768) (lf 6936723444023752441864) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7047274535) (lf 8707709972986590625834) (lf 7047274535) (lf 7047274535)) (lf 3408225))) (node (node (node (lf 109961364447364) (lf 878307492936286266) (lf 109961364447364) (lf 109961364447364)) (node (lf 7852154901) (lf 8265060189303468556360) (lf 7852154901) (lf 7852154901)) (node (lf 62128917192781) (lf 6789167512429386874900) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584211049) (lf 1153052362329145452) (lf 7584211049) (lf 7584211049))) (node (node (lf 10330573028832560988180) (lf 9371765728147973521432) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 138001528627387) (lf 116009886548010) (lf 138001528627387) (lf 138001528627387)) (node (lf 6510288981) (lf 1062947379332612146) (lf 6510288981) (lf 6510288981)) (lf 1108019664322756792)) (node (node (lf 12953329823) (lf 864791188308672552) (lf 12953329823) (lf 12953329823)) (node (lf 106115691389089) (lf 1044957721713770556) (lf 106115691389089) (lf 106115691389089)) (node (lf 123709622460577) (lf 8560118002699601379364) (lf 123709622460577) (lf 123709622460577)) (lf 3162407)) (node (node (lf 1417261) (lf 9371783759039157452854) (lf 1417261) (lf 1417261)) (node (lf 128107668906121) (lf 8781478916191355863048) (lf 128107668906121) (lf 128107668906121)) (node (lf 108807456308923179341512744) (lf 8707718984583891894322) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3342701))))))
set_option maxRecDepth 524288 in
private def p30236 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20343b24f9d8d961b1c2d84f9b8a2a3e662ad8f889e633cc40b14f978f561ec440b87e50ed61f8c0b185230af13d2e19c8f4b1ebd3a462b880e306be3a427cac5711e570d7c7954f9381ba0cf47c94f6f9ede1daa7c9c5070ac604bc74f81629f231c2c38485b09f1f12c438486b49f1b17143094f8b8ade1c341b18734899312b42ae84c89f1312b426444c5875213127c3c5c50c913e1625684c49f071f943f14f81817a098a74fce9f01fd3dfe2b7836b0cd21cca03fc3c909f901f603e800b00fd3ce63058f388fe3179c2e287f09efb13542bc4f7b8bf20b3c3804f798d721aec7bbc66d0cde16c27bac65b0cc216c27b9c51d02453dc616a82a49e7f159c79f4f6f902e1f721a7c571069e03bc0ba4f3f8af21f7440b876b102a3cfa79bc51d1e6d1f4628184ab0fa13db63f382a50f431ed43d04f6b9d1e3da61bb8f678fc61f943d84f658a3218443804f438ad614547a14f63902e20527b0c6110d4d3d7e2b386c506721c627aec13d0ae23a5418a80e901de099a7adc7dd1d1d3d661c886e907193d5e068815c9eab040414180fc9ea7159c36283430e313d460fd85b09e87062c7a14f4f8a0e15e27a6c7191e97205440b87ab06ed3d2606780cb004d3d1e1e284089e83140c25585511e813d162b48333025e058a7a0c0c91e813d0e2ad87450b113d0625e8eaf1d1d1f4625e80ff0fa2204c3b14f3f82c6137438c4f3d86c21cba1a5c70d0d9215bc39d834b0e5d3cee07181229e731b242b786050b621c2c32d872c9e6f039c0914f35895a1aec31285b09e670b441bb47738fca1dca798c3771e5f1dac40b87aa9e5b039c36a82c69e57038c74a46518ad61942794c50f0df9069601981a49e4f14342af84c69e4b15741d484c69e4717d42f984fc9e433c4435680250b61018e0cc85f500c503062d285a9018209a23b3c7e50ecd3c7e0cd8089043607f278ec623011208740fe4bd38b9a193a048c0910a992ece28c84fc83532fe40d48bd3050230145e281a917a60a1c5d94f1b8c3e3c2274dc19d0d620afc74d81c09e3316943244bb3829e2eca3c9c19d0f253c5e30c8ee69e2b016c27e4ec989ca139c7644ee7810607ba766c2bf09f910e621c81a91dce3b32789cee90eed3c460ce86ad04cd3c3e0ce86b304cd1eee3ed87ba9e1b1dfc3bb4f09885e10fc2a64ef9885a153260dc67718353bde1e480269dbf0e5c25b83a49d6b067400b82669d37005c1354c1b8c2a18ca405c3f30c251fc6344861280c7018c0e04703808a3ad237dc6fb09ce1c0a0a0c80b0fe104fe0a0813f004d30661a38310982f1a2c3244bef8bba1da633f85fc887305445e243bf873210f41df442b887210ac2a6475782021d5c3b441ab832e172c0d54bed8ba21ffe0cb81aa8f0f017c27e474987320efa0d3c197007e087c0d341a9832e3be476f87870352065c2ea874918362fb410f8c0505ea0a145f78bf905de0bcc60882ab04ca098c35680bd18360a445d94793817a3b823aac7550ffd1dfe407877e8f0f064c3a48bec8b7b065c2de47499e0e3b7c7848c1a8353065c0d485bd83fe1e4a0d4c1970b7a174411081a88b7b065c77c8f0718363b7c7848bed183216f42e58c170d063a6c3fb87490f0e3bda785c197008e175c0d54f09832e0854602827905222fbc5d98043017a06ac2cb81f104d13c1e0cb85d51df300fc0d54c1d8d1630723c1cef90efd1d2e3a587828fd716443aa87ea9e0b185c0f64f038c8e3c0630f86210a993bde0ff8ef682b305642a64eff84a63bf63bf880f0f1d3bee3a587f10bf93be63a487ed0bf93bde0f686170442306277ac7810f1320443c44793807e069a3a7c74f0f253bce09b83149de31754777c1971ddd06b60cb81ac9ddf00fc0d64eed8732011c2eb83ba836706440d94eeb832e172c0d44ee9901e1e1a773c14d17893b962868ee38abe13223dcc80b0f713b8635682689dbf00fc76ec197034d3ace0cb80471d653b6e3fd877b90161dea76cc62d012607f276bc6350f0e203c3fb46518aae142c2c3464d8c9a16543284ed58326013c0da4ed3902e1daa768c4df0ede20343ea4ecd97a630141468bb294fb3b3453e8a8108de2a0a53ec48308f229f2767c19d026604dc1344ecd891211f42398a989d9701342ef81b49d9315ac2c0857f0e5a151c22f4ec78ad612b428584fc9d8b073c0e18bd49d8715ac28a87410b113b0609881729d5315b475443f387e60f8c27e4ebf8d0e1a1470f4ebd8c4a19ca75dc3191d731c4438785b09d6f3a5c0bd840b8276009a202c40b09ca101275ac3990986174c1df4eb38bae06b2312c6270c4a1532758c133026a009a757c7df0c07204c3e846018c0616343004ead8836119a390c56f09fa1c842a647278ade13f4393854c89af137426b87189d5715b41e28413091a1182754c3c508c93a9e38687309d4b15ac24c85590b093a8e20984409d431c3435982689d3f1dac40b87609d3b0ba428e8126862715a4097870702ca04a638c87730fca207a08fc12909d2047a188c3130a960c4274dc6170c653a662ee86190cb13a5e074813902f53a5609e81749d270b44198825705490a5e12b831f052d3a460be8e8c9d1f158c27f85510af13a3609881749d17037c0b14e898ac6122c283857c9d0f154c2b184810aeb141c2ba4087810e022c2a64e85817a099a741c18f0349) (ReplayFast.packedGroup 6 0x27a833c49f0ab641962898586a0c704c4077836502e941861e180a30f921f041ef505f80821d2282ec0a102f5402e097900aa0b7014c03b480d8146203282cc70d0e5d415e397872d065e194c0b390558896414e3e5877080ff016c03f47d181921f42828c5290e2d413e2968718a09b07e418b4fcd810e027a409ced31ec61ed67e687b48cbb142c40944198832197422f504b8c2a16d42ff86350fb21fba3e4c76f0f92203220bc4170a9941262818fc2a06f0d0c81b8f52a08f00d404f801500ed4116312845d0839410e04b8026a0830f0c224503f80760ee281ec3a9029a3c9a81dc5cd0c9140e620a854c902303c44085037903e1dcc0b350358a2a1d042c250338cd6118a757ceaf097140c625d86030fbe15da817c0e9004d40b62e983baa057104c22f50138ab6161a805c707067a04a2801c52b08913e5e2dd8e829efb03a40614f398dd23e2279ac5c907753c8608087650fc20962223c40d088d105e20b80269e0b1b3437f4ee7878a1002765c2db20153b1601b803b098d3ade0788c1b80b213f240bc3b31f09204e2ab8584902303ac013480f8d723cd2406c5652025158e2b18f968ed7158c3b548078ae23ada400c7371e711fe60ce8f20852f0b4414b431386820c4a3fac29120051fa62b18f7c834b170c0d247db8b6a306a2bec1911dcd15a60e68ec483a7074c76543a383263c120b2c56902c906c60c881b084b3158c2be4195832a09620dac191036907be0c981ee83d7064c0f541ed832607b21cbc39707450e961cb83a4874f0e5c1d344498aca112225ec4ab097912e625584b88af7158c2bd47198ace1c620b4c56902d105862b4816082cf15a40b3471b8ace1c6a38bc5670e2d1c7e2b3871e889f1594227444d8aca1132223c565088d112e2b2844a8f6f20443db477990221de23ecc8110ff11d4e40687528a5f204c29747c390261f0a3cac8130f291e8e40b87a28f531ea440347d78f521fd23dec7a90f791d6e3ed875a8b23203c2c847d5901e20022c8c7e90b2114be3ec852e89bf1f5c26f47538faa137a004c75300111d363a680089fbb1c1c0978fdc836f06440db502981be058e2b48162a04f141c2bbc5630aed409600e8268a0471ab405f82af04cd1316286855d09894086098817d203f038c0ba471d8ace1c727f7c51d1fdd3cde1748f369f0306747c04f27895a3c9a74dc5f31d353c5e0c98f169d8315c47604ee1833a3b82753c56f1d4d3ab62b68eac9d43067475043b787320eda1dec39907791ad625886b4818712cc06141c1833207022c5c56b0b1516262b585888b0f15ac2c345858ad61612266c4ad0999131e25684c6899712b4265441d873a10721dcc39907710eee1cc83ba88c315b423043d187360f420fec19b03f9118e2b6846288bf15b422f44658ada1192233c56d08cd1cd62b787348e5b15bc39647318ade1cc2134c19d04d109ae0ce826a84cf06741334263833a098a132c19d04c93a160ce8e849d3b039c74e41798ae205e2746c5711d1905ce2b8817282eb15c40ba41778ae205da397c56f0e5d1cce2b787329fff144c7ff4fdb86b63f6a1a7c17f069d3c760cd8f1c9db3066c76c4ea58a263a9274bc5711d2d40760138f4901c2048280dc131203303bc1b2817b8ae205ea80bc0db019203fa80ac3c709f9404e0b0852b0891404601b900f80f6403600b80d6a01703742bac5070ac604047cf85748eaf1d5c3f35009837617da803c03500e940162b683c509f9400e14582931af13cf62b786c91e7940061f584fc9fff15ac2ac84990b0d3ebe2b58fae9ffb172c3094ffb8d921cdc7fcc56f1e7b1c3479e45798ac615e27fbc56901b6058a3e0c80d0f813fd61768e14902b205c2b388150e313fce3838567067e1b1438c4f3f9e7e3fc626a84d302513fbe36682e90e013fb625984fc897712ac25d4feb8d921bf23a8c0090fb61d427a7c5691e9d3a2e06d80fe8f8b01a408047b58ad20d0c74541e783ce2f6a3afc7b50ebd040e40b87c481f7040c26a80fa9e5715ac0c28f2a9f1f1be47c78f389fd303fc3b287ae898b12b42624f25895a3c927f3c4e909f61bf27f2c6cb0c0a1be27f1c4fd0df218441e84fe19a560dc46914f318ad23cc27efc33301b63cbe1bb8f2f1e893f761a081298ace04a27a6c5671e993f6e2b880ef027a05ea7ecc4130a990b161f484fc85870b0c27d82c4825304a40b14fd781a2039c28881229fab14dc29c83148f3704bc3cd4ee5895a3b923cdc2a505f21e6c3d2c8130f493f4e01a809e8f33205c3cc4f578abe3d5a336c66d1f9d3f461e187d3902e1f4c26f4fcf8d9e1b4c2d84ee3895a3b8a7e6c52d1ea53f2e2b5849f0a2616127e4c275197d1ece3da87b2901320743e5c8090f953f1e03581009d2b15c41b18e949f6715ac0c08fb29f8b01ac7e1c0c901f93d4675c8f509f830d147dfc32707190d3e098834e9f7b12c42a64f5186b20c5418b825d1ea13eee2f686129f73121c03584389f6f01ac5e24fb5810e009a7d9c0ef06ca3a327d8c0a5004d3ebe2ac849d0b093eb603580fc8fc715c43f14f7d8a0a121c2bb47e589e613ec3f1c3491d291dae3d587b1102e1f943b587e31efa058a7a7cf4f01b61f9c0b187758f6a1dd27d5c359058d3ea66838d21051233027d3c28f1aed3e963b78fa3854a1e76406879c9f4303fc7cfc7e10ecb)) (q (ReplayFast.packedGroup 6 0x7ba8f3c56d0ad610dc25051e58cfe478e2ee85fea3c30c1c1b651df809e476a4cac33b1329477602781b4a3b717840da463d8c7a16c28ecc085015d475e02785df0369475623b848b1381436627f90d8a3a711dc12c51d1836a17fc8e7c7d70f093c4e02980ae96e73c4c0f742a385462dcc0ec8b2ca39b145c2c451cb8a3a1c028e4c283050e3652151c1d503c62cea150c2a309ba0a828e3c201238b00ac74142198ba2086432751c387e23bb22c6c58d0b1e18d2644d1c319120a346b651c384ee09d463751c1878611c422451bf815a3f6a0b8c17102d60e4a6f7cdef050e09c46b94def9b0209ec6f751bd8c3a191a689cc6919a20a1c68946638cc60f2c22f51bb8aba104c248863f076611028dcc5c50b9a1be28dbc50504b13dbe26884db0aee3dbc0b14e1b807617241fb83ba9c33386c3418e18a36b351c3418d40a367086486251b181a2131a8d7c14d098d2f360ec81cf03ca2f328d6c0bd04d546ae21b84a4a353043c03a4d9ba352366c1088d88a35308341078e28a34f18a478f4d699ad208146d651a584fa32da8d1c2f719e546861048c649c1335dc1078e089abf357c10282011ae5357e6e7820f1abd467e8cf91a11aea0a2c63651a185120a1c648519f9be232241498d6ca33b155c2858588923f1204245891ea337112c8ccc51f0aed465e39887330da63e428cac0b11875464e25086a708b21a7a8c8c55f1f09463e8758578a31b157c8a146b184ca1acc358872ea31730348c4c0b1189d3ec68ad917b1d1a04c40bb80d501da3ec28c3c5370a720c5a20dc41b004d3c962868f24a30b188420e51838a1a10228c0c0c3004d45fe01e8041098d41be18b906f0621102e8ad817902ee03b4205517d9f9e1cca8bdc55f1d1a456c09884e901da05dc26380850082009a8bcc03f17d945de7c8866d8e5e19b439851758a0e15e28b9c327072145c62cb8264a2df1f5c3be516d826215840ae516b8e0e20528b4c66b08cd459e09e8176a2cb13a427c8406a2c716ec7418f0d036945068b1914104f609dc660516398b633dc1468cbca2c342c41cb4f7d82723df28afc2011b99457607487e2a2b703a47465159826205728abc8fd04ae241a3f2c70d0fca1cba8aac4590949454e0f88310a05f03b481740fb80d603ea646c275191945461a38390a29f0d5c3974fd18aca3f428a6c6690d3d44661929118a29702b40bb514980ce100a87ad0f502d1451e32983550e654516099815ca28704dc193815ca283317c13a8c54a0d70f0c835513f83fa08c43858734a27b0804107820d1bbd44ee05d80f2a01b002c8065139808644de2ea81aca26b003400e80d6a207440c07f4e9f81b63a7c7fb506b80d641aa899c5210af1449e2f585e909f912f62a884bca237064c10081a49f4f446c8938fa71bf9449e13c827d1b2d446e6d8911b1c9d44868909126a24b1b1440ac8150aed44868908279224944c67d08e86a25f037407f51279a42449c681512d942625bc1a18abc89770e8425d512b8d5a3a12894c08303d5449e13a8ccea24b0a3c65e5121a24233da891c4970b15448613e8cc096d744845b5828f1651448613c82751685447e5a38b8d04ea2db288ec5230a4204a288dc2751c1544661a3911783e20c5a88ac1f10631444e01e80d68f431e8441051118ece03fa887c5130b1144361e284950811442e19b80df0ac60dda85cc137217144261d880d51e4d441e3aa8634a20b0b9c36690dc902b20543ee51038eca1f8474751018a32184420050ff84ba1af287ec00d00ed43ee0468026a1f302b423350f78daa438a87ad053089943ce07e8f55020209c417c50f1819243be16a80fea1db3a3c875c8130fb943a602b9006a1cf099c00e800f013d43961ce854ca1c719a43994ea78cd23a9a870c2e711e5437e19390daa1bb1d0c7b250db868e0e3a86cc5510aed435e83f89da91e327740c588f0a1ab0d543388732a1a7179c7c850d184b6009a867c72f0e6642fc866c7010e161c242f385c70b61432e03589dea1931c2435e50c79f221cb2814ce8f067a04bc3ee8ed320511ed63cf879d0ee6206c3da4f3f825e0d043838f3ea18b174477750c38b9a18742d848f191e227a2860c06912f542fe39d8fea91e3277447888f513d63a3c0bf87e112861d9406d80c901fe42f6170897aa17719c44f250b98e1a0c5285bc0ef02f608dc1655079814641e422550b583f60c5a859c0a302c141ce2b0854c9e3704bc83949e7882a158422081451e3523ce1a6838e91e323cc478850713cd23ce28184ff11e53b2e0348ecaa1631ef43be50af8b9e0eea856c3d109f942ae21984c6a017037c80550418146410209dc13b014a05ca854d08102c1429e39c8feaa14b3e0c2bc50a381ca01e2850c0a31861427e3868734a13b13dc204509b878a117a84cc0410771425e27d8122a12b028c0b244478786111a818c55109fe11ec1d09030a12705ec848c0a50152009a847c0a1211b12442099032a1171584758815c901b0f0c4064ea389223a8a844c7370d921c02843c6c90e59421612e86b4a107175c3a4508189b6112283fc33d025e40a280ec0e5203941f632a907b889a112c26d90798a56058283bc3c5094941d6256854d098e01042168fcca0e70d047fb507180820eea837c6b31d0941b62ad8ec2a0d7036c05180fd0f931d943e45069810a) (ReplayFast.packedGroup 6 0x1cb297dc06b17954be602187fea5ef1ed41a182a4a5eb16542cb8712a5e702f413452cd8abe133477292cd20e14bc6724820d1b593e662858f99205a4732977c3f11d8a0eea976c1470a9936be1068dae948f188c0fe4a1784ea3612213c32b0c99108e211851f084d27e64fc8341067a285a4fcca47068627e2975ce2d195a0a346cf52e984ee37ca64dcdef19354b9697285cf0a9a1c443234f3587de3cd2973c1370e1a0c5a972c5cf0c42191a971c32b0c9a3522970c59d0c8d46568ca8bcaa5bf1aac38952dd8146112296dc05300e94b66408802725af06e416552d58ba6417a969c26f191d4b4636a873289c7138c2a652cf8ade3b64044854d0e1607f2966c5cd0b9e1332965c5d103594b26044809ea58f1a2c11e52c58baa1ffa950c55f1dca4a826b5cde3041a35aa961c3cd08cd4b061bf8d22a57f157c2a652bd83e2090295dc1f104794ae63358464a56f02ac01352b58d3e19ac25052b3851a3692958ca951e3628ba957c3c70bed1b3e36790e2a55b18ec2d852ab86aa438a954c4950d414a9e1a6838ca1ef0d4439f90f690831254420513181ba44c275fc1311d1a05dc0428ebea0ef101c83b8404a54b015c03c4eaf88f60e847578576a5470c44156823c88c7118c23383c5095126be03589aea5433bb4266526b8a2249aa7cfc0f9017127fe7cf917492af036c7ee494d866e0ccc4ff4945928a25344ab529f8a26124c7a3529d849a091c4bd529b881a028c0b0905308914a6618f8fdea52f0cec798852d1e994a4e9498d1ca52b033406a8026a527392c2c18e3aa523444c0ae4dff86c21c346f2c1370652445a6e7cdcf1bca37fc17a8e289b9f4a446ef82f11b9d4a4617b82f31bf14a3e0fe859503594a361cd84af09f94a2e4378511205a49aa80ec4e9203935a66b4820f0402379a944c0e10185425e2739096a427484c0e0528781ca0192942cc151cc2077c6cf5283833a0664164528189da12c413482c8a4ff0f24032494d8666253293ec409080649ee2e48748a4f3014c93bc03500f149d640c87a505f149ce25585550a5d2106335909a907f20fc4208026a4e321344278026a4df03940388120a4db07e40f8809ea4d70344771526786be459a92dc5130926161a25dc55509753afe07680bb004d253619883351299386675f8e18a27f023489f408f8a6a023a81bc0df206d484e0cc9212929f0ce44a751a9806e46a210cc6230431471e0eb91c6a3930a2c8e447e586c61f92915c56f24cd429e01c8edc834b1454853418f831e0692398c0e30e614736285922a9eeb06248e647a785f21e9c3d287731032496a20dc46508c60f3420d47e3826205f40ae473183061f8a367c6d30d9e3e447ba8730a08b1534047c08f20893cee0be8f3aa4d310348e05267895e0e6c28e86c909f922d62838503116949963a18394a4c7095c8cf51b18a1e4642437c55f236121a628585571f09219e433886f0caa21a285fc7130a9939b6175851d217d39ae735867b1cd949868cf8c9d04de31e25e6c551102915a65e685691ab2075c5f1525f87320e6c28d8406a4bb12bc1cd86ef0dba13f292dc12f24b30d0492bc71902c713740b1457580d215d2184c3090a99374e100820f1ba549562b784af0736492e36a924aa12b0d0484a51b18a2246c2880c39907364402929c50f24a3157c263524f8a1e131a926c51d095e0e6c366924b81ce13f2924c2eb1ee5491e0518c2695df2b94577828115d5491662d827d18a9490e39b9086a48346f4323861f0e5948fe24a8ee6a457155c26350cd8a2a1ce436490a70e66433439751cd8ab64732570c0b5016e2b848f58ad89e9f14842968f4e964b48ac5ad820d164948ae101922aa47b0d1c78e52278016005404f4b3fa44e08341088b3ea477269449b834312fd0efe02085cf077d48e65a3820d171948c69188b36a46f199432f85b096332c341088b18a35715b42b591aa974b15b42b58ba123562e9291ac19d03360c620e9cb0d041a2bea0c8c19103a548ce02b8074a46308345be522fa2de17f2916c19b03fa169c013522b84022cc2914c18d163d489e5c1820f166148962a98f3e96032bec1008b00a4472bec1078b18a44318640f6521f822e06325a9c1c303ae07645a98ad917460acc905521d9e1a06c290dc12f1fed47e62e591f8a433053c09251f9807206b259dc53f0a7a445a590c1f503e6484c8fc81c095af2c8456b81d716752c860ec8b20959f17c40e04acb959e07840ea8aca959f2cb40eb8acea42f0ff403c5215a3d60902909c5a1037a009a908c5ed0381257602b8053047d21fe2b7857110fe226c1a0884292b325741d08958a41b028c56e51ff8ade15c48ff920d129e483e8f88962a41b47fc2b78571128e281c4f8c34113e1482e2f6920980ae0702903c61703dd2c860f28aca959b2b340e181cd15952b3656681d71641481630a8634a407111474c5201806e01e25a8d201164207645a85201839e070c59d500b8d8a402a8ffc57123fe251619d8339066a25128ffc56f0ae247fc4ff8333129947fe2b7857106620cdc4ab51fd8ade15ac3a351158a7e14f42b78571222a0db28fdcb0d06ea2c228fcc01b0b6147de1a089a4a3eb0cd44a0494f86860cfc4a751f3809a476a8f8c33d145147be14d81b2a3db020c0f741b7809a06da8f5c56d0ae2021478951e98c32))) (q (q (ReplayFast.packedGroup 6 0xece2b08137064e026c04e8743249e0e64219902b076611dc49343b3864e02742b0809b0e86493c219902b2566143c79292eb11f20d1417386cd26da1c0430283b2a5d70d0c1a392ea91f3121c47c53c3804a004c06b4529829a14a2478c06b135514a6478852901b615cc0af818d27c24f8c9e193e581922af29f1c2d5119e2bdc50d53e18a0e3c9454a8f2127430b844ea50bd85fa0b2a478d3d50a5215cc0af818d013a42f447893a12786032450988b915ed4f0e2838e8b0eca1f849e153a1a74203241258ab8a7430c9c9ac93a118e20a241378ca71916083c3568ca527bf173435e53a1850a09b41408c7918da1ab435e82110b9a31da9acc09b013a3b7285ec56102be15cc0c683270136027406d8f25256642f4927843326b24e84815838b1afa0a3464c53598a0e3c849dd50bd8ac2057c2b9818d064e027404d92b31e4a493c21e90bd050603e4143807d17a142f69ac93df18e2083c85e53df842242f29accc7705023292959d13726b206b257bc327068e4db417386cd21a10ece25681370ac2053404d8edd249e0e6421683b31d7215345a38af7051a2e32815ccaf1c7e4acc14891371ce914a60af8573031a0c9c09b8561068e4db481590db0a0e4f7c051847704b21f749e6852913aa40dc4c253df956a4f5450753dd896612c413352b3a56638fa9edc80f09913fae39b82ed1fd54f6628382d922153fde3b087651da61f847fb44b9873e12e29ebc41325854f3e03493cea2eb3e0c3b98ff7a2ea148c7fb53d58a0e036c1a186c5231e3d3c2918128a7a71b1409444c98a1e13229e8c6110809434604b809b10220b2c16381b921a14f3e16d81009f3f036c3f3875f0fc21d947cf8100a79b028c23b87dd1da6036c9e5852302c1436e3a182e721b54f2e28380db0fce1d7c3f0876500d23e7c2ba53c982063b4c051900382ce059426d9002a697036c0b3502b8cd64d2c2a384912056198c1cd8eb90c7e11042e486a0a69715b42098491269640aa7b3cf6704b14e761ac939d1ea118361068da48c0f183430353c7807e4cd29e2c2cf058d181e30385b0882f039c36a92830ade0d9c79682cb04d206e42588416a1cb12bc87253c39d1e09642458ab8a7833a3c55e53bf814628e29dec48b04b14eee2458a90924f20dc8548926a77311dc52653b790de0ea45294a51890e122c52853b5891629da9d9c47714c1378672482051bc14bf634c92fca7630c8451353af890a282225cc55109714eb625984b104d5275e128824713ad4eae05080a3211a283a9d4ca0514da40a451351bb912e294c854847114cd42a6256856d0826124433191ba9fb315b47ec452988ee028c0818ed30a5a14a485453a7a11e05829d2c41310814e8e2b684130922198c751863f0c723ef2508c12f20fe058405080a3211a2842790c48700d63c8283ec0a320f94e8671f838b1c1d4ade05392b6a73b06ec1215327a64e4e729cfc7b70fdd4e7623b9078a737028c83d539990220b2a993c4db08993e7e7cf80fca137104c246909aa3331dc476987cb0fba4664224457788ee154c2bb87dd1da6040c9c851bba3764c9a9cbc4910826198c2b683c508323ef431f83ab1d453ef62d88eb91f794e562918576a7271b541a88732a723103405190a8a0670284819538f82c241e429181030fba409a9c6c0a302c2466e3b88ed30f961f748cd538b819228fa7dac4ef01ca3ed29c4c1af0ca608fa9c3c2f519d5413609f904d004d4e162e78748a46b04dc91a51f193e247c45035383841233929c0ccd10386337a242c48504b14dfe3ee91b6a6fb1ea43c2502d81ce0db24cac3331329131e263902d1f114af61ac92bca14b42943d8537b80863b729bcc0df066e059a9bbcf671d1d4dd60ce81990599253619d894ca6e70ccc19d8a30a6e307348f9536fa52a3b929b6c19d03360c429b5c04325894da61568242a6cf09049b2c05d03814d8e2e785cd1f091f363e6877502c14d869b0848508e228da9b0ca2b08ea28b278ac05f1e294d7e0298026a6bb036c06f88fca6b716640135359876613329abc70d26854d560979094a6a7021c20e4ec99d92199c24b85350a6e117c27b872c888f11ac22353519eee4c529a7c3a910dd4d3618f8a44a69713ac2a650b986c242e29a4c48f0b0d4d1e04e832ca68b1ea43be53438cd24c529a0c10320f1115622a84fca67f19ac34f533d9796075c668533b81be0f0c99149f1868627c299cc32902b94cde36b9014a647028c2069322939709344e55335842e4b22999c1ff1f994cc67628124a65f1b541ae909e876f173c1db532d8a26124c2c2532b844a18bc212532382ce414c99153298daa0d9c987462d8c5a1072993ceb90a994c96329909ea64711bc224504188fa10348205321855e13f298fc73d1d4f0d84753531d815e08ea77bc39b1ded4c6e93e804108053e66285917f1f314c662e785c508014c5e12889d0a62b1b541b38734a6271b541b390e2a6230254408530f8e7a438a891c66b0d413b2639e8667092e448c7648584a61b1b541b38732a61708046cb5273881a49ca984c68b047d4c1e12689cea2230f3c2fb4797a2221e5a982ce13051a3612644cc891af237ac13d8c94a6073c8c0e052e18b264b8285fc5ab0b4e0e7485f5301a4f201e402b823a96db2d1c57b827b16d94bfe03688e8a107011c84152fd8d1a) (ReplayFast.packedGroup 6 0x3c942868097018a033477b914901f912e626c871e8353121c05190d0814f12e405381a90f8224cc25c80a703521f0409780db207a1f1474487dd1da6058405080a31d562ad23e2cabb1d1e1f7476981610142028c7558ab28f833cfc3838341211e15443ee8a890f8240f449447c1a2ea3a2440f871b0ca6426c55841a98f8212e405381a912651f0625c80a703521f04245848715251f0628382590fba3b4c3f087650252141c06d87c1274204023e0c06b256106a684787dd27f6246484787dd27f63a2454840a7897204a40d48a4b0252029c482824f11bd0eb635686bc814f40f40af8573031a04a49ea83ad09160f74441888113f628f4755909b05ce1b3474786530fba058c19780a7046e0b2c04d8810875b4f5428380db207a057c2b9818d025209643ee8ed31ec61f04755909b0142194c0b0852d0e2e1afc3ee8ed301b63aac0508167065e0584291848d078a426c28385191f3e4f2c033840307320eb44be885505ce029c11b93988f8304a428382590fba1f843b281031da6036c3e0907d146a3f0c034898c8f8328dc9e6899087bb122c23b8a36835304a40d48906873f01a44c541a98a0e036c0d4812909720f7488587e10eca28bc035938b01f906a609484b9149604a4483812907ba442c3ee881302be15cc0c6839f03510f76245848714590e7e209850701b61f843b287c102521584517806b01fa3e7c06280a1249e0e7c1ee83c1086611820d4c0db0ae6129c9b087c505ce2034515807d035120360818ed320fa203451647c582063b4c4fd907d13e912e60af8573031a12e43ee88ff0f8a28c48828e8f1426402c9e047c589721f743b093fb1232036c28389b105c21f1247fc4b90fba3a3c0af8573031a04a447f8a31220a290448193d513ed23fe9fd8a2e8973057c2b9818d1da63d5425c908f20fe27cc88288ff01b628424f9c9f31d1e4fec54549f3825e1f843b2893301b64e9c09780db0a0e05840518a871f8a2aa225ccf55025227cc9d284b91d1e240c51a850723a512e624d815f0ae60634483861102063b4c3a180db0972204c51d847727d641e225cc5070fc21d943ef860309720b3c173810100d225f225cc5190c221d0c86e86fb09ee1b3435b8401097227da7aaced3146227cc097908f1eaa4234050816101b624ca7aaced3211e24cc09780db02c2028c55a4a318a1e126c30883a91e4a10142008059235127ce0af8573031a04a48758413092205444f984871eaa4fea4f9ca31102627ca7aac9070e8638fc3f0876501b6141c8198a3100d63d52819c81313e601ac81949f38e8643844f9510ba7f609642838900a1d704a487589071472036c0818ed3101a4ac2875c477090e28aa847c12f1ec63b4c3839258a06740cc7cf505581be4f4a544c0a308ee4fe412c85230a3e13440b2905325b90ece26a87cc86bb148c2bd412986ba43ac094435d876604a4544908f22161b242b081370ade1c34872905501ce0d741749375059617c41158317029e4f6c1288ab1157215447fd5055a216194c364870d04a241523e6c0a30f9a112a82aca191562037c19b80a308ee3fec0b3851f20a9442e36493e2a1ff4ff49a78aa6a1d71b24815c67127c53fee051847727f215ec19787dd0e6a3b4c0818653264d2a267fd81298766061c544812914f609445624fab84962772094c5730e8e40ac28e90ff1f5604a44eb88130fba3a3c1288ab893af094450c4129826e1584256934f013a43ac7ec87050676275c88580df0d8a04a4291857b0fd24eea885ca19141214149d749d78fba204c4eb50eb941e43ac9fe50ff94ee40de12789a2924f204c493502b8ae61d1c28e902b1f57039c36682e91fde1bf42e390ff1f5540ae8dd902b0fba4d3c885833b206d442e9da91b714a543fe07393f4a1a30f0c8cc4faba1fe3eaa544c3b3030e2a248688a7b013a091c4f750d18766442c28e80e705d21b34868928d0ada22ca868d28306b24342885c3b3030e4fdc8858e8f14da11dc19d82590af61354269911ca2171f74885908f8766061c04e89a3152b09144ee4a89826e158454a8a8914f62af450d85511d1e037c19b87dd27f23b4c55a908f02cd2a2681593ab0fba3a3c45b88b9154e4e5c9fd8a88a7573b4c7b18813140a4eac19d93ed82ca059c29684d6a057057c8dd87dd1d1e284c896902aa377204c502910b88ee0cec9e44a95826e1584437934f0732027454a91bb2216204c3ee93fd27f64fb29feca8527f7121c8db510b90f242a45074a9594f62a544f78a1b05a20c8c282910aa37746ec19d937f0fba40de9fc8521014611dc81b91b714114dfe23b93c8a377281452991bb10264dfa9fcc4770af64f243ee53f785d21b34073851d27eb21bc068934f076a04949f9c359059606e403c53f185a24a5a855c56121554fbe16f82d5140906a6243806b03514fb645088a321514fae32986a4a7d30b4488553e78a1e13f27d0cfa104b14f8e1b0909ea7c319a492143b3876615cc0af834b0319058e7698f630e361c742968162a5d71ab4959c5d50d79158e19d87ab0f62158c7b18f832266135a1d9c3b302be15cc1b7818c8a530b447a543b38766057c2b9818c876714a41d9809d11ea092c49843b3829a0eca815c0a308ee40dc9e48521124f1f742bd43b38a520c9c1d9892909fe154486d8933231e23f247cc63f0d79)) (q (ReplayFast.packedGroup 6 0x9ec6fe4c9d981a0f6471b4c95878e101a637c0210026027a61bc01f0022027a590c5d320e12aee28c8515095128e633f86831cfd1d4e1a387529013202451c4ab3832e4d6c3ff4ab19b92073c0e681c31cc2305451e8d9e95530d4c1c94aa78d0219fc7374a938d5a0992548c14d1d7d2a2e2dc8191072e1edc3c04a89822e01d2543c1cb23dd2a1631581fc942f285c6ba8dfb050237c250bca171b2a09bc7094a1784da285a541cb0f1622153253cc571026243923d9c7dd0fce1e8c3d982f906ee09549e24a6f830e0b947eb4a69a0421f8c1bc8f3a94ab14542ad858494a3147437e4a41a49e1af251ec039035528ee6bf81cf1aa528e665f81e319912536637827f1b0905de0988176901307640ea8d0a8ee73c8c85642a98d8a0aa23a9c32507191c7e35592f50d7914ae2468ee68a4f154c240857a8a4b32dc71282871b61113e25684b10d79112e098834922ba0c9c8a1929101aa3afa1d9c44d08961364828416987661c6440d881f0ea61dcc2938168876714b42928ed102d10d7623b894d0fba0d741d9416582ce059426d84dd0a5614b422788090e3d24663ee8918946f156c0c58588946b06047464a318e1a1cb2514c00f0016099c2cf81c09443003c0068301042a07f450fc5a504d128461ec839694032944527848914e127ee64a8c9d051e31ba47cc5150e7216221dac655186d050e19d89fa814f050c05381871d1e0ed20a1c3ab143e1b2447c81291422039c1748a010a3a495417480e70ce20d9c98a8a211e5a1c240a1812500f2003c1344a118fba3b4c508907f11f2061c5024a2181564f5a50ec0e70d9a287250fc7dd142223e40c3908f14f5284651488f894033aac84d823704720b2a47cc0a70ae6057c0c683ab102f1cec36490d48757205c1d5847711f23a3c87f48f98756205c23b8487091623e450083330fba3b4c09780b502c9280609483ab08ee28e247cc1870252287c5268a65269e18449d98f5b0a3a3b4c83f8a0105d2422451043ab91f20eac1238a10943b0ba49414a11813a279247cc3ab102e061c53344179f224d420a1c561019e050c05e8ea1082d0eae1d588f9066627ca47cc817025223e486c93fb145e4d3c51f48f991f20eac36481290fba284439b872184a229221d5c9f3102e061c1d590d9076b4fec9db8a6c875723e41978a1d067a04bc05186c9102e14740c381290ac21f74769894d1422058432980d90e6a48ac2a185470a961c841da8a31078e28141749283058e244c7c886ff07561e4c2e6812507d21102518c32f030e04a40a693a90d9215bc28e82e90596049402b8f2307a10ed61da8a049453061c0948a26943b04a440b8187144d244e30786091f2123e640b8187025223e44898a1d21b228a455a8a2b825e1c1c7f88258945328d49a793fb1455287647c87dd143a423c55a4a21a11e29a250ec12911f228e24fdcf631da64fb2489c91306820ccc5344913943e0cec51d48f9902e061c09488f921b2244c544834106660cf453783b5140d244e47c90d9102e061c094891315120ed4520833b1441244e0c3812912262a2248cc16702ca13549ca48f98146205c0c381290fba1f9c76993c90ebe0cbc4a68653123204bc83f93550666058450380d90d9a0ba41da82c7134a23e41278a7891f323e44fd8a5492331f749e4832f102e14740c381291226039c36682e9058e0ed448c89239fde1bf42e383ac923304a440b81870fba4f2448983b505d21b3419780e7058e253432985730e8e248c47c8918929b040c769939a92471f749e480a3124523e628e849b0c221bfc35688f90d41248e491824d1329248e3f3875f13f6262248cd37314390ed617486cd065e039c163851d10de49ac9a780d1076a1ae41348125002e01e2489c94d13e228a240bc3dd0ae6057c0c680a7102e11dc243848b12262464491481787ba2494053857302be063439d86c914221f741ee856115124364364832f0e5e1ccc3848929106620d440b8f7689a31dc48cd87cb09a211321d9c57b04b2147c1d94a1181463b4c08193c9065e1ccc329907a93f701b405c49f7867627d623b89f3a7921f7454443dd81ea029c2b9815f031a1cec36490d507b9205e35d850f102d263616f9298928b25344a2408f8a92023a25ec4ff097925f636890848977140425d48af8a3649ba456cfe51fc522060cc8b20901b157c83a466fa6da3d721eec0a702be15cc0c685070ac225f41ee8ed30fba203444085190d921cec2b783550e661cbc33785470a961c244c68469091622bc4568f77075646e4220498da1b22a9c45888b3101e1312440c6c90e762202406c3dd12fa029c364815f0ae6063439d8507101a22060518477228e466a1eec97d014e1b240af8573031a1cec06d812911020f74097907f2436058419780a30e661cbc38485190d921cec45888b3141e3ddc173860f0e010f76364873b07b922064be80a70d92057c2b9818d0e76036c09483dd025e0584051880d901a122c2438a82901b15cc2538a8500d620321eec3dd110228e24bec15f0ae6063447f80a692331b2439d851921ba126c518861106fe1be4353872f0b9a432247fc6c90e764aaa440c0db014605840b38523065e409c39987dd0ca64d022bac2e10ae921561e58466901b01f421c47c5868204bc0518477212a3dbc8cc41a98a0a06a23e0c3a92212) (ReplayFast.packedGroup 6 0x9444ee542f9e1a0642a16d06713d9405e16f90169f5b14247d6542b87864c8a968c36925a11f2605184730786036c3e48f5c893b14240359060803f006400f80af24dd011632e8f9b10d217240228f3507de1274309542987fa12a248cc6c714a106a605181a926fe2462a13c6cb0c0a1c02861c6cb0d8e430a6dbd4271b6e070c6be542783aa072c6ab50c38d4e430c35254258ada13f2a11cbdd03862f3a7e4ccf51f92341aa10c269058d507e2e390d2942300b4508541d80360094079928ca8371b2428c89130e0150660ec8db8a1a71b2483d90d30e5d505e36490eb2395433e36490cea82b32e40ec8cdaa82712cc2568545252150461b3835505d9503e01b80d6a81b01141dc540b81ba3d72a04c1130e06101aa03c0e302fa3b0493c8120a79f141c06e93cea80b276419f89daa1531574854517382fe45caa01c17f06a63ec2a00c115020e13f29ffc4811d951dce15c82bb0ee54a2e281928a8f37095c3cd53fd893e1972223c0c9088d4fe62e286890c914fde2198f34a7eb1724838402981f200a403751cf89fa0aec9814ed58bbe17fc8e78ed49df3010477c8fcc833f08140cf53ed83fe3baa9f5c7d50cb14f6e1458ccea79707fc76e4edf80623b7a759c1ff1d65067e0cf85bd1975429e0ff90a6a3a301540868074a34307242ef804f23a11e0e1f8901300ed08262ef804f0f05067e104862f270646840cf93caa34308248d08cf10dd233ca8d0c62f2706055414991a0a7a70c0c196419f833e0a1c65f820919c51ef60ff8ef08ebb1ef43ae806e841732ec665820b19814e6e9cd85faa343468462c4d33896e34ca772c04107763b943a45383a7a6084c9c153d399da081c68e53cd8bbe1e0a9e5c15518b14f2601d90aea78b16942e6832d0d7a157c09b8f00a78313dc37c53bb8df21b343638266a76f1694327539b82821e2a3b9c1b90ee54a2e199812f2735058e19d8162a0274a2c1dc50038312404a1d9c77510421dc43e580a30caa0eca26bc8190eda1c1c26b8f448f8f1f1c3b69002874b170c1d290b1a162063a9dac50d00f94ece01a8076888f111c25d53afa05e13f29d5c0d10a2204929d4c3c308e611327c7c6c91f1d4e9e28e93a58d921cdc87586f8a7434d1c8b64a698abe03442888a688f9f04c42b884af14f20bfc85f44478f9e040c22350598e721b2482c537387a60e8423e9372a6ef449c30950cf86aa0bac28e90cea2934ddc18f9148a7370b7c9ccc0c91d3d4e562e686468c4f189c20e4ea1a4d61ba4750538b8a3240129b9d0991a593dce0708f72a6c34074093535b89fa0fac0935351833a06641614a118b72284272bc5e10c32395a2bec77f1dd23b542c7857ca69305f476047838f0606d2991c33b01b64c8a9a0c5c50c8d1a76875869ca6730dac05687350a8e152c23384f902f5248e36682e90a3a248a993d091045a456a98ad22b1135024676c8623012207f2982c19d03360c6a97fc4b104d14bde02b920082e7038c0b949a1a53a2774122824b13414ac609b9338a55702bc11f40878ade1c8c04385e90a99492e2b7924aa533039460d5283a6a6153293ac1c1021a3c8a937c199033608fa7dac0e11f6917a6312845108390fce2f4912707e6496628783bc9767184c3668bb293f744f46c882051ac51fd64fd87f5260949561478d6ca3df09e450b51eda3da09cc1448d6ea3db35e413e8deaa3a702f4742834504d143d61e18473014643d28ddc69121d506de01581b71e1a3a0a8d4c30104d12a4601e8a90a34715649a4519b85ca061c7e0447f88fe15ea70bce171c5a0a041418d9f25f232b28ccc353072146361a9817f07191e9e383812f06821e9a867c73b219d452e383833f04ae49d47f95149866a0dda897c49720693fe636487391ff140e681c85b0a23b1c1c7b3510b8e8243fe2ad81810b1143ae40087092485434639c8f749e5f0c7c79750c986d64082809c5172025413e0c68d2a8ac71eac2b1876b1ec6134c82750a386b6408251ac0ef14693b9e1b28ee6a12b0d4c8104f6785b23d2a515ca2b211e1f72331c2df0a0e3d9c1bb441989223a8c20c86630c7f18fc2d8508d8b8a1bea842c34703f941ee3648732922b245462f8d210516341a48ac91518ba0a14633491585060a4468848f1922a01a44784915a5fe245283cc61723d941d621083d7072d417e27482b91fad414613d827f199d0bde6738d1505e20bdc6724df19be2334281ec5c920bd40ce51487fe99cf0bc417a8ce69fe317b47eb4fe387fe40027ebc0630382018427e4dfb949e11cc5314d75802a003403c4c919aea37ec7eb828f04ea32426bacfe31aea365413f8d6e9aeb09dc1488d749fc731b4638827918f13f5e6fd8c8b04fa329a6fdc293051a09ec6fd4fc7802a003403a4fc58cf6481233cc67924093f0e15d920a9f3f4b6c0299021015d39963c2878d1caf06d400281ee9a53395c69485831cc93dbe16c912e9ebb14247e34f5b8a363bdc013807108053d561a9914a9e5b19ac3514139827205ca773c0ef015a3b46098817a9d7f048c851811e9d4349ac43785d301a2157c2888189023e4bbc3284e7f81a2061c8c64e6f8d8a4bda730cd2b23463412709ce13050e09ec6f94e13993e09bc6494df198d209ec6824abb9576372683b84a8996f32dc6e48c7b04ee35da6e4c28d04ea324a65bcd971952)))) (q (q (q (ReplayFast.packedGroup 6 0x493445a887701422304383851d251a1afc206846f0e32206c40e879d0f96420474949e585de2792414c2ef1a511e5e19a83310f2e1b2445a882f13da20a2694c82f13cb14542b884af0ab604c487f8739217d208e459847110920a5c41189e51096006c0108013004a15ac926883f06620dbc17785a70b42400c868846910a219cc1b686551a5127963a08f7488e32794238884e9aeb0b447b544719aea11c4467922b01b23d1476987dd1d1e0e6443788b888e30ccc4598a2b08ea11c44644d75852e20d24f2c29713ca22d441a49e58ae20a5c17785a70b56233c41a8713249a21ec7f9881f1f0627942a78a7893cb22cc23b857a916b038c9154471916611c423491011145205624f9100889314543a08fae852f22cc14b82ef0b4e16ac4c689e50e0e0cd44278713026229e42a7855b0abe158445a88bf117222ac747846d081a1f748928815020621ec26c8365089203bc82e49e5852e233a4a1c7070caa1c6a3cbc8c110fa03bc4f24297852e263442742978d9203d4459801300361e5c14b88bf10f6250c28c807714d2228c23b806b1a57129c21c4af787320e742b0844094d31b2439b8f7e852f0cc416c8797052e22fc18f8f6a8f2f145439c90fe852f22e414b82ef004a16ac364850f128609ac2b7839906de0e7425781312362157c2a686e90e4a4fbc43d8257066237b214bc56f0d92143c94680d9128629a4062850f07320dbc87f91b10d6e4fbc45f887b052e141c3cb4a69873249424f7c56b0ab604dc87249e58d9a27924f6c515128527ae16f914893d3467c930827104f636124f2c56b0a2a4a324f1c4ff0192037416a910284174e0c10549df869205fc7ac49db8d9a250a4ecc55f02aa493a4a1c57101de4a3247ac6150b8218cc76d91c490db0c9c188486b8ab2161224ec0db0939203632092ac8fcb1ea43c647e38b6e0f6476f47c18a2a1ce437c47b58866404a3d0c0dd21dd1cfe5dc8bbb05ea2efa38ed1710ffd1ac67f9881b0f3a121619f86c50781112e05684a286a315342148fcc85ff1ac4a18844b13b20bfc47a886d069e250c06d835113b60c9c86d89ed09162bdc4f185530aea25ea1a8c44b13b221b4435871d13de12144ef83510daa0b9c39d941b0e5d121622589d90e3a27bc36a834f128604bc17f88f501b6141c87b89ed090a1f7476990b313ca1cec86a471d889627641a78943025e0bfc47a80db0a0e21ac79f908f1e361c1c1a085530aa21d843ee876d13c627a412c87a508d21f0486590f288971c7483089eb0896250c17f88f505aa430238ec44b12860bfc47a906113d64f544f7833d066e276c1a589dc8897112c358d06113d5112e17f88f505aa0a64436886b0a0e4a744ee817f0e3a1ac44f794050896500c2b089e913c6032489846b182624a744ee817f0e3a0cbc0ba84fb02ee0a6439d87e50d62276c89f8e608e3b4a744ee817f0e3a1b144f783570e7634aa38ec2ff11ea0b5406e929d13ba05fc283886d10d61c744f6848b04b21f743cc83c1054a276c12a8349064e3f54225471d85fe23d416a80dd253a27740bf81310a0e1cfc4f7871d04b21f743cc8f6307820a9438c89db04aa1c141a4832706291cfe1ab873f1a551c7617f88f505aa0374098850710da21ac790848108ee277c4f189e50ac2426c9cb865313b61c743d083c08f671cf476443c181ba095c7b842ff8f66276417f906113d63a3c3da89ef0fba3d8c7f989db07823a444a147b5878243244a147b38782250c81083c106ca250a1e0c2ff20c227ac74787dd1da60f044ec881320fe27bc4ed8361286a27749bc80a313ca19c425ec6c9213d0f0617f906113d63a3c3ef860310da21ac07383c10ada1ecc4ed943105ca0c9c0c383450a3a49243668e9d018a033c06582cb00ae12f4013904d0d6e35d42a1935b0dfd1ece1e080e705fe41844f58e8f0aa204bc79f89ef06ce1b5433887350e0a1ed44ee8333063e1eca3dad06113d60bfc2a88f3f13de21b443590ce87830bfc83089eb1d1e1f742a8886d10d627949bf83c113b63cfc19989ef219e27721e0d06113d627941ae865305fe3a3c3ee937f265e27bc19d919b13b90bfe83089eb13d212b428882ff12861f8c4f184810a4e1f747698103101a276c3da89e526fe028c20692dd078239fc4ee93790676276492589ee8f6b41844f582ff12861f8c4f185270fba27a43da89df0a2212b453489ef1026276407386cd200929a683089eb0fc6278c29387dd1da6154c4f487b513be144425690bb0d924012406d06113d60bfc4a187e313c6149c3ee81031da612042a989e90f6a277c28884ad025e3cfc83f939113de27644f283c524951f8e4f487b5269e277a17fc9e90ae21444068855f14d2408409887e3101a0bfc19647b5a0c227ac9fd83d30fba3b4c3da8943286229bc73f90d713b150c694e89dc8f6b034428894068553037c3da82a8a6271cdc98950618a2a50ec7a1855b030206244ee894311ea036ca1889ed0e823ebc7e5903513c6277c23484970a1201ac4f287c920c250ac16785f9211227baa19c479286550ee7a189dd04a241b44f6543985ce0e4a860c50701b63fdc8608100a86f143c77154358fba3b4c83f834b13b542ee27d80e701c627644a1907f13b61c349f18ffb217550ce19d81648767038c9a441658caa0ecc0518164a85b277ca1694319e86) (ReplayFast.packedGroup 6 0x2b7492688b308ee16840e08c2313e60d0c19b829b11360bac61443b58036008426280af15ba0e64617851d0026137c915928d076a1dc4267884518660f6403c8ba889bf006c01084c5015e2b749268025002620fc41080d909a2006c01080af15b622cc2b288510d8a0ed43b888450786141426f87d30f961f748e0851f0fd10ed642888b30b4e16844258673076913167488820860720d4459847710420e6428384c5060615842688a790e0a20742878f850e66276c062882504b21f744118f63114a21cc7af888a904b0c9c4ef48238fc21d947d680dd10f5207626288a3103a0d3c04e929d152a216240ec8b307862084262856527f613442b08507004a207443d87e10eca1f7406e8f5d10460b64255888e9047037416c87d30d8a226a40ec13d064e05fc94843039042131428c877113b60c0c28388b308ee15842688a7902fe1c1412c87dd1ec6207450c88cb1ebe225240ec87b1046233a181c4c50a32276c3b888210732169c2d580250b421584268809d0ce60c0c0aa88251f0a099c4148867103a0d247ac48298b32004c0d68d1f199a09d4680482590424f0c181481d8b32169c32485730e8e348c1088d4a8607158453c84d10ae60e642d5859922861ccc8b6874706061af46348d0504fe3542262c01b004202bc45984770ae6004c2628077103a027441284a72142213a412c825014615dc5d44825908a20f40358bcb0e86091c421481d904213442b9818d06de2072262c821104a1314268881c898b169c41084d10ee2158409b801b004202bc4598013073a12bc2cc809d109e028c262920d10ce15343248c35033e0c146158213035a3082412c82109a21dc400d8021015e15cc1b7818d013a0dbc2d385a10ce622cc2b987471876353c05188670492212a411c6550d8a1c5a410c0f3110d1dc624d91008e67157492744d18e1a15bc1ce84af026e41ca262c0db014611dc268938e8973376c1068d64852f05fc8cc41718f320f020b0c51b249505666f182051c9505268e6913910d103fe09780db253503ce14b889902b203cc0b081490972004c00d8077116611dc3e2882081e7052439d81610d9215bc0ac84b90732004c1cd801b0a324a3406c882300ea101c20184a501e605c416786ed098a20d446485071d121f843b2824f01fe032442e40f3804a006c9c9873306ae03ca0b8c1490d9215bc28c928d0e76208c0ac88b302c2194c1aa81711062093c412417181b20bbc0b887711096093c41d47718a0e11dc097938c82e3169c2d0801b13b607041c781711e3e08ea0b0c1490d92056425c829705de22cc00985ab004a006c448882f0e7605841ab914f20f6152c3b8826b00ea21dc2d0801b10be07040348be7182a0a745f848238a320e64009839b21ba18448e88406904323fc695477185ce42da0b0c73b0d9215bc8a38849105e036c09780a302c21dc43e588212752227c88288bb049e217a410c82f1092036c0978877283a0cf428c90f5113d2076053884e8f8f13fc75747c5906a15de03588a28a9f22cc2d385a10cea195433984a51ce5121668a8ce719f11136051870708f211320a4c4b9117e009417785ab04d222cc14b8159119e0e642d380210036226438988350a0e12142a785230aa6154453c88ab117202bc38c80a7249e0d04051920d248e03140a48e9f04da30aa242c50708ee004c01280210036409c3e287dd24e21e641a7848510f506a64f4919f04e609f44a6418386aa0e3a0acc1a905d60bbc01285ab03060a64135851d0732004c2d3859910de15dc19581ad0d7a39b4389909502b21f1c0a492628f8f0bbc01285ab053209ac27986fd06fa095c5b445778352060c2bb82eb05de00942d5829904d6095c3e38797942e1e5c92a91ec8f8f004c2cc87fe8f2f285c14291ec8aef0e6443785ab0b321af2297c6e5196d056619e833f10a105261ce84af029205620d4c18309720a5c4598399112211dc0d4884301c64c5438386c5067e21bc44784ff1799133e28e801300361b8c3088079024d06a64488477067a27ca0c1c51d09720a5c17788b3095e0e6c010801b0306224443880e7249649344ed931510fe210c0578707241a133c053888c83070bac17785ab004a20743a181a9030620842d0801b10a60704297418383062aa2297c8b300260094010801b015e20fc297834111fe21f2297c0a3188a072c62041a9903a1d0c17584b91166004c012802100360cbc1a6887708ee14bc27d80e31eca20fc0d488728a5f20741a684b910ee0cbc4598013004a008400d922b10fa1c1c41180792202126c43a8797099f154c20684770aca04bc05187c70aee133c297482388ee0bac28e8013004a008400d8127030620fc0d488730c22497a40ec51d09720bbc45984af0736207445d887708f2492c4ed8823118221241978164903b0bbc40e88231432093c429482385d616ac012882181ce1b34a10481d865e22cc00980250042006c1a68a1908f227cc3cbc353107d1dd61438cf48e33004c0128021003649c225cc29708e33d0c44c444d8eea20843b887cb0caa0d0425c844c852f0a5c41a871908e215ac926887a8e3311c438c8823052e1e5c868900b119d1e5e14c85150ad65074364900b107111c623888be8e3311c414b88b30f2e20a42b889e505de22d425781310e32229c2b090be8e33279407193490ae2)) (q (ReplayFast.packedGroup 6 0x329e137827304da09c46908cc126d6317a63ccd0719ea3f2413b827918ba4dac6884c5399ea33dc1418c5a98a3166c2d686bc988b0c44787831696472c8c6838cc1050e317a591cb23197e0a3462e4b2385020a0c62a49b99f5226e41478285197d26e66888281199d121624584811371010e02189151dc2003c962404380864bcc2cb87fe85ef121417b8b2305e63382620ce0d1b12310414482871c561e4c6504c419c1a36241378df48e5f1b243974c3b8d8a30d63b7879d0781162e2ad858a91d323941d088e8985f15742878f84985307840eb8d7e982b14542c34bf18776132a5f1c0e302fa04825e6c4cf21b12ea6386831a96c709bc1398db0853b32e4661829d19791dae09783330ed60dda5b0c51d280d2d7e077836521252d7633b920496b319dc8254b57816a02dc5d44b558b76077c7414b49856a13f2339c0f322ee19ca59cc7090e163ddc8be4b2385ee33da57fc199033608f2573cd8704e235da540d36b15012b769b1864682231e5c0888c9095b70ea42954ad5943a21e2564c00f00f12aa61388ca8952b1aec7cd4a8b82223ce2544c2371b8d2a0678585d5148129fe02181aa94f3093498b4a3b89664bfa4f2c6a10e8d271608b807c93030fc481f4939930227141a1893892fb25f40ec81d715a925f656481e516711da60e1897c89c3073c8eb43b7895a13ac2709385076e00ec20445b78bba16dc0f1876892fb073c59c47fd896212b495947bb80722a22093c9e5024d1cce2eb87328b1b1eec3fe87f30b1a17fa399c03f043e06b2093cb590a8a150c25884b314760c5c18c826705320af41558b4916ae0dd40e5897d164645e45af8211024e28f45ae86830bbe1cca093c97d164600fc5ab84ad0966049c06b828315cd049e27784e1024a05340934a3b896212cc1348b5516b225f4591827704f22b9c9b58b60946f175437f4a2b8d32191a50bc03b270927ce2dd81c90bbe17fa4f8c3d300f9277e348915492fb277c1498ae7051e25f45ac49ef8226503a44dc3d91135277e5b089df16ae1ba45b149ed8d3212a24f4c58d0bf927960a88afe93bf0a041438b5915ce25f60a78afe929b00d425784b3010a4d7a271c4e109c524ae2f091df123f4df432c491d8b9a113a465c48709162a02460c4ad257d22ee0a187dc9173120c2458a7e8e5713dc395845e88b715b4275845b0a9922ce70e8e3f050a39d23fac7f5116647246388289194d1e5e3cb91ed142d1e5e8f78796916b160c25448b38fea4724140828518f106de2f081b6915b18648f98ef503dd0c261858308914f0f5441e48a58ab6443a2b1c33b0ac5227e27d905e913700b45454895866628aa41ec033107911c628484709123154c9ff488f869245ca1d2c033074922362df90748f8f154c3e34871896621c21d3c5c3074d222e10290788f831b243e048898c3a4fe2047c541011d221e01c92c48127024c316488381e622b243fd26f273921f623c907c90ef141c898487586b24a8a439c0df1cdd21c6277928090cf141c745485d8aae3e62429c33b13e10e9e01983a690a3126c3a18f609097061c172838c909306ec16548458e1e25f241fc5610abe1d2241ec5c322c2063a41dc00500064874741483980820efc21e9183215d20c62e08e82905f09ec13f8db0905b20b40e181cf1b4120b66e581d91aad20ae415882d03c607845f1482d90562f740f28db89057072c0e681cf17f520a641481c3039628ea414c82903aa5062414cd5303c63562412c29d1ad905d62b8854d09de05d2411c595089e1532410c5a50b2a1af240ec91f1256120c48e48159dde3b742ca800d03f91fa62e091c48f9746d433d867f1a7d1dd628d807302411dc613d87748e67094c77e81b28cab3a5427d8f8a8a9f19c499c447188e641aa1dac513146d0c0e25790be81e70c0c427847101e6153c1da86551112094498988828cab0ed432a88ce876b0ed42a788b30e6623242b5924d102a112441a88ab2856228a399d4331165153e2a7887a82cb11e40b246559ff20ed22a7c0f3110e0ed47fc83b51166153c1da88cf0d8a0cdc06f88b30732169c2d585a10b3227bc7ba818910de1c143a086bd1ea619cc46482d1103619543ce82a5252e09e46a6454f906a0b6412887c9119220544514303860622fc0c0847104a2156c76188c888e311c41da44c58a2a442a1dac303117d0d766ff82fe8697154c4934303860603cc459802100361314057834b076a194c459835d109d0ed623b884f110e1cc4467854f076a226419d89f28e631b2439b8a308a9f11dc19789f2899f1f9c3af80b886970d2c45980f3110e133c3648477109e27cc1ae832f2649133e2b988b308ee153a1a5c573094a006c01080af116603cc2d385a1110e0d2c33984cf0b32169c323847718a2314c33d88c8898b0c0c39988ab10421cc441a88b308ee154c81387dd0206131443d93ff10c91cce44c824d10c9153e46787470a9e23222bbc2511131147e3a38d3c89bf146420344c58ae222cc23b85730026006c4ed8fdb249a146405084a100ee10e42bb882d24d220aa1dac2430b42006c19390db03810c0e4108303076a04a4262884e876b131445983b5099f028c42743b58036008426280af1166208456e924d076a1344267887d15ba493423b89f318760d7419d865510e21d0c50c44cf876a006c01084c5015e) (ReplayFast.packedGroup 6 0x254c189825112c10c4e8678a4b066629ea17dcb89171a38b41b690d705f60c4c4b488d912ca11f40358e3f181a15fc26b431394ee2b145c48b8d06262414516806b181a145426bc6cd1d6e4eca189c7a7211e09543d58377029a2aa217dce2d21ae0db417d895f049a24f217dc55b0a264cb43178b89171a29dc4d0831305f609344e942fb8e0e0bea189c24d13210bee07987a7025e135c12a87a505f607a41128095029a051404c81971022030c99b8ef7004e3af427e81b9047e1afc18950d786da0a6433d8e4d047208d41178c4f1b8e378c027888b0f161d2c12781b0a0f3433c53d4a2592ce01ac46d4977a0f224ca4a9c953144a2b124a9c95f12ee0cd44a94a2586760d0451250cf86820cec51350cba17e43060c58d228a8319345c48b8d012a054c0a28f0325ea17142a68e450cfe1a1c72685411c7d42fe55f824f139918c655f8631153d42ee0c68d22a16f1a0c859c5b527993c664aa8ff3129533e62cb8f1898d718ac389495999f20804635494392b2256a40cc19f18c9159638385651032250a706c19f1a3935760e68d5c9093165c9db46d78dae212251bcd9104de37e21c1c383070328dc1c092c08707341c70a83831c1941561a19054a16301ac0348996946f28dc7164e95835e3a52857c743071d42b651e8c0ca14b17840da937d0cad42860ff8201218a330284fc25522a54256035806d11dd2fc6035806d11bd1ed602087b485530d0c154469d8e6e1a722f4c5e10cb115062a085e88837359c20d4b5d8b6a2d7233ec67d24052d562999412913f13bc44f488d87362fc218dc70d06351e6e0158b548cc300b4446453b80824fda047c53b011d196e330865b0cce03cc2d84567867a1e6a20cc4b526e50fce2c983f28827104c20c41698ace05a208ac1152811421639b94168d3b359c34e50818a064e627c7c7371f1d3ed627a8fb48bd314d42f440ff88de03fa83ec5bb2341135e1a084d6a073066c9934b598bba2d6224ec47309393f5677b84089bdf3c8c6f74e93a05e40e2189c0a106252fc62cc85ab1fa92ce61cd839d1d2519b659c866c899313245f85079931a292a83ac24d11d941ce28786bb0c161be27d4c1f11f5137ce06d8df2a08328548058a4485af410416b506b86da25147165061866e286a77ec7371df9153e364854ea0bf01a403589b2a0bb09344e649cb84a2272a81cc13d06be40e2829c66724853da67b48526a0734c148494fe99d7240e226ecf4d06ee13742698fe8a09b12b49b18f02a0971bb4352446188c203ca820c2d905c6260a81fc6050d492876780864883ef0ba450e86cd0a3a345442286ff0c16181434a85b103ee3d4a796c4971e59409636586c710193f7616882dd13053f566b2839d21f203ca7e4c4e909f61be27d7c6110a3248fa736c2d91cd9191609e835f222d0b1e36680e705d2248c163463d8c8a18f27d4d36725753e6671683731c293e2e74b82669f0b0dac7c2915b01e6102a7c2c36b0a9e02b427d81789eef317c68b84b71a413dc61b5824086370d8c09e831a9ec30ba4079851d0e6e1b242b786110dda20047c784b11e72098a7afc429086a15327a9cdcb04493ce600b80e121593c86783822485af23ec16b88ea9e1f3e448434efd8ade3fbc50e924d06ce507c68a4ef5a082414c9aa46318c620bfa76fc6c923724902231c46309493b6e2a385490629060e39d81829d93151c2a491189d5f38546548aa905163b847274e9fa11e1f749de84d509a63f7268ac2e90d9a294251bc38b1a2918fe31c863e8b97172c51b4e958ca64aea749c46701e53a3e321869e9cdf1b2439a4e6d8672141c1bb8e6d1ecd38762838f5f05b2037440d881f0eca3e0c08080b704b122ce4598e3f1c3a0a041418da526d632ba736c521214939860c38d229c1705f46914df385be3cc2474c8e911c5250e1a08942830b145c0c280e302410e9e85883a69833066c0ce8c18982f16a42cd8c169ba7099c6484dcb807e06aa4bfc19d032e324246ec97f05be0b4446e497f92fe0b544704d7781e615b487244b999e208046674207897235dc1038dca9aef374c6c64b6396c637cc6bb82891c152d065718b2704fe2d02649cb2915ca09fc5a14aa9992609b45544c939bfa0a0c6494e259aa20a4c6344b6396c6361c13e8e249c27384c13d915e9c2708046404def9aca08f26f6cded1b0e07845ed4ded83ae07546004dd3840612e26e5c2011bb536e66dc820d040632ea6dcccc1040233926b5cd6b04064c2a6b3c39b073a117c07949fb93f644f410182111acd368604481fc9b0b13949e04d81811242126bfcd650d3d35866b08d79040237426b0c203041a35826b6c6a30bce1a9a6b2c66b01e648da2b2c56524e51ad62d686d10d6a009a6acc25f05991ad612f86b49aaf0d34a1c4d4f80724b2a6a6c089245934be0cf8d0c881742442054d2b833e34ac676c19f19d934ae1008cca9443339c51081ac9a531b347f382ca9a0b374c6b082051b0133e6635820518ed326e1078def25a6326a573ce1315ce31ea67bca850a9931fe149820118fd14962928cf705120a2c63d4cf7993e0a4c6c34ce78b2a165c81281fc999b099413185a5003a07f2635cc83041e31aa653cd3f1a5e0f5469b4c79a33a3dd406b404398a6010c4dc87931645010e0218c5398f2329c67b8c5305020a1465e936b1a05))) (q (q (ReplayFast.packedGroup 6 0x47a22c7c1410bf515fe34691548afb2dcc0c744d98afa1ddc0c744d78462393224bc1ff25950ed601c83a380a601e21cac5e71ff90b5e0ff864c8553173c83841eb8c96188c6b54167855a0bb207bc6e31fad007e0b38f750ab6007c1548fcb00fa303407b82d712f607ac8bc8d6b026e156c7ba807d181a0b5c936803d0082057442e8e37031623a494e90b085af075c0f28d9703db3bac72241eb9c960bbc4bd84d905ad03de98f8f750ab63f2c03e8c0d05de07c46f180f703d6075c8bc8d9683d707fc0f58777016e38fc11086971b2e1e6c72241eb8efe3ba489481eb03da313c002858f0c3206d416dca891c9903de6f181ff1eea156c7e5807d181a19d41778e4b044a0e8c30b80951dda1e2c3c68ee91c6e1ee43aa878f0b7e198431a8e3f092e1ecc7ba807d181a2e245c680b104a6313c6918181029a15fc51280af1952217402f805b11e223a427e83a101ee03e435f929713650aa615490c113410aa62ad813717122e3416d8f01076a0f4c45293411e060aa472285d107290aa60ff813717122e349728f031c6e17342e882a8876b0b6c7ba807d181a0ed40eb81cd03ca365c6e38e450ba23eea1dac2db1eea01f42ad813717122e34780934125ca3c0c7228e370b9a32747278869135612dc654814d1a450b6e0f88de303fe3dd42ad82ef1c9608941d180990f161d2c3dc84d70a260ed42c285e511ae303496d807507fa313c02b82db1c89235e0f887b383ca3d4c72245e5a62e268a26bcf7500fa3bb46068e370cc238fc26b81cd03ca371c72285ed1ff9135e7ba807d181a135c0588d23189e053422c885d1c9a23a433d89ae8a833c2c71b44d9841e365c01f926c85b3125c05742d79c96378c0ac83a30f161dec16b8d97208e00fc606809f0162021462742d78fd21362154cd971c9e0e940a684b719510a5e7268dc70c2a24aa0b3c2d902ce007c14b90a31fb60d3c8df80a90f664a741ad936d111a3f6c0f8831104b60264848429782ce007c1af829720420aa414b835f20420b5a1c0c3d30941059e00f816705b10c4e281901680a3179402881b485b713846e342a99406243c4cf82db1fe9059e09b8b8d02ce42ec154835926da0ba428e8fef249a509c3058f508553059c4b890bb0a3a3a9c18982a91c2a509c1c08fdd133d0e060e581e11b8e482460642a9859e0aa44cf898301be1b1494b42a9849a245c1548a0286274c1c53a42fb81be1b149f841679d4e0d1c8a88e2d02ce436c0c383810c22391417d8c4f0a820d0c47d83131305150649789cf062701a40ec8c0d1b2e00e496d42fb814602d471f8495155e0d0c5064167a1b645440c388d721be24ec1c0891700d218446e38c0d00ae2b3c0b386a485b3007c17d90e10a8207c41a3838f10da0b641c8818701324b6c606831322aa1f3605b8e3e862707c47d4859325c21ffc11242d9989e090411d82ad159e015c0588c0c82cf01a460683fd0f76252200fc01f05b2007c0b3831306ca38b481082971dce03bc098817b01521ecc12689cf066a263a3d9ca5914c611bc71f84a1121e267c0348c0d07fa01d4722803907290c4e0b3801f0f660c4c12689cf1306263c88e88ea8627348c0bf83128f67382c00f463183fe027a16bc2d71fe90e061c0807d181a01a4482454f806a4b6a26cd0471819059e00f8a6902cd1036118869e870301f447588d918190d9e64e8e4482cf007c0b382d98302348a0b3c2d9003e059c2a7836714e2290c56083351c5a0d945218ac10e0e29c42948a1886cf153c0b38251015a0ecc77383139446280c48786b114e90b662528e3f05b22a742378aaa85b3129471f84830625059e0bf8d22803f0b641b383810ab63dd47e5801f02ce103452a849700fa3034318806b00d2417c4d389a909b2262a318c07d181a18c484a806d17e2239c77a88e48c63093447144d992ae1364991440d8ab63f2c7ba840c8707242403688e082cf156c7e58f7500fa2894606401f803e4ca41c0401f803e41ac3e68630803f0e042ad8fcb1eea1ecc33480f30a2a41ec19789130706007c8759089059e0ddc3d58ed326ba3d149df81668707244c334907b065e1ecc1c18909121623dc99d890c922719a483d832f0a2a1ecc4b080f30cd2236c00f90eb21120b3c1bb87af0eca259ca05894a870701f48588c0c870341745394367927a0b641b38d23030e43847a189f907060e044898f650c221afc72281e3131e23ac4ab89ce929339141cac1d91b2d0d9e7a1895112e60e540c388d712920e3c1a6836692930b9c1c0833f12910e566ab839512920bac35888d6927b23fc16c4917839e070c0e68e45215a365a489c07d181a0784475890580d626b246cc06d122d1f361b691f11c5918c64b1836d128e253c71643678d622522060c0c10a990b661b38e6105b10d9e16c8f7505f70bec4e58a7085f7094453942d985b20bec1b38d228a8319343188e4a86cf062c55f8a9f090638fc36490d509490c4e2528a9708f238fa16cc2fb06260b64128897485b309444988a491fbe0ccc16c8e2d06ce2862189c961217629741898a7689af29f42518e3e8627156c189840d94a62444035807d18190c4e289932d0b0a03cc23488971222289c53386c901b604bc20680a320ae1f34489867f1c890bee86590bf1a460bec53b89751492263449842fb85f6150472542fb85f6) (ReplayFast.packedGroup 6 0x235a0d8c0b507bd01467258237189e08ac6f18159053d00c6028807b214e392c0b085011c8a01ec028801f0362014c7268039083e01e496d83d3006215020b0c50100a201ec00f8e4b1c8a16d4341841f086607b40b08159045608c46e38c4f039e08220b0c4350b6a1a0c20f81611b8e073c2ef83b51bc6085c4bd41618072065c5c48b8d00ae2b3c11b85f100f201d4073849b091a0fa41fd8161046a03cc27e8ebd1c5a201c15d813f11e6254a0f6ce371c96391401c8e4d0afe371c9e581cf0bba16d434181ed16b915fe01c8e4b00ae01e403a83d3279600c62da8b5916ba078c3fd8e150f72044c018450180a228f403d43df989e08c46f183b58c2e441c73241ed9df61fea028ce4b00a238fc342801f1b2e083c2e0841f03da371c0e183a71c9a02d462782311bc6185c31a87f70ff63ba43bd9207000620c21d3c1c3041e170433c87f70ff61dfc3bd91db000220c20f6ce4b00a238fc3428d97041e170400f841f03da08dc1158c4f1bc60a7e30b8ed7111507b603d8051003e00d40d8808524f208cc84d8f9e8363235c71f40519c96365c10785c100f6007c20f84331c6e00cc0288e450d060764418877d0eaa1f5c4f440519b2e00cc725820f0b8217e40f68dc7038620c441e83a70eee1df4280877f0eaa3f147268051076a378a028c46900ce2e1c5c58231189e013c8ee80510362178c1ef87bf0fa60a7c1178e2c83db015c3ec407b83da01ea212ceab046a19ca0f6cc0d0f9a07ae21b801e80f7392c0f5807b03fe056460687cd181a007c20f84331c6e1094726822b1b8e226c0f644259c6e16fc606801f083e3bac72281e5193a28449cf85e480f730343e68e4b03d6303400f841f086638dc2df807b1dd6391434181e5193a163450843b58c2e16fc3be87550c6d07ae606801f03d610dc3e641eb9c9601ec6cb820f181a075c4bd407b813a007e00f807b22f207aa0f7c443070107ae0f581ef1c7e00d41da809f010a235a1dac1eb03de38fc6cb803503fe087404a8de3076a391434381d90afe187430d83d3084a38dc1cc83bf0b9e20fc3258dc70c66191a325c1d90c9518ce5c48b8d00ae18cc46b464b8b76177c4f987ed0fde1dfc3bc81b500023a0a319c1990be23ac4406936f0d56411230dc1d9279238dc1ea84248aff39142dd81d91c7e393435288a507a647943f687ef1dd21de48f480031d050ed610e8de303fe00d45c48b8d1c3638dc1da8e4d0d1222941f583ff0afe22941e98e1b084a38da1dac03517122e341da83d307d60ffc212857f83aa070c70a8dc71f86474427e4425890220f21dac03505b6070c31942dba2361ddc7748f1724f2313a0f7cd97006a15cc0f792c91bc60ed4726868d0c9907be2b982db1c8a0764234862f03fe08746f183b51c9a1a348aa84a9189e0f4c1f880831c6e446c1d2883d0eee154486c8ee90fbe07bc3e1861b08490ed616d8e450b7607641da83d307e2479471b87ef0ef2446a1dac2db1c8a19fc0ec84a12792110c71b8e99268a446a16dc697285107ae8bc8c0d0f9a30346cb857303d6391416d83d3076a1e6c0ff8d6b186e4b2463780890c46291c007803d026e32a465b8287052638547278f110b9a1ab415682b10c963d4426bcd65255d0ed62dd81d70efa1f5c05891e5189e15fc72642db9b2e16ec60681d709521a3472682a91c6e32748f287ed0fde1dfc3bc818f016235ac33b8c4e83d7365c2e2869705b607fc0f542db8a7638dc2e185730d2e12a41e9846903ae18bc8e283a5107a1ddc2a890d90efe3ba43ef80b10f86313c212857f082239348f493710cc2378a0a0c2bb09f901ee16d801f00f6050451e8e45039e078c6e38e1500ae1eec6914031872e00c46544297a3a201e41f483fb239d05062b981411c7e0a5c3538484852f38fc7258e1b1c6e121421086a308ee19ac4da4141806a392c8e18e370b7e4cd46f18159052e0f4c1fe87b31c8a313c341888b1daa1e2c7748dc702821e3c02b8d2323ca094c3dd8e4d046a3e6214bce4b0952128422183b5189e4cfc33a87d90d22015c14b407b85b62e245c68d9709ae07540ec81c31c2a39146e3805724163f0c15682b91fc600d403d8113196d1f6601a921689af392c6cb820f05b6007c3ec83d310d238fc34288cb1c6e386c35384d70902278226bce4b1b2e1f641e98e3f044a135c46bc0b5189d135e1078e3f119638dc70d8e4509022d6426b48cb884220f2434c3d3041e0fc41fe8e371c8a063c341877d0c031f5c30047d99c96365c10787d91c7e21a435388a58902232a434ce1b1c6e1084243883c8fb3392c6cb80350ae612a42508443267e19d41078e1b0d2238dc726818f0c2a1ddc3ea85e90c674a946e342db85b600fc606801f0c6607940d58e448c6700fc31981ff25920562319cc0d0ae6372c3e68c0d0c660f4c8c487b39c9639142da8683007e021404f82171bc6185c3c68dc7046e393434f91e50bba12943f6844327d51e362ef85ff0fae3992319cc0d2312464c25445fb8fb218ca16dcc0d1c96007c6cb85c103ae083c3f4877d0fae17ec1e980b1189e1e34722868323ca27cc16d478d8f9a083c0eb80b1189e15cc4ef8e4d0cf623d233bd3710cc308a46e345fb981a007c2b987cd0bf64ad425445fb803e365c0eb8e4b041e1f342b984a90cea1a4447a8e4c8bcb19dc8f145d1a736)) (q (ReplayFast.packedGroup 6 0x1d043d784a307e221bc1f483fd00e603cc3a287150346062428b856b1e6e25141b688530246425c37f871f18a2156c7da4853821a1b8437484fd171e28ec578827f16cd1fae0aa87410096400c3d784a306520f4c0c4942d03460c7479b812c8f5f1ebc3a293468f9f015c43892988f5f0ca402581891ffe1d040d18009063a0bfc09682498d9a039c79b82e9006e4fca096c24902590ade07184b3019613f43708f3a83470adc02587150ab640843e7818900120c743a0825107662924383852914323cdc01b80cb03450ade795804b8e8a1c543a0804b02560c7415b825112a625d4524812f1be5012e0c080090032419c095831d056e09440258a488f5b015402c8ec68033006400d93b280334ecc48b800b0032014c33c479594f6289c4b0900b1409159609785648ea304bc8a546c3a7de24420b2ca7b12c2059453340098d863d0c004874114ed1d3e53d85fd12211d368288d03052632f2361cf43001240da32ac93723ee26222e5c5cb1ddd123e7ff848f131d17f651386b114090a5614a920f140d0d8e1b18a7a8a5b25841a18a0488170ca47d54363a19e258214ac85305290bee8ad840a852b253c4a341958ab605442478c14830b16742cf8712801300243a0819521a2156c81087cf04a2061406580cf0766068e4629090832b00240c487411d3a0c74128812c82c70ce419d894a825b43444ba8ac505f62862004c00902570ca494e400984a20022063c1ff0659002600483630e820c745248739158a012e3838f671f662862004c36304a2156c3a0856b063a230c463897501b61ce4562833b131a292409b832905fe0b7c6f9898b06ee4a5c296812b025a2ae43d587ad0f5e134c36086c50d8613742568ed302c61e543b28101018a031c9a58f9b152a012c35b86e50dd228743a6875100121d3c3f98195052a068c0d087eb0bfa185470f43638e820ade128893082eb0adc5a4408f82621c341b1865502ea023c0bb498f94ce1f24529498b86760b7c0648df30a5a13724bdd09513652526007803d1ba521a6434894892e70254758814d23010ae62c9897282830ae40a04905920a3e747b244a9886e12a2235c46b14b125ce2ce864e88f7015c28e927488d711ac23d846d149925a627284f723712596237848114c5258e1438e0e92bf08744864951817e098a4a4ce39180a0f64717493d80721ffa495c07d200e146402c84008273143c35c86f881d303a409c446187360e74230491f845a41ea48bc01521f9244e0078262921f114c049490d81123f4a395c45f0e560f2c863446b949e11ac53145eb9f9e17aa485c0110046035a484d09b015d24162e6908c8bff00dc2ff48f5812e3d2484548f3890226623f2c7e50cb123ae0d5800b242123a608b90e891cb0ff401c92a48cfb1f9433e48e38c2a429246bcc4d040a310a465c3d3095122e602a8c1a914f0134859489b8dc61bdc8e890010bcd222e25393d70951222628c807c90ff122445c486990d238c41ed8c0290d30f541eb8c0690bb11f424089ac9063044c8e547f78fa635bc1388c708fa709bc1438c8a8f9b1b3429e854300ea01f428c8eb68f7f147417647b991821af23d9c5bb03be48bc3cd478f895a4f9a26fc4df09411e2e01f809d1dd644dc3e04625828a189433047878232042427e46d18d723ca2023c5190da2011c28c8c9500721b423aac571275d1b469628fe48cf340bc7604677a3fe2dda339d02f02f519860a9935302b106d60da8c05016a2eb2209c413185518e60a6885c8c6f0c3c359826a8c6b00e49194633813a3baa30dc6cd05d9016e057805b0f0d181e27685430e59159e06f85668bff403403a45eb8bee431a2f3c07900fa147494c405b80b602ba2f1c0b71a31163603589b08aff05bc0c64541970a2de425b8aec8a033ba472b44259dfe4dc2209c0b1177d03de2f686f701ed0ffe1078e40852f015c01a829687bf0f7c5e881e51b1d0f7e0ec81d7180d0eee22183d309450b6e660820f1a390aee2ee85e11b810a7e08b8d1c841345bc0c741ed87a60eea0f5d16f23c906d605b80b1189106c62f0891f23e505660a981450a9901ee0cd8eb9150900c64e0848b137d000600081b4803f007c8bc803080a3177c2ff87ed0fde1dfc3db81b500020e5a00fc07b00a238fc018801f1b2e05647228687036235ac1158231087a371c6278e3707aa41f20d8cd9702b239140ec80511c7e00c400f841f036105666cb803100f605640b0c1ff1111056600f803100f605646e381c3083e10f471b883d07a61fc20acc6890bce171430e81990fe208dc212407b80a238fc018807b003e359c0ac81ff1a9e07fc726841f17122e346cb8d6b087a38dc01985c302c239140ec83d5072e4e7c8f24161887e10bc78e83090c46066c0448035087a17140b0824300a604fc7848fbd0e1e17ac7c384131f3d05862e2819b00ae482c114816082b300c48bc80511c7e00c400f841f1b2e056472281d9036310f44538e3682b3365c0288e3f02b2235a0b0c0351e3a04fc43f41599c9a00c403d801f083e05646e381c3087a058471b8de3107a0f4c16d4161843a25ea0acc0511ace00c403d801f17122e3490585ed0332171401a808524f220441f583ff176613f431c86d10c0d01460f5803182c238fc72585011c8a16d4341801f083e00c40288dc7039e177c0d881590462) (q (ReplayFast.packedGroup 6 0xbac7a1876f0eae040446d8971129625e40b893ce820304044968a15158627e44334101a6ba1f3c034850702021d847698f1b20fe286a3e7d35d126623f41a086c520fe455c7d24757948a02743ab476f91fe06ba1aac0d12212244a0d7c32b05ca0b9c17581af0ede05fc476898513261ac41aa89d48edf06bc26ac2e51e860bac17382cf139a23b44c28993127e0374097833d1f2641fc84080c50ede3b4c4e487650fba3d7474389b11e4a26ea0d7c1af02fe3d0c17582e706560b9426a8a45125a28543588355158513561738991059e0b9419582e705d63d0c0d7817f013a1d5c26a86b106aa224226ac8fd124220748ab855306aa24cc3628ff3067e13523abc9fd0f9e241a26ad16b103613547d1435586ae24ba150c3dd146506be7a182eb05ce0b94167835507160dfc4d481af143228544a5935d0ead06be167895301ba26ac0d7875712e106be167907f067a1dbc558879d035e095c15049ab8eae29124d4c24f1261263e4aa8a4527aa292a1aacf4305d60b9c17283551432254e4ba8abf149224c419e8ff7279d0d561758f4305ce0b94167895306aa263a4a9cf4305d60b9c17282cf12a6263e4c7809d1352282c50a89fd143648944a549a9935225c4522900b158526a606e8756931f24b448388db1d3e24ca4a9c32b125f1cec1c847578a0e01a43ab8e88922722bc75848fb9f024514131486d9a321a1c68d471d92261c722b3c7070d8a159a433cc3b20fd05c63b0833f0d8a05c23fcc953176a0794664434998ae073c63143258ff2075c6ae42e5864a0d1c0f88311230e30641a4818b026e057404e8de5017a02642a1906f146a0b9415782b1055a219c948823b00be3b1a3fccbdb03862f9a1a4c3250ff20d240bf936d22ba459c04c84ba8ff30b9c1a3832503e2461c43682551bca1c3c2a18137093a37fc59d898f059e3a1404e9143030e02641338017017e401c3fc88fb13991fe62878ee3098e214c3fc48fb92e223ec50a8ac3156e01a40648343176123ee47d8873125d1fe635d87f8931f0c941a381f11bca21b48c3870f131e0d3c0bf8e852285263e173898e90cf07c411d8085230e2cec0138867156616647818224931f0d1c19281f1230e21b412a8de50e1e150c09b8dff1d922cec1678e85013a450c0c3838b013202544c78c45002e02fc80389a9130a275449f89bb01ba1b141a18f6d1d0d26a644881f11352018c07b9303159e070428782410b26028405787ff08be4a14234912d00d22f324d4c86713224f5412789749323093c50c489194362244551498f868e0c940f891871bca1c3c4368e852286061c12a8dff059e236c47e88731265219e0f892bb047619ac057471793fe219a153c0dd0d8a0a9c74a87169317073c5db495383b2075c5e3494f9b1209ec6fa494784ce1e5a4a2c7931dc2245c092491f997a09c465f4917802e2b22463c325215d0e3e1a3838e91870a2462a489f890e4ee2449c47714c92236379856890fb1b7c80042fb86a60bea438c0391565214e3659014871f0c941c747eb892a10123e9c47713851f3e4488a32884b0734212478380761e0a3e4c2010c951ebe97789808f5b0024949476385021f4a3a8c737123d17962da85e482731b1c09c46d18d8e1b423a7c4f5113d0aa621e82a88e8b16bc44647118c0a3d82361c6db21851ad62598f388c0708347094565851231fa2b1c91d2789106620f84188a0716ac35a44dd8a1e2a2a0dbc1c7036d12ee05680f32121127638890b488170cec205448f88ee295a238c5610606410a225c2390d41102e3d585631da63d8c291852124ad0ade28786f8852b067c6a540fd9fb63e2a004c0090ab603f2124c6bf1e99065638384dc82cb31a46998d50825b1b3407382e90591040e3b08e8a81fb14540a8858880971f247bd849c8033251414a40098e72040c00c8ea10032400c0c485170206012c3a280090ad60c7407e8741025a112c1248a7b144e28143a88960825b1d0407e80190312400c28b81030096156c3a280090ad601cc92d83fd07d204b453d8a5d144e29dc5368a670aca2582096c0f30766408415b82392122166c2d488930c8e1f2a081c745268e03f63a2804b0e82102c53b40198e8a0064025891080331d1402580190e8229dc07a855b00121ce428a8a7b02a203f45368ec50206258406d812d24b6131c5298077018a3eb43d687610d9a204c502412d92c20594205907882071ce409640fd82a2012c3a280f50e82006439c8a7b14ba29dc2ad800900ce140c064812d12c2036c07e87610ec63b4c081860310fa12ec533925b14a504b63a2804b0496277419490630e9d006600480f500321d04025855b0e8a019c4b080db025a3ffc52987390a2a29ec60a91a3032a123c53387610d8611c482486cd018a1ebc536412d80961d1400480f50032258406d87410ab6019c2c0814f0e7229ec0ca8761209229b409687ae832b012c3a28a771da6040c43e819514cd00660c08fff0031012e39c804a8f5f3b1479287ad00ed012e128804a8897112c1d9404b8e82012c56241a382aa3cda096c6d91f35012e02581a3025a15ac00487450ab61c5428b81890f5e496c124836d065a086c01a930084931b3479b82e90f9e4802096c04b0e82068c18e8329049204b417f424980961ebc00481890ab6496c12447af82aa1fac02590030012) (ReplayFast.packedGroup 6 0xbfc2b0839910de004c2d385ab0b32082c09b84d1035a1af432484610b4205744fd822b065916860798107013a169c2cc887d0ada082c3248af7091a004c0d684d10a3a0e6c92685a100360c9c3a38807038201e41924461820e02742d3859910fa0e7425780f30ada082c32484030ac204dc2a684d10a3a0e6c17f8b3908c20c9c1828747052911862cc85ab073221bc35e813702ba169c2cc8649002606b417f89fb04520cb63cb82eb0226201c3a383248417004c00d8025020e02746a682ff0b4e1664324820b05d606b419689fa841703cc083809d0b4e16643248af7091a1474009801b004a353420185610ada082c18181471d7d082e17f85a70b3219240798013102e0cb40d6820a880703cc083839910de15b49268151029a02740098599035a16ac01282670b321af4648439b8312468a083c39910de16ac2cc86bd0b5603cc2b6924d004a099c23084030042004c04f8101073a169c25785a1020e0c74004821f0652052c0aa815b1e3e22440d4854d24560b3c3a7810d047a0cbc392839a900f2184128885887372264192885f1ed2216a083c5ab01e615b4926802504ce1474257839b0b32201c446810725f213f43708fa6900f16ac079856d249a009413380210026006c5598c9088c3004c01285af09760eca201c0210026027c0798671112219ac2b6924d0b56009400d8267080611844038ab3114a3244079856d07321ba492e86ed1eea043455d489186522242452c51d01e615b41cc84af0736041c08984fd0dc21b8c7ba8aba900f03cc012866b0042004c04f85a70b32006c403832903e2191c5598224900f0084009809f01e619c444881010ada49341b680190b5600941338806912303cc2b6814b02b60c0a403c021004a006c0098ab3188209b40a68042880716ac079856d249a009413386710cd60084009809f02020e6443785a70b32116411c823120061d1c35e864708062d8c10f888c8807400c080851d01e615b49268013004a008400d8ab30806089409783290032396a201c0f30ada0e6400984af0736201c44d8402911b16ac079856d249a009413380130042006c559879690ff0b942bd487d81e612443358d668f5710dc43547a3833e34748508ce485f30cc412b83770f561ec43d18f8305f215e243bc50f02aa3b8a3cec8af0f3921963f0876501ba43c2429c40b06760dda427c2d510ed1b5e1ac86d71ea103ee16f80c901f50c4e27f85510af21f843b28312903b0b9c7e0481b911a0c923e7c3330f4b037c1688f2e8f3f1c1c18f85288f3b026c47a476d85ca3cfa17cc5230a420be23b3c1f91d25134e26984d48ec70f941fa84fc8223044489041bf837e44423b0caa71cf61a1c73944d59cd61a043428e7689a719fc3438e7088d7227c235444d918631721e0c20319d90e3e13e8cbe868733441008cf286830e2c16dc2db041a084466540d38a22034a195c1e51779034e069933084db32243b1828304da31b2153c44d2435060e7578aa910a5057e2909054825f22941c74101820204bc0af832b03164a9a097c15f065604040c1815f069e04bc4ba824f127d060e1a690ae825f0a9c0af834d0656212c49680db0202060c56186cd117e0d0c522812f0e0e0d0484789571e361d84269876d0f4a43cc03489cc871f21fc546847d15390d1604c9310854f057c1958101054e0e3c1a283c1069a42bc26a855309023cfc06d87538aea264a26acaa11d3e28ca1e0c15f065604041ee92a6868b057c36680db065604041a2809d118e0d0c46488ab0916154c2ba8864871f0a9c06d815f065604041b788ff069a4a9c85780a71546154c562848b0aea2752153c15f065604041c783c1013a135479f82a7120d13562a982e514de24821e0c15f0d9a0cac0808345109620d41a1438f82be0cac0c1832b02020a9c499434b8a1e05347714343a6a2454c12d8099012a4b62153c187254d07be0f7865882bf3d0c43e815f0656040450a894b013a282c1538743215e4994197818711fa3a1c3ee8ed324360e3c4fe42a782be23fc50a894b013a286c0808a191d3e27f43a9818711fa4d745058553090215d44c2415f90fa057c47f8ac312e20d0c362832b054e24b416a834b068e291461a921a8697402c4c7909f10e50a9e0af88ff158625c41a180df0d8a04040c38753148a095c7f9881b0f3a0a9416989cc82bf21f41a5815f11fe040419582a7215e0cbc3a189790d8a0e3c4aa83c10f3e1d9c9e7893e854f25e419589751d121f743cc8f631e3204dc1a3911922a61c14153434b90fa057c47f832b020225e446d884d109e061c04c851d24ca25d424584d51e32207c7c190d9069625ba1aac3551ead0d2e7ab80d106aa3afa153c25505aa0a9a0afc15f11fe02749ea889113a9057e1a588ff02be0cac08087cf030e010a1a5c8ff020202743a9838f030e1d0c40e89330696248247fc32b030521f61958101231913560c384d48f9f1f3c47e48678f2e3e043fa4853a5d2327a403c39b073210021e6c85309f20f3440348539d5a119c2a486728fa3127c03e438f82020e3a3e7c933120e402c46d476f8a32214a3abcac3208225c20c1c10103051ac66d48e2103b6307a2aac87d26ed1356080875285cb154c2a88a9a835f15543e84101865606bc080817f0e8646620b8ca45142a2b0c358892c8203135417282cf05ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x404060903b02aa0e4a201c09701360e721c9c10105fe0e4c10084030aca3752201c201050e1594642439382020bfc65f8c55051612e2060c61f0b2a45e4105843d085e10fc1bd8389020233e417f832702aa2904580820b018206a21bdc10119f2082c1bd85cd27be157421e815514810dee8bc837b0726053c292437ba2f20dec08082ff247a0d0a1cec013205e3a32060c561147603021ccc38705d90ca6080834305fd082e194810105fe05440cf820b02020e642ca8eee87330c9c78f437984fe3442194c151084e352c080820b1de20ca21b4c5a524a61af2194c38702a2109c686815502a2109c194828b18c90ca60a892e286370404193825884170c9c0a8810105fe082c2138d2a859b0a2c6b4420b8416040478f85a52352003c964420b884e0b3418d810104160bfa18dc10105fe0e1469542cd859a0c6c0808385084e0bfc9118f1f0b2a040422782588637040417f842706360ca2196cb35166e1532194c15502020ca4196836904e22cac12c4369964e0962196c10115c60962194cb2d165209c4572431b82aa326a166c101059a05546498b4104b10b3608082ff084e0a741c381551c1220bc8d242599db202240a5815b19ed092612c824908de11dc54e425988f2120c2458a9684932aac2408a98832b158c5e941119efa12ea008c0110341027639b86c921c5004604e831d073a00440ca8885049220cc12c82cd109a0c6c0888ad505a2037c9f483771e6214143d8840b0a4622847c188cd269e15ec38688a920a611b4458431b826e066c0ce832f06762ea446642cd84b20924419902104ae0cbc088425982aa0272124c2df00220654442809d063a0e74124884d27b221e49ab8853119909260ca8885013a0c740088199033a0c6c736887906b603bc36682cc832b00440ca8833131a09244264195813a03d40ca884d07320554088825782fa038c2b884ad0a2249ac4378f3b02422d8436e8762832b0ccc1bc4111813a0c7400885ad032e166c0ce86bd116e100c0d4409d8b5a065c2cd819d013a09644428195109a263441980d10d7a04420cac09d110a0964062831f04ae21e456a86cd06d203bc4199375119a0b7c197819484af0c7c0cb8199033a0b4412b8dfd1b6a35bc6f586f31bee07244314259832e06740ed8328813b004412c832d246a1c149b6884d013a0bfc191852908c1027604e88a90aa61204493846186b221e2196c32d1199100e1678f6a8783027417f439d84a22312124c31f0a0e0b7c17c887906d203bc1b288cd26ea1c1c19a824887330cbc19883350732408441b439986d2432441343798f4a2b5218dc19b033a0c6c46643698daa06640ce836901de0b32196c70d24690ca60cb819d065232220d0c1a1112d09661af936c8023004445e41db996e1ba464840118022066c0cb80090ab608940ed814d12fe16b42d4859b0d7a2904374843d0552197424f864683b7156c00485ad0b36096428b850b0d7a0cb2008c19b032e22f400482250022358417f85a90b36156c04e864703b63b0a196c90b12fd076e0048197033a076a12cc5a90b36161c12c8588802322f40048197033608940ce8797065205340a380108653065c0ce826d84da1fda14ec155035100462ad85a9004600442cd815d18f231443288259886e28aa112c22513f60bfa0edc14d191106860ed81a106fa04040cd819904b2305c11e425983b606841c3810105fe066c0cb819d041734146af815504e225620d0c1db065209640ed88630332040417f81a1033a065c1058385053909660ed825906530de40cb819d02aa2b9a12cc87905ce4d42105c197033206740d082d31af620946a941db82020bfc2d4819b032e166c4fd86490e86040417f819b032e35aa04ac09505fd041e6f282fe81f7156c004818122b103ce009819b21f5027e6eb82051c4501ae5f28dbb03b6356a010c32905fd006e19c8d748027004c45f809f060603ca009c06b0ae6041c009801b013e0e7403b820b004216ac2d78599119e228c39b865b25f62ce42bf907a80d7041c009801b013e0e7403b80f300d6124445187c51ace2bdc2438c1c80d70964105839900d6143c38c88ab13b6494c43d80c5109d01ae196820b0a0e0b942bc87e10eca027c1ce806b113a03ec54d406b84b2027c0358745108d01ae1058573020e004c00d809f073a01dc0108399078201ac1d08bc30e8a06321e0c09f11460e7607983991f5d0cb612c809f00421d1442142598416008444c8507067645d47a7881f0e36194c6b38b3908d2028445d82588607156c897420b820e20d2094c3d51825027e46480210aed0096773818c804304040098021013e082c08082ff01e615b4009839d0b4e16ac25780250042006c2b081290e760cb49168713060605640a5839b87823832196c32d103a0cb409b80f31eaa0cb4193813702520e642b08107004a0e6c6179290865b158419381290732082c08082ff002616640a6838b249e06b4196439b81e615b437386d928390cb62b081371aee16ac2cc89fb061e1af43cb41299e860cb4193888f068e04a41c8432d8416158408082ff01e615b400980250042166400d922d065a0c0c0a581ad13f50cb640b80f2841704042d385990c9e21f4324412980260094010801b24e204a445f410781e615b492685ab004a099c083887d080603cc28e839b013a) (ReplayFast.packedGroup 6 0xa4c5ce49d380320db472c8cab052636624c8c991048100de01b80748e2f154438b49cf85660bb24e5c93f01be268a4e0ce671b3e09f470149af83ca30a24d5c0191343399c6cf8293195926367128cd092ef1464250493b9b4a39d41498cae920319046f7880c903f240440f8a00920312042418abe903f207c449909b0916296a449c5671125207e55f8a592136159a2ccc0091276037c4cf4567891611e453145058602233206fc97701be275c06f89770a0a0c742b38a1b10a60b744c245679342159c177836f01be25dc4c688fd24d61ae435d80111aca031c282831d0b321cdc40f8901059e282c2a9876a934325dc28285670666037c18e8a131ed625dc06f85050ace284c2a88f3f14364a2c47e8011059e207c4eb49778ace1f3c4c6897690330a2c40c49778ace0bbc1b780c70a0a09444989313078225dc91289208a0b159c4c68009125a1f3c28244af8d2a12ba4c7c2e901ce263a4c8c2b3047d240e85e82c88f9f05440d145678256037c4fe856726261c822b3ca4b063a264442982dd1325141606f800914290dde78085cf0c9d037e1b7831d05320cdc16882470042159c4d087cf135e037c9ec8f6b1356240a06fc7cf063a2684123802105a20cdc9f48f6b0a0a28fc19b80df1e62148c1bb87b11f0615ec517934f090228ca4d7c7cf048e008439049ab8a1e1b2400887371fd641cc35c8599044635fa4d0c2d101be0cdc79789a0935319a43fb49a1848e00844c8c0091489159e123802105a2002418e89910ace214c5224991848e008416880df066e3cbc525498f8a3a486474e481f8cd2207a4bfc0c3004d25d60a88d2a92e718a40fe44d583fa04f433944d389a61a0c26a495790661e3a4a9c5f70a511106759844090f3017c01347939f021e4c68a41ff83fe21e2497c1ff1b4109660ff8258909307fc510434583fe21220cac1ff03290bfe1a282fe923f454c17f410182020bfa15cc1ff0571244e0ff90688b9707fc2e5485990b20bfa486c1ff244d242e0ff890c920b07fc67c407b83fe01ea480ce8f05fd23fe95e82fe91ef3ea417f4835906a0bfa31ec63d05fd23d60ff8a1c8c8b191417f41f783ee0bfa46fcf5305fd237679082fe919f07fc673414983fe0522466c1ff199902460ff8090919307fc4d0481583fe2052406c80d05fd231e0ff937a86a307fc1a848c583fe4f4a461c1ff17a522fe0ff8ef8917b4cac17f48bba5620bfa45bc1ff150922c60ff9136915f07fc81d48ab83fe4b22454c1ff259d22960ff928e914707fc8fc48a1a22a0bfa440c88105fd22760ff90c4913307fc89c489183fe439a426c1ff1db1088611082fe8447088c17f421f843e0bfa10bc21705fd086e10d82fe843b087417f409981320bfa10ac21505fd07d60fa82fe83e707cc17f482383fe3bba0d6c1ff035918ee31d82fe8c87190c17f464f83fe193a0fec1ff03f9190632082fe8c9307fc324411f823e3dd238fc5cd0a511936190801e88e3184c771437d897619e21a3c35925ad047e08f8a77049a274208fc2eb0e7604040c383472492425c08f80e500220df41938e7f026e450c4268537006a19349648319044a47e4975839286fb00440c3924901ca038427a82eb023e00d42b2837d08e214dc105815c86fb0bac0c3811f249200d484b851d0ee2056c08085cb16450d1e175873b0202033c068889106fa0d1c1a68edd0202219c38f882319f24f7a411c10105fe089459f814702ae149476c88229123061c4488155112f0bac0214891830e0bac7df488592ea2214447d0c90e8d213604d884c911b033c06584ba910b25d41d980fb014a02a400885a690fb20cc37f487b824e080c1008b2e90f300f40a38f091f99218e46f806d120112e656784b88a031dfc280486182ae4bb242fce3b041e36323cec3891a550b2e36685b10595004e009879c8daf004c36b476780261d9a1aac01306a90d16009834490b7004c95b43cd80260f3217dc01305f5105e009841690b3004c4b945eb802617aa427c01312091cae009872a909b004c47a48478026465a03dc01300f51d5600987548cf3004c33c4673802619ca421c0131e1d20de0098fe8906b004c812463d802618f20fbc01303ed18fe009863e9067004c7ce482f80262d7a413c01321251b3e00986ce8cdb004c33646c380261b0a406c0131019209600990d2903f004c842481d80264d8240bc0131ef12046009902e901f004c81c480780264dba400c013274d1fde00993a48f8b004c7c7477180263ed23a2c01321d51c6e00991ba8e33004c7ad471380264e8a382c0131f791b7600990a88d63004c548465b80264072309c013252916c600988108b5f004c866413f802604fa2d6c01322f516ae0098fb08b4f004c7a445a18026203a2ccc013100115de0098fce8ae7004c7c8456580263ac22b1c0131d7115760098eba8a53004c2d840278026009a0f3cb011e01077e35881e703ba077c60041e783ce361a1ffc52907fe363a294c20d0422369a292c1011b01145e56b8fd689a336541088dac8973484434f44af80121d1a0f8c1f105fd0b4e46e82d305ba0b8447b446d87a6184a230c3231345109e2138461050e4f6a230cd11052632fa226c44d0ee2247a226cc5b18ba09bc62a4427889a319a205c5cd07590e4e28e86fe818303041bdc3271e3903068bc837b0712)) (q (ReplayFast.packedGroup 6 0x1eae4d68481134d1e2e27384e520111ce652b80a312b51cbe4de847d136514b62968a7a8e5309a44a34445888a1f921d5c94b07562852390c157117d0d460a98350816738fc62780b318191a7619193b08cdb127c9e846299272186c23b89828c370ce419b89408bab11ac2ea460f933e029c49b45d580fa0e0c21c45af801229ca2d5c7cf1409161637c861b0df5136e44f8dfa88ab23cc4cf42cf802220cc17487be84db05442d541af97a205445da40fd82f603f450c41a584da322207fca9501fe2ba41468b2681ff09dc13a8ae281b3156c00487390022069430785d50cda205c11280891e8608bc39785af20b222dc86886ed0132036411585690f9a0bb206cc7390c52183c00485d5044a19b428a8585059e08bc82c82310d9206bc06c84db08aa3b444e1893f137623b407f8992859f19b430780090baa08940448ff912e60f020d7c5150d921ce438082cf034a1adc4e489bb035e23b2336c8f90baa1ce43648a31261a05340d28a930e72002465b45d5834a17544a487091501175633881a50e72175431488f900221e2c2b7866d0e5218921cfc39f10c518a60d287fd0e72181c3078009044a150c117872e8c1f1a7439c85150f550e561ca89108a13294c18f8a2e872b0c7c483437f8c52187411241a58a121f041ca85090f821a7439c8515001214dc2a1854b0e1a161430781a50a6e23e41bf870d0fe21a7439047ab8f563b7a390c721144d1fc628487c1072a434454c43958d3a1ce4004872f12921fc41ca822f04492a6600487390d3a1f0428482ef0a6e150c2a585150b0a183ca0881a48c1f41ec3f88395044a22a433883c109450e7e5f8839e8a131a743e0860f0c12004439c8825108608bc28a8ea51dbe00242848224952b2d94597827b15d91a7639c80110d3a3dd43649411261d14267838dcb0f810b5602980268207036c28486c505aa3f4408142e785060a341734a9189660562461c04d118529ae2da85df07691a1e34186871731224625690831d660f02279c095004d0e3e1c7824d049e29aa1c7c99d04a2271a173cb2d16561532134c7f5017a1e5a0a7c14f071d082e1348c9083cf079c0aa814d007a0404455839a83cf079c78e83270c46082c8bc8101068a193c2e68c9102020b9c4484369841a2d12194c48113990866156920883cf45e408081e702a2082c1c58d6a83cf040410c91791b72052c0ad891d03ce0c5210cc20b043245e41c3898c843304048bc8db884170da41058329043248f454b432986520da48bc8a9086530ca486f8f1c865345e41b4820b0fea053419443698416040416b8369029a49921b4c5cd0202193c30f82d7068a1af422783690abe143c8bf907121ba13cc999420b8416052c0aa815b152a247418a85cd06d23c0483884f321b92a568bc8a1182aa25460a88426855f1bdc27e82af12a1110624b8440920b06f42fb475d8e861d723d1c101142205141cd475d8eba28445488101115e187c43d8b250f4607fc16b843d120a173452048f58f4623d2548c101142221ec592875d15222a5454bca4f07192a5608087f50f2e055c0ff86b323a52a461c58a11073604023d1c43f05ad0e6e1cd87a294231d741c3879d8e8603023aec1010f3a0892016c3d9142200b43ae4a8d88d20924754812e9517121455f8483136d2a263118648950b10dc16b4a75917201d2538c8b70a99296e27784eb0966296a537c3fd0dbe179a532c6b101f5007600e800f0c610e6e1cd820d040645e465d4a63887e450a4f0c5cd087a2782526c5b11fda009a511c6112551084e6918d4b042633424b4c093230a089235fc8a505b51a7639b86c90ab6145481a871b0e01117e82985470e6e199c34e845f12d21afa4a4c739210d11fe2a9847e9187073c85b42cba6a20b2a43ec01110f9096612c821a8993143c26443698b2a0da23b3c19b0ecd228601f894888f70ba423d40478c12011a1a3c0f1068d06560ca822290b316f4080484982022282423c6b3149912760cc8a22842b212410a43159186088a12ec35926da158c18a849d04ba14a23c6c19d0d5a14a2312c1530c490ed610283b48e57073c3c6471180221c42361c09910b11afe395884687871b64361404b80961d047ba9074809713140258169849a24fa025c24d06760c0c0b487410ab63f2c28a804b136105a612689c28097142406d804b0786028c35f816893f7166c0cb85a90c9e27ea46ac80f0cf1234e46a847311a5296e0328026949f05343fa4383a1620e0a526c30f18d529265248b3d04222cba524c20d041e2e02523cb57186202c45e24a43816a2eaa51ac20d179d28b6516820f04222f42516cbd7041a30224cbc99708fa2662512c5c50c9d0236046819b01e616c46ac4a23810a0174013413f827e0c6217cc31f05f111463668392860b1144313426f860a22da0a7c7970352053c1378a2304de1e5c0d4814f199d09be3cb81a9029e0a241378d02944709cc65e4a2196662da41378b6e943b3c448958f72943303bc4a847bf8df61efc37c4a0d8ae61cd2503ca9b090211bc5524a038e6e1b3a500cda919620a4c73e474d8e9a491463349ff8a3a3cea4fcc009031a109a1c7cd11071e33d24f9c0cf0b4e4a6440e486590ca409a22ac56d08a927a627e84b3097527863568a4093bf0ab4155823c93bb0a4c63049db85fa0db24ebcb3715e6) (ReplayFast.packedGroup 6 0x1ba406f80090e8e053c0d389750d16277c144414f81be1ba4063830102a2069c3a640df8012023c00d80c1031a0b84785831d029e0e6437080df0ff201f401d807523a206e45a887630ed22bf206fc87701bd053e7858021084e20240a780df09823c147c0431d85c23c2c00d8009011e063411187470022030418e86e90ba620242cc802107a2037c35c8d650d4211a442889a285c3006c004808f031a030429086e905c2342c2b38809110e0caa170c2e10acf276406f42e185ba0b8448845218436006c8d8808f01be006c004808f031a1d1c0608099043e1fe443186931255037e49f80df11c226743148520832b031c0aa815b02a216f4213844d060224e458089e10329148606480df0e2e16ba17ccd3b13ba331a14ec5071f4109b6066943682e3185c395412b89d612c44a940d392ca2962047c0d30ace023c53d801b011e2444095826d0bf904ae0048a73140a278c536408f8d0e159c047801b018205c44998a1b00122b0c17c812b149505c60b8829c84db00441af826c82e30024290812b02e1148618e8e6d0a42284c4f5812b13f9148618e8e6d0022143c290832f04d914863318f6908ee121c5058a0f15b6282214ec1310022002418e892d11fa0ce414e8f4b0f3e3dac3d88521120e24a47c1857b08ee120449286dd12411a1e00d82d301a70d94069462992220b844d140d381de034a215c42b06ed159e39b808f82a2023a225c0990739023e004874700223e1404d808e8347224c2b38abe81a7054474640739ebe128200dc1a301be112c06980730e6e1f3c06f897901be002418e89710036252a039c6291d2201ca314c009111d034e06f80d30897094444240d38a3a037c39b844b12de25e4256926b0abe21bc37486d90c52252c073898f01a61a1c16e893e8d0f037c00489710d0e40143b183f112da11dc5b84687a026091c1e0462981be00244b8831d05a20ce414e8f690f6225ac7c1934f27f6259a225c12b00e70ecc071902102fa15c428e8011018200240638223014a112c05480ad0b4e27fc09093a10dc21284343807313d116ae54d848102bd068e0048a73034625843148a7b0e66294c2d590ed02be29b4240934f14b91cce53d800914e6121c0af85aa8c5305440048a7303461b240aa89611e6e28143148a6d24d621bc3748a1d0e661132314c5512052289c386902b1ff6299a0d1c17d0346095c53683b302fa00245398a05219229ec36280ad0c5211dc533465b97f607645e742f98a0e0be2228c2e908a1172e32d812086f333d41bc8c5c842b0c0410a427f84fe172c703827b1965172e149827d191d09fe6d68c7704fe35ca291c67f1cc512f640c8d4887a3195406f82cda3ea24d214ec31d1e65057e493852302bd06a62b7857123fe0db451040c18dca1bcc0d480c1043e0a720e3c1c717fd0a260a8874c83531b949f6815501821bcc0d440c18dca0f441c383271476030410a815505120962060c3d101820e1c08086e527da0b32257c5c910150f460a886f307a20554372842687a3087c1e886f30dbe1bc437280c706020bf425e81610b960b321e8c4af0dca00241e8830100421d1c379860b10460b321e8c3d112b2276c0aa87cf07a21b9437980c7043e27e24acc6e512b21bcc00487470c0a1a3c1e8823d04824d944ad81550f9e27e24adc0c7043d2566063821a85130a245ba8b43050e2bd2144c95905120a4c575495995ca0a2c5964949802a005c50f81fc87a31bcc3728a110dbe1bc42b8800927da008451d8a190e8e449c27e861103561c740058ee707a10b360aa82cd1a0921e6071902c859b0b344ac40c1870e1a54060486585564782428c0df0cc62342385cf7d0ce621e43aa468788ae0fa4250425781a2095a314d021065e154427f8f9522d6289a20ac55109fe219448843ad8d5a3b3c1e0856113c21ef45248b3f044a05744a3830f117e493c20a8593075910563568ecf078215844f087bd167e1b643738a490dd205741128947012e026c1a380bf09fa096c00b86e5061e3d7c42f8fd9060e366c1e8841510a2112435093e1046208ac74b882908eb18a430744158d5a3b3c1e085610f7a278437283ff0dd2292459f822502ba251c1878f5f082a036423a8948882b15843568ecf13c20f043de809b02ba1b943748097044a2cfc4a483ff082a1cec423847514923d7a23ac4d30d0e3f6475e44158f7a2cfc11286ad1d9e1b6437286e90e8e1054497834704b61c349f1902b09663d7c115885f1c3220a4018856708ea3f7220ac56f0e1610544608820868f00440138f110d9a0d1a097cdc920ee04bc42f49499492089459f8947119205340d2830f02a604dc3fa86b70316061c45f8abf1262493c7a08245138d251e044884d116e05624a0c941041e08446c949419c8e08346d548a9a17222a249cc0c7060225d248dc56b245103a640780e891f3129447c48c39a96351466f88c3179523e61248d3c91e723cc6ce82791ae123ce14782751c0106260cb819b0449047e47989a30312156c761824f023d23ce0c4855b1d86094408f485f90be08441068da290b7216c961802686ab49ac43783551641023e0ad8099011e031a44fc15d22fe1592431c95d00e920be39b907a902f0e0c02587fd92f64254034891a8837216c20d47f1826220ba3f2c36125cd1f3601f89128f83054c7808f090cc1))) (q (q (ReplayFast.packedGroup 6 0x52c36f86f1167e08945248151003602240a38157029a27cc948415180361814305808900f64fb43fa803d002209a401386110f2e252418688c1236210b49fa414b80364fb40a58f290da21b34394414b80364fb43fa803d04d2052c68a80d68297006c9f687f5007a006c13487f50e52246406b40c78a2245fc3b8409f802e098a01dc50f01ad00864d7865a8037006c0a881a68037055401d821f0036054466881510296006c67980c700760e240a882230042027c00d8bcb1be24cf45498299055a337c6a585c1238e1ddc774883b240d031e01080c70036087c144403b818e00860aa801b004205446344021856200843de803b05622084062813700360a5420593df123a0c545b686ab1e110ac60a880c500360a548bc898c80770314010801b0abe00ec2668eb302a2263201dc0c502a2004415882fd0b5a0c9c01088c524a6157c256803b026e006c14a891b08550a560a8829500410ac600d80210f7a148a14ac01b02960a520d3c1010296006c14a91790561027e0aa801b013e069c144c1511a25027e0d3814b0036087c8bc809f05aa087c8bc87bd05120a2c00d815519690b5610f91790f7a0a24145814b003608140aa8c868513052c00d8de9040a3a020d3c1a7051204041c282b18296006c1a1428982a2006c01d838d07a22c7458f803505120ac43778a74851300ec176427f806a021416a42598cfa3c5a0bcc231045e05e210dca391cf619ec73c414b8436052c12c8289018d09660aa87bd0296054412c80c684df10a4182414b86f6052a12cc3010731052e00d808904de0c9c0aa81510296213478f85950b4a355c411850504b22db43dc42599e3e1654411815504fe083c6498b4104b10a260d3830102aa0a22297c18d1185148e0a88df08a4313c42f785a089cf166c2d4864703111306273909c897b10cc02088aa894f02240a281591ebe18b2105cf43023d002610585bd0e8211247a18009097a022401e84a70b2e167c25885a5068a01ec4978f2d098213443fa8845023e0bb2268c6ad0a5d13063a084490ad61a7c312906c894f082c25e8041006a19b42de80d91e8600242538a2d023e205a25ac6cd2641129e10584a7096a1d0422485150c464f7c260864e8417129c25a85bd08920024112834527be082a253c741094e13441df93fd0551134622484a7068a16f43a0851509a2082c9ef8557235e4672105c52104160534836420b8e8214540048c910fea099c9dd820b05561a5c8c390348a43112400e44d18892129c1a287410a2a188c32785cd098346e43668009114212f2253c5bd0012089425e803d0082129a25ec4491155129e2de8f43239a00241128449121628b4336811f11e111e604a8613113d11362e68a88884f41844bc415b92a21fd201dc3d10036056c49180e705d23fbc366838d0a3a263c43783f700762514952890282b70e341e88a9300423c4400792c5060244ac00e815102b6278469543d1834e0f421edc36d26390f460aa81510733006c6f842c5858a179a1c6c1a7071305540a8801b13190d860eb81c317c104a60948c111ca20f6472a41298252303c1ed8e5282530f5c0944341833627ea0a4c0350112242c2b0801b0292057409b8f1d0d7d0c2e4268a708293006c1c4830b16320b6c451801b07120c2c01a814712160d047ff8149201d0d06485821500360d042b08089045e0c24426842906c22792184c30914e10c2e485842f1e3a0c2c8bc81d383a6218457c820d16150e2601a8089028e242c2b0819b042a006c1c68077004e3ffc25980bb017a0e2445483991e3a125c77981d30e1e1d1c3b7863e87333ffc2b0821500360b6c220849b0e8d0e3602980570486429c10a801b05b61a2c46443899db621321c3c69b094d0de6042805a8407080c641434d8d0a1a0c71c431d9c8219fc72341498ca210cc0a4431b9bc208441018de6842b006c080831b042a0c7442c82da842b0c6c080801b069a226410a82da869b006c1a6823b22f244821a6c101118e0b6a1a0cb1704222c2a18ecf1d14c6079a18dc10100360e6a11dd179011d04be34a868b222218fa047c08f0476054c0a6812f13c2079a097c23b029a023c00d83ad025d00c601891d508f22afa053c06911b2029c469412f8202006c524823b02a6051459f875d128e0c3c45f818b011e242c080801b0dca1d0c373812e8477006c080808f0eba0b6c00d8215a47a3d62047c75d042a0404047809103ce158400d80bd02ba0e2c3fa42158202023c048823b03ce158410a801b25220e2c527423b811e079c11d8c2e85c33c741878f08847710f40f34215811e08540f3810100361d7491e8f1d061e08ec784818703a508ee00d884b27b9085608087a30123152c29f85450a720c3404840c181824bc2047c01b02020d04047419f8e1a22da0cac29105263642060c20f09a1023e00d8225011e0c1c54b408f80360894044810114922cfc426892f116e1694132834d02b20e3200dc15500360e1c3ce801b070e0e24080808f084e113469592230d5a46a4259831a811f1ef40478215033e03020a7c6b9286d037e06f86830cf6397a06fc5231cb9030625e8d2e811f0de40478c6704e2340a047c2730516316a00dc155034e023c4e5801b02a2037c06088090ff21ba41cc94110a9e1d34156823b04860c048d340df81be06540aa801b0732) (ReplayFast.packedGroup 6 0x429c01741dd803600bc104801b005e00fc32981dd0c6a370c0e78e41064e218a0eec02f03ba09ee2de821683bb006c13d8e11023a00bc01f91d103ba194c5c08b83058239040e78dc300ae264498142c1803609ec708802f007e2e045c1889a84f7006c017803f03ba194c5c08b8303c607840e58e411812370c193863524164a94120851b01ce0fac16084fc83bb006c01781dd0413302400d81e51b9639020eec01b005e02140cb827f03ba00cc72041dd803600e496d80e100a601e428d8b811706078c0e78e111b8608cc08b930322b605041e28f128067372c017c01b1b2200bc104803303ae3024029801b17022e0c3ec8e41039207741a18dc28067006c5c18b81005e08241128085060200cc604818904fe09ec029822d1c520cec6e185e11b220f043c18e330b86063c3bb877d0efe1f5c5438e11022e0bac1e983fd23ca390213dc035029a242c0a2894706a20c3c7be92891e261234175403380360cec6e18301005e08941048d9117022e0c019814d194a09ec6fc837b070e02b41b78946870f006c1128b8117064764229838582b20c3c4a3437b815625241b7c30f094d0cee00d802f04520892019c01b041236449b88f0d00650bf623487ac853f10cc02089128413006c017820918120bf400d829f0a9d0bf600d802f04123024708801b1b2228dc1438011194a02f413f42098036065605b8e3a81f302c4626402f8036313401780b1181101de00d80f9194a053468e403380361e6c0c78e410a7638ca017c01b1b22194c19d802f0092015c6e181c323b61e043bc803300ee063c7198d1d08660fc4590819480ef006c01a822501122e045c18631086a10a41218e4b061205140a440338036364401780571b86070c02491db0f021de419d80330cea00d4112808900e21ed471985c3031e18c421a84491d46392c1c393cd1c8100be00d833b006600d41128c4d1b22194c17e8e410d3e1774104802f00ed082600d81d90b760f4c24d83f123ca242c1048e32805f006c0c480350aca36440ec82250112009c2d38ca5251200bc1b78f9700120eb4318436f80362e045c187770efe47746e1828706870a5c708433b80360cec626403380363134019833b816a38ea019c01b006a31346c8833b1b86013c0e191db0f021de4019818f1c660fc43da807c8067006c6c88dc30386313402791db0f021edc11280890312194c5c08b830c62232425e841f0ac210a471982430066170c18483970aca0f4c7a1888a8677006c01a8225011206245c08b8300ae4a94803802707f60fa40709303066f1b3427e4327a7da085a0cace490036065418ac14d19490c362e3878c8603006c68e42fd80361a6c72542eb80a64eca16dc01b0a4a0e420ffc01b164a21ec0ff42b1803635aa14ac01b052a226415882d7115e2c9443d842f0c3e218215cc01b096221ec0cd86230a510a5600d829511320ac46b54295803622641588b2510f60b6c14a82b885b7187c31088608573006c44c82b110f62c942e6864f085e218435580110a510a5634c85a305720f0c04b82948563006c0cd86230b9a11343278437085e10fc1588695087a1124044892f1132051c0a68713042a1ba41e186e7052a1c14278923123f6100426d42958b3e0a5416ac61327bd0ac61588665207d0ac600d814d0112226403d81d2852b06f4097412b89da04aa144c68d10aa1282138c15902a109ae42e87ab090e26da111c01b0e8e35aa10fc18d02a107f600d88d682ab006c68d4151803636e20a5c7430e6e1e543a087370eae1d0c39b8019029625e452587a51435052e0a589550f3e252a0a5c7430e6e05540a8814a82ab13fc2a88f3f231e27f20a8c01b06da00640a8885305be0b4447e89fd01a21e9c1388ca082a30db400c831f13fa0b449ea8873072a09dc93580d10dd2325a0a5ca13201628fa081c01b1f4d029e00d87968137006c109407387160852004c01b00e6089459f8a49020600243538743003601cc1128b3f1492040c00486a10cd61a9c3a08737011225cc332885f034e05346488847061a006c112822f1b3602244b9822b06fe08c45248b3f0312054c31288bf0136176426a825d031a045c2b4847480130224302860b0012029c03d91b1028e1c82081c01b02a21fd2060ca73090e294a053c6110c16002437b84cb00821322039c01b0206089459f8a49097a176405391b10a2a146428e80730d3e1bd43fa8269222501ce04489730cca04dc335807b00e5029e00d8151003632440818155003a4eec3a18225167e12f42ec81890fea02240608a03108e366c4858a2d0c6229240fe80a71f5e052a0fec45117c628a42b4893f24760cdc19d8986834f006c16d4155803632441128a49167e062424889a9108e052e25382da8207002429d91b081830aac183826b0b4a07f2004c01b27da08945248b3f001202ce4a382da80134fb40aa86050c16052c37186f70de6184400d8c910182002400d822514922cfc4858a2d014e248c1758fd7064a11846cb820f1c95029e122858d11d9002600d8009044a0c1c0c48a03061a022403d8a49167e158404d8f5f106e3f642f3825d02ba217c3518261045628b4118876701660bb447887fd06de007c25580a705220eac4d889c3127e040c47640b380360bac40d84610165055600d93ed02a3053416d414b803600449f687f504d2)) (q (ReplayFast.packedGroup 6 0x113600d8dc48883006c597442f8036365a215c01b1ac5100e00d8d8a87fb006c6c443eb803633021eec01b1af1089600d822487a3006c62f43c380362d6a1d6c01b16f90eae00d8b7a8747006c5c6439d803632a21cdc01b1be90e6600d8ca2872f006c585439580362b421c8c01b16190e3600d8ad28717006c5bb4389803638e21c3c01b180d0dee00d8d2086e7006c6df436f803636321b4c01b19ad0d5e00d8bde86a7006c63e434f80362efa1a1c01b1c1d0cee00d8d068643006c56f431d8036312a18dc01b18790c6600d83188623006c18843178036376a18ac01b19c90c3e00d8db28603006c6ee42fd80362faa17dc01b17590a8600d8c2a8517006c5f94273803638fa11dc01b1c29084e00d8c0c8407006c69141878036313a0bfc01b1c59007e00d8101003e061c42c817f1b2e35ac78e81ad841e00b20c3c321148905fe0398101011e0bf4059401f803e05fc0c389070036225a0c3c17f02020c8418e417f8036007c0bf8101030e1934483417f842a061c0bf88db120e0c043a18e9f1261007e0d6801f042a04041ee81e70b7a0c5200fc01b003e06b4101801b03ce04041ee8f1d0735080e0808321035a036c42c821304060a82109c01b04260402101c1010642154c2408752835b004411d8317035a05fc01f82fa835b006c0808955064200b41418073007e09cc0d688b10b2e233c18d92f3061e0a2c101431d80360854691431784760c5608080b3803608945248b3f016508ee00d80f50022079c2b0823b12aa15c40bf834f0262100c1ab831522f22d5447d8f0925be448211dc01b02020c8400f810100e608ec8bc82fc862b006c0f385610ae205fc0988b551e01080e00d8203005a0814640430f803608146e843018e7624ca101c211040509ce00d803f035a1654458892f063608146e882731b990bf600d81a5052a1e5a09ec01b027a0d7c18b42cd8caa265416642eb8036346216cc01b086e0892160d2f3057f006c890429b80360e6a141c01b003d06ce00d81b3129e32820d9c1b318e609dc6b841b3851a32320d1c01b05660af40d24195879e13f403085f682bb006c0ae8d7d050636320aec01b051a258a000c5df0ef61d2c0008f968123006c6b58f1d0346057475392390122079c4af88ab064a010401e81b30b9a4b346488307061e06543468243121e059c0ac8165841205944ce420980363f820eec4c505b1065600d8d6b115601040ca8405132e09ac025872e8367006c6b586230122193a0d1c01b1ad6188c0488a24832b006c3068e3e82bb006c6b582290122242c8c5801b012235ac4858229041a2f6c0588c3e8123006c3218d6b2472059c0ae809105c1059e00d83691711057600d889d1f4e0a5465b411b8fa6273207cc5112769020e00d81cf0386363a027c01b0cea00b4334822527c2020c3a8801b0e2a090c3928d971b8e070c027409d80360572041c01b044a089c04e404f803639346278dc7009e238a03bc5a7251100ce33486a2805b020c00d8077005a391c725869300662322041c01b005a391c03b8d1d0106392c349803317020f040a28153010e1d1a041c2fd00ef006c0198e3b016a02dc6268c0900ee047c2a74077803638ec01980770496094424584830782296203bc01b005a391c71d80b5189a02dc6048d1d0472014c03b87bb0462089203bc01b1c2238ec68e8e4b016a3134019802d1c8e2e045c18e2906e601dc3478e4103c619ac26d823707a6370c14d85df036618043c24077834611740ac87230e8d00ce00d802d1c8e040412580330462089401f87cd010a1584180817f00ee38ec05b8c091e2611742204077803600b47238459010a0bac0bf8e4b1e261a4c0398c09126201dc7084033803604041258245005a391c62680b51c76392c34989d0805f50bc3cd402d803600cc0168e3b005e194c05a80b7048e00fc6268c091a3a02143e6805311460824350881f20060604484905a8067006c0168e3b006602d46264033803600bc0168e3b007e07743298083181200cc35092db0782400c545408380360654016c01b01063024180802d1b864dc43c087b7005e0c5400d803f03563c2c7838e411c661f8c724402d805e16f400d802f007e4b1472480f9060200b40ee814d07824a846528f0b133a12dc71940f98036020c60480b1189a0c041198e29005e00fc02e8085005a11a40cb8b811706091c1b98e110f5a03e40c6881102ce1b0a07cc10b02364c0c15686c2805b006c68e801b05d604040418c0903ba00bc0bf8e4b00e6384407c82bf010a0a7c3e680771c66107c498869b09223904057804900590afe125810081f3006c04180f91811020e00d802f0072020c08088a31c820afc62682eb0c6a370c725807305823842175c01b030e085472542bf8ca600bc104808280a316e40284209820200e40cb80850f9a49e484d8f1306a605fc1ce408380360afc6e1808300a608246ef8619005e00e40ee865307461f641e983f11c820c7471985b900a21cac20f87cc857f006c01781970412020c13f8053007207745c08b830c6a4a9414b851b01c20fa4708930309fa08cc15f8e290622373c1b989888107006c1048ddf005e00e40ee8c4d01064e246e192a511ca0f4c1f88e411c6616e48f287ed1dd2429c8f44209805e082410b42c1803600bc27087850fae16dc4588e488413) (q (ReplayFast.packedGroup 6 0x2641e0907123620e7405382c7003205fc479879304c6274c35a8acd0235029e00f85d5031a0822048ca511a523f9c768809080e3007c35186a70c6a08bc11881f303e20044305822b0cbe35b401986ed061a0b0c2e0801901320e7201bc01f002200dc03886a70d4618443058635147a197c6b281f1045e20cc2588035078241c42f3807d122e21bc1638263035219543768b6a80e3007c05380370cea0b2428e807124d634547f29209081a1a7c37d865f0cd6044c08b82cf078216cc250898107a617649e38203088e0a446328c5918c605c462b44479a9233c466e81711a85103628e80110c22182c31a8a3d03ea07c433788330a520f043ec810d0962128402c942480e30b2405380370c5a07c401a83c100e2184430586db0942113c2b685e680e3007c4438089014e00cc008869f1fde1034335822f15260ecc250801900e2169c0d942c9814e00dc008807d0c2214641f8869f1f8e06fc2ff84150c5a08c48038035002e0b2220ac01f0b090b2600f8011110e18b40f8822f1dc20e740d2921f0acd06fe09c91b10d7635fa053c01f023e156c3e89034806f18ec008883505921a5c01b87010a1e029a01bc01f05921a3434b8641002220d43218415101a10bc9ef86ef0abe1ebc520886f006e06fc176442f803e3f943c587be882b007c164868d0d2e190431d8011106a04e420a8831021a0b3c10e8035012a102c4ae8382882b1a5c09c8641127a004441a807d0a3210bc37c42c98c82004441a841505921a246b28fef127a111c44486f8888f04e4217c40b0bfe16da053c6fb0816221c05342c98c76004441a86a50c22181451e880d085e0ba468a80e7061a134497b82c8885f184403e4415882a1a94308920b043a49e411f4415803e190431d8011106a1a246b287bf0272102c44380a705da044c08b8566814f004442780a703490e760988672870715944bf42e18456089216dc3c10941024600f801906da0242085cdb1085e0a4463d40c181824d32048c01f209d00ce00f82e100664c4c176403385c200cc39b86c90022024440086f90f8a199c305868905b62092048cefd05c2004401987370d9215bc37686690e62490c303869f0d4a2a4c29b854b0e1246e49ef809110de155c06890ab06ee042c36142e1802200cc84486690e890b6e3888307044a16f431a42d3826e1542069c01f01a6120424740c9803e0b4c176823a806700cc064838301b21cdc28e86c91efe0b6a064c41505c2146428e850f01b203243298a9f151e24b455b84471559032617080330a321474287873701b21cc49a68a9f151e24b455b83a10192132ca06839c882b007c17080330a3a139439b80d920a6199c2a3870d105e119c2bf934d04050b8653480330a321474287873701b24f8438682e105b60e0e19183c085b7007c16d42e1803e030416dc18d0405030618f8a3f003e142418f809b146500ce39b8f3d0065013e00f8a728067007c06c850f0a3a146401993b10e6e013c5398a6d018210541398203140a1a34968818c8513007c529404f803e146428e8737009e429c1c1821280671cdc14482db0c8600ca16dc01f00220a2422f851901b211ac16d428980221c6c28c84e50e6e1b2406c82e10c82190c97e868d0c761b3c2b985eb0a8e08cc14442e18e6e453216dc01f0a32143c84c873704e639a428482950742297214ac01f14d90856258859f0a2e15a20f3c0110a3a172a0c5c01f05d9059e07380e104cd04062b786070e5a3c042bb40a79062404204dc7c7052240c2048c6c90ade0654421408f852a029a039c0910359007e42c801f011e08540398732803f026c42c801e81372164080809b02ce188c16d416790b20ac4080401f8316007c09b81010562059c2d1814d035a079c17085b6835b1cec0d6842e8e7708446d74733829a069200dc01b10d1074e00d81d28e5f006c436434d80360d32268c01b09a10d0600d834089cf006c2734479803611e2394c01b1151062600d818881ff006c07f472180361ca2134c01b04d11c5e00d8a488e0b006c4a0437f80360dfa1aac01b06a91b8e00d8ef28dbb006c3f2425d8036097236bc01b12d11afe00d8a2c827f006c09f4687803621ea1b3c01b06cd19f600d885e8c8b006c32243ff80360ffa009c01b0025076e00d81da8cef006c36b41838036060a337c01b10cd19b600d88fa8cc7006c48f465b803622821efc01b07bd104e00d84128cab006c33b45e38036178a15dc01b057506d600d81b48c9b006c7bb4541803615020fbc01b03ed18fe00d8eda8c6b006c46f462d80362372301c01b0c0518a600d911e8c4b006c459460d803626e2300c01b18a5010e00d8042840f006c10342f780360bda2fec01b0e7d17be00d8b548bc3006c45e45c7803624522e0c01b1c2d16e600d8c908b6f006c65b41a5803606922d7c01b10e916b600d8b248b47006c91c45a180362bba2ccc01b1091163600d8b3e8af7006c8c34567803645022aec01b0cdd155e00d8f568aa3006c2ae452580363552291c01b1661144600d8b4c8a0b006c5a544ff80362dfa276c01b1b81138600d8d8e89b7006c71344d5803638aa266c01b188d132e00d8e368993006c60144b780363762255c01b1a2d124600d8e30891b006c6de448380362de223ac01b1c69118600d8e3c88bb006c60544598036390a229c01b1a3d) (ReplayFast.packedGroup 6 0x1a5c05340c181060764292408f8b721ba40d2408d8d661aac2dc404783460af4159808e801f025400885a7008e003c038c1db0349003e01d8071029e1b1c25885970a3a02541e0800d0e8219d43568263017e003c3a4808d03ce19b403385310a6a245c162884107a60304067864d140d033e1c4836f0c960dca060c03b078200343a0814b07660284060831f269a28cc51f84811799030600f80d3105a268a046c03b00e200340be814a80e31144096825f1dc1011e04a80110b4e147401d83c1001a00cc33a8047044a02640fa8c6b0aca009c259807701c2099479b82e908a20b2c0a98945045e0f4c51186d70cc2168417384ff0a46192c2884047802214743458835008e203413281670bee0ba422883c71289011e00885a7025a076c008872105aa069201dc01f078200343a0801103e2089404c80950d321a54345883500761ba437a85af05da49ac74883bf008e01c42d3802703b612cc05f808d0bea3c8c20089d700f22b5c135408d80e208fc2fb83cb23b101c61e78904808f007c00681f1044a00ec374868b0b5e0bb493583bf0dea18ec00888350c821a5434c8095013204dc1e0874105a620342b193dd04c2009c20d871912ba1b5c10a826b008e05344eb8660808f079c0ab8a82807707c4112863b002220d4006868b0c821a5434c809501320f043a08047072609a40ad803b10f9011e112813700221b9c22780470b3e4f7c2af8071068e02fc05e84c70ede4e2c15185a102360572038c137034a0c64309853d0329011e3c68550808b16ec5f787ed0fde3ba43bc91e900063e5a01bc2ad1d6a0702012c16f0479003600685bd00e6003600f8011006e011432188350c76190403880250a32213c88686f9089e00341768047011a16dc3818407192a13c440681390d5644d420e8860811b1ab43c682ad09ad011e0228011004a20d403885191e0e1be2006c011008a20d403880250a321be401b910d0c76213c3208643006619d47f7808d17c603047858bed2366011c203800b001a03a403192aa8183146437c844f0b6e1e3481185db0ede2e8c5a387b315b1023628c86f90022045406580cf012a3bda012c071008a190431d8011106a190c01b8033011a0094332866b0d1a35943c68a550272030428e8fef01d208541358da504e609d470240e9803e1e340088bed23664dac005800d05a62f8c56783da8183190c00886411aca1aac31d86650f1a1a34335844f1e0e004400f821d012a0b4c2ea862701820e8c43085b6804b01143208011011a113c038863b106a190c01b86a501d2167c09c86ab0d5a03cc081821d23ce0b4c012906d06061982012c10b004a1282085c01f05da03240ef810a804b007c01282030ff2042e060809e82073c1c04640f38d5a1aac783801f23963fbc28e811f0b3e16dc31494011fae08740ab8147047e116c25040e9808a1904008808d00e220d440686bd0a1e1c04154801f0a1e157c008925310de0bb40dd85f7079e053423c408d80e201143208011106a02346b2842f1019023600f8033002200dc022883500e21be415b87bf0a3a1bec320884501d245e4500810302160aac0ec89a113aa027c1b8808c81d344d480692f902061acc04c8502811b0cd41cf821280e3007c022868900e21bb404682ed22f2040c10e89de814f132c10983d704e5027e00f89a2811b01c437686f7008a1a5c0088605101a1a24308863b0c8600dc019917902061acc17484b114aa004404688f704c2026404a80270836039420e809f10c22b845d0409f824224ec085866116a609aa046c01f020629541318793002e2f8c49d810b038200641b6836104d501c630880450d2e190c52a80370c4a372c6f6826a808b011431681f503e201c430286ed061a02340088037008a18b40f881f300e207d4302860b0a52027c37686d10dd6134404c814d02ae035c2c480e9014d027e31680110dda1bac193809909a2053440e408d835629fc007818280e3007c022862d03e607c40fa8071006e0044019869f0cd608c4117822b011a03cc0df809f07660b1c00c8a930782085c25081b322ca49fc2d340f38022174c2198d7f02724b5204fc01f006e01c4022862d03ea07c40f9869f0cd608c4117822b011a0b6c8b28ed10a5d023601992df0c5a00442b5906d0132296c2534045803e0114046811f0a2a1052046c0450d3e19ac03880370066007c0468fc91b0a004404f81f103e608c4117822b00ca0f042508519080e10547858d150b4e26aa04fc2251e164d6426f408d8df6082411c9021078225dc20a404580e20044308860b0c0a1a4431a81f503e207cc41985290962011404f808d015a0b6a046c01f0c6a07cc008860b03ea20cc3028529096200cc038869103e2011404f8229045a184416d856d0156115c6e5809901e602341348019055e270204fc56b0a2a43fc181805a808b007c25886050c2200cc04f856b023e145487f8303008a1bf417680910ee6090c15a8883001640340d585b8813f007c01981a904120b0c68a801906da05fc12188eb0972027c47942c3803e0824176818d0122372c15f4209803e0ecc098901905d906a652880a7026240646e5866e814f007c0c680428123007c432936880e300dc00880330d4e35b435186110c16197c335883300e2007c31a822f046207cc0f8822b14aa004404886f71b96))))) (q (q (q (ReplayFast.packedGroup 6 0x54c0a282870416401c1e4822326320b9e1db8f02850f45e402e80830402004c0a2824907560e241b783730f821f240a5867f0e461182100c56b0ada00c41d6418187a601748bc86750302148c27f87c90a21060605980350026054c0a6814522f20604200923f09ee13ac1e387c114ea3c04046811700221c7c0ad41818d1602cc01a81e90026054c0a2843d076e285c2e783e51e0206020c8c78714e9060643181090022255a059c05d03d2004c0a98145014e02cc0c081b5003610247a3843d076e173c27883c923b23c040b792c70c8d060634c91ab030102ce05980128303054c0a284370d32160c83b904d077d02ce28c80a6812f004c0538153028a3c040cc80970792101c27e85cf1065025e7918013014e054c0a28f010332053498180970166060480c83651dce02140c884370d3212920c8c01b098210f402083bf0b9e1c2c3c692cc8167063494f858323b206d204bc199029a049415686030d8501760cc81e90026017401a8057254a401c08c8109012e1a641f482692356034c36184b31d9a4c0a04bc1e900ba004c474814d22f2025c1a1836f050e0e6204bc01303d2017402b9007021205f408c8035254a054c0a6814522f202d40c880b3087a0f0404b852b040202bc18d40b380ae401c1058035254a45e40598401078a018c12491d90d16068c12040b3876e02ca0c8d1eb064102ce1f285cf142e0664780895680bb06640098153029a0514053819108d202dc0da801b072a0e34042805d087a010405941918026029c0a9814d028a45e40a48199036a081c00d83ad0756021402e8099078202ce41c83bf0b9e3c0401384f9078e02cc966414982a6051421b8699235605241df83ed2099052621b86990b062aea053c0e90552029c00d84371169004e8bc83eb0026104c183834f0bc600ac21b869904d2087418a814902aa16ec7cb87770efa1dfc3ea87d703220da411b84530cfe47941dd8e988293004c1a785e30d3209a404c8437060e104c8bc83eb1e6a12ac0a483d307f20f9c1d28391072e1b9436f864d002201fc27e80bb01a5052634c82e71f19004e1c88397006a004c0a482a1016a29bc17541498d2a00d417692da802745e41f58155026a05241e980130332066c0fd8369062a09443e44149868e03a403e8115041610dc4f64013868e12ac8bc83eb02aa16ec09a83d300260f041d2818f0efa1f5c8f284530c3a1a2c0a493950c9905263458391072e051c0ab8149010e4b840a5925b1d79052617590651515004e01a826905361a64044895f0292004c0658718868f055401a917907d610f41548a1712be0f4c1f8831505d61cbc3e480b506d20a840cc835525b50d160a68093011f0e14047431989d216c47f84307a2f20f7c379830703c207540d743078516075c1ee42f98d7e0ffc1ec840281833ffc328931a8107020c06084ec85db171493c851b23d6155400880e104fd0b9e21b92e085b7029c096413587d607640aa411585d612ac1ea8154814f029c08a400f826a003c04e4135826a00fc09b88a485ab117423a83d908b10b3e1ab848d07b213b2166c14b1cb5006e202801b01d10b2e0a5828285931ba4a1b42c781de19da152c3c501d109de1e08f0281bb144c074401581ba1f743f087990eca0a9413b87a080170664005801500ba19ca111c5130801007e00f8222843f007c10f42c5803e2192161c01f0a590ade00f923a856b007c1c742af803e1ce2149c01f08a90a2600f860e84d7007c4e74269803e232200cc01f0031099600f836284c7007c1664261803e15fa12fc01f128508e600f91fc842b007c8ff4209803e267a0fdc01f10ad063600f818c83f3007c50241e7803e297a0efc01f1331076e00f8a6083a7007c4cd41bf803e29da0d4c01f14b9065600f89368307007c4ce417f803e26920b9c01f1221059e00f88e082cb007c4c4414b803e1d1a09ec01f14f504ee00f89608273007c1b640fd803e289a059c78d0185002621e8eb3001204dc05940f3887a062203dc51924b1002675980f3087a10cc00485d300121aac0c48225011201ec6b286050d4103ce21e80f311221c5a079c43d085a10ec2a68eb30b19038e57d8391051e2c6a052c55f08f102462af815722f2159c205809106f60fac14983d081230244667829118a90246147828d18cd003e2b0855f053602941a2917901224f7c15f860d001e3c72052c29b278e069a048c29b0ac2157c29c85370a6a0d148bc93df057e074c78e830701fa007c78e82bf060e022430686230c9e17142e7834505ae18c44af865b0ff24d0c048868b02c9003e14d81f903f6003c2b0855f0ab614dc29a85330a62029416b91790c9e102c00686990b8a1bd437081d305f2257c02d88410ff209aa052c7cd034d003e2b08537001e499c1af8645027a203c2ae803f068a069a007c01f20c6003c34e80e30dd2080a007c0a5003e418c2b0855b0a72004428e901f02e6432407980ad001e1294124851e81c70a6c4668815057d0296831801f05da010a007c61100220ecc07190211f2a418c05282330152169c00787750e3a0442096c40501d1048605f80bb011d047e36c86e11066175c134411b8ab2305208ac3670d32006a085c0950207022414d40f3803e21e41b68ec1027602a42d3927717c503a6144824d1361034e04c84f2819f1d0400640a78d2a) (ReplayFast.packedGroup 6 0x30c05584a50946144c366807e818746ac2d48a850c3e18840ac80990aca025a047c5a9044a2a1404c8095235610dc310837f0186023a00ec5a9044a2a1404c80950b2a007421b85a50b3a105c310837f0966034c3f8885b094a082c4e881b9047a0cbc128816502ce074c0ca82a702fd007600e8047849e09340df401d844a16742ca85a90c3e18841bf863b057216b40ac9063003a089411f8047048100761128437121a007434b808503ba09fc10f82e90041030e2d4861f0c4206e424e8565096602ce0ac809781221532047c2ff013208fc120846303720af410583830d86015603a8054804300840f18c2903aa2f52045cd370cf634e2041c81102f101ce094812c80df0cc419e81948007000c016404d8a1e3c54309402f869e07940aa40298416035a003c08b04dd00160038029077e12b4154843d00820b5c1a0802f000a20e434a93ed00e500160038029087a0012017c5cf107e13c41e4856506ed00a6014801b000e1714017800700de001c1ca838d009a0d3a037c0b70bc60eb41d5804d828a23d2017c0070d2a09cc05b82128053001c21b8005150a001a002c6990009001e037802d0052013401780b103fa0a7c003406f809a00bc25e8007a7da001a026c02f005a1afc11284bd0496091410780b1000e069c18d82310e0a18541148525009a429438a81ad0d36160c0a5402f80de00bc05b86be80df19f4017ceb327da006a014c20505f9001e1258247037e091c00d8007005213242248303093e131448680e923b2104c17d8639055e097c1d080a303b500a612282470036001c1ca838d0426000434c8199005a1afc102803f05fa22ac0448229044e104c1ce814506a2067c1444007848a006c058828300021a64016820f040a00a400387cd04520892003c49b0452001c0744029899a0c740fe831b07b24f1c24d80e8800b084c03980b10f9a061a001c67b0d061162000c0830d32000c1128005029a00041e084290b1a1c5c04740018106000c34c8005044a00b4000858d0e2e12f41a287eb01d2083c17c400181061a4c34c8003000a160c016867500520d5c1c381af08ba177c30a80010c9620140f74029805a00a4276845909c24dc478687e8805300a4226852505761eca014c8a7005900160d383eb06d20d3c01781548007020c00184490b06127c0748eed0051000e0418003000a10cc24d80e900530d3c0aa83d90955001604180030d3200b43498675278e02cc1e980c306d2229c0aa400381061a4c0018433093603a42148435007e1a640c4800500520e541c682fd042e02240a68247070a0514394830904860444144402984f6001e18083d9096d00160418433093603a4167869305aa0aec20f8699005a19d40f483b5012e229c2df84908007020c34c802d0d2619d49e380b307a6030c001844d09da0c3c30a82bb0bca16d40c98205029a1fb43f987d706a63ba43ea875b0f22481c910865704a6001c0028707066a164401486c11e99000e058806f0c2e000a037c8a70601000e0268205014e116418e937111c622b428084250f02000c3ac878900de488407a833504c2136a053c205014d030e1ab838705fa16d41028170816703a477684a1059e0b542218615057606c417e85e90f52081473240a78b6a1caa041c01b036a0104042808322f2065c2eb86a1014e3bb4841850d08123f5427c83c90266033406188070d5a3592053c01b22f200b433a841f0012085c04b80b706e60e245358316812f0d5c1c38a6b05f9020e0da80130d4201f6118822480b301641a740558022042c01e8027017a01549b5841300b202c402ecc2704f230e202ccbbb04f22f2202ac41300aa02c45dd8275176901566138275184100c6737814a804b177c0e491628027004c0a2814d02a6009434a85c5047200c447a85c50d2a09da018c695095a0efc15a86e50a8100968bc8031004a15ac2b6852309fe0f0c0ec821d04d2091c34c820903a611dc1d640258062004c012805500b2017403e8269078101f68bc895f062e0c0421581d91515017621b84a907f60fa44af81270301016602a80250062004c18380a7029206d400d8085087a01043188a8b043a0c5a02ac0250026054c0a6814501f616042c18055014e06d4260929f01060de202ac20b200e01f41e4808304464c6421e8f02804b015434586990062004c8bc80a705b606d421e80411072244c1db84e509f20f141e4821d23b210ac04b802480ab004c0a69179006a004402a89c500f24a9493c81a502b61ab4984895f0db204ba02ac69900b2020c0a6917900aa045c08481a500ba056a041c4eb095a0efc200405d8b9a054c0a28f010ede1e3202ac0590d32053480383c900aa100498c843d076e1d8c36c8ee480b31a6407c8119077e24aa018c013016600c408c8888806302cc8bc805d010607a4018807d24f2082c98484a9040202cc01a803100f2016403e820b22f201740418013095209a485f83c1090a0eac0c040318166019c8bc805d010607a4009814d006211a434c858307e20fa48d58f27030214142418687088242fc15a84d91799060601a81910d92052a018d17900ba020c0098153028a06041008031078a4c64200843d05cd00c68bc805d0106060410080b3006a07a4143843d07821004343820709ee00c41058a74850f45e402e8083030208041e980b30026)) (q (ReplayFast.packedGroup 6 0x174467141038252078c404832b039e335402b803900ea01e401281c101ce048c0c48102825307fc09382111012342c0f081cb178e336c02b80390252070403a807901ce0094091936b050a350a094c0390be203dc02b8b13162a062403a807902523c8c07080d2824f34340f18d3e805f01b4100829b024e03f41ac8599033200bc02b8035027e150c23d826a81ef134c103402f805e1fe401f92c500b2079467e82791a8501b6100829b024e03f41ac8599241618040368ac701ed01b6036824f03b9049e10082ef024e0acc30041ff8676078c0aa4127840208cc0ff80fd024e0a8417a8c24824f07fc100829b0b3203f410685fd03c207941078ceb024e03dc671420f85ea0cec1cb80f702a9083607e920b041a4e1c0aa420d81fa078c0ec820d19c60bd419d420da41608d414d80fd041a0bd41cb8453052e0964175420d9976049c6779179052e19fc103c6a101f507fe100829b19c208cc0ff8c2684030bdc18880fc83ff2c1458181ff1776015c9058acf19fa340412c81e319f60a5c67a41ff960a2c0c0f081e519ea03dc67e41ef845206640f7805703fb00d4044802700ee01d20f7cc2701622eea0f4cd2703b2330a009c013040507760b280fa83b73c2c928936b2321043e36a856f1499040e065810f0b4e040c06941c7917213f403c818081fb071c07e40e581c2039406941af81f605940d741d18cd603ea0e4c2a52571071e1268992838b0f040f64033806603ea0d7c19f054a06ba08fc2a508c90136256804c802b0ce436282d10a0e39b470e8015226501fe03f815480bf017c17540838336020a053c683014d01de09980768047008c08f41bf884e04f20dbca3500090156020805480f30f4c03c41b587a60ef20d8c3d3077103a620480e8835f100407441ad876203a20cfc49501d1064e1f780e883230fc40744187875203a20c0c3e501d105e61f180e882e30f8407441658c2203a20aec3af01d1052630480e882830fdc074412f87da03a2094c3fb01d104661fa80e8822f1434074410b879203a2080c3c701d103fe28c80e881f729e40df406b80d603ec5ec81d11b0503ee0e281c681f3127c07440d7893203a2061c31f0ed503060a0818a81670d3401640978ade1b4c27e409182ba024463a8281073102460ae8c98811f0834662407f841a332202fc20d198d016e218938480ab10cc3a44049892603a2022c8f309aa0ff413e839a805707d400e4029976a02c461040258a3603a200fcd391a6a33a40228cc6803b16a41bf802500aa089430f807f12ba034c2598621003a007c2ce85a5101a18f405985710ad615bc8d5821523d62a3409c82cc804b01fc2d4859d0b4a089431e880d0b2a00940a38157005200ac25980970ae23c0a015c02b004a05340ab85a90b3a1694112807f0c7a051c04c8095101a187c310837f10b609242528a8280570894310861f004a05342b5820b0bde2182014c5a5003e007401291ad029a16a42ce822500fe18f40a38099101a187c310837f0482166443088c1096600a42318a46804b0094112815301210096112801f003a187c310805b004a15ac0ac93ad01fd009602d807f0b5216742d282250c7a203400f801d0c3e18841bf8595004a09042318a8d005606342b88f7102b2052c5cf402b828a0cb42718099044a05f43b88139024a15bc08081590de6049c5cd897d008a2e5a012c2250c42187c02d814509c601fc04c80950b5216742d2863d101a007c00e837f0b2a023c0be8771024a025c069885b093a012402f8249094a08f41968439027200ac3938101169e1bcc0128b96812f005c25991d90ada3c0a047c14504c206342b888111522209a02dc07f013202542d4859d0b4a089431e880d0c420dfc04e85450a7e04cc098885b012e092404784a5029610e43648a471a7233a4663805b03ae01143788d34812f01fc04c801f003a0dfc060849d012e08f2060c01f003a0dfc120809781b204e203fc2250c3e18842ce859500fd015601a895d0ac9007e02a801f02a1015600f822501220152047c09910b623e202ac59d0b52169400f859505a6007474288ba803f04dc00f86dd044a16942d4859d0c5e054c02a880d011e15ac2b6814b04922e92047c59d0b520894310861f0b2a0b4c00e93dd02b10156112861f0c4216742ca82b90b5a153200fc2250c3e16742ca8561078210f416c81ff013a0ae42d689e6803b16742ca801d026e097200ec2250b4a16742ca85a9082e187c310801d011e01542b083c1057216b400f815918290156112808f06fe16a416b809501320bfc04b823f048206e415e80d30aca1b0c1c1807700a9025e2d4808f044a0b5c04c861f0c420dfc04b895d129a47ac2b2815901223c0204bc08f0b2a089416b801d0b4a16742d484170532187c310837f012e030400b84b302b215c42b691d8818305140a984e30132034c20d849d00be030453e824924fa15ac82640c1828a054c3178439065a03042b5814b174903060a2815309c605648268b4f17360efc0db85c31729025e047822505ae026400e85a90c3e18841bf9063012e034c20d805f01822c4458782eb198e21841468c60818329f412485130181025e00b84b3026647642b68096811f089430f86210b3a165431d807f857216b4138401d844a007431d869905610076112843706fe46ac00e808f047e) (ReplayFast.packedGroup 6 0x2ff410883c0808b2fe402280fb0d0a2ff40b0805d179e01b420f843d049e122441e8bf680db2fe402280fb0d0a2ff42e291bc80bb058411040458d1e300201ec69b1801009e2b5818c8033017405d84f509de066c0288147007a055c0448861061616c4013862b042e0184121866925be0064022405f820a063202ec05d012618fc42683c080bb02ec0cd805d0c7e2134335824300c2034a02ec4f922d1014e32483c10c8d0146028814d0d620674100405183361ac2025c1f1044900d61ae80fc805f08bc1124025820203a200fc153028a138c0ac84f50ad604940c6401b84361a7c07d4013887a0892004c00f003600240098151034e017c3118487003e2a24327841f048e00ba00fc01b0026017c0d380090b8a173c03f811507aa023a009c00f0782002400f802504a203ec00989b70b16012c39e89bc8027003c00483c1003e009412880fb003611f402981f1002634f2012c20903be194420c8182803f003c1e08009003e07ec0ef841903060d544f88fb902cd007e0078009090e34f400d825101f6014c0f88013844a1a54345801e8013006c00780090782004c112802501f600d40f8805300a2017423b8481136a0594891405d936e11bc0b29123137d014e07e831f05d500d600780510412006c00483c103be149c3f3875f0526009407d8013044a062404c8095006a30c405c82311a7208a42128cd8806b028433c8195014607240e940258036004c112800f0012026404a83c100a2094401a81f1052608c41178083186234940ca80a304c619c40e94013801e00241e0801b00a218bc10e801301f6094410481df052611fc2a98cc719d21f7c3e185e10846103c208857c8027003c0098009013202541e0801b0c8200941df883f00a603f402cc31f013d014e08b84ad026e22ec2ab80110c26130c07182bf0216183425a818a804b0144012802d865226ea012ccc71a7a34b434a868b031e170c69a81eb1a71002600d800f00a205440d3824b00be091c0cd8f1d01f60a4c1048137001210fc23b871303a5006e0079179003600940168d371a1a0dd40298051041245e4149848b08ee18cc07d912303a5014e8bc8d3700a60f0423e81de80a745e49f68eb3194d009600d8197001e009402182eb1a1208441ba83c103be10640c1835502ce27c47db40438d0a11f4243847301f600bc12383c1136e0c0c4da402f83be112410440258036003c012802f0782010c0288dcb1a1634d41ba829280a3156c06e85868087372c0aa402fa7da08440aa4025804a003c8bc85f901ee006c017829b042208c417580b5054100be1e08217062a338c6748375016e02d41498bb900863092012c00f22f217e407b801b040a00e41e08025005e335466c8375016e02d41498bb71846010e105854e805f025401f8237148e015c43880751e0e032c2e3402585d60da405a82370541006e8bc803f258a006c0818dcb1e164f2c3ff9359042e165c2d98025008600bc0aa8369022a0c5401cc617014d00be0078ecf005e02742ad80388087350c6988d3b0d060f542234039852226ec4e6848118c100be0078e8500720aac0398371013d00960168d49194e0a44096803918c9006e01f92c522f2006c0168d4904f233fa00dc03f258a006c0128d3b04f233ea012c211012a065c05b80b500b2009402e401b9b96003c8bc803f032e0e441cb815501660bac78593cb022a006c25580950226108405a802500a2308a012c27f0a9e014c03b400f801e00bc14d80250c6900d604586810d0a351a012d179004a003c379806c804b00d4012808119a900be017800f008601e43798081806a070c65f4079805e01b60129380808700bc0129381001e00bc01a80250de6335201ac0250396075465c402f864e003a012c00f1b960092014c03501ce01d2012c00f004a00a40218a47241600bc15682b3040100be00785ed004a0074017806c8087003c01285ed04664d94100801d055a00be186860c8053003c01282250d2e011a012c24503e2010c00782290bda089c0bb8025005e0ab411581c1002e18dc12281f10052093474d81d70e6a09945e0402f801e089c2f68199005e1b8c2b185c5034e07c2017c025044e08a4014841303ae00bc5e04025801e17b40cc8057043207f2007c025001e1fe409a80e1282a066402b8081044a069c01a8227011207a401384b300f20ab40f88215022501e611281a700f1020600780e1282a1fe40128081053602f40ec8afb15f2044e01a80570332034c2b2807502264a2408e810d055a4c0a05ec00f05361fe4070941500ae066409a8025162a2c4c67582971a6a048c10081e905e6034c07e80bd0af622ea091c2b3046a48246a082330bb618643408c33088a3c5a070c1cf03863322040c245043901e60f8802f81fa0bc40f7400f801e01e40408025042e00ba007c8c7001e0a6a03cc08101c2221c0918079024e09e467e4127839e09e46694081804a040c07088870102048e66e81cf1a85040e1568037206502060128f0b007e1ffc2c98081006e038607081e5131500de2cb8593006d038666d81cd178d020635b8025007208641a4829100f30da40e78154807302f48d889ee804b20248bc88090252078c1958039039e335402b8b071612049c34185b503fe084403a8079004a040c2c9859f0bb617c47918d0f01ce038490988810102))) (q (q (ReplayFast.packedGroup 6 0x3b9c3304031865e17cc0dd8735130a0cc419f817e805f0f042b881990a863b94020807325aa1aac40881171e4614a200ecf0b012a014422583c10ae2001c00c802b03e2041c112807904823b9432385430e1e05ac25f89008037006c0dd898500de00bc07e401b865e066400380191e1600ac00d832f04c6158c083401b8aee283200cc5cf0b9203da003c0070326000c07c80fb003600742c180190f9500be1ae804a80333c2c00d802f05c2000c00e8583008e0254003856b02e206440978189044a010453281f1046203f452d804500de098c4c28019021d008e1618163037d007600e801b000e000c07c80fb0092035c2b58193025e3c2c2ad85890056086c1128661028a07c406c81851d7900760038003096613bc00d80f901f6064c0b881911e16062410d822501a608c411580648037001c00180d70ab6173c07c856b025e3c2c1df821d0036467400e8a2a803f12b41df401b877e0514826401981e20cda006c0e52755000e006821d000e06440c9800d000608a4116823103e203f4023801b0032021c018401980323c2c02a859708664b540208007032600340018231003608b40f881f303ea066c0238171025e150c00f8755004612ea00fc53d0a86007c17f8336803f14f42a1801b01fa261403780df01f6067c39080af0dc23c52001c433003200340f881f30336011c003819100821d2400184a50126007c115822f0d2619a452d839d232a098c97a8b9302b1007e00684330006129400c8007008e07c4020805b01fa064c0c8801b01123c2c003812f0322003402381f1003210cc02087490ba6000c252801f03e6066c121839d04c601140a685b9006e056a00fc19b0fed000e00c8007008e00340f8804100b603f40c9819f01f6007c02c8002803f001c0cf856d003210cc00681f100821d240f9819b032208ac182867114b64bd400f4045978202c4616401f82b2052c8ca4019800e06440c98f0b030e006425280fb025e011c00681f303e205740d6808101fa066c0b8821d003e08b405680ab01be098c037810f1309007e00381931e1604bc0c88047001a07cc0f8815d035a061c040821d0036066c00c84a5003e01fc2af84ad02e2017c381809d008a063436c8754808b3c2c00381910326007c2af812f008e00340f981f102ba06b40c3808103360064252817108ce151c02f8703043a006c06386e90249007e0038187003212942b68f0b025e0644023800d03ea07cc0f8815d035a0204256819b02e208a41138467079a14d42a38077031a00c48ca4019800e061c0d6815d001a011c0c98171032204bc785819f03e607c40408093095a07c40f981f50336006400f8229045a020c29488330eaa011200fc019043a006c04981f103e607d40cd804d0a52007c41985f6803f157c04984ad03e6066c11381bd073a0294309818d09ba007a026c01b01fa066c0438227073a011625688330e6a098c0a786b9008a218200cc21d003607c407e804d00320226113808780b20002026c53d03e607d40cd8229010e0234357804c810f14a4041c6cb0bed006629e84ad03e207cc0fa819b073a090c00c8529037a3c8c05280e50319006629e808d0d5e1acc00c878e8103066c1178231060a0e7404086930cd235948ca8263028a05345c9808d1181020607e84a50ce201641654079877e089202fcf8924d6184c03280ed01e2017c0c5860c80ef49ac0638f2309fa1aa42944053829e14a2006cf0b044a173c015843314560034029404b8c360ada023c007032606447858569000e064c0c88f0b12fa011c0068f0b000e04bc0c8817103262b5c010819900961b8407284fc80972b5c0608020808b2e44599828f0715001e7858079008a001c03986410095001e0038433070201e478580770082025403985970b361904112808106962352040c0410cd601fc935855f031a0b0404e407f8a9204cc42d407d80a2063203cc0070782232a003c0070b9e01ca03bc5d300e701040e24045878201040d840078ab615ac7858433044a01040f681b10b2a174c256850b1dc605340a3919d000e0c0c39e9283108e0afa003c433008206c428581ed0ba63b8c0a6919d028e12b429d855b01f601147858433008206c428581ed0ba63b8c0a681470a7615ac07d8597044a07c463588c1000e1f2a036c0250f1901763b080fa808b021c3e5404397421a045d340278ae2009a01fc19f01f500f637f817909f900e601c804517fe00fc5fc806d17fa19ec01e80fa807f00e40228bff0d0203ec03b8a43007e089402182292845010e01f8225148608a4021803f179e0a2c5fe8211007201145ff868101f62f741d383c108de0a4c18181d2808700fc112828b14860dc41168bf4807f00fc0d5803980ba2fe45218039048a00844158221046e03da01cc05d17f2290c5fd806d17fa03dc021807d0516084410b8be9007208dc5ee406d977a0a2c0368073179d01b603c822080bb020402e807f01f6092c110405d97f601b45fe868301f616d4145821118021a4c5ff85dd00ba1f6c2c787fa80bb2ff434180fb18021a4c5ff86150bba16d4145821100ba0e0422186590bf6200a02ec05d051501b60368c0081030a2c5e78073177901fe34c8c0080f30a2c0db8211007e125c5fe40778d2a3002039c14d051a2eba022c0450d2203ec1278251013d01b62c18bbc80bb) (ReplayFast.packedGroup 6 0x2724004803f049a0054019801113aa27ac123800d00360094054801301a50056010803120ba00e4004850705ca15e43f0876500663dbc00a93e4801300ac01c80090766028400f8257006a019c0208481003a26ea020c039099e21fa01ac00900560ecc28e8011111a2f8a015d07502e5007e00f80311259008e01c86cd0ae203bc3c7855f026201440bd924f286e021402085210c62001a00fc01f0062273200fc009003b05f400740098012011400e81690069007601a801d063e0c8c00f802b10dd007e01a801d0066012401189f5003e00861268984803f00e4191801f157a2a8c55a809b0041007e01c90ed0b5500760198035003a09344ea401d806a007c429824d05a2091c00e8984803f00d419989f5009621bc06880470f4e095400f404780662ad41238046809700e401a803305ca1db406182dd13a90116022800880930c7c191801c808b00d401fc03120b900d60188035009d00ae785802a806b04ec01f85270fba0114024804b102600d409e404b808a01240fc801d803a3c1c0154049809200e4019803d1e7e079a024c5531e7e00cc09e4045848a027a01fc039035100f601c8553035100260b98031001224b2010c047007900260188009006606340078044801300c40c68049001200cc01f91b70fba074412388db126622540af81430142008447e404980721204490404783a2001a022c8e711a227dc47740438a1e076a01ec0ff035d00ee4f8811914e900e61e08245048e027a01bc2e300d200e2018c0cf01f500be16380fc8003000407d402b81fa00ec07d4029917603f2012c66301f9008647f80fc803b03ec0fb80fc80373f6c07e4019826e03f2009c25b01f900361ad80fc80171bcc372927b002250dc006807c800f0104003801d00160064785807b0042004c1518b510022015c00d86e907821d2404a84708027001c00e80f700323c2c0158013004a0edc079812a804b001c785802b003a002c0098829004a006441986e101e61a942734025804a001c010801900f6071a012cf0b003a002c0098829004200a4086818a8027001c00e80f70042006403d8f0b0056066402b80250b3e06ec0179303043a004c32386a50242034a012c007003201ec0108f0b00560664419803700ae14a40e084b109fa009401885b0806f13e427581c68043001c00c801d01ee002c785802b004215a40cc83bf043a20e42fa80630a52264435c826d093900be78584b3095a220403c40299e16007400588290ad22d4400380f7003210f41df821d03da08f408b818102e9009600380190e9207b408b8f0b0056066429484b1003a13d427c84fb00c23f5c01480e8803b0f040208007003201ec0058f0b0056386c3a481ed095a05240b2801d033220cc29486b9004a03ec379874f008612ba012c1991e162b2c01e8095063100760208007003207b40b28749095a386c03d801d00163c2c566832510361b7c37280111b6e00f4a1b80bb0836092200ec0410a2a001c785802b0032004441980d90ad600740f681b50026112408d886b095a07cc23686e507e60c6440885b11f3600940828f15227500760038f0b0056006400881490a5200bc3a486510d720072017c1790a2a3c2c01580070032002c00888330ad6052429484b109fa033c07d8141002621ac0f986f3063201ac3408db6804b090c11f81f303e216c409c401d829a3e6a00dc6a500b9002e003800b003608f400e821d01ed0076785802b000e006400d8aff078240f4039800702920074029401f9e1601c200dc00b000e0064785802b003e15c41b5835f012a009425682570abe0f040208073022e00bc937823f0cf2047c00d8c6b0cc100be0b780a9005d007e00f8025800e006402083c10e91007e005800700323c2c01580950abe007c01283c100e6386c08b80f715ba087411f895d015e0c0c0c6802f80220292012c01f0016001c00c8f0b00560f040398e1b030203dc10e8009047e042400891eb12ad007e2af84ad0016001c00c8f0b00560f040398117003a3b9400f8009028a009407b8189044a05e4072800d045a119494380930d861c9c16240258abe001c008800d15ba1374825401f8782001c00c8073003a3b9408b84ad1e1600ac00f8009031a009c32e8025044a191c34a806d034900961e081f1045a047c330872525bd007e00383c1003a0024772818d0dd2197200dc14d028a009c77286ab2505002e00380190016010400d8227003e2574785802b044e004c1128647008207b40c08079022e12b40cc80950c26034c0528ee5034623a40d2878d017e025c01d8138803f3c2c00380410036089c03c8019002607b408b802b012a0074772801f0bda009200fc4ad033214a400f878d0d5206e42cc8fd6803f066430980d3038203ac15e83828037001c00d801d829a002200dc00700120f0400380191dca1d242568073022e006c785802b003a1e340d9401d8bea17cc2f6802501ee48cc10e92150f0d002e0cc800700323c2c0158131003e408400e800b078214a42f6804100e601d43a481170049007e78580950ae206640038019005608cc11382250026007c02080730cf2047c0a6802f0cc100c60f98012803b066404a813100a20f040208ee50ce61ab4088401b803615c41978199000e0064785802b012a04c4028800b0782112c00e80fd005e00c429481c10962)) (q (ReplayFast.packedGroup 3 0x244133802d002e01d401b4001801e003400482df0002080c164833a8003004400482df001e003407a8031031a009c098800102da002c007800d0abe12b400480f50a1e494ca1b86d922fe13f401d8521000a001a005c00901ea08ec06482ab008601c2000c00901ea00c40c68011001a000401180c8800300e4006800f001203d4018818d048e02540088099073a153c408824d004e12b42879253286e008c36c800b1e2a4c0c000400f848e003400880cd01aa053404a837d029a002416f80c5001e00e40048031127e00b44e680db05390036006824d1391003600480f5006200340c6803f001e0c4c49f400d849a) (q (ReplayFast.packedGroup 2 0x27c24080691d9607e401c8003000206a424081a106ca406c01180a1179a0a52001c0010062013a000c001001e00342af800901ea00c4008831f064600a40c6804300e2000c0c582ab0045000e01c8031001e003400080090abe0c7c191804300e2494c00194370ba6053c07a8029031a026400c8011005e) (ReplayFast.packedGroup 1 0x6027c127800080070944000c003007200040d440038012001400180010aa6120409d80db0aea027a002c0390012000c000803d0352)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30236 : (runProg 6 (evenMask 217) (s30236,get4 s30236 0) p30236).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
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
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 15] [40] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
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
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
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
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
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
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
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
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h26 h62 h64 h70 h78 h84 h87 h90 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u23 := (R u87 Z1148 87)
  have u88 := (R u24 Z1201 24)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s30236 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3818,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z1096 24),Z5665,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1884,(R Z6847 u64 64),Z1884,Z1884⟩,⟨(R Z2653 u60 60),Z7710,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z194,Z4538,Z194,Z194⟩,⟨(R u26 Z1318 26),Z5792,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u8 Z2064 8),Z7218,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R u24 Z2850 24),(R Z7851 u64 64),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R Z590 u16 16),Z5003,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1497,(R Z6244 u16 16),Z1497,Z1497⟩,⟨(R u43 Z2244 43),(R Z7350 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u124 Z3103 124)⟩,⟨⟨(R u78 Z807 78),(R Z5356 u84 84),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1658,Z6586,Z1658,Z1658⟩,⟨Z2480,Z7449,Z2480,Z2480⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3886,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u70 Z1140 70),Z5711,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1955,(R Z7053 u16 16),Z1955,Z1955⟩,⟨(R u113 Z2713 113),(R Z7762 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z300,(R (R Z4614 u62 62) u126 126),Z300,Z300⟩,⟨Z1381,(R (R Z5833 u62 62) u126 126),Z1381,Z1381⟩,⟨(R Z2097 u72 72),Z7257,(R Z2097 u72 72),(R Z2097 u72 72)⟩,(R Z2889 u88 88)⟩,⟨⟨Z613,(R (R Z5034 u62 62) u126 126),Z613,Z613⟩,⟨(R u26 Z1524 26),Z6296,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u45 Z2300 45),(R Z7368 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3238⟩,⟨⟨(R u26 Z894 26),(R Z5378 u84 84),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1742,(R Z6672 u64 64),Z1742,Z1742⟩,⟨(R u113 Z2513 113),Z7474,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3579⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4208,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R (R u87 Z1198 87) u88 88),Z5742,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z1990,Z7087,Z1990,Z1990⟩,⟨Z2773,Z7787,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z449 65),Z4708,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1404,Z5865,Z1404,Z1404⟩,⟨Z2196,(R Z7298 u16 16),Z2196,Z2196⟩,(R u43 Z3011 43)⟩,⟨⟨(R u109 Z664 109),(R Z5207 u84 84),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1588,Z6342,Z1588,Z1588⟩,⟨(R u109 Z2322 109),(R Z7389 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u124 Z3307 124)⟩,⟨⟨(R Z986 u84 84),(R Z5399 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1784,(R Z6771 u16 16),Z1784,Z1784⟩,⟨(R u49 Z2529 49),Z7534,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4300 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1299,Z5768,Z1299,Z1299⟩,⟨Z2044,(R Z7182 u16 16),Z2044,Z2044⟩,⟨Z2818,(R Z7811 u64 64),Z2818,Z2818⟩⟩,⟨⟨(R u107 Z542 107),(R Z4942 u84 84),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u26 Z1427 26),(R Z6168 u64 64),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u107 Z2226 107),(R Z7321 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u124 Z3085 124)⟩,⟨⟨(R Z746 u16 16),(R (R Z5275 u62 62) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u87 Z1613 87),Z6442,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7413,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3432⟩,⟨⟨(R u24 Z1006 24),Z5484,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1864,Z6798,Z1864,Z1864⟩,⟨(R u49 Z2588 49),Z7603,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3830,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1102,(R (R Z5678 u62 62) u126 126),Z1102,Z1102⟩,⟨Z1888,Z6852,Z1888,Z1888⟩,⟨(R u124 Z2662 124),(R Z7729 u64 64),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z4552,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u26 Z1322 26),(R (R Z5805 u62 62) u126 126),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u8 Z2068 8),Z7238,(R u8 Z2068 8),(R u8 Z2068 8)⟩,Z2867⟩,⟨⟨Z596,Z5012,Z596,Z596⟩,⟨Z1506,(R Z6256 u16 16),Z1506,Z1506⟩,⟨(R u43 Z2251 43),(R Z7356 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u78 Z816 78),(R Z5363 u84 84),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1667,(R Z6598 u64 64),Z1667,Z1667⟩,⟨Z2484,Z7453,Z2484,Z2484⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4076,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 Z1186 87),Z5716,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u70 Z1973 70),(R Z7058 u16 16),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R u113 Z2720 113),Z7772,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u87 Z343 87),(R (R Z4642 u62 62) u126 126),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1385,Z5842,Z1385,Z1385⟩,⟨(R Z2101 u72 72),(R Z7264 u64 64),(R Z2101 u72 72),(R Z2101 u72 72)⟩,(R u113 Z2921 113)⟩,⟨⟨Z617,(R (R Z5045 u62 62) u126 126),Z617,Z617⟩,⟨(R u78 Z1553 78),Z6308,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u45 Z2309 45),(R Z7374 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3252⟩,⟨⟨(R (R Z931 u84 84) u90 90),(R Z5383 u84 84),(R (R Z931 u84 84) u90 90),(R (R Z931 u84 84) u90 90)⟩,⟨Z1768,(R Z6732 u16 16),Z1768,Z1768⟩,⟨(R u113 Z2517 113),(R Z7482 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3613⟩⟩,⟨⟨⟨Z88,Z4236,Z88,Z88⟩,⟨(R u24 Z1216 24),(R (R Z5748 u62 62) u126 126),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2018,Z7139,Z2018,Z2018⟩,⟨(R Z2782 u126 126),Z7792,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u26 Z475 26),(R (R Z4716 u62 62) u126 126),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1410,Z5970,Z1410,Z1410⟩,⟨Z2204,(R Z7302 u16 16),Z2204,Z2204⟩,(R u124 (R u107 Z3031 107) 124)⟩,⟨⟨(R u78 Z703 78),Z5253,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1601,Z6350,Z1601,Z1601⟩,⟨(R u109 Z2326 109),(R Z7393 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3318⟩,⟨⟨Z993,(R (R (R Z5406 u62 62) u84 84) u126 126),Z993,Z993⟩,⟨(R u107 Z1819 107),(R Z6777 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2551 113),(R Z7545 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3683⟩⟩,⟨⟨⟨(R u8 Z158 8),Z4356,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R Z1305 u90 90),Z5773,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2049,(R (R Z7187 u16 16) u64 64),Z2049,Z2049⟩,⟨(R u87 Z2822 87),(R Z7822 u64 64),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4946 u84 84),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u124 Z1449 124),Z6190,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u107 Z2230 107),(R Z7326 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u124 Z3091 124)⟩,⟨⟨Z750,Z5288,Z750,Z750⟩,⟨Z1617,Z6504,Z1617,Z1617⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7421,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3439⟩,⟨⟨Z1042,(R (R Z5497 u62 62) u126 126),Z1042,Z1042⟩,⟨Z1870,Z6808,Z1870,Z1870⟩,⟨(R u113 Z2603 113),(R Z7632 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z1110 24),Z5692,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u45 Z1899 45),Z6857,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u124 Z2671 124),Z7737,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u65 Z237 65),Z4572,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1326 26),(R (R Z5812 u62 62) u126 126),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2078,Z7246,Z2078,Z2078⟩,Z2872⟩,⟨⟨Z603,(R (R Z5019 u62 62) u126 126),Z603,Z603⟩,⟨Z1513,(R Z6272 u16 16),Z1513,Z1513⟩,⟨(R u107 Z2272 107),(R Z7360 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5369 u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1675 u88 88),Z6624,(R Z1675 u88 88),(R Z1675 u88 88)⟩,⟨(R u49 Z2505 49),Z7457,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3551⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4108,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z1190 87),Z5724,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1981,(R Z7062 u16 16),Z1981,Z1981⟩,⟨Z2750,Z7777,Z2750,Z2750⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),(R (R Z4666 u62 62) u126 126),(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1390,(R (R Z5848 u62 62) u126 126),Z1390,Z1390⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7286 u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z5052 u62 62) u126 126),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1573,Z6316,Z1573,Z1573⟩,⟨(R u109 Z2313 109),(R Z7381 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3261⟩,⟨⟨(R Z957 u23 23),(R (R (R Z5388 u62 62) u84 84) u126 126),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1772,Z6756,Z1772,Z1772⟩,⟨(R u113 Z2521 113),(R Z7488 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4252,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 (R u8 Z1221 8) 24),Z5757,(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨Z2025,Z7159,Z2025,Z2025⟩,⟨(R Z2786 u126 126),Z7797,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u78 Z498 78),(R Z4921 u84 84),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u26 Z1414 26),Z5994,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u43 Z2212 43),(R (R Z7306 u16 16) u64 64),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u78 (R u70 Z711 70) 78),Z5263,(R u78 (R u70 Z711 70) 78),(R u78 (R u70 Z711 70) 78)⟩,⟨Z1605,Z6384,Z1605,Z1605⟩,⟨(R u45 Z2330 45),(R (R Z7397 u16 16) u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3325⟩,⟨⟨Z997,(R (R (R Z5413 u62 62) u84 84) u126 126),Z997,Z997⟩,⟨Z1833,Z6784,Z1833,Z1833⟩,⟨(R u113 Z2555 113),Z7588,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3708⟩⟩,⟨⟨⟨Z176,Z4476,Z176,Z176⟩,⟨(R u26 Z1310 26),Z5779,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2054,Z7193,Z2054,Z2054⟩,⟨(R u87 Z2833 87),Z7837,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u107 Z558 107),Z4960,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1467,Z6202,Z1467,Z1467⟩,⟨(R u107 Z2235 107),(R Z7330 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u124 Z3095 124)⟩,⟨⟨Z767,(R (R Z5305 u62 62) u126 126),Z767,Z767⟩,⟨(R u24 Z1627 24),Z6548,(R u24 Z1627 24),(R u24 Z1627 24)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7436,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3464⟩,⟨⟨(R u87 Z1070 87),Z5653,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1876,(R Z6838 u64 64),Z1876,Z1876⟩,⟨(R u113 Z2614 113),Z7695,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3882,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1128,(R (R Z5703 u62 62) u126 126),Z1128,Z1128⟩,⟨(R u109 Z1930 109),Z6870,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2694 49),Z7754,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(R (R Z4584 u62 62) u126 126),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1360,Z5819,Z1360,Z1360⟩,⟨Z2086,Z7251,Z2086,Z2086⟩,Z2880⟩,⟨⟨Z609,(R (R Z5027 u62 62) u126 126),Z609,Z609⟩,⟨Z1517,(R Z6280 u16 16),Z1517,Z1517⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z7364 u16 16),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5374 u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6658,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2509 113),Z7462,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4120,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z1194 87),(R (R Z5736 u62 62) u126 126),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1986,(R Z7066 u16 16),Z1986,Z1986⟩,⟨Z2763,Z7782,Z2763,Z2763⟩⟩,⟨⟨(R (R u8 (R Z375 u6 6) 8) u16 16),(R (R Z4688 u62 62) u126 126),(R (R u8 (R Z375 u6 6) 8) u16 16),(R (R u8 (R Z375 u6 6) 8) u16 16)⟩,⟨Z1394,(R (R Z5858 u62 62) u126 126),Z1394,Z1394⟩,⟨Z2176,(R Z7293 u16 16),Z2176,Z2176⟩,(R u124 Z2975 124)⟩,⟨⟨(R u109 Z657 109),(R Z5201 u84 84),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1579,Z6330,Z1579,Z1579⟩,⟨(R u109 Z2317 109),(R Z7385 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u124 Z3296 124)⟩,⟨⟨(R u87 Z979 87),(R Z5393 u84 84),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1779,(R Z6766 u16 16),Z1779,Z1779⟩,⟨(R u49 Z2525 49),Z7526,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4276 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1280,Z5763,Z1280,Z1280⟩,⟨Z2032,(R Z7175 u16 16),Z2032,Z2032⟩,⟨(R Z2810 u23 23),Z7806,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z512,Z4933,Z512,Z512⟩,⟨Z1419,(R Z6028 u64 64),Z1419,Z1419⟩,⟨(R u43 Z2222 43),(R Z7314 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u124 Z3079 124)⟩,⟨⟨(R u78 Z716 78),Z5268,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u87 Z1609 87),Z6414,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 Z2357 109),Z7406,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3351⟩,⟨⟨(R u24 Z1002 24),(R (R Z5452 u62 62) u126 126),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1853,Z6790,Z1853,Z1853⟩,⟨Z2574,Z7598,Z2574,Z2574⟩,Z3735⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z4506 u62 62) u126 126),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u26 Z1314 26),Z5785,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u8 Z2059 8),Z7200,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2843,(R Z7845 u64 64),Z2843,Z2843⟩⟩,⟨⟨Z579,Z4993,Z579,Z579⟩,⟨Z1489,(R Z6234 u16 16),Z1489,Z1489⟩,⟨(R u107 Z2239 107),(R Z7345 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u124 Z3099 124)⟩,⟨⟨Z775,(R (R Z5312 u62 62) u126 126),Z775,Z775⟩,⟨Z1652,Z6574,Z1652,Z1652⟩,⟨(R (R Z2458 u16 16) u64 64),Z7444,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3489⟩,⟨⟨(R u87 Z1082 87),Z5658,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1880,Z6842,Z1880,Z1880⟩,⟨Z2628,Z7701,Z2628,Z2628⟩,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3820,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 Z1097 24),Z5667,(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨Z1885,Z6849,Z1885,Z1885⟩,⟨(R Z2654 u60 60),(R Z7711 u64 64),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u1 Z206 1),Z4540,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u26 Z1319 26),Z5798,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u8 Z2065 8),Z7223,(R u8 Z2065 8),(R u8 Z2065 8)⟩,(R u24 Z2853 24)⟩,⟨⟨(R Z591 u16 16),Z5006,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1499,(R Z6250 u16 16),Z1499,Z1499⟩,⟨(R u43 Z2246 43),(R Z7351 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u124 Z3104 124)⟩,⟨⟨Z809,(R Z5358 u84 84),Z809,Z809⟩,⟨Z1661,Z6588,Z1661,Z1661⟩,⟨Z2481,Z7450,Z2481,Z2481⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4056,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u70 Z1141 70),Z5712,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R Z1966 u6 6),(R Z7054 u16 16),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R u113 Z2714 113),(R Z7765 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u8 Z309 8),(R (R Z4616 u62 62) u126 126),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1382,(R (R Z5837 u62 62) u126 126),Z1382,Z1382⟩,⟨(R Z2098 u72 72),Z7259,(R Z2098 u72 72),(R Z2098 u72 72)⟩,(R Z2890 u88 88)⟩,⟨⟨Z614,Z5038,Z614,Z614⟩,⟨(R u26 Z1530 26),Z6298,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u45 Z2301 45),(R (R Z7369 u16 16) u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3239⟩,⟨⟨(R u26 Z901 26),(R (R (R Z5380 u62 62) u84 84) u126 126),(R u26 Z901 26),(R u26 Z901 26)⟩,⟨Z1754,(R Z6688 u64 64),Z1754,Z1754⟩,⟨(R u113 Z2514 113),Z7475,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4216,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u87 Z1199 87) u88 88),Z5743,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z1996,Z7098,Z1996,Z1996⟩,⟨Z2776,Z7788,Z2776,Z2776⟩⟩,⟨⟨Z455,(R (R Z4713 u62 62) u126 126),Z455,Z455⟩,⟨Z1407,(R (R Z5868 u62 62) u126 126),Z1407,Z1407⟩,⟨Z2201,(R Z7299 u16 16),Z2201,Z2201⟩,(R u43 Z3016 43)⟩,⟨⟨(R u78 Z698 78),(R (R Z5220 u62 62) u126 126),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1591,Z6344,Z1591,Z1591⟩,⟨(R u109 Z2323 109),(R Z7390 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u124 Z3308 124)⟩,⟨⟨(R u24 Z990 24),(R (R (R Z5401 u62 62) u84 84) u126 126),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u43 Z1789 43),(R Z6772 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2532 49),Z7535,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4306 u62 62) u84 84) u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1301 u90 90),Z5769,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2046,(R Z7183 u16 16),Z2046,Z2046⟩,⟨Z2819,Z7812,Z2819,Z2819⟩⟩,⟨⟨(R u107 Z545 107),(R Z4943 u84 84),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1430,Z6174,Z1430,Z1430⟩,⟨(R u107 Z2227 107),(R Z7322 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u124 Z3087 124)⟩,⟨⟨(R Z747 u16 16),Z5276,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1614,(R Z6446 u64 64),Z1614,Z1614⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7414,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3433⟩,⟨⟨(R u24 Z1007 24),(R (R Z5486 u62 62) u126 126),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1866,Z6801,Z1866,Z1866⟩,⟨(R u49 Z2590 49),(R Z7604 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1104,(R (R Z5685 u62 62) u126 126),Z1104,Z1104⟩,⟨Z1889,Z6853,Z1889,Z1889⟩,⟨(R u124 Z2665 124),(R Z7732 u64 64),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z4556,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u26 Z1323 26),Z5806,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u8 Z2069 8),Z7239,(R u8 Z2069 8),(R u8 Z2069 8)⟩,Z2868⟩,⟨⟨Z597,Z5013,Z597,Z597⟩,⟨Z1507,(R Z6258 u16 16),Z1507,Z1507⟩,⟨(R u107 Z2269 107),(R Z7357 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u78 Z819 78),(R Z5364 u84 84),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1670,(R Z6599 u64 64),Z1670,Z1670⟩,⟨Z2485,Z7454,Z2485,Z2485⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4088,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 Z1187 87),Z5718,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1975,(R Z7059 u16 16),Z1975,Z1975⟩,⟨(R u113 Z2725 113),Z7774,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u87 Z345 87),(R (R Z4644 u62 62) u126 126),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1387,Z5843,Z1387,Z1387⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7266,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u45 Z631 45),Z5047,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u78 Z1559 78),Z6310,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u45 Z2310 45),(R (R Z7376 u16 16) u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3255⟩,⟨⟨(R (R Z933 u84 84) u90 90),(R Z5384 u84 84),(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,⟨Z1769,Z6738,Z1769,Z1769⟩,⟨(R u113 Z2518 113),Z7483,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4240,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 (R u8 Z1217 8) 24),(R (R Z5752 u62 62) u126 126),(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨Z2020,Z7140,Z2020,Z2020⟩,⟨Z2783,(R Z7793 u64 64),Z2783,Z2783⟩⟩,⟨⟨(R u78 Z486 78),Z4720,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1411,Z5972,Z1411,Z1411⟩,⟨Z2205,(R Z7303 u16 16),Z2205,Z2205⟩,(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(R (R Z5256 u62 62) u126 126),(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨Z1602,Z6366,Z1602,Z1602⟩,⟨(R u109 Z2327 109),(R (R Z7394 u16 16) u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3322⟩,⟨⟨(R u24 Z994 24),(R Z5408 u84 84),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u107 Z1827 107),(R (R Z6778 u16 16) u64 64),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2552 113),Z7552,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u8 Z159 8),(R (R Z4362 u62 62) u126 126),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1306,Z5775,Z1306,Z1306⟩,⟨Z2050,Z7189,Z2050,Z2050⟩,⟨(R u87 Z2823 87),Z7833,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4947 u84 84),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u124 Z1458 124),Z6196,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u107 Z2232 107),(R Z7327 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u124 Z3092 124)⟩,⟨⟨Z755,(R (R Z5290 u62 62) u126 126),Z755,Z755⟩,⟨(R u87 Z1618 87),Z6528,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7422 u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3460⟩,⟨⟨(R Z1063 u23 23),(R (R Z5501 u62 62) u126 126),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1873,Z6809,Z1873,Z1873⟩,⟨(R u113 Z2604 113),Z7688,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1113,(R (R Z5696 u62 62) u126 126),Z1113,Z1113⟩,⟨(R u109 Z1918 109),Z6858,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2677 u84 84),Z7739,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u65 Z239 65),Z4574,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1327 26),Z5813,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2080,(R Z7247 u64 64),Z2080,Z2080⟩,Z2874⟩,⟨⟨Z605,Z5022,Z605,Z605⟩,⟨Z1514,(R Z6274 u16 16),Z1514,Z1514⟩,⟨(R u107 Z2273 107),(R (R Z7361 u16 16) u64 64),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R Z3153 u126 126)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5371 u62 62) u84 84) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1676 u88 88),(R Z6628 u64 64),(R Z1676 u88 88),(R Z1676 u88 88)⟩,⟨(R u113 Z2506 113),Z7458,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3559⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4114 u62 62) u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1191 87),(R (R Z5730 u62 62) u126 126),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u70 Z1982 70),(R Z7063 u16 16),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R Z2756 u62 62),Z7778,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u8 Z360 8),(R (R Z4668 u62 62) u126 126),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1391,Z5849,Z1391,Z1391⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7288,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z5056 u62 62) u126 126),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1575,Z6320,Z1575,Z1575⟩,⟨(R u109 Z2314 109),(R (R Z7382 u16 16) u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3262⟩,⟨⟨(R Z958 u23 23),(R Z5389 u84 84),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1774,Z6758,Z1774,Z1774⟩,⟨Z2522,Z7492,Z2522,Z2522⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4268 u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 (R Z1223 u23 23) 24),(R (R Z5759 u62 62) u126 126),(R u24 (R Z1223 u23 23) 24),(R u24 (R Z1223 u23 23) 24)⟩,⟨Z2026,Z7160,Z2026,Z2026⟩,⟨Z2787,Z7798,Z2787,Z2787⟩⟩,⟨⟨Z500,Z4928,Z500,Z500⟩,⟨(R u26 Z1415 26),Z5996,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u43 Z2213 43),(R Z7309 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u78 (R u70 Z712 70) 78),Z5264,(R u78 (R u70 Z712 70) 78),(R u78 (R u70 Z712 70) 78)⟩,⟨(R u87 Z1606 87),(R Z6400 u64 64),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2331 45),Z7401,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3327⟩,⟨⟨Z999,(R Z5414 u84 84),Z999,Z999⟩,⟨Z1837,Z6787,Z1837,Z1837⟩,⟨(R u113 Z2556 113),Z7593,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3716⟩⟩,⟨⟨⟨Z182,Z4480,Z182,Z182⟩,⟨(R u26 Z1311 26),(R (R Z5781 u62 62) u126 126),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u8 Z2056 8),Z7194,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2834,(R Z7841 u64 64),Z2834,Z2834⟩⟩,⟨⟨Z559,Z4961,Z559,Z559⟩,⟨Z1468,Z6212,Z1468,Z1468⟩,⟨(R u107 Z2236 107),(R (R Z7331 u16 16) u64 64),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u124 Z3096 124)⟩,⟨⟨Z772,Z5306,Z772,Z772⟩,⟨(R u24 Z1630 24),Z6552,(R u24 Z1630 24),(R u24 Z1630 24)⟩,⟨Z2435,Z7440,Z2435,Z2435⟩,Z3465⟩,⟨⟨(R u87 Z1071 87),Z5654,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1877,Z6839,Z1877,Z1877⟩,⟨(R u113 Z2616 113),(R Z7696 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3883,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u70 Z1129 70),(R (R Z5707 u62 62) u126 126),(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨(R u109 Z1931 109),Z6872,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2700 49),Z7755,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z4588,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1365,(R (R Z5826 u62 62) u126 126),Z1365,Z1365⟩,⟨Z2087,Z7253,Z2087,Z2087⟩,Z2883⟩,⟨⟨Z610,Z5028,Z610,Z610⟩,⟨Z1518,(R Z6288 u16 16),Z1518,Z1518⟩,⟨(R u107 Z2277 107),(R Z7365 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5375 u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6662,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2510 113),Z7464,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4192 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u87 Z1195 87) u88 88),Z5737,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R u70 Z1987 70),(R (R Z7067 u16 16) u64 64),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2764,Z7783,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z434 65),Z4696,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1395,Z5859,Z1395,Z1395⟩,⟨Z2177,(R Z7294 u16 16),Z2177,Z2177⟩,(R u124 Z2986 124)⟩,⟨⟨(R u109 Z659 109),(R Z5203 u84 84),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1582,Z6332,Z1582,Z1582⟩,⟨(R u109 Z2319 109),(R Z7386 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u124 Z3297 124)⟩,⟨⟨(R u87 Z980 87),(R (R (R Z5395 u62 62) u84 84) u126 126),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1780,(R Z6768 u16 16),Z1780,Z1780⟩,⟨(R u49 Z2526 49),Z7528,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4284 u84 84),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1292,Z5764,Z1292,Z1292⟩,⟨Z2035,(R Z7177 u16 16),Z2035,Z2035⟩,⟨Z2815,(R Z7807 u64 64),Z2815,Z2815⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4935 u62 62) u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1421,(R Z6105 u16 16),Z1421,Z1421⟩,⟨(R u43 Z2223 43),(R Z7315 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u124 Z3080 124)⟩,⟨⟨(R u78 (R u70 Z717 70) 78),Z5269,(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨Z1610,Z6416,Z1610,Z1610⟩,⟨(R u109 (R u78 Z2359 78) 109),Z7408,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3357⟩,⟨⟨Z1003,(R (R Z5462 u62 62) u126 126),Z1003,Z1003⟩,⟨Z1856,(R Z6792 u64 64),Z1856,Z1856⟩,⟨Z2575,Z7599,Z2575,Z2575⟩,Z3756⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R Z4508 u62 62) u126 126),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u26 Z1315 26),(R (R Z5788 u62 62) u126 126),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2060,(R Z7201 u64 64),Z2060,Z2060⟩,⟨(R u24 Z2844 24),(R Z7847 u64 64),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R Z586 u16 16),Z4997,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1490,(R Z6236 u16 16),Z1490,Z1490⟩,⟨(R u107 Z2240 107),(R Z7347 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u124 Z3100 124)⟩,⟨⟨Z776,(R (R (R Z5325 u62 62) u84 84) u126 126),Z776,Z776⟩,⟨Z1654,Z6578,Z1654,Z1654⟩,⟨(R (R Z2459 u16 16) u64 64),Z7445,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3491⟩,⟨⟨(R u87 Z1083 87),Z5659,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1881,Z6843,Z1881,Z1881⟩,⟨(R Z2649 u60 60),Z7703,(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3821,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 Z1099 24),(R (R Z5670 u62 62) u126 126),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1886,Z6850,Z1886,Z1886⟩,⟨(R u124 Z2659 124),(R Z7722 u64 64),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R (R Z4546 u62 62) u126 126),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u26 Z1320 26),(R (R Z5800 u62 62) u126 126),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2066,Z7225,Z2066,Z2066⟩,(R u24 Z2856 24)⟩,⟨⟨Z592,Z5008,Z592,Z592⟩,⟨Z1501,(R Z6252 u16 16),Z1501,Z1501⟩,⟨(R u43 Z2247 43),(R (R Z7352 u16 16) u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3105⟩,⟨⟨Z810,(R (R (R Z5361 u62 62) u84 84) u126 126),Z810,Z810⟩,⟨Z1663,Z6594,Z1663,Z1663⟩,⟨Z2482,Z7451,Z2482,Z2482⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4060 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1143 u88 88),Z5713,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1967 u6 6),(R Z7055 u16 16),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u113 Z2718 113),(R Z7768 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u87 Z340 87),Z4620,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1383,Z5838,Z1383,Z1383⟩,⟨(R Z2099 u72 72),Z7261,(R Z2099 u72 72),(R Z2099 u72 72)⟩,(R Z2891 u88 88)⟩,⟨⟨Z615,(R (R Z5040 u62 62) u126 126),Z615,Z615⟩,⟨Z1547,Z6300,Z1547,Z1547⟩,⟨(R u45 Z2307 45),(R Z7371 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3241⟩,⟨⟨Z906,(R Z5381 u84 84),Z906,Z906⟩,⟨Z1755,(R Z6700 u64 64),Z1755,Z1755⟩,⟨(R u113 Z2515 113),(R Z7478 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4220,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 (R u8 Z1213 8) 24),(R (R Z5745 u62 62) u126 126),(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z2006,Z7129,Z2006,Z2006⟩,⟨Z2779,(R Z7790 u64 64),Z2779,Z2779⟩⟩,⟨⟨Z459,(R (R Z4714 u62 62) u126 126),Z459,Z459⟩,⟨Z1408,(R (R Z5871 u62 62) u126 126),Z1408,Z1408⟩,⟨Z2202,(R Z7300 u16 16),Z2202,Z2202⟩,(R u43 Z3018 43)⟩,⟨⟨(R u78 (R u70 Z699 70) 78),Z5247,(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,⟨Z1599,(R Z6346 u64 64),Z1599,Z1599⟩,⟨(R u109 Z2324 109),(R (R Z7391 u16 16) u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u124 Z3309 124)⟩,⟨⟨Z991,(R Z5402 u84 84),Z991,Z991⟩,⟨(R u107 Z1815 107),(R Z6773 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2549 113),Z7536,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3680⟩⟩,⟨⟨⟨Z139,(R (R (R Z4308 u62 62) u84 84) u126 126),Z139,Z139⟩,⟨(R Z1302 u90 90),Z5770,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2047,(R Z7184 u16 16),Z2047,Z2047⟩,⟨(R u87 Z2820 87),(R Z7816 u64 64),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4944 u84 84),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1445,Z6176,Z1445,Z1445⟩,⟨(R u107 Z2228 107),(R Z7323 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u124 Z3089 124)⟩,⟨⟨(R Z748 u16 16),Z5281,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u87 Z1615 87),Z6498,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7417,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3434⟩,⟨⟨(R u24 Z1008 24),(R (R Z5492 u62 62) u126 126),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1867,Z6803,Z1867,Z1867⟩,⟨(R u49 Z2591 49),Z7608,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1106 24),Z5688,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u45 Z1892 45),(R Z6855 u64 64),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2666,Z7733,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z232 65),Z4560,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1324 26),Z5807,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2076,Z7240,Z2076,Z2076⟩,Z2869⟩,⟨⟨Z599,Z5014,Z599,Z599⟩,⟨Z1509,(R Z6260 u16 16),Z1509,Z1509⟩,⟨(R u107 Z2270 107),(R Z7358 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u109 Z3147 109)⟩,⟨⟨(R Z828 u72 72),(R Z5366 u84 84),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R Z1672 u88 88),(R Z6600 u64 64),(R Z1672 u88 88),(R Z1672 u88 88)⟩,⟨(R u49 Z2490 49),Z7455,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4092,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 Z1188 87),Z5721,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u70 Z1976 70),(R Z7060 u16 16),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R u113 Z2726 113),(R Z7775 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u87 Z346 87),Z4658,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1388,(R (R Z5845 u62 62) u126 126),Z1388,Z1388⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7271 u64 64),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u45 Z633 45),(R (R Z5049 u62 62) u126 126),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R (R Z1567 u90 90) u126 126),Z6312,(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u45 Z2311 45),(R Z7377 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3258⟩,⟨⟨(R Z934 u90 90),(R Z5385 u84 84),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1770,Z6739,Z1770,Z1770⟩,⟨(R u113 Z2519 113),Z7484,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4246 u62 62) u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 (R u8 Z1218 8) 24),Z5754,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z2021,Z7141,Z2021,Z2021⟩,⟨(R Z2784 u126 126),(R Z7795 u64 64),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4730 u62 62) u126 126),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1412,Z5976,Z1412,Z1412⟩,⟨Z2206,(R Z7304 u16 16),Z2206,Z2206⟩,(R u124 (R u107 Z3035 107) 124)⟩,⟨⟨(R u78 (R u70 Z708 70) 78),Z5257,(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨(R u87 Z1603 87),Z6368,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 Z2328 109),(R Z7395 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3323⟩,⟨⟨(R u24 Z995 24),(R (R (R Z5410 u62 62) u84 84) u126 126),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u107 Z1828 107),Z6779,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2553 113),Z7579,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (R Z4364 u62 62) u126 126),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u26 Z1308 26),(R (R Z5777 u62 62) u126 126),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2051,Z7191,Z2051,Z2051⟩,⟨(R u87 Z2828 87),Z7834,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u107 Z556 107),(R (R (R Z4950 u62 62) u84 84) u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1460 u84 84) u90 90),Z6198,(R (R Z1460 u84 84) u90 90),(R (R Z1460 u84 84) u90 90)⟩,⟨(R u107 Z2233 107),(R Z7328 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u124 Z3093 124)⟩,⟨⟨Z756,(R (R Z5296 u62 62) u126 126),Z756,Z756⟩,⟨Z1621,(R Z6532 u64 64),Z1621,Z1621⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7434,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3462⟩,⟨⟨(R Z1064 u23 23),(R (R Z5504 u62 62) u126 126),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1874,Z6812,Z1874,Z1874⟩,⟨(R u113 Z2605 113),Z7689,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3880,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1126,(R (R Z5700 u62 62) u126 126),Z1126,Z1126⟩,⟨(R u109 Z1924 109),(R Z6862 u64 64),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2682 49),(R Z7740 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z4576,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u26 Z1329 26),(R (R Z5816 u62 62) u126 126),(R u26 Z1329 26),(R u26 Z1329 26)⟩,⟨Z2081,Z7248,Z2081,Z2081⟩,Z2877⟩,⟨⟨Z607,Z5023,Z607,Z607⟩,⟨Z1515,(R Z6276 u16 16),Z1515,Z1515⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z7362 u16 16),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,Z3211⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5372 u84 84),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1677 u88 88),Z6630,(R Z1677 u88 88),(R Z1677 u88 88)⟩,⟨(R u113 Z2507 113),Z7459,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3564⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z4116 u62 62) u126 126),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u87 Z1192 87),Z5732,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u70 Z1984 70),(R Z7064 u16 16),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨Z2757,Z7779,Z2757,Z2757⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z4676,(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨Z1392,(R (R Z5852 u62 62) u126 126),Z1392,Z1392⟩,⟨Z2155,(R Z7289 u64 64),Z2155,Z2155⟩,Z2942⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z5197 u84 84),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1576,Z6326,Z1576,Z1576⟩,⟨(R u109 Z2315 109),(R Z7383 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3263⟩,⟨⟨(R Z959 u23 23),(R Z5390 u84 84),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1775,(R Z6764 u16 16),Z1775,Z1775⟩,⟨(R u49 Z2523 49),Z7513,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4270 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1254,Z5760,Z1254,Z1254⟩,⟨Z2028,(R Z7173 u16 16),Z2028,Z2028⟩,⟨Z2795,Z7803,Z2795,Z2795⟩⟩,⟨⟨(R u78 Z503 78),Z4930,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u26 Z1416 26),Z6010,(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u43 Z2214 43),(R Z7310 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u107 Z3044 107)⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(R (R Z5266 u62 62) u126 126),(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨(R u87 Z1607 87),Z6406,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 Z2334 45),Z7402,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3328⟩,⟨⟨(R u24 Z1000 24),(R (R (R Z5417 u62 62) u84 84) u126 126),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1849,Z6788,Z1849,Z1849⟩,⟨(R u113 Z2557 113),Z7595,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3719⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z4484,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R u26 Z1312 26),Z5782,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2057,Z7196,Z2057,Z2057⟩,⟨Z2840,(R Z7842 u64 64),Z2840,Z2840⟩⟩,⟨⟨Z565,(R (R Z4964 u62 62) u126 126),Z565,Z565⟩,⟨Z1471,Z6228,Z1471,Z1471⟩,⟨(R u107 Z2237 107),(R Z7343 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u124 Z3097 124)⟩,⟨⟨Z773,(R (R Z5308 u62 62) u126 126),Z773,Z773⟩,⟨(R u24 Z1636 24),Z6564,(R u24 Z1636 24),(R u24 Z1636 24)⟩,⟨(R Z2456 u64 64),Z7442,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3467⟩,⟨⟨(R u87 Z1072 87),Z5656,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1878,Z6840,Z1878,Z1878⟩,⟨(R u113 Z2617 113),Z7697,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3884,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u70 Z1131 70),Z5708,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1939,(R Z6873 u64 64),Z1939,Z1939⟩,⟨(R u113 Z2708 113),(R Z7758 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z4592,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1371,Z5828,Z1371,Z1371⟩,⟨Z2089,Z7255,Z2089,Z2089⟩,Z2887⟩,⟨⟨Z611,Z5031,Z611,Z611⟩,⟨Z1519,(R (R Z6290 u16 16) u64 64),Z1519,Z1519⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z7366 u16 16),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5376 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6668,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2511 113),Z7466,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4196,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R (R u87 Z1196 87) u88 88),Z5739,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R u70 Z1988 70),Z7073,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2770,Z7784,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4702 u62 62) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1397,(R (R Z5862 u62 62) u126 126),Z1397,Z1397⟩,⟨Z2178,(R Z7296 u16 16),Z2178,Z2178⟩,(R (R Z2997 u90 90) u126 126)⟩,⟨⟨(R u109 Z660 109),(R Z5204 u84 84),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1584,Z6334,Z1584,Z1584⟩,⟨(R u109 Z2320 109),(R (R Z7387 u16 16) u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3298⟩,⟨⟨(R u87 Z981 87),(R Z5396 u84 84),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1781,(R Z6769 u16 16),Z1781,Z1781⟩,⟨(R u49 Z2527 49),Z7532,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4292 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1293,(R (R Z5766 u62 62) u126 126),Z1293,Z1293⟩,⟨Z2038,(R Z7178 u16 16),Z2038,Z2038⟩,⟨Z2816,Z7808,Z2816,Z2816⟩⟩,⟨⟨(R u43 Z522 43),(R Z4940 u84 84),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u26 Z1424 26),(R Z6108 u16 16),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u43 Z2224 43),(R Z7318 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u124 Z3082 124)⟩,⟨⟨(R u78 Z720 78),Z5271,(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1611,Z6430,Z1611,Z1611⟩,⟨(R u109 Z2360 109),(R Z7410 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3359⟩,⟨⟨Z1004,(R (R Z5471 u62 62) u126 126),Z1004,Z1004⟩,⟨Z1859,Z6796,Z1859,Z1859⟩,⟨(R u49 Z2576 49),Z7600,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3758⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),Z4512,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨(R u26 Z1316 26),Z5789,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u8 Z2062 8),Z7206,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2846,(R Z7848 u64 64),Z2846,Z2846⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z5000 u62 62) u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1493,(R Z6238 u16 16),Z1493,Z1493⟩,⟨(R u107 Z2241 107),(R Z7348 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u124 Z3101 124)⟩,⟨⟨(R u78 Z804 78),(R Z5352 u84 84),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1655,Z6580,Z1655,Z1655⟩,⟨(R (R Z2460 u16 16) u64 64),Z7447,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3496⟩,⟨⟨Z1093,(R (R Z5661 u62 62) u126 126),Z1093,Z1093⟩,⟨Z1882,Z6844,Z1882,Z1882⟩,⟨(R Z2650 u60 60),(R Z7704 u64 64),(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3825,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1100,Z5671,Z1100,Z1100⟩,⟨Z1887,Z6851,Z1887,Z1887⟩,⟨Z2660,Z7728,Z2660,Z2660⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),(R (R Z4548 u62 62) u126 126),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u26 Z1321 26),Z5801,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u8 Z2067 8),(R Z7226 u64 64),(R u8 Z2067 8),(R u8 Z2067 8)⟩,(R u24 Z2859 24)⟩,⟨⟨Z594,(R (R Z5010 u62 62) u126 126),Z594,Z594⟩,⟨Z1503,(R Z6254 u16 16),Z1503,Z1503⟩,⟨(R u43 Z2249 43),(R Z7353 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u78 Z815 78),(R Z5362 u84 84),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1664,(R Z6597 u64 64),Z1664,Z1664⟩,⟨Z2483,(R Z7452 u64 64),Z2483,Z2483⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4074,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z1185 87),(R (R Z5715 u62 62) u126 126),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R Z1969 u6 6),(R Z7057 u16 16),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u113 Z2719 113),Z7771,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u87 Z342 87),Z4632,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1384,(R (R Z5841 u62 62) u126 126),Z1384,Z1384⟩,⟨(R Z2100 u72 72),Z7263,(R Z2100 u72 72),(R Z2100 u72 72)⟩,(R Z2892 u88 88)⟩,⟨⟨Z616,Z5041,Z616,Z616⟩,⟨(R u78 Z1548 78),Z6306,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u45 Z2308 45),(R Z7372 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3250⟩,⟨⟨(R (R Z930 u84 84) u90 90),(R Z5382 u84 84),(R (R Z930 u84 84) u90 90),(R (R Z930 u84 84) u90 90)⟩,⟨Z1756,(R Z6708 u64 64),Z1756,Z1756⟩,⟨(R u113 Z2516 113),Z7479,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4232,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 (R u8 Z1215 8) 24),Z5746,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z2017,Z7138,Z2017,Z2017⟩,⟨(R Z2781 u126 126),Z7791,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u26 Z473 26),(R (R Z4715 u62 62) u126 126),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1409,(R Z5966 u16 16),Z1409,Z1409⟩,⟨Z2203,(R Z7301 u16 16),Z2203,Z2203⟩,(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z5248,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R u87 Z1600 87),(R Z6348 u64 64),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2325 109),(R Z7392 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3314 u126 126)⟩,⟨⟨Z992,(R Z5404 u84 84),Z992,Z992⟩,⟨(R u107 Z1818 107),(R Z6774 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2550 113),(R Z7538 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3682⟩⟩,⟨⟨⟨Z141,Z4344,Z141,Z141⟩,⟨(R Z1304 u90 90),(R (R Z5772 u62 62) u126 126),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2048,(R Z7186 u16 16),Z2048,Z2048⟩,⟨Z2821,(R Z7817 u64 64),Z2821,Z2821⟩⟩,⟨⟨(R u107 Z548 107),(R Z4945 u84 84),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u124 Z1446 124),Z6182,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u107 Z2229 107),(R Z7324 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u124 Z3090 124)⟩,⟨⟨(R Z749 u16 16),(R (R Z5283 u62 62) u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u87 Z1616 87),Z6502,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7419,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3437⟩,⟨⟨Z1009,Z5494,Z1009,Z1009⟩,⟨Z1869,(R Z6805 u64 64),Z1869,Z1869⟩,⟨(R u113 Z2602 113),Z7628,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1108 24),(R (R Z5691 u62 62) u126 126),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u45 Z1898 45),Z6856,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u124 Z2668 124),Z7735,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u65 Z233 65),Z4568,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1325 26),(R (R Z5809 u62 62) u126 126),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2077,Z7244,Z2077,Z2077⟩,Z2871⟩,⟨⟨Z602,Z5016,Z602,Z602⟩,⟨Z1510,(R Z6270 u16 16),Z1510,Z1510⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z7359 u16 16),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5368 u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1673 u88 88),Z6622,(R Z1673 u88 88),(R Z1673 u88 88)⟩,⟨(R u49 Z2495 49),Z7456,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4104,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 Z1189 87),(R (R Z5723 u62 62) u126 126),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u70 Z1979 70),(R Z7061 u16 16),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2734,Z7776,Z2734,Z2734⟩⟩,⟨⟨(R Z348 u72 72),Z4660,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1389,Z5846,Z1389,Z1389⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7282 u64 64),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u113 Z2930 113)⟩,⟨⟨(R u45 Z634 45),Z5050,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1572,Z6314,Z1572,Z1572⟩,⟨(R u45 Z2312 45),(R Z7379 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3260⟩,⟨⟨Z936,(R Z5386 u84 84),Z936,Z936⟩,⟨Z1771,Z6754,Z1771,Z1771⟩,⟨(R u113 Z2520 113),(R Z7485 u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4248 u62 62) u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 (R u8 Z1220 8) 24),Z5756,(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨Z2022,(R Z7144 u64 64),Z2022,Z2022⟩,⟨(R Z2785 u126 126),(R Z7796 u64 64),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u78 Z496 78),(R (R Z4732 u62 62) u126 126),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1413,Z5992,Z1413,Z1413⟩,⟨(R u43 Z2210 43),(R Z7305 u16 16),(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u78 Z709 78),Z5258,(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1604,Z6378,Z1604,Z1604⟩,⟨Z2329,(R (R Z7396 u16 16) u64 64),Z2329,Z2329⟩,Z3324⟩,⟨⟨(R u24 Z996 24),(R Z5411 u84 84),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u107 Z1830 107),Z6783,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2554 113),Z7584,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3707⟩⟩,⟨⟨⟨Z165,Z4368,Z165,Z165⟩,⟨(R u26 Z1309 26),Z5778,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u8 Z2053 8),Z7192,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R u87 Z2831 87),(R Z7836 u64 64),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4951 u84 84),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1466,Z6200,Z1466,Z1466⟩,⟨(R u107 Z2234 107),(R Z7329 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u124 Z3094 124)⟩,⟨⟨Z758,(R (R Z5301 u62 62) u126 126),Z758,Z758⟩,⟨Z1625,Z6540,Z1625,Z1625⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7435,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3463⟩,⟨⟨(R Z1065 u23 23),(R (R Z5508 u62 62) u126 126),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1875,Z6833,Z1875,Z1875⟩,⟨(R u113 Z2613 113),Z7693,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3881,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u70 Z1127 70),Z5701,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R u109 Z1925 109),Z6869,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2688 49),(R Z7747 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(R (R Z4582 u62 62) u126 126),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R u26 Z1330 26),Z5818,(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2083,Z7249,Z2083,Z2083⟩,Z2878⟩,⟨⟨Z608,Z5024,Z608,Z608⟩,⟨Z1516,(R Z6278 u16 16),Z1516,Z1516⟩,⟨(R u107 Z2275 107),(R Z7363 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5373 u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6654,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2508 113),(R Z7460 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4118,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z1193 87),Z5734,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u70 Z1985 70),(R Z7065 u16 16),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R Z2759 u62 62),(R Z7781 u64 64),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),(R (R Z4686 u62 62) u126 126),(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨Z1393,(R (R Z5855 u62 62) u126 126),Z1393,Z1393⟩,⟨Z2175,(R Z7292 u64 64),Z2175,Z2175⟩,Z2946⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z5198 u84 84),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1578,Z6328,Z1578,Z1578⟩,⟨(R u109 Z2316 109),(R Z7384 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u124 Z3295 124)⟩,⟨⟨Z960,(R Z5392 u84 84),Z960,Z960⟩,⟨Z1778,(R Z6765 u16 16),Z1778,Z1778⟩,⟨(R u49 Z2524 49),Z7525,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4274 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u26 Z1255 26),Z5761,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2029,(R Z7174 u16 16),Z2029,Z2029⟩,⟨(R Z2809 u23 23),Z7805,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R Z509 u90 90),Z4932,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1418,Z6012,Z1418,Z1418⟩,⟨(R u43 Z2221 43),(R Z7311 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z5267,(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1608,Z6410,Z1608,Z1608⟩,⟨(R u109 Z2356 109),Z7405,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3339⟩,⟨⟨(R u24 Z1001 24),Z5450,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1850,Z6789,Z1850,Z1850⟩,⟨(R u113 Z2558 113),(R Z7596 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3721⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4496,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u26 Z1313 26),(R (R Z5784 u62 62) u126 126),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u8 Z2058 8),Z7198,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2841,Z7843,Z2841,Z2841⟩⟩,⟨⟨Z567,Z4992,Z567,Z567⟩,⟨Z1477,(R Z6232 u64 64),Z1477,Z1477⟩,⟨(R u107 Z2238 107),(R Z7344 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u124 Z3098 124)⟩,⟨⟨Z774,Z5309,Z774,Z774⟩,⟨(R (R Z1648 u16 16) u64 64),Z6572,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R Z2457 u16 16),(R Z7443 u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3488⟩,⟨⟨Z1077,Z5657,Z1077,Z1077⟩,⟨Z1879,Z6841,Z1879,Z1879⟩,⟨Z2626,Z7700,Z2626,Z2626⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3885,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u70 Z1138 70),Z5710,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z1943,(R Z6877 u64 64),Z1943,Z1943⟩,⟨(R u113 Z2712 113),Z7759,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),Z4604,(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨Z1377,(R (R Z5830 u62 62) u126 126),Z1377,Z1377⟩,⟨Z2092,(R Z7256 u64 64),Z2092,Z2092⟩,(R Z2888 u88 88)⟩,⟨⟨Z612,Z5032,Z612,Z612⟩,⟨(R u26 Z1520 26),(R (R Z6292 u16 16) u64 64),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u45 Z2299 45),(R Z7367 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3237⟩,⟨⟨Z883,(R Z5377 u84 84),Z883,Z883⟩,⟨Z1731,(R Z6670 u64 64),Z1731,Z1731⟩,⟨(R u113 Z2512 113),(R Z7467 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3578⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4206,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R (R u87 Z1197 87) u88 88),(R (R Z5741 u62 62) u126 126),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u70 Z1989 70),(R Z7081 u64 64),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2772,(R Z7786 u64 64),Z2772,Z2772⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4704 u62 62) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1401,(R (R Z5864 u62 62) u126 126),Z1401,Z1401⟩,⟨Z2195,(R Z7297 u16 16),Z2195,Z2195⟩,Z2999⟩,⟨⟨(R u109 Z663 109),(R (R (R Z5206 u62 62) u84 84) u126 126),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1585,Z6336,Z1585,Z1585⟩,⟨(R u109 Z2321 109),(R Z7388 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3299⟩,⟨⟨Z982,(R Z5398 u84 84),Z982,Z982⟩,⟨Z1782,(R Z6770 u16 16),Z1782,Z1782⟩,⟨(R u49 Z2528 49),Z7533,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4296 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1296,Z5767,Z1296,Z1296⟩,⟨Z2043,(R Z7179 u16 16),Z2043,Z2043⟩,⟨(R u87 Z2817 87),Z7809,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4941 u84 84),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u26 Z1425 26),Z6136,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u43 Z2225 43),(R (R Z7319 u16 16) u64 64),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u124 Z3083 124)⟩,⟨⟨Z724,Z5273,Z724,Z724⟩,⟨(R u87 Z1612 87),Z6434,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7412,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3399⟩,⟨⟨Z1005,(R (R Z5479 u62 62) u126 126),Z1005,Z1005⟩,⟨Z1862,Z6797,Z1862,Z1862⟩,⟨(R u49 Z2579 49),Z7601,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3759⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u84 84),Z4516,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨(R u26 Z1317 26),Z5791,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2063,Z7217,Z2063,Z2063⟩,⟨(R u24 Z2847 24),(R Z7850 u64 64),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R Z588 u16 16),Z5001,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1496,(R Z6242 u16 16),Z1496,Z1496⟩,⟨(R u43 Z2243 43),(R Z7349 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u124 Z3102 124)⟩,⟨⟨(R u78 Z806 78),(R Z5353 u84 84),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1657,Z6584,Z1657,Z1657⟩,⟨Z2479,Z7448,Z2479,Z2479⟩,Z3498⟩,⟨⟨Z1095,Z5662,Z1095,Z1095⟩,⟨Z1883,Z6845,Z1883,Z1883⟩,⟨Z2651,Z7708,Z2651,Z2651⟩,Z3817⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30236 ok30236)
