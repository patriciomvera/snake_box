import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s28937 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441009) (lf 57349) (lf 57349)) (node (lf 15637749927) (lf 7600977379558972555294) (lf 15637749927) (lf 15637749927)) (node (lf 8412670172896167502018) (lf 7674584199774221926408) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676901) (lf 1153052357631524902) (lf 15906676901) (lf 15906676901))) (node (node (lf 110512261111943) (lf 878301994572759086) (lf 110512261111943) (lf 110512261111943)) (node (lf 105015105904807) (lf 8265069182209072152622) (lf 105015105904807) (lf 105015105904807)) (node (lf 1062963875027697860) (lf 1044925280483049484) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1144045712696983758) (lf 9002857885863061717048) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 82814444134824463330082835) (lf 864777999537930270) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 101717107957927) (lf 9371954909019137376334) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704470204565) (lf 8707691943194918322190) (lf 134704470204565) (lf 134704470204565)) (node (lf 9445881521099734106334) (lf 8781695128555888640080) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 4228112399) (lf 7084333434206809341976) (lf 4228112399) (lf 4228112399)) (node (lf 4362592303) (lf 1062965521945559082) (lf 4362592303) (lf 4362592303)) (node (lf 1663131) (lf 8707628904894762926116) (lf 1663131) (lf 1663131)) (lf 3506477))) (node (node (node (lf 1335443) (lf 3383707) (lf 1335443) (lf 1335443)) (node (lf 783720904639398026) (lf 7084369471799921393704) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 40136939708425) (lf 7010564463514253410312) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 7674692304856976687146) (lf 15503777959) (lf 15503777959))) (node (node (lf 2885787659) (lf 918844288233209928) (lf 2885787659) (lf 2885787659)) (node (lf 12953428113) (lf 112162400469046) (lf 12953428113) (lf 12953428113)) (node (lf 131405532717199) (lf 1062942977795899404) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846332147) (lf 9003056044246666379320) (lf 16846332147) (lf 16846332147))) (node (node (lf 954846693886673028) (lf 11543904300) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9076626847213796245654) (lf 950360685572194312) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2023641) (lf 6789140490831622602772) (lf 2023641) (lf 2023641)) (lf 3227907)) (node (node (lf 319523) (lf 109961363914776) (lf 319523) (lf 319523)) (node (lf 106115691372719) (lf 1062965522885083192) (lf 106115691372719) (lf 106115691372719)) (node (lf 778271) (lf 7010609514903689986084) (lf 778271) (lf 778271)) (lf 3547567))) (node (node (node (lf 13221568645) (lf 13087408248) (lf 13221568645) (lf 13221568645)) (node (lf 11068532865973856010252) (lf 95669054717996) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 128107132035269) (lf 7674701293364533772296) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449976939) (lf 9003074050948594499626) (lf 7449976939) (lf 7449976939))) (node (node (lf 43433863667727) (lf 13826023502) (lf 43433863667727) (lf 43433863667727)) (node (lf 1089971177395601554) (lf 8265069192104676802624) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 6510223437) (lf 1044938474622779404) (lf 6510223437) (lf 6510223437)) (node (lf 8121147507) (lf 8560226102284798001212) (lf 8121147507) (lf 8121147507))) (node (node (lf 3825410069) (lf 1008916277358231624) (lf 3825410069) (lf 3825410069)) (node (lf 8120705081) (lf 129756532932620) (lf 8120705081) (lf 8120705081)) (node (lf 5973385241) (lf 8707691946493453205524) (lf 5973385241) (lf 5973385241)) (lf 3293453)) (node (node (lf 1026913085091496068) (lf 10201530392) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 4362592313) (lf 140751649931332) (lf 4362592313) (lf 4362592313)) (node (lf 106994141370981130044981282) (lf 9003056033251550101540) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3539279))) (node (node (node (lf 11208417415) (lf 918841536971112478) (lf 11208417415) (lf 11208417415)) (node (lf 61027123585067) (lf 819750797746552878) (lf 61027123585067) (lf 61027123585067)) (node (lf 13758980235) (lf 738668406630367244) (lf 13758980235) (lf 13758980235)) (node (lf 130307900154029) (lf 8707718984583891894322) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 113810124955787) (lf 1597560) (lf 113810124955787) (lf 113810124955787)) (node (lf 7852204053) (lf 116561655005256) (lf 7852204053) (lf 7852204053)) (node (lf 1008921229187940496) (lf 140753058463756) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 13872496542763149099064) (lf 8707800055974254477374) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1269787) (lf 17046831230) (lf 1269787) (lf 1269787)) (node (lf 105565532782744) (lf 950373881590972452) (lf 105565532782744) (lf 105565532782744)) (node (lf 1007709) (lf 1153055654958497812) (lf 1007709) (lf 1007709)) (lf 3277089)) (node (node (lf 31338833174565) (lf 7527091324072197799966) (lf 31338833174565) (lf 31338833174565)) (node (lf 1630403) (lf 846751500762972168) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 9002839861568947552294) (lf 1876069) (lf 1876069)) (lf 3473761)))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (node (lf 101716168319113) (lf 113260301500446) (lf 101716168319113) (lf 101716168319113)) (node (lf 8412670172895966150788) (lf 6936723444023752441864) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9003074085041038983332) (lf 7010564482205951082538) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 110511187370117) (lf 107214061633582) (lf 110511187370117) (lf 110511187370117)) (node (lf 131403384971407) (lf 9371900848231422787630) (lf 131403384971407) (lf 131403384971407)) (node (lf 1695823) (lf 765703198936973324) (lf 1695823) (lf 1695823)) (node (lf 1144045712428351662) (lf 9002866893062316474424) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1220629) (lf 1008893187614048286) (lf 1220629) (lf 1220629)) (node (lf 105015777091735) (lf 123159530176596) (lf 105015777091735) (lf 105015777091735)) (node (lf 9002984002601856041108) (lf 8707709957593427836942) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9408965512754617893054) (lf 1153055658985029712) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 999903581552459926) (lf 7084369463003828371480) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 35738356211743) (lf 140752455024682) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510321749) (lf 6789203550022498926628) (lf 6510321749) (lf 6510321749)) (lf 3408183))) (node (node (node (lf 872488965) (lf 3506559) (lf 872488965) (lf 872488965)) (node (lf 1053937981793255562) (lf 864783495485456424) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 57729259970569) (lf 7674674271766769500168) (lf 57729259970569) (lf 57729259970569)) (node (lf 8121032745) (lf 1153024870108856362) (lf 8121032745) (lf 8121032745))) (node (node (lf 13624270987) (lf 13423108168) (lf 13624270987) (lf 13624270987)) (node (lf 105564794618000) (lf 123157516910646) (lf 105564794618000) (lf 105564794618000)) (node (lf 8781650092566125297806) (lf 846774590507466764) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9224480056519836713138) (lf 1153052358839484472) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3691241495) (lf 1008906381753581622) (lf 3691241495) (lf 3691241495)) (node (lf 4362543159) (lf 140751649439752) (lf 4362543159) (lf 4362543159)) (node (lf 1728663) (lf 6567806583544469602324) (lf 1728663) (lf 1728663)) (lf 3482023)) (node (node (lf 1400995) (lf 918817894920978456) (lf 1400995) (lf 1400995)) (node (lf 140200686117039) (lf 1044951124644003900) (lf 140200686117039) (lf 140200686117039)) (node (lf 1826975) (lf 8707709969688055742500) (lf 1826975) (lf 1826975)) (lf 3342661))) (node (node (node (lf 1105927) (lf 139648916652158) (lf 1105927) (lf 1105927)) (node (lf 130303739125925) (lf 900814491527741484) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107668971721) (lf 7674728314962298044424) (lf 128107668971721) (lf 128107668971721)) (node (lf 16846266603) (lf 6936804531906789441586) (lf 16846266603) (lf 16846266603))) (node (node (lf 9961593105864873598986) (lf 116561319755860) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 7852204083) (lf 954868682172563520) (lf 7852204083) (lf 7852204083)) (node (lf 114912858316945) (lf 140750105313292) (lf 114912858316945) (lf 114912858316945)) (node (lf 17114783987) (lf 8707908141265799938108) (lf 17114783987) (lf 17114783987))) (node (node (lf 84122774184073) (lf 927853683088670796) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737953443865) (lf 950352989393338382) (lf 35737953443865) (lf 35737953443865)) (node (lf 8120901705) (lf 7231970434992514236436) (lf 8120901705) (lf 8120901705)) (lf 3244303)) (node (node (lf 88859811120685952419553314) (lf 7084306415907579953182) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12953575613) (lf 1071972723750453328) (lf 12953575613) (lf 12953575613)) (node (lf 1876163) (lf 1153051257985663012) (lf 1876163) (lf 1876163)) (lf 3490133))) (node (node (node (lf 40134926082057) (lf 13087522846) (lf 40134926082057) (lf 40134926082057)) (node (lf 61026049777679) (lf 8265006131814288850990) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928820162629) (lf 828743699054886924) (lf 59928820162629) (lf 59928820162629)) (node (lf 1067481769849749676) (lf 1153029268692303922) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 6420178585566483398790) (lf 17047249022) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 7852040213) (lf 13422755912) (lf 7852040213) (lf 7852040213)) (node (lf 1990867) (lf 140753863868428) (lf 1990867) (lf 1990867)) (node (lf 17114816747) (lf 1153051259730493502) (lf 17114816747) (lf 17114816747))) (node (node (lf 1269899) (lf 711652312061558808) (lf 1269899) (lf 1269899)) (node (lf 4228276267) (lf 950352991003951142) (lf 4228276267) (lf 4228276267)) (node (lf 1007643) (lf 7231871364596804927524) (lf 1007643) (lf 1007643)) (lf 3309861)) (node (node (lf 57728185999399) (lf 7379562407478526738462) (lf 57728185999399) (lf 57728185999399)) (node (lf 46734143692805) (lf 1062924286097981448) (lf 46734143692805) (lf 46734143692805)) (node (lf 7047258149) (lf 8560136018197622521894) (lf 7047258149) (lf 7047258149)) (lf 3195235)))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (node (lf 15637881001) (lf 123155906297886) (lf 15637881001) (lf 15637881001)) (node (lf 15503794375) (lf 8707610875103090622472) (lf 15503794375) (lf 15503794375)) (node (lf 7449927719) (lf 6936804527508742930474) (lf 7449927719) (lf 7449927719))) (node (node (lf 110512261243017) (lf 900827140072210486) (lf 110512261243017) (lf 110512261243017)) (node (lf 11745468585) (lf 11677925422) (lf 11745468585) (lf 11745468585)) (node (lf 100949364644900102929465358) (lf 1062940778772611084) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7315726417) (lf 8707746009480191049784) (lf 7315726417) (lf 7315726417))) (node (node (lf 5704425477) (lf 783718703803252776) (lf 5704425477) (lf 5704425477)) (node (lf 105015642841255) (lf 139652204838996) (lf 105015642841255) (lf 105015642841255)) (node (lf 974937) (lf 1153025967741452302) (lf 974937) (lf 974937)) (node (lf 141304291655872) (lf 1153052362329145452) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 4362330137) (lf 100065759117336) (lf 4362330137) (lf 4362330137)) (node (lf 4228309023) (lf 1062965522482430002) (lf 4228309023) (lf 4228309023)) (node (lf 15101305037) (lf 9002812838871671652388) (lf 15101305037) (lf 15101305037)) (lf 3391803))) (node (node (node (lf 1409392645) (lf 89620802043934) (lf 1409392645) (lf 1409392645)) (node (lf 59926403964965) (lf 109962437656616) (lf 59926403964965) (lf 59926403964965)) (node (lf 99135754527527676485877768) (lf 1153022668803866632) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 128108474212521) (lf 9002893906963499352106) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1206988890263601156) (lf 954875284275494988) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 3691405331) (lf 139650191573046) (lf 3691405331) (lf 3691405331)) (node (lf 44535523156041) (lf 882806686598234124) (lf 44535523156041) (lf 44535523156041)) (node (lf 8121131093) (lf 8707718990081450033212) (lf 8121131093) (lf 8121131093))) (node (node (lf 12282175639) (lf 918839886764146752) (lf 12282175639) (lf 12282175639)) (node (lf 35737953558569) (lf 116010422517772) (lf 35737953558569) (lf 35737953558569)) (node (lf 2023623) (lf 1153014973027663892) (lf 2023623) (lf 2023623)) (lf 3211529)) (node (node (lf 6778363941) (lf 8265069170114444247064) (lf 6778363941) (lf 6778363941)) (node (lf 140200551833759) (lf 140751649865788) (lf 140200551833759) (lf 140200551833759)) (node (lf 141302345441489) (lf 8560145024297365651492) (lf 141302345441489) (lf 141302345441489)) (lf 3457353))) (node (node (node (lf 2617368583) (lf 1008895936929988632) (lf 2617368583) (lf 2617368583)) (node (lf 15906349229) (lf 116559775957036) (lf 15906349229) (lf 15906349229)) (node (lf 7969930299079227113608) (lf 8781587002582412951560) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040943819) (lf 9002839868166017318962) (lf 16040943819) (lf 16040943819))) (node (node (lf 113809185431691) (lf 1144030866671910996) (lf 113809185431691) (lf 113809185431691)) (node (lf 3422855189) (lf 12885884992) (lf 3422855189) (lf 3422855189)) (node (lf 123709085556937) (lf 1062957271447273484) (lf 123709085556937) (lf 123709085556937)) (node (lf 16577781943) (lf 8781713131959281877052) (lf 16577781943) (lf 16577781943))) (node (node (lf 119309428007061) (lf 113259362320462) (lf 119309428007061) (lf 119309428007061)) (node (lf 106115288719529) (lf 950360686377500692) (lf 106115288719529) (lf 106115288719529)) (node (lf 14564368585) (lf 1153024868632461332) (lf 14564368585) (lf 14564368585)) (lf 3375385)) (node (node (lf 100617059377319) (lf 92369580261406) (lf 100617059377319) (lf 100617059377319)) (node (lf 17248559295) (lf 140753327874156) (lf 17248559295) (lf 17248559295)) (node (lf 1892547) (lf 8707628905994274553894) (lf 1892547) (lf 1892547)) (lf 3424599))) (node (node (node (lf 79791760605869319544422404) (lf 878297596123529256) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11745452175) (lf 7527172397661583638574) (lf 11745452175) (lf 11745452175)) (node (lf 100344827939109294114947140) (lf 747687700647411724) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8523735119) (lf 1153051258925187122) (lf 8523735119) (lf 8523735119))) (node (node (lf 7600842271574514024582) (lf 864774701003046936) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11363716797751540088852) (lf 116561923440716) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 64327135043605) (lf 8707601871202370748430) (lf 64327135043605) (lf 64327135043605)) (node (lf 14093884496544902398014) (lf 8707800059272789360708) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14832607381) (lf 7084306412609045069848) (lf 14832607381) (lf 14832607381)) (node (lf 1548349) (lf 140751649685542) (lf 1548349) (lf 1548349)) (node (lf 1810635) (lf 8781397866791225835556) (lf 1810635) (lf 1810635)) (lf 3227943)) (node (node (lf 57727112224777) (lf 864777997927317534) (lf 57727112224777) (lf 57727112224777)) (node (lf 97926681115943859833552900) (lf 6272559592575707807752) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564517) (lf 8560145025396877279270) (lf 7852564517) (lf 7852564517)) (lf 3309929)))) (node (node (node (node (lf 1597575) (lf 3187075) (lf 1597575) (lf 1597575)) (node (lf 25841543503883) (lf 94569274638376) (lf 25841543503883) (lf 25841543503883)) (node (lf 8486430125394151096454) (lf 7674611221371986198536) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257831) (lf 9002839863767970807850) (lf 15638257831) (lf 15638257831))) (node (node (lf 7379454317793297612932) (lf 105564055994432) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11745435793) (lf 105565330604086) (lf 11745435793) (lf 11745435793)) (node (lf 131405666967751) (lf 846770192460890124) (lf 131405666967751) (lf 131405666967751)) (node (lf 202317388120144) (lf 8707800052675719594040) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 10268876933) (lf 927833891879370792) (lf 10268876933) (lf 10268876933)) (node (lf 105015642742935) (lf 116007603634184) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038938879508502) (lf 1153049057485979662) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3162371)) (node (node (lf 158333969612824) (lf 7527172385566955733016) (lf 158333969612824) (lf 158333969612824)) (node (lf 8523341855) (lf 140752455090226) (lf 8523341855) (lf 8523341855)) (node (lf 1810637) (lf 8707691955289546227748) (lf 1810637) (lf 1810637)) (lf 3440961))) (node (node (node (lf 4630683653) (lf 109964250185800) (lf 4630683653) (lf 4630683653)) (node (lf 33538124849165) (lf 116559507521576) (lf 33538124849165) (lf 33538124849165)) (node (lf 110514274869385) (lf 8560136001704948105224) (lf 110514274869385) (lf 110514274869385)) (node (lf 1049465172316979368) (lf 1153035865225297962) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9887797121270128132100) (lf 13691543628) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 100067571941522) (lf 109964048269376) (lf 100067571941522) (lf 100067571941522)) (node (lf 5436465225) (lf 140749836845068) (lf 5436465225) (lf 5436465225)) (node (lf 134706416615636) (lf 8560172059089269456956) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 12282224791) (lf 12886081600) (lf 12282224791) (lf 12282224791)) (node (lf 66524279136297) (lf 122608297689100) (lf 66524279136297) (lf 66524279136297)) (node (lf 1777753) (lf 8707664924895688933396) (lf 1777753) (lf 1777753)) (lf 3326217)) (node (node (lf 125905424130181) (lf 116558433779736) (lf 125905424130181) (lf 125905424130181)) (node (lf 1144019871287656606) (lf 950373883738456132) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1153045214564942032) (lf 8560226089090658467876) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3408207))) (node (node (node (lf 13355786375) (lf 13087473688) (lf 13355786375) (lf 13355786375)) (node (lf 34637770743847) (lf 7084369475098456277038) (lf 34637770743847) (lf 34637770743847)) (node (lf 8560262142083443753096) (lf 1153049057083326472) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9224444023324234301610) (lf 8707709977384637136946) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 96217938927759) (lf 15033172035) (lf 96217938927759) (lf 96217938927759)) (node (lf 4094107669) (lf 918844283200045128) (lf 4094107669) (lf 4094107669)) (node (lf 1008921229322191048) (lf 1098992666072973324) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 13872496543863466164280) (lf 1153055657642852412) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 972878684850667668) (lf 123154966970464) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 105565532897448) (lf 1098959680724262932) (lf 105565532897448) (lf 105565532897448)) (node (lf 14564270233) (lf 9003056024455457079316) (lf 14564270233) (lf 14564270233)) (lf 3473695)) (node (node (lf 8486285992611741450374) (lf 8264925058224903012382) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 17248559289) (lf 666607512983797768) (lf 17248559289) (lf 17248559289)) (node (lf 1925283) (lf 6936804525309719674918) (lf 1925283) (lf 1925283)) (lf 3318163))) (node (node (node (lf 92918464454791) (lf 13087604776) (lf 92918464454791) (lf 92918464454791)) (node (lf 16040452263) (lf 7600977388355065577518) (lf 16040452263) (lf 16040452263)) (node (lf 130306155323589) (lf 846766893925957644) (lf 130306155323589) (lf 130306155323589)) (node (lf 140203773485263) (lf 7231970454783723536440) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14026940553) (lf 83572548370456) (lf 14026940553) (lf 14026940553)) (node (lf 93694038668630720082395158) (lf 139651667968076) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 102762974708232082422267924) (lf 6789167509130851991566) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 141304358985919) (lf 1153051260133146692) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 14765490330) (lf 8264898033328603856920) (lf 14765490330) (lf 14765490330)) (node (lf 12953559213) (lf 950363986388828202) (lf 12953559213) (lf 12953559213)) (node (lf 1728715) (lf 6936741473815424745508) (lf 1728715) (lf 1728715)) (lf 3195179)) (node (node (lf 92919941079177) (lf 8265042151815214858270) (lf 92919941079177) (lf 92919941079177)) (node (lf 125908377215173) (lf 1153002877594271752) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241477) (lf 8560226090190170095654) (lf 15638241477) (lf 15638241477)) (lf 3342701))))) (node (node (node (node (node (lf 90117) (lf 3457393) (lf 90117) (lf 90117)) (node (lf 12416524453) (lf 7822338308443889827870) (lf 12416524453) (lf 12416524453)) (node (lf 7822338331541218279556) (lf 8560027915313891016712) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547845) (lf 1153055656166457382) (lf 16443547845) (lf 16443547845))) (node (node (lf 84122371432581) (lf 1008901984982138926) (lf 84122371432581) (lf 84122371432581)) (node (lf 96218744414351) (lf 113261375242286) (lf 96218744414351) (lf 96218744414351)) (node (lf 1062970472298815690) (lf 1062939679260966924) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1144045712696983726) (lf 1153024871048380472) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 12013707411) (lf 900806796556959774) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957911) (lf 13825409102) (lf 101717107957911) (lf 101717107957911)) (node (lf 9003002018649834406084) (lf 1153022669206519822) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9445881521099733975230) (lf 1153049061915164752) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 86441664369572064459407374) (lf 8264925054926368129048) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362592287) (lf 1071972721200316458) (lf 4362592287) (lf 4362592287)) (node (lf 2056347) (lf 8781415881189735350308) (lf 2056347) (lf 2056347)) (lf 3375413))) (node (node (node (lf 1597587) (lf 3408255) (lf 1597587) (lf 1597587)) (node (lf 1053937981860438178) (lf 819747499211669544) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 57729259986953) (lf 7674647250169005228040) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 8560136020396645777450) (lf 1908841) (lf 1908841))) (node (node (lf 2885804043) (lf 927851487487967304) (lf 2885804043) (lf 2885804043)) (node (lf 12953395345) (lf 113261912113206) (lf 12953395345) (lf 12953395345)) (node (lf 131405532684431) (lf 1071950177184858124) (lf 131405532684431) (lf 131405532684431)) (node (lf 16443662515) (lf 1153049060304551992) (lf 16443662515) (lf 16443662515))) (node (node (lf 1237015) (lf 819750799357165614) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 950363984107126792) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777815) (lf 6936714443421567451156) (lf 1777815) (lf 1777815)) (lf 3252619)) (node (node (lf 352291) (lf 9371846792941266337816) (lf 352291) (lf 352291)) (node (lf 106115691372703) (lf 1098994319904112696) (lf 106115691372703) (lf 106115691372703)) (node (lf 1843423) (lf 7231970443788607258660) (lf 1843423) (lf 1843423)) (lf 3178821))) (node (node (node (lf 11074183301) (lf 1335440) (lf 11074183301) (lf 11074183301)) (node (lf 11611234469) (lf 100067101294636) (lf 11611234469) (lf 11611234469)) (node (lf 114912455598217) (lf 8560145008904202862600) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315742763) (lf 1153051258388316202) (lf 7315742763) (lf 7315742763))) (node (node (lf 9961448981879698046982) (lf 1008922875703066708) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 4094107699) (lf 927847084408291392) (lf 4094107699) (lf 4094107699)) (node (lf 6510223433) (lf 1062952873400696844) (lf 6510223433) (lf 6510223433)) (node (lf 8523817079) (lf 8707800054874742849596) (lf 8523817079) (lf 8523817079))) (node (node (lf 31337759285257) (lf 109960827437128) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825541145) (lf 134154579509260) (lf 3825541145) (lf 3825541145)) (node (lf 6510288969) (lf 9002839851673342902292) (lf 6510288969) (lf 6510288969)) (lf 3326221)) (node (node (lf 1026915284114751620) (lf 1143997876692516888) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4362575929) (lf 1044951125986181200) (lf 4362575929) (lf 4362575929)) (node (lf 1892581) (lf 1153049058962374692) (lf 1892581) (lf 1892581)) (lf 3375445))) (node (node (node (lf 13356032135) (lf 1008913529518686238) (lf 13356032135) (lf 13356032135)) (node (lf 61026049810447) (lf 100067235512366) (lf 61026049810447) (lf 61026049810447)) (node (lf 13893197963) (lf 765690004797243404) (lf 13893197963) (lf 13893197963)) (node (lf 130307497500845) (lf 9002866889763781591090) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 96217938911367) (lf 139648916504696) (lf 96217938911367) (lf 96217938911367)) (node (lf 4093943829) (lf 1008916275747618888) (lf 4093943829) (lf 4093943829)) (node (lf 696403) (lf 1071986461069115404) (lf 696403) (lf 696403)) (node (lf 2056315) (lf 9003056047545201262654) (lf 2056315) (lf 2056315))) (node (node (lf 253979) (lf 6198817661073102192664) (lf 253979) (lf 253979)) (node (lf 4228358195) (lf 1098994318561935396) (lf 4228358195) (lf 4228358195)) (node (lf 761883) (lf 6272640672762163413028) (lf 761883) (lf 761883)) (lf 3178789)) (node (node (lf 22542605918217) (lf 8264961087021922041886) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663171) (lf 882780298318807048) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 1153022670817132582) (lf 7315726437) (lf 7315726437)) (lf 3490145)))) (node (node (node (node (lf 1138821) (lf 3375481) (lf 1138821) (lf 1138821)) (node (lf 128105521160357) (lf 954849990474891294) (lf 128105521160357) (lf 128105521160357)) (node (lf 1630279) (lf 7010510420318724866056) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 8707664936990316838954) (lf 1892455) (lf 1892455))) (node (node (lf 92919001391241) (lf 11678277678) (lf 92919001391241) (lf 92919001391241)) (node (lf 105015105872015) (lf 1008901982096457774) (lf 105015105872015) (lf 105015105872015)) (node (lf 61028331806735) (lf 828753594659684364) (lf 61028331806735) (lf 61028331806735)) (node (lf 7449976937) (lf 1153025970560024632) (lf 7449976937) (lf 7449976937))) (node (node (lf 46730922074131) (lf 86871083253790) (lf 46730922074131) (lf 46730922074131)) (node (lf 135802505339063) (lf 9371954912317672259668) (lf 135802505339063) (lf 135802505339063)) (node (lf 9003002017000365523092) (lf 8781496933888400261134) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141304358772929) (lf 9003074085033454960744) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 999903581552459918) (lf 7379517368183718068248) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 35738356146207) (lf 950360688390766642) (lf 35738356146207) (lf 35738356146207)) (node (lf 6510321741) (lf 6936777502612443775012) (lf 6510321741) (lf 6510321741)) (lf 3424567))) (node (node (node (lf 1409359877) (lf 3539327) (lf 1409359877) (lf 1409359877)) (node (lf 1417261) (lf 105564391079976) (lf 1417261) (lf 1417261)) (node (lf 57729796874249) (lf 8560117987306438590472) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047028777) (lf 8707718980185845383210) (lf 7047028777) (lf 7047028777))) (node (node (lf 11476885643) (lf 13423370312) (lf 11476885643) (lf 11476885643)) (node (lf 105564794585232) (lf 9371954895824997842998) (lf 105564794585232) (lf 105564794585232)) (node (lf 8781650092566125265038) (lf 1062947375842476044) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2007157) (lf 1153055657374416952) (lf 2007157) (lf 2007157))) (node (node (lf 10268893331) (lf 12214992950) (lf 10268893331) (lf 10268893331)) (node (lf 3825655849) (lf 140752454746120) (lf 3825655849) (lf 3825655849)) (node (lf 1827015) (lf 6789167512429386874900) (lf 1827015) (lf 1827015)) (lf 3514795)) (node (node (lf 1466531) (lf 112160387203096) (lf 1466531) (lf 1466531)) (node (lf 140200686117023) (lf 1062965523153518652) (lf 140200686117023) (lf 140200686117023)) (node (lf 1843297) (lf 8781496945983028166692) (lf 1843297) (lf 1843297)) (lf 3375433))) (node (node (node (lf 1006706695) (lf 139651064135806) (lf 1006706695) (lf 1006706695)) (node (lf 130304812884139) (lf 109962706092076) (lf 130304812884139) (lf 130304812884139)) (node (lf 119311039013001) (lf 1153029265873731592) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906726091) (lf 8560118010396182773810) (lf 15906726091) (lf 15906726091))) (node (node (lf 9961593105864873598982) (lf 14228414548) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 4094058533) (lf 116561118134336) (lf 4094058533) (lf 4094058533)) (node (lf 123709085573321) (lf 936853181466918924) (lf 123709085573321) (lf 123709085573321)) (node (lf 16577880247) (lf 8781695117560772362300) (lf 16577880247) (lf 16577880247))) (node (node (lf 101715094462613) (lf 1008918476381487180) (lf 101715094462613) (lf 101715094462613)) (node (lf 66524816023593) (lf 140751649488910) (lf 66524816023593) (lf 66524816023593)) (node (lf 5973286937) (lf 8560136008302017871892) (lf 5973286937) (lf 5973286937)) (lf 3260687)) (node (node (lf 88859811084653856798556166) (lf 7379454321087469649950) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 141300197744829) (lf 140751650029648) (lf 141300197744829) (lf 141300197744829)) (node (lf 1876131) (lf 1153055656032239652) (lf 1876131) (lf 1876131)) (lf 3539285))) (node (node (node (lf 9740061028098481635332) (lf 1144003926154002462) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 61027123585039) (lf 864786794020339758) (lf 61027123585039) (lf 61027123585039)) (node (lf 44535388872717) (lf 846758097832804364) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307833036972) (lf 8560226096787239862322) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 7600842263877932630150) (lf 711652313672171544) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11363464596172407341076) (lf 139651399532616) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 1728659) (lf 6125057700878335901710) (lf 1728659) (lf 1728659)) (node (lf 139654823035114) (lf 1153052359242137662) (lf 139654823035114) (lf 139654823035114))) (node (node (lf 10671579283) (lf 86871619387416) (lf 10671579283) (lf 10671579283)) (node (lf 11584834534455200006170) (lf 950362886608748582) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 104576584825608356753915930) (lf 7674593222366639472676) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3326245)) (node (node (lf 57727112241161) (lf 7527136360068471586846) (lf 57727112241161) (lf 57727112241161)) (node (lf 97926090784102505085681668) (lf 140746615259144) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315693637) (lf 8707709970787567370278) (lf 7315693637) (lf 7315693637)) (lf 3309923)))) (node (node (node (node (lf 1138823) (lf 3473785) (lf 1138823) (lf 1138823)) (node (lf 15637749897) (lf 10604183582) (lf 15637749897) (lf 15637749897)) (node (lf 13490512007) (lf 1153012773199069192) (lf 13490512007) (lf 13490512007)) (node (lf 16040927463) (lf 7231952432688632627242) (lf 16040927463) (lf 16040927463))) (node (node (lf 6198790635083801870468) (lf 954870335600754742) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12953444525) (lf 1144009971320422446) (lf 12953444525) (lf 12953444525)) (node (lf 100949364644900102929432590) (lf 140748628738060) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 202317522370664) (lf 9002893914660080746552) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 10268876947) (lf 864783497096069160) (lf 10268876947) (lf 10268876947)) (node (lf 105015642841239) (lf 15033368672) (lf 105015642841239) (lf 105015642841239)) (node (lf 974919) (lf 1153029266276384782) (lf 974919) (lf 974919)) (node (lf 141304291655872) (lf 1153055660864077932) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 6509813785) (lf 9371765728147973521432) (lf 6509813785) (lf 6509813785)) (node (lf 8523341879) (lf 1098994319501459506) (lf 8523341879) (lf 8523341879)) (node (lf 1843421) (lf 1153019372147982372) (lf 1843421) (lf 1843421)) (lf 3350935))) (node (node (node (lf 2483134469) (lf 107212988088350) (lf 2483134469) (lf 2483134469)) (node (lf 33538124898317) (lf 918826691014000680) (lf 33538124898317) (lf 33538124898317)) (node (lf 99135754527527676485861384) (lf 7010609499510527197192) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 128108541542600) (lf 1153029268155433002) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1207006482449645572) (lf 1008918479804039244) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 7717969971) (lf 7527172407557188288576) (lf 7717969971) (lf 7717969971)) (node (lf 53331750412365) (lf 1044936275599491084) (lf 53331750412365) (lf 53331750412365)) (node (lf 134706416615636) (lf 9002866895261339729980) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10671546515) (lf 927847086018904128) (lf 10671546515) (lf 10671546515)) (node (lf 35737953558553) (lf 116010825220108) (lf 35737953558553) (lf 35737953558553)) (node (lf 1630359) (lf 6789203541226405904404) (lf 1630359) (lf 1630359)) (lf 3227913)) (node (node (lf 88255274378863047984037892) (lf 113259898847256) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 140200551768223) (lf 140752455172156) (lf 140200551768223) (lf 140200551768223)) (node (lf 9445746397716005191888) (lf 8707718976887310499876) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3391821))) (node (node (node (lf 9597689991) (lf 89620399194136) (lf 9597689991) (lf 9597689991)) (node (lf 130304812884133) (lf 123156845821996) (lf 130304812884133) (lf 130304812884133)) (node (lf 8560226109437932765320) (lf 9002947931467330224136) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040943787) (lf 1153022671622438962) (lf 16040943787) (lf 16040943787))) (node (node (lf 87420906365063) (lf 123158389522528) (lf 87420906365063) (lf 87420906365063)) (node (lf 7852154917) (lf 139650862661696) (lf 7852154917) (lf 7852154917)) (node (lf 114912724066449) (lf 140750642249740) (lf 114912724066449) (lf 114912724066449)) (node (lf 1144050111280365750) (lf 9003074060844199149628) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 119309428007049) (lf 13825605710) (lf 119309428007049) (lf 119309428007049)) (node (lf 106115288719513) (lf 950367283447365652) (lf 106115288719513) (lf 106115288719513)) (node (lf 14564368537) (lf 1153025968144105492) (lf 14564368537) (lf 14564368537)) (lf 3473689)) (node (node (lf 127005875314855) (lf 94568603549726) (lf 127005875314855) (lf 127005875314855)) (node (lf 12953559225) (lf 1099009165123027054) (lf 12953559225) (lf 12953559225)) (node (lf 1892515) (lf 1153014974235623462) (lf 1892515) (lf 1892515)) (lf 3490135))) (node (node (node (lf 9740205152083657170950) (lf 878301994170105896) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 16040452267) (lf 7600959373956556062766) (lf 16040452267) (lf 16040452267)) (node (lf 114912724082885) (lf 765702099425329164) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523735087) (lf 1153052358436831282) (lf 8523735087) (lf 8523735087))) (node (node (lf 9731956873) (lf 900803498022076440) (lf 9731956873) (lf 9731956873)) (node (lf 1499191) (lf 123158993305676) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632900) (lf 1153011674090078222) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 14093884496544365527102) (lf 1153035866970128452) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12617728148) (lf 7379454317788934766616) (lf 12617728148) (lf 12617728148)) (node (lf 532541) (lf 950357389318963242) (lf 532541) (lf 532541)) (node (lf 2056413) (lf 1153012775078117412) (lf 2056413) (lf 2056413)) (lf 3309863)) (node (node (lf 57728185999369) (lf 105563719991326) (lf 57728185999369) (lf 57728185999369)) (node (lf 117111747322053) (lf 6936642379230459625480) (lf 117111747322053) (lf 117111747322053)) (node (lf 6778560549) (lf 9002866883166711824422) (lf 6778560549) (lf 6778560549)) (lf 3342697)))) (node (node (node (node (lf 1204363) (lf 3219847) (lf 1204363) (lf 1204363)) (node (lf 58827026571307) (lf 7084333443002902364200) (lf 58827026571307) (lf 58827026571307)) (node (lf 1646665) (lf 8560054936911655288840) (lf 1646665) (lf 1646665)) (node (lf 16040911047) (lf 1153022671085568042) (lf 16040911047) (lf 16040911047))) (node (node (lf 7379454317793767399558) (lf 12886237248) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 12953444497) (lf 9371810780636921724982) (lf 12953444497) (lf 12953444497)) (node (lf 114912858267791) (lf 855777391849848844) (lf 114912858267791) (lf 114912858267791)) (node (lf 1990771) (lf 1153035866164822072) (lf 1990771) (lf 1990771))) (node (node (lf 14295441557) (lf 1008898685172187176) (lf 14295441557) (lf 14295441557)) (node (lf 7010591510958326464662) (lf 950340894362599432) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777875) (lf 1153051256509267982) (lf 1777875) (lf 1777875)) (lf 3187075)) (node (node (lf 158336117096472) (lf 7822320290746845429784) (lf 158336117096472) (lf 158336117096472)) (node (lf 69823216672815) (lf 950362887816708152) (lf 69823216672815) (lf 69823216672815)) (node (lf 794719) (lf 8781478931584518651940) (lf 794719) (lf 794719)) (lf 3473729))) (node (node (node (lf 4630814725) (lf 112163273441356) (lf 4630814725) (lf 4630814725)) (node (lf 59927477723173) (lf 1008898683561574440) (lf 59927477723173) (lf 59927477723173)) (node (lf 114912455614601) (lf 8707709954294892953608) (lf 114912455614601) (lf 114912455614601)) (node (lf 128108541313192) (lf 8707908131370195288106) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 1207006484530044932) (lf 13691805772) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 133053122240674) (lf 8265060184905422045248) (lf 133053122240674) (lf 133053122240674)) (node (lf 6510223439) (lf 855787287454646284) (lf 6510223439) (lf 6510223439)) (node (lf 134706416615636) (lf 8707746011679214305340) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 12282159239) (lf 1144019868133081152) (lf 12282159239) (lf 12282159239)) (node (lf 66524279136281) (lf 116011630624780) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510288981) (lf 9002812830075578630164) (lf 6510288981) (lf 6510288981)) (lf 3178765)) (node (node (lf 774711505958748292) (lf 9371900836136794882072) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1144019871287591070) (lf 1044951125180874820) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1153045214564909264) (lf 8707800041680603316260) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3440975))) (node (node (node (lf 10134610055) (lf 864780749256523806) (lf 10134610055) (lf 10134610055)) (node (lf 25841409253391) (lf 7379517380278345973806) (lf 25841409253391) (lf 25841409253391)) (node (lf 5302231115) (lf 9003074032256896827400) (lf 5302231115) (lf 5302231115)) (node (lf 1941613) (lf 8781496953679609561138) (lf 1941613) (lf 1941613))) (node (node (lf 113810124972175) (lf 15033983072) (lf 113810124972175) (lf 113810124972175)) (node (lf 7852236857) (lf 112163608428616) (lf 7852236857) (lf 7852236857)) (node (lf 941365585509941392) (lf 140751447654412) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 13872496543863466033208) (lf 7674728344649111994430) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 7969822186296669536392) (lf 15033565280) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105565532897432) (lf 950352990869733412) (lf 105565532897432) (lf 105565532897432)) (node (lf 1008925627771322520) (lf 1153049057888632852) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3490079)) (node (node (lf 8486322021408760414342) (lf 95668115193886) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1153027620231151800) (lf 738665108095467528) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990851) (lf 7010591501604692099110) (lf 1990851) (lf 1990851)) (lf 3375457))) (node (node (node (lf 110510650499207) (lf 11544059948) (lf 110510650499207) (lf 110510650499207)) (node (lf 12819226767) (lf 8265060175009817395246) (lf 12819226767) (lf 12819226767)) (node (lf 130306960629957) (lf 855774093314916364) (lf 130306960629957) (lf 130306960629957)) (node (lf 140203773452495) (lf 8560136028093227171896) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 114358941237384) (lf 10201727000) (lf 114358941237384) (lf 114358941237384)) (node (lf 93696104730989123407855654) (lf 116562057658446) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134704738771141) (lf 6936741461720796839950) (lf 134704738771141) (lf 134704738771141)) (node (lf 141304358953151) (lf 1153052359644790852) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 120958896783508) (lf 756688308335345688) (lf 120958896783508) (lf 120958896783508)) (node (lf 12886450348) (lf 950367284923760682) (lf 12886450348) (lf 12886450348)) (node (lf 2056403) (lf 7010528450110397169700) (lf 2056403) (lf 2056403)) (lf 3244331)) (node (node (lf 128104447402149) (lf 900806794946347038) (lf 128104447402149) (lf 128104447402149)) (node (lf 117111478853765) (lf 6936714436824497684488) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241445) (lf 1153035864956862502) (lf 15638241445) (lf 15638241445)) (lf 3285391))))) (node (node (node (node (node (lf 90119) (lf 3482023) (lf 90119) (lf 90119)) (node (lf 11342749833) (lf 8265060166213724373022) (lf 11342749833) (lf 11342749833)) (node (lf 8412634141899923931268) (lf 8707601867903835865096) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547813) (lf 6789203553321033809962) (lf 16443547813) (lf 16443547813))) (node (node (lf 92918464454789) (lf 1008913530592428078) (lf 92918464454789) (lf 92918464454789)) (node (lf 105015105904783) (lf 954858786567913518) (lf 105015105904783) (lf 105015105904783)) (node (lf 1062970472097464516) (lf 1071946878649925644) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1076488969238724782) (lf 8560145035292481929272) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 12013723795) (lf 918821195066474526) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669491) (lf 1144027563506466894) (lf 135802102669491) (lf 135802102669491)) (node (lf 8117540287063797563540) (lf 7231970431693979353102) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9445881521099197104318) (lf 1153051260938453072) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 105014032031887) (lf 783709906099617816) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523358271) (lf 1098994318964588586) (lf 8523358271) (lf 8523358271)) (node (lf 9224371956932425629850) (lf 9002776810074652622884) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3391797))) (node (node (node (lf 7158066364012550996100) (lf 3441023) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8633859947400709554314) (lf 100066832859176) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729796874309) (lf 1153019370268934152) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258185) (lf 8707709972986590625834) (lf 7047258185) (lf 7047258185))) (node (node (lf 10403045515) (lf 1008916278633300040) (lf 10403045515) (lf 10403045515)) (node (lf 105564794618024) (lf 954863184614424630) (lf 105564794618024) (lf 105564794618024)) (node (lf 8781650092566125297862) (lf 140748897206284) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577880243) (lf 9003074058645175894072) (lf 16577880243) (lf 16577880243))) (node (node (lf 2080579607) (lf 900815592649981998) (lf 2080579607) (lf 2080579607)) (node (lf 9076653868811560468630) (lf 950373879711924232) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728711) (lf 9002749779680795328532) (lf 1728711) (lf 1728711)) (lf 3293443)) (node (node (lf 1351843) (lf 7600977376260437671960) (lf 1351843) (lf 1351843)) (node (lf 140200686117047) (lf 140752455139384) (lf 140200686117047) (lf 140200686117047)) (node (lf 1827023) (lf 7674692301558441803812) (lf 1827023) (lf 1827023)) (lf 3195205))) (node (node (node (lf 13221666949) (lf 1179715) (lf 13221666949) (lf 13221666949)) (node (lf 12684992683) (lf 105564659515436) (lf 12684992683) (lf 12684992683)) (node (lf 128107668906181) (lf 8707718961494147710984) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449960491) (lf 1153052357899960362) (lf 7449960491) (lf 7449960491))) (node (node (lf 9961593097067773902854) (lf 1008922877850550356) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 3825623077) (lf 113262583201856) (lf 3825623077) (lf 3825623077)) (node (lf 114912858317001) (lf 1071960072789655564) (lf 114912858317001) (lf 114912858317001)) (node (lf 8121147447) (lf 8781587031169715273788) (lf 8121147447) (lf 8121147447))) (node (node (lf 3825410057) (lf 13422952520) (lf 3825410057) (lf 3825410057)) (node (lf 8120639529) (lf 17181597708) (lf 8120639529) (lf 8120639529)) (node (lf 8120967257) (lf 1153022669609173012) (lf 8120967257) (lf 8120967257)) (lf 3162383)) (node (node (lf 30239724216359) (lf 139648178307096) (lf 30239724216359) (lf 30239724216359)) (node (lf 1441187619047702584) (lf 1062965524495695952) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925349) (lf 8781713118765142343716) (lf 1925349) (lf 1925349)) (lf 3391829))) (node (node (node (lf 7305658333200028598407) (lf 107212987891742) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 34637770711055) (lf 9371765740242601426990) (lf 34637770711055) (lf 34637770711055)) (node (lf 8634004080183119200394) (lf 846754799297871884) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 130307833233612) (lf 1153025970157371442) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 113810124955783) (lf 139651063988344) (lf 113810124955783) (lf 113810124955783)) (node (lf 7852236837) (lf 123158724870216) (lf 7852236837) (lf 7852236837)) (node (lf 1745107) (lf 1099008059235991564) (lf 1745107) (lf 1745107)) (node (lf 1040507) (lf 1153049060707205182) (lf 1040507) (lf 1040507))) (node (node (lf 1302683) (lf 7084261376612771282968) (lf 1302683) (lf 1302683)) (node (lf 4228358187) (lf 140751649669156) (lf 4228358187) (lf 4228358187)) (node (lf 1007699) (lf 6936723459416915230756) (lf 1007699) (lf 1007699)) (lf 3195173)) (node (node (lf 57727112241189) (lf 100066161770526) (lf 57727112241189) (lf 57727112241189)) (node (lf 1613893) (lf 936823494652559368) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 7010609516003201613862) (lf 7852597349) (lf 7852597349)) (lf 3514795)))) (node (node (node (node (lf 1204357) (lf 3408249) (lf 1204357) (lf 1204357)) (node (lf 128104447385737) (lf 116558836432926) (lf 128104447385737) (lf 128104447385737)) (node (lf 5302198343) (lf 7674593206973476683784) (lf 5302198343) (lf 5302198343)) (node (lf 7449944167) (lf 9002812842170206535722) (lf 7449944167) (lf 7449944167))) (node (node (lf 110511187435657) (lf 13087653934) (lf 110511187435657) (lf 110511187435657)) (node (lf 131404458746023) (lf 123156980039726) (lf 131404458746023) (lf 131404458746023)) (node (lf 100949364644900102929465414) (lf 846767993437601804) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449976913) (lf 7674728341350577111096) (lf 7449976913) (lf 7449976913))) (node (node (lf 5704425491) (lf 10604380190) (lf 5704425491) (lf 5704425491)) (node (lf 101717107859607) (lf 14228062292) (lf 101717107859607) (lf 101717107859607)) (node (lf 778329) (lf 1153024868229808142) (lf 778329) (lf 778329)) (node (lf 17249059040) (lf 1153051262549065832) (lf 17249059040) (lf 17249059040))) (node (node (lf 999903581552427150) (lf 7527091320773662916632) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 69823350956079) (lf 950367285460631602) (lf 69823350956079) (lf 69823350956079)) (node (lf 6241820749) (lf 8707664933691781955620) (lf 6241820749) (lf 6241820749)) (lf 3506487))) (node (node (node (lf 2483101701) (lf 89620399390744) (lf 2483101701) (lf 2483101701)) (node (lf 33538124898341) (lf 7527172394363048755240) (lf 33538124898341) (lf 33538124898341)) (node (lf 99135754527527676485877828) (lf 8707691939896383438856) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66527500509225) (lf 9002866885365735079978) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 13624500363) (lf 1144024267454660680) (lf 13624500363) (lf 13624500363)) (node (lf 105564660367504) (lf 12214796342) (lf 105564660367504) (lf 105564660367504)) (node (lf 8781650092016033906830) (lf 140749434142732) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 66528306159701) (lf 7231979464182001549372) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10671562903) (lf 1144014370574942262) (lf 10671562903) (lf 10671562903)) (node (lf 3825655833) (lf 116008409006092) (lf 3825655833) (lf 3825655833)) (node (lf 2023647) (lf 7231889370199221420052) (lf 2023647) (lf 2023647)) (lf 3547567)) (node (node (lf 1351717) (lf 9371864807339775852568) (lf 1351717) (lf 1351717)) (node (lf 105015642808479) (lf 1062972120223285308) (lf 105015642808479) (lf 105015642808479)) (node (lf 12986944728738600517712) (lf 9002857874867945439268) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3408201))) (node (node (node (lf 2617319431) (lf 878288798956634136) (lf 2617319431) (lf 2617319431)) (node (lf 12684992677) (lf 112161729380396) (lf 12684992677) (lf 12684992677)) (node (lf 128107132035209) (lf 8560226073697495678984) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726059) (lf 8707691962986127622194) (lf 15906726059) (lf 15906726059))) (node (node (lf 87420906365067) (lf 14228676692) (lf 87420906365067) (lf 87420906365067)) (node (lf 4094058517) (lf 1008911877701107776) (lf 4094058517) (lf 4094058517)) (node (lf 114912858284177) (lf 1062953972912341004) (lf 114912858284177) (lf 114912858284177)) (node (lf 17114783975) (lf 9003056046445689634876) (lf 17114783975) (lf 17114783975))) (node (node (lf 101715094446217) (lf 13691387980) (lf 101715094446217) (lf 101715094446217)) (node (lf 66524816023577) (lf 950350790772703252) (lf 66524816023577) (lf 66524816023577)) (node (lf 8120901657) (lf 8707709960891962720276) (lf 8120901657) (lf 8120901657)) (lf 3293455)) (node (node (lf 88859811120682653817520134) (lf 8264898036627138740254) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12953575609) (lf 1099008065611399276) (lf 12953575609) (lf 12953575609)) (node (lf 1925351) (lf 6789167522324991524902) (lf 1925351) (lf 1925351)) (lf 3359063))) (node (node (node (lf 9740205143286557491204) (lf 1144021518340046878) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11745452199) (lf 105564793733166) (lf 11745452199) (lf 11745452199)) (node (lf 59928820162573) (lf 1098959680723648524) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307430383788) (lf 9003056040948131495986) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 7600842271574581174410) (lf 756688309945958424) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 11363716799950966112292) (lf 8265069198701746569292) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 1744981) (lf 6936714440123032567822) (lf 1744981) (lf 1744981)) (node (lf 2089087) (lf 1153055657777070142) (lf 2089087) (lf 2089087))) (node (node (lf 10671579275) (lf 9371657641756916432920) (lf 10671579275) (lf 10671579275)) (node (lf 11585104751533025017898) (lf 950367284655325222) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1827037) (lf 8560036937906308562980) (lf 1827037) (lf 1827037)) (lf 3162407)) (node (node (lf 31338833158153) (lf 7822284265248361283614) (lf 31338833158153) (lf 31338833158153)) (node (lf 97926681079912863791333380) (lf 6936615357632695353352) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693605) (lf 8781496947082539794470) (lf 7315693605) (lf 7315693605)) (lf 3178857)))) (node (node (node (node (lf 1204359) (lf 3506553) (lf 1204359) (lf 1204359)) (node (lf 8560118005452542083208) (lf 139648580960286) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15503843527) (lf 6789167505832317108232) (lf 15503843527) (lf 15503843527)) (node (lf 16577798375) (lf 8560118005998136262698) (lf 16577798375) (lf 16577798375))) (node (node (lf 7379382255801213173892) (lf 12215148598) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11745468561) (lf 139649654702126) (lf 11745468561) (lf 11745468561)) (node (lf 131405666967755) (lf 801734195516096524) (lf 131405666967755) (lf 131405666967755)) (node (lf 202317522370640) (lf 1153029269094957112) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 117108257235091) (lf 900812294115098664) (lf 117108257235091) (lf 117108257235091)) (node (lf 135802505322675) (lf 139653010145376) (lf 135802505322675) (lf 135802505322675)) (node (lf 581655) (lf 1153035863346249742) (lf 581655) (lf 581655)) (node (lf 141304291655872) (lf 1153055660998295662) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 6510092319) (lf 864774699392434200) (lf 6510092319) (lf 6510092319)) (node (lf 4228243487) (lf 1098976173398679602) (lf 4228243487) (lf 4228243487)) (node (lf 14832804045) (lf 6936804524210208047140) (lf 14832804045) (lf 14832804045)) (lf 3375425))) (node (node (node (lf 4630618117) (lf 107214598701110) (lf 4630618117) (lf 4630618117)) (node (lf 59927477723179) (lf 112161460944936) (lf 59927477723179) (lf 59927477723179)) (node (lf 114912455614661) (lf 7231970428395444469768) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108541542568) (lf 8707800044979138199594) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 9887797121270128132100) (lf 112161125761100) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 417811) (lf 8265042170506912530496) (lf 417811) (lf 417811)) (node (lf 5436465229) (lf 1062950674377408524) (lf 5436465229) (lf 5436465229)) (node (lf 16443654372) (lf 1153025970828460092) (lf 16443654372) (lf 16443654372))) (node (node (lf 12282159251) (lf 1008911879311720512) (lf 12282159251) (lf 12282159251)) (node (lf 66524816023607) (lf 116011093688332) (lf 66524816023607) (lf 66524816023607)) (node (lf 2023575) (lf 6936777493816350752788) (lf 2023575) (lf 2023575)) (lf 3260681)) (node (node (lf 95119098552453) (lf 8265096191712208519192) (lf 95119098552453) (lf 95119098552453)) (node (lf 864796144030826654) (lf 950367286265937982) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1013431976714764496) (lf 1153025969217847332) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3457357))) (node (node (node (lf 10134560903) (lf 107212585238552) (lf 10134560903) (lf 10134560903)) (node (lf 1062952877763674276) (lf 11543707692) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8560262138234951729288) (lf 1153035862943596552) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846250155) (lf 7010609522600271380530) (lf 16846250155) (lf 16846250155))) (node (node (lf 96216999387271) (lf 15033172003) (lf 96216999387271) (lf 96216999387271)) (node (lf 7852154901) (lf 7600977402648716738632) (lf 7852154901) (lf 7852154901)) (node (lf 123709085556881) (lf 1044949469739221004) (lf 123709085556881) (lf 123709085556881)) (node (lf 66528306077753) (lf 1153051259596275772) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 828746454143238280) (lf 116557897203796) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 101717107875993) (lf 1044951121959649300) (lf 101717107875993) (lf 101717107875993)) (node (lf 15101272265) (lf 9002947938064399990804) (lf 15101272265) (lf 15101272265)) (lf 3490073)) (node (node (lf 6715398561535624495238) (lf 6715398556030482104350) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 141300197728441) (lf 140753864646772) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990891) (lf 7010564480006927826982) (lf 1990891) (lf 1990891)) (lf 3359067))) (node (node (node (lf 9740205152083657170948) (lf 900827139132686376) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 12819226791) (lf 8265042160611307880494) (lf 12819226791) (lf 12819226791)) (node (lf 130305886871749) (lf 801730896981164044) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449731119) (lf 1153055656971763762) (lf 7449731119) (lf 7449731119))) (node (node (lf 114908697059465) (lf 918817896531591192) (lf 114908697059465) (lf 114908697059465)) (node (lf 31339772796967) (lf 9371954907919625748556) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762089264516544363790356) (lf 6936723447322287325198) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 14093884494345342271550) (lf 8781695121958818873412) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 14765211796) (lf 7600815246673852039192) (lf 14765211796) (lf 14765211796)) (node (lf 499757) (lf 950360687853895722) (lf 499757) (lf 499757)) (node (lf 1810587) (lf 6567806592340562624548) (lf 1810587) (lf 1810587)) (lf 3326247)) (node (node (lf 11342766245) (lf 9371810767442782191646) (lf 11342766245) (lf 11342766245)) (node (lf 125907840344261) (lf 7674512142180183867400) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906709733) (lf 1153025969352065062) (lf 15906709733) (lf 15906709733)) (lf 3244397)))) (node (node (node (node (lf 1335435) (lf 3416479) (lf 1335435) (lf 1335435)) (node (lf 90068884478223274941366282) (lf 8264925063722461151272) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535120453701) (lf 8707628889501600137224) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911015) (lf 7010609518202224869418) (lf 16040911015) (lf 16040911015))) (node (node (lf 7379454317793767399556) (lf 13087801408) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 12953428137) (lf 7527172402059630149686) (lf 12953428137) (lf 12953428137)) (node (lf 131405666967695) (lf 936842186350477324) (lf 131405666967695) (lf 131405666967695)) (node (lf 7852679219) (lf 8707908139066776682552) (lf 7852679219) (lf 7852679219))) (node (node (lf 117108257235077) (lf 11275468840) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076653869361651925158) (lf 950352988990685192) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827033) (lf 1153052356020912142) (lf 1827033) (lf 1827033)) (lf 3195139)) (node (node (lf 158336117375006) (lf 8265042148516679974936) (lf 158336117375006) (lf 158336117375006)) (node (lf 69823216672799) (lf 950367285863284792) (lf 69823216672799) (lf 69823216672799)) (node (lf 778319) (lf 9002839860469435924516) (lf 778319) (lf 778319)) (lf 3506497))) (node (node (node (lf 10000343173) (lf 116561319952468) (lf 10000343173) (lf 10000343173)) (node (lf 59926403915789) (lf 123156577386536) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595147913) (lf 8781496930589865377800) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108407095464) (lf 9003056036550084984874) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 1171471) (lf 113260637388878) (lf 1171471) (lf 1171471)) (node (lf 1089971177395601554) (lf 918839885153534016) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 53331750395977) (lf 882808885621522444) (lf 53331750395977) (lf 53331750395977)) (node (lf 16443539668) (lf 8781532987974186729532) (lf 16443539668) (lf 16443539668))) (node (node (lf 1253401) (lf 918844284810657864) (lf 1253401) (lf 1253401)) (node (lf 4362543145) (lf 116012436029452) (lf 4362543145) (lf 4362543145)) (node (lf 5973385289) (lf 1153019371074240532) (lf 5973385289) (lf 5973385289)) (lf 3195149)) (node (node (lf 1026915284316102818) (lf 1008889887468552216) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1144019320927797406) (lf 1062965523690389572) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 843877) (lf 1153035864822644772) (lf 843877) (lf 843877)) (lf 3457359))) (node (node (node (lf 11208351879) (lf 878307491057238046) (lf 11208351879) (lf 11208351879)) (node (lf 61026049810471) (lf 7600878309163263246382) (lf 61026049810471) (lf 61026049810471)) (node (lf 13893214411) (lf 1153051256106614792) (lf 13893214411) (lf 13893214411)) (node (lf 7315497005) (lf 9002857882564526833714) (lf 7315497005) (lf 7315497005))) (node (node (lf 113811198713999) (lf 1144037461594194016) (lf 113811198713999) (lf 113811198713999)) (node (lf 3825508373) (lf 8265069196502723313736) (lf 3825508373) (lf 3825508373)) (node (lf 1008921229322190992) (lf 1062977062656868364) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 113643491687329514818043960) (lf 8707746012778725933118) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 972878684850667656) (lf 1144037460319125600) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 101717040758936) (lf 950357388916310052) (lf 101717040758936) (lf 101717040758936)) (node (lf 778333) (lf 9003074038853966594068) (lf 778333) (lf 778333)) (lf 3211553)) (node (node (lf 8486322024707295297670) (lf 9371729702649489375262) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 565315) (lf 765686706262343688) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 8560118003799113007142) (lf 1990819) (lf 1990819)) (lf 3408225))) (node (node (node (lf 92919001325703) (lf 13087637548) (lf 92919001325703) (lf 92919001325703)) (node (lf 16040583343) (lf 112161863598126) (lf 16040583343) (lf 16040583343)) (node (lf 8707854109071898132676) (lf 882795691481792524) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 140203773452463) (lf 8707709980683172020280) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1204243) (lf 756691608480841758) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 9371900865823608832078) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311307415701) (lf 1153014972625010702) (lf 119311307415701) (lf 119311307415701)) (node (lf 141304358887615) (lf 1153055658179723332) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 14765490324) (lf 92369177608216) (lf 14765490324) (lf 14765490324)) (node (lf 1564735) (lf 950373881993625642) (lf 1564735) (lf 1564735)) (node (lf 1728667) (lf 7674611236765148987428) (lf 1728667) (lf 1728667)) (lf 3309867)) (node (node (lf 12416524455) (lf 109961766567966) (lf 12416524455) (lf 12416524455)) (node (lf 117111747289221) (lf 7010501413119470108680) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443613413) (lf 1153049059096592422) (lf 16443613413) (lf 16443613413)) (lf 3375473))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3506545) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637749925) (lf 112160789856286) (lf 15637749925) (lf 15637749925)) (node (lf 8412670170696942895236) (lf 1153011673687425032) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369543845) (lf 6936777505910978658346) (lf 15369543845) (lf 15369543845))) (node (node (lf 92919001325701) (lf 95668451344430) (lf 92919001325701) (lf 92919001325701)) (node (lf 131404458746027) (lf 116559910174766) (lf 131404458746027) (lf 131404458746027)) (node (lf 1062970472298815684) (lf 140748494503948) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 1144045712696787118) (lf 8707718987882426777656) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 12013756563) (lf 927828394321231902) (lf 12013756563) (lf 12013756563)) (node (lf 105015777091751) (lf 1008922872817385556) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002018649834406036) (lf 8560136005003482988558) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9445881518900173848766) (lf 1153052360450097232) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 999886538786652302) (lf 95667712540696) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 35738356211759) (lf 140751649718314) (lf 35738356211759) (lf 35738356211759)) (node (lf 1810525) (lf 1153014974101405732) (lf 1810525) (lf 1810525)) (lf 3359031))) (node (node (node (lf 1089541) (lf 3473791) (lf 1089541) (lf 1089541)) (node (lf 1053936882281627786) (lf 7379562412976084877352) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 44535120437257) (lf 6936804508817045258248) (lf 44535120437257) (lf 44535120437257)) (node (lf 8121032777) (lf 8781496949281563050026) (lf 8121032777) (lf 8121032777))) (node (node (lf 11476787339) (lf 109964249989192) (lf 11476787339) (lf 11476787339)) (node (lf 95669055717520) (lf 116560447045686) (lf 95669055717520) (lf 95669055717520)) (node (lf 8191291231262545068174) (lf 828760191729549324) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846315699) (lf 1153051259327840312) (lf 16846315699) (lf 16846315699))) (node (node (lf 3691192343) (lf 11678122030) (lf 3691192343) (lf 3691192343)) (node (lf 1515577) (lf 1004417075240370184) (lf 1515577) (lf 1515577)) (node (lf 2023635) (lf 1153011674492731412) (lf 2023635) (lf 2023635)) (lf 3350935)) (node (node (lf 1368227) (lf 8265060162915189489688) (lf 1368227) (lf 1368227)) (node (lf 106115691307167) (lf 950367286131720252) (lf 106115691307167) (lf 106115691307167)) (node (lf 2089183) (lf 8560136017098110894116) (lf 2089183) (lf 2089183)) (lf 3227973))) (node (node (node (lf 13221798021) (lf 1597584) (lf 13221798021) (lf 13221798021)) (node (lf 15906218155) (lf 7527172396562072010796) (lf 15906218155) (lf 15906218155)) (node (lf 128106595131529) (lf 1153025967338799112) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040960235) (lf 1153055656434892842) (lf 16040960235) (lf 16040960235))) (node (node (lf 9961593105863866925062) (lf 116559172272212) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 3825623061) (lf 9371873836529263165504) (lf 3825623061) (lf 3825623061)) (node (lf 123709085573325) (lf 1098981670956531724) (lf 123709085573325) (lf 123709085573325)) (node (lf 8523800631) (lf 1153035866433257532) (lf 8523800631) (lf 8523800631))) (node (node (lf 84628054252196339615170568) (lf 1144024266179592264) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 8120639513) (lf 17181696012) (lf 8120639513) (lf 8120639513)) (node (lf 6510288921) (lf 7010609506107596963860) (lf 6510288921) (lf 6510288921)) (lf 3211535)) (node (node (lf 88858040197222780681601030) (lf 6420223629252828135454) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 106115691421881) (lf 1062972121565462608) (lf 106115691421881) (lf 106115691421881)) (node (lf 1990885) (lf 9003074047650059616292) (lf 1990885) (lf 1990885)) (lf 3473749))) (node (node (node (lf 1122313) (lf 10940039198) (lf 1122313) (lf 1122313)) (node (lf 61027123585063) (lf 7600923345159537033262) (lf 61027123585063) (lf 61027123585063)) (node (lf 1679437) (lf 1062927584632881164) (lf 1679437) (lf 1679437)) (node (lf 130307833233580) (lf 9002893911361545863218) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 113811198828687) (lf 17046986878) (lf 113811198828687) (lf 113811198828687)) (node (lf 7852236821) (lf 9371954905720602493000) (lf 7852236821) (lf 7852236821)) (node (lf 1728707) (lf 140753326931980) (lf 1728707) (lf 1728707)) (node (lf 17114816755) (lf 9003074061943710777406) (lf 17114816755) (lf 17114816755))) (node (node (lf 1269907) (lf 7379409281792660979736) (lf 1269907) (lf 1269907)) (node (lf 4094058539) (lf 140752454975524) (lf 4094058539) (lf 4094058539)) (node (lf 1007691) (lf 7010510435711887654948) (lf 1007691) (lf 1007691)) (lf 3227941)) (node (node (lf 31338833174537) (lf 9371765731446508404766) (lf 31338833174537) (lf 31338833174537)) (node (lf 46734412161093) (lf 1044909887320064008) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258181) (lf 7231970444888118886438) (lf 7047258181) (lf 7047258181)) (lf 3162467)))) (node (node (node (node (lf 1335429) (lf 3424633) (lf 1335429) (lf 1335429)) (node (lf 12416524425) (lf 1008893186003435550) (lf 12416524425) (lf 12416524425)) (node (lf 13893181639) (lf 8560036922513145774088) (lf 13893181639) (lf 13893181639)) (node (lf 7047274535) (lf 1153019372550635562) (lf 7047274535) (lf 7047274535))) (node (node (lf 110512261177481) (lf 1144009973803499566) (lf 110512261177481) (lf 110512261177481)) (node (lf 131403384938639) (lf 9371954891426951331886) (lf 131403384938639) (lf 131403384938639)) (node (lf 100948774286038799349235726) (lf 1044926379994693644) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449944145) (lf 8560172056890246201400) (lf 7449944145) (lf 7449944145))) (node (node (lf 5704458261) (lf 1144001176435408926) (lf 5704458261) (lf 5704458261)) (node (lf 135802102669479) (lf 1144030862041350228) (lf 135802102669479) (lf 135802102669479)) (node (lf 729159) (lf 9002866869972572291086) (lf 729159) (lf 729159)) (node (lf 17249059008) (lf 1153055660595642472) (lf 17249059008) (lf 17249059008))) (node (node (lf 8191210140077751713934) (lf 819738703118647320) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228309039) (lf 1044951123972915250) (lf 4228309039) (lf 4228309039)) (node (lf 15101305045) (lf 8781451909986754379812) (lf 15101305045) (lf 15101305045)) (lf 3359035))) (node (node (node (lf 4630585349) (lf 107212585435160) (lf 4630585349) (lf 4630585349)) (node (lf 24741897609229) (lf 8265042157312772997160) (lf 24741897609229) (lf 24741897609229)) (node (lf 99135164195684672269221896) (lf 9002839845076273135624) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 108807751456828358694338600) (lf 1153025969620500522) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 909820593553129611) (lf 927853686511222860) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 450611) (lf 1144014369366933558) (lf 450611) (lf 450611)) (node (lf 1712209) (lf 846777889042399244) (lf 1712209) (lf 1712209)) (node (lf 8121131123) (lf 8560145037491505184828) (lf 8121131123) (lf 8121131123))) (node (node (lf 10268893319) (lf 900825488254632000) (lf 10268893319) (lf 10268893319)) (node (lf 8120639543) (lf 116009885581324) (lf 8120639543) (lf 8120639543)) (node (lf 1826967) (lf 9002776801278559600660) (lf 1826967) (lf 1826967)) (lf 3178761)) (node (node (lf 3020234789) (lf 7822347312344609701912) (lf 3020234789) (lf 3020234789)) (node (lf 140200551833775) (lf 1098994320172548156) (lf 140200551833775) (lf 140200551833775)) (node (lf 141302345474257) (lf 1153024869706203172) (lf 141302345474257) (lf 141302345474257)) (lf 3424585))) (node (node (node (lf 4764803079) (lf 900827138058944536) (lf 4764803079) (lf 4764803079)) (node (lf 15906218149) (lf 113261241024556) (lf 15906218149) (lf 15906218149)) (node (lf 8560262142083443769540) (lf 8707800026287440527368) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16846282987) (lf 8781478939281100046386) (lf 16846282987) (lf 16846282987))) (node (node (lf 96216999387275) (lf 1144030864524427348) (lf 96216999387275) (lf 96216999387275)) (node (lf 7852236851) (lf 123158187999296) (lf 7852236851) (lf 7852236851)) (node (lf 123709085573265) (lf 140750239547404) (lf 123709085573265) (lf 123709085573265)) (node (lf 17114783927) (lf 1153049060572987452) (lf 17114783927) (lf 17114783927))) (node (node (lf 119307280490633) (lf 1008919575893114958) (lf 119307280490633) (lf 119307280490633)) (node (lf 66524279021593) (lf 950352989795991572) (lf 66524279021593) (lf 66524279021593)) (node (lf 15101272277) (lf 9002857866071852417044) (lf 15101272277) (lf 15101272277)) (lf 3391763)) (node (node (lf 88859811120685952352403462) (lf 756691606870229022) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 141300197744825) (lf 140753327775852) (lf 141300197744825) (lf 141300197744825)) (node (lf 1990887) (lf 6936741474914936373286) (lf 1990887) (lf 1990887)) (lf 3408215))) (node (node (node (lf 9740205152082650513412) (lf 783718705078321192) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12819226795) (lf 9371810776238875213870) (lf 12819226795) (lf 12819226795)) (node (lf 59928551661581) (lf 140747420631052) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 9003074055346641010738) (lf 1957999) (lf 1957999))) (node (node (lf 7600842271574581174406) (lf 783709907710230552) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 11363716799950966112276) (lf 113263388508236) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 64327403610181) (lf 8560027918612425900046) (lf 64327403610181) (lf 64327403610181)) (node (lf 14093884496544902529118) (lf 8560226106682844512324) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12684845205) (lf 6715371531134182948888) (lf 12684845205) (lf 12684845205)) (node (lf 11585104751533025017882) (lf 950373881725190182) (lf 11585104751533025017882) (lf 11585104751533025017882)) (node (lf 1810643) (lf 8707610890496253411364) (lf 1810643) (lf 1810643)) (lf 3211559)) (node (node (lf 57728185999397) (lf 8265006123018195828766) (lf 57728185999397) (lf 57728185999397)) (node (lf 97926681115941660810297348) (lf 7674485120582419595272) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564549) (lf 1153024869840420902) (lf 7852564549) (lf 7852564549)) (lf 3211625)))) (node (node (node (node (lf 1335431) (lf 3539321) (lf 1335431) (lf 1335431)) (node (lf 3154485291) (lf 774711502937882664) (lf 3154485291) (lf 3154485291)) (node (lf 13893165191) (lf 6936741458422261956616) (lf 13893165191) (lf 13893165191)) (node (lf 15638257863) (lf 8707691958588081111082) (lf 15638257863) (lf 15638257863))) (node (node (lf 7379454313395251101828) (lf 13087719478) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12953444521) (lf 864791192066850870) (lf 12953444521) (lf 12953444521)) (node (lf 114912858300559) (lf 828755793682972684) (lf 114912858300559) (lf 114912858300559)) (node (lf 202317522337872) (lf 8560226100085774745656) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 14295408787) (lf 918826692624613416) (lf 14295408787) (lf 14295408787)) (node (lf 100617327796375) (lf 17046683768) (lf 100617327796375) (lf 100617327796375)) (node (lf 974871) (lf 9003056021156922195982) (lf 974871) (lf 974871)) (lf 17248813248)) (node (node (lf 6510092313) (lf 105563317338136) (lf 6510092313) (lf 6510092313)) (node (lf 8523341871) (lf 140751649783858) (lf 8523341871) (lf 8523341871)) (node (lf 1810645) (lf 8560118002699601379364) (lf 1810645) (lf 1810645)) (lf 3408193))) (node (node (node (lf 2483200005) (lf 105564056191040) (lf 2483200005) (lf 2483200005)) (node (lf 59926403964941) (lf 954855488033030184) (lf 59926403964941) (lf 59926403964941)) (node (lf 128106595147973) (lf 7674692286165279014920) (lf 128106595147973) (lf 128106595147973)) (node (lf 1049465172316979368) (lf 9002947950159027896362) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1207006484530044938) (lf 112163273244748) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 133602945163411) (lf 900825486644019264) (lf 133602945163411) (lf 133602945163411)) (node (lf 53331750412361) (lf 1098979471933243404) (lf 53331750412361) (lf 53331750412361)) (node (lf 16443654356) (lf 7674728343549600366652) (lf 16443654356) (lf 16443654356))) (node (node (lf 10671546503) (lf 105562780926016) (lf 10671546503) (lf 10671546503)) (node (lf 31339772715033) (lf 116011227922444) (lf 31339772715033) (lf 31339772715033)) (node (lf 9076798002143725928598) (lf 7010564470111323176980) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3293449)) (node (node (lf 125905692598437) (lf 954846691940007960) (lf 125905692598437) (lf 125905692598437)) (node (lf 1144019871287656622) (lf 1062972120357503038) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1153045214564942040) (lf 1153029267752779812) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3359055))) (node (node (node (lf 11208302727) (lf 10939990040) (lf 11208302727) (lf 11208302727)) (node (lf 1433647) (lf 139649520484396) (lf 1433647) (lf 1433647)) (node (lf 8560262142083443769480) (lf 8781695088973470040072) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15772246187) (lf 7674692309255023198258) (lf 15772246187) (lf 15772246187))) (node (node (lf 113809185431687) (lf 15033720928) (lf 113809185431687) (lf 113809185431687)) (node (lf 4094107685) (lf 8265060189303468556360) (lf 4094107685) (lf 4094107685)) (node (lf 123709085524113) (lf 1062963868517138444) (lf 123709085524113) (lf 123709085524113)) (node (lf 13872496543863466164312) (lf 1153052359107919932) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 972861642219094152) (lf 14228258900) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115288604825) (lf 1062965520469164052) (lf 106115288604825) (lf 106115288604825)) (node (lf 15101272217) (lf 1153035863748902932) (lf 15101272217) (lf 15101272217)) (lf 3522841)) (node (node (lf 8486322024707362447522) (lf 7084333437505344225310) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 17248559293) (lf 140753864745076) (lf 17248559293) (lf 17248559293)) (node (lf 1925315) (lf 1153019372282200102) (lf 1925315) (lf 1925315)) (lf 3391835))) (node (node (node (lf 84122371432583) (lf 107213658980392) (lf 84122371432583) (lf 84122371432583)) (node (lf 11745419407) (lf 109962840309806) (lf 11745419407) (lf 11745419407)) (node (lf 121510062301381) (lf 828752495148040204) (lf 121510062301381) (lf 121510062301381)) (node (lf 69826438094895) (lf 7010609525898806263864) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 14026940559) (lf 1008889889079164952) (lf 14026940559) (lf 14026940559)) (node (lf 34638441930791) (lf 13691191372) (lf 34638441930791) (lf 34638441930791)) (node (lf 102762974726248130400632852) (lf 1153012773601722382) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141304358985975) (lf 1153049061109858372) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 120958896783508) (lf 7822176175558769311768) (lf 120958896783508) (lf 120958896783508)) (node (lf 4362575917) (lf 950362886877184042) (lf 4362575917) (lf 4362575917)) (node (lf 1826971) (lf 6789167521225479897124) (lf 1826971) (lf 1826971)) (lf 3162411)) (node (node (lf 101716168335525) (lf 7527172388865490616350) (lf 101716168335525) (lf 101716168335525)) (node (lf 112713432342661) (lf 8707529810309797806088) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443580645) (lf 1153029267886997542) (lf 16443580645) (lf 16443580645)) (lf 3309933)))) (node (node (node (node (lf 1597579) (lf 3359103) (lf 1597579) (lf 1597579)) (node (lf 129204361715851) (lf 95668786282536) (lf 129204361715851) (lf 129204361715851)) (node (lf 57729259987013) (lf 1153014972222357512) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781927) (lf 7231970447087142141994) (lf 16577781927) (lf 16577781927))) (node (node (lf 1006739467) (lf 918844286085726280) (lf 1006739467) (lf 1006739467)) (node (lf 11611218065) (lf 109963377180726) (lf 11611218065) (lf 11611218065)) (node (lf 113813078204559) (lf 1044928579017981964) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577896691) (lf 8781695115361749106744) (lf 16577896691) (lf 16577896691))) (node (node (lf 14295408773) (lf 1144006673993547816) (lf 14295408773) (lf 14295408773)) (node (lf 9076653869361651925142) (lf 950357387037261832) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777863) (lf 6567779561946705330196) (lf 1777863) (lf 1777863)) (lf 3219847)) (node (node (lf 303139) (lf 900803496411463704) (lf 303139) (lf 303139)) (node (lf 69823216607263) (lf 1044951124375568440) (lf 69823216607263) (lf 69823216607263)) (node (lf 1040479) (lf 1153022670682914852) (lf 1040479) (lf 1040479)) (lf 3522881))) (node (node (node (lf 11074084997) (lf 123158389719136) (lf 11074084997) (lf 11074084997)) (node (lf 59927477723149) (lf 11275272232) (lf 59927477723149) (lf 59927477723149)) (node (lf 119311039013061) (lf 1153024867827154952) (lf 119311039013061) (lf 119311039013061)) (node (lf 1925227) (lf 1153049059365027882) (lf 1925227) (lf 1925227))) (node (node (lf 25840603750411) (lf 13825761358) (lf 25840603750411) (lf 25840603750411)) (node (lf 133052920774802) (lf 112163071557696) (lf 133052920774802) (lf 133052920774802)) (node (lf 5436448841) (lf 936852081955274764) (lf 5436448841) (lf 5436448841)) (node (lf 2023543) (lf 1153029269363392572) (lf 2023543) (lf 2023543))) (node (node (lf 1677893641) (lf 927851484065415240) (lf 1677893641) (lf 1677893641)) (node (lf 4362543129) (lf 122609505796108) (lf 4362543129) (lf 4362543129)) (node (lf 8120901717) (lf 6936804515414115024916) (lf 8120901717) (lf 8120901717)) (lf 3244301)) (node (node (lf 8412490009117514285188) (lf 123155503644696) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1581121) (lf 1098994320709419076) (lf 1581121) (lf 1581121)) (node (lf 876647) (lf 8707908128071660404772) (lf 876647) (lf 876647)) (lf 3490127))) (node (node (node (lf 13355835527) (lf 900827138461597726) (lf 13355835527) (lf 13355835527)) (node (lf 34637770743823) (lf 8264961095818015064110) (lf 34637770743823) (lf 34637770743823)) (node (lf 15772262603) (lf 1153055654153191432) (lf 15772262603) (lf 15772262603)) (node (lf 13429720636300764741676) (lf 1153024870645727282) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 96217938911371) (lf 1335416) (lf 96217938911371) (lf 96217938911371)) (node (lf 7852204069) (lf 113263120072776) (lf 7852204069) (lf 7852204069)) (node (lf 1008921229322158224) (lf 1099005860212703244) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 13872496543862660726840) (lf 8560226103384309628990) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 972878684850651272) (lf 1179768) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 864792845495894168) (lf 950360687451242532) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 761931) (lf 1153051256911921172) (lf 761931) (lf 761931)) (lf 3244321)) (node (node (lf 1384489) (lf 7084369466302363254814) (lf 1384489) (lf 1384489)) (node (lf 1614019) (lf 828737101985054728) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 8707691956389057855526) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440993))) (node (node (node (lf 110511187370119) (lf 819750800632234030) (lf 110511187370119) (lf 110511187370119)) (node (lf 16040452239) (lf 7822347324439237607470) (lf 16040452239) (lf 16040452239)) (node (lf 990906280989769924) (lf 936838887815544844) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 140203773255855) (lf 8781496956978144444472) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 3422724115) (lf 819742003264143390) (lf 3422724115) (lf 3422724115)) (node (lf 105015777091763) (lf 123159127523406) (lf 105015777091763) (lf 105015777091763)) (node (lf 134704738771093) (lf 8560117990604973473806) (lf 134704738771093) (lf 134704738771093)) (node (lf 140204578824383) (lf 8707908152260916215888) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1302559) (lf 94568200896536) (lf 1302559) (lf 1302559)) (node (lf 4362592311) (lf 1044951123436044330) (lf 4362592311) (lf 4362592311)) (node (lf 2056395) (lf 8560054952304818077732) (lf 2056395) (lf 2056395)) (lf 3391789)) (node (node (lf 11342766217) (lf 9371846796239801221150) (lf 11342766217) (lf 11342766217)) (node (lf 125907840311429) (lf 7231862342004387381256) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906676933) (lf 1153051258119880742) (lf 15906676933) (lf 15906676933)) (lf 3408241))))))
set_option maxRecDepth 524288 in
private def p28937 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7246268c4f05ca314a5f2c5f70d69072659383d3035619040e482b902063d4a0e4c641180217a459383d3186e0f346208be50356067c1798301181a183c0f28faf0ec620643b681c9039a0d940288c19014e2fba0e4c6411802067c3b681c906ca095c1338c190d123142593cbe503561904600819f1f560bcc17f8301188230347d88b27189a17a430781e503661d8c40c876d039a0724028825704b2099c5f78f8b18312c9e7d58305060606ac5928b2704223f0462986a31ee217dc08186b906c2165c2a98fa90a093f060d5864118020ba45fa8103057e171c2e782110c693efe10886389ec7183c3174be584562f947b18c3697cb1904600823917c9197e321865e9f7b0f3413d82aa9f77104c0124fb9814202e27dbc3dd09e20fba7d7c6411802067c7d742c183560b027dac1ab0b9a17540ee82c1802a0b027d9c013003607742e782c09f173e2c6284faf9f5e06ca7d8c64118023ebe0198be49f5b027c0584fab83560ae43208c0102062fd40d582bb0d460ba46294fa99e8614dc30b8638989f17dc6274fa78aa214da7d2c5010d793e8e18083589f43018c0ed4f3f808a3cfa7cfc6470ccd1cf640d873c9f3b20844054f9b8ef61c8c07747198e32001a38fc71f0e7a02c238ec71d000d3e6630086669f2f19542c24f1787ba17bc27883f08eaf069478b472d8e5a1d5a7cac57f090507060d285fb03813e4e0d281c09f23186431a440987be10227c7c6130c6d1dde3bb88190f453e3602e81d89f17029c34447f98c0a06f60d281bc8e4f1c9c3fc4f8990321db27c3c1031ee11fee0d280470c0e07023b8c6130c691c8e39187708ec31fec3b044a387c2017c251861b08313dae324864b0b093da60b885848387069430286a30386003415e4c4f8d461ad234dc1a51ed119060d2869b0c8230a46278f6b17e93e163b7877990361de2624c1f5034a09b47c281bf0b8617146244f858012002c0ec85cd04493e0e13682229f03069400581c29eff06940e14f7d9eca1cea7afc1a51ebd3dee1ef80470c0e10127bbc3d10dfa1c527b9c3df008e181c2034f67834a17ec0de4f6590321dda627c69b034a3d9a624c1d900260892243c52306451206243857109011a6e0d2824f049a090c6278c3717ca30647b9869b18920f7c30381c10406081c6148f6517ea3dec7be84071eee3de27bec50105b6314a7bcc3df1ef210227bdc1030586308a7bcc0250b3211842414f77802a104c090855908ad3d9661482d9186d1fde32f80b90fee1d063ec87409ec315443fac5970a0d1e9e39f871b90121e9a34dcbe5006a093c627846f0bd60f741268c37048630647b986430456069434d81c10b8e1814629865f0fea1c8c3d383f106ce13c46118f6517e91a6e5f28035049e313c237824d04863064050822b034a07d41038c0d189a183c34d871b1ec11a6e62785eb07ba190c0d18c370fce17041b3869b18460afc0818f75820e05ca7b9c0a1045606940068027008e010c6248bf507ba17ac23780b90e7e1c8c3d383f106ce13c46118c531ee31a8c15f4641840606947b78c491ee206f40218bf517ca009c006800b07ba06942e285c70bc217ec3008605189a313c629846f09e20fc43d187a70e361c8c3b687e70e7e190460c869d814208dc05c4641844a095c139827104da31445f78c0d0c82183402881a10b82073c34e82f3057a308a7b8c203037706940dd4f6f834a011c30381be8ecf20243b34f6d8cae02b41134f6b858e0b846118c531ed3181435182bf001a070a7b3c0430376070c10185c70c0a30a462982c918463d9608182be9ec70f4c1bd4f618e7602e27afc2b9057600342e381c28cdb163c2a785b48cd719ac2e2866c9ebb094433340ef8346014412d81ca81db03b400980ee9eb71a8c35c4f53980230dc1718bf4927f24fc25f8f52927f3d4c25a893e9eb30d2c19a834d12dd3d5e0d58f5582ce0afa7a8cf511e1d3d4e4a484b912792926026860f0395285e50b862b14913d46789868b1e2927ee0d58f39004a040c0ba49cb956e0cfc4cf47b18a3a146c0b480ad0b09029628e851b014a02a42c2472b901e20443cc463d8c7a272c31489fa8e53204c40a87290e561ec43aa84310a2a051a7a7c8131e9b20143d84f4b8b46155426b85b4939f034c7a2463d8c56189c4e7463b8c7a170c31d4f498b4613942a785369e8f168c263845d094d3d160b281869e5716947954f43888a10dc29b4b398ca61a1259bcb37167214da7a0c2c10baa08a222cc16d0049114e22c851f08a53cfe1ef85010c06102279ec1a50c0e070a327c6510c9e161279dc69f0d693ce60b3816900493cde2ac815c9e6b1f74799c81d0f893cc60d281a704293cbe2d385370dee16123dfc72b0f7d3cb62d2840f08ba13142534f2b881e12aa2d9c5a309a216442d94f298d4e0afa344c65304511a1e34485cd0d0d057e36783ba82ab057c29181549e4f02ac1134f258bee18ca791c32906fe3c8615782fc9e3f0f7426184c107d93c762a6833b0db5283e347868d1d9126f60ab815901160d624b4c93712b20654485455d8aba27c45668193132915764b48a0f032226f2286c4e30a1a157427b4f1b82ca062278ccf19067e0cb454b4f19932a0ca44c74969832e06544b44f178086070a63ec10305792ffe0cf81b297c72ffc019802d17c52ffe63e802917fd) (ReplayFast.packedGroup 6 0x73e0d081ce843b068c10e43ed87ba0fb21f7c3dd07dd0fae1ee83ea87e30f741f844f989c613e2247c59d091d13de27184f689e7138c279459b8b3616b2378c59f0de1060e2d081828de7167c37946ef8b3e1bba249c59d092512362ce848c89231674248474f8fca1d3a003c809000d1cce40487328fa3206c3e8471d90361c723d2c81b0f491d9640d87648f6b20143da4519902214623eac811101d1f3e40e87ce8203207408047b3903a1eca3c2c81d0f091dfe40e877e8ad720842b5478f90421e3a3c9c7930fe51ea63c987a88e9b1f643a647378fb21cda2e0c8190b811c6640c87188e8b20643a245c18fce17023e9c7eb0b811f463f485c08ad71f542b547cf8fae15aa28cc7d10a311d3e3e985188e431f3c28c41018e9e0402003c721000d427630781cd83420732815c59b2055426e11185d50442006c15f45038aa21654281509982ca41be09681888deb167c37a4f1d8d8a3c72810c5a320413fae2ac906e9fd316a47f54fc789ca3fa278bc0391e2d3e360d18fc69ea706a47a94f71834e3e324e7c5a9139d3d162d48f449e5306ac7b84f2783563ca2344c1a90d1110061ef8400880f0f7c20346a989d21aa2611c1a91e4d06fe0d281be83b7069c0ed41dd834e0772110c1a9044116e62d185b88b6b168c2da41d9834e07620ebc1a703ad07560d381d48a171394285450589ca1412284c4e50a1111961f1846488070f7c201440587be1012253c5a5094d16ee2d185ba88330f8420c4229835208a2111c1a90445089e0d48226844b06a411244a98b4a12a2252c5a5094912ae2d284aa895b169425647098b4e1c22380c5a70e011c162d387049803190460041c98392308a15fc1ab057d0af60d582bc857706ac15d4c7d835631f20c6c5a90319061e2d48186831316a40c447038b4e1c0a383c5a70e0d41e62aa90789f8b069c7e24f6d83523db2624c243189116ce2aa85b2a12f00947fa812b02ad42562c985b78b4615542db5093808211fa848c16502720eb40c7c5a9031d3c6e2d48f1a8823104429b508f8b3205d2846c0150241422e22e8482831716a40c55089a06a1b6a841c5a7210540061d89000a10f17dc35990858b9e18d2841c13907623c6a840c597023e05d283fc2e105d2365208ac15902ba04548214ffd8b523ff283cc5a320f141f62fd8636a0f71f1421640d3819a034c01250798b2213442da50778a66115a83ac5a30e1e16da839c591098e11f2395c72b078941c626186968f5f20443d7506f825a02340ab506d8dbe202c40fc8210b3e207c37850238dca408a807c5a9081e1334807506b8d8a1b7a7f2c5a907623f9227ac4e309e941a62d185b6a0cf0f9c77b5065881a10c2831c3e708591c9600387d90e4941860f98c06a0bf055482ec15702620d6282dc53302ad1d4e7a68752a0b31b7c3389051a0a2204a3e4c7e50f91415e2d185570b6d415602f80ea8f6f20843db50538b3e1b0c8294ffb83523fea829c6730d2e1bd47fc87fc8a07139428150518d2e200e40288029bab37546f982d31acd413e82386da863b11742c2431b863614d418e504d823604c42a98158a097127407650018aea15b48005049811a3cda823cf331019411679c8174a087020c03b8024a0830d041e2503f868240f635886da9ec313947b0503b86de40e63c48791903a1e423c5c8110f1640ba3c3c8210f0d0f2e2c981650b5204b42ab8f1b0b6e0f2c0bc4ff78b2e3fda81bc6db1f3b3e743c350359ff2202a3e6c8210f9a1462819c6c90d9a177a3fac5a720260eac29a87028f4313943fa479f8f421e7a818c8270f7b20143de502f8d8a0cbc790502d8a92189c36f500382ca400a815c543098616b2814c6190c6d409e79c8178a04b037c01250238b3e1b1c1c986f09f5f13947d750218b2213542da501f81ea057280ec2e51b25406e17e901990221e2a80bc795078940562d383ab0e06160c0c450138b4e0eac78d50118dd21b9c2ef500f81b6129a283c4e50a0d140e1f98502a01b1664264845d08fd402e2fa86668fc71394281409d8fca1f8a04dc09b00120272804c613200f17d431b5005865a0bf2801c5a90746400609c81889fff05940bc49cf826e273a7fec16d019a061a7fdc64d04493fe6410881e9fef046c0bb4ff58232044c0124ff3855e0bba7f8c4330f8b1f1440e87ac9fdf04b40ac475b8fca1d6a7f6c7e30fca2052336c5a30cd93fae0b68188836700ec0d94fe98aa2165c282476d80de1db440c872e8c43188430f85369fcf194c3414fe58d9e1c0a7d0c1a70c423e827d5c1a706b20c3c29b86211f553d562ea85d91ea93f8e40a87558fca1d527d2c6031f493f8630c8fdf8bea18d27eec1c9184619041628c009fb708ac3334fd98bfa199a7ebc5f70c693f562e786b49fa7175435a4fd1815616127d9c1ab1f653f3e1e0818103313e0e3268f829f9b17543334fcb8bea314e30c82010c692fd61eb837a83930724614864118020b7416f8bf51f0e314a7e4c1ab06221864100827503ad3e1e0d58f869f8f191413180a304393f1613b861904023e327e1c05b0a6d3f0608182b983560ae27d8c0a304b608727d7c58f0a0d3eae03181d89f5304847c5c59702f13d4e0538271044931467c48762988302bc60cc57102f130360d585c705792fbe0f28c0c964f17f435a41c98c82300459383d3186e)) (q (ReplayFast.packedGroup 6 0x16844c8810f024a24ac7a58a9f083e189c2898b950e1616e425784d520f62a8205fc53922c60d4405f89e506a20d5c05f8101054624a2080c193132102fe1ab8e670846458c17e86b706a23f0408483270a1a02fc5848193137102fe1ab832703be013e27181290b421b148be88d5137e236435882af02c60e448178e630f121e341d487851e6604043aa875b0e9e2a347f982f109f243540c180bf036600bc027864ea2fb162409486b109ee1f0c3c3917b872240ba286c423141a1b142868a108a730bf438583570b2641a429c85b722c6399c1a88109064e0a8c48688fb1256255c36281250b421ac420f8944a2f303c426780e88feb1fd42b98ffea2c70bf41ec87f50ae60f4c7ff4e09954e2a1c1578e0885130a2411051598ece1cfa704c38f042e3822733c2a312bd0bf61ab83511cce1adc1a88fc106ae0424193914905fa2e5636286c315610bf68a286b10a7e435c36d8561101620343c38ff91e6613e41f28b9502ca45645588a15055e049c1c882fca2b31bc4811839913c9455e29190688f17456436291590f1645248ab8a10a2b3452455491578b1245623c5c1290722458c2b0878b104a1bc48ab508d801242328bbc043136b18147bf475187260e5c1cc89d48dbb002c00d8120884715144da441f89c6107c3e187cb1e661f34396880d028e108c36e450d8d6245aa210c0450811107e271850d09f210840a387510e5a1f3440b841e8843108421487cd10161b728bad019104a408a4dac53f0a9a26d28b9c58d09ed45c630b86150a6d3fce1ba8ff2a2df1634823d04709ed44ee262847ea03b44ec8b7901d1cbd45be16782d31b5d44ee6e5913b1db145b6363881f903e166a8b5c58921ad45a65538a0d073a2c428b3c1030241459629f8b078d62163486b44f587ce13d2505c9b7160e064c5055163a2b24586584915f9372064c5065089a1121bc28acc53f22be1b148ac515f8a7e2ac435886c321ad457636d915b9fda166a4c9c6c30d8a264a8acc6b121ad256647c890b032625628abcb110b122c528aac193142544ee1658e74a03716640bc4e67864e406c4e04b9589c614fc89d8ab1138a1b140938f1d055e435c4058815172a399c2c4858d0f9a1d5458a8af921aa41e42108aeaa27714fc36190d70db616242c6880b101a20547fc8f330eaa1bc427c8ff909c64514811837d0b3e2aa4550839920f2279454f8189024644ec0a35153872640ba8a8c6b1154d453e35889b8a29b41a41e385230311452e81a9022961f2c3c4db5145932227044e286c50a7e1ac48a2501b955a406c58b4b0f954a2c3c80dd0230726049c15786c7203545264dc8aa716222c3409386c520460e4c157901ba03620928a3c5830ae605d28a2d0892045450e1ea83c71aa53f1e048835502623cda1fdc3fb023e3f1a40fc81f0fb502560058094a28314f43da513f814e009289ec49d09bd44ee21087cc9f3319347cc47598eb2124a89cc2c706dd44de1f18584883f107c36e5135875219fc38350c5872e4312899c6c30db544c61478684a25f09e4342512d869e18a4370512b8e360fb21d0c3a103b144a600481daa24f1ea43b551258aae447a891c5ff080944860b680e1030d447e2c99068a22713cc82386d688631f543d785190dbe10c40918327222544763a78814a2370b7c6434f258bee3f54792511988c2121288bc6a10d69445619786daa227019c0ae5111881e1292887c13102b9443603e910b825e055a884c629068a1b82883c289167144160468154a207160424151018c06101a87fc40d1039427e2c4853b097a0f9c84f50fd81ae009287dc045080d43e62cc900d08ba43de20385ff090543d60c790f381be038c01250f181160552877c12d1ffa273c7fa50ed8c0e1022875c12d1e8943a62b78176a1cf14d40ae50e58f7a1f8284bc12f212d438e3378708a1c3191c33450df87ca1aac3f150dd8a6212b286dc3b1031143663de88270de93fc61f3858d1fe213d286bd04f09ed4356093832d028d434e24690310ddd43462c98178a19f3ccc27b50cd8a6a0622865c04502e943262bf8484a18f1b3c1d88708a1871b0c86147598f7a1d622a3c547021e3cd2862c6730de5430e33886eea1831b0c377472189c6115c229840b07ca1c8479984f2a17f00f404a47c58f8a13ca327c7190ec5128632784a108c941ae19d906aa17b103c25350bb8b263d2a09ac13b026942e62cc9044a16f06340c585350b061c223dac3e709ea11c43da87c6a16b1e1c817509fa13e13d283dc58d07ce41ec27a50b382ca05d2858c7bf100d42be2c99044a15b04cc01250ab8b0212b2854c5231e89429e3018404a14b02f407d50a3a08e13ca35ec45d09491ade35e85c70d6d42862c985b49e6b16243588f34a13f3ccc3ee859aa0ff17a45ff4f358b363cd427b4fb182ca3e0e2cb81748fa7193c34247258e4a1f4a7bcc6e50de13d7636787029e8317e42024f3d8d1612325fac1d10645208641086d69493011c79e48218a2610b240ec45b0919206e0228404903319c42464811800e1cfa407c7690e8202ea404c03d00821412402c13b0fe7016429b4135826a00923f5c0451ef104562a981148e53152c39447e983563d023f3c2e720fd06ce2f981b28fcb069c7c147d983423ec23ebc25117e919263248f5c8b5b07ac52441c78342071a0e5c1a10395) (ReplayFast.packedGroup 6 0x470e025806aa383456405851bf8e8202c28dec181018546ee02691b0a37318740ec425f84be028c10e51b7809a07328dac05104d246c28d9c14500d546c630881caa35f16a43a851ad80a2183c0e548ed91fa246c0c988eca35718747b8451785b20b746d642fb9b620b7c77142f985f6145c17c51a9806a0fb43d380b2a34f00b45ff51a580c6017425351a38c9a091c7a951318c8e187424e9130a34300cc5ff519f88863dea8cec06f23371ea439c5199874e399a8cbc5572041465633b86f2a327103425b848ea323155c0ac518f8a6a1c04381861d051a0c640ee5189a3122bcc26084bf15c92b562608ad4a31b12d425c8ad695ab12ec2618ad4a317191c33251898982130c56d51878a8612dc2cd50c58dca43128c2c139074606328c1c82710521ef404e848d0a1e166a86cc67110321b1c86c411d8aa6020c08e8156a303046c7c1517f808217e42238404945f18a43138a2e92df0d14197834712dd1afe36186bea2eb0a4c3414d7584e60892607c11b0a09300e6078d971ada079c6014c0f9aea07840f68c0e9aeb30ac0f18ddc992b106c3194a17943218a450b4c7598ea35d47038239192935d6116822f195131d66ba8d8b046631d26becd7d1b4a08bc65f4d7d846608b463f4c9d9c42327411c8d7c9b0336048ba8c99046231e28bac23722e936066618da9045e3892650cca1046608e46c04ca1994208b4641517d8a8a13048ae487790ee45f47158233199945f611a823f193521de7588e1d046e32ea43ac623003200441ef8877012611543138874a2f733241178e28a2eb08f46bc5163809e0d728afc2d31ac1456e1399152a2ab456c36f51538ca6088a8a6c08700fa00926c6c205037532ae8a68d8d046208bc6554d8d9b1a08dc63a514d9c1635d411e8c94a2930cac6c44d339a6645246c882e11a3d452616f82dd1a7534ce7288d3305d236228a2c6010379450e2c7854f20d1447626088f4a0231c1438386cd202143560b29081139e034c1e381009ef31b0c7bc50cd8b16166a856c5cb0bba1ad281bc5c90bb61ad2812c3ab01a53dd62c584c10b35395e2c584bd0b35382607280e1004934de02180470a0930862e885d70d092a162e2868493270774366861d0e1125562cb87e28f1b159c246472d82663ec478d81650316047c09b90248ddf1ad430185048d7f1b6c81a86ee8a8f118c01244598b9a18ca0bec597023e05f20b9c5971ffd034e09980d282033ce47c540d381a60356099818d031604dc22c40cf819e035401240cd82e615d40be40bf8a4614cc22a4085882e035c253404f810a033435880bf021e013c1ab81010846162427b8f33101a25541a88f1d08461ac42c4810f09ee1f2c396832703263ccc35f814700ce20344f28f1b0a4614cc2a386e1095e188c2158457153d1afe09181271e36279205fc3d906a20d5c04281010846033435b8955017e1e3435f8993228e1c0a3c6c6b106ae0d4419386db10161e1c4c8904f0f1a39d409982b892ab0f3c066808506ae02fc1a8832712aa45141a880bf020202141ab8423019a0f3c4aa83ab150a2642587c5d50d712a16542896a954b0dd472b4a85864e1b143588a0ba06e1d6a4aac6b1021e1adc6b040cd86ae013c1a880cd12aa0eac8af4955864e4522464c1290a71033602780bf06ae0d444dc8193141a255c0b2813303160364066817306f2294411082b91c1102167ba835106ae02fc55289b7118e23241938a0b02ca0abc4aa89cf161e0eac099818b057203640668a85004a0e3c0428d37027e3082505cf7506ae0404505413382d604cc0c44f75809e02fc1ab835113822ab4087915502ca0abc85683c70312062c09982b91a6e0e3c4af80d91521013e0808b130202013c584478ba24e0fb2027c1df06a20d5c05f8101219a435435b810f08460c9c3c583d314222aa40278f750571435608083511552433408786b1017e0d4415786b71a760ae4082816b079a0622866c357020226fa856c16502e505de0b28176a09f0abc4c8503b8e6e1fc280ac49d09b9124622d84909fe715fc3824f3d826e42b240cc4bf08b6103440c47b5897e116c79e87b49ccf03640c542f18b220bc2731c2af072240ec3ad4b59899e16e257ec53f0a92266a3c1c70b0f052a2657e8675151123561d380d903191e0e32790690a42148c80a4759a23a1b7a3a7c55509ae115a327c5750ae60eac86683ab0e0514362aa84d70b750bc626a85b885df039c0c5410186a20d5c05f81010a1a193c29f86c505e2164c19386b1055e1d3c08781270d6e2d6469d82ef083e0ae43c181670f0e05dc81783d5072216dc4fe474f8d6214fc36283270eb21d3c2c688d507ce236682784f28f1b25ac3adc12922f51d3e2c985b90a7e138c178875b0d8a25ac4d585a102520e44263902f13661e34206874e91ab164c3ac875b8b6e26823acc70b2289193e08080bf06a2255c2c982f102fa164c2d183d5078e0de42dc906909aa133c28d864f05760ae42ea86a70036059c23285848c9f19ac1578a0d14a22bc41c8865d1cc114e68ba91528a1b143415189548a1b0d5c05f850d0201060e3ac81828a1b0bc42c989c1021e284c1c8914302f90bbe69d82ef05720dc40b3817682030d445568351017e0bc40808aa685fb164c0ba42f18b2605940bb83d522990406358853f0b260d5c1a8832713ca))) (q (q (ReplayFast.packedGroup 6 0x2452941c675250242c434a52818cea124293fc009001603a293ec117023e009293dc5490b1a0f9c3589112a4f3116c20690e2a4ef1ac45654e6182d205e2705ce0b1c5639841b38eb09c1749dc71283631c1549de1b483651cb149d670b86d51c8149ce1f084e70a6d49c632e8694a14714fc851526f8bea4762936ca0d032a2c22935c27904ea1c22934cc0f0aa6429c91d50978a46425a933c41709b1499674a8ea708de32e2931c51b0a52056282ec559011a4174882526182d2118c057525f8356069c190525d8a4e13a415f8320a0b7147c82d521f811a487c8fa49e78706279a462c45708a217e420448c38236230c4628ff4a4b715640ab815901220d6292cc16703560af42ed8f38a4af256c92ac195121940f629f903ca4a71564607811b0886055a4a7c4c1096a253a82cc8230f220dba3e7c4e30b1a1f3a3e2c6c320b101d63e2842c80e701cc00080748db31b6428886e0a4a312fc3138ff0a49f14fc358924d8db6202c7fc9226a0631b0c33886f520621242924c58d0a7e4922828c6b10a7e18a48289108a497491c731cae10c4e15242d0834115f62a9c20683730d8a04a473185650eb1491e1a0853f0b1a1ac492392498c4e0f9c851d0a30dc1491e1a086b10a7e2a7c505c6c5141549161c183731d5e0a541bd5243981e48ec08e90a6a48304c4045835502b92fd61d786cf02620d545fa523f90ce21a4012523d825e01fc0ab48d98a9216341f386b111b148ee08d87a0a2af062c0c6857522ad2c3e2e28b0ea473133485e50e38d861b9433890d28d931b3c36482bc960f155426585b48d3315340878b068ad7189c34c448d881a116c271858d07ce10b43d587b70ad6123437190e2a46f094433552358a3e16d27a7c5070ad21aac1f286e11e9e10b2919c139075a3c6a918c4cf0b6a147c29184a70b02061a917c58d09e924b61bf8385125948b6314862712e5279e1bf838513cd48ae475819511ed398e0b18e62a25b15348964f358a8a3cd27f8c53d1fe141ee29e907a9cb7193472d518d8976463228bc2e10a2d41ae2a6906a96b3164c5ac51cd8b1247321b6c60306d948a63098fdea31f01848c74d758ca635d26c6c03f1b192bf62a68afca1b704e486d41b3833e06ca3f2c2470fc915a62a78568a44f1b941c286f0a44b0d4c09891908de31b0c3784547895612a420b8546a05740ac26187e110061a627d3c4e51f4d12862c280a9094110e602c843908314886096815d1ffa410a902c3df0bb617242cb92049ccf0594733489782ca46623eed2210fba0b6c1728d988fbb39f476982df1b510e8615083df181e176c2e486bb112e0a841ef8c0f0bb6172435d813107421f742908158a44721f432e88baa4433a946e382d71da5487e2e885c90c69487635888cc8743176c01182bf0fba174400c90f1112e0c841d0831e912f1f742e480111efe176c01182bf1a660abc44b521b87a6033290cc16f1b01485e04586369deb175c2e4866724291f7608483df181e23343ee85891dea236a3eed21707be238435884f71e661f7477a88db239a12bc8f988ab213e461c45d900d11813bd68cb8593224a22ec7a5870b1de9485e29d853f0a7a234c22788a6a42b166490152118bb6172435d4c0f8b2e303a905d20b108d41ce1ef83e320e5483e3138838a41720ec905870b241e4842909c54f0b1e1f8a8ffc3e30bae0f842e884cf23fe129a908c44f241a22ec77a88cca41f0f7c1f1859109aa11f2906c3df0bb617242a7858f2409113e1ef83e10ba217242aa84d7089e114404786349deb23a447083df0bae17442e48633115612fc1f386271dde133c46086810ce23bd2905c3df0ba217248a182f10a1a18cc47088cd117622ac833c62720cd48262c89068a40f0f7c2ed85c90aa6481635a87e2a3ef1bac2c2483b8b92175c33283df07c6166423f883b09aa211a41dc5d70b9219942cc866706f20a84066810907be47dc607883b11b5480e1ef83e30909480604891f4a3ff037434184a4907b134c23f483b87be0f8c41e88410a7e3cd425784c108fe20ea8fecd331a860b1469251fb8d0612b28fcc205037d47de41f8193105d45f62c5917ca3eb0f7c1f0855908a935f605f8f36993b35f464e5149835a360411d8ca0915f1b3c8a448a3915e12cc25e88a2915f22bc25b88a0981f154c60751f387be0f84046855908a147c62cb8504a29304c429b4e7f8326215272dc2470cd1393e15791489b1f363c7278d9b059639fa727c2c5058636aa6c7cd8f1c9e0b5c72d51ef9efe0a747c951ed81a2118c25347b5a0f61f0c3db87b4a39b14ec2cd45698b1e14121b6c501080d0dae1b6856906d50a260538288a29715348a5906aa35f295c3388a4e911b47341ca91ae9117222c44685dea3d718640fa85fb037e00240ec51af8b4e16a48e6838f235e279a8f4cacf13e6064c4cb4bb78442088c0058bb68cb319642ef45ad834216b28f3c057012547962e6822492c7065c4b14bb78b8a06fa59bc52b0a5a14bc28e8bb7166d2e265c4822f168d478e30c81d6a3c317ec10691df807e06fa8eec06f23b71cdc3b451d98b9a19a25dbc23d176d27b67be8f8c93d327b41f389e8a3af0e444fa51d58142474e321821ca3a318740eb51cf80ba07528e6c5a70b5246bc4ee839114c9472e01e8096a393015c0ec51c780ae07528e2c61903b1) (ReplayFast.packedGroup 6 0x44928fdd22502120d4c82681310aae05742c985b523f603e48b9480582d215f4098925f24e620147fa517392ae14fc35891731e662034884891c9c9728e41a28e7b1c2a0d9c72551fb8aae4494912811302620d4c8fd815ca4f705e40b48f3922f243b28fdc3d103fe3c72876c5d107c2175c1f191faa1af189c3148a30a10f172c2e9863485f70bec74249798a7e435a043c979161214fc3588087021245cc799880d221228f4151895aa0cf04c41915053848e19aa043c0870199411602980e8810f25e41cf86b707ae021c1a983c716122aa435883911dd9021e1eb89790d6e0e7c2338b090d623aac1a2832f147a2aa47e38ae507ce3bf42018119010e055278ec32306361b2c15f4979873e4a4c1cf83d3181e154c91d86030b2e481c08d815502b201040978978942f0fec91e89798b2e1ad42ee9044891b046c607835702aa02440209268873f25e4843839f0b2626e429f8a170e1616e483485b7095e14844d0862702c612344d98b5911f512361f385a1081a123421683a90f56261c3db86750182124a50bc979210e0e7c50b90bb11f5285e4bc9087073e271436189b91342189c93d439f942e164c8768a170b261c2c1eb83d9073e3c742aa8b070b6a12bc4b0854d123a254c314834f0f893c7623392e50c76255c96f8944873f0f641eb870b0b260a7414b90530aaa2c1c2da84af12c2249c1cf8f1ca0a7119c83392e525062514493862720a54a0e58892e115d543b62db90ed013618ec96b50ed809e4b3a833c4bf12893c764a98f1d124d40c602390ec9e3b03048184a17a1760a8c31d829b0542164c233866b142e4b9497485b920d22d64257852102f2160c0b4822125d60f3438192e71e3a419c32e887714ee2b7c0c09282a5d718ec932834f14724b7c51852e988ce42ec15182a1142e4b94335863b0e160f6497392df1462292c314834f0cba3a72973ca39069e4b9a50bc4670cd618ec1e983d7068e3a8c753865d142d4b9e2a68a39162218a48b752df8c4e0f9c96f8e8ea5cb100c02280cca5c7193411452e187ce119c3358a570cba3a4496fc141028a4942924c34724914b661a3916ea5af24744a2862d00d23162967c3470d6e3aac960c6b112ad421e84389bea2df1b0c372839920d9421e4bc9087009e108c5848a3d0d62043c8b79108a57f17142e68634a567010c7c9521b889a18ea896c043255d421e4bc8b090d62256c4bc89bf08ce0a84151866b14a628f432e8629069e3a948438e9c92f325e48a183d922860f4495f866d095e450c385912d25660a741498961123a4b644934ee98b8a171c375497d82060afa4bcc979137e25f41ec83cd12b6119c150829b0cd6294c546865d072a3ba24bec6ab0b2e0d1c4ad846705420a8c3358a53147a197431492d692f325f44bc4d0183aa075c030862093233d04792921292fb450c1ec866d095e450c385846707ae0f4489692c1023e045c959829d052626444e2897d25b2261a4c8c29d22861c2c33683d113220f5c1a392cf1a02484c7a08ea10c522472680c293053a3e1c7e992ad24360c6c2e185f722ea3dc46c78d010d163a140c08cfea59f4b2c95d92c71d02367415f82cb1ca14ace233866b256625fc4e2865d07320dd475852b3868e248432e83751cf9486e79486b50636173c34f81d900c20c7a896d14307ae19b4257870b0b2e119c85d84cf05460a8414d817d0cd603340bc81690376088478e865d194248624c8d12d1322462646489c4a25b2e542a683470db6422640587870eb624aa7cec4431012101278eca57149649e45274979a436047c0848467211225e41e988db11ae26fc080912d15521d6c7ce8f1ca25b0c9c2d383510d9e04ec51e92db225a2b948c492b292f3486c08f895b05460a844bc81bb08ce4b3c51e8a53035e19746cc52dd815a08a296dc4131f4d4b467b685849a2f3b8c0c08d16a58b19341135089937e0d1c84452b986f219aa90dd21b258942264df8b150a9a1b0c372839921112fde5fb92b8a58b4b149518467137e294c1a3865d06ea4b441eb8e7ca58b119c96252b380d24aca96cc62920a70e648294f5d8b063d727a0c4411e814b5e74e863b0aa21f8c3fd83f9088e366431a8c2d03c618646ef52d58c0e1d5a24bc4970b094b4e2ff864b0cc94b4675392cb1d554b3e150866aa59b010c09046a18d421baa7e9c5c51fa54b2e95d8b26a593014c0494f5d8e160e947ae4bf7828205145fb4d019d0e060468052c7849e19aa4bcc347068a25e2962d2a30cd54b0e95d92aaa583033495fc3d722850c5618a83130a6d4af628e8584a577171c2ea8664a573350409f8c2ca56f0f4c753518387ae033237ac45b096619dc8c186f4a56b193411152b38c5a1ca2958c19311f54abe3008f7ea1fb034487e52ad8c0a3e4a947c2bf20393d867b0928ea55717f435952a98b2e161234cc3470d314a9e2cb86ef8dde1e82952c2e31b794a8e1bc80cc890f14842435275a4ea38ea950c3991ef13fae8778feaa53f036c7a2529d8756036c0c5529b9f8e417294cc5ff084147b620791eca22b1b1488a529780ae025a94ac4a9095a103c27044338c5a10ca949c11b01994a4608480cca51f3dec2854a0b865e282a946c55324754a2e35884f6a51301ec22b5287823649a440481568f370e0433a83c50d2e200c3cd52498d624922942c6270c52)) (q (ReplayFast.packedGroup 6 0x44361b0922d0c763a825fac3af17ea18ec1c18ee3145b18a43138a2ca2130e2c1e2510582521d62867c591098e48d435e50b5898e16d2844c4d70cd90e7e1fd839f24f93ebe2a2915c8f9f15242d089571256254c27186c502521f3a7a7c2110c753d26857812f1e91126624c85368f7f189c2a487d51e9e144c81646e38f7e1e721fcc19507f106d625f87c681231ee408490ce810f02440da85570dc6046c2338c0f0b2616d47d786031f3a055c0988155064e1aac1fc808721122ae431386d910161e1c3ad8a98a113155c08d8467181e164c2da8faf0c063e741ef83fb0aae055c097924a8dc70fe437180871595398e31387289a2f0d1497343f9868244140da80910aae021c88483f91a2e046c7d780cd0d560dec14f89450a92189c84486e09a2f0fe488286e3012206d42ab85930b6a345c2678e6287f3442404881b50aae164c85a83fb181e046c7d7920707f24434925c6b5248f177485750b5836a164c85a5109a20a02440da85570b2616d4043846706b244249228d17099e492a922cc0f24d2046c0208154a213021c8828359012206d42ab85930b6a3d2c68b8c0f0236110c0aa51058682119c0da85930122155c0989105250e1b8c884924112ad442623381b50b2602442ab8131220a4a1c37185b52212133c4ab5109a20a02440da91250aae164c2da863b010e1c3c2338131250e1b8c25784db15c22bec31383730f362a1c1d79244a20b02440da85570b2616d40989253216b3d2c68bc9570dc71b8c04881b5224a021c3874a278c52189c51346e3810e13b40da80910dc649dc2ab85930b6a12bc49c84d70f8e2ae2371c6b10dc51f3e20687588dc70d0404881b50aae164c2da86e30f9e135c92347cf8a7e24ac362838902521b6c85a880a8dc71ac40da80910b2613b435b85570b6a12bc3e386e3128a133c9208adf0c7628c431490510cea03dc53b83af1a2d1b8e29f85570b6a12bc2d08f4b1f8e2c1c48e895320a2442422d866f0cea20344938a6d0dc6058c3e747c78b1a1f1a851c32f1531104636884108f8f0f9c31387c6a0bb17fc20047c78a921f1a0dac1b512b5285e1a08e88937b156408d83fb247a303c1ef92f4836f1e1c97641b5a5f602440da810902364bc41a08b090a7e163427b92eb0f9506d6048808708ce428c2ac808d220a285c82e929b137a4bc435b87170256358415c8e75059a0b4476c8dcb06f6082c0db81b5081202fa851c0870122119c97e92f116120d0497f8aa925ee2b942c683e7214628f297fc6c511b22b9297ec5970aa6490c9348131101205f40aa837b053e0d6297dc087159d4be61b883c4a5ef0d5487852f59e72460250bcc0f0b2e154c08d923b240e180c50b52f380e61ccc3af50a38c5a428a6a9ce651aa60b446da52f18d622c22977c7d520794bb6405903ca22714fc88947298d86058c1cc86e522de1bc441188250f221f5436b82db05920dba048c0870e520242974c7230e7d418e206907a904312fc83147298e5223ec39490bb134212fc31392ed0a924b842c98341229e153c93d89b3081a3d3c3cc92e88f8f13cc3e38f331e9a203441052ed8e5242ec4d0862725c20d0436c881725d71e7c974c38306e60f12973c6290db14b863948996a0d7189c83552df860614da96bc5c30d0949262a78fae9f770f847dd44f58b1a189c27a907b1e66144c406902c803b004c005801d0dba42ba8b4c21106c1437e39e87309e9f1f543d786e121be10b2394c1910e5129b636783af0e1126462068f4e8f571b3c380472993220d1c2a68593127242ec55c8627249212fc565854f0cda133c562840d1e9e042439486e10d561f8c1f2842d0f561edc8b4829514d91ca625f8627068e1ca4034829f145549ee267866ca4bf01148914991948a0dec233893906ea42ec55c866b0cba492431384bf15963b24761817d132149463879142a3f71b1419a86da936312d44d851af88b61f3a8bcc5ad009a1db28bac4cd1e5545ce31384bf0d2d45a625a80c12501435e34492dd215705a42c24091810e0242822c29f06f53f567ab81749c97170c7ea439f826a4b6a17dce8105c63672048c9bf03222b3a043c39f010e44941ec85930122497c084811b05f63d2c8b942fba4be046c35b91fb0232042404891250e16164c2ab85b502fe119c31d83d71c9645a473090d707a203e414984db012e411420b8d1705f647bc2e185c502f245d485542fb8d6e1ac417d516980ce18ec35b84670cd606ec1e891ae9c974494385809124be046c08c83d70c761adc8fd8fc10b26155c2da817f08ce0574091812f22d2398486b83d105260a848bc84db21da345c7fa81a90d62392a8b4c6b708ce19ac0dd87dd0cba290c318c53914ad02468fd91250e16497c8b48631053a0244033810908ce123435b866b07a2081410991ae8da717442ed86d324e546be3ee82fb0cba49445254631a2d247ec92f8fc10232119c24685930aae4494385817f02ba49ec58392d70c620a748d751f78bb6175c1f191f6a35f1adc7bf82970d0e119c33587dd1b1e19748d752d7825e046479891f5204d49ee2ab815d025e04642c9927b2506409c967c5cb0ba618ca941c5c90ba218ca93dcf310aae05740978119224a1c2c2c985b505460a5c93d84daa2d30f5c892446387c6118c7fa42fb95c245a431382faa2d305fc8b4525fa306) (ReplayFast.packedGroup 6 0x1ba993c5e70b5a0fb43d2876e850b029c1428228a5eb19541134e819d02364472e82d71ca13a0697a8dad058a3a0297ac2c305963672552c2af154949c60aa815d023214a4297812f24e147be0d292f523dd4c962d48165226d393e0d78e4ea6470dd415781af1b154c8608c80cca63f1c2c8a14fef86a641320bbd09902ee0f1c7f7531d813e02d2690cd2105aa367298dc16503154c661df83411e314c5e32a82229ac3358475582dd1b954c5627284e90d754c4e1df801ca6231b3c384523181b648c42b88575094e14cc0c3530f825a0632986c5f71c9618e2982c30726094c2e2ea82bea61300a42f1846f260f10a41f65305851607dc0ea530380b6017c29b815106b54c0615c82bb002a173c0ee4d439a7e350c1728d20a5ff12fc93c46578cae08928b5c32f22d54b760ae805703fe0762969c70b07b504ee09d831ea2c7458c1ad5281896a4a0291ec47525a548be29e922e9f6b156491e4fb38cae4b72140c31105023ecc7da822888631524218441f8a96107a43ac3e110e904060be8100a2d714fc8b552fda5e211fa86ed0dd0e0d4bee10082aaa5ef13ac09052f58022177a952d2a51d8d4b9e20a84a6a22715148894989868e0cbc4c4529b9d2a10a475151ed899a47b289bc4e7226d4a2e25b8a4e86970d2c97352878d622bea938cf390b0924be261892ea49b361c6e48237190d48ee3589114a2271624945431d8b4a0c7287cc53100c9439e8ce83ec8fdf1e943f74fed88ba1314888462d8d6247347f6862ca1a731346dc81e31bf140ae313902aa14f16040ba50478d6206d237ac58b0de9345e2a285890d62411c68b50a38d6245f2838c11b02a91f3637287cca0db148487345658d5644ca28cc4bf103219c422d840d0f76434c2b285189e634b3c7984faf8bfe10226aac347068a25c2505c00d0b8e0afa40ad0bb09aa406c2c090f686db01141b6480b8c4e41c2282c505214e141a3e6c6c320d91d6e02181ba8eab132487c41b78d8a06dc3ad47218a7e1ac450546db810e266236bc6c32499161e3148696883b010c95641298cde49c200ec3f9003a265c36b8acb0b0e2ae4094919710162afa094c3f90b0e2ae4313875515321b1409486d715961684567858924ee10722c3c3f90eaa2a6436b8acb003a265c3908f4b0b0e49dc36d4721803a0fe44cb8559011a1d5454c86c502521b5c565853f0b422b3c38b85890d6e49dc8518faf1d5612bc1ac82110e411d561fc86d7159600744cb87cd232e2afc2c687551572202e93b81b48f9b00741fc89970dae2b2c56785890e2e1d5455c862709861adc93b8f351e1e042497b863a8eab04c4565853f011a15647e3904902ae28ac1939277021218a482386d88daf00741fc89970dae16ac8cb8087157d1b5e00e83f9132e2b3c2a9889b113a165c4c8923b137a4a1c55f86ab15724914098858b097a0c9c94d8a98883b14fc27186d72226202c40a87cd013a10742cd46db811a135c29f84e30aae168409486c50e421b6c31187548e9f17e431a46db811a1b6c36b83270c464124299874e885f1034258842e958316ac0434755a226202c1f287cd08161142370c4b51581060e2ff85fd0fc500761fc817f024a064c5678183068e41e455c86272042153c56584d5113a153409e86b724ee007408786e1101a2054799875509f2051c1f2806700d2109c80680fb1456355414c92e1a11a03c23a9c1470ea641920c1c3f903262b3c09e92e1157d030625c840d0182060a978c5ff0ccd1d662a6833b0d8a1d62976c39514dd17362e68666a5d720943ea86d68c5b0d14316529b8d8a3eba849c5990b02424c79c52898b0205e2936c5d90ccd060e1ca8675030549463fd84849f87017c7e1524f8e1a0f6a7ddcfbb2511492e881901a89eb12fc27a523592ae25141f3894ca1ef43dc23f510d89aa19b2885c5c9004943fe22e84c9090541d613c82a497eb017407447cf896243fa0e8c1d10d9e0ebc19143f98f9e0fe40bf834117ea41d40ca9257162a235c46d8af313221b0c927926c8c5b18b436c507597ea06540c889be97eb1f3c1df8bf50b2241d4885819111f541d62ab9074a2170d043e783bf24a22fd48cb8191138a26e4361924e97eb0efc3e783f9032226ac387912495531b1419a87588f9f06440ca83f902fe1f3c92b88d711b62bcc4df899125e22c2429f8bf515521b140949109a3f6441640587871e452fd60ca87cf02fe495c46b88db07f22bcc0c889bf13224bc435b8341077e1c5c755835507060dcc51e872b1a2d26468c085530236303c0b4816707fa0094821910a8f9f0d040c883f9077e264435b859317ea25344ab88fb20f214fc3588557128a16d425784c712a6189c20686d90f9e202c406881302621edc7998f4d20ca019c0ae815706aa042431d84f70abe0aac24783af03023b8a5fac3f90322164c1a089910d6e0efc7a58bf5232e453c4d0910d0c4e1b6440b879f0322465c1b991090532261a5fac1910b263d2c1a089910b4226ac5788adb0aae138c29f86270b6a133c577840d17ea2a84362910497eb0d040c8899115e21ac42c98f4b1356155c2da84cf15de12bc9208a3520a219d45fa8a7c932319b42a7858f095e48d44a688fb20f2131c08d89451322254a91ac66d095e163c2a790211e96133c4d58adb15de046c4c8c5490c4e26428aec72b0db1)))) (q (q (q (ReplayFast.packedGroup 6 0x1ed41548179049a044c10a815d00fa07fc3e086cf06460c8492e8315057e173c02c47c18b4e1f049b780eb08c216141a08ba28f8342644ea8a16842b04bc09881491e86264c10a47b5a59e0844109815d24e2118484b47b39c7a337c6e08f0b014217b40198bff22b202e2247c11b0d6e095c9c3848f055a18ec31e822b02f209343eb82452702337c6e08f0b1c7a00cc371c643014202e4265cf7d0439123e148837b02f111c608c814b02923cc484b40e1887602441c4934b224a155c2c990a1140e22e484c812d270e126c1a080e106e60df455084db078a1b14929879925de2bc221dc3f926950d2e0ab815906960aac1ac8175228e15f453688af0cfa0162048d34b224a1c2c048811b0aae119c607859321424a343018f9d02ae04c40969349064e1aac2d58087248e417c066837106f60a444ea915d085b189c4fe434b82ae083c0ac4091a142024426591250b56021c2ab8593069603849c9434b9152411c4654091a24a16ac043846707124d2c38585932142136c216809105e60cd4362925b0696283457d9099270e3d141be8a87017a0dcc3719280869704241a59381250e42649c38f4506fa4dc405e92810f8205943cf92f902f10d2e2c6897881230e244ab8557224a1c2c9a58389085a119c85084db0b56021c29f858d0d620d2c0b293871e8a436c53180bd1546496c048928086971ac429f84af0b4e27943678fc7055627441d79051069619bc40687091e6615ec27b8537021210ec82d442d825a04c447f85ab12ae1b14096812308ce14fc9c2910887134d2c85084af224a1c2c2ab85ab01ee03e48cb90bb099e43ac3da812302624e341c4801d085a0074506801d13fa4e143e3442d93ee280450189e10a92189c206859d09c62aa21c4c557224a1c2c9c68593214212bc9a580f9232e42ec26780f721d61ed457b813107120ca45564389826204bc1c48109023223845818ae911be2c34509845b081a3ce4917817906e2123a1c4c0cd06e22c0c5748b0d14262ab422d853d07ce10342c68389078a1e543cb87990f6e1ecc3d787cf08e21a2c21647b5a486055c084939515ee2c0c5748b0d081a14f42c687b5245d123e3e187cb0f6e1e7c247818107894e5600e8a07272727f48238a0ca6974284892870b269603dc875938ba7162b42923cfb50aae48141fd9247254d4e465688abf010e27ca9c7c63b0422084c0aa4f498aae3d229a5d1250e1624e28e5c057239542be09681869e93303c08d8f4907fa42bc0ab40e18b4e059484c812d030e038437d80e524e64d2a9c6d0bb0aae046c7a480cd208a417a9c5c01d13e523fe1fc88fea71304640ba538787664262371c6e307894e169c086b1010e2bc290ed21d11c14e0e05480eaa703284c3588a0ca6ff08f49bec80f26b94dee3158ab693ab0e0c1bf838113a91e9e3d380b8a6f310a48d45377803a28fa457c5a7115d4dd63158942a6e72b241f38ab695b304bc3f94a2d945a28fc3158ad89e93164c850855702364a34953880924d2392c34f84c71e914b0623791a88b9b170c2e65277a582257a20cd27715a1016621d805908313d262c98557181e48149538809087217747a450af825e42ba9b8c6b1150d29664eb839114b14dbe7a18f4507693d0e098812d0769125e0c284968c2b18547a1863a9d8b3b149b6ca0f1d821a2c7614ec59d8a3b2c3488ed0a6d73a0c6d781e11bdd4bae36192eb25414da61d182bc9a873b6436a8ece8fcf07b40f38d6485f7350c3f382fa9b130b946c45367859e3a02724ce4905920b7c6c54e499b2a0b4c7245365840e3d9a9b1c3451d45398e2a48e628fdf00ac2f2842909e20fbc3f7862ea6bf05349af4c51805a46dc6288bfe9cbb080c72e5361849a36329afc03d041e03cc9644fab9a020c347d5535d8bda08f48d050b58b2242d2987c201238941662909068a0ab184c34185c50c694006157905920453a2e1e483d707a63a2a7f4cfe50b06436a24dc5570272168c36783b121b640049878fe90afa16d429b849b20a94d6e03181d8a143155c850535982723c6a03fc12f00fe3cda9abced51b5e08c471447cd872e1f327cdcf9b0fb10a0e14186191ee1196627384e90af215ec32c53558bf2101a12fc64304bd4d4e234842707d94d462ab85ba8cd308ac3344fa1826215642084e5d849a06f26d6cfa103b6018429b4d91879a0aaa69dc251055934d6009800b012d347e0a680cc85c7347c1718d3505ca0b2c69d4d1f9a3e36446d682d51b15364616682e71b21347e68f8d23059e349269ac2e31a6a0b4c6a742e385d20b8c1688e5c9b03004c005809299433604650823f046a31ca8edc02f23b601ba9a7c0a31f1a031c3a6877ca69b072c002821ca4430de47ff42ef874e0bba86cc4d5102a406c0668581008a11fa1cec39d21b12056886881482d704b40ae922101ea05ac0c35231899e48c29a5cff502e90f561ea83c71cc94d269468c0f0c06046c2cb855302aa3e74336534782363ec29a2c3c706b54d0e17f82b8a68324c4482819512954cfe99f82dd05a2394a99fcd45058a34f2915d22b11e14cf661f84291d7d4cee00a801b01d54ce608c92a2a3b7476c0d951558a8a455299bc7fb1f2617ec22a5335814e08a28cdd19b07d94cce0969012a21706948858f92a66300fc0e0532f814e0882996c6a305754cae02593298052) (ReplayFast.packedGroup 6 0x48ea3c4c3a702ee2a1a258c3cf224910ee09683a71e8a0e8421d888321de43c4175d2a305d510ee2ab901f21410f560969049074e10ec1ea87891106221453a8a8109621f1c53d4789887604b482483a7098612ec539443b825a4a7a1eac12d20920e9c8cb843b14f90e6e0b2901a85d70e9c1cd83d505d606ac0d2886f264606940d583c71c9d0f561d3839b0b92004443881bf0792008c2ed936926450bae17590ef07920332175c165074e0df41cd887b0d8e21f48408987143e2a1c1ba82af065a0f540d7810f0f120baa43ec3c9037605941d3839b1f1621f44c38a1f150e0dd40d7810f1a4521f60b28f8b03760bcc1d3839b0dba3f0411082af18e921ee1d383ab15291ebe3d78d3f028a2fca3d7c141027e309a3c6c39308671b1c2194631904e1ef43e7434d881a12e4338878d2181022e1cd8a43011625fc31889d3069a294c0cb900314890d3652a90970a920e6c521863113a6022c4bf90032466420c5228a4114ae0d3431387cc8c63022c4bf81930322294c5228921212e29542a48087149a189c178870b0e52295a1cdc08b12fe0e6c4e981930322294c5228921212e29542a4833b010e293431382f10e1645bc52b44bd89c61d621cdc39b14a629543629097011625fc09384bd148a4414045897f20d6295225ec39b14a62954045897f024e1e0c318439b811625fc43e887b032e29140b289210736295c812908114a2043c8b6439b82ca4664520808b12fe1b1c1cd8433a046209480c83d5824e0abc802408b9242442452283d51486022c7f78a508117442452283d514860d4c8938a53137a292c2a1808b149a12f41f3909f239a042452a87df02aa43c43d7806708662862045c4ed221229141ea8a4306a626f4525912714a6295404581550212046479a87552515022e8938a5310fa21ec03b808b0106286485c81091a2d0f5652a82f3137a293c4e99109148a21f443d872114a21f04946899126424cb49228391055e0f524ded137021244245228559011a4574521912714a621ec4de8a5122db29548b5c6b10d8a45aa8aec353221d44de0468a4f13a64424522887b02aa0c9c1a98a55148626f40db8a50949f04b48848a45149e404c52b4a4fa212291409688d514820e5c8938a5310fa21ec7a28feb253e02f45258a4f096e2952893c8cb212e29543138549077e4d2c1e58a570e52274a7a0c0451e8110c62188824a1631034258867522e642c440e5109877e232c529837b10f621f40ca89d321de0332408c8110161437613f82a8a18f0ecc73350bf84fe09f498d5097949642ec490505b96b21a12828c64725ae438281dcd37136901d629e83e70962103403a502d84e24cba814c12f02b93fce2d285369fab0abc72847898f0a1e2237bc02f0ded3f1e3f38c089f6f134c2414f9d8b0606227a4c28d23a13cc618391d09e5f00f40904f27808a100a396c3a70e59052e0a8814b0a6d3c2e2e786389dc7164c2dc4e6d84b601440778e3d81861d343b94e2d84f246e26f9c143005601c26eac1a30146012c38c4dc1885200bc32e93269ab300e47db4d3b809a183c0f581cc9a1f08048144cdf8f521ce40384bf5841e05341b04be3807e47e25e9c97d1fa92aa60209122954700a423586f694db0f4c1088d3a942f18bc81d8070940711ac49e4a0184ee2fd24f0c5f307de449c0d94993a17e05d23e1c7c3245d25e686d8583218d1f6e06c90908de33cf429b456786a61b3c191455f8dca45b225bc545096e157c8c987b70f7a1f6c413859b0ac21bc22afc5450d86159c2af881e82ef165c08d855302ed1f0e3e187b70f9d240e7f990dc91ff1644263847e8deb00fc0aa438d871a1bd2465d1251173024438748af87a238a2454c59924411f2e84b815c8f8f16640b290ef02e91f064c889bd24d11ed624e86868f6716649448484887b14dc21e815c8df70e5c48f46f78bce4c1a24dc6110c8a09749a6448f9f123d9407785bf0fb111c6295851f0a6614948b88213087a18da21dc4bf096a29ca216c42d1ad607ac869442d835a07c48694389805e2f8a1a5ced71c5209746f743158766039c384857f0b0612b4299818e842b1ac41a38978812302441c4895e81c31aac9469276812310ec070809102ca0c54946938104290c5685084d10aae1adc81b811b1e92177495342158aae4d2c21d91252142164c385838901c21344263809102ca0dcc0b38583042a05bc1bd834b271e093409882b9062a10b46e082d11cd90c566ac8627120508560668119042a18ec94187b4842b10b476640918aae449485085930e164d2c1c4843b01c21344263809102ea0464089811b0d6e08542bd857f0dee1be4793909927020c5435b81790fae0dec122848505224d5431e8e3d1cda0da47714315a13205d408d811905520aac076822b03be05e412687d7048a480c24280af080e4d5423885cb0f663cbc7fa8063064a275477386fb1be508562ab91252142164c385838901c2131c0ba811b0d6e4d2c21d84d10122123c0bc8371042a4e0484c849b06fa454419a86c5078a1e643ea902d0d622b8210ac1750232169c89b82ab0f6a0aa40bc82450fae09340ef822b0f6608541aa81fd1f820c5484c80ed13aa375477386fb9a1e38b430786431f350c562d386fd0df64dbc18a8585260611840754315979a1a2c5e9421582ea04642d391370556)) (q (ReplayFast.packedGroup 6 0x1dcc3a680c694a33dec20e87e2949711bc5dc46838b8617143414a0388da2ef24f0c4e52551274e00c801f01d125fe2cc90f6928324f42608940918323046698ef308da3be2490c4271405127e2d28525093e161247bc579094923a674d8ec705b63c22460c8c11e0a11ac67348c188d211bc66d4517814e03a217dc2fb1182145c69182df1a9d23964728e491d0123969b389d291830bec28b82d705b634920afc15f076922de322825d23763e1410e484183fe2102145c31105164c02459c2eb213122c621483ee914f098c9a748a393aa2962450c02f264d1e2e01d878a912700a48e140758b1a01d2448c03b13c1159e0988566911f17ac9a948158b2220521f8c5f307e109261248f98910b0a3479848818c8e402a43ac2ff05750e26033838890e717bc6ac486d8d3e2f92434d0ed036d21868ff81b6886700fc2194657815a195a2cfd073036d14662cf85188ea7152c3a948058aee201242fc65321ad13d629f84f490bb16348a04855868235521f8c03b07e10476096811d01a5213e0a18070909b16642cb8408909702843d3478b8be61e2c0d9484180ae38b241ec10309fa20ee0228120851f0a3c8d54839907245649ae4839806611b405a4833820e3ca2168c2d105aa372a26fc4db2412137a417d11d11ed207e09982be903b06f40dd85c50016089a3efd32f044205b40c547bb8bda469a3acccdb1e0a08f46de46f981861ae63a2873a8d0304e478e462d8b8e421218ac67f0629144e04388b28a231eec412834c8967189c8aa444f889e217223ec4b30b161444289859b21ca2072227c197109910c6315906488470f7c1f184d50b2211fa0dbc1b711c10e8637290c2857b0eac83741b7836e0af421183a1057a10c4043883b1165108e0c9885887430af49058430836f0af4218920b07be303c218884707420d5c90f8353064e0af446088db119a06dc4398891097618b21e3c20b25650af621884e7057a168c2c988690f061be215ec8690862007c00c83c708460eac98d82bd05461f7a15ec4310846404c29a83ab057a1c1c85f8c20857b17242e886350862108c34083ab20261ae401185db20060af41ef80110032113c04980bf09be11f449f87591dbe3bfc735836324460de476047598c5221d2227c43108461a041d580230bb6400c15e85d7003e225c114844e8d03175c2e486651152199a227c431242a0a8491183d71c15108e2e884230b9216a435c85d70d02176c0b284e723ee48143598599089d108e35c9205086223a4151842311821d6400f801926361f7e14b80ea8eb30df441f84bb10961b0c40f858912ad1ae621885d7003e174400c852320263d1478d8681074e03ac15186b88da7148c80981650b52139c36946b982ca16a427386b90da7165c8fb46b9a42205944bf844f8b92174431a85d70e1a199490e8f50878f008c2ed843120060af42d483df002217246079099025a22141d583a10da6013c1e381511f261ae4171443188621d6446d844f108d1d66218889d0eb21f7c41785591066292a417c197105d1f7e3ac88e1113a10c4526883d0a8a0f7c607808d110247d4311834110721f7c3ea86d90dbe1ac43628892907343348e688b08eb32274218819710721d6442c48399146292a419c01f003216a409690991e8a1b4c1d980ea8eb31564920921e886323842ed85c90862227438b87590d664a0c4558627243a3c3a3acc597111e481c42c44bd824e1d62218c5a309ce164c25e84310df305948fb4431897a22744608431114e23944328921104e1ef440c8191116e21548cb88408863175c2e884bd0d024a0c460843110be21b425c86270ce249e4780886109aa20ca218c89d097a1be400e8191118220bc31384b9081a16741ef8557181e212c4ab92270d86138c21846f98b56021c4508191109e465c41c44bd9156227425e86f911c2007443448359b92339c1178e428df302449068593264a00440118121228d12f6460840d0122164c2ce801f003229444519325241a1be407583b31e36048c417884112ae20d431384bc8df33d1498d85230df2447a528c091105e06444194a4f81b242ba526c19710b1292e0ca88329487036487545698ad245dc90940c182c60302444c8891a660b241698d20907b0f7c1f18599107925fe2d484e712fd20ee41d9214943f45246504885825a22124e9ce8113a6362472449d39d020b6c72449bd82de3da2442c01f003222124bfc59923ed23a637288e892430e1437948a38272007c00c923301d63d12379c6e50ce21bca23ec3df07c6166423e488f832e236a444cd3323fa0b1c1688d9c910f08349984885a1323d141d380ea910312bc8f988a290ff31dc64b8231196921f61c08a8e90f72b1c33a8a6e90e309343fc486f84ee3dc23e3cf370ab241da3c4c46f199110ee1218be28867082495643d5849e4d921e5c53f24750bae1d382eb124d0e8e793817485d70bac1d3898707560e9c54a83a306fa10ca1d1c3a3074e298a175c7c7025a0e8c1d383ab06fa0bac5328a6111023d1494f8feb079602f452e8a5b096e297a175c7c70f120e9c1d5837d08762a4c36386e510de162429d82eb07aa207a175c3a711120d5c87782ea90df0e9c1e58a8a88770e9c1d58a950dca0f3436287890a7e0df41ea843b0b12207a3e3c78907460e9c1d5888f10fe221c29f9023206a) (ReplayFast.packedGroup 6 0x15f42758b3d16322cec21388a5054219ac5a0846915b5229644f84c1114a2ad48c68add01b643f44fc81912712267244fcab315ae227c0cb8195133227dc87781569483169c2d28686946f00a48bc46518ca2120a50bc5952115280e2fd82070c6d094e30082530ead27661c789d893770bec4be88e4935f3ad472f83691c51266e6cf82c71b251fb63f68c0883a30d440e849778e16415a485c5f90bee1f8a483c5450a762c32442c00d012d1fb63f68de8909f154c37741c1808607023f7d2fd0cd51fb60f88d64831f04e406c818e8f8b131c845428d851a292c5e2474f96e22d940f18b288e2b0bcc1af45e583ee2212146c46b1405077630e828d03b913a68df877c89cf095c15542cf8f521d0c05d42cd8a52146c0ae41cd82ba0482015c4e716b613a4275802b049a2ddc0e6820316ea0afc1618b72839b13a427582bf09ce2d6c015824d16ee2dcc2738b5b059a0b3c5a7841d1709024e30c85fb0c6900ae2738b5b0bca1fe40498b1d09ce2d6c2f29177169e00ac0ef81f50406081c5b48b7516fe0134307871516f610a4427872f1f12073417982f503862dca38ac4e714922d6a2f2c09309ce2d6c5c287150e9e077c0fa8203040e2da45ba8b7f0bca1b5496a8b7f0c1e2c740268b7b005e10a431787ed0fe23e2439b81cd065a01c23a7c4e70eb62d6a38ac4e716b615f42b7871516ea1d3c5bf85fb1cba05ea3a7cb4f09ce2d6c38a8b7504063dbc5bd84f1012614a428d81570a4a146c049862308aa2c745bd842909ca04fc4cd471581262c745a7802b09ce2d6c27285290a360c9c0a1815b0e2a077c0fa820716d22dfc026860f0bca1b543f78b7b1ee6106c50b471581262c740a184e716b615ec2bc84e50a4a149c7b78b7b09e225dc0f381f316d22dfc8f58fc504f249ac5c184ad137619c44d7409389ce2d6c6c684e716b60814049841d170a1c545ba824d05b62dda049c4e716b615f42b7874f169e1c545ba84e716b600fc10284e517c647847b7860516fe2dec5c284f10daa28dc0f48b6924c6024a38ac4e716b636342738b5b0e2a15f42b7874f849a05ea38ac03f09ca13ac0a681208df701047d744ef8afa43a2273ca8b16ea139c6928ac689cf2c742778b49009600b437d841b09ce477453044e78f8a139c5458b7504221d3a37dca8b16ea3d3c3e244ef89ce2df43e28b1d005a3f145b481e3009a29843b4873700d601bc09f841b084e2d3c5bd804514c5139e5458b750f8a084458e802d0af6149c27380f71f8a3ef45b48b7903c629843b18f89148a0aac1ec87030df62442273ca8b16ea139c1ec8b8689cf2c743e28a8b16ea084427382ab09de295a273cb1d16921f145458b750422139c14a8b2f013e1c540f18b6923c60c045b982d314e91c5658e802d09ce08ac8e08a6089df2c740f18b6915162dd43e2821109de15ec29382ab24d61c545c347c596fe2c7401681f114c21da439b874109de139c1158a8b16ea241c5be87c51706242c037804b009a2d245b481fd051d242e20d8b2f1216119c05a809f169203dc89e490b963a10a45bd841b09ca3c9c56347c595162dd458e802d03e229843b48737120e2df43b18f8912161f143458b809217241c5be806f009601345a48b69170e03dc52281fd07b20aaa483c42b00de012c0268b4916d207f4147868f170520ee037800501611966026806e89df2c745458b750cb213bc0ef821103fa2dfc5b4804d005a29843b4873709ca13ac037842916f601ac09e813f10762d3a3e2c4e5083610a45bd847920b919662b7851b07b241a2277cb1d151615f42bd857909ca1494293852914820aac53984af14ae07c40f18b7f16d2069c30c8fc524d609e413a863b1fc219645a48187095a2de422085f703022dec5c289571216243c48384ef0f89295e016857d0a5229843b187691f121cdc5228b49030e012c47e8a5712252986273822b14c129ce58e802d09ce08ac3a78a7314c329845ff4a7396fa15e429287630ed23e2439b8a451692129c0258919097201ba522c25704fe09dc5c191bb16d129065978b1d148203dc26b84d51692027c52281f10c762dfa522c02d09ce08ac27291bf0ed22ffc0d985e108022dea520c56f0a3616d23a7cb1d0a4a146c0f881e316fe2da431d86190e9d139e292851b1942345c27381df14822c740f881e316fe2da431d8619055a135c3a7c74f08a1290627381df1a2e3284156856f0a3603e42da44e795162dd4273802d006e2c746928b4e89cf31d427292771a662a2c5ba8ca1170e345c2738b7f1a4231d42f88a4514322ffc10781fd05321da458e8b6914821cdc0268c5100de0bcc1c3842b16f22df407b8a73169209a45c14d339a2e2cbc28d823d1702408433544e78ade084431d8f4b0559024e27384eb034e015c012857d0af2024c07980ae9a4b13942758d23829a3cba690c60f0c1a2da45c181fd20e9345e6508717170d228621488a0994331d45458b7507a60b945bb4c75970a139435b4c218c8e1a125f9c14511252ef636a8a3e958f15f42b7817494eb29d45c24a8b89d20b741628b4f12fa2dca53ac5f7262929ce13e83d10dfa0eda537c57d0ade05e2532c4e909d60afa531c57909ca15bc87b840294c317842f893151709071e0288265038d297628d92bc94b716642414a598e7a02ca52bc19100d529562458a53a36a))) (q (q (ReplayFast.packedGroup 6 0x1f1218ac225001606fa06ac3b3062a04cc0db80d4862b0ecc18a80e70a6a0632467c5210a463e7438147db8b9e1f6a430c3811245209e07c84808fb71754342439d89720e72072d12101ca00922d8c57320b1128e1d881390d9e169c26890db12f206342be858309463f942d885368f7b1ef43438f108f9b197404547bd951219c43398a7e8e5b174c2ec86848de74a5426e46c78c4e452a2a5c8d1119e00922a4c08d242d14663728b1085cf0b6417391328a2b12b40db42d791d23b1c74d82d705b236f420e8d568a2328c451f445b88b614446d3823f1901144611d823d1981116e66e8dbf04723b221d0c58f0a9e3c944858970823b19b4267931f221a42241d08ae9162e2bdc581811d1382152c2888aad0d8e116a288d31f162e443457b866d099e2c0c8448ae910321ef4413851114261f6c8628a908a2319b48448ae9099e2c0c98f8b17221a2bdc40c87bd104e10c61cc86f2873b152c0348430823b0e8498f8b17221a2bdc33684cf16064224574816b10c2450c2a7811d14260e747f78aac88b7049c28c43cf9a6e29449568f6087434224886816b0b1e4c7c430866d099e450c2a785ab07420f3c57c845b138a05dc248c0871429116e98f910d2112153c2c791430cda133c430816b07420f3c57c85ab010e2a4c50a43cf8c4e152425783cf0e520d1c55787bf0f9a1cb42888a82874319b426784af263e443484485ab15d62b6c56f86710742116c87188270a2a1ef429c8491153e02f48c2808713f90f3e31385490e522abc08e89ab25fe26ca0b5c5cb215a25c208ec11d079e05aa557ca0725fe282254ac54f2596060c4b84a938b26225c0b2817920060dc41bc8a95155e2a4c196838f1d152a560458ab1152a049c157838f042e40bc81c836a96f7017c2928585093e4e0a171c1ab034a0b8a5bcc1e51bb12dde61f8daf03e23b3a5baccc91daa08dc7144b73846e30b25b8cc2f03d6378243fc855067e0cf44bd43498692385c43f822f1b312dbe42a8f1893ab27547298d9305be39d25b4c5c71e1527564ea8d9f05a63aaa5b0c5710aea02ba5aec3e107c612940db46a98b3a46ba15bc5dd0d96009415b86a881ab43cc06a4b5b96b604fc0a08c1496b72fc40a28d2a969f088499780ab030d2d265a48d2b1c320b547024b49969234bc1638e0c96930b841648d28967b1d5c2e3897c965f088c11085c51f011f8e81d87e293374cfc4cd8d26964b0b245ae4b239ac22c7658e82df05c2349a58ecd4505d2367a58cc03f0375217622d885c95af29c450c43238c3247241914567874a159a55ac44106d90c8e0988f370c7504ee18d861d027505b6367813902da0c8a2bdc57b262105b64bc828f031903ae02980ed01d605b48378d809463189c5184ab3a28644940904a8b8b0215d492849178982245a09dc1d703b21b3c09d4a75808625f42e38f9294e739dc6d08a7305be0b747598f871a8d29ce73b8da1058a3952538c29d05422472531c08302a929862bf86ff0959295e38785b89497059484046bf8ac21afa523c357229a05524fbc2eb20dd275616282c91b95263e61192d0907308f441c48a393aa228c1c7839513bd1d3e3a7898f1af608dc63d498f847a08c464d474f999a36cc1178e2a86631d3c7ac8330869321fc11b823d1aed0cc61a48331131d267609c83ad21e925c6909881b2491229691588a5032e064448448a5926a064c480489f8bd600d41f6474f8e9e25c47ac897a8e9f1d3c510833b14511d3e1998f5914450a36300824f17c611e44ce40cf8a6e49cc146874f019e227c0228ac6913f15f42b789f702e9033e07980f70ade15e4275815702ba0114531889f08ae120c45280cf168922962be856f148d1d3e14685370ade03dc079857d0af2139493988a508ce120c8d1802b133a2b1c0228a630836115c4fb813d02ba1d3c523c25102f11d3e7e280f309d6033c59480a100521d3c522ca590e611d3e3a78072819f08441ec82a5210e033a4fbc4e525ed26761278f731ede081c22b48c58bd207c45ff48a5851a14dc2b780f701e615f4865889f89ca23145314469809a078c03744518c8a097410e428d81e603dc29b85790ade49cc228847f08d222945dc8b25113e0a6c15182a1133a2f0c21489f7051a2b6a4fbd1a3005628147b88b6f03d627dc50c8bc9045e43843008b60940b170c8ec49f783d6097451b499d81ee03cc22882a30c75227e07980f70a6e22945928bb924e611a42bc856f08fe11442da899d113e10a45e180f301ee2c947e28b6f177200d42bc856f08fe11444fb8bc9140a2f1431d81df040e4dfc5b04a059f8a2dbc8d1802b13f22d84127926f140527e605081e3045e22da4fbc61314062d840f1937f178a17d4870829f0c6d267607b853724e611a42bc856f08fe0a342be856f246e05e2452d2730a6e11a407b85790ade11fc07984510b6a15f4275899d114a27dc25f80f70af215bc23f84c3231a2aec57680dd094a036c53d8a0507162ed47bb8bc093ef11ac21380f70af215bc23f80f30986463455d8aed01ba129406d8a7b140a0e2c5918f7716512676939853708d203dc2bc856f08fe03cc22885b50afa26744fb8bc0933b03cc235899d165215f42b789f787ae05e24cec2a101ee0a6c2bc842715ae29c45238ad501a212946ba8217005511a607b85790ade11fc07984510b6a) (ReplayFast.packedGroup 6 0x12c38c925f1d7d1c669638c3f085230fc6d786e123b61256115866a87d7332440d833102163b3c61f871908d612541f58ebe8e3300a4059868f0e7e3b5c3b3871b15463afc7bd85ff1b5e4384115889e8663028404f83311c51042e61f8029011e16ac2fa8e5b1a1e38a46f780a1009a042c76384e109b203dc2448d0d04b6031c3a3873d1f5a08ac1178a05140636ba085c08f098230fc2fa8d0f1bde013472d8e290142068c01480b30e7e1cec38d873302163afc82e83eb82fa448a085cc3f07ba109c1f5871907da01bc036810b0bde1b846a88ed9049e45da40dcc3f1992023c2d58ed511ba22cc76384d901ee12240668d0d127a25042378ebf1ef64b9479f881b022e171c94749419d9e027c61f804b0052023c059873f0e761c6c39987450dee031475f81931ef62ddc449493d811e237407b8d0d0b561364244893d08de3d0475f493d813e30fc0258029011e02cc39f873b0e661d1406281931126077c31d48b39daa22cc494c6911d9d22ce0478ad5095e3b54459822b047a08dc6d78e29140640b47b692e6916711b401480bb0e7e1d9c38d888f1d7e3dec2fc8daf1a1e17b445991a091bb16ac2708ec708da220e261893c90fb11b42358ed515523afa417c46d08de3b1c2218ebe8dc330fc6d78b7703c617d46878dee838f0bdc0e346db85ee4272286c301203912d636d8966892b11b42358c2287671d6c0664331a3463432177c49d220d0ab6913882b0f3e41020eec0d90766455a0cdc22b0559063e99e8ece811f14340b290d10a1a07741778bc903360cc45e490c70dc23b1c0b2818f036e125435c808f1fd612d40798c3f1352051414f8b0a8dc3174c0d381a90bb2220c342834a811f05fc875808e8d73463456e84bf15d912d64d889a6892b1b8455d419b8a1a05941778bc90336063e0c790db09690cc635c84b483370bbc5e480f705de2f2428684d903ba05fc8758495011f106c19881df011e30fc0cd81451599066e979819a892b077456742ef8a1a05944ad929f01b614cc60c84a70a1a256c06d816503164a7c09c81dd02fe125417786b9852a26a224ac4cd1a1a14d42998489176629848c787011bde125402889e125ca26a475f822b199200d404f80b10d7203123fac94b097e2502177c3b71d6a21f41c7839714d10776177889703ba1fd425ac6871dae12d43398a80896b2c0433a8a8e83bb0bbc44b89cf2006059406d929d263621a425a84cd03ba237457a810125ca2b9c75f44b581b64a7c29984a70ae23ffa177cbc9096a400c3fa82ef1d8e20bc494895c85df1fd40b282ef200625740ee8eb505d70e5c55541dd85d619cc76b849d1a1a061c09b81dd1bde096c714915b04860f345e18a7092531e344944aab8726297a1c7caab071e2a3a459c1e31bdd12d60b29099116604b487582bd074e256c94f86871dae03dc76384b515ea19dc57644b5896a19cc5804bc989ba3b1c4a7894a8db71b6c4cf4925924a01a4488433186622c2e1af8e8295cf2c2c1f38ae691eb23e404388f4959b0d6c7414ac9845e3322516c8411bdd26de3268fb31fa208a2354cf550b09143628689b70d52143489289a90542252c4f7c08716251aa628686a9136f449450846a98a1a44943548789803a2c4a354c94b010e25a2286c50d0f121aa44d482a112111e2628686a90f120a844d4c66b17723b523c4c94b010e2562354ca2d179114364db86a9142214348a192e51d7e281c4d487891da926a68a192c327023b62354c6a9136e00740c889a90ab91aa64db8ac90d5227ba564c9b70d522aec0438acc936f26dc318c90d032218c447c49b7914a450c4db909525ca2fc24dbc931228642549728ebf010e4dca4d4c50d22864b9475f899f13520f9c4db46a98a1a450c9728ac91d7e00743544c239daa417475f4ac98a1a450c9728ebf156e2af41f38ac897e31aa475f4a2d8a1a047415082a30cd628b476a4bc9a286425497292351d7d28b6972863b1d7e3b3c3c48a2c978b3ecc7cb4bc39d0636bc9b581ed108230fa5dcc7cd15e527a67208e6f06d23b9a375c5c71f99195632a86ea92cb00744b246a993d227aa218c6e50d52208c2184bb5995e36541178e10970f32bc6ca823d1cf929fe0c18a7e950319c45404b19963206ec0218154970b19744d54b83a29e27025c0cda9058a39622b4cdab198a08bc71345078aa615a42834b7f890603ec23090428f8b164412887c494cf19cc3388a66931b221c61f498b836e036c434486186fe21823fec4e525b6499c29b472b93160f9c4c6434d8972189c1a6456b897215aa19ac3350e5647ea1a6c6710d2e1ff43db8ff906992df60f18c5095071b945414805829a20122a3cb5d0a8d21fe1df887e82db0ec40b64331877e0cc2558c3d90e2d22c62f388b09073027c41c48c581ee405244fc02d11890eb6237889e831f0eb40c7488f805e223a557c05d26092a4e13f80f720952a26014876c887b156421e44978b4a125a541c393200120160a7880490fb0e1443e484f814639b2216c0670859085608782148c630fe447545698d46213a28aca490ad10cce4e0833315590f861f083e30a2911f633b863123290e3633b847d071929fe7b5866694a319c43e14a31825e01dc0ae46bd898e1af24bcc5370c424d6a491c59104aa121424184d11ee5242e2fa8d0e91d3197457b48d18b22)) (q (ReplayFast.packedGroup 6 0x3b5411e8bc303be184c2338273167203a46868f2d00a2027c31b80b90bf21cfc01d8ebe81d309cc59c845d1fce03cc02982ef014e0aac074864f090520ee0478261069637bc66486131daa04346d785fb040e280c18a8e291076083661f820d088e120241dc08f08ce0134014883b0e7e1a7218ac24304e6194c18a483b88361ccc994410d811e332476a8467047a00cc9be403b8076043238cc02d234e1da439b83d48a1b084456b82aa87ab01348d9434b84c2184c04782790402076400986350b8a17ec342845d234a1a242648255054d098604784671dae143413087a7187e0f5476787191bde07ac66483310052220c68691a3069620ec8dd48838052220a38cc3d51d9e143413087a7049e023c23381f51ede0fc66648ebf267a0cc438c43d58a1a0f54130c50d1b5e09841f88d0d234645ea1f8cdaf07e23b3c4b38def03ca143476b808f08ce46d43b7873d19920cc401980b292cf36bc130917b1b5e259c286808f04da3fec265c0ab203511a6767808f08ce30fc5bb846908564cf423c8ec687e309846d783f122f509866d7808f08ce132c76785e9134e38a41308def03ca3324167c94122b24682130c50d12ba30fc76b864512ce023c23381ff143207bc7418cc90662250439d8f651f1a0874686825704c20b3c8e7495d811e119c44f895d0ed1269e6d784cb1d9e17a42868ed7234634343f28def03ca46d43b7876523423322265cdaf0a1a3b5c047846707e238a432289a70696332419884cb1281269e76b808f08ce3f146868f8d0efa25763a0895c87e314346d789670c9a402a086c71b033e0f741f8800709da03f40868d231aa1259e2868ed7011e119c1158247199238a4198864512821cfc39d87671eca08747c6834b04c2343475a8fc51d9e17a444f91a1187e077c0f780f31f7a3a0a286c50d04563b5c4d38ed526ca259a4d3c50d1daa36bc4c6c23d1991143676b8ed50a1a259e3458ece92bb33244a0c0331f71143676a850d131a332476b808f08ce00a44a0820704863d9a4a0ce29014202e439d8f651f1a474c6868fc50695143676b8ed50a1a30fc109868d24363b1a494c2130c3209b48e4480f8426486a286cdaf0bda3b5c0168cc9101e37bc7e2850d1a1a38a44f68fac901f00b4047846703c6203c8d3450d9b5e00b47e2820104da186468691e31f5a1cfc3b3935d03da18d474185f70a1923161158880910746d441dd2e901651bee3fd8ebe837708ac0dd462180a6220a106c44d041911a6014809f148a4caa225c02d12810c3e2f592c0859f0c1c75a410b861e14da047c2cf1d7e023c2ff810b0c420b3c75f808f0bfe33246d78469059e3afc085917f1d9e023c37d859700820f7c2f48cc900660cc4058873f0ece2ffc0f28def034e015c813410b859e3afc085808f049e2922085c2cf1d7e023c225810a905f00a4417444b999230fc2ff841b089636bc234c22f1cb638a2225ccc9066236bc01480b10e7e1cec3b387331eca227c767844b1a1a3f142348dee8897396c7148cc926563e340ef87711dad023e1678ebf02163b54047844322fe24a4763408f9daa042c1678ebf1992112c047878b84562922047c2cf1d7e3324085844b187e023c2d5883b1d8e1104767878b059e3afc3038047199200a4085841b1f5a1cfc399932b03be3e4a41dc2cf1d7e3324085844b0c0e011c61f8029083611b405d873f0e663e4c0ef81f5265201346f7482f8e821cdc41d444b9b5e08f461f8029011e16ac2258ec708823b3c44f87690e823eb43c5cd0d118a2572225cdaf047a17b461f802908da1a3405d8ed70e7e1d9c5ff81df16ee17e43b842cf859e1e2c2258ed50f4f1804310c24f17c5112e167878b0216106c664882f08963b1c2268ecf0c4208ac6c646218bd6023c2d583ed0d16027c76b88c51a19112e225822b046e2f8c8f08e290b8a3b3c7a98d0d09d3027c238444b8bd60fb434680a1013e3b5c7148d0d0633090c14442cf9992042c3c582cf1daa36bc18c822f20a638a218cccc902161e2c1678ed5066236bc2f980350836023c2d583ed08d63b1c226844b1d9e414c71487a71dae0c6468684e91f190c665d88bb300a60c640ef81ef03ca3a0c6f7886f04ee07541868620863319145d88bb303661d8c7c48f65093608746f7825704c207fc43791cf1d6a0c6431047a7918a21046868def03ca123c3b181b287db00d43d383ec859f36bc01a841b105e0eb411e82ce92bb1a2c76b478b8f164b1c3c58c3f199200d4085841b1daa11bc1d687a90e861ce405d822b046e38a46248def12ba3b3c0f5932b1a1a1a2c1448ed692bb17ec10381bf127b010c066478b987e332401a810b083636bc2f9878b1daa1254198893d1d9e25068e0889e927b0cc4058873f0ece469c0f18fcb1bdd22ce23591a88f1736bc61f803508de0eb411e878b0f522ddc0f187431bde3eb47e28d0c910703d404b420d8c26083483e487d8982220a2b8c5712511206e68f809a88e3109440d410b8216332404785ab11ba3b1c56a887d11663b54441833101e60334963803d1b5e448c75f85f32352109476782130bea402423884aa91bb03e427048b382163324494808f08da220c0798d0d013e45fc75f85eb098646a240dc46b0e33179c8d443eb8bc611bc9bc410b987e332404785ab1036042c76783eb1d8e138407b80cd1a1a) (ReplayFast.packedGroup 6 0xf921cec3bf0e1e164c1ce837106821b642b5816521061e5c85d9231036e1e6c2a7866d02d6292c25780d306fa0f143ca87990f0e1efc63a8a9e8f371e6c362837102ea0424400906b102e1e7c1bf83c490032b6c8b28ae08f372a7c5509047154d1e5e2b583410db2420c1b8892b0d8a049c791837f0f0e405a2b5c3410b260efc31890bb003a281c4fe84bf208e28342a7927b0f7e282440090b113b60a543e6856a8db316ac4d583e511f642ec27cd231218e26844d990b1130d0f964d5808712d50e7661183410b220dc41ce854f20420f940b290790cda42d40ba84af023e251442189530c4e03543cd892687cb0e742a790210c610e761df8c23068216441b8839d02ca420c83c817506b63f0457e81090db2314426a8c1906fa1f5c1e284810f2a1e5c1f287871e6631d4553915109f131d636281271e41314635b892b24ee3f5236cc6b7229e413c728439d877e0dec1a0907918a206449c089fd121a189c36c88130f8a0a7c7a68a09073a2742628c96b262623ea611c3bf0e1d2f7e4959233124d23664d089b911b226aa5b9cb7317bd30560c88a1296e72dcc60a4c198b263c6c29185b497e7164c85485b495ab064448648f5928601a447c48eb91ea23aa498c4c112611fb6326824704da0d2c333430d8fda2b52085c30d02152fc623380b284c736ac67682631af12f2667d822f19d92c2e5858be0916300bc4584bc3813e112a38fc71f0e612ece2cc87ee9763169c37f885e96ef041415c4ad59d8230dc2148eb68d732b5435c4b0b982e08bc5fd4b01991a33045f088a119792bd6711822f1b4d2bb601f8f92877305941dc4095802602520adc52902b50086007802102412b9e6d38cc1045e388a56ecda11c3a08bc65d47778eee0eb21a5c5c30b8a0d2c0ec4ad7807e015c18c8fa1012d2b3629a90f88f771eec02691dc8fe746d43b9873717e5015602a87f2955701349944aa98e363c5a547c1e71cf92a062218d3491df195c3438fe7051223ba534c5731f2929862b990c8945b15d48814a1985260a5c1d94a178bf63e3a4d8cc17135330ec4d3c23717c1259e730868892bb37ac4a0c1e11cf924967088e7d04623652477c61b094d220e4418fc71bb1220e44181e30fce3652441cbfb03c2309a1eac5c307a922062cc924a90e7249447747ed8fda3ae42158c34907702841f647ed884a109c61c47b58f6a1f966d38bfb03e636523dac7b503da07bc61c434390aa21fc1a189948f6b39ec0f88c268bcb17943f646fb93c21aea378cd0918ca08f467646e1847a32ea327c1d503ae004c8f24639a62e1c0231bd3170e0917962f281e503d62fea2f2cda71872078c6f444c59d86369411e8cbe87d7027c1f5449d8c263f9a24dcf7b142e3dca239c22b044511a62d486f087e33cf47a243d5a11a07621a5c01304490cc638d8872863300fc8f340b7816e000c05d42efa2863dcc3d9420b84164acc066428f8b2644940668179228609860b38120830b449484a809a821b3d9424d40e98c1a18446f440b988361012047c41b0c7100ee130803b01d21e9c1278601187e4d94767808f03be07ac0df8def001238b2047c261007603a412793651d9e1e9c61f808f08ce33241988029017237bc026810d08f23b1c21580b321be01ba086c08f08ce00ec074824f0f4e4d941f88ece81d3098401d808f1b5e03a40ef810d187e21046f781e524523b3a086cdaf0c8e019c0f18b770dc237bc3098fc51e5a44ba074cdaf00760984047846701d230fc0868e29199200cc11789410e7e1d9c5ff81b30bd23afc7678213088e4022086c03b04c2091c13992b481d336bc130803b011e119c033802d01d237bc026810d1c523324117894112ba1cfc76787330bea184c994841b07aa3efc741410d8076098412391a31a1a3324440846881d745648d340e99b5e019c130803b011e09e430e8c2108ba03a48d281d904023b3c3f28e2915922572074c03b04c2187413c8c21011e44c42628cc91a1a242c234403b9daa00ec767818504c20a3c61f88411bde03a408681df011e3b54664846701f203ac1778d0d1c52027c12d823723a61df43a080b6851f04340ef80e9011e098476a803b1d9e3324233802903d607cc6f78e83051e31242f28d0d1c523ad411b869d1efa097a086c0e904c23b5401d8ecf1992043461f88411bde183c0c288411bde081407c80eb1a1a0bbc71483158c8608dc7cd42ef848609cc15340eb81f209fc24e8a930f6a0aac1d580ea821b3b5401d8ecf021a06163488ec6821b00ec767810d1bde183c0478261199200a40748467030a343404f80b30e7e1c8c2d680ef04ae38a4106c24322a50616130808f1daa00ec7678cc9005203a42338bb1176609fc54987b5063238a434e873f0e461c6c2d686f704b23afc75a847308ee061437f8584821b098476a803b1d9e332407481f5051e31246868e2901460fac37d40e980763b3c1308daf021a2ddc0f28a2c8173019c13c861d03ea07647b780491d7e4cf437b802f233900ee76a8261011e184c664883b0076280c106826103be17ec18a8e290c26280c20d808f08ce00a434e873f0e360eb437d403b9076077c047834b1bde332476a84671b5e08f40f18c3f007638a412a86430142250439d8f650fb2474c686825701e60a9a01dc34b1bde20ec6d781e3187e023c1308cc90066))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40c218ec24f15150aee29a8f430e0507761c2839683a3329411e8d86828f3d141ce931a824b249c07389528247166418e87d281830ec484c40a5832e25aa04ad153169e14d431c4075828e0de404580c1028e0de4178866b012a4c7c35b80a5212a449409181d1024a26cc4d089b900ea2702092c0a5012a051c1bc931f0d6e0bc433580c1024604944748f1283a3447c290859316b244d40ee89270cba085c7204125814a051c84a8ee30b56025498f8783095e03040438a0d121a27f45098b590c4e043c8318a0882474c7c892927717064c7c32e8b591dc612bc84a812515d22c340918b02824b1e0c98f8ac12701030604a8147263e0bc457880a51dc612bc88f85230f0642548928af7140e26ac56d894d068e043c35885a1024a189c5ac841f15de1b140608753154229f403481d11469077611093170f6101d63138074828f0cec56882f1012a02948928147057607741d3833b83ba0bc42d5939103ba02940a382bb0d6e44941fc938106823aac822836083bb02940a382bb16b242ec2c9809505e205940ee817502120cec5748b0315ee2c3454886750f850cee0528147012a44947f486b706760d040529125028e0aec04a82f10862029404a8fe902ca42ec2c982f10f350aee15d8939014a449431842bb92be164c1788095014a3fa4771909509b6447c467851b0a463d1424b86e7057644941ad86b708460cee20c833a88470d0462843a7982a10c21d1cbc1179e11bc5a2435598962fac2378c5c81b307946094095814a0bc404a80d922862d6485d8b1707460d5458643a3a24a27021aacaf7021e2c0c5288ae881b3257c04ac0d90129048e087885c81b302948a186b7223e148c1bc9095224a0bc42d580d916b24ae41aa812315d6411c57c435595e2021c3e68f13270223543de4123a2861adc361808b02461a643588b851e25048e4d5812315dd03664ab89610d86253434c88fa812b02948a1809505e216ac06c849115f1036604a80a5224a0bc42d580d9217600749c58afd06824e0436b40d991d62b5449c409582ca164c052911f02ea04242aa82f10a9e025457c8ad306822c4427a8aea812b05942c980a5223e0d540ba810916b215542a782f110f60d540b28593014a447c291818702ea042406c8b5903120df42aa854f224a0bc404a4355814a447c0b2855505e2164c2a783a30d6e49dc91a8efc866704fc21742f1814a164482b80a505e2164405285b3066616e425784c711f602948a1927712ae447c291835512be24344a289530b4204943138347021e048c0608753083e258449380690d8a24740e8892a86ab02948a1911f0a46400c0b281891e8a4d141d3933b0572257c1a38c50866724e447d8631014a447c2a78ee306aa128c35b927706650d5636c8ad48677458c1d08eaa86670d6c98c8eaa842b279c2b54147814a450a091c3470ce20852052c3d70666029445c899681eb133c77840a586aa0ccc2c983d7014a019c55f814721762ae425f833b0a9e49ec404866d0a0a2b1407a810915a24e2c31383471e8a048c3a9433b957e42ec55c8acb208e2b420a3c33307ae0d5455f813d0b26029403385ab15a21c3c9c89083002e2a642aa833b0d8a16d42218699159647c490981090d56051a1aac33307ae029440b90bb221a13542118355007a1d5485d859314ae2ae45658ad127162b14206862709c6420c2ce84bd153110c627c89c0828f049c2a681471fc644521aad08f06aa1604004897e87cb0f944e04355a11e1604849800f12fd0566098835502b1025636186ed0682200446c80950a322bec543847d15e1025636180950d32085433b8aee812b1a6453e401782ca005c00c8992802f05944c980950012005c02983f0842b153436182150d621afa0cec03d22cd02ee0b18430814b02943cb90bb07ae02ec19988cb0e1e0e84841882b0f8a0d1c4e584bf033a133c0a28fdc833b232c1d09083217620ac1a3819d06f502963cb83d70b2602ec19984d5232e295c07d8799014921ee5698acb15722b145288abe82d705ac4784799a1060e823cbc3d701760ccc3cb88cb068e23c23cbc3d7066624da3aec96d010e26b21d0c9891e31092e514801d139105ae1a389368177205c85d879901220f5c19980bb0a9e4814886938b139e431c8418a4b06b60dec0b583a101a61bf414f8245049a0754125879715a1092e6158e9f196638546cb89f91bb906764f88ab715860494060829514d502ee40b90bb0f3202441eb8593066616ac20c86b710f605fc0b2908306b630bc0ce875d0e7a24041d1837b1d2608ac0178cb7016202ec23780a11d4a092c70c490188ce0dec65b822b016d21ee19983d72716205a415c9651329205e1eb833312710e5e1cc839713ad1f5e7b68227090a171487d44598b8a11623e7ca6710f51f1655e801d13d515ae2b591d715351efe2728a7e8f3f0e64480479987ae1c3a2b5c3990ad51e5e14f8a268ad70e4c4ef40a5a21a1354810859306f61f5c3e28295145a29a40ba80a525c10e7609c83b686670ccc1df88ca866715ac1ce83711846420c556833306fe257c85d9231218e2ba45818a91081a12e433a83c50f2a1edc24987cf017a2bdc26a8bf28db325843cb882b0f3e0cfc36c4797a18a408c5ef46d9870a4be22b5c56b073a30522b5c39d13810c26184835a89f342ec2d589ab09f2) (ReplayFast.packedGroup 6 0xf7c1f18599227512c60db83df07c623fa22fc181109d095612a8a1f01150e0e1c1838113b90cd61b986b1066910b60be87c08733489c41287d50d8640fa173c6c30a761b940b183992542208c41287911e661f54889903d05ce44e21fdc07521a10ef62b3870c875707846f4436f8f2a1e743c7809d0b36158c2b0836e872b164c03a8ffe871f164c03a90d886f31c4c6c34351a6ae0d446e482351b0d0d46116823b1c850d3e62c81e31bf90ce636885cf12fa0c8219bc42d21a62fbc600431d97122d9a17ec2fd18c208fc67842fd847608e463342f198e6325c0f78c9e8543117c241429d96b62fdc11a87ae852717342fa8548850f456c98b9310838b29243f141b59b963c4c11e8ce880fb0a8403e4185836e13345ae417787be40340db412790fa1fd2072c62b15d101f603e9003121a0394093807d02ee16ac4af8961010e253483c8e63128905de1d2842281cb257c03e900301ca0d442b588fb02ee29c4314807d200603941a885451fde24344b0927725d505de03e900301ca0d440938a71053a18a40bb84e110fa18ec1a28e9682ef01f41d28127053a400c072835105260fec37340e5824e03940bb80e500fa049c1499003074a29c414e86290c76061409e834f09623a141ca890c830b049c03e8185209a23ea0c2c379024e01f41d2901b0b061b3c384866f14e218a4066829d052604ec53a857d0b3215dc42f82550cb61a4c3ff8f330212256c889895682ef1c34538829d0c5218ec9b140e580fa049c149900301ca1594538829d02ee23ec1a7856b071d05de1bc85991cc2406c2bb818502ce05da072c379019a406c2c185770afa166403e812705261b3c1d280e514e21c2414e86290276217c53a8255245223ec1a78e851cf60d9470a4185819a140c1f990ad0f660e7c3658b2682ef049c99c81310ab201fc0ae86b709f227ec47240e582621564402815c80fb24ac072859306f23ffc4af807d01ca16ac4868087129a41e40bb89450d8e258203ec37901ca164c7308127030a237c47089c12672155c85082870f9612bc9a48af700ce2c340da807f025e01f45749191147e18ac0848ff0836b3fd4178418581ca049c0c2896b050e281c9a48a0d038a27f49c081b4838b02440e2418581ca16ac04388c901ca16ac0c283e501222be20c2c0e5030a0a1c4e242fba52248ba178c2fd0c623ce20e2c12726924ce41bc85931cc22c1c03f81b705e207140898ff505721adc0d288e4838b049c9a4855726720bf49318f39215a0a4c0e242f185e2044c7fa854b0e4221aa178c2fd1e7249640d290ad11110a1e1bc80cd02361adc14341c58b46049c1de8751053a29c468081c4850f0de480d8127053a0c7417d418586f2406c2c185810afa164c093931f05261c2c2118ee3223e131c2908701050e0bc41278c211c960bea0bbc37901ca406c2c1858120f2049c2c9931f05261c2c2118ee3223e29c414e8185098e148419b863b0e023d244b382f11842392c93b8176857b378c60981ed1ae50396072859706f23ffc3aa40e581ca049c15e829d0e1a257c35b896f24ee3aaa15ec379024e0ce41ed83ab05790ce60728379019a1adc09383d1057a04cc090804305f50af6072867512b105de5b88ea081cb0a7499c8379024e0a4c15e870d07b60ef4454817721d604b435b82fb034a1fec1278f93019a172408980e509ba23044a642bda666049c1bc8339057a19da19cc379024e406c066831d02361adc17d41c586723a246ed81c526e10af694692451fee42b481b82bc8a9b2f1411442fb91ca3f0417d407d80fa40a21c7ca8d162a1c3431486731d46415475442eb85d60e3a29cc1e1180d14ae6e18ea303da3162258c09b10e618ec61543fb8ace01fc2ac91b90af614aa1aec43d0c750c9e6818cf703c233ca0b9c32712d605cc4f24327a562256a15ec11b07f61b620b9c78d1429049e2588173024e22a415e88e111be28fc02790d512bd0af60b2900303be0d7484c8177057a0df45568af716262c5c2c584c1120e157a0b9c4b1024e14e4454900306f205cc0b29003064e0d5c0bb82bd147a28d451c8b95214514e609381df20060d741e690988963049c2588379024e400c0b9c17322c512c62589098824f049c150895e86a328440438af2824f0a840938351123a049c29c87530a9a16ac1bc890d010e18a44a6872920363d744b045398a72049c3a9c35311f51afe47d85398ad6256a093c2a112be0a8449587530eaa1afc093931f0a72258235fc6bf12d61d4c98f86bf23111d564ad856b0d7e23ea3a9c6bf22c51b9e2b588fa8d7f0de494986be8db33ed479c46bf854219de4af86759256243439089568c6342b417143918722278c1ca8a5e87230e444ec45a19cca0d9c71745418eba270a27bc54109ed0b060eb81d50b9e0b022ceca1113de2bca2b5c193121915964e988688a5704c42d386cf12f2159a28cc015110914161e88e8289f300fc88544f5a50a4dd2271c3270ac912f626084bb134912ce26184b28947350c7414497870a1e7a0fdc1fb01250a1e1438bb08687077c1a14491884e22ca23ec53d10410e8698c83a0886300a47d6442f80ea1c5a211c07525a50c660fc8318883f01d440a43a780ea03321cec58f15290bc6178892286470c8c8f14397846e212a15bc5db056d0d1e2958b7a867707ac51b428d851a)) (q (ReplayFast.packedGroup 6 0x7bc0f88c30810741846cf401b87a605cc00880f301f2003c005850b0022002c413807d07a6077c58c800f0792020c06980f3011a0f5c14d808b003604ac08a9101080e06d42e185c527024724112832703021d3a285c59916fd02be008800f0afe160c5348a6101ee01140129317015d14161e981728a071bf434144fb86560d1454b42e59b3e0b9475544f99aea0952258c23b047e31da0b0c07d02c2022a0eec1dd25da27d209dc31b03a604ea249c85510fe28a218ec31d1749113e4978934883f107c5af8ba305a62e2a20fc41f164a2d8a20fc2c505be2e4a1bccba516ce0b145cc431d96ce0b7c5eb42d18e260de46e58c871b6e36f460380a10bde12420c1c2df1dfa33a462f8f091c8e17cc050849082e701f42e686eb00160f5c1e48183228a180412981f523de0b4415186490c8e192c382859906de05d420f8165063601d40b9418380fa1bac0c192ab07ae27544be8b22830701f4375800b0b2a060c22786ef00fa29241eb84fb1645060e005859507ae01f4375808b04a605bc0c184ff12fa27520c1c1830f7e199c326831c88bf33846e1822f1c7d113e2ca8b270a15107e2cc83f994ca1aa21f1c02d03c61eea15ec2bd07c6079c29c43e39862078c6cf43c587a20f2403e83c501150f866c1823919450f161e283e1045a2b221f0cdaf0466321a171c2e31b5e321c11f8dc885c70b8c4c68ed485c708ec17143c587a20f2403e808b194a361c11c88ae85c708e467342ad9b7608e466b400b85c6002c0a0c07d0559002e00583d307ae01f417183c500ea022c5dc81930282400c7af831f055e0cb47294141878a01f417c808a80170f1403e808b00160f4c171936526c2292403a8b851632303c6be82a324ee13840938e37046e3362005c011078a0b8c007807d01161fe48bb89b5001600345238b8525720b8c1e2807d0ff245dc4da803f00fa022c1e98297165e2d6c11b814116e604fc6344141828205145ec43df88520cea1e2c07d05c64ae41eb83c5256d0ec61d883df1c9a0b5475243df87620b841638e6e878b0f1478991770d36357c1638e70878b0b841648d5f167a39c21d8cd5d1a720b246a0436b8c1e117a18fc65d15410b8e171807d063e426c03e808b063e3db495c807507ae40b48ad836a86df15b42bb8174863f0b8c95c807d01160f5c926807d01160f4c1a483d705be0b741b7831f10660e067c186b686df01f40458f8703690c7e697822f18d90b8e03e808b25720b8c1eb8cab07a60d24162924c85c70f4c1b7807d01164ae48ad902d07ae3db403a836b00fa3db41e48381205a456c18f82e30442088c05585c50baa1bea18fc52f0a5a0c7c2d292b900ea01f40458b37111a0a6c37980bb178e08f459f438180fa0f5c7b6836f16ce266c5b289bc86df01f48ad902d07ae3db495c807501164c5c1b5c29b252a1bcc05d875885f3197450342e387a60f5c4ea42d184a61bd495742ad965e0a5c40e40bb929e02ec25d894a8177253c4a440218022273c7fe927c801f05dc44d800f0bba17642e985cb05a20594010888b032e215c5278842804302ec1c082e3112a008446f82ad11cd0b8e87580bd025a0e041b98329055e0f143ca88430f0e1e3c3db929f05f20dac45f825d0976124c287836e85a3219c0ca800e8177065c42b400f801e235a010c6cf034e06ac1d881390649003e007807501220b440bb81a5035642b401088e506b60244171819101750b8e2e5908310624224886897085a305dc168400f82ee003c168c8d7072a0b42010c5dd0b961aec01082e285a3216c41b801d1131003e46b839510ce064446b800f214202ee1fc8852801f235c1688177001e172c1ef84cf083e42ec9898405116a214c45e8c0f0176231a1efc8cb10590ab61b982ac86a301d40bc42d182ee235c1ca886b11c6007442441b785a2457c69341859d4e0b146e44177a15a06940bb83d3035617641e485cb00fa022c0d4866719561d3c1a482c9058a0da46c2417780fa022c0d481ab036e0dd42ec81a50b9605dc0c28d8b0462199c70541b780fa022c1e88375034a06ac6d78e5f058a0f34282418582ee01f40458375034a0da453983d91d6905de03e808b06ea06a40d281ab1c0e35e41628e1107b226ba0b0c3d106a104a62e18a84804700440d4913e803f08e46bf4019a046208c3c8839300fa022c1ba82af00320dac0b0821713ed00661ba8a8280230064094920d002220fa00cc01f003204a40db83df181e48149068523253e113a00fc5db00463bd415f9037242a007c128824f2039007e094920d0e2e0066008807d025248340bb8ef509f10046094920507be303c42c8523036e0044011801f0032211c94f8193247d05de09486d3240904a60bb81290b92175c258866482ef04a42cf81290b560044011801f0032238445d8087072a48fa094c129113a061433788db11c215140bb88bb1eea13043f088030b0e1a5c40588790c4622ac9008a4c830b238409483e1108e06dc0088023003e006406d801d247d05de0db83df201a0f8c90e88e10bb6172435985d10c6604a438b920f1e1d04a60db8129030a05dc27c889702ca4a744c54185907e04a64668589120e01f4045884711c205dc91188bb20563dd426088ab0fc206144018128889f13e4281801d089d140e73f886489f3234c2898862898f150c72b43e3836e) (ReplayFast.packedGroup 6 0x4682208c5a908211c86214842518511c3672591c88df713fc35b46f59f621ada368c6d111f91bbe6e18d5b05d23c3a375d1c117fd1b9643a881e8db30c0416046d38aa61ada169c6d30db20b4c7078cad184a27e46eb46d99c8e33a470189f918bd1b4e73982d31e291b4635d89128d9f29945cb8b6505a62f5220fca65083d1b2e08c81b515b20bea352c6a512f912662d28498898313044f9896b032e01d450844c180ea1aec4cb8193159d06de0db8d931cea0ba469e444f89821b2c22744c1898224d2365c6cf0d963fb449846cf95763fb4365c935097624ca363ce151d3a08dc65946c58a7203d235dc195077e01d43c4895a86bb3f4c113411f823e1394118835700be0d72359c6ab251a4e0232fc5eb0cbd1aa62cf81748d37429c2424677995a31bc16a8ce886a3160c2b98350897b447406d84bc89f3039c05d422b845613e21d5c22b1f3d0a1e11583aa838b08ac143408b8456071203ec07d0115025611580948b9b08ac2e6467584561f5a339c22b11dd0d2e115834a8c6f08ac31b4639845618e2335c22b23bd193e115864e876708ac1d9466784562ee2331c22b0dd5198611590e08a2b08ac28a465784562812324c22b167918c61158b2e8bbf08ac5a745dd8456263a2edc22b0fbd175e115900a8ba708ac81645d184561fba2e4c22b2589167e115875a8b3708ac828459584562f8a2c5c22b21b9162611593648b0f08ac3fc458184564bd22bfc22b262d15ee115932e8ad708ac32b456784563f622b2c22b2259158611592b48abf08ac8f0454b84562eda2a4c22b22b5150e1158d74851308ac144453d8456451229cc22b22ed14b611587568a5708ac7a9451d84563dba289c22b1ed91446115869a838708ac0e1450f84563d7a285c6610115093e127808a89e708ac7bf425184a2022a126c24d0115090e121808a848f091c0454245848a022a0dec22b037906fe11581be854b08ac15242a784560a9a110c22b04410aa611582a8852b0a5404542278456089a259c66301150dee115837a853f0a7c04542918522022a208c139082111f611887a088d3170c2e38c7d02624b741de445f91961c5a216cde518663ab47578dc11d61103673e86d51d910fc66c08356821b3e2408643e583ce46ea008c01108590f2e0088e08873f0044808435d802211a21abc01107e10d4e0088a46866700444ce42fb80221f2a176c01124e10abe008839e8463004493e4135802204d2080c0110201088e00890ee83a3004482141b580223fd20ccc011206504be0088f38823b00442ef402580220092088c07d01160f5c07ac835249a08c40e840e5871e03d457c80e5023a0e3c07a8af10a7a0e542d5801b140e0f9457b862725b103d60728395023a01d485d838f25ca16ac03e808b0cba12fc08883e7025e1eb40cc862708fa1034043866b01ea28220ccc07501ca01f4045865d022204bc3d683e7097e047485d838f25ca006c0cc89c3036a2c14267866b1de106d61f3853d097e01f4045865d066621720ccc075025e1ee440c83e7097e01f4045865d023a01d485d838f25ca19ac07a8b02825f3ccc17d4111823a2c341ca811d0b56021c50640e5a1760e3c56d8395217627f42d5808721762ba203bc0770a2102be916899f0c5625ea03bc62901c9006e00d835700ed006e057801b147d02be00d80af00ee0d4c51240af803602bc51e8557223e0f6403b40af8a8a0cbc362813d00fa022c1df80af0b120f2c8b586b109662034088917d0f0a3ccc2798375055e1c841768199036244ac3af40af801e02bc00d8a38815f00444c8800b085901de008807d00ee046c08c800f015e04bc79c901b0cd60a6c1518b1904aa088c2e285d50d7626ea097c07702361adc00980af00fa0a6c15182211632095437589ba815f01dc08d801b00fa022c0578013025e28c428d851d0a421adc14d82a307ae05cc110875b06ba0d2422f8bbd036902be0088077001e3fd40b8816f0232046c089807d0536002c0b980af08c23edc52e90f701f249c203bc01114c6055403b80cd0016003c85c43ab8b9649b2191c23f1b3235bc0f38c04852708ec1498c2d03c23042149c1ed03c6377a112c22504762fa40f68cb4844b2f6c63881e718ed006e00d8323044a0f6401d42258646089400d81df00fa022c58c8293035e1f92191c07d06ea022a178c07d07650a4e0ef92bf00fa4d9400d829b01160a4c1118a1e852701f480542258036347c14d801b01f203cc112832305260bc43d381df00fa17348e484c50756142c63b81e918e1142e0f781e51915131626281ef16f113166b281e91b290eae03e808b046608e41d58d6b19d6358c274864d25e235a21d5c07d03d24ad46bb42f187a20bc2149c32300fa0a4a178c7a703be04f403e808b077e0bc426283ab047236c46b68cef04ca01440c0809f018606643b0874a898b01f42e691c885e3077c6608c81196608b40f082f10fda323a1d5ce7b0756369a191c0f9214203e400d888106450c9e315862915c50c8e03e808b003603e415680d30536287c32b80f3011a1ae48ad84a881a7034c26242ad80fa3632112c01b00fa022c1128d8d05c5089607c801b07b601f43d38115044a2ecc32683c4844b006c2b8411580fa19aa069c2ad047608fc63f401b8536077c03e83d307ae2c6400d81df057a0c8c041c52b0106))) (q (q (ReplayFast.packedGroup 6 0x814103817707a20f641eb807d02260a7429c8133026e08d411f8c97028a2f7209bc1371cee05146194137826e376473d8c271c2209646e0878b1cf104de0a289a7182d04ce09987b11cf904ce03e8133026e051462d41af9d0e0514622413780fa0b6c099ce17046632d2089d183034e07d410283d107b201f429c804302260c6c243810322ba1e2c4aa8120822701f4089817707a20f5c7e081330e16199c705413387a205dc03e807702260f5c0998877072a0baa099c07d034e010c089813309e601dc1c88751040a06941ec83d71dd2164c2a085710aae0bb2099c3d102ee01f41eb8876822716ac0d382a302ee06941e883d700fa24f40898133263642641e584bd170a137466b81371d85044e0d382a302261234373411380fa0f5c066853907a205dc49e85ab034e07d41028207054601dc1ec90310226040c7e081210a5a121c234411383b6044c0d741db970a382a0d7c31b0b5604840708d7d13d2049c2708aa5063d039638580e482ef01dc318807c8137406c0b4822080ff12bc05d8f2b024d01de03f83d1013601dc14d83d726360e6c27c407f80ee026c25783d1183101de03b809b095e0a6c03e807f0cba253483c8591128a16d425c851f12a61af413f8f4680ff05dc03b829b12be0d1414d809b095e1c2c4af89610d8619b44ab853f0c521b7c40988030d2619bc3388953219e01fa0bbc2970536247203fc1db0d6901de04d829705360f641eb807711da05dc08c807f122a130c48d4119922e246a03bc1db0232026c03b829b07a20f641eb807d0d7e0ef4112868d125606bc195854704e6366a112c2251b3236cc6b782f7125508964ae82390f3a1e6208cc225023105b6249807c80ff4c8403f411985361afa04dc11900fa0f5c178829b092a0e6c35f83d7023201f414b816d09620bc403b829b07b20b3404d891d09ea300a291c64d1fb5131649e81be8963046414b807d0b9a3f7a1a6c64d0bad0c8e2e6900685e30464112c07d07b20a5c11283d7019a046c17880770cc60ef49558c7d11c90bc61ec83d700fa0fec33192ab1eae2392166c32300f908963d382cd02a904660ed811883df39f40f48dea83b70a5c0d3c3d705e104661a681a704e209cc03b829705360f441ec83d700fa12c40f781a90b324c6c80d80cd11da02ac08c811b00fe19d2032c51f0a46019203fc07f03b507be069879903de089422d44b1869a069c1eb827104e60a6c03e80d30ae21bca1a6c297069a12c414b90790c7628fc14b829b250a01f41eb845a89631ad451f434d87ae01f4069807d00ee0f641eb8297034e0894139834d08b5089690d8224869b131425881ef83d207bc6b7868b1ae107ce0f481ef1add069e1eb8254831b3b2461d81f31cf901de03b83d704da286412a4137846638d203bc3d7034e01dc02b807d092a0356066901b007a04ba03bc27707a2035430c931b00ed03561e8829704ee04dc7e5807787ae01dc13b826d052e0a6c1e883d900fa03540b6c2cd0199035656e87b511fa0604044cbc90f3501de044818d052e01da044c18d0c46035414b83d900fa156404487c71afa05b423c86568113035404483d900fe069c1eb807d092a076e2cc875c831b03540ed80d504da0a5c1ec83d700fa242c0c68155003e0b363008043037d076e7e5855904da0f5c03e818d00fa0a5c1ec85cd02d906363d3801e82db0b340ae906d22ba14bc6d640d584f209b414b829b07b20f5c03e80d502da173424a8fe120f2433c37884f50f7a06341a288f5183608cc5f3418d869a28fa09bd185031a04dc0ed434d923e0d340a28c570ce224621a6c975069a25ca27ac4f5250a28fa0b6c29b0d7e09dc1e8931a81ab0a5c14d83d900fa1c2c2e686bf034e03540b691288f7f1efc64f823f1c751efe11a823319b91ef670a8e7b046632ca35ac07d00ea1ad43de83d9092a1e623dec07d00ea045417145b18e0e16c4382479989622e1a00fcae7003e08cc3cc47bb9aee325c11c8e108f3b320c0f08c908d6b1e7414b807d092a01d42c986b504aa05e413981690f72089c32e92bf146a18a422d46b58b261e7414b807d092a01d412a817902d2089c2e285d5257e1ad422d86d50d161eda3d7c59300ea168c3d782548f73338c76882391b891ede6e38ce504723b4a3d8c14518751ebe0bc87ad8afa1e3a3cfc47304a9136e26d879e8f3b01f43ce87a1844202ac1fd479f927e034a3cec07d092a1e5a3cdcc6318c208b46324799845a32023cbc07504a9128e2518797047e08cc93a45158a2a01f2258c4b1196a08e46cc4797994a1e5611a8ce68f23325c1168c768f1f15ac2bf8fd104411bc604d8057239648940ed4323a0f21252112c2251105007e00f8c9e85fb0bf43784293837606f40068c0c844b089414983228f1301f433ec56501990b3e11782ce827719f409d44f583be13d23c3c20305e11b6e0f486da8223044412a478586f6094232ac6a70ca91d7e113807c8ebb04bc0bc41ab83561a8c08e46758b9219d23adc00f0fd5048e52081228eb3174c03e475781ca493a0e9c1d315ad1d560f28c0a8a8f24942a38d770476385a2a3c22d046a366228ccf2b0a32151a3a9cb91058e2d5a2b3ccad058e31ba0adc51b02b5124e7e9856686870d0c249474f82d60d0447c474b8e7a10c2394c13916ed0b0618882c08133106c04c45a98ec6) (ReplayFast.packedGroup 6 0x1c0a015c10f00ca170c015829b0b8a0d4482d87008057108c03a8125026609541d283a902660194092807d00560a9c03a85fb0c0a128c10281b90a1e04ac14e8b49042e2612095cab302ce0fea015c02b0752172c2e285c30f0601f42ab897726a215cc380868515260a9c24c8b61037204ac559835282670494032860100ea0f140714065801e0192093cf130daa3c32032c0650b6604cc03e812700ea0bba099c12500fa1e5c093cfdb07561ba4380406580ca045403a8255024b01f42a48707075218e2032c06506a21c02032c07d0b2a447c3c180750b2616e41fd84c5127a2a4c09781f500c9043e290911e81c7006c1ed40dfa106229205ec055025d00661b881270032058c541892a8033049c495890d017a00643c688fa803300641bd40bd8f1a23ec03e9023105202741b88a830ac60e4c093810f001e1bb4096909921d60edc12b80e701c6037c0da925b017a25448c38942817b02f40878125096e2512093c1271272043c09989570a7605ee1cc895e8267049c09993471272043c0aec19711f504ce0938497121a043c35d89370a8a3de40c9882511e21f5494684e32099049e0879003121a257c173819312ae3fbc47d410f80ea256a015c5290a360a24015815d0afa15bc0ba84e509d64b32015c2ad005615f41fd402b821e00ac27285790ade04cc7b9848515e21c5c09984e51ee60e8a087c10f158d00ae563802b021f1594127402b94ca0a240878ba1172200ac1268753059214e45e6402b821e2e442b7857d1756049c015817b05122e841218539059207ca093cbab06ce2e42087c4e502663dcc144810f03ea31240158127044a076c0e28ba7171a0b0c5ce41c5989200ac0d7c03508de06ba093c24d0b3e21c411b81c4821f049c0e6810e83b7096459a41cd80860a2427284eb0a52146c0e64127821e15e42b784e502663dcc24282050b3e0a249b08205024e13940998f73048600ac0ed83e907ce07a40d7825883d3107427281331ee6221c0f441af8d3a056e3a187270cbd049e20e84e502663dcc443822c821f15bc2be81270af215bc27281331ee612140d7828902b6149c294832109ca04cc7b98589058e2e745998b2116a22e7c2378429021e2662163c2cd065a0b1c16c8b30858f0b1c17a8b4c85b313940998f73171a2c7c5c7846f08522662166c4e502663dcc16682d9021e0b1c3958b8c85b313940998f7316a62d5458d846f08522a72166c4e502663dcc59d8b2d021e1caa01cc3dd007222c46ea87a2851329bc101824d0ade15f43544225844a2eac11b8b3483e72d0c11f8bcc826704cc0f982398f1609320f9c13309ca40c42be901a83b707cc5d381db166907ce11c81f304b30d9c598423986ce2e32116c5270a520c845df8b9d171a2db45dd82f50daa2ab20f4cba7175e2e6c5d48b3516d611bc36a81e91465089611a8233168107ce01a846f072e0eb20edc5eb08de20ea0e2cb2d16860b5459841338afa15bc099936102f104ce09980430a4a146c22a8207266d04ce292851b026611542c481af849a13ba099c57d0ade049e9b0817a822704cc11987ba81cb044c6bd823901c9044e56e823301cb2b7464d822d18f502be1398fe6810b15a41f08233045a321203bc03b0037006c09383d107b20f5c3ab401b824e0394151811300ee0f441ec83d700fa021400d92bf08e5006e00d807d0ac2116a00dc07d0bb615ac2d382a300361584239857f044207143cc80ab0c9e406c4f0816d161e02ba0b6c2f9170a064c33340af8f6e1b540f98a3e810b0f4409380e50546006c089807707ae01f404280f704aa12542e684c909a630847ef801f015e42dc31e40af815e064c51783271475021604283d1024e0a8c089807707b20f5c03e82550b9a308403e8255092a406c03e82550b9a3f7c00f8663193a160c98880cd0d1e31f46c74085824e044c1eb807d04aa1254143845d010a033480d900d008a04ba093c12707ae044c1ec807d0cc605b44dd41338f2232ba093c07d00ee044c1eb82550ad6049c09987af013615ec37941a79b66333411c8eb082670f5c03e811304aa194c03b879e824f01f403b83d7022609542b580d302660a24339870b0136049c85e80ba8267044c1eb8077026505de348868f0f7104ce03e80d304aa1ebc04d875900fd044e03e83d702ee069c10283d10266044c0d78c1d182e08fc5ee41af80fa08144d4807d046a0d94622411387ae0f641e88177034e044c099822503ea08140ef807d059a0b6411a8233192201f4119823508ce01340ed81af04b2228466841af835e0b6c76e42d9859a0f5c1ec813300fa0b64175ce7d046e32ba16cc13300fa0f5c0bb82cd07a2069c089822503ea081410381df05b237ac11b8c8c85b30514233807d009a0b6c3c5807d1d763ab411b825916010b361eb83d907a205dc0d3811308ce04cc11281f500fa0b347088dcf1c3a013436d876f0f161e9437b8e1e859b01f4099817707b20b3470b823f192d0b3603e813302ee0f5c1e881a70226119c11281df05b20b3443b42db88521bdc0178cde85b301f40998177034e07d46e8823f19110b3603e860f05ee46dc3b782d905b61e943c586f71a5a14e47184225840e01f411287bf1c45089603e82251d9208dc66042258f7e01f20edc78b00f904de21587211d19044e089813387ae1e22089c1a703ea)) (q (ReplayFast.packedGroup 6 0x1c141cf89030a420a6c2b985810016446424183f509bd04ce1e98141083e0ac4099831d0016166432a819c82670f4c0a082b113a904ae4308938822b0ac409940e3853e0a5403e8a1b00124c6c50e8195138d03062b080e4815b080c2a540a9844e1a842898fd0811703341308178809f013c03e8075011614b4066408b8036450c35b801b00ea407403a807d0116045433185910599022e03a801b05c601f2027c01b009e0e9c021812a809f022c02781150b8e164403a82cc8117013c2fe801b00ea4072027c01b0116450c2c9807514de1adc02786088117450c2c985b700ea4b941ff808a809f006c8a185b700ea168c31d804f01c602b40b040218152003c1e482b100ea03041288245049a0a5406f831d0d9e2c8c4ea816f02e2040c160823b1f8225f419c85c70baa1a9c4de816307764a7c01089cf1ffa11943ad848082c7003c84187ab02461f6c250926101f607441a1801d1d4503061e4837a81530f241ac830705fe0c2c1b0813105624a340b180c1075e0a94122824d05b60a3c0a6816f02e205446e580fb05a61bfc2d380a882c70f241b0835905fe0ac40b182a504f609bc06581b7029a03ea0b1c00f0792093414a816304460eea16dc2b1036d0b66307831485ab112c6094133876a228c6a9401980322582065c2b10a7a167c09940c980361c42056c5c50ebe02ac056807d0f1e16141d48ee8800b032400280ca85a31bf434342cd9eae05e2052c0a514210b1e7ad88331f050a762b6856f1f5501fe257848100fd033e4f6843080cb179c03240a9819e149402f858501520a72010c597004242ca161d38b12710ade355928d051d0abe7aa8228853b03c424f8ff28527096c1ef401d8aba18a400e41b9841e066a0cec5130371047e0b28c4106ad00ae385802a81bf037c15b825100fa0ac4007807506f227545f285f71e763e9498a91170d6e303c4de84ff0586229408f80a908c23d1409c83a124ca253206fc2b705623e1c18e80df1f0e4a340b8816f14ca25f435385850b9e171c3528fc100fa003c03a82c3114a1ca40c380a9055e18ca06fc24501bd060e007819d029e1b2a06fc2b71f0e0ac418e8a6512fa1a9406f8213033a052414e40df856e25f41618f8705620c7435385cf0b8e1a947e0807d00ea060c38180df04760b6a0c1c2b712fa09441618f8705620c7435385cf0b8e299435281031f8205c40b7807d00ea0b3416a82d904760a4c0c39233068e14dc16d855b107a1124163818305a10b6e532843d0c650a4e11d807d00ea0eec452829105250b6603a868120ce229216acfc100ea3f2418b82011e360a4c47642cd856e25f40ef862c858f3aac6cf8e1b197249942f882ce8587173c2e3829f0c690afe6cf88911d290ade1588b23189e0ac44cd42b380ea037c1ad42b1803610ba156c00b0b321a6a153c21103350a7621e8b6885273cdc0aa8b6912f90a3e35986bb08310a26054805f056d096600980152616089a0b5c16b067e1d3a125c347030d08ee1898b76846b00a4035422d806a17ac23787f683ef006c1088358803b157400e89cd12c6092a0c9c30103ee0a4a0b1c0750e2606da099c19302c50196214860f00ca18ba087c1330d76043a09ac135064908961e9821700ea0d6c1b092330532229210dc7730e9a46f20f4cf6b0cd1022e03a828e804f0df498888a28013022c2c9807502f215c41ca8e61074e3d2c46585a30012009c0be893d007a011414f83610c7607a431e93770c761ed41b98a2726f507a614f834306c2160c6598e8f03d2385411483f9161e23920f4cd970be630ac14f80a10162124439f873b1d2e1d9c7b280f7234233fc6018f8d23723a7a045c0750b2605e40b383a71196048403a808a81cb039456e41cd83d20732045d10d0b1e3d2c007810100260e742a7858f0116484c4b88f7b0b8a086c12a408b9fa6086c12a808b053e0f3a10dc227052a08a210cc1650665085e08d86b683e7066438041e983d237c40f18c4283d307c43aa41cd839a36c20edc27104a907366b381eb17f9069e0d381cd047e08ec63d41cd8dc23682089c113176907160e2833d06820ca451141c589f628a41978a208387370c6b981eb180d06e61fc85dc832719dc11b8f131ce20b546af41639c1e34c416a8e468267006449d410f8032243a006c3490d8e043c0068b7326c204cc64b8235195d04ce11b823f1c2100360878193069204cc00682371b9a07d40de85c310de0fac67c400d991607d42c3859f037a06ec65b8c690b8e003416a82bf194d04ce0878193005e0f742f183490342183c0268dc102c634ec17981b9192e190c10c850f0266329a0dcc10f032601340f58429005e46741d641938692064c11b823f1c2608e47084193869232c464b8239046a0baa0b1c76f0f4a197437b410f8692385c65a8233014239f49b0823916e63a44214802907ba179c0878ea510e2077c0fa8ddf009a2a24026860f034634ec2d682f30436070c726813385620acc392410f846639f411c8e910bce1aac087859f037a06ec50583b0821f10a41ee81a303be07d46ef860f00ca18bc35886af11621e8c7c485c1043616b2032c4290fe21cdc555402b805601f40328515009e167c1d3406580ca00ac03e8075079a16c48a1804f04aa049413985210d9a16ec59c84cf054d019608a8591005641a429083cd06a2) (ReplayFast.packedGroup 6 0x33a40db8f13014217b40a081df03c60d641808e0280eb01d404180bd0dea229205ec37b228e005c15886b71f62154c087815720be0a4415d408386f6005c14f80830da6417a041c37b0106001a010c37b000e005c1588c071a4e04fc01088fb01070a7c1b0402185620dec128800b1b0e005c6438d2700620284058873b1eca008412b80191b961adc2cb85071f62154c08a815920bd001e1bd8251002e002c158824d1646266c7948015000e34c45fc8d271abe31bc01480e0800f0ac4126899b16463ca407e801501be005c00582dd1b0e321c60381a3014200c40a180bd19e6012c218873f0e66001c035884503be0af40418295238902f606f824d002e0ac416e8c07190e002c6c3899b1646039c04180bd056209344cd8b231e520414419801702aa062426040bd8562266c591932d05e6094414580bc81cf17dc16340df80320ac4755837b049a037a070c5ed0142050405882bd01061cec9878f6504ae474a06fc2b104a23a9c6cf85ed1336002c70d8cb90142005c16385f70106050200cc37b003101fe00b82b104a6167c3248c251ce2016465640198032002c158807f1c360b7c1268d8680ff006400b82b100fe30c416f824d180d01fe12880190d56005c158807f049a2c744ea82bd1f820bcc05e911b197102f6050802901621cfc3b380bd1bfe4d746b940bd805202c439f87330e4601348db82350b7a05140a08d9e80ff093400c86ab05622c744ea8fc106224d6403f40bb83fa3e8a010cc8723aa372200cc01906f6093200cc6ab06f602ec0b7807f017a037c0c3801901ee0a7c010401981c20acc00c40df825a0c2205ecf1b213204e41ad40bb86f61aac15881b7017602f414f8018817b1aac15881b706b20d840b083031e360ada05dd1470266041c7c1812521060d6414f927680ff0adc260406598ba3be47868ce71bfe049c03240598472002c158824d046e38cc2c48e3f26121ea439c842903be07d45558dd2803b005c00582b1183e08dc62e4017a6c2005c00e82b11972321c16f82dd058a33a46378f871959007602c80170562083c1e9801d033a10cc3fd85c719d219dc1b081530dca1424092401d802e01641588c6f190e0ba467483d3041e007202cc14d041e0f4c1b04017824601f400b8bf50246005c107805900fa007600783610d6e054c27292a70b2e20247c1836f0d3e02f200bc059024600749b082b100fe266c05d8fa5002d02ee158899b00fa01d410b88a4802f4d84158807f024601f400e899b007a01640b882170176005c35b81df083613b40b582be8177003c03a88a525920fc203fc05910661a8c4be838080b3048c9b0807d00fe00741588059041e2fd41ac83610dde06dc17f909900ea1b44314896880b3048c128807d003a4d8400782b100ea0c7459189d5007a02ec0a7814902de046c367897d1f821a942e786a70306015429b89bd08c610e4144846100b223040c393408177040c01e807d001e01d4452916702de165c4be8fc10d4a1ca400b86a70432092c7d3407f803a4d8400582b100fe03d41098a6d02e6066a03fc2b104a200749b0821300fe486c31d84471182120403e82ab04fe01d406f835921224d0203fc07f00160944109807d003a0ac4155921b0c76095c20d84470902230405d815b1c7102ee03a844f01761aec073890482b702847828ef30eee474a03fc00b04a2084c00e82b100ea486c31d841b088e01fc7828f071de60eb438d8e390ef63e3468a405780ae4c3a00ec2b1003a056c0b1812304a203e414f80f3052a3c1468d82091e22122c453804900a247146ff42098246094400e9361053e01f40b186131fae0ac46e48f1305d20b7c6af8bf51d4d048e9b0800b0562048a0b1d36100160ac40b18123824603d20b1c15b003a4d84158825101f2372478680f31e0a17a468d868f1e2221046ff81e5091e16a20adc01d00160ac472181238a0a1e1200ed36100160ac407980f902b600746c38cfd1c7220e43468e451082374c0f281e11c7e386c2fc84470c263efa00ec15b00824d84005865b056203d414a80f901e60a7c08880750246119c236917f1b7a3c0c5e58d1502c637ec8e391c90b8610142048551011a104400e416383ca0b62091c15b26c2002c32d82b101ea0a5407c80f304121cec7b281631a2a2d2c34686911a3a34648bf861314d228b409141638c860a5407c829f05623e3412f87d902c63bac700870d0041058e07c82b1108237d46fd80210d22180c0b18dfc84134d84005865b056203d405b415ba6c2002c32d80f901e60ac407a88c1041200d40ad931d016a028467e415b8016196c15880f5053e1cfc38d83ad0836056c71c84250c7638fa104c2b126c2002c32d80f51c6636dc689864300664c7439d8f651f1a1f6477d88411bed07461588c6f05c232e20cec20915d905d604f814082c7111c7c7416185622c8c17f81b68017002c122414180661baa099c2b10d924d0c381413181560aba092c4190d764e02054c6b710da0d849868359181e04c421b8fa68017002c282837a80170dec0928133015211cc11080ab0016166488c814106da05d20a0c3f3161d02a61bd812502660f4c14d8297001616640a0931506ba144c055821f2232120c0ba80a90a020db4540852f1e6e1b720a0c5c50c064464113412586f60f242e985490a26003c15881250c6e)))) (q (q (q (ReplayFast.packedGroup 6 0x6040a281911d6239f41e68a1a807301441348a528013001c00485fb03f601d46f54009800e041c07f80931986002461d80290042342402580e11a9a010c01c8ec9018a01d46f581f5037e041475d810f00de106c041849b08ee43fa087c09f0e3d0416014809f08521c7c99540c5800e041c07f8105004234240048c3b009600e4661809f0c0e1a0c75d842926561cbc3a280c51daa060437e8eb0820f001c0828cc3001230ec01480211a12012c0708d4d008600e404f8257052a0a6406381bf0a3a1d242fd8ebb0e663b24214806e820b001c0708d4d0086122404980ff052a0a640dd40ff800e3b440048c3b1986008468480ff1bd601d413486070bf63aec1ef8ec881ff001c76880091876330c0108d0903ea31247128ed500360a940674093800e03846a68043012604a403a8deb03ea3e4a03ac007001230ec01c8cc30042342407f824300ea389207fc00701c214b46a64093800e002461d80e11a9a010c66180211a120a5414c827304f214740df8e251bd63aec2fd82931d910026003803900423424661809f01f23b0c0498deb01ea3b4408280ff0912041c7128009052a09f42af8eb106d63b22004c007020a03fc24480211a12330c04f803901f23b0c0498deb01ea3b441028129097619ac50e807d0011041e21d82730b862ce2082c00700423424661809f007203e476180931bd603d4768825704b6083471240ff800e008468480931bd6014401c8cc3013e031c3a487470e461de40e585bf0c1e3b242fd855f0876087471240f580a209a452a4093800e03e4102809301cf210476240e1800e4a4201cc007019a001c01c8c3b110e001c070807d007230ec07c8ec31d921a3c768884117ea07ba070c007007230ec07c8ec303be330c0108d090abe147476484e91d7500e600380391d92077c0498deb03ce39f400385fb041500e60038cc30052019c0ef80211a12188c0f5818d1bd631247128039052a1b6472c87fb1d760f742f3842901c20fbc3d182b51ba9038600387fb1d760f7414a80211a1231247128bad00fa2eac7d586d91cb2068c66180290096027c27680e11a9a05441ea92b281c303fc4084039800e14742c3859f1d763b4c6a684f1007203fc0c98e5881bf1c5c76a40cb883618ea05ed17f1d7502ee02c8047800e3b52010c0071daa001c05d80471b5200841388cc301ee3b0c0798c3b017a006c76482a5085607c444f882f0ed102f600380bb008e36a401080f31876330c01482831bd6078c05e807d0c76106c555872f0e623e243b28bff0b7a46dc17981f7038a39f205ed2bf0a5502ee01085d3053d02a60038ec4808f001c0108cc301ee3b0c0798c3b1892090c6f5852b009a17140548007017a00a4213806d0e621e945518ec9040e1312010c00719863894050825501ee3b0c0798c3b0042106c213842b1d763b24023860703f6081c50b81bf1bd63b4445b8f4f151d00860038cc31c4a028412a80f3187600a407b8ec30176008475d845308d607ec2fd8deb017a0134522806c8043001c07b80bb04aa069402386070ae2033442684832062154401082071f2502f60038145027e39f46a68203256502ee003825501763aec4408f7a8177001c6618e2501420954761846b08e246a476480cd0bde081c20e8ed281531e2c75d4083800e106c21484051d7501fe003839a80cb001c171405980361c5a010c0070202045c0098fba803b001c47240198aea1eb200bc0171c8608fc652401784661e52005c0cd000f002c0038021000e0f4c003807d0f16005c29c807f0559005e003807d0016162403f800d002e06ec0de8a0b0195005e00c800700fa007415885890f16005c0ef81f500b2019203fc173000d006600383d300320ac46748083000e01f465c81d1059201fa041c019000e0ac46748c8707a60b7c65c40198032001c00580218a0a044200cc00700fa0ac429c85870a22080c2b38cb8800f002c1588019000e1e140108ce90d8a09340108007056200646748fa519a6085c7c38cad0f0a339c5a28b47002e2fac64382c51972089437d916919c210a41f18c9303fa3eaa010c785000e006400582b1010602a407a8021017a3e947238dcb014217b40a081df03da078c7558e0306b202ec1838e7506d23bb205ec2b100161e1405480f50106006405e8e47035e3bf205ec021000e02a4158800b0f0a03d47c38217017a38cc6db8e6901420b1474a844b22d23bda05ec2b100161e1405480f5010611bc05e83ad0f521d0c05b40bd8562001c0058785015203d410b8f870042020c21481af1b0e383c71f82c522d2386a010c2b1000e002c3c280a901ea020c00c8017183e2cac5948c5f180e02847c38fa5006617b46128c4b06aa00841f682c5059e095c20d8c3103be4c3437d8c591f56079416a40a981061e140038019002e002c15880a9183e317c00e80a10c863e941168c4a81530934041800700b2167a041c785000e00641588f13010614e41264083802e0ac43c28c5d0016390c0508083000e006478980f51b923e940f18ef90be60502041c0070032002c1588bd11e2637fc7c38e71010621c407a8dc9058a112c75380a91e19020e15881fd03ea0612003c37b049a001a010c251002e002c1588c1f0042317203ac48f0e7610c2010c3550dc5001e1bd8251000e006400b800b0562008403a8e4718be) (ReplayFast.packedGroup 6 0x3532011c0071cfa002412a80a7006e008c61d8005236e0bcc17a8e590fd2040c0a2815511f50126003807d001209540538037004630ec0198da9000a2eac5d685e9113e1d8c3b58f890f26019c317841b08523aec04184e108ee01240b2854c8093001c05380050a2e28040248deb2362427413382f3076a3ac2041c007004630ec6d4889f0ec63e240048255014e00dc00280c511a20e5493f85171402020c0248deb0b8a46c413382851d6103161ca80ec80cf001c03e8023187636a444f87690e6e019c0048255014e00140628deb072a2802062c0071986189c5554067800e037a01bc00703b60022011c0070012008c0038075006600246d4800526be083c0dc8d4d006e0aac13b82711bd63894086921b0ec641fc7644033800e00240198c3b00ce083c00380bd84aa01d400282710555024e7648fc51bd5019e0038009006630ec011ce7d000e014c6d48b8105ba353401e810300460952019c007001236a4033809300663f1405e8deb1cfa220c38c85f11da62e0416e8f871a9902f60038093001236a47e28deb03c6031405e8e24818b078c03e802d00c604f48b440bd800a09c42864093801200cc2e980071b5200247e28deb03c600b40028e2500c6051473e82110179018e12e91bb0ee61cdc026806a8067001c9b64009800e34246d48cc304aa002401980631876011c003800501260aa415592fb03be37ac8da874b0edd024e003804b013e095c137826d1d62024c6f54063901e00ce00382551b520014764803303be07940628dea8067001c0318ebb1d9236a46618255000a00cc61d804b08524cac8ed872f1f1201d48da8deb04da0aa2019c00704aa001401981ff018b09b403a82aa8067001c0318ebb07ba36a47648cc30066027c0cf80051bd601448da876f0eca1c7483f80fd00ea06e473e87dd1e522e0203ac007008d018e0038ec9000a018c03a8c3b0886083c40d4075800e36a400281f100ea1cbc3988f890eca46d444f8deb03fa02f6023819a80eb001c6d481f11986012c019806f0836001404f80751bd646d401c876f09121d9439e889f17e2136a03ac0071b5207c412a800503fa09b4488826b1b223ac2031c0071b5239f416e8d4d000e39f43ee8f87170100ae20d836c8013001c33780091d89008628c89188013001c0048c3b1a12330c761848b0066027c4948deb00a203d413481e1018e39f43a3873d00423aec23580b28043111c7a74009800e3424761848b1986027c337868f1d9200240038cc31d86001475d8481124211ac79589488013001c76185f90012077c0f18f911bd500260038d0901ea314c6f54005800e018c61d80211a1200147648cc3001236a404f844b000e00ac0318c3b018a0a94023c01b1da900ae003802100c630ec0158cc30012095468480471bd607f473e814511261cd43b08b8105023f3c7584047800e008403180fb008e3b540038bab053e018c61d80c5001209545d6878f054616bc3894047800e2eac14f8063187603140048255175a00846848cc3013e001476480af1d621e3c07d8075008d02be0258265030238f42d64075800e018c61d802b000a3b240108d091986027c37e85af1da209a401c83df0676122475d841b08ee1362031c0070056002412a80211a12330c04f80f91d86018c0ff829f1bd603d42a48ed080c7001c07c8ec30056002412a80211a12330c04f80631bd603d47688075017a02ba03ac007001209540108d091986027c01580f91d86018c6f580f51da209cc03a8687017b3b54003800904aa09cc01580211a12006c37e82a51d6209940714075800e186c2b884a680c7001c07c800501cd00ae00380051d9200246d481f103ca30ec6f580f901cd001600380091b522eac5d6800500ea170c0158c3b017a37ac10081d703b2018c07081ed1cfa042c31d855515623b52070c007000a01d405e8deb040200840048255069617846618da902ea342205ec007005630ec00280750bc2171466180091b5209540f180bd0eca11cc8d040bd800e00846848cc3001236a4019802b1876078c025873100de224c20d81451e9e39f202bc42708d6466c995402b800e00140048da900423424661809f01f2015c7618deb00563b4407a80bd128100ae00380211a12001402b8deb00a203e476180750bf2209c1098ebb0bc2330c0048da900660954094849d091200ac1328eb10a063b52015c46b013e031c3a487470e361cf478f80b514f600ac15240bd800e001403a85f91d76330c07c8ec308d6015c6f58827004234243378269091629e48ba8f4e800b001c66180091b5200cc12a80211a12027c12b827304de3b4475880c5187603e47618181091600143a3873d0166119c23580bc818b001c0108d09001209541368deb00a209bc75882731da2095c6d48cc3013e024e0f1821b237501d6003800904aa314c6f5807503be0a7c1098211187639f40498ed10c2608ac59c91ed0c65024e00380211a121fcc6614075800e00846848c531bd601440048da91986027c03a8c3b01f23b0c04981e11cfa1dc4768861104d2122c06387491daa1c8c00d8f4f039e023438a4093800e01d461d80f91d86314c6f5800904aa00846848cc3013e03d476886131f1e2ce42b8923880eb001c0108d0918a637ac02880091b52330c04f81e30ee23b4413491b50ee61cdc3a688930186)) (q (ReplayFast.packedGroup 6 0x28aa104c03306c1081601983ba83ff00cc4c041f9806627ca0fbc03306bd07be01983b483db060c241408d811a02420f2d0790121071e22e812da22202464a2809113fa003c0f7812d072a07b2096c1c7134102460f78195025a2b9404881ef02fe064457281f911e504b6019812d03de07940ff8ae483cb04b44a3812d115a07bc0fb89ff0016088c0f241ff9196268c0c8839513fd07ee0198713003507e61c784b4825b07e4019812d119607bc4d0819113f907e61ca812d825a07ba0fbc19503df00cc55c412d928a2b940ca81ef13fa290c03f812d253e2b7c53b838d15b507be5728197134107b60cb8ae483cb065c4d141db80661c5c00d41d388de10a40a741d1823611bc05841cf80662dba0e3c223001507162b98583019d06fe01991e8837b147429e8162800f001c18640c1800e0302045c0070115047e003811e8377001c1d9417d800e05f20dcc007136102260038088810b001c04241b7800e1792089c007022506ce0038b00803f001c00f40d5800e03520d7c0071a3d069e00382fc8347001c0d34177800e05da0cec0071615026e003809a8327001c7ff418f800e19f20c6c00708590626003818e830f001c7304185800e08aa069c00701a5004600380108307001c2b84179800e26ea072c00701c905d60038af482e7001c1314171800e116a0b7c00705ad05ae00389ae82c7001c3d94161800e1f9a0adc007254905660038c9c8203001c0804157800e40720aac0071f51054e0038c8c82a3001c6b2414f800e33020a4c0071bd1050e0038cc6827b001c7574139800e32ea099c0071979049e0038d04824b001c73c4123800e3ab208dc007186904660038e1e822f001c75c4115800e379a088c0071d79043e0038c3c821b001c7654107800e3312082c0071a15040e0038dec81ff001c6d540fd800e35e207ac00718f103b60038da281d3001c12a40e7800e2fea071c00718d503860038d4881bf001c65440cf800e05e2066c007186503160038c38817b001c76640bb800e39ea05ac007197d02c60038be0814f001c61b40a3800e352a04bc00719e9024e0038c088107001c683407d800e33b203bc00718c901d60038e2080e7001c67d4067800e373a029c0071c45013e0038c988093001c7084047800e2fb201fc007195d00ee0038c3e8073001c76c4037800e3ad2018c007006100ce003807d06ea01da018c4cb0b9100b611f8f04802f001c00b8b74804711848554021800e406a00dc0070075002613e82d0800b17a40f28f628007001c9494001800e000c0008ed11daa1bf400d870e8007001c05d8eb1000a000c027893880070efc0038005078239f400182a90556077c108820f03fa080c7648c3b1bd636a4307804d005a41fc2f4876316fa3e241c381ca8007001c0008ed104ae09fc13c82731a1237ac712818100a2028c00180c30e921d1c39187790fb216fc1bf81ce8007001c0008ed1000a162c68482a904e6389405182791bd6014412b819b03be213c061860f0e923b2439182a7038e39f2000c001000a00c4003800900063b0c1038a0e8003001c0108009000a2eac5d68023187600fc0008deb03f20c6494b886f0ab209dc0e98d008003001c0048023187600fc0108cc300063b0c00080050486081471292c9021a1cec05b90a108ce0462011c007004637ac0038009048600cc712402380423f140038003141e3b0a010c0071986000c7618001001219bc0028d09013e122c01c8deb004230ec02588a7006d00860d2803f03f20082001c007001200140118243000630ec102803180ea066a001c075000e00240118c491bd601341218001000a066c10182071cfa3b240a2803104ae09c413783e51a123ac43b980af0e6e000c03540318092090a011c0071c4a001c01880231876191400280750336330c01480a101621cec7b284e7043900ce0038001116e02846614031800e00240118c3b00020014101820703ea39f40748deb028a013412e81cb0ee61cdc47d806b00e641c4017841b1ee63aea011c00700120814661800500ea066c01f8001019a107476980231a1218849af844d081a28fa011c007014200247c6877d0e8200ca000c007001200140ef80231a1200c403a819b1986090c04f8e251f1a1df43a080011d8600ce05880b7006a119c8cf8eba80033e343be8741013e122c0588001114d00c60038009006200cc01bc2431c4900ce0038009004634240188c3b019e330a018c00703be00140cd8037098a17ec0c64023800e00240118c3b006217ec7e28deb03ce00cc73e4037800e1e1a019c3c7001500c60038023187600240ef8ec9031a07ac6f5827718922abc36c8e0a8047001c0ef8009000a2eac5d68033000e330c004802303be001403a819b048638940508ec3007e014c04b8deb08a21df43a0803103de3b242238ebb006a11ac05a4031800e4d7c6a680310161008e0038cc3000e077c004800517562eb403a819b048638940508023006709dc43781d3239d008e003800903be001403a819b04863894029803f012e110c75d844d1d92106c6f581ef08a210cc9af877b1da60cc46a64009800e002401181df0179008e00480370066008c0038047009300141544033800e184430680928047001c01b8033001236a400280491d923f142868deb1cfa008c3b7876503661f7416e8ebb156a) (ReplayFast.packedGroup 6 0x84a002c02f008e01dc8d1804f003204cc01480f50be6067c1ee80350712054c02681e3007e001c0a780f70852183c109803304ae041c8dd81b30c8a1dbc3b987750f4a1f4439b8793116201c400286c10d3100fe01a802901ea054c0f1804d005e011c03b91a3009e00640998389118a041c308825d03961dcc39b806b0336084401f82df05ba0b140a180e31f0e037a035c0f700de109c05a4047806a0064099802901ea00bc1c48003008e01cc05e81df00960244214814f0bea242c1088153007e0514035872f1f1246d416f810702860b1432386130356037a039c019026600bc01a8073083610a4191814e80e7000c0178057817a0242023d0a5000500be01a801900520e2400080e9005e01cc00380d3111e109c3d4873900ae025c0d3804b0106011c037409784e23f1410b815303be196202bc001111e1ea439c842701d208f402b81a704e23f1410b815103be2aaa02bc5eb0d1a015c05581df04e6085a041c0f501d2000412b826d04e6054c05581e30eda46ea039c1db00e600a4074800309ae1e8414c863a80e700640148001005e00d40b884290122024c00c802902e200d4000802f0852024405f80e9003602c41368217042607f42698f370bbe05b2023c1df042d00be099823d01d900a60518019005201cc0418006805306b4051865b005209043c087c9006a011c0a9804d03420064099802f07ba18040cd821303be081c1018257029e00fc0d985ad0852183c2f384670ede1dcc3ba86690f4a1cdc3c9863f116201c46f9862f0fa2163435684f680e712bc0d680a30cb600a4120877f0ffe00d40238153009a0064099802f01ee01dc041814f085207ac037872f1f1246d434a4029814600d4023802900e6020e103853c80e700640038073000603dc0bd40738c02024400180f709a6049c04180971cb619841ef807304ba0412014c03500321624057804b0052028c3008047018a0244029814904b6038405980bb028a079c035872f1f1246d41d5810c81c3012c21481eb235a1dcc39b806b027e159407040c5800600642c48007014602f626984948167080c29e40af8492028e0238035003200040288589000e006c0588149009a02bc21481d30006053c07b8083013e02cc10b825704de06340c080c30b3e161c3a480a3155202f2059c589003200d40238001000e006c05880af0852053c00180f70106027c0e9802f029201340ef820301760514522806a815f00d402380190b1200040288007003602c40a4804d0266045c01481eb000603dc093809f015e048c1378217040604940a2806b0e5e3e248da8549022102c60588133022a045c001809101ee133419d868b024e09940888009024502c6048800301ee133405883ad0f521ce40598083012e07ac55540b3813e0c3a058c077029e054c6e0868b04ca041c00481388127135c00140518b12000401a801900a2058c0a2820f1709014600681ba808f07d40dd403b813e02840394035806a06740c781b8806b00d41a680b1006a468c023809f018a00ec10b87ed04ae09bc04980cd00a2060406187490e4604d429e81b6807700d400182990ac100d600180b1000208f407380b303be00ec00c81d1006a001c0628c49012603dc023809f0d16043c0818265019a002437e84cf03f5040e0288019235a1dcc3a680c3018e06042448009031902ce00c80b10002074401a80c5047a039c624821704ae09cc0814035847a039c62480930032046c01a8207042e095c1378271019a011c028809f03021be4059413584ae09c48d680468033006400140ab820e08f407f401980320114005401980320874201801b071e016200cc597037e088407b819300160714067800f0f1615dc90c80ab003204bc13682590a8609bc56681a30e1204d410a42218cda076a0dfc221092a0ff42ff81bf046613cc0ce4233844212541f9809107fa11ec23c85ff247a17340df8235140608ca11ac4f302b210ac00f42218bfe08847b9840108f211ec23a8523046702440ac819d0856174422c801e80cf019c11781528443088400d907900b1088694c800a843b006c85d8058841f088400d40758232109c03a41bf8bfe148a018c0310929065e2fa84d30cd1040e345810f02063704088405380a610a408c400d81d2080c006417b810610a409340a5814a06fa0aec19901910296052819102ba26fa0a4c093022a10a40a4400788a6001c048415d832a0292095c183201d0206007812e806f02040484003806e23ec113895b041e495c9a389570a76000c0bd8960806f083c0cb80368007083c001895e8073103c048403792b6089c11988fa800700e411a895b02ba000c01b812b0a8a255c19a892a807308d48419256806f08e42d58197032a00dc47d834124661acc11b40378b5608e4064819711f624b41b98037043a460493b86b7007108e692a938702b908de484890f0a8a1b5a11ac22711f6083c119c39515a907862aa8090826f04dc74b41c99d2e07846fc40a79802029c16581c8806700cc2c5412b806604aa116c033053908ae01982c2804f00cc01342278066232a112c03306850886019845e83bb00cc0ee41478066051a10ac0330429087e01987ce843b00cc1dc421b8066228a0afc03302bd08660198418833700cc0cd421780660a92109c0330551083e0198938841b00cc55f420b8066))) (q (q (ReplayFast.packedGroup 6 0x8e2cc85ff000d00662cc801900a2001a00cc59903da07942cc800708ea01b40358027002e16640e28021001600ac00c857d0aee059c1438217004600d401b804900060a347e1815f0105009e00b8599004e00840c1802f145a11fc32385ff00d6174401a802d000602f4025872d01a900b604b857d148202240268080804f1664016845d211611fc32385ff0ba2014c04b82470042009c005402d8b321cb409487db00a600b43098c210ca20472029c5990042002c0c18a2d075602d2016c05900a604a4396802d0042002c06a8169145a1a2403c8647004d00b6029812908ce006c02a8c551e06336c312862b00b60eac016405b81ae02dc0758dbc80ab12e42618afe80a71664003404786e607e201dc4170126129a015c01314b617fc00b80470076166405881c5030e00842be8577136e025c01381c70056000c0788035009b017c02d80730c2a18d201ac035014900ae0368599008a023404540278aee15f40228017005601dc94684fd001e04bc013800301b20152023c5990016060c05a403b8b32142c1504015801e08c2009c05d00760174033805300de013406b800b008a3cfc0388097016201ec009910f044a0164172801a8027002c0ea81d700260054030861f008e04840aa85770ff901ee11680cf0afa15dc0858d0080e30174038806f01ae025c02c801b0087010c05f4029840a00a403d405d81ae02c40058045018a03a405c81870452171402e40b988ee165c03a405d81ae002c02280c501d200ac058805d0172008409880d0818b17fc062407b9b6a333c6888ee51786311a02ec05d0bfe11e405c817d00f501762c980d7015e02c40748187001608a402285c50171009e02e8fc302be057401380c681b31a940af815d018d035e04b87fa819b0334214812281a301640ab40c7818e05aa042c49501a5007e042801f0d1e0562063c5a106ca0d8c707402794ca005402f805b0572009c78e40c588f202e2061c0cb018332542e68096817f0dcc105405580aa026201fc593007d00be0f0802f0b6902f622e80b281770dd400240b5815e19b42da848308fe0784259804500ed02ce01c84a6800703ec001406780ce000a031c0630005012e0258002811b023400140b1852a000a057c4d5000502b626480028157133c00140a381f2000a04fc0dd0005025e14f800280f301e400140958532000a049c0d7000502460688002811303cc0014017802e000a041c0c1034501fe11388c280fb02b4121407b8836100203bc41b080d01d620d840280e7115c048407188820242037c443012101b61f9809080d70fdc048406789a60242031c4cd0121015e222809080a710d4048405187ea0242027c4470121013621f8090809701ec048404988260242023c00f05f5004600880028087070c1a781f101b100fe0488f4b000500ee0498090805f13440484027860a4b7a012c1c91b71008e0128023025e07a200ec17702e100660138028802f005c84190c702ca033c2cb800b07f601fc00c80db003a0694818822301ee03cc963802f053e07dc0e0845301221ae432081cf026d00be2bd837500a1007603f8017218e006401d908302ca033c2cb800b053e00740d4822303ee4cd42ea8b0f02f1007600b90c7210601fc00c803b053e05940678597001603a401792bb044631f40fb92ab003900ee24a857b01d100660b283fb038a005c7a285350032016438040198032005c0b2818b215e431c0678597001601fc37e81290076462c07486dd0d11006600b816503163d142998183095a1bf400c803b802e431c00581a50086047c04a8242803305941fd80170316060c7a28533095a1bf425380cf0b2e04ac03f88dd0cf219ec0058f27215e420c863803b053e006407486dd045100660489007039e07dc00c4017802e05941fd8147019e165c06d803f0d6e1a1c0648219043e3c5200bce6702ca0fec03f80c9052a09bc24a8016807f05941fd837303f500ee24a8064806b156404840318c2e184c255402980520772017c5cb0bb21992014c3850705006694d8c30800f060c23f4005800e000c07d803b005200c401a8003003203b40178005003e10a402b4005800a00d40038029007601f40018047053200c404f804b005e00641c48049010a00fc0898145009a1cbc449806d02c2106c485404d84ae012c7c4874507ca030c0a8818104ea039201fc02f000600fc24a40498bea191c0cb8f8e808f00a40188005006a001c01d807d01fa027c025802f042e077c02382110402044c0a8814504b6224c3978f890e8a03bc8da80c70c1603fc2448c20808f085c0ef80290062001401a8007007601f400180fd013e012c00c80ed005e007c149842902a2024499581fd09a6135c26680bf0e5e044c79b859b0e8a05140b980c3130606540ff4031806200ba01dc02f006200ea01fc4d31e9d00ee002802f005200d401d81f103c605d47e58066807700bc01d8467092900ee0028035000e00a4044822f00320e24025803b007e012452c873100de106c7a78052807f05145228892800f001c019c0f70005001e01780330032001c2fa80030532173431a4033805e468c0028035003200a41c482170426077c07b800702b208044628211010a044c0a2803301fa018c0a84033836208bc033811900ea013423590e6800b00640238077000a3f1413b800701ee) (ReplayFast.packedGroup 5 0x14cc28f85f50011000e0088003005a025c91480148007003c008862302fe001425f80150cde1a5c403809d098e021c00f88d7000600860488093001606d4052401f8032089c02340038032003c0088003002a001431184bf0cde1a5c403809d098e03247bb867f151a0e2c770865d012e007c2fc8030802b001400c800f097e06440ca80110c4605fc2d2800b0306042401d84a50952147c298840b0112024483d807f002a164c4df40158b6a4584428803c800b00fc02c8003801e005425f80110006060c01180368007003c00c8015097e0134002800f002a12fc0268011012e000c00588c10ff6024404985f900ae3e9401080e9035211f2011c5f500450056007801119b6005477988c1005a093c12385f5012e36f471c8c530be602846fd814103c6056c0b780a70066355a00ac0110bf2009c001800b0122024c00a80208023003c00c801102fe00fc01c804d006a01ca026c089005f060c0594011802216ac1138087008d004600c81950322003c25f89bf11ae004458483e70096025c0058a3d005e18ac777404b801e0064016865d00030ddc0004049801e12fc31580691899011e0c889c0806300c404740458a4a23da00fc00f1db63b842378cca803b064400cc0170455003e00f8017003201140c8800f044e0072022c1950031010e02c8047003500f627281011f86000a017c045005d00de031812c806705341044007800e0212017c00700e900b600384948057001c17c4029800e1672013c00722fd008e003918a8043001c210401f800e083200ec007135500660038a06802700f4005400586ee0012007c00715e500268b8808e800f002400380a3017500260588007002e00640578033014600740078009019200a2004c0070026058c28584b3038a02b405780091842007a004c0070026058c259850b0332007404b80a30042166400585770afa071400b8019015e02b403385cf17a6002400fc05903e5002630e801f004e0df400480430045009e30d813b0296029200fc21b03de007c0e680be8047062437e801f819a04f200ec0070026093c0b14019800e006403380970195006600380af0032007404a81bd00b2019200ec019042e081c04d80e88033001c03385f50185001e2cc81ed000e006405880950b32175c2e685f50c96023c23f804f0175001e00c80950162166400e80070c8e060c2e840078b3200640588095003a001c2ff851d0a46007a00ec4830902118428e8185003a034a00cc59903da00b401180190182009c10b85990016060c015847e805b060c01680270b3211fc00580bb005500b601385990f4e0084005818302d211fc971801f0055)) (q (ReplayFast.packedGroup 3 0x161b980188007065400c4001800200fc00b800310ce00840178001801e12fc0038019002e000c0028097005a00ac0004005800a005c0018183007638b4004802d049e274400784bf0c560cdc01281af00260262004c00f000a060c01d8e2d097e00243158eff0cba33542378eef01ae0cdc0128041035e0262004c01700062742002c005030612a2002c00f008a12fc00185a50112027c04880930306129420a80050012001e0658097040e001a004c00f003212fc044801701520f0c0048097001a00ac003807d1d310026005801710ce27440da804912d5001600784bf002e00b4127809703b2001419b89d0800b) (q (ReplayFast.packedGroup 1 0x10c000c0070012282405580008013001c004800a800f089c2d58007003a2702004c0091425002e01f800580b2001400d4009a162003a003c087001d) (ReplayFast.packedGroup 0 0x4b000a089c00080170162261c00e89da8003005c00080290006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28937 : (runProg 6 (evenMask 217) (s28937,get4 s28937 0) p28937).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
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
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6527 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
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
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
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
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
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
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h29 h56 h62 h64 h70 h78 h88 h90 h93 h120 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s28937 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3828,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 Z1022 88),Z5285,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1778,Z6787,Z1778,Z1778⟩,⟨(R u113 Z2555 113),(R Z7565 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z177,Z4376,Z177,Z177⟩,⟨Z1185,Z5567,Z1185,Z1185⟩,⟨(R Z1992 u70 70),(R Z6941 u70 70),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R Z2834 u120 120),Z7739,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z429,(R Z4774 u8 8),Z429,Z429⟩,⟨Z1388,Z5846,Z1388,Z1388⟩,⟨Z2201,Z7133,Z2201,Z2201⟩,⟨Z3258,Z7834,Z3258,Z3258⟩⟩,⟨⟨(R u16 Z732 16),Z4969,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u29 Z1574 29),Z6434,(R u29 Z1574 29),(R u29 Z1574 29)⟩,⟨(R u109 Z2326 109),Z7419,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3881,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1089 u93 93),Z5353,(R Z1089 u93 93),(R Z1089 u93 93)⟩,⟨Z1841,Z6831,Z1841,Z1841⟩,⟨(R u113 Z2617 113),Z7599,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4592,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 Z1241 88),(R (R Z5685 u62 62) u126 126),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z2038,(R Z6967 u70 70),Z2038,Z2038⟩,⟨(R u113 Z2924 113),Z7761,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z509 u90 90),(R (R (R Z4811 u8 8) u62 62) u126 126),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1410,Z5990,Z1410,Z1410⟩,⟨(R u107 Z2229 107),Z7192,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3321⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5027 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1603,Z6554,Z1603,Z1603⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7453,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4040 u8 8) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1121 u24 24),(R (R Z5429 u62 62) u126 126),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1875,Z6857,Z1875,Z1875⟩,⟨(R u49 Z2682 49),Z7628,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z320,(R (R Z4668 u62 62) u126 126),Z320,Z320⟩,⟨(R Z1306 u93 93),Z5769,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u56 Z2063 56),(R Z7004 u70 70),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u43 Z3002 43),Z7782,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u16 Z577 16),(R Z4871 u8 8),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u26 Z1426 26),(R Z6086 u70 70),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u43 Z2246 43),Z7253,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3378⟩,⟨⟨(R Z933 u90 90),(R (R (R Z5054 u62 62) u124 124) u126 126),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u16 Z1631 16),(R Z6650 u64 64),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u49 Z2505 49),Z7481,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4224,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1163,(R Z5529 u124 124),Z1163,Z1163⟩,⟨(R u109 Z1925 109),(R Z6886 u70 70),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2770,Z7708,Z2770,Z2770⟩⟩,⟨⟨Z341,(R (R (R Z4724 u62 62) u124 124) u126 126),Z341,Z341⟩,⟨(R u26 Z1323 26),(R (R Z5805 u62 62) u126 126),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R Z2101 u120 120),(R (R Z7030 u64 64) u70 70),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R Z3078 u64 64),Z7804,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z618,(R (R (R Z4903 u8 8) u62 62) u126 126),Z618,Z618⟩,⟨(R (R Z1465 u90 90) u124 124),Z6326,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u45 Z2300 45),(R Z7292 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3472⟩,⟨⟨Z991,Z5250,Z991,Z991⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6722 u70 70),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2522,Z7529,Z2522,Z2522⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1029,(R (R Z5296 u62 62) u126 126),Z1029,Z1029⟩,⟨Z1782,Z6797,Z1782,Z1782⟩,⟨Z2574,Z7580,Z2574,Z2574⟩⟩,⟨⟨Z182,(R Z4412 u124 124),Z182,Z182⟩,⟨Z1190,Z5576,Z1190,Z1190⟩,⟨Z1996,(R Z6946 u70 70),Z1996,Z1996⟩,⟨(R Z2838 u120 120),Z7746,(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨Z459,(R Z4779 u8 8),Z459,Z459⟩,⟨Z1392,(R (R Z5855 u62 62) u126 126),Z1392,Z1392⟩,⟨Z2205,Z7141,Z2205,Z2205⟩,⟨Z3263,(R Z7842 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R Z773 u80 80),Z4992,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1578,(R Z6448 u64 64),Z1578,Z1578⟩,⟨(R u45 Z2330 45),Z7434,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3885,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1094 u93 93),(R Z5379 u124 124),(R Z1094 u93 93),(R Z1094 u93 93)⟩,⟨Z1853,Z6842,Z1853,Z1853⟩,⟨(R u56 Z2646 56),(R Z7604 u64 64),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4614 u62 62) u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u88 Z1251 88) u120 120),(R (R Z5700 u62 62) u126 126),(R (R u88 Z1251 88) u120 120),(R (R u88 Z1251 88) u120 120)⟩,⟨Z2046,(R Z6983 u70 70),Z2046,Z2046⟩,⟨Z2942,(R Z7767 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u43 Z531 43),(R Z4844 u8 8),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u26 Z1414 26),(R Z6026 u64 64),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u107 Z2234 107),Z7216,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3335⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5033 u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1607,Z6582,Z1607,Z1607⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7457,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3641⟩⟩,⟨⟨⟨Z88,(R Z4046 u8 8),Z88,Z88⟩,⟨Z1128,(R Z5478 u124 124),Z1128,Z1128⟩,⟨Z1880,Z6863,Z1880,Z1880⟩,⟨(R u113 Z2712 113),Z7688,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z324 u8 8),(R Z4684 u124 124),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u26 Z1311 26),(R Z5776 u124 124),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2079,(R (R Z7008 u64 64) u70 70),Z2079,Z2079⟩,⟨(R u107 Z3037 107),Z7787,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z593,(R Z4876 u8 8),Z593,Z593⟩,⟨Z1430,Z6118,Z1430,Z1430⟩,⟨(R u43 Z2250 43),Z7258,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3385⟩,⟨⟨Z958,Z5198,Z958,Z958⟩,⟨(R u88 Z1653 88),Z6662,(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨(R u113 Z2509 113),(R Z7485 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3713⟩⟩,⟨⟨⟨Z161,(R (R Z4248 u62 62) u126 126),Z161,Z161⟩,⟨Z1167,Z5546,Z1167,Z1167⟩,⟨Z1955,(R Z6907 u70 70),Z1955,Z1955⟩,⟨(R Z2783 u120 120),(R Z7717 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z347,(R (R Z4732 u62 62) u126 126),Z347,Z347⟩,⟨(R u26 Z1327 26),(R (R (R Z5814 u62 62) u124 124) u126 126),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7036 u64 64) u70 70),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u109 Z3145 109),(R Z7814 u64 64),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4934 u124 124),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u29 Z1477 29),Z6350,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2311 45),Z7404,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3495⟩,⟨⟨Z998,Z5268,Z998,Z998⟩,⟨Z1746,(R Z6727 u70 70),Z1746,Z1746⟩,⟨(R u49 Z2526 49),Z7534,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 Z1033 88),(R (R Z5305 u62 62) u126 126),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u107 Z1818 107),Z6802,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2588 49),Z7588,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z187,Z4480,Z187,Z187⟩,⟨(R u88 Z1228 88),(R (R (R Z5584 u62 62) u124 124) u126 126),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2020,(R Z6955 u70 70),Z2020,Z2020⟩,⟨(R u56 Z2852 56),Z7750,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u26 Z479 26),(R Z4785 u8 8),(R u26 Z479 26),(R u26 Z479 26)⟩,⟨Z1397,(R (R Z5862 u62 62) u126 126),Z1397,Z1397⟩,⟨(R u43 Z2213 43),(R Z7151 u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R Z3313 u124 124) u126 126),(R Z7850 u64 64),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z5000 u62 62) u126 126),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u29 Z1584 29),Z6518,(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u109 Z2357 109),Z7442,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3982 u8 8),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1102,(R (R Z5388 u62 62) u126 126),Z1102,Z1102⟩,⟨Z1862,(R Z6847 u64 64),Z1862,Z1862⟩,⟨Z2670,Z7616,Z2670,Z2670⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z4628,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨(R u26 Z1257 26),(R (R Z5707 u62 62) u126 126),(R u26 Z1257 26),(R u26 Z1257 26)⟩,⟨Z2050,(R Z6994 u70 70),Z2050,Z2050⟩,⟨(R u26 Z2962 26),Z7772,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4860 u8 8),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1418,(R Z6058 u70 70),Z1418,Z1418⟩,⟨(R u107 Z2238 107),(R Z7226 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3352⟩,⟨⟨(R u26 Z901 26),Z5037,(R u26 Z901 26),(R u26 Z901 26)⟩,⟨Z1617,(R Z6598 u64 64),Z1617,Z1617⟩,⟨Z2478,Z7463,Z2478,Z2478⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4102,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1136 88),(R (R Z5497 u62 62) u126 126),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1885,Z6871,Z1885,Z1885⟩,⟨(R u113 Z2719 113),Z7695,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z330,Z4692,Z330,Z330⟩,⟨(R u26 Z1315 26),(R (R (R Z5786 u62 62) u124 124) u126 126),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2086,(R Z7018 u70 70),Z2086,Z2086⟩,⟨(R u107 Z3045 107),Z7791,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z607,(R (R Z4886 u8 8) u124 124),Z607,Z607⟩,⟨Z1444,Z6194,Z1444,Z1444⟩,⟨(R u107 Z2270 107),(R Z7264 u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3432⟩,⟨⟨Z967,(R (R Z5206 u62 62) u126 126),Z967,Z967⟩,⟨(R u88 Z1660 88),(R Z6700 u64 64),(R u88 Z1660 88),(R u88 Z1660 88)⟩,⟨(R u113 Z2513 113),Z7497,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3719⟩⟩,⟨⟨⟨Z165,Z4260,Z165,Z165⟩,⟨(R u88 Z1177 88),Z5551,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1964,(R Z6932 u70 70),Z1964,Z1964⟩,⟨(R u56 Z2795 56),(R Z7729 u64 64),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z352,(R Z4741 u8 8),Z352,Z352⟩,⟨(R u26 Z1331 26),(R (R Z5826 u62 62) u126 126),(R u26 Z1331 26),(R u26 Z1331 26)⟩,⟨Z2175,Z7078,Z2175,Z2175⟩,⟨(R Z3234 u64 64),Z7819,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u78 Z716 78),Z4942,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1519,(R Z6398 u64 64),Z1519,Z1519⟩,⟨(R u109 Z2315 109),Z7408,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3501⟩,⟨⟨Z1005,(R Z5274 u124 124),Z1005,Z1005⟩,⟨Z1756,Z6751,Z1756,Z1756⟩,⟨(R u49 Z2531 49),Z7541,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3866,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1045,(R (R Z5325 u62 62) u126 126),Z1045,Z1045⟩,⟨Z1833,Z6812,Z1833,Z1833⟩,⟨(R u113 Z2605 113),Z7595,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z191,(R Z4578 u124 124),Z191,Z191⟩,⟨(R u88 Z1233 88),(R (R Z5670 u62 62) u126 126),(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨Z2028,(R Z6962 u70 70),Z2028,Z2028⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),Z7755,(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u78 Z496 78),(R Z4792 u8 8),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1403,(R Z5954 u70 70),Z1403,Z1403⟩,⟨(R u43 Z2225 43),(R Z7166 u64 64),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3317⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),Z5021,(R u16 (R (R Z798 u8 8) u14 14) 16),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨(R u29 Z1588 29),(R Z6532 u64 64),(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7449,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4016 u8 8),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1112,(R (R Z5406 u62 62) u126 126),Z1112,Z1112⟩,⟨Z1867,Z6851,Z1867,Z1867⟩,⟨(R Z2678 u124 124),(R Z7622 u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z272 u14 14),(R (R Z4642 u62 62) u126 126),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R (R Z1301 u90 90) u93 93),(R (R Z5759 u62 62) u126 126),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R u56 Z2055 56),(R (R Z7000 u64 64) u70 70),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R (R Z2996 u90 90) u124 124),Z7777,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R u107 Z557 107),(R (R (R Z4866 u8 8) u62 62) u126 126),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1422,(R Z6072 u70 70),Z1422,Z1422⟩,⟨Z2242,Z7244,Z2242,Z2242⟩,Z3359⟩,⟨⟨Z925,(R (R Z5045 u62 62) u126 126),Z925,Z925⟩,⟨(R Z1621 u93 93),Z6630,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R Z2485 u80 80),Z7474,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4116 u62 62) u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1159,Z5522,Z1159,Z1159⟩,⟨Z1889,(R Z6877 u64 64),Z1889,Z1889⟩,⟨Z2731,Z7701,Z2731,Z2731⟩⟩,⟨⟨Z334,(R (R Z4703 u62 62) u126 126),Z334,Z334⟩,⟨(R u26 Z1319 26),(R Z5793 u124 124),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R Z2096 u120 120),(R Z7025 u70 70),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R Z3074 u64 64),(R Z7796 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4895 u8 8) u124 124),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R Z1461 u90 90) u124 124),Z6227,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u107 Z2277 107),Z7285,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3464⟩,⟨⟨Z985,Z5230,Z985,Z985⟩,⟨(R u88 Z1669 88),(R Z6714 u70 70),(R u88 Z1669 88),(R u88 Z1669 88)⟩,⟨(R u113 Z2517 113),Z7522,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3756⟩⟩,⟨⟨⟨Z173,(R (R Z4308 u62 62) u126 126),Z173,Z173⟩,⟨(R u88 Z1181 88),Z5559,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1981,(R Z6937 u70 70),Z1981,Z1981⟩,⟨Z2827,Z7734,Z2827,Z2827⟩⟩,⟨⟨(R u88 Z398 88),(R (R Z4748 u8 8) u124 124),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1381,(R (R Z5837 u62 62) u126 126),Z1381,Z1381⟩,⟨Z2179,Z7097,Z2179,Z2179⟩,⟨Z3241,(R Z7829 u64 64),Z3241,Z3241⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),Z4947,(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨(R u78 Z1559 78),Z6418,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 Z2322 109),Z7414,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3519⟩,⟨⟨Z1018,Z5280,Z1018,Z1018⟩,⟨Z1771,(R Z6763 u64 64),Z1771,Z1771⟩,⟨(R u113 Z2551 113),Z7552,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3829,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u88 Z1026 88),Z5286,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1779,Z6788,Z1779,Z1779⟩,⟨(R u113 Z2556 113),(R Z7566 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z178,Z4402,Z178,Z178⟩,⟨Z1186,(R (R Z5570 u62 62) u126 126),Z1186,Z1186⟩,⟨(R Z1993 u70 70),(R Z6942 u70 70),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R Z2835 u120 120),(R Z7740 u64 64),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4775 u8 8),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1389,(R (R (R Z5850 u62 62) u124 124) u126 126),Z1389,Z1389⟩,⟨Z2202,(R Z7136 u64 64),Z2202,Z2202⟩,⟨Z3260,(R Z7836 u64 64),Z3260,Z3260⟩⟩,⟨⟨Z750,Z4974,Z750,Z750⟩,⟨(R u29 Z1575 29),Z6438,(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u109 Z2327 109),Z7420,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3882,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1090 u93 93),(R Z5360 u124 124),(R Z1090 u93 93),(R Z1090 u93 93)⟩,⟨Z1847,Z6833,Z1847,Z1847⟩,⟨Z2628,Z7600,Z2628,Z2628⟩⟩,⟨⟨(R u1 Z206 1),Z4596,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 Z1244 88),(R (R Z5691 u62 62) u126 126),(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨Z2041,(R Z6968 u70 70),Z2041,Z2041⟩,⟨(R u113 Z2928 113),(R Z7762 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z512,(R Z4814 u8 8),Z512,Z512⟩,⟨Z1411,Z5998,Z1411,Z1411⟩,⟨(R u107 Z2230 107),Z7193,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3322⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5028,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1604,Z6562,Z1604,Z1604⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7454,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4042 u8 8) u62 62) u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1122 88),(R (R Z5452 u62 62) u126 126),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1876,Z6858,Z1876,Z1876⟩,⟨(R u49 Z2688 49),(R Z7629 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z321 u8 8),Z4674,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u26 Z1308 26),(R Z5771 u124 124),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u56 Z2066 56),(R Z7005 u70 70),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u43 Z3005 43),Z7783,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z579,(R (R Z4873 u8 8) u124 124),Z579,Z579⟩,⟨(R u26 Z1427 26),(R Z6094 u70 70),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u43 Z2247 43),Z7255,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3380⟩,⟨⟨(R Z934 u90 90),(R Z5055 u124 124),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u16 Z1637 16),Z6654,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u113 Z2506 113),(R Z7482 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4236,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1164,(R (R Z5530 u62 62) u126 126),Z1164,Z1164⟩,⟨(R u109 Z1931 109),(R Z6888 u70 70),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2779,Z7710,Z2779,Z2779⟩⟩,⟨⟨Z343,(R Z4726 u124 124),Z343,Z343⟩,⟨(R u26 Z1324 26),(R Z5808 u124 124),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7031 u70 70),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3105,Z7810,Z3105,Z3105⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4921,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1467 29),Z6342,(R u29 Z1467 29),(R u29 Z1467 29)⟩,⟨(R u45 Z2301 45),Z7398,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3488⟩,⟨⟨Z992,Z5253,Z992,Z992⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6724 u70 70),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2523 49),(R Z7530 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3858,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1030,(R Z5300 u124 124),Z1030,Z1030⟩,⟨Z1784,Z6798,Z1784,Z1784⟩,⟨Z2575,Z7584,Z2575,Z2575⟩⟩,⟨⟨Z184,(R (R Z4414 u62 62) u126 126),Z184,Z184⟩,⟨Z1191,(R Z5578 u124 124),Z1191,Z1191⟩,⟨Z2006,(R Z6949 u70 70),Z2006,Z2006⟩,⟨(R u56 Z2841 56),(R Z7747 u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z463,(R (R Z4781 u8 8) u124 124),Z463,Z463⟩,⟨Z1393,Z5856,Z1393,Z1393⟩,⟨Z2206,Z7142,Z2206,Z2206⟩,⟨Z3300,Z7844,Z3300,Z3300⟩⟩,⟨⟨(R Z774 u80 80),Z4993,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1580,Z6494,Z1580,Z1580⟩,⟨(R u45 Z2331 45),Z7435,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3886,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1095,(R (R Z5380 u62 62) u126 126),Z1095,Z1095⟩,⟨Z1856,Z6843,Z1856,Z1856⟩,⟨(R u56 Z2647 56),Z7608,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4616 u62 62) u126 126),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R u88 Z1252 88) u120 120),Z5701,(R (R u88 Z1252 88) u120 120),(R (R u88 Z1252 88) u120 120)⟩,⟨Z2047,(R Z6988 u70 70),Z2047,Z2047⟩,⟨Z2946,(R Z7768 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u107 Z542 107),(R (R (R Z4847 u8 8) u62 62) u126 126),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u26 Z1415 26),(R Z6028 u64 64),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u107 Z2235 107),Z7217,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3337⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5034 u62 62) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1608,Z6586,Z1608,Z1608⟩,⟨Z2435,Z7458,Z2435,Z2435⟩,Z3652⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4048 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1130,(R (R Z5479 u62 62) u126 126),Z1130,Z1130⟩,⟨Z1881,(R Z6868 u64 64),Z1881,Z1881⟩,⟨(R u113 Z2713 113),Z7692,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z325 u8 8),(R (R Z4686 u62 62) u126 126),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u26 Z1312 26),(R (R Z5777 u62 62) u126 126),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2080,(R Z7010 u70 70),Z2080,Z2080⟩,⟨(R u107 Z3041 107),Z7788,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z594,(R Z4878 u8 8),Z594,Z594⟩,⟨Z1431,(R Z6166 u64 64),Z1431,Z1431⟩,⟨(R u43 Z2251 43),Z7260,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3386⟩,⟨⟨Z959,Z5199,Z959,Z959⟩,⟨Z1655,(R Z6670 u64 64),Z1655,Z1655⟩,⟨(R u113 Z2510 113),(R Z7488 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3715⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4250,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1168,(R Z5548 u124 124),Z1168,Z1168⟩,⟨Z1956,(R Z6908 u70 70),Z1956,Z1956⟩,⟨(R (R Z2784 u120 120) u126 126),Z7718,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z349,(R Z4734 u8 8),Z349,Z349⟩,⟨(R u26 Z1328 26),(R (R Z5816 u62 62) u126 126),(R u26 Z1328 26),(R u26 Z1328 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7068,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R Z3153 u93 93) u126 126),(R Z7816 u64 64),(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4935 u62 62) u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u29 Z1487 29),Z6366,(R u29 Z1487 29),(R u29 Z1487 29)⟩,⟨(R u45 Z2312 45),Z7405,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3496⟩,⟨⟨Z999,Z5269,Z999,Z999⟩,⟨Z1753,(R (R Z6730 u64 64) u70 70),Z1753,Z1753⟩,⟨(R u49 Z2528 49),Z7535,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3862,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1034 88),(R (R (R Z5310 u62 62) u124 124) u126 126),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u107 Z1819 107),(R Z6805 u64 64),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2602 113),Z7590,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z188,Z4492,Z188,Z188⟩,⟨(R u88 Z1229 88),(R Z5585 u124 124),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z2021,(R (R Z6958 u64 64) u70 70),Z2021,Z2021⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),Z7752,(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u78 Z486 78),(R Z4789 u8 8),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1398,(R (R (R Z5866 u62 62) u124 124) u126 126),Z1398,Z1398⟩,⟨(R u43 Z2222 43),(R Z7157 u64 64),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R (R Z3314 u120 120) u126 126),(R Z7851 u64 64),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨(R u16 Z784 16),Z5001,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u29 Z1585 29),Z6526,(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z7443 u64 64),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3984 u8 8),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1103,(R Z5394 u124 124),Z1103,Z1103⟩,⟨Z1863,Z6848,Z1863,Z1863⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7617 u64 64),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z4632,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R u26 Z1258 26),Z5753,(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2051,(R Z6996 u70 70),Z2051,Z2051⟩,⟨(R (R Z2993 u124 124) u126 126),Z7774,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4861 u8 8),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1419,(R Z6062 u70 70),Z1419,Z1419⟩,⟨(R u107 Z2239 107),Z7238,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3353⟩,⟨⟨Z906,(R (R Z5040 u62 62) u126 126),Z906,Z906⟩,⟨Z1618,(R Z6600 u64 64),Z1618,Z1618⟩,⟨Z2482,Z7464,Z2482,Z2482⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4110 u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1139,(R (R Z5501 u62 62) u126 126),Z1139,Z1139⟩,⟨Z1886,Z6872,Z1886,Z1886⟩,⟨(R u113 Z2720 113),(R Z7696 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z331,(R Z4700 u124 124),Z331,Z331⟩,⟨(R u26 Z1316 26),(R (R Z5788 u62 62) u126 126),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2088,(R (R Z7021 u64 64) u70 70),Z2088,Z2088⟩,⟨(R Z3047 u124 124),Z7792,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z611,(R (R (R Z4887 u8 8) u62 62) u126 126),Z611,Z611⟩,⟨Z1445,Z6206,Z1445,Z1445⟩,⟨(R u107 Z2272 107),(R Z7271 u64 64),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3436⟩,⟨⟨Z971,(R (R Z5220 u62 62) u126 126),Z971,Z971⟩,⟨(R u88 Z1662 88),Z6702,(R u88 Z1662 88),(R u88 Z1662 88)⟩,⟨(R u113 Z2514 113),(R Z7500 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3722⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4268,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u88 Z1178 88),Z5552,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1970,(R Z6933 u70 70),Z1970,Z1970⟩,⟨(R u56 Z2796 56),(R Z7731 u64 64),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4742 u8 8),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1360,(R (R Z5830 u62 62) u126 126),Z1360,Z1360⟩,⟨Z2176,(R Z7081 u64 64),Z2176,Z2176⟩,⟨(R Z3235 u64 64),(R Z7822 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),Z4943,(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨(R u29 (R u26 Z1520 26) 29),Z6406,(R u29 (R u26 Z1520 26) 29),(R u29 (R u26 Z1520 26) 29)⟩,⟨(R u109 Z2316 109),(R Z7410 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3505⟩,⟨⟨Z1009,(R (R Z5275 u62 62) u126 126),Z1009,Z1009⟩,⟨Z1768,Z6755,Z1768,Z1768⟩,⟨(R u49 Z2532 49),Z7544,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3868,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1046,Z5330,Z1046,Z1046⟩,⟨Z1837,Z6813,Z1837,Z1837⟩,⟨(R u113 Z2613 113),(R Z7596 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z192,(R (R Z4582 u62 62) u126 126),Z192,Z192⟩,⟨(R u88 Z1235 88),Z5671,(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨Z2029,(R Z6963 u70 70),Z2029,Z2029⟩,⟨Z2893,(R Z7758 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u78 Z498 78),(R Z4794 u8 8),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1407,Z5962,Z1407,Z1407⟩,⟨(R u107 Z2226 107),(R Z7169 u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3318⟩,⟨⟨(R u16 (R (R Z799 u8 8) u14 14) 16),Z5023,(R u16 (R (R Z799 u8 8) u14 14) 16),(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,⟨Z1590,Z6534,Z1590,Z1590⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7450,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4020 u8 8),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1113,(R Z5409 u124 124),Z1113,Z1113⟩,⟨Z1870,Z6852,Z1870,Z1870⟩,⟨(R (R Z2679 u120 120) u124 124),Z7623,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),(R (R Z4644 u62 62) u126 126),(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨(R (R Z1302 u90 90) u93 93),Z5763,(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨(R u56 Z2057 56),(R Z7001 u70 70),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R (R Z2997 u90 90) u126 126),Z7778,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4867 u8 8),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1423,(R Z6074 u70 70),Z1423,Z1423⟩,⟨(R u43 Z2243 43),Z7246,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3372⟩,⟨⟨(R Z930 u90 90),Z5046,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R Z1622 u93 93),Z6634,(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨(R Z2486 u80 80),Z7475,(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4214,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1160,Z5523,Z1160,Z1160⟩,⟨(R u45 Z1892 45),Z6879,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2734,Z7702,Z2734,Z2734⟩⟩,⟨⟨Z335,(R (R Z4704 u62 62) u126 126),Z335,Z335⟩,⟨(R u26 Z1320 26),(R (R Z5794 u62 62) u126 126),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R Z2098 u120 120),(R (R Z7026 u64 64) u70 70),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R Z3075 u64 64),Z7797,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z615,(R (R (R Z4896 u8 8) u62 62) u126 126),Z615,Z615⟩,⟨(R (R Z1462 u90 90) u124 124),Z6298,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R Z2294 u124 124),(R Z7286 u64 64),(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3465⟩,⟨⟨Z986,(R (R Z5233 u62 62) u126 126),Z986,Z986⟩,⟨(R Z1674 u80 80),(R Z6716 u70 70),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u113 Z2518 113),Z7523,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3758⟩⟩,⟨⟨⟨Z174,(R (R Z4362 u62 62) u126 126),Z174,Z174⟩,⟨(R u88 Z1182 88),Z5561,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1986,(R Z6938 u70 70),Z1986,Z1986⟩,⟨Z2830,Z7736,Z2830,Z2830⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R (R (R Z4749 u8 8) u62 62) u126 126),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1382,(R (R Z5841 u62 62) u126 126),Z1382,Z1382⟩,⟨Z2195,Z7098,Z2195,Z2195⟩,⟨Z3244,(R Z7831 u64 64),Z3244,Z3244⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R Z4949 u124 124),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨(R (R (R Z1567 u90 90) u93 93) u126 126),Z6422,(R (R (R Z1567 u90 90) u93 93) u126 126),(R (R (R Z1567 u90 90) u93 93) u126 126)⟩,⟨(R u109 Z2323 109),Z7415,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3521⟩,⟨⟨Z1019,(R Z5282 u124 124),Z1019,Z1019⟩,⟨Z1772,Z6784,Z1772,Z1772⟩,⟨(R u113 Z2552 113),(R Z7556 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3830,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u88 Z1027 88),Z5287,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1780,Z6789,Z1780,Z1780⟩,⟨(R u113 Z2557 113),Z7578,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z179,Z4404,Z179,Z179⟩,⟨Z1188,(R Z5574 u124 124),Z1188,Z1188⟩,⟨(R Z1994 u70 70),(R Z6943 u70 70),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R Z2836 u120 120),Z7743,(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4776 u8 8),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1390,(R Z5851 u124 124),Z1390,Z1390⟩,⟨Z2203,Z7138,Z2203,Z2203⟩,⟨Z3261,(R Z7839 u64 64),Z3261,Z3261⟩⟩,⟨⟨Z764,(R Z4976 u124 124),Z764,Z764⟩,⟨(R u29 Z1576 29),Z6442,(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u109 Z2328 109),Z7421,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3883,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1091,(R (R Z5361 u62 62) u126 126),Z1091,Z1091⟩,⟨Z1849,(R Z6838 u64 64),Z1849,Z1849⟩,⟨(R u56 Z2640 56),Z7601,(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨(R u65 Z231 65),Z4602,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R u88 Z1249 88) u120 120),(R Z5695 u124 124),(R (R u88 Z1249 88) u120 120),(R (R u88 Z1249 88) u120 120)⟩,⟨Z2043,(R (R Z6970 u64 64) u70 70),Z2043,Z2043⟩,⟨(R u113 Z2934 113),Z7764,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4817 u8 8),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1412,Z6006,Z1412,Z1412⟩,⟨(R u107 Z2232 107),Z7200,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3325⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5029,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1605,(R Z6568 u64 64),Z1605,Z1605⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7455,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4043 u8 8) u62 62) u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1123 88),(R (R Z5471 u62 62) u126 126),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z1877,Z6859,Z1877,Z1877⟩,⟨(R u49 Z2694 49),(R Z7631 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z322 u8 8),Z4676,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u26 Z1309 26),(R (R Z5772 u62 62) u126 126),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2076,(R Z7006 u70 70),Z2076,Z2076⟩,⟨(R u43 Z3009 43),Z7784,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u16 Z582 16),(R (R (R Z4874 u8 8) u62 62) u126 126),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u26 Z1428 26),(R (R Z6098 u64 64) u70 70),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u43 Z2248 43),(R Z7256 u64 64),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3382⟩,⟨⟨Z941,(R (R Z5056 u62 62) u126 126),Z941,Z941⟩,⟨(R (R Z1647 u24 24) u64 64),Z6658,(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,⟨(R u113 Z2507 113),Z7483,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3708⟩⟩,⟨⟨⟨Z139,(R Z4244 u124 124),Z139,Z139⟩,⟨Z1165,Z5531,Z1165,Z1165⟩,⟨Z1939,(R Z6892 u70 70),Z1939,Z1939⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z7711 u64 64),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z344,(R Z4728 u124 124),Z344,Z344⟩,⟨(R u26 Z1325 26),(R (R Z5809 u62 62) u126 126),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7032 u70 70),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7811 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4927,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u29 Z1468 29),(R Z6346 u64 64),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2307 45),Z7402,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3489⟩,⟨⟨Z993,(R (R Z5256 u62 62) u126 126),Z993,Z993⟩,⟨Z1731,(R Z6725 u70 70),Z1731,Z1731⟩,⟨(R u49 Z2524 49),Z7531,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3859,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1031,(R (R Z5301 u62 62) u126 126),Z1031,Z1031⟩,⟨(R u43 Z1789 43),Z6800,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2576 49),Z7586,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z185,(R (R Z4416 u62 62) u126 126),Z185,Z185⟩,⟨Z1192,(R (R Z5579 u62 62) u126 126),Z1192,Z1192⟩,⟨Z2017,(R Z6950 u70 70),Z2017,Z2017⟩,⟨(R u56 Z2843 56),Z7748,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u26 Z469 26),(R (R (R Z4782 u8 8) u62 62) u126 126),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1394,(R (R (R Z5860 u62 62) u124 124) u126 126),Z1394,Z1394⟩,⟨(R u43 Z2211 43),(R Z7144 u64 64),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u126 126),(R Z7845 u64 64),(R (R (R Z3311 u120 120) u124 124) u126 126),(R (R (R Z3311 u120 120) u124 124) u126 126)⟩⟩,⟨⟨(R Z775 u80 80),Z4994,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1581,Z6506,Z1581,Z1581⟩,⟨(R u45 Z2334 45),Z7440,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3974 u8 8),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1100,Z5382,Z1100,Z1100⟩,⟨Z1858,Z6844,Z1858,Z1858⟩,⟨Z2648,Z7610,Z2648,Z2648⟩⟩,⟨⟨(R u65 Z239 65),Z4618,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R u88 Z1253 88) u120 120),(R (R (R Z5705 u62 62) u124 124) u126 126),(R (R u88 Z1253 88) u120 120),(R (R u88 Z1253 88) u120 120)⟩,⟨Z2048,(R (R Z6991 u64 64) u70 70),Z2048,Z2048⟩,⟨Z2949,Z7769,Z2949,Z2949⟩⟩,⟨⟨(R u107 Z545 107),(R Z4848 u8 8),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u26 Z1416 26),(R Z6034 u70 70),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u107 Z2236 107),Z7220,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3339⟩,⟨⟨Z883,Z5035,Z883,Z883⟩,⟨Z1615,Z6588,Z1615,Z1615⟩,⟨(R Z2456 u64 64),Z7459,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3653⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4056,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1132 88),(R (R Z5486 u62 62) u126 126),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1882,Z6869,Z1882,Z1882⟩,⟨(R u113 Z2714 113),Z7693,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z328,(R (R Z4688 u62 62) u126 126),Z328,Z328⟩,⟨(R u26 Z1313 26),(R Z5780 u124 124),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2082,(R Z7012 u70 70),Z2082,Z2082⟩,⟨(R u107 Z3042 107),Z7789,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z605,(R (R (R Z4881 u8 8) u62 62) u126 126),Z605,Z605⟩,⟨Z1432,Z6178,Z1432,Z1432⟩,⟨(R u43 Z2252 43),Z7261,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3388⟩,⟨⟨Z960,Z5203,Z960,Z960⟩,⟨(R u88 Z1656 88),Z6694,(R u88 Z1656 88),(R u88 Z1656 88)⟩,⟨(R u113 Z2511 113),Z7491,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3716⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4252,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u88 Z1175 88),(R (R Z5549 u62 62) u126 126),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1959,(R Z6915 u70 70),Z1959,Z1959⟩,⟨(R (R Z2786 u120 120) u126 126),Z7725,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z350,(R Z4735 u8 8),Z350,Z350⟩,⟨(R u26 Z1329 26),Z5818,(R u26 Z1329 26),(R u26 Z1329 26)⟩,⟨Z2155,Z7073,Z2155,Z2155⟩,⟨Z3211,(R Z7817 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u109 Z659 109),Z4936,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u29 Z1488 29),Z6374,(R u29 Z1488 29),(R u29 Z1488 29)⟩,⟨(R u109 Z2313 109),Z7406,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3498⟩,⟨⟨Z1003,Z5271,Z1003,Z1003⟩,⟨Z1754,Z6739,Z1754,Z1754⟩,⟨(R u49 Z2529 49),Z7536,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3863,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1039,(R (R Z5312 u62 62) u126 126),Z1039,Z1039⟩,⟨(R u107 Z1827 107),Z6808,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2603 113),Z7592,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z189,(R (R Z4506 u62 62) u126 126),Z189,Z189⟩,⟨(R u88 Z1230 88),(R (R Z5586 u62 62) u126 126),(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z2025,(R Z6960 u70 70),Z2025,Z2025⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R Z7753 u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨Z489,(R Z4790 u8 8),Z489,Z489⟩,⟨Z1399,(R (R Z5868 u62 62) u126 126),Z1399,Z1399⟩,⟨(R u43 Z2223 43),(R Z7162 u64 64),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R Z3315 u120 120) u124 124),(R Z7852 u64 64),(R (R Z3315 u120 120) u124 124),(R (R Z3315 u120 120) u124 124)⟩⟩,⟨⟨(R u16 Z787 16),(R Z5018 u124 124),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u29 Z1586 29),Z6527,(R u29 Z1586 29),(R u29 Z1586 29)⟩,⟨(R u109 Z2360 109),Z7444,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4004 u8 8),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1104,(R (R Z5395 u62 62) u126 126),Z1104,Z1104⟩,⟨Z1864,Z6849,Z1864,Z1864⟩,⟨(R (R Z2676 u120 120) u124 124),Z7619,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4638 u124 124),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u29 (R u26 Z1260 26) 29),Z5756,(R u29 (R u26 Z1260 26) 29),(R u29 (R u26 Z1260 26) 29)⟩,⟨(R u56 Z2052 56),(R Z6997 u70 70),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R Z7775 u64 64),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4863 u8 8),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1420,(R Z6066 u70 70),Z1420,Z1420⟩,⟨(R u107 Z2240 107),Z7239,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3355⟩,⟨⟨Z921,Z5042,Z921,Z921⟩,⟨(R Z1619 u93 93),Z6602,(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨(R Z2483 u80 80),(R Z7467 u64 64),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4112 u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1146 u70 70),(R (R (R Z5506 u62 62) u124 124) u126 126),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1887,(R Z6873 u64 64),Z1887,Z1887⟩,⟨(R u113 Z2725 113),Z7697,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z332,(R (R Z4701 u62 62) u126 126),Z332,Z332⟩,⟨(R u26 Z1317 26),Z5789,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2090,(R Z7022 u70 70),Z2090,Z2090⟩,⟨Z3067,(R Z7793 u64 64),Z3067,Z3067⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4891 u8 8) u124 124),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1447,Z6214,Z1447,Z1447⟩,⟨(R u107 Z2273 107),Z7281,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3437⟩,⟨⟨Z983,Z5223,Z983,Z983⟩,⟨Z1664,(R Z6710 u64 64),Z1664,Z1664⟩,⟨(R u113 Z2515 113),Z7514,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3733⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4280,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u88 Z1179 88),Z5554,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1975,(R Z6935 u70 70),Z1975,Z1975⟩,⟨(R u56 Z2797 56),(R Z7732 u64 64),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z386,(R Z4743 u8 8),Z386,Z386⟩,⟨Z1362,Z5831,Z1362,Z1362⟩,⟨Z2177,Z7086,Z2177,Z2177⟩,⟨(R Z3236 u64 64),Z7824,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),Z4945,(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨(R u29 (R u26 Z1524 26) 29),Z6410,(R u29 (R u26 Z1524 26) 29),(R u29 (R u26 Z1524 26) 29)⟩,⟨(R u109 Z2317 109),Z7412,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3506⟩,⟨⟨(R u88 Z1016 88),Z5276,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1769,Z6758,Z1769,Z1769⟩,⟨(R u113 Z2549 113),(R Z7545 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3875,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1065,Z5335,Z1065,Z1065⟩,⟨Z1838,Z6814,Z1838,Z1838⟩,⟨(R u113 Z2614 113),Z7597,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z193,(R (R Z4584 u62 62) u126 126),Z193,Z193⟩,⟨(R u88 Z1238 88),Z5672,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z2032,(R Z6965 u70 70),Z2032,Z2032⟩,⟨(R u49 Z2902 49),Z7759,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z500,(R (R (R Z4797 u8 8) u62 62) u126 126),Z500,Z500⟩,⟨Z1408,Z5978,Z1408,Z1408⟩,⟨(R u107 Z2227 107),(R Z7171 u64 64),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3319⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),Z5024,(R u16 (R (R Z801 u8 8) u14 14) 16),(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨Z1591,Z6542,Z1591,Z1591⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7451,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4028 u8 8),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1114,(R (R Z5410 u62 62) u126 126),Z1114,Z1114⟩,⟨Z1873,Z6853,Z1873,Z1873⟩,⟨(R (R Z2680 u120 120) u124 124),Z7625,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z300,(R Z4662 u124 124),Z300,Z300⟩,⟨(R Z1304 u90 90),(R Z5765 u124 124),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2060,(R Z7002 u70 70),Z2060,Z2060⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),Z7779,(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z565,(R Z4868 u8 8),Z565,Z565⟩,⟨(R u26 Z1424 26),(R Z6078 u70 70),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u43 Z2244 43),(R Z7247 u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3373⟩,⟨⟨(R Z931 u90 90),(R Z5048 u124 124),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R Z1624 u93 93),Z6638,(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨(R u49 Z2490 49),(R Z7478 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4216,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1161,Z5525,Z1161,Z1161⟩,⟨(R u109 Z1918 109),(R Z6880 u64 64),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u56 Z2750 56),Z7703,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z336,Z4706,Z336,Z336⟩,⟨(R u26 Z1321 26),Z5797,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R Z2099 u120 120),(R Z7027 u70 70),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨Z3076,Z7799,Z3076,Z3076⟩⟩,⟨⟨(R Z616 u80 80),(R Z4897 u8 8),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R Z1463 u90 90) u124 124),Z6306,(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u45 Z2297 45),Z7288,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3470⟩,⟨⟨Z988,Z5234,Z988,Z988⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6718 u70 70),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2519 113),Z7526,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3759⟩⟩,⟨⟨⟨Z175,(R (R Z4364 u62 62) u126 126),Z175,Z175⟩,⟨(R u88 Z1183 88),(R (R Z5564 u62 62) u126 126),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1990,(R Z6939 u70 70),Z1990,Z1990⟩,⟨Z2831,Z7737,Z2831,Z2831⟩⟩,⟨⟨Z406,(R Z4768 u8 8),Z406,Z406⟩,⟨Z1383,Z5842,Z1383,Z1383⟩,⟨Z2196,(R Z7106 u64 64),Z2196,Z2196⟩,⟨Z3246,(R Z7832 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R Z4950 u62 62) u126 126),(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨Z1572,Z6426,Z1572,Z1572⟩,⟨(R u109 Z2324 109),Z7417,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3524⟩,⟨⟨(R u88 Z1020 88),(R (R Z5283 u62 62) u126 126),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1775,Z6785,Z1775,Z1775⟩,⟨(R u113 Z2553 113),(R Z7560 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3831,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 Z1028 88),(R (R Z5290 u62 62) u126 126),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1781,(R Z6792 u64 64),Z1781,Z1781⟩,⟨(R u113 Z2558 113),Z7579,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z181,(R Z4410 u124 124),Z181,Z181⟩,⟨Z1189,(R (R Z5575 u62 62) u126 126),Z1189,Z1189⟩,⟨(R Z1995 u70 70),(R (R Z6945 u64 64) u70 70),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R Z2837 u120 120),Z7744,(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4777 u8 8),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1391,(R Z5854 u124 124),Z1391,Z1391⟩,⟨Z2204,Z7140,Z2204,Z2204⟩,⟨Z3262,(R Z7841 u64 64),Z3262,Z3262⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4977 u62 62) u126 126),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1577,(R Z6446 u64 64),Z1577,Z1577⟩,⟨Z2329,(R Z7422 u64 64),Z2329,Z2329⟩,Z3572⟩⟩,⟨⟨⟨Z35,Z3884,Z35,Z35⟩,⟨(R Z1093 u93 93),Z5373,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1850,Z6839,Z1850,Z1850⟩,⟨(R u56 Z2645 56),Z7602,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4612 u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u88 Z1250 88) u120 120),(R (R Z5696 u62 62) u126 126),(R (R u88 Z1250 88) u120 120),(R (R u88 Z1250 88) u120 120)⟩,⟨Z2044,(R Z6982 u70 70),Z2044,Z2044⟩,⟨(R u113 Z2937 113),(R Z7765 u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u43 Z522 43),(R (R (R Z4824 u8 8) u62 62) u126 126),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1413,Z6008,Z1413,Z1413⟩,⟨(R u107 Z2233 107),(R Z7201 u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3328⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5031,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1606,Z6574,Z1606,Z1606⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7456,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4044 u8 8) u62 62) u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1125 88),Z5473,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1879,(R Z6862 u64 64),Z1879,Z1879⟩,⟨(R u113 Z2708 113),(R Z7632 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4682 u124 124),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u26 Z1310 26),Z5773,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2077,(R Z7007 u70 70),Z2077,Z2077⟩,⟨(R u43 Z3018 43),(R Z7786 u64 64),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z589,(R Z4875 u8 8),Z589,Z589⟩,⟨(R u26 Z1429 26),(R (R Z6100 u64 64) u70 70),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u43 Z2249 43),Z7257,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3384⟩,⟨⟨Z957,Z5194,Z957,Z957⟩,⟨Z1652,Z6660,Z1652,Z1652⟩,⟨(R u113 Z2508 113),Z7484,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3712⟩⟩,⟨⟨⟨Z141,(R (R Z4246 u62 62) u126 126),Z141,Z141⟩,⟨Z1166,Z5544,Z1166,Z1166⟩,⟨Z1943,(R Z6897 u70 70),Z1943,Z1943⟩,⟨(R (R Z2782 u120 120) u126 126),Z7716,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z346,(R (R Z4730 u62 62) u126 126),Z346,Z346⟩,⟨(R u26 Z1326 26),Z5810,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7033 u64 64) u70 70),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u109 Z3143 109),Z7813,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4928,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u29 Z1471 29),(R Z6348 u64 64),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2309 45),Z7403,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3491⟩,⟨⟨Z997,Z5257,Z997,Z997⟩,⟨Z1742,(R Z6726 u70 70),Z1742,Z1742⟩,⟨(R u49 Z2525 49),Z7532,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3860,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 Z1032 88),(R Z5304 u124 124),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u107 Z1815 107),Z6801,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2579 49),(R Z7587 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z186,Z4418,Z186,Z186⟩,⟨Z1193,Z5580,Z1193,Z1193⟩,⟨Z2018,(R Z6954 u70 70),Z2018,Z2018⟩,⟨(R u56 Z2846 56),Z7749,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4783 u8 8),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1395,(R Z5861 u124 124),Z1395,Z1395⟩,⟨(R u43 Z2212 43),Z7150,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u126 126),(R Z7848 u64 64),(R (R (R Z3312 u120 120) u124 124) u126 126),(R (R (R Z3312 u120 120) u124 124) u126 126)⟩⟩,⟨⟨Z776,(R Z4999 u124 124),Z776,Z776⟩,⟨(R u29 Z1583 29),Z6514,(R u29 Z1583 29),(R u29 Z1583 29)⟩,⟨(R u109 Z2356 109),Z7441,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3976 u8 8),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1101,Z5385,Z1101,Z1101⟩,⟨Z1859,Z6846,Z1859,Z1859⟩,⟨Z2652,(R Z7611 u64 64),Z2652,Z2652⟩⟩,⟨⟨(R Z244 u70 70),Z4624,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u29 (R u26 Z1255 26) 29),(R Z5706 u124 124),(R u29 (R u26 Z1255 26) 29),(R u29 (R u26 Z1255 26) 29)⟩,⟨Z2049,(R Z6992 u70 70),Z2049,Z2049⟩,⟨(R u26 Z2950 26),Z7771,(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4859 u8 8),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u26 Z1417 26),(R Z6050 u70 70),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u107 Z2237 107),Z7225,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3351⟩,⟨⟨(R u26 Z894 26),Z5036,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1616,Z6594,Z1616,Z1616⟩,⟨Z2475,(R Z7460 u64 64),Z2475,Z2475⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4088,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1134 88),(R (R Z5492 u62 62) u126 126),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1884,Z6870,Z1884,Z1884⟩,⟨(R u113 Z2718 113),Z7694,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z329,Z4690,Z329,Z329⟩,⟨(R u26 Z1314 26),(R (R Z5781 u62 62) u126 126),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2084,(R (R Z7015 u64 64) u70 70),Z2084,Z2084⟩,⟨(R u107 Z3044 107),(R Z7790 u64 64),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z606,(R Z4884 u8 8),Z606,Z606⟩,⟨Z1433,Z6182,Z1433,Z1433⟩,⟨(R u107 Z2269 107),Z7263,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3403⟩,⟨⟨Z962,(R Z5205 u124 124),Z962,Z962⟩,⟨Z1658,(R Z6698 u64 64),Z1658,Z1658⟩,⟨(R u113 Z2512 113),Z7492,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3718⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4258,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u88 Z1176 88),Z5550,(R u88 Z1176 88),(R u88 Z1176 88)⟩,⟨Z1962,(R (R Z6916 u64 64) u70 70),Z1962,Z1962⟩,⟨Z2787,Z7728,Z2787,Z2787⟩⟩,⟨⟨Z351,(R Z4737 u8 8),Z351,Z351⟩,⟨(R u26 Z1330 26),(R (R Z5821 u62 62) u126 126),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2169,Z7077,Z2169,Z2169⟩,⟨(R Z3232 u64 64),Z7818,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u78 Z703 78),Z4940,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u29 Z1489 29),Z6378,(R u29 Z1489 29),(R u29 Z1489 29)⟩,⟨(R u109 Z2314 109),Z7407,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3500⟩,⟨⟨Z1004,Z5272,Z1004,Z1004⟩,⟨Z1755,Z6742,Z1755,Z1755⟩,⟨(R u49 Z2530 49),(R Z7538 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3864,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u29 Z1044 29),(R Z5324 u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u107 Z1828 107),Z6809,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2604 113),Z7593,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z190,(R (R Z4508 u62 62) u126 126),Z190,Z190⟩,⟨(R u88 Z1232 88),(R Z5669 u124 124),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z2026,(R Z6961 u70 70),Z2026,Z2026⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),Z7754,(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u78 Z492 78),(R Z4791 u8 8),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1400,(R (R (R Z5872 u62 62) u124 124) u126 126),Z1400,Z1400⟩,⟨(R u43 Z2224 43),Z7165,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R (R (R Z3316 u120 120) u124 124) u126 126)⟩,⟨⟨(R u16 Z796 16),(R (R Z5019 u62 62) u126 126),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u29 Z1587 29),(R Z6530 u64 64),(R u29 Z1587 29),(R u29 Z1587 29)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7448,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4010 u8 8),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1105,(R Z5405 u124 124),Z1105,Z1105⟩,⟨Z1866,Z6850,Z1866,Z1866⟩,⟨(R Z2677 u120 120),Z7621,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),(R Z4640 u124 124),(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨Z1296,(R Z5758 u124 124),Z1296,Z1296⟩,⟨Z2054,(R Z6999 u70 70),Z2054,Z2054⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),Z7776,(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4865 u8 8) u124 124),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1421,(R Z6070 u70 70),Z1421,Z1421⟩,⟨(R u107 Z2241 107),Z7240,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3357⟩,⟨⟨Z922,(R Z5044 u124 124),Z922,Z922⟩,⟨(R Z1620 u93 93),Z6616,(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨(R Z2484 u80 80),(R Z7473 u64 64),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4114 u62 62) u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1148,(R (R Z5508 u62 62) u126 126),Z1148,Z1148⟩,⟨Z1888,Z6875,Z1888,Z1888⟩,⟨(R u113 Z2726 113),Z7699,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z333,(R (R Z4702 u62 62) u126 126),Z333,Z333⟩,⟨(R u26 Z1318 26),Z5791,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2093,(R Z7023 u70 70),Z2093,Z2093⟩,⟨(R Z3073 u64 64),(R Z7795 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z613 u80 80),(R (R (R Z4892 u8 8) u62 62) u126 126),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1456,Z6218,Z1456,Z1456⟩,⟨(R u107 Z2275 107),(R Z7282 u64 64),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3439⟩,⟨⟨Z984,Z5225,Z984,Z984⟩,⟨(R u88 Z1666 88),(R Z6712 u64 64),(R u88 Z1666 88),(R u88 Z1666 88)⟩,⟨(R u113 Z2516 113),(R Z7521 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3735⟩⟩,⟨⟨⟨Z172,(R Z4304 u124 124),Z172,Z172⟩,⟨(R u88 Z1180 88),(R (R Z5557 u62 62) u126 126),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1980,(R Z6936 u70 70),Z1980,Z1980⟩,⟨Z2807,Z7733,Z2807,Z2807⟩⟩,⟨⟨(R u88 Z389 88),(R Z4746 u8 8),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1365,(R (R (R Z5835 u62 62) u124 124) u126 126),Z1365,Z1365⟩,⟨Z2178,(R Z7094 u64 64),Z2178,Z2178⟩,⟨Z3238,(R Z7826 u64 64),Z3238,Z3238⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z4946,(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨(R u26 Z1530 26),Z6414,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u109 Z2321 109),Z7413,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3517⟩,⟨⟨Z1017,Z5277,Z1017,Z1017⟩,⟨Z1770,Z6760,Z1770,Z1770⟩,⟨(R u113 Z2550 113),(R Z7551 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3880,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1084,(R (R Z5338 u62 62) u126 126),Z1084,Z1084⟩,⟨Z1840,(R Z6817 u64 64),Z1840,Z1840⟩,⟨(R u113 Z2616 113),Z7598,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4590,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1239 88),(R (R Z5678 u62 62) u126 126),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z2035,(R Z6966 u70 70),Z2035,Z2035⟩,⟨(R u113 Z2921 113),Z7760,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u78 Z503 78),(R Z4798 u8 8),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1409,Z5986,Z1409,Z1409⟩,⟨(R u107 Z2228 107),Z7191,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3320⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5026 u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1592,Z6550,Z1592,Z1592⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7452 u64 64),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4032 u8 8),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1115,(R (R (R Z5415 u62 62) u124 124) u126 126),Z1115,Z1115⟩,⟨Z1874,(R Z6855 u64 64),Z1874,Z1874⟩,⟨Z2681,(R Z7626 u64 64),Z2681,Z2681⟩⟩,⟨⟨Z314,(R (R Z4666 u62 62) u126 126),Z314,Z314⟩,⟨(R (R Z1305 u90 90) u93 93),(R (R Z5766 u62 62) u126 126),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R u56 Z2061 56),(R Z7003 u70 70),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨Z2999,(R Z7781 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u16 Z576 16),(R Z4869 u8 8),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u26 Z1425 26),(R Z6080 u70 70),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u43 Z2245 43),Z7248,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3375⟩,⟨⟨Z932,(R (R Z5049 u62 62) u126 126),Z932,Z932⟩,⟨Z1625,Z6646,Z1625,Z1625⟩,⟨(R u49 Z2495 49),Z7479,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4220,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1162,Z5527,Z1162,Z1162⟩,⟨(R u109 Z1924 109),(R Z6883 u64 64),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2759 u62 62),(R Z7704 u64 64),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z340,(R (R (R Z4722 u62 62) u124 124) u126 126),Z340,Z340⟩,⟨(R u26 Z1322 26),(R (R Z5800 u62 62) u126 126),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R Z2100 u120 120),(R Z7029 u70 70),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R Z3077 u64 64),Z7803,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z617 u80 80),(R (R (R (R Z4901 u8 8) u62 62) u124 124) u126 126),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1464 u124 124),Z6310,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2299 45),(R Z7289 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3471⟩,⟨⟨Z989,Z5248,Z989,Z989⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6721 u70 70),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2521 113),Z7527,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3760⟩⟩,⟨⟨⟨Z176,Z4374,Z176,Z176⟩,⟨(R u88 Z1184 88),Z5566,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R Z1991 u70 70),(R Z6940 u70 70),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2833,Z7738,Z2833,Z2833⟩⟩,⟨⟨(R u1 Z414 1),(R Z4772 u8 8),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1387,(R (R Z5845 u62 62) u126 126),Z1387,Z1387⟩,⟨Z2197,Z7132,Z2197,Z2197⟩,⟨Z3252,Z7833,Z3252,Z3252⟩⟩,⟨⟨Z724,(R (R Z4964 u62 62) u126 126),Z724,Z724⟩,⟨(R u29 Z1573 29),Z6430,(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u109 Z2325 109),Z7418,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3528⟩,⟨⟨(R u88 Z1021 88),Z5284,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1776,Z6786,Z1776,Z1776⟩,⟨(R u113 Z2554 113),(R Z7563 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3827⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28937 ok28937)
