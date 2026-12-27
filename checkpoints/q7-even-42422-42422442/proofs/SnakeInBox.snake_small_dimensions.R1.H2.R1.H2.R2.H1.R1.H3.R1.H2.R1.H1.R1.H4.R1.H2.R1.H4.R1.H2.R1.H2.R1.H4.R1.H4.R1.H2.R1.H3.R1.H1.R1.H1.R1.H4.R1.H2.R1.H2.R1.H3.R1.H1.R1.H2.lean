import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s22998 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 83569326710808) (lf 57349) (lf 57349)) (node (lf 12819095695) (lf 109957605818432) (lf 12819095695) (lf 12819095695)) (node (lf 1614019) (lf 8707718980185845383210) (lf 1614019) (lf 1614019)) (lf 16443547845)) (node (node (lf 92919001325703) (lf 116561319559252) (lf 92919001325703) (lf 92919001325703)) (node (lf 8560118005452542083208) (lf 127557509644348) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 13893197963) (lf 202317522337872)) (node (node (lf 81605370651179753903570950) (lf 837756396002066460) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 133602945179827) (lf 8707628891700623392780) (lf 133602945179827) (lf 133602945179827)) (lf 5436416017) (lf 3162383)) (node (node (lf 954862087049461892) (lf 837756396404949022) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101717107875993) (lf 7674593222366639472676) (lf 101717107875993) (lf 101717107875993)) (lf 761931) (lf 3293509))) (node (node (node (lf 1597587) (lf 113262784528412) (lf 1597587) (lf 1597587)) (node (lf 88253503491431971867082756) (lf 950340894631034892) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8412670172896167502018) (lf 1071954575231516722) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1908841)) (node (node (lf 2885787659) (lf 7822176171160722800656) (lf 2885787659) (lf 2885787659)) (node (lf 24741897609229) (lf 7231862342004387381256) (lf 24741897609229) (lf 24741897609229)) (lf 130305886871693) (lf 16443547861)) (node (node (lf 1225023080250851336) (lf 94562295316508) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 64324987412501) (lf 7674728317161321299980) (lf 64324987412501) (lf 64324987412501)) (lf 1728659) (lf 3391773)) (node (node (lf 10671546515) (lf 837761893963087912) (lf 10671546515) (lf 10671546515)) (node (lf 94905178124558541550600218) (lf 936849888569327652) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 120960373571738) (lf 3424597))) (node (node (node (lf 10000375941) (lf 98962489376803) (lf 10000375941) (lf 10000375941)) (node (lf 3691323431) (lf 116008409333780) (lf 3691323431) (lf 3691323431)) (node (lf 1646665) (lf 936853181466918972) (lf 1646665) (lf 1646665)) (lf 16040960235)) (node (node (lf 15944059559941) (lf 810731499300290584) (lf 15944059559941) (lf 15944059559941)) (node (lf 11611185293) (lf 882780298319200264) (lf 11611185293) (lf 11611185293)) (lf 100949364644900102929465414) (lf 206715971502168)) (node (node (lf 82814444134824463330082835) (lf 900819985864507420) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 134702322458773) (lf 936849887092932622) (lf 134702322458773) (lf 134702322458773)) (lf 974937) (lf 3522857)) (node (node (lf 14563877013) (lf 927836087681400876) (lf 14563877013) (lf 14563877013)) (node (lf 33539064438813) (lf 8707908128071660404772) (lf 33539064438813) (lf 33539064438813)) (lf 53332622934104) (lf 3342701))) (node (node (node (lf 11208417415) (lf 113260637044800) (lf 11208417415) (lf 11208417415)) (node (lf 1333122667058069512) (lf 1044951123436044330) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 128107132035269) (lf 8781713142954398154832) (lf 128107132035269) (lf 128107132035269)) (lf 130307497500845)) (node (node (lf 112709673787525) (lf 837753097870065688) (lf 112709673787525) (lf 112709673787525)) (node (lf 1360147564766478350) (lf 6272631652368769122316) (lf 1360147564766478350) (lf 1360147564766478350)) (lf 1071970524325265550) (lf 3285391)) (node (node (lf 46732801187861) (lf 927851479636181020) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015777091751) (lf 828760197903564820) (lf 105015777091751) (lf 105015777091751)) (lf 2023575) (lf 3424567)) (node (node (lf 51131384569869) (lf 900819987475267638) (lf 51131384569869) (lf 51131384569869)) (node (lf 4228341791) (lf 8707908129171172032550) (lf 4228341791) (lf 4228341791)) (lf 8929278100447367282850) (lf 3473785)))) (node (node (node (node (lf 1138821) (lf 92369915805724) (lf 1138821) (lf 1138821)) (node (lf 1294488) (lf 113256140750912) (lf 1294488) (lf 1294488)) (node (lf 46734412161093) (lf 8781587021274110623786) (lf 46734412161093) (lf 46734412161093)) (lf 7449927751)) (node (node (lf 110510650499205) (lf 774698303697944592) (lf 110510650499205) (lf 110510650499205)) (node (lf 7181131819) (lf 1044951124778221630) (lf 7181131819) (lf 7181131819)) (lf 59928820162629) (lf 16443662515)) (node (node (lf 113809185431687) (lf 86867861291036) (lf 113809185431687) (lf 113809185431687)) (node (lf 133603213631667) (lf 936849886958714892) (lf 133603213631667) (lf 133603213631667)) (lf 114912858284177) (lf 3457297)) (node (node (lf 2080579607) (lf 954849988058808350) (lf 2080579607) (lf 2080579607)) (node (lf 101717040758936) (lf 7010528450110397169700) (lf 101717040758936) (lf 101717040758936)) (lf 680011) (lf 3457353))) (node (node (node (lf 1409359877) (lf 13087014940) (lf 1409359877) (lf 1409359877)) (node (lf 88255274414894044026257412) (lf 116010825908236) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412670172895966150788) (lf 104465953177660) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 860201)) (node (node (lf 13624254603) (lf 837748699823554576) (lf 13624254603) (lf 13624254603)) (node (lf 59926403964941) (lf 7674593206973476683784) (lf 59926403964941) (lf 59926403964941)) (lf 121510062301325) (lf 2023543)) (node (node (lf 9731956873) (lf 954857684640038940) (lf 9731956873) (lf 9731956873)) (node (lf 64324987297813) (lf 8707908114877520871436) (lf 64324987297813) (lf 64324987297813)) (lf 102762089264516544363790356) (lf 3359007)) (node (node (lf 12282159239) (lf 92365419708456) (lf 12282159239) (lf 12282159239)) (node (lf 105015911211163) (lf 1098979475154960420) (lf 105015911211163) (lf 105015911211163)) (lf 6510321693) (lf 3359063))) (node (node (node (lf 13221666949) (lf 100066497658934) (lf 13221666949) (lf 13221666949)) (node (lf 127005875314855) (lf 950352990869733412) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729259970569) (lf 1044942872669356092) (lf 57729259970569) (lf 57729259970569)) (lf 16040943787)) (node (node (lf 42333143932933) (lf 918817891967795224) (lf 42333143932933) (lf 42333143932933)) (node (lf 1062944631225090188) (lf 7674728314962298044424) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 100949364644899552838074382) (lf 2007261)) (node (node (lf 12013723795) (lf 102258876825628) (lf 12013723795) (lf 12013723795)) (node (lf 1098977826827436180) (lf 7674701296663068655630) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 581655) (lf 3506477)) (node (node (lf 7969822186296669536392) (lf 7527109350565335220276) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 33538661785629) (lf 801731997163995174) (lf 33538661785629) (lf 33538661785629)) (lf 1892581) (lf 3441009))) (node (node (node (lf 40134925950983) (lf 13087014976) (lf 40134925950983) (lf 40134925950983)) (node (lf 12416524455) (lf 116010826219570) (lf 12416524455) (lf 12416524455)) (lf 8560262142083443769540) (lf 909419)) (node (node (lf 918813498284261508) (lf 927825091357048856) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1409168) (lf 7231862344203410636812) (lf 1409168) (lf 1409168)) (lf 44535523155985) (lf 3350935)) (node (node (lf 83418980840616371454885892) (lf 954875276826345500) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 105015642841255) (lf 9002812830075578630164) (lf 105015642841255) (lf 105015642841255)) (lf 729173) (lf 3309885)) (node (node (lf 10478164998020038606860) (lf 900822184887844922) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12819325087) (lf 855785095679164458) (lf 12819325087) (lf 12819325087)) (lf 7047258149) (lf 3219847)))) (node (node (node (node (lf 1138823) (lf 107214597963804) (lf 1138823) (lf 1138823)) (node (lf 319523) (lf 927851480844189768) (lf 319523) (lf 319523)) (node (lf 125907840344261) (lf 1044936280565940274) (lf 125907840344261) (lf 125907840344261)) (lf 15638257863)) (node (node (lf 92919001391241) (lf 79169132396560) (lf 92919001391241) (lf 92919001391241)) (node (lf 129204227498123) (lf 1062965523690389572) (lf 129204227498123) (lf 129204227498123)) (lf 100344827939109294114947140) (lf 7852679253)) (node (node (lf 711647915559436422) (lf 837761893560287260) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 8929061900174174208146) (lf 936825693676208140) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 114912791199888) (lf 3277077)) (node (node (lf 3691175955) (lf 927828391100006430) (lf 3691175955) (lf 3691175955)) (node (lf 34638710399019) (lf 8781415881189735350308) (lf 34638710399019) (lf 34638710399019)) (lf 1007643) (lf 3490125))) (node (node (node (lf 2483134469) (lf 86867861594142) (lf 2483134469) (lf 2483134469)) (node (lf 99517413499013) (lf 1044951121422778380) (lf 99517413499013) (lf 99517413499013)) (node (lf 6912860231) (lf 130854232637500) (lf 6912860231) (lf 6912860231)) (lf 128108474212521)) (node (node (lf 11476885643) (lf 927820693310537744) (lf 11476885643) (lf 11476885643)) (node (lf 59927477723149) (lf 7674611221371986198536) (lf 59927477723149) (lf 59927477723149)) (lf 8707854109071898132676) (lf 2023655)) (node (node (lf 9731940489) (lf 98960341893148) (lf 9731940489) (lf 9731940489)) (node (lf 101716973740181) (lf 7674584203072756809742) (lf 101716973740181) (lf 101716973740181)) (lf 121510330671253) (lf 3490079)) (node (node (lf 1261056275853262868) (lf 927833888658145320) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 104466155389082) (lf 1044925280483246116) (lf 104466155389082) (lf 104466155389082)) (lf 14832804045) (lf 3318163))) (node (node (node (lf 2617319431) (lf 102261024309283) (lf 2617319431) (lf 2617319431)) (node (lf 1035920284480454790) (lf 1044951123033391140) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 99135754527527676485877768) (lf 1071971067906097212) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 7315693645)) (node (node (lf 81000834017446539126980612) (lf 711652308303462424) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228210703) (lf 9002947931467330224136) (lf 4228210703) (lf 4228210703)) (lf 131405532717255) (lf 2023615)) (node (node (lf 15944596496403) (lf 954865381221548060) (lf 15944596496403) (lf 15944596496403)) (node (lf 11437512784544503578662) (lf 6272631656766815633428) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1777863) (lf 3457327)) (node (node (lf 3959676955) (lf 900818887963639860) (lf 3959676955) (lf 3959676955)) (node (lf 35738356244535) (lf 1044936279760633894) (lf 35738356244535) (lf 35738356244535)) (lf 1876131) (lf 3539313))) (node (node (node (lf 40134926082057) (lf 112156629106723) (lf 40134926082057) (lf 40134926082057)) (node (lf 12416524453) (lf 14161477692) (lf 12416524453) (lf 12416524453)) (lf 8560262142083443769480) (lf 131407344877774)) (node (node (lf 1171471) (lf 900803494800850968) (lf 1171471) (lf 1171471)) (node (lf 32439284441139) (lf 8781388846397831544844) (lf 32439284441139) (lf 32439284441139)) (lf 5436465169) (lf 3211529)) (node (node (lf 99516071190661) (lf 116554675683356) (lf 99516071190661) (lf 99516071190661)) (node (lf 7010591510958326464662) (lf 1098979474081218580) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 6510288921) (lf 3440961)) (node (node (lf 10551960965571011592206) (lf 102261024358458) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 175926223028284) (lf 1071957877793341482) (lf 175926223028284) (lf 175926223028284)) (lf 7852564517) (lf 107212047613968)))) (node (node (node (node (lf 1204363) (lf 13086752796) (lf 1204363) (lf 1204363)) (node (lf 1368227) (lf 954876377143345230) (lf 1368227) (lf 1368227)) (node (lf 125908377247941) (lf 855781789896507442) (lf 125908377247941) (lf 125908377247941)) (lf 16040911015)) (node (node (lf 7379454313395251101828) (lf 954842291477118992) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8633913990596238000266) (lf 7674476113383164837896) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 130306155323595) (lf 7852433461)) (node (node (lf 44531361898509) (lf 954855485616750620) (lf 44531361898509) (lf 44531361898509)) (node (lf 33538661834773) (lf 1098955282677465100) (lf 33538661834773) (lf 33538661834773)) (lf 679955) (lf 3424537)) (node (node (lf 10268893331) (lf 810740296198815784) (lf 10268893331) (lf 10268893331)) (node (lf 34638576115755) (lf 7674647265562168016932) (lf 34638576115755) (lf 34638576115755)) (lf 1810587) (lf 3490127))) (node (node (node (lf 4630814725) (lf 94564442800163) (lf 4630814725) (lf 4630814725)) (node (lf 8412490009117514285188) (lf 950349691261059092) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15503843527) (lf 1044949475108126800) (lf 15503843527) (lf 15503843527)) (lf 128108407095464)) (node (node (lf 15944059559947) (lf 7600977371862391160848) (lf 15944059559947) (lf 15944059559947)) (node (lf 11611234445) (lf 855785093397463048) (lf 11611234445) (lf 11611234445)) (lf 8707854107422429315212) (lf 206716105818216)) (node (node (lf 1187977) (lf 954862082686615580) (lf 1187977) (lf 1187977)) (node (lf 134702322573461) (lf 765690006005432334) (lf 134702322573461) (lf 134702322573461)) (lf 9003002018649834406036) (lf 3260709)) (node (node (lf 10268893333) (lf 837764095133827116) (lf 10268893333) (lf 10268893333)) (node (lf 35738222026797) (lf 7674728330355460833316) (lf 35738222026797) (lf 35738222026797)) (lf 778319) (lf 3342691))) (node (node (node (lf 13355786375) (lf 109962102112320) (lf 13355786375) (lf 13355786375)) (node (lf 57727112241189) (lf 116010826154026) (lf 57727112241189) (lf 57727112241189)) (node (lf 110514274869385) (lf 1099008059235991612) (lf 110514274869385) (lf 110514274869385)) (lf 15906726061)) (node (node (lf 95117487743115) (lf 6862963498122637312024) (lf 95117487743115) (lf 95117487743115)) (node (lf 7449403407) (lf 6272532573176966791180) (lf 7449403407) (lf 7449403407)) (lf 1071971074416656582) (lf 3187075)) (node (node (lf 46731190542357) (lf 113254932676636) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015777091763) (lf 7010501419716539875348) (lf 105015777091763) (lf 105015777091763)) (lf 2023635) (lf 3309875)) (node (node (lf 12550627475) (lf 837769590544482358) (lf 12550627475) (lf 12550627475)) (node (lf 35738356211743) (lf 1062940778772791334) (lf 35738356211743) (lf 35738356211743)) (lf 1892515) (lf 3375481))) (node (node (node (lf 79791760605869320014209030) (lf 113256140750915) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 128104447385737) (lf 127557510299752) (lf 128104447385737) (lf 128104447385737)) (lf 13893214411) (lf 7315726417)) (node (node (lf 5301723147) (lf 756691601501437980) (lf 5301723147) (lf 5301723147)) (node (lf 92487031301390908245950482) (lf 765688906493804556) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 53331750395921) (lf 3195149)) (node (node (lf 810731505810817156) (lf 810734800788160542) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9076653869361651826838) (lf 1098959680723976212) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 14564368585) (lf 3547567)) (node (node (lf 10671579287) (lf 954865382027067450) (lf 10671579287) (lf 10671579287)) (node (lf 21475369020) (lf 1044928579018129450) (lf 21475369020) (lf 21475369020)) (lf 15638241477) (lf 107212048171024))))) (node (node (node (node (node (lf 90117) (lf 107212585041944) (lf 90117) (lf 90117)) (node (lf 105014032031887) (lf 927853678659469376) (lf 105014032031887) (lf 105014032031887)) (node (lf 1630403) (lf 7674728333653995716650) (lf 1630403) (lf 1630403)) (lf 16443547813)) (node (node (lf 110511187370119) (lf 684626312492679184) (lf 110511187370119) (lf 110511187370119)) (node (lf 1400875) (lf 129756532932668) (lf 1400875) (lf 1400875)) (lf 15772246155) (lf 202317388120144)) (node (node (lf 87420906365067) (lf 900806791724777500) (lf 87420906365067) (lf 87420906365067)) (node (lf 102816485367955) (lf 8781415867995595816972) (lf 102816485367955) (lf 102816485367955)) (lf 6510223377) (lf 3375377)) (node (node (lf 954862087250813060) (lf 837756398552432670) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 101716973658265) (lf 8781397866791225835556) (lf 101716973658265) (lf 101716973658265)) (lf 1007709) (lf 3342661))) (node (node (node (lf 7158066364012550996100) (lf 116559171977244) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88255274414894044227608610) (lf 950349690724188172) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 7822338331541218279556) (lf 1098976173398392882) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 860263)) (node (node (lf 9597722763) (lf 756683908678221840) (lf 9597722763) (lf 9597722763)) (node (lf 59926403964965) (lf 7674584199774221926408) (lf 59926403964965) (lf 59926403964965)) (lf 130306155323589) (lf 16443547829)) (node (node (lf 9731956877) (lf 900814488306286620) (lf 9731956877) (lf 9731956877)) (node (lf 33538661720085) (lf 8560226075896518934540) (lf 33538661720085) (lf 33538661720085)) (lf 1744981) (lf 3440925)) (node (node (lf 12282159251) (lf 837761896110571560) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124557991190806554) (lf 1044936279626416164) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 1810525) (lf 3473749))) (node (node (node (lf 11074117765) (lf 98962489499700) (lf 11074117765) (lf 11074117765)) (node (lf 3691307015) (lf 950367283447365652) (lf 3691307015) (lf 3691307015)) (node (lf 57729259986953) (lf 1044939574134423612) (lf 57729259986953) (lf 57729259986953)) (lf 15906726091)) (node (node (lf 24740957921293) (lf 837753097467166744) (lf 24740957921293) (lf 24740957921293)) (node (lf 15906218149) (lf 936823494652952584) (lf 15906218149) (lf 15906218149)) (lf 100948774286038799349235726) (lf 8255332411)) (node (node (lf 10134659219) (lf 918834384642424860) (lf 10134659219) (lf 10134659219)) (node (lf 828761849185206420) (lf 855761998687207438) (lf 828761849185206420) (lf 828761849185206420)) (lf 729111) (lf 3162411)) (node (node (lf 119309428007061) (lf 954857685445673004) (lf 119309428007061) (lf 119309428007061)) (node (lf 35738221977645) (lf 8781695104366632828964) (lf 35738221977645) (lf 35738221977645)) (lf 53332622934096) (lf 3285391))) (node (node (node (lf 13356032135) (lf 6442975267) (lf 13356032135) (lf 13356032135)) (node (lf 11342766245) (lf 1062965521945559082) (lf 11342766245) (lf 11342766245)) (lf 114912455598217) (lf 15906480301)) (node (node (lf 112711552868493) (lf 837753100017549336) (lf 112711552868493) (lf 112711552868493)) (node (lf 11611218065) (lf 828752500785184780) (lf 11611218065) (lf 11611218065)) (lf 1712209) (lf 3293443)) (node (node (lf 83417800140907063963435012) (lf 954873077803057180) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 135802505339063) (lf 801722101559345172) (lf 135802505339063) (lf 135802505339063)) (lf 1108004269683425430) (lf 3506487)) (node (node (lf 10478020865789331144716) (lf 918834385984782390) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4228309023) (lf 8781695105466144456742) (lf 4228309023) (lf 4228309023)) (lf 1876069) (lf 3506553)))) (node (node (node (node (lf 1204357) (lf 98966985670684) (lf 1204357) (lf 1204357)) (node (lf 1294480) (lf 116554675683392) (lf 1294480) (lf 1294480)) (node (lf 97926681079912863791333380) (lf 8707908131370195288106) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7449927719)) (node (node (lf 92919001325701) (lf 810727101253779472) (lf 92919001325701) (lf 92919001325701)) (node (lf 90068884532266470469812234) (lf 1062965523287736382) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 44535388872717) (lf 16577880243)) (node (node (lf 113810124972175) (lf 774711497837576220) (lf 113810124972175) (lf 113810124972175)) (node (lf 6863008549520194945170) (lf 1062950676525318156) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 114912724066449) (lf 3490065)) (node (node (lf 1677910023) (lf 86867861569566) (lf 1677910023) (lf 1677910023)) (node (lf 101716906541208) (lf 7674611236765148987428) (lf 101716906541208) (lf 101716906541208)) (lf 1007699) (lf 3490121))) (node (node (node (lf 2483101701) (lf 89620801388574) (lf 2483101701) (lf 2483101701)) (node (lf 99517413531813) (lf 116007872462860) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630279) (lf 114361557975100) (lf 1630279) (lf 1630279)) (lf 7047028777)) (node (node (lf 10403045515) (lf 837748701971038224) (lf 10403045515) (lf 10403045515)) (node (lf 33538124849165) (lf 8781397851398063046664) (lf 33538124849165) (lf 33538124849165)) (lf 130306960629957) (lf 974903)) (node (node (lf 1187983) (lf 94564442800156) (lf 1187983) (lf 1187983)) (node (lf 11363464594523139899412) (lf 8781713105571002810380) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 102762974726248130400632852) (lf 3408159)) (node (node (lf 6715326495144419672198) (lf 7527172394363048755240) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 102816351084699) (lf 855774093315112996) (lf 102816351084699) (lf 102816351084699)) (lf 6241820749) (lf 3424599))) (node (node (node (lf 13221798021) (lf 100062001127478) (lf 13221798021) (lf 13221798021)) (node (lf 127004935774343) (lf 950357388916310052) (lf 127004935774343) (lf 127004935774343)) (node (lf 57729796874249) (lf 1062957271447273532) (lf 57729796874249) (lf 57729796874249)) (lf 15772246187)) (node (node (lf 42334217805837) (lf 927825091356753944) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228210727) (lf 8707745983091911983112) (lf 4228210727) (lf 4228210727)) (lf 131405666967751) (lf 1941725)) (node (node (lf 12013756563) (lf 900822184887795740) (lf 12013756563) (lf 12013756563)) (node (lf 1098979476296204436) (lf 8560226076996030562318) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 974871) (lf 3359023)) (node (node (lf 1269787) (lf 837768493180338228) (lf 1269787) (lf 1269787)) (node (lf 11658630518499585720364) (lf 101166210318374) (lf 11658630518499585720364) (lf 11658630518499585720364)) (lf 1925349) (lf 3457393))) (node (node (node (lf 22541666230281) (lf 109957605818403) (lf 22541666230281) (lf 22541666230281)) (node (lf 11342766217) (lf 116010422599730) (lf 11342766217) (lf 11342766217)) (lf 7969930299079227113608) (lf 909391)) (node (node (lf 918828891648401546) (lf 954846689523925016) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1376400) (lf 7674584201973245181964) (lf 1376400) (lf 1376400)) (lf 53331750412361) (lf 3514795)) (node (node (lf 99516071190675) (lf 112156629106716) (lf 99516071190675) (lf 99516071190675)) (node (lf 100617327796375) (lf 101165002358804) (lf 100617327796375) (lf 100617327796375)) (lf 5973385241) (lf 3350935)) (node (node (lf 85837127663780156267462668) (lf 918836583665762362) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12819292319) (lf 936849888971980842) (lf 12819292319) (lf 12819292319)) (lf 7315693637) (lf 3416479)))) (node (node (node (node (lf 1204359) (lf 102265520603164) (lf 1204359) (lf 1204359)) (node (lf 352291) (lf 954873078608461896) (lf 352291) (lf 352291)) (node (lf 112713432342661) (lf 1062950679075455026) (lf 112713432342661) (lf 112713432342661)) (lf 15638257831)) (node (node (lf 110511187435657) (lf 900799095143366672) (lf 110511187435657) (lf 110511187435657)) (node (lf 837764100167843978) (lf 1062965524495695952) (lf 837764100167843978) (lf 837764100167843978)) (lf 100344237589254090412032012) (lf 7852679221)) (node (node (lf 927820697673220230) (lf 92363272028188) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 8929061901273685835922) (lf 1044912086343712780) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 114912791167120) (lf 3293461)) (node (node (lf 2080563207) (lf 954849988864278558) (lf 2080563207) (lf 2080563207)) (node (lf 33539064487979) (lf 828760198977306660) (lf 33539064487979) (lf 33539064487979)) (lf 104576584825608356753915930) (lf 3359055))) (node (node (node (lf 4630618117) (lf 107212987695134) (lf 4630618117) (lf 4630618117)) (node (lf 125906229502117) (lf 1062965519932293132) (lf 125906229502117) (lf 125906229502117)) (node (lf 13893181639) (lf 134152767569980) (lf 13893181639) (lf 13893181639)) (lf 128108541542600)) (node (node (lf 13624500363) (lf 79171280175120) (lf 13624500363) (lf 13624500363)) (node (lf 11068316684945203691532) (lf 801715504489578504) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 8117504253868195217548) (lf 2023607)) (node (node (lf 1187981) (lf 900818886352863260) (lf 1187981) (lf 1187981)) (node (lf 134702591025331) (lf 8707601871202370748430) (lf 134702591025331) (lf 134702591025331)) (lf 134704470204565) (lf 3178789)) (node (node (lf 10330573011789929414664) (lf 954855486422417448) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 102816283967642) (lf 1062939679261163556) (lf 102816283967642) (lf 102816283967642)) (lf 1810645) (lf 3514795))) (node (node (node (lf 9597689991) (lf 102265520914490) (lf 9597689991) (lf 9597689991)) (node (lf 1035927981061849222) (lf 1062965521542905892) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99135754527527676485861384) (lf 1062977062656868412) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 7315497005)) (node (node (lf 81000834017453136398098442) (lf 756688304577249304) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 7449436175) (lf 8707908112678497615880) (lf 7449436175) (lf 7449436175)) (lf 113813078204559) (lf 1958079)) (node (node (lf 46731190509587) (lf 102261024309276) (lf 46731190509587) (lf 46731190509587)) (node (lf 11437512784544503578646) (lf 6567779561946705330196) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 2023641) (lf 3506479)) (node (node (lf 10671579283) (lf 918833286473154612) (lf 10671579283) (lf 10671579283)) (node (lf 4362592315) (lf 855775192826740774) (lf 4362592315) (lf 4362592315)) (lf 1925351) (lf 3178869))) (node (node (node (lf 79790579942186610048679940) (lf 112156629106755) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11342749833) (lf 12348809276) (lf 11342749833) (lf 11342749833)) (lf 8560262142083443753096) (lf 7449976937)) (node (node (lf 2080514063) (lf 918817893310365720) (lf 2080514063) (lf 2080514063)) (node (lf 32439150206995) (lf 747674507984289804) (lf 32439150206995) (lf 32439150206995)) (lf 5436448841) (lf 3293449)) (node (node (lf 117108257235077) (lf 756691603112132638) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076653869361651925158) (lf 855765297222090772) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 729161) (lf 3473729)) (node (node (lf 10551960982613777399830) (lf 900822186498523194) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 175926223028284) (lf 855777391849996330) (lf 175926223028284) (lf 175926223028284)) (lf 6778560549) (lf 107212047908880)))) (node (node (node (node (lf 1335435) (lf 109962102112284) (lf 1335435) (lf 1335435)) (node (lf 1400995) (lf 950352988990685192) (lf 1400995) (lf 1400995)) (node (lf 117111747289221) (lf 882803388063383602) (lf 117111747289221) (lf 117111747289221)) (lf 16577781927)) (node (node (lf 7379454317793767399558) (lf 79171279880208) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1053944578863022218) (lf 7674512142180183867400) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 114912724082829) (lf 13724904574675183108148)) (node (node (lf 44531361898505) (lf 92365419511836) (lf 44531361898505) (lf 44531361898505)) (node (lf 64325524299827) (lf 8560145011103226118156) (lf 64325524299827) (lf 64325524299827)) (lf 1745107) (lf 3473689)) (node (node (lf 10671562903) (lf 810740298346299432) (lf 10671562903) (lf 10671562903)) (node (lf 94902964506261946789871642) (lf 9002812838871671652388) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 1728715) (lf 3539279))) (node (node (node (lf 10000343173) (lf 94564442988588) (lf 10000343173) (lf 10000343173)) (node (lf 8412526037914533249156) (lf 950352989795991572) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13893165191) (lf 1062963873617641552) (lf 13893165191) (lf 13893165191)) (lf 1925227)) (node (node (lf 42332338626571) (lf 918813495263854608) (lf 42332338626571) (lf 42332338626571)) (node (lf 15906218155) (lf 936849886690279432) (lf 15906218155) (lf 15906218155)) (lf 8707854109071898083468) (lf 206716105818200)) (node (node (lf 14026940553) (lf 98962489376796) (lf 14026940553) (lf 14026940553)) (node (lf 101716973625493) (lf 7674611224670521081870) (lf 101716973625493) (lf 101716973625493)) (lf 9002984002601856041108) (lf 3309861)) (node (node (lf 12416393367) (lf 94564442964012) (lf 12416393367) (lf 12416393367)) (node (lf 35738222026781) (lf 8560226089090658467876) (lf 35738222026781) (lf 35738222026781)) (lf 778271) (lf 3178861))) (node (node (node (lf 10134610055) (lf 109964249595968) (lf 10134610055) (lf 10134610055)) (node (lf 57727112241161) (lf 116009885728810) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107132035271) (lf 8560226103384309628990) (lf 128107132035271) (lf 128107132035271)) (lf 130307900154029)) (node (node (lf 112709673787531) (lf 774702705234247704) (lf 112709673787531) (lf 112709673787531)) (node (lf 1360147564766511142) (lf 639588116927201292) (lf 1360147564766511142) (lf 1360147564766511142)) (lf 936862535504150670) (lf 3195139)) (node (node (lf 46732801155093) (lf 116553870213148) (lf 46732801155093) (lf 46732801155093)) (node (lf 101717107957927) (lf 7674584206371291693076) (lf 101717107957927) (lf 101717107957927)) (lf 1728663) (lf 3391797)) (node (node (lf 12550627467) (lf 837769592691966006) (lf 12550627467) (lf 12550627467)) (node (lf 4362592287) (lf 8560145025396877279270) (lf 4362592287) (lf 4362592287)) (lf 1990891) (lf 3408249))) (node (node (node (lf 79791760605869320014209028) (lf 113262784675918) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 12416524425) (lf 129756533555308) (lf 12416524425) (lf 12416524425)) (lf 15772262603) (lf 1657385143260479568)) (node (node (lf 2080497671) (lf 774706000279355420) (lf 2080497671) (lf 2080497671)) (node (lf 92487031319405306755432466) (lf 7010528436916257636364) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 5436448785) (lf 3244301)) (node (node (lf 954846693886673028) (lf 6863008537417445982238) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9076653868811560468630) (lf 8560226080294565445652) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 14564368537) (lf 3195205)) (node (node (lf 10671579279) (lf 918844280247222336) (lf 10671579279) (lf 10671579279)) (node (lf 565315) (lf 1062942977796046890) (lf 565315) (lf 565315)) (lf 15638241445) (lf 89620398440472))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 89620801110044) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 855771350710796430) (lf 112156629106752) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1663171) (lf 8560226092389193351210) (lf 1663171) (lf 1663171)) (lf 15369543845)) (node (node (lf 110512261111943) (lf 7822104113566684741648) (lf 110512261111943) (lf 110512261111943)) (node (lf 3959791659) (lf 134154579509308) (lf 3959791659) (lf 3959791659)) (lf 8634004080183119200394) (lf 7852679219)) (node (node (lf 113809185431691) (lf 918821190502694940) (lf 113809185431691) (lf 113809185431691)) (node (lf 133603213615283) (lf 101164465487884) (lf 133603213615283) (lf 133603213615283)) (lf 114912858317001) (lf 3408145)) (node (node (lf 1237015) (lf 900806791725056030) (lf 1237015) (lf 1237015)) (node (lf 101717040857256) (lf 828755800930730020) (lf 101717040857256) (lf 101717040857256)) (lf 761883) (lf 3408201))) (node (node (node (lf 1089541) (lf 116561319460892) (lf 1089541) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 950352989259120652) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412634141899923931268) (lf 8560145031993947045938) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 860261)) (node (node (lf 10403029131) (lf 810727104206766096) (lf 10403029131) (lf 10403029131)) (node (lf 33538124898317) (lf 8781388844198808289288) (lf 33538124898317) (lf 33538124898317)) (lf 114912724033677) (lf 16443416757)) (node (node (lf 9731956877) (lf 918828887084204060) (lf 9731956877) (lf 9731956877)) (node (lf 64325524299813) (lf 8707800028486463782924) (lf 64325524299813) (lf 64325524299813)) (lf 64327135043605) (lf 3490077)) (node (node (lf 10671546503) (lf 900812289283194920) (lf 10671546503) (lf 10671546503)) (node (lf 105015911276715) (lf 1062950678135930916) (lf 105015911276715) (lf 105015911276715)) (lf 6510321749) (lf 3490133))) (node (node (node (lf 13221601413) (lf 107214464090164) (lf 13221601413) (lf 13221601413)) (node (lf 6912663591) (lf 1044951121959649300) (lf 6912663591) (lf 6912663591)) (node (lf 57729796874309) (lf 1062953972912341052) (lf 57729796874309) (lf 57729796874309)) (lf 15906726059)) (node (node (lf 42333143965709) (lf 83567178907672) (lf 42333143965709) (lf 42333143965709)) (node (lf 15906218125) (lf 1044909887320457224) (lf 15906218125) (lf 15906218125)) (lf 100949364644900102929465358) (lf 8255266875)) (node (node (lf 10403094675) (lf 954863182198259740) (lf 10403094675) (lf 10403094675)) (node (lf 1098979476296319140) (lf 1044913185855340558) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 680007) (lf 3375405)) (node (node (lf 12416393353) (lf 819754094670823476) (lf 12416393353) (lf 12416393353)) (node (lf 35738221977629) (lf 8781713118765142343716) (lf 35738221977629) (lf 35738221977629)) (lf 53332622901328) (lf 3375473))) (node (node (node (lf 7305658333200028598407) (lf 10939531328) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101716168335525) (lf 1071972721200316458) (lf 101716168335525) (lf 101716168335525)) (lf 128107668906181) (lf 1067481769849749676)) (node (node (lf 112711552835717) (lf 900803493190172696) (lf 112711552835717) (lf 112711552835717)) (node (lf 11544101008) (lf 738667308729532428) (lf 11544101008) (lf 11544101008)) (lf 44535523156041) (lf 3318163)) (node (node (lf 83418980732527781374738436) (lf 109957605818396) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 101717107859607) (lf 7010564470111323176980) (lf 101717107859607) (lf 101717107859607)) (lf 6510288981) (lf 3359035)) (node (node (lf 10478164980977407000588) (lf 927841585239539766) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 105015911309471) (lf 8707664936990316838954) (lf 105015911309471) (lf 105015911309471)) (lf 7852597349) (lf 3539321)))) (node (node (node (node (lf 1335429) (lf 107214463729692) (lf 1335429) (lf 1335429)) (node (lf 1245328) (lf 7822338331533634011208) (lf 1245328) (lf 1245328)) (node (lf 97926681115943859833552900) (lf 101167015624754) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16040927463)) (node (node (lf 110511187370117) (lf 819734300642738192) (lf 110511187370117) (lf 110511187370117)) (node (lf 102815948431499) (lf 1071972722542493758) (lf 102815948431499) (lf 102815948431499)) (lf 59928820162573) (lf 1108019665060905138)) (node (node (lf 113810124955787) (lf 810740295393411100) (lf 113810124955787) (lf 113810124955787)) (node (lf 8929061901273753084066) (lf 855760899175579660) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 114912791199944) (lf 3358995)) (node (node (lf 3691192343) (lf 900806793335734302) (lf 3691192343) (lf 3691192343)) (node (lf 1531963) (lf 8560054952304818077732) (lf 1531963) (lf 1531963)) (lf 1007691) (lf 3391821))) (node (node (node (lf 4630585349) (lf 86867861331998) (lf 4630585349) (lf 4630585349)) (node (lf 95119098552453) (lf 950367282910494732) (lf 95119098552453) (lf 95119098552453)) (node (lf 5302198343) (lf 127555697705020) (lf 5302198343) (lf 5302198343)) (lf 7047028777)) (node (node (lf 11476787339) (lf 900799095143661584) (lf 11476787339) (lf 11476787339)) (node (lf 59927477723173) (lf 765686707470549000) (lf 59927477723173) (lf 59927477723173)) (lf 130305886822541) (lf 2023667)) (node (node (lf 14026940559) (lf 819754091852234780) (lf 14026940559) (lf 14026940559)) (node (lf 11363716799950764785684) (lf 7674512145478718750734) (lf 11363716799950764785684) (lf 11363716799950764785684)) (lf 134704738771141) (lf 3440927)) (node (node (lf 1253401) (lf 7822320299542938452008) (lf 1253401) (lf 1253401)) (node (lf 104466155454634) (lf 882795691481989156) (lf 104466155454634) (lf 104466155454634)) (lf 6241820701) (lf 3490135))) (node (node (node (lf 7231862348606289805445) (lf 107214598307894) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 819747502366670982) (lf 116009483075620) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 99135754527527676485877828) (lf 1044949469739221052) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 1071986469458493610)) (node (node (lf 80999653353768227677749252) (lf 954846689523630104) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 2886000655) (lf 8560226073697495678984) (lf 2886000655) (lf 2886000655)) (lf 114912858267791) (lf 16376496348)) (node (node (lf 7748434236364146507923) (lf 918836583665713180) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 8707800029585975410702) (lf 1499191) (lf 1499191)) (lf 103367511432038938879508502) (lf 3408175)) (node (node (lf 2080612379) (lf 918833285130879028) (lf 2080612379) (lf 2080612379)) (node (lf 11658617006051033448476) (lf 855785095410728998) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 1990885) (lf 3482023))) (node (node (node (lf 40133852274697) (lf 109957605818435) (lf 40133852274697) (lf 40133852274697)) (node (lf 15637749927) (lf 950363986925699122) (lf 15637749927) (lf 15637749927)) (lf 8560226109437932765320) (lf 16040943823)) (node (node (lf 918828891447050372) (lf 83569326686232) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11544101008) (lf 8560027917512914272268) (lf 11544101008) (lf 11544101008)) (lf 5436465225) (lf 3547567)) (node (node (lf 117108257235091) (lf 954876376337989660) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015642742935) (lf 936849887495585812) (lf 105015642742935) (lf 105015642742935)) (lf 6510288969) (lf 3375425)) (node (node (lf 10478164998020038557708) (lf 927843783054721082) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 105015844192414) (lf 1044936280029069354) (lf 105015844192414) (lf 105015844192414)) (lf 7315693605) (lf 3383707)))) (node (node (node (node (lf 1335431) (lf 107214866432028) (lf 1335431) (lf 1335431)) (node (lf 417827) (lf 927853679867445324) (lf 417827) (lf 417827)) (node (lf 125908377215173) (lf 1071957878330212402) (lf 125908377215173) (lf 125908377215173)) (lf 16577847527)) (node (node (lf 110512261177481) (lf 918813493921284112) (lf 110512261177481) (lf 110512261177481)) (node (lf 1053944578930204834) (lf 630578718649188360) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 100344827939109294114947084) (lf 7852564565)) (node (node (lf 1187857) (lf 918826688060915740) (lf 1187857) (lf 1187857)) (node (lf 1482805) (lf 1062926485121630220) (lf 1482805) (lf 1482805)) (lf 114912656949392) (lf 3375385)) (node (node (lf 3691241495) (lf 774711501327269928) (lf 3691241495) (lf 3691241495)) (node (lf 33539064487963) (lf 801730897652367396) (lf 33539064487963) (lf 33539064487963)) (lf 1810643) (lf 3408207))) (node (node (node (lf 2483200005) (lf 92369916002344) (lf 2483200005) (lf 2483200005)) (node (lf 6641602578041397330052) (lf 1098994316951322636) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15503794375) (lf 1044939579503476798) (lf 15503794375) (lf 15503794375)) (lf 128108541542568)) (node (node (lf 7453250302387237781643) (lf 7527172381168909221904) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11068532865973856059404) (lf 7674647250169005228040) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 8707800064226900869260) (lf 16577781943)) (node (node (lf 14026940557) (lf 918833285130780700) (lf 14026940557) (lf 14026940557)) (node (lf 99517816152213) (lf 747675607495917582) (lf 99517816152213) (lf 99517816152213)) (lf 9003002018649834406084) (lf 3195173)) (node (node (lf 1261056275853262856) (lf 810742497369554988) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 855786745484361882) (lf 1071946878650122276) (lf 855786745484361882) (lf 855786745484361882)) (lf 1810637) (lf 3162467))) (node (node (node (lf 10134560903) (lf 102261024383034) (lf 10134560903) (lf 10134560903)) (node (lf 1384489) (lf 950352991003951142) (lf 1384489) (lf 1384489)) (node (lf 114912455614661) (lf 1071984262045827132) (lf 114912455614661) (lf 114912455614661)) (lf 13429720636300764741676)) (node (node (lf 81000834017453136196747268) (lf 7822176175558769311768) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 4228177935) (lf 8781695088973470040072) (lf 4228177935) (lf 4228177935)) (lf 131405532717199) (lf 16510730430)) (node (node (lf 15944596496389) (lf 109955995140124) (lf 15944596496389) (lf 15944596496389)) (node (lf 11437512780695877238806) (lf 828752501322055700) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1777815) (lf 3162419)) (node (node (lf 10671579275) (lf 927840485727911988) (lf 10671579275) (lf 10671579275)) (node (lf 35738356244511) (lf 936839987327369254) (lf 35738356244511) (lf 35738356244511)) (lf 1990887) (lf 3309941))) (node (node (node (lf 79791760605864921497911300) (lf 112163273048140) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 15637749925) (lf 116011631575108) (lf 15637749925) (lf 15637749925)) (lf 1663051) (lf 7449976913)) (node (node (lf 5301739535) (lf 927825092565123096) (lf 5301739535) (lf 5301739535)) (node (lf 32439284424723) (lf 8560036924712169029644) (lf 32439284424723) (lf 32439284424723)) (lf 44535388905489) (lf 3326217)) (node (node (lf 117110136316053) (lf 756691605259616286) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076653869361651925142) (lf 936830091722719252) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 5973286937) (lf 3506497)) (node (node (lf 10551960982613777399822) (lf 918836585008037946) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 175926223028284) (lf 882798990016872490) (lf 175926223028284) (lf 175926223028284)) (lf 15906709733) (lf 79171279937552)))) (node (node (node (node (lf 1597579) (lf 109964249595932) (lf 1597579) (lf 1597579)) (node (lf 1466531) (lf 116010825875464) (lf 1466531) (lf 1466531)) (node (lf 125907840311429) (lf 936846584397135922) (lf 125907840311429) (lf 125907840311429)) (lf 15503777959)) (node (node (lf 7379454317793767399556) (lf 711647912404434960) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1417261) (lf 828752500516749320) (lf 1417261) (lf 1417261)) (lf 130305886871749) (lf 16443662549)) (node (node (lf 44531361882121) (lf 810742494416699420) (lf 44531361882121) (lf 44531361882121)) (node (lf 29140480991253) (lf 8707718963693170966540) (lf 29140480991253) (lf 29140480991253)) (lf 1728707) (lf 3490073)) (node (node (lf 10268893319) (lf 819747495453573160) (lf 10268893319) (lf 10268893319)) (node (lf 94905178124558541550665770) (lf 101166076100644) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 1728667) (lf 3375445))) (node (node (node (lf 11074084997) (lf 107213927219244) (lf 11074084997) (lf 11074084997)) (node (lf 8412526040113556504708) (lf 950357387842568212) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15503777927) (lf 1071971072872398928) (lf 15503777927) (lf 15503777927)) (lf 7449976939)) (node (node (lf 24740957888523) (lf 954842292282884112) (lf 24740957888523) (lf 24740957888523)) (node (lf 130303739125925) (lf 1044936277747367944) (lf 130303739125925) (lf 130303739125925)) (lf 1695823) (lf 1693418338862825560)) (node (node (lf 1712273) (lf 837769590141796380) (lf 1712273) (lf 1712273)) (node (lf 134702591025317) (lf 801718803024461838) (lf 134702591025317) (lf 134702591025317)) (lf 9003002017000365523092) (lf 3326245)) (node (node (lf 10268876937) (lf 7822320301741961707564) (lf 10268876937) (lf 10268876937)) (node (lf 33539064504365) (lf 8707800041680603316260) (lf 33539064504365) (lf 33539064504365)) (lf 436900847076180048) (lf 3244397))) (node (node (node (lf 11208351879) (lf 112161125400640) (lf 11208351879) (lf 11208351879)) (node (lf 57727112224777) (lf 950367284923760682) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912455614601) (lf 8707800059272789360708) (lf 114912455614601) (lf 114912455614601)) (lf 15906676941)) (node (node (lf 112711552835723) (lf 810731502253277208) (lf 112711552835723) (lf 112711552835723)) (node (lf 1360147563424301070) (lf 8707502790911056789516) (lf 1360147563424301070) (lf 1360147563424301070)) (lf 1071971074416656526) (lf 3252619)) (node (node (lf 29139004465157) (lf 6442975260) (lf 29139004465157) (lf 29139004465157)) (node (lf 101717107957911) (lf 9002749779680795328532) (lf 101717107957911) (lf 101717107957911)) (lf 2023623) (lf 3506485)) (node (node (lf 837756402512576650) (lf 918834384642506806) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4228341815) (lf 8560226090190170095654) (lf 4228341815) (lf 4228341815)) (lf 1925283) (lf 3424633))) (node (node (node (lf 92918464454791) (lf 116554675683363) (lf 92918464454791) (lf 92918464454791)) (node (lf 15637881001) (lf 116011227922492) (lf 15637881001) (lf 15637881001)) (lf 13758980235) (lf 202317522370664)) (node (node (lf 5301723143) (lf 810734797835190300) (lf 5301723143) (lf 5301723143)) (node (lf 102816619602099) (lf 7674611223571009454092) (lf 102816619602099) (lf 102816619602099)) (lf 6510223433) (lf 3293453)) (node (node (lf 954862087250813074) (lf 819741997895434270) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 101717107974313) (lf 828753601907441700) (lf 101717107974313) (lf 101717107974313)) (lf 14564270233) (lf 3227973)) (node (node (lf 12819095707) (lf 927851479636181056) (lf 12819095707) (lf 12819095707)) (node (lf 581699) (lf 1071950177185005610) (lf 581699) (lf 581699)) (lf 15906676933) (lf 83569326448664))))) (node (node (node (node (node (lf 1106053) (lf 107212987154460) (lf 1106053) (lf 1106053)) (node (lf 10671562897) (lf 954876376337989696) (lf 10671562897) (lf 10671562897)) (node (lf 1613893) (lf 8707800044979138199594) (lf 1613893) (lf 1613893)) (lf 9003074085041038983332)) (node (node (lf 92918464454789) (lf 756683904920027152) (lf 92918464454789) (lf 92918464454789)) (node (lf 3959775243) (lf 950373883335802942) (lf 3959775243) (lf 3959775243)) (lf 1679437) (lf 16577896691)) (node (node (lf 87420906365063) (lf 954849988058529820) (lf 87420906365063) (lf 87420906365063)) (node (lf 102816619585683) (lf 855785093665898508) (lf 102816619585683) (lf 102816619585683)) (lf 114912858316945) (lf 3440913)) (node (node (lf 1677910035) (lf 918821190502973470) (lf 1677910035) (lf 1677910035)) (node (lf 101717040857240) (lf 765702100633337892) (lf 101717040857240) (lf 101717040857240)) (lf 1007711) (lf 3424585))) (node (node (node (lf 872488965) (lf 10939531292) (lf 872488965) (lf 872488965)) (node (lf 88255274414891845003001860) (lf 950357387305697292) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412670170696942895236) (lf 8707718984583891894322) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 860233)) (node (node (lf 11476770955) (lf 819734303461523472) (lf 11476770955) (lf 11476770955)) (node (lf 59927477723179) (lf 828753600028393480) (lf 59927477723179) (lf 59927477723179)) (lf 130306960662733) (lf 1103514964915290292)) (node (node (lf 114908697059469) (lf 927836086473162780) (lf 114908697059469) (lf 114908697059469)) (node (lf 64325524299797) (lf 8781587004781436207116) (lf 64325524299797) (lf 64325524299797)) (lf 102762974726248130400632900) (lf 3522845)) (node (node (lf 12282224791) (lf 954855485616947240) (lf 12282224791) (lf 12282224791)) (node (lf 105015911276699) (lf 1071957877390688292) (lf 105015911276699) (lf 105015911276699)) (lf 6510321741) (lf 3539285))) (node (node (node (lf 11074183301) (lf 100062001020963) (lf 11074183301) (lf 11074183301)) (node (lf 100616656707719) (lf 1098994317488193556) (lf 100616656707719) (lf 100616656707719)) (node (lf 44535120437257) (lf 936856480001851452) (lf 44535120437257) (lf 44535120437257)) (lf 16040943819)) (node (node (lf 24740957888517) (lf 900803493189877784) (lf 24740957888517) (lf 24740957888517)) (node (lf 130303739076749) (lf 1062924286098374664) (lf 130303739076749) (lf 130303739076749)) (lf 100949364644900102929432590) (lf 2007277)) (node (node (lf 12013707411) (lf 100062001020956) (lf 12013707411) (lf 12013707411)) (node (lf 1098979476296319124) (lf 1062927584633257998) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 974919) (lf 3391789)) (node (node (lf 14564139161) (lf 837768491032854580) (lf 14564139161) (lf 14564139161)) (node (lf 35738221912093) (lf 765703200144965670) (lf 35738221912093) (lf 35738221912093)) (lf 106994141370981130044981282) (lf 3408241))) (node (node (node (lf 1122313) (lf 6442999872) (lf 1122313) (lf 1122313)) (node (lf 128104447402149) (lf 1098994318964588586) (lf 128104447402149) (lf 128104447402149)) (lf 128107668971721) (lf 1957999)) (node (node (lf 774698310208405636) (lf 918817891968090136) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1409192) (lf 7010501415318493364236) (lf 1409192) (lf 1409192)) (lf 5436465229) (lf 3326211)) (node (node (lf 83418980840614172431630340) (lf 927853678659469340) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 135802102669479) (lf 7674647256766074994708) (lf 135802102669479) (lf 135802102669479)) (lf 5973385289) (lf 3391803)) (node (node (lf 10478164998020038606868) (lf 954863183003811894) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12819325111) (lf 101166478753834) (lf 12819325111) (lf 12819325111)) (lf 7047258181) (lf 3187075)))) (node (node (node (node (lf 1597573) (lf 100066497314844) (lf 1597573) (lf 1597573)) (node (lf 303139) (lf 918844281589432392) (lf 303139) (lf 303139)) (node (lf 117111747322053) (lf 855785096216035378) (lf 117111747322053) (lf 117111747322053)) (lf 16577798375)) (node (node (lf 110512261111941) (lf 837748699420655632) (lf 110512261111941) (lf 110512261111941)) (node (lf 129205167038635) (lf 950373883738456132) (lf 129205167038635) (lf 129205167038635)) (lf 59928551661581) (lf 2007157)) (node (node (lf 113810124955783) (lf 819747494782369820) (lf 113810124955783) (lf 113810124955783)) (node (lf 8929043885775664726162) (lf 882782497342455820) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 941365585509941392) (lf 3178773)) (node (node (lf 2080563219) (lf 918821191845249054) (lf 2080563219) (lf 2080563219)) (node (lf 34638710399027) (lf 8707628904894762926116) (lf 34638710399027) (lf 34638710399027)) (lf 614427) (lf 3457357))) (node (node (node (lf 1409392645) (lf 89620801650718) (lf 1409392645) (lf 1409392645)) (node (lf 99517145063557) (lf 950373879980359692) (lf 99517145063557) (lf 99517145063557)) (node (lf 4899528711) (lf 129754720993340) (lf 4899528711) (lf 4899528711)) (lf 128108608430249)) (node (node (lf 13624270987) (lf 918813493921579024) (lf 13624270987) (lf 13624270987)) (node (lf 59926403915789) (lf 7231889363602151653384) (lf 59926403915789) (lf 59926403915789)) (lf 130306960629901) (lf 16577880247)) (node (node (lf 14026940559) (lf 837768490630152220) (lf 14026940559) (lf 14026940559)) (node (lf 101716973740197) (lf 738668408241160206) (lf 101716973740197) (lf 101716973740197)) (lf 134705007206597) (lf 3473695)) (node (node (lf 1261021641035644936) (lf 900812290893873192) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 104466155454618) (lf 936838887815741476) (lf 104466155454618) (lf 104466155454618)) (lf 6241755165) (lf 3359067))) (node (node (node (lf 1006706695) (lf 102265520652346) (lf 1006706695) (lf 1006706695)) (node (lf 1035927981128999074) (lf 950373881590972452) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 99135754527523827993837576) (lf 1062963868517138492) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 1941613)) (node (node (lf 81000833945388945089052676) (lf 83569326391320) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449436199) (lf 8707800026287440527368) (lf 7449436199) (lf 7449436199)) (lf 131405666967695) (lf 2023663)) (node (node (lf 1220629) (lf 927843783054671900) (lf 1220629) (lf 1220629)) (node (lf 11437260579116744491030) (lf 8781587005880947834894) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 1777875) (lf 3440943)) (node (node (lf 3959660571) (lf 98962489475124) (lf 3959660571) (lf 3959660571)) (node (lf 1564735) (lf 936849888703545382) (lf 1564735) (lf 1564735)) (lf 1876163) (lf 3506545))) (node (node (node (lf 40134926016521) (lf 109964249792584) (lf 40134926016521) (lf 40134926016521)) (node (lf 128105521160359) (lf 12348710972) (lf 128105521160359) (lf 128105521160359)) (lf 8560262138234951729288) (lf 16040911055)) (node (node (lf 918828891648401540) (lf 7822320290746845429784) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1466419) (lf 8707601870102859120652) (lf 1466419) (lf 1466419)) (lf 6510223439) (lf 3178761)) (node (node (lf 117110136283283) (lf 113256140750876) (lf 117110136283283) (lf 117110136283283)) (node (lf 135802505322663) (lf 1071957876316946452) (lf 135802505322663) (lf 135802505322663)) (lf 794713) (lf 3408193)) (node (node (lf 1302559) (lf 954865381221597242) (lf 1302559) (lf 1302559)) (node (lf 175926223028284) (lf 1062950678538584106) (lf 175926223028284) (lf 175926223028284)) (lf 7852564549) (lf 89619861569552)))) (node (node (node (node (lf 1597575) (lf 10939269148) (lf 1597575) (lf 1597575)) (node (lf 1351843) (lf 954875277631717452) (lf 1351843) (lf 1351843)) (node (lf 117111478853765) (lf 1098979476094484530) (lf 117111478853765) (lf 117111478853765)) (lf 16040911047)) (node (node (lf 110512261243017) (lf 927820693310242832) (lf 110512261243017) (lf 110512261243017)) (node (lf 1053936882281627786) (lf 7231754255613330292744) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 114912724082885) (lf 7852564533)) (node (node (lf 9346855575561) (lf 927833887449874460) (lf 9346855575561) (lf 9346855575561)) (node (lf 33538661834789) (lf 1071933684510588940) (lf 33538661834789) (lf 33538661834789)) (lf 696403) (lf 3408153)) (node (node (lf 3691175943) (lf 6862999535715749363752) (lf 3691175943) (lf 3691175943)) (node (lf 67624059232307) (lf 7010564478907416199204) (lf 67624059232307) (lf 67624059232307)) (lf 1810635) (lf 3457359))) (node (node (node (lf 4630683653) (lf 107213658783784) (lf 4630683653) (lf 4630683653)) (node (lf 8412526040113757855906) (lf 950352989393338382) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 13490512007) (lf 1062953978012991550) (lf 13490512007) (lf 13490512007)) (lf 128108541313192)) (node (node (lf 1155085) (lf 7822320286348798918672) (lf 1155085) (lf 1155085)) (node (lf 11611234469) (lf 101164197052424) (lf 11611234469) (lf 11611234469)) (lf 8707854109071898132620) (lf 1693418338862825560)) (node (node (lf 14026940557) (lf 927840484519739420) (lf 14026940557) (lf 14026940557)) (node (lf 134702322573477) (lf 7674593210272011567118) (lf 134702322573477) (lf 134702322573477)) (lf 8117540287063797563540) (lf 3227941)) (node (node (lf 1261056275853246472) (lf 819749696624312364) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 35738222026805) (lf 1098968476816998436) (lf 35738222026805) (lf 35738222026805)) (lf 794719) (lf 3309923))) (node (node (node (lf 11208302727) (lf 107214866743354) (lf 11208302727) (lf 11208302727)) (node (lf 22542605918217) (lf 950357389318963242) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595147973) (lf 1071986461069115452) (lf 128106595147973) (lf 128106595147973)) (lf 15906726093)) (node (node (lf 81000834017453136398098436) (lf 756688306724732952) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 7449600039) (lf 6051171644292049518604) (lf 7449600039) (lf 7449600039)) (lf 131405532684431) (lf 3162371)) (node (node (lf 29139004497941) (lf 112155286831132) (lf 29139004497941) (lf 29139004497941)) (node (lf 11437512784544503480342) (lf 738671706776043540) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 1728711) (lf 3277107)) (node (node (lf 12550660251) (lf 954862083492184116) (lf 12550660251) (lf 12550660251)) (node (lf 4362592311) (lf 1044926379994873894) (lf 4362592311) (lf 4362592311)) (lf 1892547) (lf 3252619))) (node (node (node (lf 79791760605869319544422404) (lf 113256140750883) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 128105521160357) (lf 116012436881488) (lf 128105521160357) (lf 128105521160357)) (lf 5302231115) (lf 7449944145)) (node (node (lf 2080497675) (lf 954846690329395224) (lf 2080497675) (lf 2080497675)) (node (lf 63225878470707) (lf 828755799320117260) (lf 63225878470707) (lf 63225878470707)) (lf 6510223437) (lf 3178765)) (node (node (lf 117110136283269) (lf 774706003769131038) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076626847213796245654) (lf 1062930883168141332) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 729113) (lf 3522881)) (node (node (lf 10551960982613777367054) (lf 927843784262795322) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 21475369022) (lf 936842186350624810) (lf 21475369022) (lf 21475369022)) (lf 16443580645) (lf 79171280199696)))) (node (node (node (node (lf 1335443) (lf 112161125400604) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 116007604027400) (lf 1351717) (lf 1351717)) (node (lf 125908377182341) (lf 1062947375842558002) (lf 125908377182341) (lf 125908377182341)) (lf 9076870068535266164902)) (node (node (lf 1006739467) (lf 756683906530738192) (lf 1006739467) (lf 1006739467)) (node (lf 33538124898341) (lf 738665109706276872) (lf 33538124898341) (lf 33538124898341)) (lf 112713566560397) (lf 16443662517)) (node (node (lf 1225023080250851340) (lf 819749693805658140) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 64324987412517) (lf 8781505939988143390732) (lf 64324987412517) (lf 64324987412517)) (lf 1990867) (lf 3522841)) (node (node (lf 12282175639) (lf 819747497601056808) (lf 12282175639) (lf 12282175639)) (node (lf 94905178124558541550665754) (lf 855785095276511268) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1663131) (lf 3391829))) (node (node (node (lf 13221568645) (lf 98966985769012) (lf 13221568645) (lf 13221568645)) (node (lf 1368103) (lf 116010825973780) (lf 1368103) (lf 1368103)) (node (lf 8486430125394151096454) (lf 1099008063799459948) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7315742763)) (node (node (lf 42333143932939) (lf 756688302966538264) (lf 42333143932939) (lf 42333143932939)) (node (lf 130303739125901) (lf 855758700152324104) (lf 130303739125901) (lf 130303739125901)) (lf 61028331806735) (lf 206716105719896)) (node (node (lf 3422724115) (lf 100059853537308) (lf 3422724115) (lf 3422724115)) (node (lf 134702591025301) (lf 101164599705614) (lf 134702591025301) (lf 134702591025301)) (lf 729159) (lf 3457321)) (node (node (lf 12416393365) (lf 900814489917128748) (lf 12416393365) (lf 12416393365)) (node (lf 33539064504349) (lf 8781587017975575740452) (lf 33539064504349) (lf 33539064504349)) (lf 436900847076180048) (lf 3309933))) (node (node (node (lf 13355835527) (lf 112163272884288) (lf 13355835527) (lf 13355835527)) (node (lf 1333122667058085896) (lf 950373881993625642) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 119311039013061) (lf 8707908152260916215888) (lf 119311039013061) (lf 119311039013061)) (lf 15906676909)) (node (node (lf 95117487743109) (lf 819738701508034584) (lf 95117487743109) (lf 95117487743109)) (node (lf 1360147564766511118) (lf 666609714691473420) (lf 1360147564766511118) (lf 1360147564766511118)) (lf 1071971074416623758) (lf 3260675)) (node (node (lf 46731190509573) (lf 918844280247222300) (lf 46731190509573) (lf 46731190509573)) (node (lf 135802102669491) (lf 765693304540315668) (lf 135802102669491) (lf 135802102669491)) (lf 1630359) (lf 3359031)) (node (node (lf 33537050976269) (lf 100062001102902) (lf 33537050976269) (lf 33537050976269)) (node (lf 34638576148511) (lf 8781587019075087368230) (lf 34638576148511) (lf 34638576148511)) (lf 1990819) (lf 3449251))) (node (node (node (lf 110510650499207) (lf 116554675683395) (lf 110510650499207) (lf 110510650499207)) (node (lf 15637749897) (lf 116011630624828) (lf 15637749897) (lf 15637749897)) (lf 15772278987) (lf 202317522370640)) (node (node (lf 5301854223) (lf 819741997224149020) (lf 5301854223) (lf 5301854223)) (node (lf 100617462112403) (lf 8560054939110678544396) (lf 100617462112403) (lf 100617462112403)) (lf 53331750363153) (lf 3326221)) (node (node (lf 7822230218758660702340) (lf 819742000042917918) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101717107974297) (lf 747687702123823140) (lf 101717107974297) (lf 101717107974297)) (lf 119311240331416) (lf 3260741)) (node (node (lf 10671546511) (lf 954873077803057216) (lf 10671546511) (lf 10671546511)) (node (lf 614467) (lf 8560145027595900534826) (lf 614467) (lf 614467)) (lf 15906676901) (lf 89620398997528))))))
set_option maxRecDepth 524288 in
private def p22998 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x33ac35d437382c216b434c87a086e30dc42b083729a9f16641d74d4d8c4e1a026a5c1f31a9333c41fb4d4787a60fca67fc3e719fd351665187da9a871a6435d47678fd61d9a3afc7ed0ebd1ea63f687a90a99350635686b10bc114e62bd85388eef1de43bb47978f9a1e5a4cac06d0369242e48589949a7f0f5c1f9490b921634e62db8d389a7b05640d84d3b8b7634e2054c3e3015131d63558c749a7315bc2e0c5a90b8134de2db85c09a6b0eec699c3d107e534c617783529a5f0bc46434d2d82ea14e2695c5730c4e1afa2dec56d09fa16f2694c10b1921349e28f85a09a4b17ec11b4d238fbe1d82690c5a919f9347e3ef87189a3b33cc0f94d1b8eda1fb439481f30b0a1702346c51f0d1934661f486d49a2f042c26d4d158a3616c429c4d138a3614e2688c40f0a69343e2838479096534363ba873103e9342e28d85349a1319046724d07828e0c2a644c1cf0776079a38bc7210e2d027664481b08137026c003809c9a0b05643d0c5170f41340e1788c189a030bf41d74cf98ad6145c67c4cff85fa0dd267ec5710b8133ee21984708f3f16ec1ea81d103e51e163cf87eb0f0933e629581b119ef1e7c3f587168f4314ac3d087df0e46079a398c7b30e611c863f5872099eb0f6463c8cf387e633c639487ed0ed933be0cf86b306e9089601c822499ab16c420785368c3b029c65b461b8c3a186c2b1436784320e141b385630c3a3352676c5db0bba052c1884ceb8fc61c763d9871c99d317d431a4ce78bee18d2672c5f50cc9338e09280e681df02c42d040eb81d600240774ce18c8a0a5266fc5f519bb184c136863499a717e46694cd7843a335a66dc61304da1f0266cc11100b6158a66bc1470672331266ac06304a1334e232863299a309541754ccf84fa0baa3c0c7b10f0133362fa87d6955317342ed8664895f03b4250c4a1095e16824ccc43508e1265e12c8aa8921b26644cb83bb1219332e0208178999318fc32a4cc785720a62661c437004532ee2ea85cd0c6932e62bc8562994f0124299818095a301246534acf83b6076401146f98fd21be236bc6d700091b6e36d8004885310042568428959315e429c4755895612742d0471f8fce1d52376c6ed0e3d1f5634d81690dbb1b743ea4abb880210a255ac0630ac51f0602e82508dd31ba43e04a9b842e012c302823a8faf183431a47b98b8e1ba43dc47bd8806017c26b8617087d1eee32185a08efb06a41bc475780320a34188428b8516330c55d44bb84c6085c3ab82390b92172c25d4757800e002412885d3052d1d0e30986348e27191414b46e18dc21d5a37ec4010096181421246e58802012c30284268dbb1b9438944bb84a2004414b44b58976165c25a428b842e0b0c16082b7159e2b0c54c8ab1198e1b745648605051632ec11d428b8dba2b2430282c3159e2b0c1608a99056e2ac4663863f053a0c543be8a9b05162ad41978aba8db31ec437e428b805e077c20080a104260e4c09f828b0e861b6437b870f01aa05a4243852308511df619d8aba8dbb0b0454c82b7156202841618acf0c7e084c561829d0bd6123c36e877d156a0e4c14587430db21eec32a477d80660fec19a833715362b440ef852501aa103437d87d70ef91b761608a9900660b0c567848f0bd60fec56182b71562331c050863f04260a7410b8cbb047617343018ad10caa1eec3de86d90dba1d0c3be828b081a0e341c98525156a32e454d4cc7814218fc109829d042e002c012804b0462011c5648a9b07f617ac24781df01aa1bdc37d86d90dba1d0c3be828b081a0e341c98525156a2b44662c6890621330e138821719822b246618009004a010c0238a991536331411b8315065e0cf455a8ad11586085409f86850a4a077c0b4870f0db21d5417d838d07260a4c5584cc5808e2a6c0218a99004a00241fd82170b96178c2ff8603159e2b442478525081a1df436e86fb052e2ac405082a901aa077c5614cc384e233045648217046a08e418a833b065e0cf42e585e315362ad45688ac3027e149410a86850d361f4c36c875505f60e341c982951561330610b804b0c0a08e265fc7bd0e6f1f5c39b42298bda00d41144cbd8c9602cc14c4cbb84e22aea65cc147062132de3248296996b1c0c659c7ed0e5132c634483370d4d32be05985a0995b0fdc3c4c7dd0fbe1dc231cc7cd0f1118de31c85c90c6d119623284570ac532ae324867099530e9418985db053511ce642820503aa008a236c4730aa211b2653c4010a66180421446478c8e1682652c57d0391328e3f5879e9943075405a4c9f8b5a14a464ec1e519371e843ef8722993316a42df4c97878a0fba64ac47709251e6624084e08dd71bac3cc4c93870605d40e44c91886611e428284da991f10cc26f4c8d8afa146c20785b10a6e05d44da89d50cc6141423c84b09917192414d4c898e521fb438a4c87839e0efc1cf4c858342074c1024c838bee18ca640c3b707e531fe32b865d0bc131f663e8953077224aa63ec3bb078e26e263dc4fb018a047a63cc5bb039a31aa32cc6590cbe178263bc3d118eb0bc41a94c738aba154c638c09708dd31be17883b7065931b62bb86ba98d70f640544c698cee19d46294c678b6e15942d285c0815306540f940a5814a02a42d04c65828e0c3a574c20f04492a86550803100562a5a550cae9004e2a82631c04101d1) (ReplayFast.packedGroup 6 0x7226f1c42d1bc538a63028aba898715242614e2798fe1b326f0c3df03a23782712c4330a21388e32086649c43101c3478d0a9c3f063469e4d639ac614aa386c6e30c461c3270ec0450849386e0d386b307d60dd270cc407029e14da70bc6b307d61b5270ac7970e5d384e3478d729c2306c4707c54b0d753836310846e9c1716bc390878303ca38262c784929c0f35e434c8d629c0b31fc23d84b086031abc180868c9c07105c2354de98d1e344a0d1c1a31bd138060568cb69bff149435b4dfd8c9e19fa6dbc68f1b6d37ee32384d5090937e621984da9bef123c33f4df588fa12ca0dac18d036937ce01f84229be315541024def88f616823dbc1a90f6d363e688840f1b1d1e162d584090f0a14a26f6c4c10cf637ae37587ce834306840114de985fe05326f3c6010849379623c84d89bc719ac2634dcb8c4e30e26ccc1a10299346e29e86fd069534161cb85928f531b8c386444388861ea2670c5791a25331e68f878d0aee366469e477d848e1df264fcc9f0d6d1c3e36b870e9953012c302823c993f151c2264c998aee1712649c66b09811fb623b84c08fd7012421247e988f2136a24cc4990b411f9e2fc84208fbf1b6c37847dd886611a23e6c03b007e14da3e1c0590ac51ede0d180228a6b146c29a45b78b6e346a3dac5ad1a091ece28b8c9e8f6316dc64c47af843a32a23d6c3271b9508962f982248f57086c67047798436331a3abc01b0ead08a610782288b7715ec64941f58b7607d22e2c5b70b890be610a82f885f7085417d440b87f6102a206c3fb0819088e1078222898716e4261452b8a2e14aa293c5170a4d170e2db85c283e316ec0f841f78b7607da264c5b90991131e2dc84c6898316e426044c58b721312113c20f044d088610782208e831de43a046e78f661b9a385c7b30e151c963d987248f171ecc3c546db8fd21b6a3bdc7e90ef51cd63f487348f1f1f343c747098f9a1c2239fc7cd0e7d15363ef854c8f1b1f7c3ee47838fd61e323adc7eb0eb51d1e3f587468b271fb42c941418fda05023b2c7ed0ec91d2e3f6874a8ed71dac3c146f38f621bca388c7c30e21171e3f385c68daf1f9c36b47018fce1c022e3c7b50b8d1c363db85c68b271ebc2c9454d8f561532373c7ad0a9905063868140800b1b9c00246df8dbe00122dec5b70b7937860ca81f38b7607ca2dfc5b70b7d377e1d282950bb60a4c00c831086bb0ccc344814906ba0c3a688c5790b6234426eec6ab18d935be2d98d6e9a0f087468347c184321f0230ec21b0c3932c63018cb0998b08746624ddb8c3232aa645c21b191508f610b823c8477085c11d442188021082213c401084d0536290814c846f085c11b4239842e08e211ac2170469094e10c82528527086c149425184320942127c219049d093610c824c8a7b146c29e45378a3614da29dc51b0a75121620284848847100421144258802109221fc403087d0a6e10d829a852b086c14a429984360a6214bc21b052d2a8e1458aa2862308741884313843a0c4a187c21d061d0c2e10e830a861b08741864c65843a31926b0c3e51ac13766356868c99b7086466d4cbd843632f225dc2b70975375e21a85629bab10cc28484709ba711e425b4dd18a1611aa6e7c18d06ad35be28d86a11add367e0ad8d9e9b9b10cc2b14dcb86522e726c8c18d19f11e1e3408d910f0d1e463d987908f0b1e142264cfd8b6e33f235ecd450d7936b62bb80710c5a36b26e4c46d08d617dc30886349b8f07340544dc58d561aea6e1c5bb031207ca6e0c5ad02b232226dfc78907e136f61dd83f89a4b085c6924dbb8c521ca26dccd1f036936de0a78d129b6b150c3944db38fbe1e1a38cc7190fbe1dc41f94db19ad60fba393c7790e4d36be2d68159035e1c5c6444dad9b3206d26d5c3d707ed34862db8d209a2f10cc2848d169b531aac35f4d2d8af634b24ddcd391375369e07080228a53145c2944da5818a07a229ac5351a2210543324da3878a055c6d0cd7f07f1367e34c8cf89b3b16b46cdc15919f1352e2dd8d4a8e5316ec1fb876d0ee21fb43ef87290fba07cc6ccc54b0d7d35ae390876e8ec31cb43ef87611ad5365e21684509b2b1c4c3814d598b5e35626c9c6830fba36463ef87c88f4316b43d04d8f8d8e12d26c6c4090899362e2cc86cc95570d14555834698d716ec6a48c6a8dc700143d886e29ae30f9c6b84d2d8d4a34b265bc21b196d14e628d85b30a7136260ab81b09b0f076c23e85a09b0b0bf41a24d738a2e053c2954aab808e08e2054c5bb01512a966b987e08f4b1ecc3d2479395aa2a9412c8aaa8e271fb43c941b784361c4a0d7c1b70a8606ba6c1c75f0ed936062c8858303cd35fe0d88d7d9a3e1dc26bdc5430a820d5a6bcc5170ad2058434c85ad0a55344628d8d109aef0314274811e99ab146c66a4d758eee0fe26b9c6810f971f343e54d7185fa359a6b7c4150a6935b631486be9593146c2d986a5159134f62b58d3c9a5b146c2d98d2c9ad709041ab47518f9a1d426b4c5b50d9934762dd8d1c9acf0dfc6774cf187aa06243cfc3f319e21e7a686c5bb01e634341fa4d658e2e06c26a8c5771aa1358e6a286ba8b8316dc2e041778ade34da0b7c17702de008a6b0c1a71abf075c1024d5d839e0efc0ab81e69ab716cc3664d59818a07926abc4790b4135562cf84b89aa705b40114d518362)) (q (ReplayFast.packedGroup 6 0xfc434087cb0ee5367e3358d491bd619fa0adc15b0a96367a6a4c66b0ec507de07983db1a9207da0e8c1d107aa36d479b4d939b261afa79ec3f71b060d4a79dc3b719e13ce617783489e6f07441ea8d4a9c7b160c71e4d9f8b56367a5f7cc2f17de0e4c6094f35880614742b14f338b4e16f2798c51b0b66029206cc0d901be008a797c3031e5b06640a64f2b833a0192794c21d04320dda793c43700c9350e238846b104b17e455d48238ad2350a03dc823104a008a03cc811101e008a000c079000201ea35cc6b90a821b0271fc6990ad218a45528e3e9e4b0d2c1a18689062537e62848df89e470ee41f84e7b8d661ab4187415b8aee056c73d4da58b5e36926c4c18d1b111e162b387849a1b0f6c6864f0f8c8a3c3a790c3e71a0114662bb8da8836b15dc0da41418a3205021cec6010739396e0568292844b0f9472d420f841e089278fc68b0bb6175433886d49adf15e46b74f1d860a3762679ccf303e93a7626f84dd08763a7265cc51b197137ee275842d098133fe2d080af1bf530fe3598cfe97c7016422c843e95ab075c76e45cf8802100c2eb85cf0af22b525c1cc3f185e0c945d24ad588d211ac04a86348f272b543c9825b04ba2e0a5e1c27304712b5656a8be304ae2f0a75bc5a71d6d2f9620084030afa11ba5c7cbe5171d3c6e10f8af9055a2bba1d4c3a90b413c6628e84031e2b1acc78a4aab84ea2aaa78bc2751dfd1ed60e787b49e2b067c2b14f13877e073c0f34f11834e0de2787c2bb0cc92e9e60a8ba7062e30c23bcc0a70ef13c3611583449e17041424084da873b14cc213439b873a16441cd47b58ad61ed2214c5690a55011602285fd08513c2619a83ae857f029c15f4f0782620b92782c5b707ed3b0e0218ec29e0704cc1054f01814e0a4a77fc5fb1dfb010c11c4efb8c26093a17dc68505f53be62fd8279007a08e277bc0751deb1bcc39d4ef38c32093a3b4c6d90ed1068e0b581a280af015c778c61304a1341608b804f00e50e561ca8d048df71bec0664eef84d6015c776c61904a13bae08a80e88cb7196c2f04ee9815a322a773c6190f810d460188220869f0d442a5834e9dcb00ac5744ee38ed61bd25b0cee316c20c8c5c94ee386320c5c5aa4ee18cd613bc2624edf8d120c3a76ec5b50b413b6e0a280ab004515b62b685c49db301747204ed78c8a17fc15e866497a318a431389ae957b2e8c55e825717a11cde426880310521cdc4404ed58ade1712769c5b30b6a2aea768c603067a1a9a760c00b01d1309e0de828097cb2f945d782a116212f96152829f15d52e3e5fb8afd05562e2a580c34b028e0c4a57ccb01171e2be41518ae4971f0aa47604b01962a2ecc1508bfa95df2bbc15282ab171d2bbe580829f15dd0e46613839117c93b3e1548c4e9d9b049409b84da9d6f15bc75b4ecb83f602ac0884c019d963b3460082a516393b3615382b115f53b2e6228bf305522c32764cbe918520a94583486f8c4e21ba763c015002e3502762c03d1d8717fc11c439990de13b443d438f9d860e641c78bf89d87310c1c98bfe846f180c11b4ec1855e2e1a75fc5690f413af614289ca9d77192414a43738ad20dca75cc5ff046d07b6020818083c7078c2c281ec9d6f13dc2df4eb5821e04340114eb3808a028c0744eb1808e012c29b4eaf8c1a18cc756c5cb0ce1390612986b10c321b526dbc78d1a3e36da66ac56f1c811e962bc8d1119aa1a3c0a787a49d57084410a83548b1316242604ea98aee06c26dbc5771b6e3772753c58d098136de6db81b08f4b1aac3d24ea59a16344c02481789d4710cc26784709d43186c1294e9f8a263a642884e9d8902008a74dc59f04093a662bc8cd49d2f174c3194e958082011429b4e778aee39da043c08700fa008a740c0431d013a4e05181129d23163c2624e8f8aaa157c2374e8d8876042426d4e8b8bb61a9a744ce53081536660e98d989c0f198c25c4d9b83a616826b2cd651ab92d9626785108ec711dc26247318ad2381a1efc3df0e6237820d0c1a503411d7618b8b648987130c35f47378b5a06346cd43df832a0f7a398c7310ec50f7e1ef8c74865b14ac3ae832c8df71cdc37d4e878baa1a9a6e1c6030479119e2b78466813b062404e8dc29d0b012455d44678ad215dc47b445b88ce116c2b14e838c22183c2b14e818bfe0b1c11e4e7f831a31d273ec18d036139ee34c85ab1ac539e620485289cef189c6d44e758aee1e3468f86bf0a9606c2739c68b18c939c60048296857f0afc0db4d51851e17823d2c18d1aa11d763d2875c8f63140c2e141838ade1ec20bec183001605f2002c76b000939be05680229cdb133c2894e6b8d121a9a734c68f0f1a3772733c0a7052d399620285a09cc703d42634e6188f212e272fc64b01660a5a72ec1d107c207d2698cd31075d396e0eb8d009cb3010c11e4e578c5e18c42f04e558c821782729c76b0e793946337866d0bc1393e2fe84249c9b07340f94e4b887e158a35ec6bd0a4d1b9e2a586b689871b9c3f141f1898607c2724c78d0d7d391e07981f49c8b11f425c49bb8aba11c2490c9bb1241390e21984d89c8313f42e24e3f8c521b0271ec58d092938ee3c68db3193d38e602284229c6f167c25b4e358c02109a719c42d0fd938c608480229c5f109c2fe84b68b4b18b46d445658b4a15942df4e2d86121a32715c5510abe) (q (ReplayFast.packedGroup 6 0x17ec11d50678a42146c0c050658d120c327b5c3411ed5418e0278027022e01d2830c0ad05353e561f48ed983ae3e52720c5430a921142619c1d71a3238041d84c179c823b640d2820482d3077c0b44ba9982e30cc18b8ba8a0b30904170411189b2137421d81109b2b0cf47a8470f8c36392a0b2c70f02c91f7628287dc9aef3244078905889f3169c27c85c289d311dc27480f5098a36546bb505f828a05e282ec6b30da9070e224840a80b7016c02f856303860e1a5b8c115208e14045004b5596d62dc41928b549e5b05841e48ade835306a41ba4d4989ce35220ecc1d91e593d863258f609c2315dc7084e3b8ae638ea82dc47b0c99416608f80b72055415e13682ea935b13fc2b648a1914201b44d650558a42147c1874f4d88f23d324fec4fd13f9414e34b87a88b230e0c2c8505181e6047a785c5091e15413e23e80b4a09b1974728504b9c4e1a7c2f086a31c4d399628e8e649e6f062479b50498a061712823c4fd0a0622b2822c6170ce141062a785212082008a821c4b9096a11e4289504181023e8281fc51f0d4d3cb61838f2ca07b020c652503b8a0e40e623c84dca06f198c36650358d323712638c57d18e140ce25a85330d991dfe388877ea063148428f83129f8b11e47e284e08b23025c65241f18e2632cc2c8858d03e140be20d8536a05b3244319502b88f2141481484b70cce37f2814c4790a0a390a693cd270bc1351634c8d791a8a1ae2813cacd1776095c5ee5025878227c24fec4ef13f9408e34c8c9ea04310e42b1501f809211aa80ec3c11241406e3148da8a0330564295501787c2276280ac0a501d9404e1e08fd89c0b16d428580951a22103c34e846d0c5e381472b501188f23a324fdc4fd09ee27ea807c5fd157540360a3804703010e76024839ca01739d43b85009829e32226f3c5371bce344a803c5b501c6198c7ea4fc18f1a3f02713c3011c4d3cbe0b58f2e98f331e4659876d1fd940166a5899f2007150c6dd4e338afa05cc7195001833e1acc1f38fff0daa146c2d9857b1e32158c5678617087e13442d04fff843a08641bd4ffd87060a027fdc76f0e42360204ec1cd02ae0272716c69d1c593fe63148fc29fef18a43404ff5843a086c1d64ce18b6633826adc6a51ab53fce0e68fbc9fe31ddc7f64fef87860fe27f6c3db07ed3fae1e38fd88ec317e431a40a9832a0f8c3b080a8808301040bd44c38aee1aac2614fe99d320cfc68847e98a0e1fa27f3ca9b09713f9631389d09fc719ac16f4fe18c4e27823c2c4f30f093f7e2be850b08e116962b985a49fbb0fd46b581e89e5f07647974e2f9c5e12ca71ccdb103cd31ae2528e3887b30f646354fdb8b8e1f4a7ecc5af019607a27c3cf8703e93e4634783db1f220fca7ebc68f1c1d3f5623c8507096d3f4e2b783d9032a3c127e8c66b1bd53f3e06181e89f9b3a540744e33882e1f3474a8eb1009913962728e329f970f6c07f8cf29f9318b435c4fc789da1a027e2c5570b413f0e6df86b8935718a431389aa9f831a6435c4deb8d0237ac2634fbf84fa18da7dec3db1a953eee7cc8d759aea1f92707c5431c1d3e467c88d1c9f730f6c0fa4f918ee2150c7c84fb7891e11327dac5af018a07a47d9cd6b07f11b0631385730f1a1b042a38d2a9a1b07346864c9f89e6327a3d0c5690d3207340b083c50f413ec61e783f6993f16ac2048627193d3ebe1c18f669f5b08ac1a44fab833a3d7a7cacf950b41375e35a8dd69f531f340e44fa78d660f9c36a41d18c5207427d2c38d076e0bc41868c0c9f4717f42104c9f8ae6327a7d0c19f070207226a1c4330a12350a7cfc19f012e0e046524f9d998611ba7cdc6a30d3e178235ec5690d7936362798d8c993f149c3d18ca30c721f6c64f4f998c521ae27cbccad0d753e567a283b11f27192c2424c9589d232520fbc19503ed3e463c68e0e9f1f0ae45f34e7984560e22661c40319851e162d586271cf21e1465185470fb634aa7c6c37d0ef9388637c86f08d831e346d986c11c4211327c5c77107ed3e263108280892b194c24a4f87996a047a7c2c0f1023d3e0e2fa86329f030ee47a1407d80fa008a7bfc4e709293df63508d129ef71a8432f86cc83631aac2bb876d0ee21d7c3c68d1f06a6377419081b09ef314246474ded8c4e13cc340410989ce03fc6a4407d8f6e091c03e81090876019233dc09508e1164e33d8ded0f92151c724454588ee1c4c2c985450fd93dde0098247035233141bd4f7580863d427b9cc3306462ea25b0cb61173a303418e8b6a9ee317442ec86329d073a0c3194f6f8ba2176431a4d638ad2358a46ac19f06f1221646a806f110938a60258e289edb0cec7b5c04704750e8e109821507453da60238e309ecf08ac1a54b0196020d127b2c14706213d8e2e885dd0cc90936126824f00c2186a7b0c0b305353d7e21b8cb89ebb051c198830e9eb7051c1d74f59886e02142374efd8c060b0477e4f57886e11c2718c5ff047904160828e309eab0a341d84f538efa008a7a8c60304753d3e355878d1a4637741a9868f05de0d1a7a6c43b09c13d2e2198cb89c4b11bc712846c9e9317f47424f0b88663c2a7a3c4dd09c210cc28a4f45995e0ec268dcd130af2346a745c5cb1d153d0e14283a08a6b1b342bc85348d2b1a5434887a899fb169c67e4f418c061b3279fc64f0d1e1b326dac3d30cd6) (ReplayFast.packedGroup 6 0x34c62da8e2697cb06347a745358b6614d25d1c5b320652df628e90408f0b15a43c245458b72151255ac4e71b3d21d60ed8f4490df15a481a483d8d5e38b2206c0390819094e12980611569208631f87bf8f021efc32a420f8be63a241074737808e0cec11a47019746096c5be46f78b6240ba0f2c7010ded03062d680c102be07922dfc0ff1f71060e0f7820882b721bc0ad90b7030607bc4148209039a0e641ec884c873335c485d88450f4222020adc39902b642dc42b415ba16e208440185bf080a147456a883d10ea22044348737044a056c42247379052200c41e888102b2003c010817b0aee213439b86ab031a39f434786990e2a347c422875f0ee20f5c1ab83532116090417790b4969f1d7c69848218b7e2084437d0b70732215a41ec5b310f520861f481d7003a005c0cd82071e3516fe40388210b7e20ca3fcc09319491c8e3158d968b7f15bc2d484ef0b7d14ee2bc85b30802003c010886f0a6d0e664108b4f03060e643fc8821080220a41dd8723110215e42e784e3107a200c67888330a7642c4426453b9afa34d40a787711cd214ea41ec3bb01262f943108db48e4720a4391857d100642cc3ba8dbc8e470eec39188031e32213467a820710651c8e20084030e451fe61cc8183209242fc41e87f88e4737040ac8daf0e4639d40338e0c907b20a42d681cf077610042028fb3100615f478c884d07a23f7405b80c5018621d4703883ca1631acc85850c58d560f447cb4fb387763ecc6e050bfa09220a482488810732060c824800f0af210042d985370042342c35281790d1e053c28e84031e2a42fc426875b0ede34d285fc51d08063c544228c6f1099412669c856f20921fc285ec57d1e2921be85f8d0a873320840c190b710de0e6485e8828a18713bc2b250c189da36d2261c18d098542fe3528178a17b0eec6da4f8187a63e0285dc51d080615ec78a50b98af616cc29b50b790422d3e2778ed48307208443484ef0306206259bcb3b166e0b3c5a74f1b82260812570cf1b15c10c965d48325181942d61a4883d045620da859c7251b82319c4144d7d8aee34d46be8e7ca0d315ec29b487b83ae3992410c87b1a72208213cc27920d142c60d38f349f9f0f047e750af8b66342a856c2b7178542ae78f830ea15316d46ab40f389f603ca843c157078a421a4cac06d0c4e140469587e10fc618e438e8994a0f7055c2d6907a86031a7c1804ff383123fca853c38b1dce0de2221c18d0d56146422181b4a14b1dc46d54fdb9fb61a6a3d8c5a90f613e1e6198d5e996b031465a4b09818a2c226e1ceb11b851c3e55a870e81e707340798f869b3714846cd50778d1241da555caab0689318e0518c628e2f06346e087171a79070e01681c29f0f03147c350a38122082a850c591137d427e28584b6a13b0d84779509b8946393a84cc01d004207747324d0387a2340a0b3c5eb02cd425e2bd8d0a81cf004407342fb827e0bea671c0a319c52f0e01e8bc29c83009c24581c2916b122c08e88b481d70a7407540378a4a00dc3eac13f0d0a0c843ea49959c8226520d8c18d036136de0c68db69ca7394c107509580ba044a849cf1f06214246106820b0336357a847c1a10ac542362908dcca1170f1c1f8508982b214a280cc5ad2031421e1fc8d7d035d421634e8c65075d420e2d6815903c932562d780c5192941462d985a09f8b16d47e24e47811607226acc14f1ab132d67238cb520a1391e1ed8e469f17347c7c55081879e0fc27b5c59f0b32142c20980e10965381e2da8e069d67129475945e78c063daa0e1c5e70385300e0eb83e907612f5e5fc8bd7059a2d125c0cc031702096c8134c03843e09748134ab1980611245584aa1805a2a8283fc66b05c141f61e98f22a0f71a646b15079802a006c0895045843a086c1da4fd18a3e0c427b9c5ab1ac531a607a8fd092f702bc089445d87b60f5c1e9897a80b3117402c843e98ab158c323904496ab2d545c9cc69189a19cc6274b5598a2315433c8c568f5b2d543d68f72864b0c945c9503786362ea2606cb9d063e3032692c2751a493d560118acf1ea940762da90368377071c0dd856286cb0d941264bb9a03a2ef42f58bb8a03b17cc2f68c5c9de309b47784f438302072245ec1cf07823d0a44cc1ad041905de44c81771179226645e85a9113137be6f785e09acb018c1284c238eee36aa3cfc3b70f3d05fe0dc814302fd2ede0ab8d648f9b1f346f34b9b81ba039401148ef9fea1acc1d8877d159d22de1dd901c9143120c3264885910a2284038806b116d221644288ee96d317e42134b638912111c2054b5d88c21082332c29d0cc90d9e22d863686cb0d941b34b53853a0b9a57cc2ad04511d0e2fd874295df2d4c5778af9064a0c5c5b44b5396a62d745db832117292d7618c832717352d4e5a98b5706362d7257ccaef16c60c7c5bc4aef86520c8c18e8c2295c32be457782b1054e2b823bfc0370efd0be634282f8a0df17c41948035044d37d6016906f00e926562ba8994999315f46618023010611aa36ec0930afa16c42078e990a1638cc235816d1986036c6fa42a3854633220b3c13f0a4a1a140b386dd0d351dfe0b3877f081941de19c8c64a0eb11fc2705073802600640895071828a0772054c6ab015141be77a820ea0db179c22480011dc73b8c205506b8ad215bc4eb5069807a)))) (q (q (ReplayFast.packedGroup 6 0x3f462a885530c3d3ee6201840509b2056a7d2c90901fe25ba738ce71047102762bb809c9f27146c8284f7d8af616cc6548dc3215d14f62d9853c9e7b052c0ee44af8016052c2574e598c06396211bc33d046d3c6e2818ed49e0f1bcc682437181e20a0c16e41a986e218640d44ec58d0e1b52274c66b09d13b0600c8ec08f3304343cc4e938b3e16641608fe69d1315bc6e241a9849e094435981a89cdb067481e4e55860a1a32723c6630b6a410a704c3d11a5e1d8464b4ccf8b623912639c57d1ba92f960e4819b04151c9606287250f2238246d24b5d87ae3cf257ccd1f17ca053c7164ae98c4e14043404a9392de0eec4fb47bf8bd61efc2054a8f9aea1afa533c17d1d120d12532c2971cbe0a540ed85a08c6318c4639445d88ba29941ee83e31301299680b897c94c70a5443a829694c333fc1024a5f8b663df252ec3831c8d296e73e8d1f2149049e1f48126881717ac019840a94b302b40894a578bfe0b0c5e184a305861b94660827508e129562f4825d15d1292627b88ce94770a841528a4c946f16d425b4a25824a3a4a50dc5b11aad28362da84b2939b1eb47b28324863f0c7c31b432d82c20cb24e4c24906f126f60cf870f06f52216442832491b310d40dd4885837e2bba1b2c36506f51f562fc85f71a151e0602e8ea086cb0e041b247618eca1db239cc0b709e2047a014c0290fa91cde2908fd0846b08d45478a928db30dfc0e44613840204b4105448d8d8e0d2a18dc5f916b90bb67628a1e858b086c28f851d0c8a17fc2f04235891612320b3c11505d500de2208636806b00d45248235006a29242ce851f0a42296401b832f06220c3c1ac83b0806f296401a8a49006e0b0c2ca8167067a1b320b3c035149200dc52d8a5702ce16741d982c314c60b04512859b0b2a2a6c52e84b9091e27244e685950b362a6c25c83bb1269059e01a8a4906320c6c51d85e714cd00de01a8a49006e059c11b833d14b1059e01a8235149100de01a8a4914ce00dc0b3823584e229620b3c03514921cdc52c4037806a292451d8a5904e2330452e816714c23bfc6928a25065e296c52b81df006d059e51d8035149229641388cc114ba14941628a1b0052155c2a78621089211bc30981ad05da28940218db5046a298c18a832f02ce295a176c51b137a166c2ca80b70db22834259813d05d91b6606589628c27155c2a782c50c4211bc50d8a5d0892166c28d8595110a04cc09e8a2514be12cc2458a0c806b00d4162ca5904f6071609c82ea813700fc8074039838a026a01ac2c514be286c36c8a370236013c0158739088200d477b8038806b00d41628a5904fa184a39cca591f7e00d236cc12b006a333c52c42c5806a296413e8169827a0baa01aca1b006a087c53082c5089605a452f873905910b1653086d9143600d42ac878114be1d84532867314c60b145128fb90da91e0636c8a1b006a047451282c51f491d8653086d9022a286c015825d00721cec3798761146e013c44c80768ec3298436c81151436097401a821f0aae153c2678b650a261d8423784a305911b6650d802b04ba00e439d86f30db200d414e8a590f02297c46c8a6515f201d40278051146e29541348ee695f3286c2208169144a2be424380d1013e28dc635c12f1cd92be6220890b827a145246cca59143600ac12e80390e761bcc3c08a5f11b21ce480c48d98f02297c03a804f00a228dc52a812f04d20baa3c0c44b00ea013c0288a3714aa09a4773867714c91d8601a829d090e12941078a5c8e73146c220844914ba128c7d14039806a0a7457482210be217a418a8a6700722982388c60d1ca9184e50d85570a9e097412b8a6114aa18dc309876108d50c7e2fc846a82d3146c635403594b20b9c1348a5504fa29843888a1b006a17c40158169063e089c39d86f300a20ba408a8075089640ba388c16914b209ec48587111e0e2892388c2ab14b505a612a82e682c70e3417d403594ce1b1c01a8f9314b500e628f851b1e3500d65318a6714b200e419f8a5b147600d457c87390e222964490831514ce0cfc1998a570b3a0ecc0b48a3b027e296c3c0831502c622dc173838311b11e060d68133041905a651d813f14b628940b48c6718f900e653185ed0a3e146c35385f70c02298481b8a5d0072298452c85570a9e242c574827b04d21cec50d846f14aa1e04379844900a2070c4df8cfd00ed40de52c825504ba0e2c0e28a1a863f296428d8315063e0ca452b8a3b20aa0e040be4e558a3e14742fa8e54a06b19043385033825e0baa817c13d14bd40663398a6298d71104224844b14ba31ac52f405784d6015a7dcc1171e2e28da7d2c67914c53e4e156829f14c53d3e2a785a095230a741744a8f891e2a3a246c48d15213d162be809719f522d622388b4981b155c26985a097531e3468f8dac864b0c946068ba8864b40dc1924f1b8bee1a9a78bc12b0402082a77ac02b04423b0e77a80769d671ba432a4e89828e05ea5efc2cd05a62f7a093c1d7075d028e0518127099e4252619c3e9186505a601781689cd300b4836420f8072083a682c0271a0938b62bb8e7c806f17bc01b4b638ad64222206c5eb16c50a8e2f682a2864317cc20642fb86420bea550c0671541389e0938eb29c1b15ac80c4af986462be2703c2c11e2d36d61638ec29b5f02cc7c94d9f862a3e926cbc5b52095) (q (ReplayFast.packedGroup 6 0x272a6f1c17104620d2a687c5b51a1d359670983428c37158c30d8d649b633e2c70f4d5d9ce6158a2b5c1590ad61c6220ec5b518fe10742584661996616fa32dc6610cb5353634f8f1c94bb05c452e4331834e0fac3598cf106620dea6a1c4ed1bc534be2fe846c99ef16b469e8cf716c534360858e9b1a2d33f613e826d19e31acc1f58f108ac3158468c4cbf8c1a3ab43eb456187d215846af43b587d2075c1da4b4196822f3c1668bea8953126c25485a0996b004c0cc8e4a938717544e14ab983362ae41bc475185be1d443b94c77997e0a8a55cce1707d6066c30c8ee704a20814031859d1e29296e07a84f105c20484340823f00ce3e22509c13b0969275e07a8ee09387176c33849b3821640ea3f4c10b0fd125ee2b5815914b52336315868090ff19c432084b48aeb13b42ba487d8cd637ea38cc7191cf918c61ed8db08be308ac79c45b7839a0eec1ea8fdc82a334e42db8b4f02a2279c35583d718f2264c0cd8cb502ee0fdc3b6876f0ee21dcc3af87650e421d6c3c687091a56284c50c89b30be227e40eb83e9182e42440788c7b12d221f44eb83c518520ba42da897b203a049c53e81bb0d121a9c208863090fb025c0d68315070616445e68ab91e120ba41218b9f053a3bd22f8cc791326066c1eb887f10fa05744eb83bb039e36944b488cd19e2270a0aec3bb07ae1aac1788e0918ee17c41a7839b0d861b140c881971c1e0574122828720a533c60e785910456053c6c081e3074202dc3318283059132d65a785b702a2279c63c8cb4943309046bd901a8be30eec0e783d705e231dc697832b18de0d3c1cd8191032e160c36186c50be2091414381eb00621ea22dbcd39169e33c40bb85b702a2264c50c89f91ac203c467e89b30c523e9c6b8866713ae0f147dd83f90d1e1dcc38487cb18f619f44b4864f1ad133f61c08a1913f2358407883e5033e1acc7d38d7106f2199c4eb823f207a1db43a582dd0506300a50cc17707d6385c3338a1907020baa50cc1cf077636f43b787211b4a25a435987730f961db43b2874b07a6067c1bc8cef047e0bbc170839f01e203d42c18a191fba324408c8d4d142533c62db81511a7232d61038992820f041c03245b7969e05440e68cf102ee33f42db84f7196933f668683bb078a27e46b889d699e334e40e683db19e2350c4d94cf19aba25a41ed81cd19fa1dbc3908feb19e135761ed83f707b607343b6877119661e342df81f51c9a2864078854b192234ac5094cfda11633c617189c2976f073c1dd81e8919b0eec0e780c31f9e078c2c1814f119a16444eb4b4f94163adc2db499587d2424247bc3eb1c2e0c0480148eb8c4e1404379caa50d710bde6b581e282a323dc475846702a20bdc37986ab031a08240eb8dab07ae1db41f48b4e8de733f4355818d0b5e27e469a83d11afa2edc3b6876f0ee2053c4eb875f0e421e341a98c691bba406c17789c30d1e3eb44d942f791ee348437989e705ee0832379c6f311ef34e447b46f38de60832440c1cf07763ed2379c8eb0b1208240a88d21034e1acc1f58fff1c2e16bc44089f9039e0eec6de83d30ede3f7439080cb1aba270c4eb83012092286409e84e71881054623388eb12d216dc0a8899513ce0834355838d11ee04541eb86f31f2e0f1c347901d13852656106815105ef08240aac12b1ac1054647585b711ee21fc43e89f9039e0eec4ca89e7031a1aac69a83d11afa1db43b881b102aa05443af87650f1a347c1a983571bba14640da82f70c461894028869b0fa61b5c2e382870d8a0e824cac5b711d623dc4fc83bb19e2264c4b486b31c2e0fac3338995041a069c2da850b1a8e0f4c3b6874b0eca31cc14289c30cc6038c25b859f1b7304ac102499591d616dc4fc83bb11ee119c509904b02ee0fe44ca806d0ee2152c6dc504b8b6e23ac47b89f9077633c44c983eb1c2e25a48258a19200e270c828cebb07a60a145f9504b8b6e284c31388eb13f20eec86048eb9416348447550498216400e337866d040a19647cd8d8a9ed71d7c81746f38d5606342bb8dab07ae1db43b88a8f1f2e1d7c68f86290c4e0d5c1a98e2d036a090c17d815500ea1bcc3ac45899a72279a261c5b90d56189c2768d2b085a1f6426187130b1138f67b58ace9a87400c7de479188fe19323a4c57d0126350a3a2c0cb0782194c14282b50e8a1d243b287911c7a25b2079c3e301e5410e2ec85dd0ce1404e2cf83ae892b032c24a4c69839e404a553c627085a31a22dbc9691a7216da466c3d1076e0bc482183f08b6f256c4669049154e16dc4834aa7954e412678d8176919b23348248723120d41261068aa79daa33542778aa712c5410e3b0839e9f9f073c7e74c7387360b6c177823f06f525b61ee88bc8b6f0f6c2b78fed0ee216dc3c6854b19aa3b5435f896309de18840498c7312d941061f586b30efa066c10284730b3a022c0b88e2b1e29378e07f8de2a07b0f141fc50378d1e40726d3c0db1b4d40be1a982ef024d308e61187e4a0330f5c1a94e538ab6357a553cd2912d9285e0498c7292d325a469c8a168e4706b40c1436f86de1c8c5d882b115d91c8e15682af16250dbe5948bc10556314a12cc259154d0db61b6836f0e1d15d62ba80710e4525ee02f85570b4230344bd43219ca60c82076ce8d08f203b280bc241069d3f9e28d8e95202903b6003801101d9) (ReplayFast.packedGroup 6 0x16d433180c11a5a279c80e85690b5a1a3c5db8c891f76149c05b814f133e101c2c88e468183276c0e783bb114e36f43b787211b4a278c651877107a621244e28d790b1215ec17580c113c2140436040c18dee15ec74c8d11012e103c19640b983d602e469681510ad21aac0cd83d707ee42143b687710d1e1d7c3c686bf0c420574060901d0776286469589a313e608ac1c18faf0afa025c7128b010b9a3a120aec7710f1a1dbc3908d2d02a216b44dc82e7191234ac0a790a081831aac69681510ad20f5c1fb87710f1a1afc310876f0e421db43af90850d1e1dd42d6901d018232240a78faf05d503061eb86ab115627d450c8d2b09f6268c4f987250afa025c2038e24817307ac6fd83f90ee21e343b7875b0e421db43b2875f018202e44dc8839107605744da40c185ea229205ccdfb07f21db43af86ab07ae090c3b8878d0ede1c84389876508ce210c42089cb039e34ac6d289d113a613046b18a8f0d1e17943118d1102a216b406086911fba322405c81530f52163636282890741130629f906b1cc63232233c3d707f21dc43c6876f0e421db43af86ab10de05442bd85b31bd2214c50c8d2b1c32268c4f989f5012e3a64688840f1c66198c196c14f02da1a3c0f18fc3016e18846678f9c85eb22ac3fa87f702b9071e0f58207038e0f140eb81eb03360cb44db884d109227141f48995182e049c601828f1e5e03c405682eb08ce34642a986a90d62297417a8f9b00461f6480e810f0e26278c6a489e488cf0e0c453866708ce40746f189e316ca03a427d8b0888cf1a3c19c88eb0b22278217ac383045634b44f385690d7e0bd43108c271ecd0cb60e381d703d60fa44ca8c17024e300c07882ef05d60954196838305061aac1e283d707ee1d445e6876d0ede1dc417482b905760adc10882450ebe328c3c68b07186e2e7c69683531c1e07840ef83510bda18f40a885430a521ccc34883fb0b8d0cb635583c5136a22941eb8dab16ba1dcc2a18709210a31ec347901d13a50bd634783390d6e16447f041c783ae07ac1fc876d0ede1dc43b9871319461e3438481c7136e229c4ca80f118f6278c17a8255065a279c2b485ad1af2271480e838304561a3c5ce85270d72189c107432d8a3616c42d08d5708ea279433584f109890bd64cf90371f75071e1fc87730e121dc43c6876d0ebe07ac17583d7132a03c41f486ab1852071c1c181bf05ea26d44528d2b18f627444e98e9920d640dc6e242f58d561cc40a885b31a26049c34782ef1c1e0d4a0f5c209100607ac1e387ff214634e447183eb20a2385a16dcebb17e50ad634c832c83d7200c85283c7041a34e440087fd11be238c35583d1039e0a14791876d0ede1dc43a5875f0eca1c4c39087470eb61e3450c896d0736057469585830b1a1b1436182f511ba23c412181eb11ea0acc0858c9111e50ace06582b483d71aac69588f10ffa200433582db05be091407c81eb0a7e119c26086a51a22139c47941eb8d560f1c83e86bf0c4a1ea43dc80c70e7a07ac83782b28487090c84842b58ca60ad2401c7ff1a72236a3ffcd39041242cc70b83eb034e42c447183bb10061ffc1e9820d19760c0482482e3197e235c3148c42997742c447190b307d60f4c70b86b3041a0b8c0d3838b214e235c1ba8c850c520c4465d8c34a16734e485888e311be34d43b8878d0eda1d7c1e88a1911ae0b8c10650b18412428e85290a31ac1429669c83e9024e0bbc46f86ab1b560f5c3b6875f06a606146af90a38256083284ac4070a7942460cb835680e701cc6ff508b8b5a16bc4b44cf98b5a33e2844c75f0f1a2862842c6ab1f2d36fe6df901a9bff15a43138dff089d41f66df8dc494b719ac52d4e0988fa38ba553c4f1154d1d463a883f69aeb06345ae4cf982b233e26b1c6ab0d7533e667c854b1ac51aee6ba86ba9ad70f140f38d6b192d37a61e283d11c1231d40a78de91c1d41b66a883b085ef0f1417b505b87e61e246364e9d9f723a72829c12f16c929560158a548817123c2054b638b5a2d8a206c02d08191bde2bd86f6888715dc2214c218d4a4212477c3e711dd2e060338b8097932f2459e82d918413f360528fcc8db3067c36c444f8c4e15cc2274e638cd613c4731504b9ca2346281dcd571e39402e6db90a49fdf18a480583f88c671f543194e19818a13ec2d783f90ede1dd439087251c32078a0ecc16d03b10bde06582f71fdd408635a9020a00716bc0658fdc9e3317843508419212d1d8683e876111792ae628d857b1e2a3c64359819f1c2e0fac30b8fff157216cc8018f110ce2135c21d8c8508e633140b98d12a007067c1b2c36506e92ae6359819f07d63ffc28d857b1e2a3c640ba837f03922ae404b87bd20813fee28d857b1e2a1acc0cf8dcd087640027f5c6591ab53f1e1dd81571c113ed60eb851b0b661a9436685a118060aec72f4fad82163de26e1c1051ef119860e68cf507e62794330876c8def05cc37b465b8b62416c32d8dc29f172b3c3234f898cd63f1a79cc9d102ae23c278ed073190938261e88e091ff6325a788cced0c8d35fe02f84d714b115062a585411afd360e3a582e09af7360c6bd4f09809611b2272c9f709ca27ca77ac4e713ed3b8626d815a9acb35941a24e7da1463e82739c0911f4139362ce82049bef122c6fb4e4b8c360dda709c3c5078e26d26fdc3bb078a))) (q (ReplayFast.packedGroup 6 0x260c4bc89771ae20b8c17f400185ea01cc05f82b507de09540f581f302a20c240e683db031e053c7cf82f90602067c35983810122031c7158f29039a063c3d085ad03d6024405c83f519e634747ee876f0ee203ec07b85490a9602dc390878d1b6600042da909907c900060af815304aa0cb4435886d141e1b8c36b8fd90e761bbc4df8221000208ac54f432d8ad2189c6ff8d8d1a0a21cc43887de85f307341ed818f02be054c3d085ad108621044e589d11b7a16dc6798d1d0ee2027c07d85490a961e346d986db1bfe1bc4682418f8b5a38e2063c7a107b616b42b482e3039a0d347e583f519e634747ee89f710f221dc50889c10eda03ec07b818f018e189c14287650dbe0cb41cd86e105f10c260f981510f4216b42b4819f0d660e047948091039a0e646b883e719de3f2c1ed830913aa0fd468e8fdd0ede1dc42a480b70e4236cc0f3814f1f3e38ac4e883e50c4e36344e941f3833e1acc1c08f29039a42ec2bd8d2d1ce6053c0b9835107b607cc4e58fcb1a8e27543b7872103ce36042d7876113a6401c4da41f3833e1acc1c08f29217615ec739817306a20f6c0b6814f039a325c679876d0ede1dc40788cb30eca1c843c681f303ce36042a585af06da3d2c1ba8d2b141d0dd62838e9d0da630a21b6c3db0a363ca40e6842f190e0bbc1ba837706da38147e58a14885f03fc4fb43ef839a07ac0cf842f02a215a42d687a108ce0dfc1ed83ef0ede1c840f3814f0ff218dc5e88c2c88cf266c1ed8dba885f073469685b308ce266c0e8842f1395119e2d986b3039a067c21783db192e1db43b88cb30f1a07cc2a1854b0b7e119c7a58dbb1a5626ba233c9f703a226c2217c19f0a361acc2bd861b07ce0de40df8f911a250ad605c820a817f01cc17a80b9017e2272086c66b1f1210b427687c50eca1c4c75388bc817f02e40f5810d0702067c15a8979187e260c1e981cf1a5a264c2d6856906020244419882f106220b46de8fdd0ede1dc43b980b70e4236cc3e581e7029e054c0af8f9f1c5626343138f8913220f944c78d8d017e37b464f8609085e19a434a43e58b6a141c6e9904d1bc90ad605c810d03d60e04359819f07ca264c15a8d7905de1e9c1ba877721010f9605c810d03d60e043598833105e067c28d857b1ce6053c0b983f90eda1dbc3b287211b020d444c183d31e26321c45e85af05de25dc4c78377200e381438743518af6146c78a85b307021acc1f38fa71ff61df430b81939f1619c2086c0b903d6067c4ba810d1a5a0dfc61f8993130616b41e9862907e61dbc3908c2d0c6e40243fc410d817225d435981eb12f218a46a289930326260c0f580b912ea25e43148d45132615ec2d983d31ff21a3c689814f07de1dbc390876d0eca073c0cf851b1b020e7c177810d1c95064e0cf857b0d66146c30d83e706f204362d9857b1f761a3c0df8d1280e70bd408681eb06a20f946968467070609541ed81cd19ea211c42589e70b5a18c468e83f519e6079c0c285490a96063c0c9877101ee053c0af878d1b661fe436b89e10dde01ca233c1cd19ea0f6c4cf89e707e315a46dd435183d60d441f2809119ea0f6c0e689c50f423ef40a886610a8615ec39486210c4e37544f043e599ea229a1a8c3db039a33d4802410d85ea02e444e80b912fe1aac0f583d7021a0d441c18d2d132615a461483f10ee21b4c3c68c311a561afc335898d0c42285c4c84351817207ac0868d2d132615a44bf83d71b7e25d2086c0b912fe04341eb86ab07e21dc43c6876f0f0602e44bc8731132620cc41783511a562634702898f0b5e02e40f582e304fa25dc50b86532006032c4c8858f1efd0d461f887710f1a02e44bc8731132616cc0f58833105e34ac4c68e051c660b8c4c785b30a3625dc80a80cb1609043605c897f12ea0f5c086432d8eda1dc4659878d0dce07ca17fc97f12ea0f5c6d5876d21121dc217ac0b905d3045410542e582d60bfc6cc42e1850a276a05cc1eb040e02e216ec37302a104366df8d3f048235ea060c29d05c902e65488d3903d602e4060820707d607ac0cd86b31ffe385c16e837f060233c430c82e1077631f442b88ab0cb20bac3be822b021a32ac54982c9154e28944f9857d20810b860f582dd157205442d682f505d20fac0f5837f05d6385c67883150cce08ac12a81cf047e36f41e9876d17563f743a5826b06a20b8455f8f070e750bd670b82dd06fe33c430c8301157205442d6866707d6066c3598fff1372215c455865905d608ac3be810d195627dc17a82c901ea13c43818705016e1c4c3908e9103d1043670b837f19e218641f58d6705fe066c3598fff11ee19b40868f9b1bc6008a17accab13ee0b2407a873885bb2ae40a885ad1c2e199c1f58dfb05d60e046788cef047e0bbc15a88a5139636f40e783d30eda1dcc7ee874b0e121f2c06282e113a603d408c85b513aa35dc7f28680856b16b42b482b4838f1f5431a415d80123822060cd610d6630cc7d386670d66081c0eb83e5208a34046b080f1024e300c184830705060a341478d7f05d60e04678877d047e09246ed84cf09aa05741e280c082bb229442282dd004617843a9841d0e1631ec4e940c1870229c46158f8f04c609ac78a85a1160a2adc0e086c9023a1eb445240b983d6081c0e381eb033602e44ed89b7114e0eec0e78dbd0ede1c846518da513c6) (q (ReplayFast.packedGroup 6 0x1ad44e44005818e057c04380f718fa00041fc876f0ee21c846518d1f01f6385c333810d07a6214442a815302a205640c78d3d16c6331c0f181af090e061c0c5802d038602f4002415381ee385c333808718fa0fe43b987cb0d4a356c32786410cfa14d431389f2821b03ec1f5808701ee31f40a940fb810e03dc63e800102be0fe43b787210eda1d9407d82e1109221344ed81a907a6370463485831b020e6c0a889e3176e3f3c0a782ef0d4a2b2468a80b7114e37644f0855107ca189c08689e481f7021c07b8c7d0002057c1fc87710f1a1db43b2875f062a15dc355818d07ae3aac2b587191b8a36a41a985e50d0a1a6c3e9871f05f6073c0d4858d0b0e162c07d83fd0a99057e04380f718fa0c5400089b9107220ec0e783d307e61db43b787710ebe1d94390878d1b82163407d89b707d6021c0a9c2e706fa30a207dc3d3000215dc355818d1b8a36a41a983570bca1a141228fda81ef03dc1e3822507d2021c1fc876f0e8e03ec1eb8c030506397c15989e315aa156c2ac8f8681f703dc1e3822507d200046a68fb5024e30a47ae815102b22dca07bc225010e00044db83d707ee0f5c0c686ab01ed031e69c815f01f6021c0a980c712f226d44e583eb1c2e3af41e982da818f021c000815703ce073c1e98c811ad6031c3b6876f0ee2160c34986970eca1c8468f8e750ec20e841d1839f03c63aa40d7883b05120a1c179802703161c320f3c00102ae021c2bb89b907f2368c17b87710a9627d43c686bb20f634ac34781511a2227ca0d4c3d30ec103ee0a981a90b660fe43b687711a3e03ec68f878d02a600040d6838714e629bc4e289cb1afa110c6db85791e7103ee00085771b1203ec4ed415f82a6021c000857702be079c4bc897702ae36841fc854b0ee21aec83d82f70f1a1a3c0a8898f1a5634444c641e78d66021c6198d6082bf054c000815f12fe25e469f83d7036106a6000815119f21a644bd89c482bf0fa40eb8c1702a6000409383f905de1db43af815f0d56063480c415f82a600041fc876f0eb61dc40d68387138a055c8438fef1cea0cac033899f0c42087c14041539c26021e00081ad010e0822063c001078a055c06340879a72021c70b8667034e0fac3598fff03d6054c1808225000215dc0af815119f21a3c80e818f0776215c4fa904913ee139c23b81a91b1636e20d4c22510ae199c0d383eb0d663ffc180864f0cb2164c30c862919e20df44d1418f800205641fc876f0ee61c8465187cb1b82078c5b18df713e9057e0438e170cce069c1f586b31ffe07ac0a98301044a1a9480e818f0776215c4fa815f20923fac3e286170e2632e4272418f834e0fac28d85b30d4a40745308d5b0c9e199c3598fff060208941fc876d0ee61d2c3b287cb02be19f431481fb0cce069c7ff830107a631cc6148b4306fa0b3441b8bd30c323faa0afcd5b0c9e1a9480e866710ae27d433f90491de9054e69c8087000207ac0aa815302a233e434c8fb31395054e000808703d605546fd815307f21dc43c68d1f05c6146c35981a7035a0e2c4cd8cf11b5a186c2bc89d082a700040ab85b3035a021c0f58e1702aa37ec1f586b30aee368c81e85490a961db43b787710d761c4c390878d1cea1a3c0a981cb03a6079c75285af0af20b8c1c589ab0352401c84941538b66146c33381a71ffe081473285a101e2042c8538cff08ea38142648d2b1421031e1f9854120b5021e00085770b82000404383bb035a031c1e983f30ede1c846e081510b6603ec4e286a5203a278c2d788811912229c0a78d1b05c60e2207dc00107760f4c1f987711a3e1e343b787210eda1d944258847039e055c7548e11035e39d40f18d81030e062c34b8693004e0e8414382890e19031e04383bb000215dc3558fc7031a35f438b8d3507a2416c0a781510eda1dc434785b30ebe1e3468f8d1306ae36a40da857904b603ec4cd89d100da0b8c45240bf98ce0542043cd39017e00040a9884d1092276c0c7897f07d2300c093828d0606057c0a8815919f21a3c80e89e30f0a2784063859703d6345c4f28087030a04ac6af408789ce19ac00081590f0a27840c7897f1092213469e8cf70e2a1c6c20387130f9635243408ff701e218844cf8d5f010e3a3a0f5c8990001031e0638c0282bf353428d86a50b66356c7f5901d0cbe1ac40af418f9fe600020a9c00107ae054c6d58db10ee205443c685b31cee402c2bc89f282a700040a9897b02a1057e8258f9482a716cc1eb80011f6a31e41fb877120161e342bc8e77131903ee2bb81ad031a34fc1eb876d0ee2416c38c875f15f21a3c0a783530be20e2205fc0bf1a720f140008dfb138a1aac0c683d718f20fdc4bc80f79ed61db205fcd39000206b41c380bf138a276c0ab8b6b02fa08242d983e903ae300c61080c785761b3205fc0010d56063467a8d3f07ae1db40d8875f139640bc4bc40b988821452000cd39000101ce2bd8e7c800300041dd82f503d602e403980bf1ae222ac1718c7c817f0f1c1e288a505c626d2039c2f500e6073405f800101720f1c1718c79136d02fe1ec88a6817301cc0e68001077607ac05c80bf1a5a35c41ed89a307e227e205fc1cd078a0f6c23385431a9502e603981cd00020f140f580b91a5a0f6c0e681510ad236ec63c899e81732714054899a80e700041e383c507760bd405c81eb113a) (ReplayFast.packedGroup 6 0x174e2d98f7a86bf071c69685b307021ca404081bf0a721a7432c86b50591071e69685b307021ca4040819f0af60d7c0e382c88493219469c8816838f08642d986b31ffe071c36982eb026204dc2e9874104921e4a1afc1bf06bd0d8e41f800110150d7e3638538857720f404085b306be086c15d828f0d9a1a8485d85e086bf067c2bd835f1e6a0d8a2ebcc0517ba0b345a543638bae20f404086590b6634b41c087290dee0b221afc36306be0eb237bc3810d6b04cc17545d787ce3fd22e9c8350002202221ec21b1aa10206040851b0af6067c6eb42498cee19d45e08be104ae2b4a040c081087a0baa040c43d033e175c69685d5070200b435a824906ee174c040841f00e640047b245d78702092467845d38af63e847b28f171ac2082a21ec6b50bae175420f819f0af634b421e82e3070209240168e7306ee3d946ef88ee887b34b42d987290bb2175c2bd851b083e174c29c8de702661b1c78a843d027a1d2451b802303b20b9c7b082c8877b0f241de83c31291174e0b68d2d0b661ca435a85c9083e067c2bd851b05ce1d4437b80e30ac61b3430b8533199e174a37bc41f0b921d4469685b30e521ad42ec85d7033e15ec28d86f70ac60b2421e80d88ea316cc3638663084a425a3a4c0db08fa28da3a3c973000223e239fc913076e244239cc3bf13411bde2bd851b033e40846d786b50bb2175c6eb85630b42379c21e80b11aa5107e20f819f0a3615ec35a85630c2e16cc74a8eb102e614e439c80090d8e174e2e982c91f4e0a6a20fc7470a3615ec0cf8009001a003c37b85b31d2a3ac40b9841f0a721a7439c873f000e178432c85a1059219243a484dd02563b2a3a4c5b30af638cc003851b087e3c523a3c5b31c661bdc48547419702409c4cb8aa28e7f1cfc2f086590c960b2235dc56f0d751ce62d9819f0e720e04173473f8ba64084242473b8e762b5c1588b328e770ab41558adc8e7315ec0b98fa888a301c422847339b86056c2848fb88b9f14242e74731912a34e445d47298af62a6c7588f51212d1c962bb8d6c8e3f0c9468387ac810b02147ab408b8a3642ec2bd80231e2a022c0b98e2a8e370d2c0a383448e3333c47d38ee71ac11c563c687148e2f185c65c47159a462862373c01d0022002400c86e68e1b13bc28188968df72eac18e8c188dcf3fd47aa42bf89620afc25946e199221d222b3c1710acd161e2c38cf08dbf13dc27788610dba280a36dc6ab1a550fbe28183ee8d830e0c1f586b305ca3d4a34dc59f09b91a5610e821706890b7e33982de8d27321418846918a36286a33fcf1d215505060a087a88cd316d43f485571aad19861a48e79068d159e117834a837b15ec0de40cf822e033a076c5671b19033601380cc81cf03b4073441f8d42107a32dcd2d1ef9063e256818e8c6b174c32d441d8b921072257c019095d18c61a68d9e8c4b148465a462385522082304c7371e2117c652b8e288bdb0b0c74945c7891e1efa2a6c3b71a050a562da8cbd0f560a522a5c0ff0a950a5614a82931e0202c425c85cb00123e4c213453d8afa153220fc41f0a7906d607a8fe280533aa40da8c6700511706414800110d116fe4ef8001128d16de4c58001121116962cc8d548b2716142c18f808b1f04f417f82048b17087410d83b5109d162610d8e6f08e5097e3a087e480df1694316806f0fc21cfc12f45879f3e39b412886191c2d15d635587308ad71724743454d86fe067c0b8808d039106f60de87cc8a97350c70a8e5c8a832174000881e8a6b2624000890689cb000448044d59152000444744c9930a000448144c1915a000444944678c561e1c2ba44438b963a5a217c5011b950ff633584c287eb1aac6e743f385a62e2a1f8c44b1dee29521f7c4f7115d0f1e2fa8e230c1a40b481a42db85b60f1a15ec645057a17fc73843e596720a8459743c5878a2a521ddc3bb104d0f1e6268ac30892311a1e2caad05422a7a1ddc00110c90e8e20184051dc10e863228a648737000450443998ab607221bac035147628aa1b6cbb116260a845fc435197562fcc1508b0c84cf099c3a142219b2a012c19e85e704410cb62528c4a81cf001c0734297853a0a5a184cbf71d9e2c4202ac0550f850916028824486072a6c3528e2885ff166471b42fb8336081217cc5131e9a145217bcaad158e0aa454a42f597aa2fdc1678c5085e7423c66c42e1859a2fea02ec05d14490b6e1708c4908962b0215ac2db05690b86222844715890b6e16d8b3505962ce216dc2d505a22f1a15acb4317a60b345f942b3968e2b6c1578b2e851b313c5d782af16210a2660e8baf063a2dd2143c1a10409035e3db837681a7010c02584b88007034c00180d6848b009c03a42219da242e41c541f3950a29fc2928a4083db110421241eb856e192473840d581420aa406a41e78c92079615c8e66819f009c04f90631c42033a0e1c02b0df629520d7c5ff05862f0a0d4c2b71c01063e2fe8e1c819b027c08b80cc8317277c12089a8830f133c655415f940a282c2048a0082a7054c4a483dd127d054e1e983d7127904060f28100821b220c472806f11a503ee7b085a081ef05e482f8f5a818f2c145ce82a117cd02f634c8b78810f051c0f6406d976a2c5c1508bfc80d7146c7e64005800a227c03888ac800b01b403589a4800300047f98001035a082469c8004805b))))) (q (q (q (ReplayFast.packedGroup 6 0x102404542c7858e022a161c2c3011508b6116808a846308c4045423d853a08f2160c2c101150396072808a856f0adc04542b98572022a147c28f01151aee14e8c7c85230a4404540dd81ba022a115c22b011508e614e823885270a741494299853a0a6232fc65f011508ce119808a85c70b8c04540df81be022a331c663011519660828e9c81c7038c04542e78ad20b9a326c95305e2251a31ac8a31a72221a319c22b06fa0d0a113cef7044d10f632482ba86f312141bc400f801e10f2312c00f0d8118260078b9a8bc3003c75a4589801e1622179c00f05e5035e00780d68bbf003c8474287801e0a1a2e8c00f20d9173e0078dee8b83003c31a4585801e3faa20ec00f0839160e0078e3c8a77003c6d34105801e041228ec00f1f35068600781a089af003c66444d3801e365a268c00f1a4d13360078d308997003c702407d801e01f206cc00f01b1121600787b68907003c76d4481801e2b3a239c00f1cad11960078e5082df003c0b7443f801e350220fc00f08e510660078c7e8813003c32c42bb801e1782011c00f00450a3614682bb055a0ac45754405897204dc25844038262284a0bcc17902fa012485741b98abe15546e84147862a1eb41928147037205e2200ccb7059106e60dc87ac87c3261c000890487b3243c7e988f887ab27f450084ed14110ed66428d611dbd0e8e8238b7111650e7e30c903486c72e441558b0285772ef41558b248397293c2d041958aa6157423784a308e100ee01d901e80f3092403c838d039600041dd8363057620141ea8f3b032a017c3fd42bb876e00040ad82bb101d01e60e583bb0002086c00f800d0036087400a8813076a20147e9807900be060a0e5c5df042e007c00685d1043a1a9c1b1818115dd06560008363100a203c40981950f3d056e3598219043a0fac0d3837a826b407404541238b923ab203dccd70d9900a64e78001127500861558b8c803b0634014400f803a008409a800e8043003c2d98021100e21ec40a881908021474201857b1a5a425c0cd880d0d1e158c1db86a90d761702010c15b080201ec00081cb0042216c0918d0f10be16bc27985c30b81072e1cf87b10b8101ee007881900f604d629d881d19aa170203dc405001e3e4c0e590bb07b22042010c00f0b9e056a007c00f003b34e42e040179a7201ea007c8290042005c007801d00f7319c03d4123826a048c1d1439f8fe200043f9435993de27a420489ea85930b24570808a85cf0edc34c907c857715bc0e3c3d11a660bc43b68765038e34da10ac3d107ed02be1088215069d022e04580011241022e4958ed5015e24847e98183123e017c04540af91f602bc27784f709fa249c4928d291245071e2c28583073d022e633808a815f222478d892a81172484000892880e7194c0ec405f8d66067c02f8f290702086c0e382e680bf020469685b30a3615ec78a86b3033e017c7a5807307ce0fac369808b015e41c429c85371f3e3a64363846517c61154394861b16aa082c0c98741121a1cfc0008738815f022c03986d307d61acc0cf805f1e9642ec04080b1057634440578193041502be03983eb0416146c2bd8f1500be16cc85d8081011602c403986d301563cc415d909708aa1acc0cf853907ce34b40df80af1bb2392c1bb82e304c62e3c4e6892100022472057c36907c1022e03986d307d60f9c359819f00be3d2c6b7857b2176020420f85b30a363c547c98f610116330c23e80af09060aec2f090970d1a11541ac83690416064c1f0cb3717be2faa0c9c19307370764273835f873625ba0ecca05000225aa0c9c4ef0dbe13dc0a6c00112cd022e04085b3033e15ec0b6814d0a6e0d645f181c880e71acc02f8fab033e3d2c85d8081083e16cc28d905d03261acc02f819f1e9641740408d2d0b6619c430483e080bf15ec85d8081083e34b42d9851b1e2a067c319805f0876400404580730da6132c26885a107c20d7c0a581d886bf146c2d985a11a5a05b48388f31016233147b290970b9a0d7c3f543e19a5a0d96359819f0af6146c1b2435f9a5a16cc25b84190ea2196c1af800107c210fc24084fd1296132449183d506a11206000890912560f6c1a8443f971e3134313892287c331f466a800112960edc499435f92422e3c1af8351077a24c445b89c686bf044427e89e907c22612088c9f107c2262a039c05f033e42ec28d857b1e2a107c040843b011604442d9807302da008c74e84810b4202c415d90972136107c28d857b1e2a017c21d90bb010201cc0b680230b6612042d080b10d9a0aee350869d0d8e22842f0407380be067c85d851b0af63c5420f843b011604442d980731bce40e428382ea8223107c28d857b1e2a10ec80080810b6642ec26b84cd09a6303476d80ab022214e452f8de70d3a1b1c80385e105261932045ce1707d61ef4239405f810234b428d857b1e2a1acc0cf8625087e1c3c02f808b1ac20fac67889bd037e0766662853881170764045838105760b9a0ecc51b0af63c54040843f00221acc31290bb0b6607747c98f6103b2121478c851b0af63c54040843f00221acc31281dd1f263d842d981d9090a1a7484b87550d990766359857b0a3602040cf870f0c4a42ec69685db06220ddc1c0835f05cd022e359819f1e5216cc2bd851b03b20f9c1bc88750c36091c04546b58b661a843ea84190c0d) (q (ReplayFast.packedGroup 6 0x146c2ab854f0be229ea13cc5950c9e1b320e2c279058e071419d844105820adc161862300691ede514840b14e90b1e13c81c5066a0d0419d85570a9e1edc23781af04f2071419d82c7105a20c61588a708f6f17ec3db482d84f2071419d8a7a858f09e40e282c7067628a2163c2c70aae153c703882c89630a9c1528a32838b09e4258833d0ab60714652854f0aae11ac417c13d0419071625886030f7e09e411581c48c4728a453a8a7b081717ac2478623081520b6237813101d512c62a78557096206bc414c5950d991d5e30186a68ea3291c51a81df150909e62ab854f04f212c6237846b04ea05a213cc2730aae153c13c846902760baa163c4b1058e142c2cd85570b2a153c3a884b90eae06bc237475784ea03023a8c4b10eae09d43a84757858e12c428585570a9e11bc13980c08963166c2ca82c10cc612e2163c59b0aae16542a784b1096611ac2348757058d207628d903e85270a4c152881c853f0a7c511436390522e24155836290530d441528362904f209c15082a516ad209e5af82ab16a1208627b850311290d8e1a88afb053e2b9a036c36300d91f7e0a58145068d120e24080ab09061f7c0ee436386c60a9414f8af08c3b187426e44a18d961eec2508664903301fc2bf8054820b0124082429385262c12386c6790cee2062278c8210e1a13c44b748218e1a226a401c55b0aae1484401481f8aa215540324815964a0a9460343e587ca205239dc5ff008e08e21b6c36d15fe0ac4605436d854e0a94594402186da0084152873a903b2e1457b82ab17cd20665958c5705562f1240bca8314660aac529481595b22b5c14f8ada8e770a7c57643a98f3e0ea4077429395ee0a7c57140ef8f3e03bc14945e5902624c2010c02115fd0ace39d82b2803b063400083f7210a1db43b8875f0f1a347c1a986bf0bca0072409c0011276000440988fd1fa624b40c1805f18ce24e2409c0011026230449d85710b8a13dc28184fd09de24d440a888a902700044098207111520564998d29126d204e0008f1b12750a1614282e29023259467089708e3f0c5438f480f9f1a3dda406c0931fbd1ad632e86b4883b173420e43d984360f622b3c3830acd1a5634a80788bbb087434482ba8b8317742e0446789da119a257c521095d1ede34a87b6883b003420e480b82a22542401c0650045043619a8786800b001408642fd87160bf41c447df82960d1a3d0c66309691cfe69c8912825309fc09482ea887b12041d943998a9e0e621ecc60d0879071e1db81c681170bf404543bd80020f6448d4231877a08c41e083b9126119064ef8d39127d18ce4598d3911211746544856281373a147d1809b1949070e00081c2894f13cc5004499894e12621bdc6b306f5163e0df820887970fbc1e583a287df13dc27d88b287970f2c283902907dd0f2e50290290a0d053627b84ef029a0f2a283c507141213c445945078a0613bc45843cd87aa000440443cb89ee13bc50143b5800224f2132c16d004508c64978001138d06961e68001079506864f8800112a504b6095880b138608c436981a1076a163c60186cf025a34e410b8c8506220694103850704ca0dec1c345079806386c0a98c2917d2303c1de8393125d06960d2819b034e14ec1c381531d910ed639f87410a0e049a0d0c6d30462068439f85b5076906863698217020604e42c7822f0342190440586710c2e1864083812b1909068610b86d30b1e08bc08181a118061b3c118812d1a7204ac20f8f8d02a604cc600458f96a608c2083c1a1020e008a118c0e3056e0b0c2e882310da6085c08181a10256163a081c1031005174617182c301c62a6c09e84b48a0f35846af8c850abe0c3c3f489c283ff0f5c1ee89f0825b141c4e185b50d9e1b4c09687a1025616d44e18217076a0ad430c86710832172c0ff43b58c921d0472987de83ff0ad430c867108f6034c1318238825b16d410b8663026a04b409581ff10060ed4102859f0c650ed630182170aaa06841188eb10d4d07fe6458f61002200240ea85a10ab6107a096c60301c6085c0eb81270ba20cdc6588617076a146c0ff812d0ac614b425a47a18d76300c3d08d5f0c92156c3ef46bb8d7640944ae463381c604f425b45078a0e042c23c87e91d1a157c36982050b3218ca405c4790a0e3a342da86690c6707543194809901225bc2768964901313f42778960900f11ec76e48058b6a3d0411c480381b6075482746339b360a7610b80230a76012c2594237853a08da045c6330115100614e84008ba7174c045400f801e022a304c60901151b9e373808a8cc319840454295853a0a521e3c29d078d0e8614e83a090030a74684465b853a196a3ffc29d1fcd17462e8808a8b0b161404547fd9bc6022a3fdcf0d011506de14e81b68fef0a7480a40e7853a039a3fac29d1cb117b62f6808a8fe70a7453247f1a00e022a3f5ce47011512be14e84ae8fbf0a7453147d59ece022a176c29d05d91f4e14e8ce48f9b0a7467147c3853a388a3dfc29d17851ee614e8ca88f6f0a7455547ab853a34923d0c29d18651e7e14e8e5e8f270a747184787853a3da23c2c29d0f551dd614e8aa88ec30a747b140d981b2022a3abc29d1df11d4614e8efe8e830a7475d473f853a380239cc29d196d1c3e14e8eb88def0a7472d461d853a187236fc29d19811b063ab808a8813) (ReplayFast.packedGroup 6 0x1bc43bd8e41100901860f5802f16ee011c1088238805f08dc1318743005e04ec7778b54805f08dc13184bb0e86314c5fd8133162a00bc09f812b168e027c08a8ac7027a2d4c62782d30896315c8318eed0de2018403186f90ef6034472084870f22312a11bcbd9046e07ae17181ea846f2d4c108c271185d07ae0958b4716a60adc170413f827e058e09c8ac6827f09540958b4702662c5404f804f004e096c62985fb0f9a2fec15b84bb03d61b7c3d5823917b2315c6258009008e084430583fb16ee30bc11b832f18b2307c2f7813f0d0a1ea4371863b0eb2058c14c47cd84b6314c0958b4704aa1d0c1668bd884b709540958b4704b630bc5ec84bb0f9a2fea402c13d189d1fd616c8bd88f9b0b4c16682d118ae2f6484e8c448f7f17dc2ee47b78002257a3c8c6fd1c521cfc65c478785a62fea1a0c2d918ad0a261a082888a97262c5008a090a9627c2156c817055a0ac4511432986522c623bfc04916d11de60df820c880b11ec2024701827a3a7a1f8c66d0f21096655e83f104b22a721f8c25d0e010dde0588376805700ac1f8475780d20b0a3a8c2c304e22d4a39fc55313750ca6572832915bd181e31b86068a6b319c4ae430982a20d6429a89711fa6256a153c309102a0ac41538afc8c7b18f4604473b9d96107a350c69d0d420aea387c34900f11bfe36583a0866b0cd48064693893a128c3aa8f93038a38ba33dcc8b0da90aa655782a9152d18fe5928b230ce62c9a2f8c6d31de62f6a292c3d3034105860b08150896704b482e44a789ee129a258cf1b0962335426044b19e3615f42588001111a15bc0e38c6709aa05dc1f481d70b6642bc61090688963319c0bb840f1d6e1cc21a8c4c90982257c40481d70cd109964628d3911d9062e0f9818b1a720d420b9c17304c90dde676829a81bf0fac1bb404d81be0132244c43f0da9102e28990a90a290e664aa895b2046255a1bdcd610d250dde0d3837a86c70fac104435982a225121a8c241127d0d061a08b6706462e621a0c319062e2d6a19ec4f10002141a19dc0b1195d0206350869d01020aea18ec9a90002246a176ce0d1936420a163c36306a10b160158ec31dc90af65448a8d0ce62a2a149cb1f163619cc58e403d807a3c2213cc0810d4d09de1bf8344818f0a4c063423580862012109c6df096907ce39f89a882cb045454840cb812e3ff205ac0b5019628f41918a4a81970c6418b8a38816b29ac526831d148100762b783d700390096012813315220b02019c26305d5009601280330a36166c2ca81c50dca12e44b4890b046a28b45198489145d009601282c3016a01a453c40b5804a06bc50e851b038a1b9453a8033089227fc000896280d309d45a9403380d202d4019407182662a42034c03300e20b0c28d81c50dca166c2ca80cb09661b1c0348ed70069032e01980a1058501a60f982a5145a01a45104071806601c405ac13315220b0a038c033042e0b0c39d8263035e011c05a80cb00e203560958a9080e316742cd80708197098c13a82c30aae156416287410c3d02d62ac82c30f0e0cd439d826304ea011c2ff81c50b3a166c28d85570b2a0ecc162861f0f8638bc050c13d152101c605a8802806700cc2ca8071066e1b32038c51b1052180c81f40698a4a28d2032c7f5058100ce0128a7b0b2a019403482630066179c3664033897600d413b859d0766166c2ca851b038a1b9425c80251452146c0e286e500e229d431f85eb0066123c06a8eb30dfd01c628d81c50dca000453881df148628f41c9835880d301a42ca86cd008e146c2908341030101a62cd85950a3607143728065097200942ce80691052180c8568035076629d4514848f14e228fc53481df058d01a60328025145201942cd85950a36071437284b900d220a434780250ab2156c1bb80cb14ea0adc01a80250a360714372848f081601c413a80a080e3146c0b2891500e228720b2c001211605646c889dc819716541cc859b0a36071437284b914ea123c053c8c90002239a050ca75143a29e422487b680d300944188a2880cb02841608043042e167429085570ab60ecc03484bb014e172c01187bf0f9a0192050c0cb006a009453d82c1054e0282065c2c10086085c25d80a70ef21bdc2e587bf100502865388025804a09c46da85951dfa1b32034c59d03ca0eca012c02500d2147c28d875680d309c401288290e1e0b0a012c2710a360714372859d062a0cec197833d10520b0c15e803507660094000875100d229fc0f98a2b14d6290417685ef134e032c09f89ff00e21dfa034c0010a360a941e08a2d144214944f740258bfe08e4012859d0a360714372821305060ecc13c8a7f03e628ac5358a4105da0fec4b18919014204fc034807102c909e628d82a5145a288451a8a270a4a09e2163c393129909e61c9895084ef12c454182a91455071613b8279105a071213cc1c508c217c213bc1c504ee17c42ab854f08e2071430287be84ef09dc28d81c51c52142c23182790ab619ec1a082c68cf7071413c8521194e071428d8e290a16118c2ad82c7994a083213cc51b0a3e3b4213bc1c50a3638a413c82c704ee1b7c09a42c7838a09e428d8e29058e1ee436f83830cf517c628d8e290b36155c2ca854f0be20b0425b482d84ea1b7a33dc20d0c47155c2a7850b0cf50b1e28d81c5026a38a213cc1c504f2))) (q (ReplayFast.packedGroup 6 0x3c7a0b1c14502c505ee26b816b02c712bc1a4401f803e3dbc7b881630d2a3fa41c1817a812302447fe41eb8c4e21620e1c2c9035301c400b4187827a2e3a067c03506ea0a9414f406387da1174163402980c600a460180cf00c204cc16480390d8e0e1c38f40cf8052005c1038a908053005c54880170266018c1048487018e04cc09e8b8f059204ac09c838504fa06fc12a80210d8e14e41848029030e0f141f2844b0352033c19441a982c2209c796402998ce00a20c3c3c3079214d2031c0630412018400b8b53030e04ac1348c0307d608c415a418780c2061c031813302560b2410483eb190a00e436381790f59061e030818702660b220c3c55100c6018403c818708321b1c1048dd907d61fa478f41878aaa018c00b8b5306c600b2031c0610266005c5a98381018d018654880178cc60b2407180dd01ca005c0308063026a3c0c106819b030e01e4051905d0d66017c03d8e8b05d619c45be880f0e7642a2051c03920ca00bc05141878b6a061c175838306863c94818814b2075061e0ad862505d5058e10e870e8147028c37d8b72810334b404083848233268400089108147028c5ac8319172d028e191875c80f717242ea827880c7018400b86630592038c2da848700c60c5405183eb0da60bac12a807b06863c9481881d3215216842549073093e0cf408c8b2d169a2cec5988c77045104665dc811907e62efa08cc2230e7a1ba408c8c0705a6318208cc2a30c7a195203dc6630592038c03182eb07060832031c66305923c0c03080170cc60b240718f1703fa0fac3698039026a41947e280b5067a12a414440618cc60b246018f0280b72e841918c2a802f198c16480e500c2028c00b80790302332c833805b026a075c40383b3010241da02dc5b5002e198c03d80a30592018401c80e50302332c03c860920ce038c03182550232000402f84b1026a16fc0d0864d0d3a15341db86310da21b4c134805b179104662bd86b500f218cc08c85031a72017c09a86410d1e1a7474481430b861f644ac85810e26275a08cc5b50cc601ec01c8523090e06844ae83bf00be04d43208ca705e2306c1908b94802f028c030814f0cc60b2407280dd01c602dc09a868f0d4a0cfc351869f0672049c70d80170c12050c19e811902c60684505895d039e16b42b48c9d1ac9058e69c856512b5046608c8001034225c42df85692189050e08784651e9904660008c6706b225442b790c4802f005400b83ba81a30f3c1d6845c8147198c16480e30415018e33182c901c60baa030c1450a42198c16480dd01c642a4254820b0286148400981131e3a0fac3bc820d03823a8419e8b40807317944098d39139d00ce01283a0805f054c0008d3903fe1902015c29b087e3462002c005005e00ac39886330002226c2d384f7005e00ac00085c3113500160028033005e00ac106863300023344017802b113606b42438635012e2b1c7348c4b081e319c0bb40058066001462b802b1506314c106820b033615f43678dcd08b60cf46274033805e00ac26086330002335444d402f80c600e40028c5701462d1c0178061162a00cc0158a83023a313c2678f1720f203440d480ad1afe29645d986cf000e31ac82982f30882121c22f820f189503466228bd905962fea051c061162a045c031cac700560bac13d8c2e80c3001462b81e717f600cc5ec82cb188a3c5c1668b46807300ac6684033800a315c0158eef158e00bc01c803300c22d1c08b8b15000a315c7778ac7005600cc0308b47009e2ecc82b8c530bd20bac12a820d035a0b142208449065a1452030c6190146061c1644039800a315c7778ac70c32313c08e811b162a2d1c02e87c119b6314c2258c4f005608347a2850316e200c60008964800b0014018802f056d00c60028bfb0062098c0684005807200140318061206503461678bd8807300145c98cdb17b200e4002406397b200e678b82d7188900160028b47005600e406082d917b201861348c2e80730ae43c3402f80562a42002cb47005e001401590570fe900160158cd1000a312c6298bb3162a00ac01c8ac7022e013c2248a911be900e601587f504d60baa018c02b05d50016629802b185e0014563846304f600e2002cbb300560014378873505b229545ec8269018100160158b15022e2ecc12e804f0062027c03a8d05088206b416c8bd904d203040e1800480af11041ce402f8cce2d540178ac7168e015c3fa402f968e313c25f86670cee314c0178b47162a313c08c802b189612d445a848b191e22e2017c5f9168e0b6466e8bd88057018409e8b5502722b1c068806118a600bc5d9812b168e013c08a813d189e00ac5a9813305921e7c58a80310bd204fc625844b044e2a0c2008009016216840318bd904d2376c5c18df90c0214bc21340638256018c5a340d180c2314c0178bb304ba058a030c133005e0b2403085c90b9617dc0688bd904da093c1288011053630bc1b0835b1a9e1b32068c12b168e04cc58a802f176600c403085e30bf2312c0688ac704ae201409fc44709163b8c83140d182562d1c02b8bd9068204ac5a3805700c62f62030c12b168e33745ec806118ae018e36982d51889018609582d9168d00be01785fb04ce01845ec402f805e2ddc629806300c22f641318f6d185d018e0958b4702722b1c09f8133162a1814625844920c6) (q (ReplayFast.packedGroup 6 0x7ec0d484d9164628dc2158fb701c106a62058f170579056e01886db0c8103b60cc807d01da01fc01886410cd6130c098c20704c903b60cc80ad071a03b407084a700de01f432080311e6625743a282e281db26cc3f8812d0e820032037c19900fa02b41c6802f0c821aac01885730c4e040c0c5863700de36a42f886330fb21f843af86390f960fd480b83571f120994178854900fe00e44d98d2d01c23ccc0768a0a80fb385c33381990062189c056813104ca01f41e6807f1d5e270c2168aa70c66056c233810282b71acc1f5815b034e0e340d48c85040a075433d81bb0046091c7c6837b01bd06a633380f11bd501f609880310c4e02b40d48cfd041a1acc1f5815b034e0e340858c85040a075433d807d037706ec1428bfe837706ec5a282d117f106ee1c682e3026608c411780208353066409882651c2e199c35983eb034e00c4056838d020605c4319810b040a07545d4867b0f9237b407084b3001904c60cc8e170062081c1758667040e18cc57487c719462a9c03f866f0cda017c35983eb02b6069c1c0877d19aa25745058d7900720b9428e8567026106660cc8031015a00040d485bf1c2e06ec46782071136199c574838d0a4a1f443bb83f68377066401880ad037607040d485bf1c2e199c35981a70c4e0e340d6857f041a077410285990c4e0e3429283f703861dc41dc83b70f1a39d45d488130d72053c081868f06fa1f520eec10b0f7a149475785d0838300c40cc86270ae60fac2df8c231b5106ee0188cd5038206ac2d980310ae602b40dd85bf1c2e199c0e1c3f90ee21dcc3c687cb0d723cfc33e41c183560004056803107720edc4098d2d0d4a356c09a864f19aa076446784f30ae61a0c6c987cf0f92151c3c58e75089a053c84a41bb9b521e2469941ab8c4e00c20bdc031204605441cc40ad82f6066405680010062251c0d4c6ab184634aa0bdc19902f602b400080311ac208947d388130cce04ac313820d1136017c57489711f821f220ccc19909fa00c20ccc56d006105ee0188cd5034102b62c580ad0c6605bc10382650062189c0bd86670332042c0b18d6101c219042538aa51ced0666018817b0cce081c132807f09860554320417b840e099470b85610c82042c1fe807e815b162c018811502de075c1f4817105f60e8c0bd86d50ab2102c0568aa700ff01fc4ac40ad87d21b5435886ad0aba300c0eb82fb015a058c26c80e10b2e192c3cf802b0812174c366868f193e2d3a0bdc62701e2199c55386810f9e1c2c4d6811f12ba2824062816301c105c608a820c82df252469c81a080df040c0c5806e82d719ac27588cd0b7a1f142c0871310f9058e1f481d70cd242a423c89950ab2148428f86d50bc21194267841c8263178420f4091932a0dc460140318122130478d8030812304c426481830122000409884c900623f4c4a0805f18ce258a098c0910062000410388c7193200c4048800103de04541e680c709ee1fc44d98351052a04b4006401f8aae166c00f8a8682331a8c32f82330ffa108c1718606806300c4500410382061d1c0988119030504c61de81f2820707cc000831d020622fc78d82070c6904660f9831d0002017c633891882070c740f980010ade06b400e8103026204641e983f71e361db431a8765193234dc75b84ef0b2624543f889168263049c17e8718822317741d94105a0aa06ea081c90f00022672073c19f03320c3a070c9571a72076206dc5250221033e0cc816b0391031e4fd84f709fa1eda036c21704360032031cbbb14a21262020c66d0cde147200fcf1709b5005e65582c8801b06a400b80610082007c03182091806003406781c30cba00a409e8b8f079a42a44d9846503fa0c0401782c6803b1aac00e401f802e0104030801f1a1e0f340c3401f80da000403180170082007c01080cf0386018424e84a30eaa2e3c104810303a60f3474680230c4e206a036c0630082007c00b8021019e070c030806d093a128c3aa8b8f07aa0824746810303a607ac011406d8082005c03680608123280469c895480db343c1ea818680c7005c5a98041003e033c0e186c700c2197432b80291a5a159c0488383084e086438d83451a1e10fc1cf86d506d201b4103806280db086432e86570b6a35346c382bb0496008a020c01700c2142c5c7801f0042010433b806c8083070c030850b003e005c5a9809508da127406780290da60b1c020839f01960a041be820915aa00ba020cf451a2e082200fc1c30d8e01840148017003e18346668f8304fa40d41e3871b0d2a0d2c23c84331d9a0414687401f83861b1c0308029002e01047c18ce904fa1a5400f80c680ff000469c8a088083005c0208b52803f142c66f865d01c2036c0988125003e200c250404183861b1c014827d068a1c6c32b85d90baa11cc30880e7008201fc10440e78c1e175470b8d19062501fe00b80610052070c363827d0e3614ec03f8063019e0d2c32e819f03823a0a03fc01700c200a40e186c70e3614ec067834b0cba16d46c28d87004605bc0b881ab0afe3a0a020c02903861b1c13e834b00821dfc69682088083001c01481c30d8e09f41a5827f00c2337c2da812b103e3cac6858a66803f1b1c070801f02c614ec07384ad0cae34440bd8041091a0d2403f82fd199a0e2470b81dc80ff01fc661847304de0df46a6810707da) (ReplayFast.packedGroup 6 0x317a034c073016e01a414640738b6a01cc09980ea80e701cc548414d92b615944ae4073829a16cc2da80730ca615944b4416596422a64591846d04510536365813d164904fe3598378825b15f4018411d8c22183426f40d791fe00044be40d580de1b4422d40ad945e0aac0e540758ade15a44b8405188da07fc018404598622dbc18c8c1480432c140568117156d00465488133025a035403a8b2f01ae2e1c00882cd16fd004600880450042337c119404580ea04b4028804501aa2cbc08b811b827a05da06bc021025a01d452686fe80eb2a4400880d700ea0084548879f0c8a00443e9813d141901d608d8051008a035409683e5022e05dc150801117ea17cc550813f030d014602880d515b501460b28177027a004401082330bea03c466e8af3078e0b6458b4021808a00440968aa1000a05340508233051a1034223876b0dea047402880210566013c08d807480a3336c5a98a9115e6095408a805100e90476002840d0ed61bd422382af023a064c1598cdb16a62dfc12a8244832717ac08d813e829b2c3c1578bac825b004403480a10465046e12a8b52808b2a4402283c505ee004409e8757046501160228a1f0dfd01165488a95000a004402280d7827a08ca022c2af00d22a7a010c11b023a2b6a008ca91026600440028021008a35a436680730b2e16cc06b836f0cf205e206bc82506361f9c004828d08ae100426c814c808b012c3028ed30d99008630080110042085c3dc86df0096098c1388275066e1a947698e351576142c84f8b550e7e1d24369879f025a035c0688c008043180400880050d920114010867502f304f414640458592086c20087410c921b4c05980b116a613443f983af0c1a186440e83330501008658b82af176900460ca85fd03e619940f58011008a05e420b80310886189c0104179952217f40f986650022146c365804503d606543dd87c30ec21dd472785790d8e344c0a28733046e05e40c98186846f15e428d8d2d041207540eb81071986177c3598b0104d208da083c1d51986041a0cac5fd03e61f0c0f586df04c609c40ca41f383d60044207800d0cb6096a0f5c0110d96146c1d040118bfa00443728427084200240c7c1b700190046050818f00222d4c02284ab093a3d3c0f9821b0c8a0a5c3c2826f1b0d0046008859d031e12ac32b87f3001900462fe818f082608e4008823c832b2f9c5e582cf1861004613a819504e2098c10b86c70fbe09ec0f58419099a1a3472a810d0022008c0ea83ed08ba30a2008c6c70fbe004421b8267020e2a4213dc19504f6021406a881e84f7120401181d50da630a422e88d5041107ce0f983750ea909be2ab851f08e611c20c7c0450bfa1f0c3328f0f1c52190c1378b8e808b12b40c780450af21b2c3ff427988de00c2137ce4304d705341cd42678d8e10641a383051e790976221829684b701bc10442578cb60822127c48304790936363848284971194270423787122c02119c46d05b600c20b5c2eb16a6040c0b582eb16a6038c4ae87f112b2363c861895a82d700c44ae816b0fe22562114c4490061089e16184b4843b086428385e10405071e2198030838b1bdc33d829120c1032e3108627019600c20bbc20b0c66000444d81c509aa08344ca8c030336071c6338177043a12c4409421d9a5a08320e3c6b31f4e35fc10e41c58c66000444d87ef00de0e34106857d038e017c70b81770aca13c4410815b192219bc33684d3038a3ba401441c78c660004446889b0fde01bc76a856f09e220840e3881315220102111cc031956346210eccd518ce00c465c817684330fbc5028503115d0846347814f05de1982107c6b307d6385c096820f03aa19ec006420f834e0fac6dc42038a0e32441d141ff85b60a9c1b6844508960aa456541f383861d520f5cfd11331077610c824d090a186a0e1c51b038a1b920ddc093006106a623680308333253c00089ec82b71acc0d38dcc821f025c0184041a052010409a40ef8b5a148c0b08f1281db10cc284857d0126285c85e846b0b2a166c2ce85f909a1037e2bc80891c0502b61008b3e80fb33c419780de80df066403e806f0c721f840ad406f833200c42b98627015a0e34076863307462a9c03f806f021e086c7b081a90b3216740e981d501de322c26e84e11e8e0be42158609089a101c3f541a983821b4c7e28f46821f01bc0cc803101da18cc553807f074601f4313810f0352193c0dd86d303830bec10641bb9f8a14547a384df0b2e166c2a8855f087610e43668ea11906175a0d4c199006203b41d1807d0c821aac2b986271b25043e0378199006203b43198aa700fe0e8c03e86410d5615cc31381d303aa043c3278d92821f167c2cc80310ae6189c6c5868f0d6e1f843e586810cce13747a382f900da0034069802280df066407683a300fa02b41c6802f0062189c0ad87e10f961a0434186670c9e06a403781d30406362c36a8ec50d620c4c641838f184901be0d480ed00de14542058025001901be0d480ad071a0664018862700fa01bc0768633154e01fc1d1815b0fc21f2c34086670d06193c08781bb1f7e3bc413a82f5001a0b240708ec118c63ccc792895d077e00e20ddc02f0c4e3c5c62d41a9815a0e340cc80310c4e01f401780ed0c662a9c03f83a302b61f843e586810cce1a0c3278a910ae63d8483082b90886)))) (q (q (ReplayFast.packedGroup 6 0x3c0c9826b021637e47bc859f012214643928621020602546ea86d31be102460008130801f37f434086290206188404e80c7001e356c3148103002208ac058806b8c52040c3108001013a0384037819b0afa025c1c182070b22032c0bb8e25029e08fc06284071d0a2b4470585cd0e9a0244580400f802201bc69c8001049200e42ba8a0b0a3615e46b785b30d9a1a3c34e8ddd04ca066c04b8e33040e01ac71280430a660b240e4826901560294056800f01f502a61038176802f40d400b409d817e34ec06380bf039a000404e80a91351027606380bf013a000450280f300c7018c0bb409d818e027405f410d8482416483f866720520d7a04ec3e3039a00043558dc701521cac396810319461e3469c809d11da04346958030821b000404b857d021a05442d685690aea273c1c181370a56149c0a78407194a06e45f241378d1e04960088134821b15f400088650a3616c474c840f1a2205d434789cf07be1ae40d086211b0e3d640b9409d9a3e1e34000809d1cee387c4e7803114163fa457c40eb85720b0400640bf8b6e02fc75b83e0817f00042db8d2111a21ec40bb85a90b7a00c441586dd017d031e00086408183004420486cc810b2f3c5f582cf1879010e00882c3009618147698043010a02ce00880b185c60832042ce290dfa15e402586051da601a40088d2d0e52021413882e317c902b601e81fb1e4d02ae32486cf11b21a82052c4350d62187a050c6b10ac50216568804b0c0a3b4c00882c30d99016e02d8b6c80d301a4042809300e102160348df30b6606f2038c09705d501a609c820c80c700441714051864a051c6ae404386061b3201ec1f901610096251900e80232a44012801100a204f409982a6804b0044012800d0eae018c0128a910a16010c008800d035e197401e823904c609c40f5850b001a00f403686c70fbe041c104880d1c5610d40868dd90831018e0088025001a2a4409e813300c609d431b406380620144313807080870044012800d035e01443d58e810f72010c01880a10109010e0088025001a1eac3c9803d0a162a42012c06301561e4c3d58025014200f2012c063015601a43dc81af0f5600940218011014a014405680308157018c055822f16a502c60fd81fd083d02b6042813d0a1d02ae03185ff047209d40348025008606bc00880a500a202ac018850d084a0212055c063014a02ac28880c1201e196c10640ab80c617fc11c82710cca009403487bb01561b1c3ef40ab80c617fc11c827504c6199401280690f761d840d78107027a11b412b900e8087010c3fb4063802202940288063026601440528011030e018e0758511171d00ce2ad8e4c80232a44099806900c600cc03180ab00222a44028813d036e02c43cf8069015a0e82055c1391521018e5a98a9100a2018c09d82730519018e5a98a9100c60144008817904ea09c4050863f056230ea031c05100d2079c32487f315220094031828d055a04ec0084063952201a432487f3004a1ce405980b11f2602944e1812307b22d4c00481e700a23c3c31180311c5e04ec008862700c60aac51840a580d22a44052821b0156031c284813b0062004409286490fe6009415687110c4e28c41558a50824b2a44063812f014a1e7c03484e10aba155c1d486d4818f2a44052806902561e7c26d84dd0cda155c3f940ab8f3e049409b861c814b2a440998a9116a601440528275030d0296548813d15222d4c02882a7171e085c3a882730bfe02942198dd508da00f42aa87910d8e40440f58c910fd2093a052c1ab00e10216008807102ca0a945584071989a2c8c1528c0480a32a44028807100e5014627180850e9202ac0288739014a04cc0ca40a589c602140288d6900e201a405284b5080a0792028c0ab09c60214038800d00a209cc099800d006201a40ff80a50d99014600686df046a100c02840ab89c602143a4807104ba003413a8e07042502163638084814b1b9435287b8810b021403884e3079a42a423c85570256136a042c085031e04cc042859f00e2138c0348a0d0f721b7c13887df053a40441e640858b3e1674034807109c602ac05280b11942057412b800c80e3138c0638a9116a602540f98071010a07ae006827508da12b401e80690d2502165488b53012a138c06381f3001a09d42368071093a1ee401e827100da021464890111a2e0932042ca9116a6025427180c703e6003413a8263002201b40f58583010a04ac40f4071818e07cc0068a9116a60254271827508da1ee4008806900e23f5417f86cd066e0ecc0f541f3818e2a445a9809500da138c034879f057e104c0f9854f0c4609bc095826d0c8a1d2440141f3818e01a43cf8a91074204cc84f41eb8d7613bc0cc83c1077225620e5c4ef09ce2812063c0c703250656386836e818f138c034826b1e1604ac09c8df9191e00442cf847f0e721b4c1d8866f04621aec27b85410a3a1b343e188011a5d01a62cb85b500d2031c1358073025637e2063c5b30b6a031c714806909c605dc0ca803101830304139827508d9065627f84f503b1031e36580690b6a031c0c9c177043213ec000882103b1031e03485b50b2e138c13580731c8637e47858125080101ce01880c709e60762034c0a10d9601cc05b828d00d209cc5a940698b6616d403980b7051a38a4008828b05623174034846d0452) (q (ReplayFast.packedGroup 6 0xdfc0cf803b0062046464f84650d1e1a6c0374073827a01040c1800f06fe067c095803b1a7200040c1800f06fe010400887f1023201cc0af8421188d01be00887fd0346196201dc4330dc21fe42be85090075010602080010e4623a41af800f00be319c503406b82b601ba030cd39001e069c020800106be0924359806f07d63d2c21986d5141619b4026803902c235e434c87a719461bb43ed8f990206018485e857d012e147c01984731d4501860008e1111d9013635983eb0daa19bc33681a700de343400883010a3a10246c581c1041a0b9429e85e0808301040bb800f0002083410584e901c201bc1f5804d06fe359c2c3833902490136020820b1a7201340d081cf097a003c1f58f1d041a00e41df8e1713860c441b282dc809b003c25e804104160834359800102ee13a40708a911ae2088c03d8134808334e402081a10002219425e800f0d6601840d3820f00de0fac1038e1704ca048c4e1804d0072055c1df806b02a205f435380bc80d7004428d85b31ebe32e42bc8a610c2e07540e98cab206a008c06c8eb10591013625e800f00c2385c4e1806f034e1acc008800110ca01340a887170b0901360008061001e081c132857710ca010410781cb140a0fac03781a70d66068443388630cd6148c03580f101f203f4019807d009a2064044841e80fb056423b85af039e2d8c3d9879d0f461e9c06487130a8a1e3c39387ed0d8a1b0c6c0839709221524218865102810136007806107d61acc02081a700d603c410281d50cf616642918517000221941078a0508ee16bc25e8e171386081c132806f0342073c00885b9080e013430c903501821a3c70687b505da1e741ca80b7091e0e4465882c8809b0fac0d38205190a041c03e8331009901ae0008061001e081c1328041041e28146a4879519462d8c0d081cf0e42420c2478ab480c301040d081cf097a003c000898b01b603fc0c181f50a96017c395872f012615f40a8872119461e5c2d6856901de04244e78a050db204dc6b94041802219ac25e800f00023e9c09189c302aa262c0e680ff030635c402f89cf02a21a9c2d68d79026a1e7450281cb03e21512007c0c7013a003c0208137040e34e400088ed031a15dc037850b049237743ed87e319461c747068a0b0af23a642078d11029e06cc03384cb1b910106007809d00de34e40638001008223b40c687a5141604dc6ce4041801e027469c8001049201040d08a9105d6049c1f4819b00de04d40b190770b2219fa020c09d00de003c0bb806b1a72031c1ee807f0206025c063809d1a7201bc007817700d60f7403f810300c2030c0008249071a02440e7819b012a010409a868f014a00e483282f1167a080460c40a5800216ec2c88a0b029e3afa020c1770002010204ac0010e9a328c04a83bf03be078409a89cf0d1e16ec2148a0a812b1d2c3e287530dd61d346518767016e073c22080010b1a16d4331813520560014347835f0b8e19ac26384c50a7e160423a85270972103c505407f821a1c543a7406180020274124806f001e0244063806100fd02462be84e30a0e080c21980910fba04a42354091879619b42be819b0826104410e843f211901861ee81cf00de05dc0358d390002092438187050e961c84086810300220244020c3bf139e0104115835f00c20a0c0da4091800207a40f185ad029e3a64505407f813a01bc0078177023e01ae00080f101ea324403f400f813a01bc69c80c70002038400787c50f8e1f3c3e4875f0e421c74385878d00d605dc10c80c5012209940cd80a5034200bc04a8a19135102960bb8f851329025600081cf1b4a0efc4e78d590b2102460378d39014901ae00787cf0e3a027403780c7012a024433387c90f1a1f1c3c187c50e26000407085af1a720d7c135806a812b003c3e4878d0f8e1e0c3e287130002027407085af00de34e40638fad06be09ac335806b88ee1fb424a853f20360b8c081400f813a01bc000800f0cce19ac03f8fad00020274007866b00fe199c124806b041a01c6037819b1e961ab428d8579086602840088d6f081210fc1f8864b20ea07ec7c9406b800202740708177018a0864007866700de19ac03f84330f3234e40638a0b0aea273c106819b00d615f434186210c52040c638838314ba403c0748b0a80d702740378d39018e0004339806b11da146467580a480d719cc000809d1a72282c0708177018a0864333806f0cd601fc2d780c70d56066c2be809500e201aa04ac19b000234e4505856900de10cc04a84e1191e166c2cf80d505f5025607886ab023e3924383406b8ce6193c219866708de33ec20386bd0d1e1b342ca85970ac6138436887811c4e0a4c16b8af4801f000404e80e10b5e01bc69c8249018e003c3ed87e30f061c7404a8177043203147fb8681020618840528265033615f404b8e25080e010c2498c9508ea01fc0558a0b00d615d401c40ab88663e4c6b78f4b082e074c35685e10495029600085771c5a387c6c4814f14162b244e74095801e0274063809504d6003c3ec8713000202740708d3906be1fb42a4876301e216bc23b87db0f0612543af80c70d5602941ab8355079e00bc17780331a9e3b62052c00105c6062a04ac7e30e3a01bc0858f7901231b4c0858df90b3e02442848f0b086634e40008249050e037c70f8a0a801f027403780c70d56) (ReplayFast.packedGroup 6 0x3c092868f0026138c82e86b90fca1ddc1748ed5024e25740a983f680cb003c2f286210ce62e9c0918ddb0c921b4c40e82810676023c08780f7053500165d28005062e304a030c059002204f407e4059801e1794009804516c202d400880fd024a00842da817107020ba409380a303fa03ea023c5b50196032402b8e60808b008400882b6807704b42bd80c68043049401d8021001a004c27185b5019600440228f75153612e42f684790766007c0648109001e040c31585e50c0608ec003868f0ad600dc1288fc90fc21f2c340866b17ae0edc4ac4045819616d400680210076180c008822d018e018c16084b908f2032201dc51b0076154c2aa857b008a02cc1b3404580760494008869d0042003400980450442040c2f6862d07662fb46168073182101162bd80b2807704942da800d007601e40098021019602347a8806500c60034138827304ea189c0068603019616d40468045033a066c0cf843d01a20fb461a40458d3a16d406581c90a6605b41748e45004603bc064403b801a032c2da808d01663d42010c0ad004205c403f80bd215e00342da81290bce146c065801100f2043c0b680410d4200ec23d86cf097204bc304404180f6025c13c4021804204b409c4021815a004c01083b303ae0ba2010c00f018602b400684e3003e010402381250c06179c353856b103a1a1c0bf856300b217940c08145095209c44e186d505d200841db814c80830494056800d0022010411681668083003430180ad0d4e030c0098f5104e2270c00785e51e360114335835e8027010406181250d1216d406580130a9e154c03f80910d4e32c401480610972167c07d812302a101860928041002601fc65880290a9e037c2544013824a01040618011010e00a4009849b00c23e4c25490550e6e1acc34483a50d4e048c36a4013814200440928689010e00a43608041015a16d406584b908f6004c0a4835d01a63b7c1b58167011e0a0404b87be8027032c2da80a10972166c0438029024a010406180ad0022004c2ae8f610b3e166c0ac40138d121b042b186b3061a3b7c00986cf0226158417440d380f205242428ede814304940208689017a051a043c041024a16d40658087014212e405e8cb08143021c06981250c06010434485b500f2125c23d847d057601ec65880a11d6214dc242907681a716d4065859b038612e2043c1250082004424d80611f2632c2030c0e501ba01e42ce814b1dbe18243598060808304942da80cb00f201042cf814b198a3b7c0ed83ab074e00a40698f510902091c138813e8083010424b8f93024a1804735404182aa049427185b5010e14dc34890771f26017c020408782aa049434485b50196055c0be8cd720ee021c19a80e70d6612e4014859b08f205661d28c550da9055e00785e5024a3a2c2b58cb10c4e1efc0ab90a90192046a0abca4515020c8c5284155824a1a2427185b50a9e0554353857b02ae052c7a790a9008311d434786270d721f64389815906be32640204159885a324a0abc1250d1e138c6628edf0c4e3e9c35c86671549055609285530a9e17242e58603005205540a583ab198905562da90a901f619c40a8c3a50da9051e30086a6811b3ac474a82c881070234041414384aa059a041c083004505062cb86cc825f0674097413d837e05c2095cbf107263052018c07b00610316007895c813309042df40738726007a037cfa7003d01a6062806900610186242812e803f068466a81a1003e06642778c9900e5007e0b7812b00de050403081a700e606b40e3801f079e1acc04c8563006605c407c40998132068200fc1c70282018409e81a1003e050c04cc07f0131050e0b7812b00d601ba00fc59b003e136c28180f8828305bc03981a10ae206241ed8f04827b068403984e3193104e60b880ac814b004407180da80e704e4039409998ce202a02ac0550ac60264052413b838e02ac26f4139801e04ec09c89508277003c4a4812b00be01ba09ccc67034104d62bd81731f4104ce00880e301b104c630080c6825f01f42b1412b83423c6c095807303423f4c0548060825700740d0412980fe02f429b4115838e136a04cc115013102e608a80b8819304540644119822a1442089c115022502b60568176815702ac0bb4089811205da086c1bb02ed038e0718176821704cc0bb4109825e05da083c12b02ed03fe09c817681fb0b8c0bb40f9821605da015c21b005503ce1ee82e681df00540a1409b8bfa026a076c0110ff503a60658ba281bf0eac1bb40db80221e8206cc0cb146d035600885d281970044331409988820262064c4410a25031e2208426806311c401840c588d200c2061c505006103062308030817f118c01840bd881e00c2058c413006102b62858030815714240184089811200c2052c4590061027622a8030811f023c01840978c5e00c204ac4150061024e20880308123117c0184083810600c2046c08d006101fe2bc803080fb10dc018407b886a00c2000c9dd0002250a039c8e10002230a037c3b513b101862728980808323a400088ca8077176c2e0400f8002003c0308d391315003e007818300be018410580011a72282c0078865030601040e6803b139e0dcc1e483bf03421fc47d38a050cda19bc076817a8077000469c8183001e35c45058865008201cc35d87f1140a04f409587f10602))) (q (ReplayFast.packedGroup 6 0x13ec0ec40038012000c008800500da16d40658021001e12dc06d82c908f611f40a086010a3a1a7c00383d90c1e059c00d827d012e019c02b800b003e0d0c3d786d4800f032c00485b5004212dc0a0847d1ba6036c00180530a02019c3138007007e2c8c566811702262d2a029c0cb001216d401084b7028201b4002847b0a3a01ec06d80b108fa166c00186b105d205c409685de80130084004401f8116007a028c3af003d00f61c69030806b1b9c00f4031871a2c02017cc03003d00ae112801e804b358400f402383ae007a00dc38d053500661d8801e802b0e341854013860e007a004c12500121a8c00240098012004c001817105d2004401180c9025a066c03680cb000a16d409285a509720bec2cd847b0da2158c03d851c8027002400182e900261b4c0fe8fc48027000c0b882e90022008c17d80cb0b49002600182e90c2607ec00484cf0daa156485440098c26000c0b882e90022008c06480090dce300c0898013051e3b1a004c00302e2032409680150c260ba40cd80110046006435981c50026032c00440138006005400986d4802b005400d4019800605c406482e903f6184c0cd80190daa12242ac8806803300bc00f812d0022008c36789c31dd2004c00c83130012126453e8035072629b2004c0190012004401180030592333c0b3827104e608ac7a14013825a000c089805300fa04bc13c85950b361c4425c40038236032c038802b00a2121c25a803100c62d4c081862b0026009418a838d007a2c8c626800300931da40d2403d89fa13b41af403180c600dc015c0ff0055003e007822680570044018805101b6024c06580fd00c2014400782c905fe040c09980130282009423e847b1e421a3c0158085195a3e62018c01100a201c4821803d009206a40078107002e1864018855500e6207c369841e8093048c4e1860d07b240d402484b4807b014401e80b10c1a21fa038c4790265014600880e28093003c164403d811202c40d44025802204cc065800f1ec20b22011c079001e046c03f8025020620bc01184e31da9008e174819b0182027405f80910776008c2df8fa107020124140823f048e00f408c8ad100e203c420f836904ee0142038c3bb0336138c03882c9016e389c775811f083e1e6438183cf0cce360a038c19b1e2a0fac2908588807b030c0408ddb1c2d008e01183d705d2066c06080bf012236ac355876d0ee21dcc3a5875f0f1a1c243e5803d0502072452d823f06be0d3c06182ef15a20d14028c885007100f61dd82e903360274048813d070600e441180290a360254380856300e219b421f4023813a02fc0488023018a0ba401e8383000a13e4070403d833607240248c67169e146c299817500a200e2011c0c50492030404e80bf01223e841c0819f00920a041748c67048e2d3c09a803d0a36025405e80750ac6046435780230f3102161ed83d701ad014618a80510f5900963638079012202fc08d807f02060094042809d001e146c0b8819b0b76158c01c86b3110a1a2c6328538804b01fc081808500f2128c08d809d017e024400780251e92002c0b8819b1f42297404d80390d8e2bbc73d8104810b0ba408d40758a5e14c403a408189461294164407f8286046a03cc11b01720ba42718407024a189c3478e3b0ee21f242b68681018a199c6d58e170b7d01d63d6834b0071019e300813103da1a94002405380a6044a02ac0970061010e2678118801f003c0028042801f003c021404b87d2007a01dc127003d008e32386150575003e025800f0c0a031c1618d5a801f008c056800f041208ac025810301c6085c16182b7020e018417f904f050e0f3c1fb87710f1a04dc7cc402382e2003e025802300ea043405e80670c0a00ec11581c3043e01e40cd80550d52040c007862904c2097c35f4079804601d4174810c80470b0403a85b50c0a012c01d822b038601e4011819d0392179c09240799b2a0492011c217019e008c23e85a103aa0ba405682c305fd01d6302804b1a5a031a039c12d041101961f3801e8037006c089400f801e01d2030c00f02d5016e0078fa480b3003c4084047801e0332022c00f1491000e00780028053003c4b8400d801e233a002c029002600142da80cb0022059c01080db01b2374c17f847b028218040068271056e098c022856b196219c40888b55003e04ac5f786750109011606d842f0179003600780cb000a008406c814101b600a400985e5001a15ac05e80e90c4e14045dd8c4d06462dea006c0cb000a008406c814108f616d46e9867101b61804006847d002600ac1744029801e004c2f280050b6a032c03c8029004209d413e80db01b20bfc2fc859b08f605040228097017a02c42ee85cf16c21a1c0bf8cd2808b140402b805a8053059c0094021802203aa009c00f000a0294065813302821804347840708f616d400880e31ba6008403380fd02062a6c0b586291f3200a400987e10ad618e405e844f0ae610b422984fd06bd00860078079000a029406581330282180423d843f08fa166c00880fd02062a6c0b58029002615ac05e852d083600dc0ee825901020e2a009c1030d1e3e643f287771ec217747d89012800b05a400780450bca049434780210506004c27185b50196004415c80fd00b2011c0618061000a0194379866700e60f3c35c87d90e963c6c0da835e80e7) (q (ReplayFast.packedGroup 5 0x44007806f003a03f4081401b8eee006a004cdab001100060228000803f3cdc004401d83a2002200dcfed001100666a48000802f1fb4000401587b60022009c3f70011000e0048003020e004407e8103002612f407f810b002e071c09d81150c52006401f80150aaa01cc3698004803304746668ce70281005e000810b01fe004407e8103002612f4279862d006e00565918acd1696013c023809f0201004e000800f002203f4081801309e618b400a80171f32002400880fd020607bc61c8c4d03a203fc083810b0b1e2b345a58b2316f6011c1938048802f00247f887e4802b004c007801101fa00da009c1c7001e004407e81ef00e600fc0e3800f01fe041c18f87d70275003e001800880173adc000400980023adc06240078c5a1142000c0090086003c00080a9001500060078007003a00040d383eb193200162718005004203e474d8114801f001c00781ad0411003e009800b0002017c633800e80273f4c00f400589e613f400340039e36000c00a85be8007004c17481a700320eec00283d31c2e000c0b88c4100220edc0b38039070201341158cf1005a0d7c00b805d01ea2d22001c05300ae000c0198171025a01aa00cc2e9002a0fac2df4013802a16fc03280150b7e0eec0218011000a00d417480230056009400c8051007205c4009805f0052408c037812d0106199c0018e3f02060e0402a8a7700d632aa00ac015003607dc2db4015842a1db46598de10b6e1dc468f878d0ede328c3ad875f07a21aac1a68043002200540068e7f1c5a35d46368211007100561e88a1902061aac1218d2b033604b4087801503920e0c01c886f18ea3f5c02c401582061aac695810f035a0d34008814f004e00a4696816d0072005417883b718de2acc19586970589009e3558d2b021e04b41a680110b5603cc2b48f730a5200e46d4868f080e0e0c1158621008203b40188281007a1ab4129401b9e360d34021804b004e168c2d5803b005e41dc01486cd01aa006a025cf1b1b561dc43c6876d0ebe0f5c355834d0022012c0d685771f2e35d40d8868f05de198401c404b9432040c3558d2b00760bbc0068353033604b40878e0f03921a3c1c1805910de00e2013c04b029e1aac01180050032014414182ef07ae0fdc3b6876f0ee21dcc3a5875f0f061e3468f8709015e0d4c6958e2d030a150c0c88197040a36a480d80f10242047c013807701761bbc36b83ff07f60b7c24840439e36001a001c0030085015e00180b880a7000c08c403f800601a2000c00300010086001826a803f000c1f0401b80063c3a007c00312d1002e00180a68013000c070400780060762002c0030a06) (ReplayFast.packedGroup 3 0x3c0088001000603f40038037002632fc004800500de007c64c85b68013004400480fd000e040c00183891df6002c08d8bce801700040018c990131001e008800901fa000c00580050712001a001c4e300060082003c01101fa040c314811b18710016008800101fa040c314857707d6069c70b80050cce1a043e287cf0f921c4c3c5878d0b8a1afc2a38007002e004c1af400b80120822000c009001a000476a40098012002a009c0ab0005002e005800f015216da004c00903de002c02d835f0032006c3cd40098006138c00780ab002a00243e88777002500262b986270d02199c2b6801d0b7e36a43c48008803b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22998 : (runProg 6 (evenMask 217) (s22998,get4 s22998 0) p22998).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4631 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4655 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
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
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6535 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h28 h56 h60 h64 h78 h80 h87 h88 h94 h112 h120 h124 h128 h176
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u176 := negOk (f:=f) (i:=176) (fun eq => h176 ((endpointIff z 47 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u96 := (R u128 (R u88 (R u80 Z1671 80) 88) 128)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u127 := (R u128 (R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124) 128)
  have u126 := (R u128 (R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124) 128)
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u125 := (R u127 (R u126 (R u109 Z3134 109) 126) 127)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s22998 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4103 u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u80 Z758 80),(R (R Z5756 u96 96) u112 112),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7608,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2556 113)⟩,⟨⟨Z175,(R Z4676 u112 112),Z175,Z175⟩,⟨Z1039,(R Z6582 u94 94),Z1039,Z1039⟩,(R u109 Z1931 109),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩,⟨⟨Z322,(R Z5062 u78 78),Z322,Z322⟩,⟨Z1284,Z6967,Z1284,Z1284⟩,(R u56 Z2068 56),Z3382⟩,⟨⟨(R Z510 u78 78),(R Z5258 u96 96),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1447,Z7405,Z1447,Z1447⟩,(R u45 Z2299 45),Z3639⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4164 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z904,Z6034,Z904,Z904⟩,⟨Z1778,(R Z7702 u94 94),Z1778,Z1778⟩,Z2628⟩,⟨⟨(R u1 Z200 1),Z4793,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1101,Z6786,Z1101,Z1101⟩,Z1979,(R u126 Z2989 126)⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z5092 u78 78) u96 96),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1317,Z7016,Z1317,Z1317⟩,(R u109 (R u107 Z2141 107) 109),Z3452⟩,⟨⟨(R u107 Z551 107),(R Z5363 u96 96),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1490,(R Z7447 u28 28),Z1490,Z1490⟩,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3710⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4449 u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u23 Z941 23),(R Z6198 u94 94),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1837,(R Z7770 u94 94),Z1837,Z1837⟩,(R u113 Z2708 113)⟩,⟨⟨Z258,(R Z4908 u78 78),Z258,Z258⟩,⟨(R u88 Z1133 88),(R Z6849 u94 94),(R u88 Z1133 88),(R u88 Z1133 88)⟩,Z2017,(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩,⟨⟨Z429,(R Z5129 u78 78),Z429,Z429⟩,⟨Z1353,(R Z7131 u28 28),Z1353,Z1353⟩,(R u43 Z2213 43),Z3515⟩,⟨⟨(R u80 Z604 80),(R Z5489 u112 112),(R u80 Z604 80),(R u80 Z604 80)⟩,⟨Z1527,Z7479,Z1527,Z1527⟩,(R (R (R Z2458 u16 16) u64 64) u176 176),Z3817⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4562 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1015 u24 24) u28 28),Z6430,(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨Z1875,Z7837,Z1875,Z1875⟩,Z2779⟩,⟨⟨Z286,(R Z5002 u96 96),Z286,Z286⟩,⟨(R (R u23 Z1173 23) u24 24),Z6933,(R (R u23 Z1173 23) u24 24),(R (R u23 Z1173 23) u24 24)⟩,(R Z2048 u111 111),Z3324⟩,⟨⟨Z478,(R Z5158 u78 78),Z478,Z478⟩,⟨Z1391,(R Z7238 u28 28),Z1391,Z1391⟩,(R u107 Z2240 107),Z3575⟩,⟨⟨Z691,(R Z5675 u112 112),Z691,Z691⟩,⟨(R u23 Z1586 23),Z7557,(R u23 Z1586 23),(R u23 Z1586 23)⟩,(R u113 Z2521 113),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4126 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R u80 (R Z826 u78 78) 80) u96 96) u112 112),(R (R Z5769 u96 96) u112 112),(R (R (R u80 (R Z826 u78 78) 80) u96 96) u112 112),(R (R (R u80 (R Z826 u78 78) 80) u96 96) u112 112)⟩,⟨Z1742,Z7620,Z1742,Z1742⟩,(R u49 Z2587 49)⟩,⟨⟨Z180,(R Z4753 u78 78),Z180,Z180⟩,⟨(R u23 Z1057 23),Z6610,(R u23 Z1057 23),(R u23 Z1057 23)⟩,Z1955,(R u113 Z2928 113)⟩,⟨⟨Z333,(R (R Z5068 u78 78) u112 112),Z333,Z333⟩,⟨Z1293,(R Z6995 u28 28),Z1293,Z1293⟩,Z2082,Z3395⟩,⟨⟨(R u43 Z519 43),(R Z5271 u96 96),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R Z1464 u96 96) u124 124),Z7415,(R (R Z1464 u96 96) u124 124),(R (R Z1464 u96 96) u124 124)⟩,(R u45 Z2306 45),Z3656⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4172 u78 78) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z908,(R Z6062 u28 28),Z908,Z908⟩,⟨Z1782,(R (R Z7733 u28 28) u94 94),Z1782,Z1782⟩,(R u60 (R u56 Z2646 56) 60)⟩,⟨⟨(R u65 Z227 65),(R Z4849 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1105,Z6800,Z1105,Z1105⟩,Z1984,Z2999⟩,⟨⟨(R u88 Z385 88),(R Z5096 u78 78),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1327,Z7027,Z1327,Z1327⟩,Z2177,Z3460⟩,⟨⟨(R u107 Z558 107),(R (R Z5377 u96 96) u112 112),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1506,(R Z7451 u28 28),Z1506,Z1506⟩,(R u45 Z2333 45),Z3716⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4494 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z971,Z6298,Z971,Z971⟩,⟨Z1853,(R Z7777 u94 94),Z1853,Z1853⟩,(R u113 Z2720 113)⟩,⟨⟨Z265,(R Z4913 u78 78),Z265,Z265⟩,⟨(R Z1146 u94 94),Z6863,(R Z1146 u94 94),(R Z1146 u94 94)⟩,Z2022,(R u128 (R u126 Z3196 126) 128)⟩,⟨⟨(R u65 Z446 65),(R (R Z5138 u78 78) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1358 u94 94),Z7146,(R Z1358 u94 94),(R Z1358 u94 94)⟩,(R u43 Z2223 43),Z3533⟩,⟨⟨Z615,Z5600,Z615,Z615⟩,⟨Z1536,(R Z7513 u94 94),Z1536,Z1536⟩,(R u113 Z2506 113),Z3828⟩⟩,⟨⟨⟨Z151,(R (R Z4572 u96 96) u112 112),Z151,Z151⟩,⟨(R u88 Z1020 88),(R Z6494 u28 28),(R u88 Z1020 88),(R u88 Z1020 88)⟩,Z1884,(R u56 (R u23 Z2791 23) 56)⟩,⟨⟨(R Z295 u78 78),(R Z5014 u96 96),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R (R u88 (R Z1251 u87 87) 88) u96 96) u120 120),Z6939,(R (R (R u88 (R Z1251 u87 87) 88) u96 96) u120 120),(R (R (R u88 (R Z1251 u87 87) 88) u96 96) u120 120)⟩,Z2053,Z3328⟩,⟨⟨Z484,(R Z5166 u78 78),Z484,Z484⟩,⟨Z1397,Z7246,Z1397,Z1397⟩,(R u60 (R u43 Z2245 43) 60),Z3603⟩,⟨⟨(R Z695 u16 16),(R Z5708 u96 96),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u127 Z1614 127),(R Z7589 u28 28),(R u127 Z1614 127),(R u127 Z1614 127)⟩,(R u49 Z2526 49),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4144 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5797 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1769,(R Z7692 u28 28),Z1769,Z1769⟩,(R u113 Z2604 113)⟩,⟨⟨Z184,(R (R Z4758 u78 78) u96 96),Z184,Z184⟩,⟨Z1078,Z6638,Z1078,Z1078⟩,Z1964,(R u60 Z2949 60)⟩,⟨⟨(R Z347 u87 87),(R Z5077 u78 78),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1305,(R Z7003 u94 94),Z1305,Z1305⟩,(R (R Z2099 u112 112) u120 120),Z3417⟩,⟨⟨(R u43 Z528 43),(R Z5293 u112 112),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1468,Z7420,Z1468,Z1468⟩,(R u45 Z2311 45),Z3677⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4235 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z926,Z6082,Z926,Z926⟩,⟨(R u43 Z1801 43),(R (R Z7738 u28 28) u94 94),(R u43 Z1801 43),(R u43 Z1801 43)⟩,Z2670⟩,⟨⟨(R u65 Z237 65),(R Z4861 u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1115,Z6812,Z1115,Z1115⟩,Z1990,(R u127 (R u107 Z3042 107) 127)⟩,⟨⟨(R u88 Z391 88),(R (R Z5117 u78 78) u96 96),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1336,Z7076,Z1336,Z1336⟩,Z2199,Z3465⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z5398 u112 112),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R (R Z1516 u94 94) u125 125),(R Z7456 u94 94),(R (R Z1516 u94 94) u125 125),(R (R Z1516 u94 94) u125 125)⟩,(R u109 Z2360 109),Z3756⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4533 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z985 u87 87),Z6330,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1862,(R Z7784 u94 94),Z1862,Z1862⟩,(R u56 Z2746 56)⟩,⟨⟨Z270,(R Z4927 u96 96),Z270,Z270⟩,⟨(R u23 Z1162 23),Z6872,(R u23 Z1162 23),(R u23 Z1162 23)⟩,Z2034,(R u128 (R u127 Z3244 127) 128)⟩,⟨⟨Z460,(R Z5142 u78 78),Z460,Z460⟩,⟨(R Z1382 u28 28),Z7189,(R Z1382 u28 28),(R Z1382 u28 28)⟩,(R u107 Z2228 107),Z3540⟩,⟨⟨(R u45 Z634 45),(R Z5620 u112 112),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1573,(R Z7526 u28 28),Z1573,Z1573⟩,(R u113 Z2510 113),Z3832⟩⟩,⟨⟨⟨Z161,(R Z4629 u112 112),Z161,Z161⟩,⟨(R u88 Z1026 88),(R (R Z6534 u28 28) u94 94),(R u88 Z1026 88),(R u88 Z1026 88)⟩,Z1888,(R (R Z2836 u87 87) u120 120)⟩,⟨⟨Z300,(R Z5024 u112 112),Z300,Z300⟩,⟨Z1255,Z6943,Z1255,Z1255⟩,(R u56 Z2059 56),Z3352⟩,⟨⟨Z499,(R (R Z5178 u78 78) u112 112),Z499,Z499⟩,⟨Z1407,(R Z7255 u28 28),Z1407,Z1407⟩,(R u43 Z2249 43),Z3616⟩,⟨⟨(R Z746 u16 16),(R (R Z5712 u96 96) u112 112),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R (R Z1647 u24 24) u28 28) u64 64),(R Z7594 u28 28),(R (R (R Z1647 u24 24) u28 28) u64 64),(R (R (R Z1647 u24 24) u28 28) u64 64)⟩,(R u49 Z2531 49),(R Z3980 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4152 u78 78) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5838 u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1774,(R Z7697 u94 94),Z1774,Z1774⟩,(R u113 Z2614 113)⟩,⟨⟨Z190,(R Z4762 u78 78),Z190,Z190⟩,⟨Z1093,Z6725,Z1093,Z1093⟩,Z1972,(R u60 Z2962 60)⟩,⟨⟨Z357,(R Z5082 u78 78),Z357,Z357⟩,⟨Z1313,(R Z7007 u94 94),Z1313,Z1313⟩,(R u45 (R u43 Z2115 43) 45),Z3434⟩,⟨⟨(R u107 Z542 107),(R Z5342 u96 96),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1477,Z7438,Z1477,Z1477⟩,(R u109 Z2317 109),Z3686⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4349 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z932,Z6174,Z932,Z932⟩,⟨(R u107 Z1827 107),(R Z7754 u28 28),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R (R Z2680 u120 120) u124 124)⟩,⟨⟨Z249,Z4876,Z249,Z249⟩,⟨(R u88 Z1124 88),(R Z6840 u28 28),(R u88 Z1124 88),(R u88 Z1124 88)⟩,Z1994,(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩,⟨⟨(R u88 (R u80 Z396 80) 88),(R Z5121 u78 78),(R u88 (R u80 Z396 80) 88),(R u88 (R u80 Z396 80) 88)⟩,⟨Z1343,(R Z7098 u94 94),Z1343,Z1343⟩,Z2204,Z3493⟩,⟨⟨(R u80 Z592 80),(R Z5459 u112 112),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1521,Z7468,Z1521,Z1521⟩,(R u45 (R u43 Z2393 43) 45),Z3774⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4554 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z993,(R Z6410 u28 28),Z993,Z993⟩,⟨Z1867,(R Z7792 u94 94),Z1867,Z1867⟩,(R u126 Z2769 126)⟩,⟨⟨Z276,Z4955,Z276,Z276⟩,⟨(R u23 Z1167 23),Z6888,(R u23 Z1167 23),(R u23 Z1167 23)⟩,(R Z2043 u111 111),Z3318⟩,⟨⟨Z472,(R (R Z5150 u78 78) u96 96),Z472,Z472⟩,⟨Z1387,Z7194,Z1387,Z1387⟩,(R u107 Z2233 107),Z3560⟩,⟨⟨(R u109 Z663 109),(R Z5653 u96 96),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1578,(R Z7535 u94 94),Z1578,Z1578⟩,(R u113 Z2514 113),Z3858⟩⟩,⟨⟨⟨Z166,(R Z4655 u112 112),Z166,Z166⟩,⟨Z1031,(R Z6550 u28 28),Z1031,Z1031⟩,(R u109 Z1918 109),(R u56 Z2852 56)⟩,⟨⟨(R u23 Z316 23),(R Z5057 u78 78),(R u23 Z316 23),(R u23 Z316 23)⟩,⟨Z1278,(R Z6962 u94 94),Z1278,Z1278⟩,Z2064,Z3373⟩,⟨⟨(R Z506 u78 78),(R Z5242 u112 112),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1411,(R Z7263 u94 94),Z1411,Z1411⟩,(R u107 Z2270 107),Z3620⟩,⟨⟨(R u80 Z751 80),(R Z5738 u112 112),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u28 28) u64 64),(R Z7600 u94 94),(R (R (R (R Z1651 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u28 28) u64 64)⟩,(R u113 Z2551 113),(R Z4032 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4104 u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z764,(R Z5761 u96 96),Z764,Z764⟩,⟨(R u113 (R u65 Z1720 65) 113),Z7612,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2557 113)⟩,⟨⟨Z176,(R Z4741 u96 96),Z176,Z176⟩,⟨Z1042,(R Z6586 u94 94),Z1042,Z1042⟩,(R u109 Z1936 109),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩,⟨⟨Z328,(R Z5064 u78 78),Z328,Z328⟩,⟨Z1286,Z6968,Z1286,Z1286⟩,(R u56 Z2069 56),Z3392⟩,⟨⟨(R Z511 u78 78),(R Z5263 u112 112),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1453,Z7408,Z1453,Z1453⟩,(R u45 Z2300 45),Z3641⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4166 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z905,Z6042,Z905,Z905⟩,⟨Z1779,(R Z7703 u94 94),Z1779,Z1779⟩,(R u60 (R u56 Z2633 56) 60)⟩,⟨⟨(R u65 Z221 65),(R Z4794 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1102,Z6787,Z1102,Z1102⟩,Z1981,(R u126 Z2990 126)⟩,⟨⟨(R u80 Z381 80),(R Z5093 u78 78),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1324,Z7022,Z1324,Z1324⟩,Z2155,Z3454⟩,⟨⟨(R u107 Z554 107),(R Z5368 u112 112),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1492,(R Z7448 u28 28),Z1492,Z1492⟩,Z2329,Z3712⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4451 u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u23 Z953 23),Z6206,(R u23 Z953 23),(R u23 Z953 23)⟩,⟨Z1847,(R Z7771 u94 94),Z1847,Z1847⟩,(R u113 Z2713 113)⟩,⟨⟨Z261,(R Z4910 u78 78),Z261,Z261⟩,⟨(R u88 Z1134 88),(R Z6850 u94 94),(R u88 Z1134 88),(R u88 Z1134 88)⟩,Z2018,(R u45 Z3124 45)⟩,⟨⟨(R u65 Z434 65),(R Z5130 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1354 u94 94),(R Z7137 u94 94),(R Z1354 u94 94),(R Z1354 u94 94)⟩,(R u43 Z2214 43),Z3517⟩,⟨⟨Z607,(R Z5494 u112 112),Z607,Z607⟩,⟨Z1530,Z7480,Z1530,Z1530⟩,(R (R (R Z2459 u16 16) u64 64) u176 176),Z3823⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4569 u96 96) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1016 88),Z6434,(R u88 Z1016 88),(R u88 Z1016 88)⟩,Z1876,(R u126 Z2780 126)⟩,⟨⟨Z289,(R Z5007 u112 112),Z289,Z289⟩,⟨(R u88 Z1239 88),(R Z6936 u28 28),(R u88 Z1239 88),(R u88 Z1239 88)⟩,Z2049,Z3325⟩,⟨⟨Z480,(R Z5159 u78 78),Z480,Z480⟩,⟨Z1393,(R Z7239 u94 94),Z1393,Z1393⟩,(R (R u107 Z2241 107) u111 111),Z3578⟩,⟨⟨(R Z692 u16 16),(R Z5682 u112 112),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u23 Z1589 23),Z7558,(R u23 Z1589 23),(R u23 Z1589 23)⟩,Z2522,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4138 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R u80 (R Z827 u78 78) 80) u96 96) u112 112),(R (R Z5774 u96 96) u112 112),(R (R (R u80 (R Z827 u78 78) 80) u96 96) u112 112),(R (R (R u80 (R Z827 u78 78) 80) u96 96) u112 112)⟩,⟨Z1754,Z7623,Z1754,Z1754⟩,(R u49 Z2588 49)⟩,⟨⟨Z181,(R Z4755 u78 78),Z181,Z181⟩,⟨Z1067,Z6614,Z1067,Z1067⟩,Z1956,(R u113 Z2934 113)⟩,⟨⟨Z335,(R Z5073 u78 78),Z335,Z335⟩,⟨Z1301,(R Z6997 u28 28),Z1301,Z1301⟩,Z2088,Z3397⟩,⟨⟨(R u43 Z521 43),(R (R Z5272 u96 96) u112 112),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R (R Z1465 u96 96) u124 124),Z7417,(R (R Z1465 u96 96) u124 124),(R (R Z1465 u96 96) u124 124)⟩,(R u45 Z2307 45),Z3658⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4214 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z920,(R Z6066 u94 94),Z920,Z920⟩,⟨Z1784,(R (R Z7735 u28 28) u94 94),Z1784,Z1784⟩,(R u56 Z2647 56)⟩,⟨⟨(R u65 Z231 65),(R Z4854 u112 112),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1112,Z6803,Z1112,Z1112⟩,Z1986,(R u60 (R u43 Z3009 43) 60)⟩,⟨⟨(R u88 (R u80 Z387 80) 88),(R (R Z5097 u78 78) u112 112),(R u88 (R u80 Z387 80) 88),(R u88 (R u80 Z387 80) 88)⟩,⟨(R Z1328 u28 28),Z7031,(R Z1328 u28 28),(R Z1328 u28 28)⟩,Z2178,Z3462⟩,⟨⟨Z559,Z5382,Z559,Z559⟩,⟨Z1509,(R Z7453 u94 94),Z1509,Z1509⟩,(R u45 Z2334 45),Z3719⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4495 u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z972,Z6306,Z972,Z972⟩,⟨Z1856,(R Z7778 u94 94),Z1856,Z1856⟩,(R u113 Z2726 113)⟩,⟨⟨Z267,(R Z4914 u78 78),Z267,Z267⟩,⟨(R u23 Z1159 23),Z6865,(R u23 Z1159 23),(R u23 Z1159 23)⟩,Z2028,(R u128 (R u126 Z3198 126) 128)⟩,⟨⟨(R u65 Z449 65),(R Z5139 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1359 u94 94),Z7158,(R Z1359 u94 94),(R Z1359 u94 94)⟩,(R u43 Z2224 43),Z3536⟩,⟨⟨Z618,(R Z5603 u112 112),Z618,Z618⟩,⟨(R Z1541 u62 62),(R (R Z7522 u28 28) u94 94),(R Z1541 u62 62),(R Z1541 u62 62)⟩,(R u113 Z2507 113),Z3829⟩⟩,⟨⟨⟨Z158,(R Z4601 u112 112),Z158,Z158⟩,⟨(R u88 Z1021 88),(R Z6498 u94 94),(R u88 Z1021 88),(R u88 Z1021 88)⟩,Z1885,(R u56 (R u23 Z2797 23) 56)⟩,⟨⟨(R Z297 u78 78),(R Z5015 u96 96),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R (R (R u88 (R Z1252 u87 87) 88) u96 96) u120 120),Z6940,(R (R (R u88 (R Z1252 u87 87) 88) u96 96) u120 120),(R (R (R u88 (R Z1252 u87 87) 88) u96 96) u120 120)⟩,Z2054,Z3337⟩,⟨⟨Z488,(R (R Z5167 u78 78) u112 112),Z488,Z488⟩,⟨Z1400,(R (R Z7248 u28 28) u94 94),Z1400,Z1400⟩,(R u43 Z2246 43),Z3613⟩,⟨⟨Z696,(R Z5709 u96 96),Z696,Z696⟩,⟨(R u127 Z1617 127),(R Z7591 u28 28),(R u127 Z1617 127),(R u127 Z1617 127)⟩,(R u49 Z2528 49),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4146 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z5802 u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1770,(R Z7693 u28 28),Z1770,Z1770⟩,(R u113 Z2605 113)⟩,⟨⟨Z185,(R Z4759 u78 78),Z185,Z185⟩,⟨(R Z1089 u87 87),Z6658,(R Z1089 u87 87),(R Z1089 u87 87)⟩,Z1965,(R u60 Z2950 60)⟩,⟨⟨(R Z349 u87 87),(R (R Z5078 u78 78) u96 96),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1306,(R Z7004 u94 94),Z1306,Z1306⟩,(R (R Z2100 u112 112) u120 120),Z3418⟩,⟨⟨(R u43 Z530 43),(R Z5298 u112 112),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1471,(R Z7434 u28 28),Z1471,Z1471⟩,(R u45 Z2312 45),Z3680⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4236 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z927,Z6086,Z927,Z927⟩,⟨(R u107 Z1815 107),(R (R Z7739 u28 28) u94 94),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨(R u65 Z239 65),(R (R Z4863 u96 96) u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1116 u24 24),(R Z6830 u94 94),(R Z1116 u24 24),(R Z1116 u24 24)⟩,Z1991,(R u127 (R u107 Z3044 107) 127)⟩,⟨⟨(R u88 (R u80 Z393 80) 88),(R Z5118 u78 78),(R u88 (R u80 Z393 80) 88),(R u88 (R u80 Z393 80) 88)⟩,⟨Z1337,Z7078,Z1337,Z1337⟩,Z2201,Z3488⟩,⟨⟨(R Z589 u28 28),(R Z5403 u112 112),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R (R Z1517 u94 94) u125 125),(R Z7457 u94 94),(R (R Z1517 u94 94) u125 125),(R (R Z1517 u94 94) u125 125)⟩,(R u126 (R u109 Z2361 109) 126),Z3763⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4534 u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z988 u87 87),Z6334,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1863,(R Z7787 u94 94),Z1863,Z1863⟩,(R u56 Z2750 56)⟩,⟨⟨Z271,(R Z4942 u96 96),Z271,Z271⟩,⟨(R u23 Z1164 23),Z6874,(R u23 Z1164 23),(R u23 Z1164 23)⟩,Z2035,(R u128 (R u127 Z3246 127) 128)⟩,⟨⟨Z466,(R (R Z5143 u78 78) u112 112),Z466,Z466⟩,⟨(R Z1383 u28 28),Z7191,(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u107 Z2229 107),Z3542⟩,⟨⟨(R u109 Z657 109),(R Z5627 u112 112),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u23 Z1574 23),(R Z7531 u94 94),(R u23 Z1574 23),(R u23 Z1574 23)⟩,(R u113 Z2511 113),Z3842⟩⟩,⟨⟨⟨Z162,(R Z4631 u112 112),Z162,Z162⟩,⟨(R u88 Z1027 88),(R (R Z6535 u28 28) u94 94),(R u88 Z1027 88),(R u88 Z1027 88)⟩,Z1889,(R u56 Z2841 56)⟩,⟨⟨(R u23 Z308 23),(R Z5031 u112 112),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1260,(R Z6950 u94 94),Z1260,Z1260⟩,(R u56 Z2061 56),Z3357⟩,⟨⟨Z500,(R Z5198 u96 96),Z500,Z500⟩,⟨Z1408,(R Z7257 u94 94),Z1408,Z1408⟩,(R u60 (R u43 Z2250 43) 60),Z3617⟩,⟨⟨(R Z747 u16 16),(R Z5720 u112 112),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R Z7597 u94 94),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,(R u49 Z2532 49),(R Z4012 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4154 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5978,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1775,(R Z7698 u94 94),Z1775,Z1775⟩,(R u113 Z2616 113)⟩,⟨⟨Z192,(R (R Z4763 u78 78) u112 112),Z192,Z192⟩,⟨(R Z1094 u87 87),Z6758,(R Z1094 u87 87),(R Z1094 u87 87)⟩,Z1973,(R Z2971 u62 62)⟩,⟨⟨Z360,(R (R Z5083 u78 78) u112 112),Z360,Z360⟩,⟨Z1314,Z7011,Z1314,Z1314⟩,(R u109 (R u107 Z2129 107) 109),Z3436⟩,⟨⟨(R u107 Z545 107),(R Z5347 u112 112),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1487,Z7442,Z1487,Z1487⟩,(R u109 Z2322 109),Z3688⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4351 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z933,Z6182,Z933,Z933⟩,⟨(R u107 Z1828 107),(R Z7755 u28 28),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2681⟩,⟨⟨Z251,(R Z4878 u112 112),Z251,Z251⟩,⟨(R u88 Z1125 88),(R Z6842 u28 28),(R u88 Z1125 88),(R u88 Z1125 88)⟩,Z1995,(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩,⟨⟨(R u88 Z398 88),(R (R Z5122 u78 78) u112 112),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1347,Z7101,Z1347,Z1347⟩,Z2205,Z3495⟩,⟨⟨(R u80 Z597 80),(R (R Z5468 u96 96) u112 112),(R u80 Z597 80),(R u80 Z597 80)⟩,⟨Z1522,Z7474,Z1522,Z1522⟩,(R u45 (R u43 Z2395 43) 45),Z3810⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4556 u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z999,(R Z6414 u94 94),Z999,Z999⟩,⟨Z1869,Z7803,Z1869,Z1869⟩,Z2770⟩,⟨⟨Z277,(R Z4961 u112 112),Z277,Z277⟩,⟨(R (R u23 Z1170 23) u24 24),(R Z6892 u94 94),(R (R u23 Z1170 23) u24 24),(R (R u23 Z1170 23) u24 24)⟩,(R Z2044 u111 111),Z3319⟩,⟨⟨Z475,(R (R Z5151 u78 78) u96 96),Z475,Z475⟩,⟨Z1388,Z7196,Z1388,Z1388⟩,(R u107 Z2234 107),Z3564⟩,⟨⟨(R u109 Z664 109),(R Z5658 u112 112),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u23 Z1580 23),Z7541,(R u23 Z1580 23),(R u23 Z1580 23)⟩,(R u113 Z2515 113),Z3859⟩⟩,⟨⟨⟨Z167,(R Z4656 u112 112),Z167,Z167⟩,⟨(R u88 Z1032 88),(R Z6554 u28 28),(R u88 Z1032 88),(R u88 Z1032 88)⟩,(R u109 Z1924 109),(R (R u56 Z2861 56) u64 64)⟩,⟨⟨(R u23 Z317 23),(R Z5058 u78 78),(R u23 Z317 23),(R u23 Z317 23)⟩,⟨Z1279,Z6963,Z1279,Z1279⟩,(R u56 Z2065 56),Z3375⟩,⟨⟨(R Z507 u78 78),Z5247,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1412,Z7278,Z1412,Z1412⟩,(R u107 Z2272 107),Z3633⟩,⟨⟨(R u80 Z752 80),(R Z5753 u96 96),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7601 u94 94),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2552 113),(R Z4050 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4122 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z776 u111 111),(R (R Z5763 u96 96) u112 112),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7618,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2558 113)⟩,⟨⟨Z177,Z4745,Z177,Z177⟩,⟨(R u23 Z1044 23),(R Z6594 u94 94),(R u23 Z1044 23),(R u23 Z1044 23)⟩,Z1939,(R u49 Z2902 49)⟩,⟨⟨Z330,(R Z5065 u78 78),Z330,Z330⟩,⟨Z1287,(R (R Z6992 u28 28) u94 94),Z1287,Z1287⟩,Z2076,Z3393⟩,⟨⟨Z512,(R Z5268 u96 96),Z512,Z512⟩,⟨(R (R Z1461 u96 96) u124 124),(R Z7413 u28 28),(R (R Z1461 u96 96) u124 124),(R (R Z1461 u96 96) u124 124)⟩,(R u45 Z2301 45),Z3653⟩⟩,⟨⟨⟨Z35,(R Z4168 u78 78),Z35,Z35⟩,⟨Z906,Z6050,Z906,Z906⟩,⟨Z1780,Z7707,Z1780,Z1780⟩,(R u60 (R u56 Z2639 56) 60)⟩,⟨⟨(R u65 Z225 65),(R Z4833 u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1103,Z6790,Z1103,Z1103⟩,Z1982,(R u126 Z2991 126)⟩,⟨⟨(R u88 Z382 88),(R Z5094 u78 78),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1325,Z7023,Z1325,Z1325⟩,Z2175,Z3456⟩,⟨⟨(R u107 Z556 107),(R Z5373 u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1503,(R Z7449 u28 28),Z1503,Z1503⟩,(R u45 Z2330 45),Z3713⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4452 u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u23 Z954 23),Z6214,(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z1849,(R Z7772 u94 94),Z1849,Z1849⟩,(R u113 Z2714 113)⟩,⟨⟨Z262,(R (R Z4911 u78 78) u96 96),Z262,Z262⟩,⟨(R u88 Z1137 88),(R Z6851 u94 94),(R u88 Z1137 88),(R u88 Z1137 88)⟩,Z2020,(R u45 Z3125 45)⟩,⟨⟨(R u65 Z437 65),(R Z5132 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1355 u94 94),(R Z7140 u94 94),(R Z1355 u94 94),(R Z1355 u94 94)⟩,(R u43 Z2216 43),Z3527⟩,⟨⟨(R u80 Z608 80),(R Z5593 u112 112),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1531,Z7483,Z1531,Z1531⟩,(R (R (R Z2460 u16 16) u64 64) u176 176),Z3826⟩⟩,⟨⟨⟨Z139,(R (R Z4570 u96 96) u112 112),Z139,Z139⟩,⟨Z1017,Z6438,Z1017,Z1017⟩,Z1877,(R Z2783 u120 120)⟩,⟨⟨Z292,(R Z5012 u96 96),Z292,Z292⟩,⟨(R (R u88 (R Z1248 u87 87) 88) u96 96),(R Z6937 u94 94),(R (R u88 (R Z1248 u87 87) 88) u96 96),(R (R u88 (R Z1248 u87 87) 88) u96 96)⟩,Z2050,Z3326⟩,⟨⟨Z481,(R (R Z5160 u78 78) u112 112),Z481,Z481⟩,⟨Z1394,Z7240,Z1394,Z1394⟩,(R u43 Z2243 43),Z3589⟩,⟨⟨(R Z693 u16 16),(R Z5688 u112 112),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1610,Z7584,Z1610,Z1610⟩,(R u49 Z2524 49),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4140 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R u80 (R Z829 u78 78) 80) u96 96) u112 112),Z5790,(R (R (R u80 (R Z829 u78 78) 80) u96 96) u112 112),(R (R (R u80 (R Z829 u78 78) 80) u96 96) u112 112)⟩,⟨Z1756,(R (R Z7688 u28 28) u94 94),Z1756,Z1756⟩,(R u113 Z2602 113)⟩,⟨⟨Z182,(R Z4756 u78 78),Z182,Z182⟩,⟨Z1076,Z6618,Z1076,Z1076⟩,Z1959,(R Z2942 u125 125)⟩,⟨⟨Z341,(R Z5075 u78 78),Z341,Z341⟩,⟨Z1302,(R Z7001 u94 94),Z1302,Z1302⟩,(R (R Z2096 u112 112) u120 120),Z3401⟩,⟨⟨(R u43 Z522 43),(R Z5280 u112 112),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1466,Z7418,Z1466,Z1466⟩,(R u45 Z2309 45),Z3672⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4233 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z921,Z6074,Z921,Z921⟩,⟨(R u43 Z1789 43),(R (R Z7736 u28 28) u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u60 Z2648 60)⟩,⟨⟨(R u65 Z232 65),(R Z4859 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1113,(R Z6809 u94 94),Z1113,Z1113⟩,Z1988,(R u127 (R u107 Z3037 107) 127)⟩,⟨⟨(R u80 Z388 80),(R Z5115 u78 78),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R Z1330 u28 28),Z7047,(R Z1330 u28 28),(R Z1330 u28 28)⟩,Z2195,Z3463⟩,⟨⟨Z565,Z5384,Z565,Z565⟩,⟨(R (R Z1514 u94 94) u125 125),(R Z7454 u94 94),(R (R Z1514 u94 94) u125 125),(R (R Z1514 u94 94) u125 125)⟩,(R u45 Z2336 45),Z3722⟩⟩,⟨⟨⟨Z87,(R Z4496 u112 112),Z87,Z87⟩,⟨(R Z983 u87 87),(R Z6314 u94 94),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1858,(R Z7782 u94 94),Z1858,Z1858⟩,(R Z2731 u125 125)⟩,⟨⟨Z268,(R Z4915 u78 78),Z268,Z268⟩,⟨(R u23 Z1160 23),Z6869,(R u23 Z1160 23),(R u23 Z1160 23)⟩,Z2029,(R u126 (R (R Z3209 u94 94) u125 125) 126)⟩,⟨⟨Z455,(R Z5140 u78 78),Z455,Z455⟩,⟨Z1360,Z7159,Z1360,Z1360⟩,(R u43 Z2225 43),Z3538⟩,⟨⟨(R u45 Z622 45),(R Z5609 u96 96),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1544 u62 62),(R Z7523 u28 28),(R Z1544 u62 62),(R Z1544 u62 62)⟩,(R u113 Z2508 113),Z3830⟩⟩,⟨⟨⟨Z159,(R Z4603 u112 112),Z159,Z159⟩,⟨(R u88 Z1022 88),Z6502,(R u88 Z1022 88),(R u88 Z1022 88)⟩,Z1886,(R u127 Z2827 127)⟩,⟨⟨(R Z298 u78 78),(R (R Z5016 u96 96) u112 112),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R (R u88 Z1253 88) u96 96) u120 120),Z6941,(R (R (R u88 Z1253 88) u96 96) u120 120),(R (R (R u88 Z1253 88) u96 96) u120 120)⟩,(R u56 Z2055 56),Z3339⟩,⟨⟨Z489,(R Z5172 u78 78),Z489,Z489⟩,⟨Z1403,(R Z7251 u28 28),Z1403,Z1403⟩,(R u43 Z2247 43),Z3614⟩,⟨⟨(R Z697 u16 16),(R Z5710 u96 96),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R (R Z1619 u87 87) u96 96),(R Z7592 u28 28),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,(R u49 Z2529 49),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4148 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z5818 u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1771,(R Z7694 u28 28),Z1771,Z1771⟩,(R u113 Z2612 113)⟩,⟨⟨Z186,(R Z4760 u78 78),Z186,Z186⟩,⟨(R Z1090 u87 87),(R Z6722 u94 94),(R Z1090 u87 87),(R Z1090 u87 87)⟩,Z1967,(R u60 Z2960 60)⟩,⟨⟨Z353,(R Z5080 u78 78),Z353,Z353⟩,⟨Z1307,(R Z7005 u94 94),Z1307,Z1307⟩,(R (R Z2101 u112 112) u120 120),Z3432⟩,⟨⟨(R u43 Z531 43),(R Z5322 u112 112),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1472,(R Z7435 u94 94),Z1472,Z1472⟩,(R u109 Z2314 109),Z3682⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4274 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z930,Z6094,Z930,Z930⟩,⟨(R u107 Z1818 107),(R Z7743 u28 28),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R (R Z2676 u120 120) u124 124)⟩,⟨⟨Z244,Z4868,Z244,Z244⟩,⟨(R Z1119 u24 24),Z6833,(R Z1119 u24 24),(R Z1119 u24 24)⟩,Z1992,(R u107 Z3045 107)⟩,⟨⟨(R u80 Z394 80),(R Z5119 u78 78),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1341,(R Z7086 u94 94),Z1341,Z1341⟩,Z2202,Z3489⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z5438 u112 112),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R Z1518 u125 125),(R Z7458 u94 94),(R Z1518 u125 125),(R Z1518 u125 125)⟩,(R u126 (R u109 Z2363 109) 126),Z3765⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4535 u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z989,Z6350,Z989,Z989⟩,⟨Z1864,(R Z7788 u94 94),Z1864,Z1864⟩,(R Z2759 u62 62)⟩,⟨⟨Z272,Z4946,Z272,Z272⟩,⟨(R u23 Z1165 23),Z6875,(R u23 Z1165 23),(R u23 Z1165 23)⟩,Z2038,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩,⟨⟨Z470,(R (R Z5148 u78 78) u96 96),Z470,Z470⟩,⟨(R Z1384 u28 28),(R Z7192 u28 28),(R Z1384 u28 28),(R Z1384 u28 28)⟩,(R u107 Z2230 107),Z3553⟩,⟨⟨(R u109 Z659 109),(R Z5633 u112 112),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1575,(R Z7533 u94 94),Z1575,Z1575⟩,(R u113 Z2512 113),Z3848⟩⟩,⟨⟨⟨Z164,(R Z4632 u112 112),Z164,Z164⟩,⟨(R u88 Z1028 88),(R Z6542 u28 28),(R u88 Z1028 88),(R u88 Z1028 88)⟩,Z1890,(R u56 Z2843 56)⟩,⟨⟨(R u23 Z310 23),(R Z5037 u112 112),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1266,Z6954,Z1266,Z1266⟩,Z2062,Z3359⟩,⟨⟨Z501,(R Z5203 u112 112),Z501,Z501⟩,⟨Z1409,(R Z7259 u94 94),Z1409,Z1409⟩,(R u43 Z2251 43),Z3618⟩,⟨⟨(R Z748 u16 16),(R Z5727 u112 112),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),(R Z7598 u94 94),(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,(R u113 Z2549 113),(R Z4029 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4156 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5990 u28 28),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1776,(R Z7699 u94 94),Z1776,Z1776⟩,(R u113 Z2617 113)⟩,⟨⟨Z193,(R Z4779 u112 112),Z193,Z193⟩,⟨Z1095,(R Z6783 u28 28),Z1095,Z1095⟩,Z1975,(R u126 Z2978 126)⟩,⟨⟨Z366,(R Z5089 u78 78),Z366,Z366⟩,⟨Z1315,Z7012,Z1315,Z1315⟩,(R u109 (R u107 Z2139 107) 109),Z3437⟩,⟨⟨(R u107 Z547 107),(R Z5353 u96 96),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1488,(R (R Z7444 u28 28) u94 94),Z1488,Z1488⟩,(R u109 Z2324 109),Z3707⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4352 u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z934,Z6190,Z934,Z934⟩,⟨(R u107 Z1830 107),(R Z7756 u28 28),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u49 Z2682 49)⟩,⟨⟨Z255,(R Z4889 u112 112),Z255,Z255⟩,⟨Z1128,(R Z6843 u28 28),Z1128,Z1128⟩,Z1996,(R u60 (R Z3076 u28 28) 60)⟩,⟨⟨(R u88 (R u80 Z399 80) 88),(R Z5127 u78 78),(R u88 (R u80 Z399 80) 88),(R u88 (R u80 Z399 80) 88)⟩,⟨Z1348,(R Z7119 u94 94),Z1348,Z1348⟩,Z2206,Z3496⟩,⟨⟨(R u80 Z602 80),Z5475,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1524,Z7475,Z1524,Z1524⟩,(R (R Z2456 u64 64) u176 176),Z3813⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4558 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1005,Z6422,Z1005,Z1005⟩,⟨Z1870,Z7819,Z1870,Z1870⟩,(R u126 Z2777 126)⟩,⟨⟨Z283,(R Z4986 u112 112),Z283,Z283⟩,⟨(R (R u23 Z1171 23) u24 24),Z6897,(R (R u23 Z1171 23) u24 24),(R (R u23 Z1171 23) u24 24)⟩,(R Z2046 u111 111),Z3322⟩,⟨⟨Z476,(R (R (R Z5152 u78 78) u96 96) u112 112),Z476,Z476⟩,⟨Z1389,Z7200,Z1389,Z1389⟩,(R u107 Z2238 107),Z3569⟩,⟨⟨(R Z665 u78 78),(R Z5664 u96 96),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u23 Z1583 23),Z7552,(R u23 Z1583 23),(R u23 Z1583 23)⟩,(R u113 Z2517 113),Z3860⟩⟩,⟨⟨⟨Z173,(R Z4673 u112 112),Z173,Z173⟩,⟨(R u88 Z1033 88),(R Z6570 u94 94),(R u88 Z1033 88),(R u88 Z1033 88)⟩,(R u109 Z1925 109),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩,⟨⟨(R u23 Z319 23),(R Z5060 u78 78),(R u23 Z319 23),(R u23 Z319 23)⟩,⟨Z1281,Z6965,Z1281,Z1281⟩,(R u56 Z2066 56),Z3378⟩,⟨⟨(R Z508 u78 78),(R Z5248 u96 96),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1441,(R Z7401 u28 28),Z1441,Z1441⟩,(R u107 Z2277 107),Z3635⟩,⟨⟨(R u80 Z753 80),(R Z5754 u96 96),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z7602 u94 94),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u113 Z2554 113),(R Z4101 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4124 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u80 Z808 80),(R Z5768 u96 96),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1731,Z7619,Z1731,Z1731⟩,Z2574⟩,⟨⟨Z179,(R Z4752 u78 78),Z179,Z179⟩,⟨(R u23 Z1056 23),Z6606,(R u23 Z1056 23),(R u23 Z1056 23)⟩,Z1943,(R u113 Z2921 113)⟩,⟨⟨Z331,(R Z5067 u78 78),Z331,Z331⟩,⟨Z1292,(R Z6993 u28 28),Z1292,Z1292⟩,Z2079,Z3394⟩,⟨⟨(R u43 Z516 43),(R Z5269 u96 96),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R (R Z1462 u96 96) u124 124),(R Z7414 u94 94),(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,(R u45 Z2304 45),Z3654⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4170 u78 78) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z907,Z6058,Z907,Z907⟩,⟨Z1781,Z7708,Z1781,Z1781⟩,(R u60 (R u56 Z2645 56) 60)⟩,⟨⟨(R u65 Z226 65),(R Z4844 u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1104,(R Z6796 u28 28),Z1104,Z1104⟩,Z1983,(R Z2996 u124 124)⟩,⟨⟨Z383,(R Z5095 u78 78),Z383,Z383⟩,⟨Z1326,Z7024,Z1326,Z1326⟩,Z2176,Z3458⟩,⟨⟨(R u107 Z557 107),(R Z5376 u96 96),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1504,(R Z7450 u28 28),Z1504,Z1504⟩,(R u45 Z2331 45),Z3715⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4493 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z970,Z6226,Z970,Z970⟩,⟨Z1850,(R Z7776 u94 94),Z1850,Z1850⟩,(R u113 Z2719 113)⟩,⟨⟨Z264,(R Z4912 u78 78),Z264,Z264⟩,⟨Z1140,(R Z6852 u94 94),Z1140,Z1140⟩,Z2021,(R u128 (R u126 Z3195 126) 128)⟩,⟨⟨(R u65 Z440 65),(R (R Z5133 u78 78) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1356 u94 94),(R Z7141 u94 94),(R Z1356 u94 94),(R Z1356 u94 94)⟩,(R u43 Z2222 43),Z3528⟩,⟨⟨(R u80 Z610 80),(R Z5598 u96 96),(R u80 Z610 80),(R u80 Z610 80)⟩,⟨Z1533,(R Z7492 u94 94),Z1533,Z1533⟩,(R u49 Z2505 49),Z3827⟩⟩,⟨⟨⟨Z141,(R (R Z4571 u96 96) u112 112),Z141,Z141⟩,⟨Z1019,Z6442,Z1019,Z1019⟩,Z1880,Z2787⟩,⟨⟨(R Z294 u78 78),(R Z5013 u96 96),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R (R u88 (R Z1249 u87 87) 88) u96 96) u120 120),Z6938,(R (R (R u88 (R Z1249 u87 87) 88) u96 96) u120 120),(R (R (R u88 (R Z1249 u87 87) 88) u96 96) u120 120)⟩,(R u56 Z2052 56),Z3327⟩,⟨⟨Z483,(R Z5165 u78 78),Z483,Z483⟩,⟨Z1395,Z7242,Z1395,Z1395⟩,(R u43 Z2244 43),Z3591⟩,⟨⟨(R Z694 u16 16),(R Z5693 u112 112),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u127 Z1611 127),(R (R Z7588 u28 28) u94 94),(R u127 Z1611 127),(R u127 Z1611 127)⟩,(R u49 Z2525 49),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4142 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5791 u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1768,(R Z7689 u28 28),Z1768,Z1768⟩,(R u113 Z2603 113)⟩,⟨⟨Z183,(R Z4757 u78 78),Z183,Z183⟩,⟨Z1077,Z6630,Z1077,Z1077⟩,Z1962,Z2946⟩,⟨⟨Z344,(R Z5076 u78 78),Z344,Z344⟩,⟨Z1304,(R Z7002 u94 94),Z1304,Z1304⟩,(R Z2098 u120 120),Z3412⟩,⟨⟨(R u43 Z525 43),(R Z5287 u112 112),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1467,Z7419,Z1467,Z1467⟩,(R u45 Z2310 45),Z3675⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4234 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z923,Z6078,Z923,Z923⟩,⟨(R u43 Z1793 43),(R (R Z7737 u28 28) u94 94),(R u43 Z1793 43),(R u43 Z1793 43)⟩,Z2664⟩,⟨⟨(R u65 Z233 65),(R Z4860 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1114,Z6811,Z1114,Z1114⟩,Z1989,(R u107 Z3041 107)⟩,⟨⟨(R u88 Z389 88),(R Z5116 u78 78),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1335,(R Z7073 u94 94),Z1335,Z1335⟩,Z2198,Z3464⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z5385 u112 112),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R (R Z1515 u94 94) u125 125),(R Z7455 u94 94),(R (R Z1515 u94 94) u125 125),(R (R Z1515 u94 94) u125 125)⟩,(R u45 Z2338 45),Z3733⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4514 u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z984 u87 87),Z6326,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1861,(R Z7783 u94 94),Z1861,Z1861⟩,Z2734⟩,⟨⟨Z269,(R (R Z4916 u78 78) u112 112),Z269,Z269⟩,⟨(R u23 Z1161 23),Z6870,(R u23 Z1161 23),(R u23 Z1161 23)⟩,Z2032,(R u128 (R u127 Z3242 127) 128)⟩,⟨⟨Z459,(R Z5141 u78 78),Z459,Z459⟩,⟨(R Z1381 u28 28),Z7160,(R Z1381 u28 28),(R Z1381 u28 28)⟩,(R u107 Z2226 107),Z3539⟩,⟨⟨(R u45 Z628 45),(R (R Z5612 u96 96) u112 112),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1572,(R Z7525 u28 28),Z1572,Z1572⟩,(R u113 Z2509 113),Z3831⟩⟩,⟨⟨⟨Z160,(R Z4604 u112 112),Z160,Z160⟩,⟨Z1024,(R (R Z6533 u28 28) u94 94),Z1024,Z1024⟩,Z1887,(R u127 Z2830 127)⟩,⟨⟨(R Z299 u78 78),Z5023,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1254,Z6942,Z1254,Z1254⟩,(R u56 Z2057 56),Z3351⟩,⟨⟨Z495,(R (R Z5173 u78 78) u112 112),Z495,Z495⟩,⟨Z1404,(R Z7254 u28 28),Z1404,Z1404⟩,(R u60 (R u43 Z2248 43) 60),Z3615⟩,⟨⟨Z724,(R Z5711 u96 96),Z724,Z724⟩,⟨(R (R (R Z1646 u16 16) u24 24) u28 28),(R Z7593 u28 28),(R (R (R Z1646 u16 16) u24 24) u28 28),(R (R (R Z1646 u16 16) u24 24) u28 28)⟩,(R u49 Z2530 49),(R Z3978 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4150 u78 78) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5823 u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1772,(R Z7695 u28 28),Z1772,Z1772⟩,(R u113 Z2613 113)⟩,⟨⟨Z187,(R Z4761 u78 78),Z187,Z187⟩,⟨(R Z1091 u87 87),Z6724,(R Z1091 u87 87),(R Z1091 u87 87)⟩,Z1970,(R u60 Z2961 60)⟩,⟨⟨Z354,(R Z5081 u78 78),Z354,Z354⟩,⟨Z1312,(R Z7006 u94 94),Z1312,Z1312⟩,(R u45 (R u43 Z2103 43) 45),Z3433⟩,⟨⟨(R u43 Z532 43),Z5341,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1473,Z7436,Z1473,Z1473⟩,(R u109 Z2315 109),Z3684⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4296 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z931,Z6118,Z931,Z931⟩,⟨(R u107 Z1819 107),(R Z7744 u28 28),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R (R Z2679 u120 120) u124 124)⟩,⟨⟨Z247,Z4870,Z247,Z247⟩,⟨(R u88 Z1122 88),(R (R Z6839 u28 28) u94 94),(R u88 Z1122 88),(R u88 Z1122 88)⟩,Z1993,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R u88 Z395 88),(R Z5120 u78 78),(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1342,Z7089,Z1342,Z1342⟩,Z2203,Z3491⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z5449 u112 112),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1520,(R Z7459 u94 94),Z1520,Z1520⟩,(R u45 (R u43 Z2383 43) 45),Z3773⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4536 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z992,Z6406,Z992,Z992⟩,⟨Z1866,(R Z7791 u94 94),Z1866,Z1866⟩,(R u126 Z2768 126)⟩,⟨⟨Z273,(R Z4947 u112 112),Z273,Z273⟩,⟨(R u23 Z1166 23),Z6886,(R u23 Z1166 23),(R u23 Z1166 23)⟩,Z2041,Z3317⟩,⟨⟨Z471,(R (R Z5149 u78 78) u96 96),Z471,Z471⟩,⟨(R Z1385 u28 28),(R Z7193 u94 94),(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R u107 Z2232 107),Z3559⟩,⟨⟨(R u109 Z660 109),(R Z5638 u112 112),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u23 Z1577 23),(R Z7534 u94 94),(R u23 Z1577 23),(R u23 Z1577 23)⟩,(R u113 Z2513 113),Z3854⟩⟩,⟨⟨⟨Z165,(R Z4653 u112 112),Z165,Z165⟩,⟨Z1030,(R Z6546 u28 28),Z1030,Z1030⟩,(R u45 Z1892 45),(R u56 Z2846 56)⟩,⟨⟨(R u23 Z314 23),(R Z5042 u112 112),(R u23 Z314 23),(R u23 Z314 23)⟩,⟨Z1267,(R Z6961 u28 28),Z1267,Z1267⟩,(R u56 Z2063 56),Z3372⟩,⟨⟨Z505,(R Z5217 u112 112),Z505,Z505⟩,⟨Z1410,(R Z7261 u94 94),Z1410,Z1410⟩,(R u60 (R u43 Z2252 43) 60),Z3619⟩,⟨⟨(R Z749 u16 16),(R Z5733 u112 112),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R (R (R Z1650 u16 16) u24 24) u28 28) u64 64),(R Z7599 u94 94),(R (R (R (R Z1650 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1650 u16 16) u24 24) u28 28) u64 64)⟩,(R u113 Z2550 113),(R Z4031 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4158 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z883,(R Z5994 u94 94),Z883,Z883⟩,⟨Z1777,(R Z7701 u94 94),Z1777,Z1777⟩,Z2626⟩,⟨⟨(R u1 Z195 1),(R Z4789 u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1100,(R Z6784 u94 94),Z1100,Z1100⟩,Z1976,(R u126 Z2979 126)⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z5090 u78 78),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1316,Z7013,Z1316,Z1316⟩,(R u109 (R u107 Z2140 107) 109),Z3439⟩,⟨⟨(R u107 Z548 107),(R Z5358 u112 112),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1489,(R Z7445 u28 28),Z1489,Z1489⟩,(R u109 Z2326 109),Z3708⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4430 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z936,(R Z6194 u28 28),Z936,Z936⟩,⟨Z1833,(R Z7764 u28 28),Z1833,Z1833⟩,(R u49 Z2688 49)⟩,⟨⟨Z256,(R Z4905 u78 78),Z256,Z256⟩,⟨Z1131,(R Z6848 u94 94),Z1131,Z1131⟩,Z2006,(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩,⟨⟨(R u1 Z414 1),(R (R Z5128 u78 78) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1349,(R (R Z7128 u28 28) u94 94),Z1349,Z1349⟩,(R u43 Z2212 43),Z3512⟩,⟨⟨(R u80 Z603 80),(R Z5476 u112 112),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1525,Z7476,Z1525,Z1525⟩,(R (R Z2457 u16 16) u176 176),Z3816⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4560 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1014 u24 24) u28 28),Z6426,(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨Z1874,Z7833,Z1874,Z1874⟩,(R u126 Z2778 126)⟩,⟨⟨Z285,(R Z4997 u112 112),Z285,Z285⟩,⟨(R (R u23 Z1172 23) u24 24),(R Z6908 u94 94),(R (R u23 Z1172 23) u24 24),(R (R u23 Z1172 23) u24 24)⟩,(R Z2047 u111 111),Z3323⟩,⟨⟨Z477,(R Z5157 u78 78),Z477,Z477⟩,⟨Z1390,(R Z7218 u94 94),Z1390,Z1390⟩,(R u107 Z2239 107),Z3572⟩,⟨⟨Z688,(R (R Z5667 u96 96) u112 112),Z688,Z688⟩,⟨Z1584,Z7554,Z1584,Z1584⟩,(R u113 Z2519 113),Z3861⟩⟩,⟨⟨⟨Z174,(R Z4675 u112 112),Z174,Z174⟩,⟨(R u88 Z1034 88),(R Z6574 u94 94),(R u88 Z1034 88),(R u88 Z1034 88)⟩,(R u109 Z1930 109),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩,⟨⟨(R u23 Z320 23),(R Z5061 u78 78),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1283,Z6966,Z1283,Z1283⟩,Z2067,Z3380⟩,⟨⟨Z509,(R Z5253 u112 112),Z509,Z509⟩,⟨Z1442,(R Z7402 u94 94),Z1442,Z1442⟩,(R (R Z2294 u112 112) u124 124),Z3637⟩,⟨⟨(R u80 Z755 80),(R Z5755 u96 96),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z7607,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u113 Z2555 113),(R Z4102 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22998 ok22998)
