import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1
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
private def s37025 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440925) (lf 8781397866791225835556) (lf 57349)) (node (lf 106113677910161) (lf 113262784921678) (lf 106113677910161) (lf 106113677910161)) (node (lf 8412670172896167502018) (lf 1008900885806055464) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1013431976714698912) (lf 1004393985495842824) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 110511187370119) (lf 3318163) (lf 127557308317776) (lf 110511187370119)) (node (lf 11879653541) (lf 9150404794865009737744) (lf 11879653541) (lf 11879653541)) (node (lf 100344827939109294114897932) (lf 918834391085056054) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136905372803303) (lf 1004399485335765034) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 113810124955783) (lf 94568939978776) (lf 113810124955783) (lf 113810124955783)) (node (lf 132503030833297) (lf 1116987275789402136) (lf 132503030833297) (lf 132503030833297)) (node (lf 132506252353741) (lf 109963243405384) (lf 132506252353741) (lf 132506252353741)) (node (lf 1080995317913796814) (lf 7674701293364533772296) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 954862087250813074) (lf 100067638272054) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 16711590041) (lf 9150341752166807830558) (lf 16711590041) (lf 16711590041)) (node (lf 8120901705) (lf 1080976073640771660) (lf 8120901705) (lf 8120901705)) (node (lf 16712130803) (lf 129751902421006) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 7158066364012550996100) (lf 3211569) (lf 7010555472807673069606) (lf 7158066364012550996100)) (node (lf 1351843) (lf 7822104113566684741648) (lf 1351843) (lf 1351843)) (node (lf 1646665) (lf 8855256902879259574312) (lf 1646665) (lf 1646665)) (node (lf 1925315) (lf 1071933684510777356) (lf 1925315) (lf 1925315))) (node (node (lf 7379454317793767399556) (lf 3244397) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 130304007577771) (lf 7600977371862391160848) (lf 130304007577771) (lf 130304007577771)) (node (lf 100948774286038799349235726) (lf 927851485944463432) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9150666052579047833768) (lf 1071972722542493758) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 44533509398537) (lf 98966986539038) (lf 44533509398537) (lf 44533509398537)) (node (lf 133602945179827) (lf 8264961083723387158552) (lf 133602945179827) (lf 133602945179827)) (node (lf 1745107) (lf 1117015864970772576) (lf 1745107) (lf 1745107)) (node (lf 13577312605488510992432) (lf 81373255860236) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12282159251) (lf 12080930942) (lf 12282159251) (lf 12282159251)) (node (lf 1007659) (lf 918833290633904158) (lf 1007659) (lf 1007659)) (node (lf 1007699) (lf 131954281267312) (lf 1007699) (lf 1007699)) (node (lf 1121531563521933528) (lf 104463537258516) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 11074183301) (lf 3162439) (lf 8781505956480817807402) (lf 11074183301)) (node (lf 8412526037914533249156) (lf 6715371526736136437776) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 119310502109321) (lf 9150485872852442087464) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638241477) (lf 1062972117538930708) (lf 15638241477) (lf 15638241477))) (node (node (lf 5167489035) (lf 3424633) (lf 5167489035) (lf 5167489035)) (node (lf 3288686607) (lf 1080943083862753296) (lf 3288686607) (lf 3288686607)) (node (lf 53331750412365) (lf 1080980470345105492) (lf 53331750412365) (lf 53331750412365)) (node (lf 15772246187) (lf 720652915320127496) (lf 15772246187) (lf 15772246187))) (node (node (lf 97317584773261) (lf 107214464679976) (lf 97317584773261) (lf 97317584773261)) (node (lf 34638307680295) (lf 8855337958876459368472) (lf 34638307680295) (lf 34638307680295)) (node (lf 729171) (lf 9150485880549023481910) (lf 729171) (lf 729171)) (node (lf 1085497268139327664) (lf 8781505939988143390732) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 14563877013) (lf 113262583898190) (lf 14563877013) (lf 14563877013)) (node (lf 12886466742) (lf 918839887703670814) (lf 12886466742) (lf 12886466742)) (node (lf 2056347) (lf 9150666034429723279432) (lf 2056347) (lf 2056347)) (node (lf 14093884496544902398014) (lf 11141382182) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 13356032135) (lf 3490127) (lf 8781587024572645507120) (lf 13356032135)) (node (lf 26940786663433) (lf 1116987275252531216) (lf 26940786663433) (lf 26940786663433)) (node (lf 99740291179273090748661770) (lf 1008898683964227624) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15638257863) (lf 1728672) (lf 15638257863) (lf 15638257863))) (node (node (lf 1171471) (lf 878285499884830736) (lf 1171471) (lf 1171471)) (node (lf 7449403407) (lf 7527028270378879615000) (lf 7449403407) (lf 7449403407)) (node (lf 53331750363153) (lf 1116992775226589238) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507057627309) (lf 801728703729385480) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12013707411) (lf 12886310947) (lf 12013707411) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 954846692342661144) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2023635) (lf 8855446061760190873654) (lf 2023635) (lf 2023635)) (node (lf 16712114405) (lf 1071944681774759950) (lf 16712114405) (lf 16712114405))) (node (node (lf 88521357615255) (lf 918844288233209928) (lf 88521357615255) (lf 88521357615255)) (node (lf 1663171) (lf 8265069173412979130398) (lf 1663171) (lf 1663171)) (node (lf 1040479) (lf 954876379156611150) (lf 1040479) (lf 1040479)) (node (lf 3375377) (lf 1071961175657136190) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1204357) (lf 3408159) (lf 8560081973902582349860) (lf 1204357)) (node (lf 123705863905425) (lf 1080987068958376032) (lf 123705863905425) (lf 123705863905425)) (node (lf 8412670172895966150788) (lf 105565197238312) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 942115) (lf 1004407179635572744) (lf 942115) (lf 942115))) (node (node (lf 110510650499205) (lf 3473761) (lf 130857453863016) (lf 110510650499205)) (node (lf 128104447385737) (lf 927847086018904080) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912724033677) (lf 1080963977670688822) (lf 114912724033677) (lf 114912724033677)) (node (lf 128108608430249) (lf 1099000916034355242) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 927828394321764490) (lf 107215269855256) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 132504104607889) (lf 900818891721736216) (lf 132504104607889) (lf 132504104607889)) (node (lf 123709085524113) (lf 1117004869854494796) (lf 123709085524113) (lf 123709085524113)) (node (lf 131957436235982) (lf 7674728314962298044424) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1677910035) (lf 112162266964044) (lf 1677910035) (lf 1677910035)) (node (lf 16711491737) (lf 105564660285470) (lf 16711491737) (lf 16711491737)) (node (lf 14564368585) (lf 1008919579114340430) (lf 14564368585) (lf 14564368585)) (node (lf 16577781943) (lf 792721505279934484) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 4630585349) (lf 3359031) (lf 96768163708966) (lf 4630585349)) (node (lf 1351717) (lf 684626316653428752) (lf 1351717) (lf 1351717)) (node (lf 44535120453641) (lf 918839888374759464) (lf 44535120453641) (lf 44535120453641)) (node (lf 8929278100447367282850) (lf 122606285078542) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9597722763) (lf 3375473) (lf 9597722763) (lf 9597722763)) (node (lf 97318390243469) (lf 8265069165716397735952) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912858267791) (lf 1117002670294368328) (lf 114912858267791) (lf 114912858267791)) (node (lf 7315742763) (lf 14966882372) (lf 7315742763) (lf 7315742763))) (node (node (lf 10035389090457605750792) (lf 105564056305694) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1089970077883973778) (lf 900825488791502872) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1744981) (lf 136351522472056) (lf 1744981) (lf 1744981)) (node (lf 132507192107241) (lf 936836692819181580) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1253401) (lf 107215270101046) (lf 1253401) (lf 1253401)) (node (lf 516151) (lf 1080962877219536926) (lf 516151) (lf 516151)) (node (lf 1810643) (lf 8265060189303468556360) (lf 1810643) (lf 1810643)) (node (lf 1040507) (lf 114359142055956) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1006706695) (lf 3424585) (lf 8781695107665167712298) (lf 1006706695)) (node (lf 6912663591) (lf 7822176171160722800656) (lf 6912663591) (lf 6912663591)) (node (lf 8560262142083443769540) (lf 8855355982071061905448) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906676901) (lf 122606956314666) (lf 15906676901) (lf 15906676901))) (node (node (lf 95117487743115) (lf 3539321) (lf 95117487743115) (lf 95117487743115)) (node (lf 7449485351) (lf 810734804546076696) (lf 7449485351) (lf 7449485351)) (node (lf 62127843434569) (lf 1117015864433901664) (lf 62127843434569) (lf 62127843434569)) (node (lf 13429734148749317144652) (lf 8559919828922833928200) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 114910844559497) (lf 918826693899681832) (lf 114910844559497) (lf 114910844559497)) (node (lf 11437512780695877238806) (lf 8265060162915189489688) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 680007) (lf 8855355989767643299894) (lf 680007) (lf 680007)) (node (lf 16443662515) (lf 9002947933666353479692) (lf 16443662515) (lf 16443662515))) (node (node (lf 7969714099905612644488) (lf 123158187999267) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12819284126) (lf 1080969474289303582) (lf 12819284126) (lf 12819284126)) (node (lf 794717) (lf 8265069198701746569292) (lf 794717) (lf 794717)) (node (lf 3162371) (lf 1071950180540858410) (lf 3162371) (lf 3162371)))) (node (node (node (lf 40133852209159) (lf 3424597) (lf 129754184122416) (lf 40133852209159)) (node (lf 57727649128485) (lf 900818891184865296) (lf 57727649128485) (lf 57727649128485)) (node (lf 15772278987) (lf 100067639132214) (lf 15772278987) (lf 15772278987)) (node (lf 16040911015) (lf 1004399484933111844) (lf 16040911015) (lf 16040911015))) (node (node (lf 2080514063) (lf 107214464483344) (lf 2080514063) (lf 2080514063)) (node (lf 11142328850567661928462) (lf 8855193843688383250456) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 123709085573325) (lf 113262584037454) (lf 123709085573325) (lf 123709085573325)) (node (lf 8855504637150434525356) (lf 10738532360) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1677893637) (lf 109962706092067) (lf 1677893637) (lf 1677893637)) (node (lf 16711606453) (lf 9150666008041444212760) (lf 16711606453) (lf 16711606453)) (node (lf 2023623) (lf 1080963974583681078) (lf 2023623) (lf 2023623)) (node (lf 16443547861) (lf 7010528438015769264142) (lf 16443547861) (lf 16443547861))) (node (node (lf 105014166282391) (lf 1080973874818842696) (lf 105014166282391) (lf 105014166282391)) (node (lf 42336097181701) (lf 8855392005370522796062) (lf 42336097181701) (lf 42336097181701)) (node (lf 1826975) (lf 8855446078252865290324) (lf 1826975) (lf 1826975)) (node (lf 3490065) (lf 13154648132) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1204359) (lf 3522847) (lf 8781695104366632828964) (lf 1204359)) (node (lf 1008894837821472912) (lf 136352529105016) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 98531217785703672605851654) (lf 1080962877890625576) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990885) (lf 1071979315988381704) (lf 1990885) (lf 1990885))) (node (node (lf 110511187435657) (lf 3162467) (lf 110511187435657) (lf 110511187435657)) (node (lf 15637749897) (lf 1116998270368808976) (lf 15637749897) (lf 15637749897)) (node (lf 8117504253868195217548) (lf 112163072344140) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136905372803273) (lf 855780692599488560) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 9346855575561) (lf 954870333587488792) (lf 9346855575561) (lf 9346855575561)) (node (lf 1080969475564863632) (lf 1008905282778824728) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 8265082710607389065360) (lf 1080977172347093070) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 62129856946225) (lf 8781695088973470040072) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 2080563219) (lf 116561320247380) (lf 2080563219) (lf 2080563219)) (node (lf 1116992775226982552) (lf 954857689606422558) (lf 1116992775226982552) (lf 1116992775226982552)) (node (lf 16711950553) (lf 1008922877649223764) (lf 16711950553) (lf 16711950553)) (node (lf 1693419988264583272) (lf 91269397528596) (lf 1693419988264583272) (lf 1693419988264583272)))) (node (node (node (lf 4630814725) (lf 3522871) (lf 8560226090190170095654) (lf 4630814725)) (node (lf 1315106069256880132) (lf 6715326490739862650896) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 99135754527527676485877828) (lf 1080969474960392232) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047258149) (lf 1004399483456716814) (lf 7047258149) (lf 7047258149))) (node (node (lf 10403045515) (lf 3506545) (lf 10403045515) (lf 10403045515)) (node (lf 792728653582860428) (lf 8265096187314162008080) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 131405532684431) (lf 1008918478260535372) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040960235) (lf 1062977070374420584) (lf 16040960235) (lf 16040960235))) (node (node (lf 97316511015053) (lf 918841536971112478) (lf 97316511015053) (lf 97316511015053)) (node (lf 99517816152213) (lf 1008911879848591384) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974726248130400632852) (lf 954868686333313078) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192074417) (lf 8560036924712169029644) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1261056275853262868) (lf 1080963977066709046) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1040447) (lf 7379517371482252951582) (lf 1040447) (lf 1040447)) (node (lf 1827019) (lf 8265069196502723313736) (lf 1827019) (lf 1827019)) (node (lf 16443613405) (lf 792723705108496420) (lf 16443613405) (lf 16443613405)))) (node (node (node (lf 4764852231) (lf 3375437) (lf 8781451916583824146480) (lf 4764852231)) (node (lf 1035927981128999074) (lf 756683910691487760) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 8560262142083443769480) (lf 8855364989270316662824) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1892455) (lf 104464342736958) (lf 1892455) (lf 1892455))) (node (node (lf 112709673787525) (lf 3359103) (lf 112709673787525) (lf 112709673787525)) (node (lf 4228210727) (lf 8855148807692109463576) (lf 4228210727) (lf 4228210727)) (node (lf 62127843434513) (lf 136350985601144) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175177963) (lf 7010429355525432049672) (lf 16175177963) (lf 16175177963))) (node (node (lf 7674638247921714299016) (lf 1008898681950502947) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 12282388631) (lf 7822347312344609701912) (lf 12282388631) (lf 12282388631)) (node (lf 581655) (lf 8265069186607118663734) (lf 581655) (lf 581655)) (node (lf 2007157) (lf 130851279847436) (lf 2007157) (lf 2007157))) (node (node (lf 172045) (lf 131954281152547) (lf 172045) (lf 172045)) (node (lf 12953460897) (lf 8265042151815214858270) (lf 12953460897) (lf 12953460897)) (node (lf 15101305045) (lf 8855392030659290234956) (lf 15101305045) (lf 15101305045)) (node (lf 3326211) (lf 1044931881311469616) (lf 3326211) (lf 3326211)))) (node (node (node (lf 40134926016521) (lf 3424599) (lf 127556100358206) (lf 40134926016521)) (node (lf 97318121824421) (lf 1008905282241953808) (lf 97318121824421) (lf 97318121824421)) (node (lf 42336231399437) (lf 113261778665550) (lf 42336231399437) (lf 42336231399437)) (node (lf 1908841) (lf 14966620196) (lf 1908841) (lf 1908841))) (node (node (lf 2080497671) (lf 900827137522073616) (lf 2080497671) (lf 2080497671)) (node (lf 7583703057) (lf 819749700382408728) (lf 7583703057) (lf 7583703057)) (node (lf 132505178595529) (lf 136352328220792) (lf 132505178595529) (lf 132505178595529)) (node (lf 69826572574799) (lf 8781388844198808289288) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 117108257235091) (lf 123156846370912) (lf 117108257235091) (lf 117108257235091)) (node (lf 12282306713) (lf 810740302506950686) (lf 12282306713) (lf 12282306713)) (node (lf 1777753) (lf 954873085050912840) (lf 1777753) (lf 1777753)) (node (lf 9150688575524852891828) (lf 96766553096206) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 8191075032088930599054) (lf 954875284275494988) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 117111747322053) (lf 9150666011339979096094) (lf 117111747322053) (lf 117111747322053)) (node (lf 1585320401457348696) (lf 1080980467258097748) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3375385) (lf 13959954512) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1335435) (lf 3326245) (lf 6494019617145101828134) (lf 1335435)) (node (lf 1008911880453030032) (lf 810731505474273296) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 15503843527) (lf 7379517376979811090472) (lf 15503843527) (lf 15503843527)) (node (lf 1990887) (lf 122606285062156) (lf 1990887) (lf 1990887))) (node (node (lf 7379382255801213173892) (lf 3309929) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 94569476931722) (lf 8265042144118633463824) (lf 94569476931722) (lf 94569476931722)) (node (lf 8707854109071898083468) (lf 131954281644144) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9150666052579048063176) (lf 1071979318672736304) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 44531361898505) (lf 107212585287704) (lf 44531361898505) (lf 44531361898505)) (node (lf 3691405331) (lf 864791194214252568) (lf 3691405331) (lf 3691405331)) (node (lf 8855446076609772716176) (lf 1080980470881976404) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 62129722695729) (lf 7010402336126691033100) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10671562903) (lf 123158390014048) (lf 10671562903) (lf 10671562903)) (node (lf 516139) (lf 94568604221470) (lf 516139) (lf 516139)) (node (lf 16711884953) (lf 1080987068757049440) (lf 16711884953) (lf 16711884953)) (node (lf 1693419988130267224) (lf 7674638249566820237332) (lf 1693419988130267224) (lf 1693419988130267224)))) (node (node (node (lf 13221568645) (lf 3178821) (lf 7674638261661448142890) (lf 13221568645)) (node (lf 125906229502117) (lf 9150296708473952649232) (lf 125906229502117) (lf 125906229502117)) (node (lf 99135754527527676485861384) (lf 7600959370658021179432) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7852564517) (lf 1044957718626762766) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624500363) (lf 3342709) (lf 13624500363) (lf 13624500363)) (node (lf 1062944631225090188) (lf 8855446040869469945872) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8781650092566125265038) (lf 1008919577772163150) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846282987) (lf 1099008066416705644) (lf 16846282987) (lf 16846282987))) (node (node (lf 114910844559503) (lf 1080971123556745246) (lf 114910844559503) (lf 114910844559503)) (node (lf 16443154581) (lf 7527172385566955733016) (lf 16443154581) (lf 16443154581)) (node (lf 8117540287063797563540) (lf 105565331111990) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1085498367919587504) (lf 7674638245168773726220) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10268893333) (lf 109964049014856) (lf 10268893333) (lf 10268893333)) (node (lf 69823216672799) (lf 8855256897381701435422) (lf 69823216672799) (lf 69823216672799)) (node (lf 2056403) (lf 9150539933640156676168) (lf 2056403) (lf 2056403)) (node (lf 16779149532) (lf 792724804620124198) (lf 16779149532) (lf 16779149532)))) (node (node (node (lf 13355786375) (lf 3359055) (lf 8781505959779352690736) (lf 13355786375)) (node (lf 1384489) (lf 900814493138354192) (lf 1384489) (lf 1384489)) (node (lf 7181279307) (lf 9150539916047970631720) (lf 7181279307) (lf 7181279307)) (node (lf 7047274535) (lf 116012436684880) (lf 7047274535) (lf 7047274535))) (node (node (lf 918813498284261508) (lf 3473791) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7449600043) (lf 810740302104297496) (lf 7449600043) (lf 7449600043)) (node (lf 62128917192781) (lf 927841590876684342) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057823949) (lf 8781316786604770230280) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 3422724115) (lf 92369916510248) (lf 3422724115) (lf 3422724115)) (node (lf 16577454263) (lf 927825094578389016) (lf 16577454263) (lf 16577454263)) (node (lf 1777863) (lf 8265096208204882935862) (lf 1777863) (lf 1777863)) (node (lf 1675403390463279188) (lf 765699907113009166) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 1288081172555022350) (lf 136352328081528) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 581699) (lf 8265060166213724373022) (lf 581699) (lf 581699)) (node (lf 1810645) (lf 9150666036628746534988) (lf 1810645) (lf 1810645)) (node (lf 3178761) (lf 11946688562) (lf 3178761) (lf 3178761)))) (node (node (node (lf 79791760605869320014209028) (lf 3391835) (lf 127556503011396) (lf 79791760605869320014209028)) (node (lf 128104984289447) (lf 864791193677381648) (lf 128104984289447) (lf 128104984289447)) (node (lf 59928551661581) (lf 136351522848888) (lf 59928551661581) (lf 59928551661581)) (node (lf 66528037642281) (lf 1004407181648838694) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 87420906365063) (lf 1080971122617221136) (lf 87420906365063) (lf 87420906365063)) (node (lf 97318390276241) (lf 927836091439497240) (lf 97318390276241) (lf 97318390276241)) (node (lf 132505178595473) (lf 954873084245606472) (lf 132505178595473) (lf 132505178595473)) (node (lf 69826438291535) (lf 7010555456314998652936) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 117110136316053) (lf 11543756835) (lf 117110136316053) (lf 117110136316053)) (node (lf 12953493657) (lf 7527028273677414498334) (lf 12953493657) (lf 12953493657)) (node (lf 5973385241) (lf 109964048711752) (lf 5973385241) (lf 5973385241)) (node (lf 8121147447) (lf 8781505941087655018510) (lf 8121147447) (lf 8121147447))) (node (node (lf 8191210140077751713934) (lf 954876381639639118) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 117111478853765) (lf 819749701456150568) (lf 117111478853765) (lf 117111478853765)) (node (lf 123709622460577) (lf 1117024657439916144) (lf 123709622460577) (lf 123709622460577)) (node (lf 3490073) (lf 15973220462) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473693) (lf 91270471270436) (lf 77978150488493595035746308)) (node (lf 123705863954577) (lf 1008922877850550356) (lf 123705863954577) (lf 123705863954577)) (node (lf 7822338331541218279556) (lf 1116987276863143976) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1013431976446263456) (lf 1004396184519131144) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 110512261111943) (lf 3375457) (lf 129756331606096) (lf 110512261111943)) (node (lf 97318121808009) (lf 819734305474789392) (lf 97318121808009) (lf 97318121808009)) (node (lf 130306155323595) (lf 927841590339813430) (lf 130306155323595) (lf 130306155323595)) (node (lf 132506789404873) (lf 1004407181917274154) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 711647915559436422) (lf 107213927677976) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 106114751733905) (lf 94568201568280) (lf 106114751733905) (lf 106114751733905)) (node (lf 123709085556881) (lf 954875283268862028) (lf 123709085556881) (lf 123709085556881)) (node (lf 131957436268774) (lf 8560145008904202862600) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 954862087049461892) (lf 107214598996022) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12953395353) (lf 756691607272882206) (lf 12953395353) (lf 12953395353)) (node (lf 5973286937) (lf 1117004870659801164) (lf 5973286937) (lf 5973286937)) (node (lf 16712130791) (lf 130851414065166) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 872488965) (lf 3244337) (lf 7674638259462424887334) (lf 872488965)) (node (lf 1368227) (lf 8264825971336519286800) (lf 1368227) (lf 1368227)) (node (lf 57729259987013) (lf 9150404808059149271080) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925283) (lf 1071979316256817164) (lf 1925283) (lf 1925283))) (node (node (lf 1138699) (lf 3309933) (lf 1138699) (lf 1138699)) (node (lf 95119232770189) (lf 8265060158517142978576) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644900102929465358) (lf 954873083708735560) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9150666052578913616040) (lf 1071979319612260414) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 10035389073414974177288) (lf 819744752982736926) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 133602945163411) (lf 8855256894083166552088) (lf 133602945163411) (lf 133602945163411)) (node (lf 1728707) (lf 123157382938720) (lf 1728707) (lf 1728707)) (node (lf 13577312605488510795824) (lf 792721504743063564) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10671546503) (lf 12080627779) (lf 10671546503) (lf 10671546503)) (node (lf 4228276267) (lf 927840489888661534) (lf 4228276267) (lf 4228276267)) (node (lf 1007691) (lf 136352327778424) (lf 1007691) (lf 1007691)) (node (lf 2056315) (lf 7674728321559367811092) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13221666949) (lf 3342663) (lf 104465013653546) (lf 13221666949)) (node (lf 8412526040113556504708) (lf 864783497095872528) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128106595131529) (lf 900812292907139112) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241445) (lf 14161182740) (lf 15638241445) (lf 15638241445))) (node (node (lf 1140957189) (lf 3449251) (lf 1140957189) (lf 1140957189)) (node (lf 7449485355) (lf 1116971880881782800) (lf 7449485355) (lf 7449485355)) (node (lf 62127843434573) (lf 1117009267364134996) (lf 62127843434573) (lf 62127843434573)) (node (lf 1941613) (lf 6124949611188743929864) (lf 1941613) (lf 1941613))) (node (node (lf 114909770817677) (lf 105564391890984) (lf 114909770817677) (lf 114909770817677)) (node (lf 11437260579116744491030) (lf 9150485864056349065240) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 729159) (lf 900819989488533558) (lf 729159) (lf 729159)) (node (lf 7852679219) (lf 104463000387596) (lf 7852679219) (lf 7852679219))) (node (node (lf 10805780617) (lf 113262785462350) (lf 10805780617) (lf 10805780617)) (node (lf 105565935550622) (lf 927847086958428190) (lf 105565935550622) (lf 105565935550622)) (node (lf 9224371956932425629850) (lf 1080973870188331080) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14093884496544365527102) (lf 792727003643379754) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 7305658333200028598407) (lf 3539279) (lf 114361021104176) (lf 7305658333200028598407)) (node (lf 57727649128487) (lf 94567664697360) (lf 57727649128487) (lf 57727649128487)) (node (lf 13893214411) (lf 9150666016837537234984) (lf 13893214411) (lf 13893214411)) (node (lf 15638257831) (lf 1310815) (lf 15638257831) (lf 15638257831))) (node (node (lf 17043571204107) (lf 878288798419763216) (lf 17043571204107) (lf 17043571204107)) (node (lf 7449600015) (lf 7600815246673852039192) (lf 7449600015) (lf 7449600015)) (node (lf 62127843385361) (lf 100067638755382) (lf 62127843385361) (lf 62127843385361)) (node (lf 15906676941) (lf 855771899257929736) (lf 15906676941) (lf 15906676941))) (node (node (lf 7748434236364146507923) (lf 12886311075) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953510069) (lf 8855446045267516456984) (lf 12953510069) (lf 12953510069)) (node (lf 1728663) (lf 9150593966940080570422) (lf 1728663) (lf 1728663)) (node (lf 16712114389) (lf 10738581518) (lf 16712114389) (lf 16712114389))) (node (node (lf 88521357615247) (lf 927851487487967304) (lf 88521357615247) (lf 88521357615247)) (node (lf 1613893) (lf 8855364983772758523934) (lf 1613893) (lf 1613893)) (node (lf 778271) (lf 8855446074954330406990) (lf 778271) (lf 778271)) (node (lf 3408145) (lf 12751994942) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1335429) (lf 3440927) (lf 104464611000356) (lf 1335429)) (node (lf 123708011454617) (lf 1117015865977405536) (lf 123708011454617) (lf 123708011454617)) (node (lf 1630279) (lf 900818892795478056) (lf 1630279) (lf 1630279)) (node (lf 106994141370981130044981282) (lf 1044909887320645640) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110511187370117) (lf 3490145) (lf 130857722298476) (lf 110511187370117)) (node (lf 11879653513) (lf 954868683783176208) (lf 11879653513) (lf 11879653513)) (node (lf 130306155323533) (lf 1116992774689718326) (lf 130306155323533) (lf 130306155323533)) (node (lf 132506789388489) (lf 14966669354) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 927828394321764486) (lf 900827138058944536) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 864788446778294416) (lf 918833290231250968) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 132505178546321) (lf 112162266660940) (lf 132505178546321) (lf 132505178546321)) (node (lf 131407344877774) (lf 8560172030501967134728) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 2080579607) (lf 112163273736268) (lf 2080579607) (lf 2080579607)) (node (lf 864791196094234776) (lf 900814494077878302) (lf 864791196094234776) (lf 864791196094234776)) (node (lf 16711885013) (lf 1080977173152399438) (lf 16711885013) (lf 16711885013)) (node (lf 1117028513516142774) (lf 882793497827508244) (lf 1117028513516142774) (lf 1117028513516142774)))) (node (node (node (lf 2483134469) (lf 3408183) (lf 97867675353126) (lf 2483134469)) (node (lf 1315073083908046852) (lf 6198817656675055681552) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 57729259986953) (lf 927847087629516840) (lf 57729259986953) (lf 57729259986953)) (node (lf 1876069) (lf 1004392886386851854) (lf 1876069) (lf 1876069))) (node (node (lf 10403029131) (lf 3441009) (lf 10403029131) (lf 10403029131)) (node (lf 130304007577765) (lf 8855364976076177129488) (lf 130304007577765) (lf 130304007577765)) (node (lf 131405666967695) (lf 109962706534472) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449960491) (lf 1062972121565462608) (lf 7449960491) (lf 7449960491))) (node (node (lf 10035389090457605734408) (lf 105563720015902) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1089971177395601554) (lf 918839887301017624) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 64327135043605) (lf 900825490804768822) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192107217) (lf 1071944681640542220) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 13745439023113) (lf 918841538581725238) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228309023) (lf 1116991674238566430) (lf 4228309023) (lf 4228309023)) (node (lf 1810635) (lf 8855355999663247949896) (lf 1810635) (lf 1810635)) (node (lf 2056435) (lf 127553281785876) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1543577607) (lf 3457353) (lf 127554758180906) (lf 1543577607)) (node (lf 100616656707719) (lf 8264898028930557345808) (lf 100616656707719) (lf 100616656707719)) (node (lf 7969930299079227113608) (lf 9150503887250951602216) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443547845) (lf 96767761342512) (lf 16443547845) (lf 16443547845))) (node (node (lf 112709673787531) (lf 3187075) (lf 112709673787531) (lf 112709673787531)) (node (lf 4228259855) (lf 864778000074522648) (lf 4228259855) (lf 4228259855)) (node (lf 44535523123217) (lf 123156846067808) (lf 44535523123217) (lf 44535523123217)) (node (lf 1639371844329750604) (lf 76974940848136) (lf 1639371844329750604) (lf 1639371844329750604))) (node (node (lf 114910844690577) (lf 927833893154439208) (lf 114910844690577) (lf 114910844690577)) (node (lf 11437512784544503480342) (lf 8855355973274968883224) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 679959) (lf 9150503894947532996662) (lf 679959) (lf 679959)) (node (lf 16577880243) (lf 114358605185036) (lf 16577880243) (lf 16577880243))) (node (node (lf 10671579283) (lf 123158188548192) (lf 10671579283) (lf 10671579283)) (node (lf 12953575601) (lf 1116998271308333086) (lf 12953575601) (lf 12953575601)) (node (lf 6241820749) (lf 8855365009061525962828) (lf 6241820749) (lf 6241820749)) (node (lf 3227907) (lf 11409817642) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13745036271621) (lf 3473749) (lf 130853695766576) (lf 13745036271621)) (node (lf 57727112224777) (lf 918833289694380048) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893197963) (lf 12886376620) (lf 13893197963) (lf 13893197963)) (node (lf 16577781927) (lf 1004407181514620964) (lf 16577781927) (lf 16577781927))) (node (node (lf 43432789811215) (lf 878301992559493136) (lf 43432789811215) (lf 43432789811215)) (node (lf 1450033) (lf 9150341748868272947224) (lf 1450033) (lf 1450033)) (node (lf 132505178595533) (lf 116561118920788) (lf 132505178595533) (lf 132505178595533)) (node (lf 1957999) (lf 6125057697579801018376) (lf 1957999) (lf 1957999))) (node (node (lf 5704458261) (lf 112161729380387) (lf 5704458261) (lf 5704458261)) (node (lf 12953510057) (lf 1080947481909264408) (lf 12953510057) (lf 12953510057)) (node (lf 1630359) (lf 1116992771602710582) (lf 1630359) (lf 1630359)) (node (lf 16443547829) (lf 8781415869095107444750) (lf 16443547829) (lf 16443547829))) (node (node (lf 105014166282383) (lf 109964250038344) (lf 105014166282383) (lf 105014166282383)) (node (lf 97926090784102505085681668) (lf 9150539910550412492830) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1843297) (lf 9150593983432754987092) (lf 1843297) (lf 1843297)) (node (lf 3522833) (lf 1044949473497514064) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1335431) (lf 3195173) (lf 127554355527716) (lf 1335431)) (node (lf 1008911880453079192) (lf 5829855753602429288464) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 13893181639) (lf 1116991674909655080) (lf 13893181639) (lf 13893181639)) (node (lf 1876163) (lf 9127485448) (lf 1876163) (lf 1876163))) (node (node (lf 110512261177481) (lf 3228003) (lf 110512261177481) (lf 110512261177481)) (node (lf 8560081976655523119240) (lf 105562780975120) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8707800064226900869260) (lf 113262583971918) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 136905372803241) (lf 1004407182319927344) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 26939175854093) (lf 1008913529116033048) (lf 26939175854093) (lf 26939175854093)) (node (lf 1080969475564830864) (lf 1080962876816883736) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 8855378520966094717072) (lf 1117005969366122574) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 62129856913457) (lf 127552476479496) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 2080563207) (lf 123157382692899) (lf 2080563207) (lf 2080563207)) (node (lf 1116998272919339160) (lf 1008900885134966814) (lf 1116998272919339160) (lf 1116998272919339160)) (node (lf 15101272217) (lf 1080980471687282772) (lf 15101272217) (lf 15101272217)) (node (lf 1693419988264583256) (lf 7010528441314304147476) (lf 1693419988264583256) (lf 1693419988264583256)))) (node (node (node (lf 9463472261) (lf 3391803) (lf 114360350015526) (lf 9463472261)) (node (lf 99517413531813) (lf 864777999537651728) (lf 99517413531813) (lf 99517413531813)) (node (lf 99135164195684672269221896) (lf 1116998271979421736) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7315693637) (lf 855762000096509966) (lf 7315693637) (lf 7315693637))) (node (node (lf 11476787339) (lf 3178869) (lf 11476787339) (lf 11476787339)) (node (lf 1062946280693907620) (lf 8855391997673941401616) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8781650092566125297862) (lf 1080976072298594380) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846266603) (lf 1071984269629177960) (lf 16846266603) (lf 16846266603))) (node (node (lf 114908697059469) (lf 927848736225869854) (lf 114908697059469) (lf 114908697059469)) (node (lf 134702322573461) (lf 1080969473886650392) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704738771141) (lf 1008911881861857334) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507191877809) (lf 91268860657676) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10330573011789929414664) (lf 1080971125167358006) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 8523341855) (lf 7527091324072197799966) (lf 8523341855) (lf 8523341855)) (node (lf 2056415) (lf 8855365006862502707272) (lf 2056415) (lf 2056415)) (node (lf 137455329968348) (lf 855774099891798052) (lf 137455329968348) (lf 137455329968348)))) (node (node (node (lf 4765048839) (lf 3391821) (lf 7674701315354766327856) (lf 4765048839)) (node (lf 1035920284480454790) (lf 98967590404112) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8560262142083443753096) (lf 9150512894450206359592) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449944167) (lf 116011228725310) (lf 7449944167) (lf 7449944167))) (node (node (lf 112711552868493) (lf 3383707) (lf 112711552868493) (lf 112711552868493)) (node (lf 2886000655) (lf 9150296712871999160344) (lf 2886000655) (lf 2886000655)) (node (lf 53331750395977) (lf 105565331554358) (lf 53331750395977) (lf 53331750395977)) (node (lf 15906726093) (lf 7231790284410349322248) (lf 15906726093) (lf 15906726093))) (node (node (lf 7674638256168252850316) (lf 1008898681950724136) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16577388723) (lf 8265069170114444247064) (lf 16577388723) (lf 16577388723)) (node (lf 974871) (lf 8855364996966898057270) (lf 974871) (lf 974871)) (node (lf 66528306159701) (lf 7010429358823966933006) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 761869) (lf 131954281570416) (lf 761869) (lf 761869)) (node (lf 106115624206496) (lf 8855337962174994251806) (lf 106115624206496) (lf 106115624206496)) (node (lf 15101305037) (lf 9150539935839179931724) (lf 15101305037) (lf 15101305037)) (node (lf 3350935) (lf 1062946279820984368) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40134926082057) (lf 3473751) (lf 129755123646526) (lf 40134926082057)) (node (lf 11342766245) (lf 1080962876280012816) (lf 11342766245) (lf 11342766245)) (node (lf 59928820162629) (lf 116560313548884) (lf 59928820162629) (lf 59928820162629)) (node (lf 66528037642343) (lf 1004396186532397094) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5301854223) (lf 918841536031588368) (lf 5301854223) (lf 5301854223)) (node (lf 62125695639569) (lf 105564660236312) (lf 62125695639569) (lf 62125695639569)) (node (lf 114912858284177) (lf 12886376574) (lf 114912858284177) (lf 114912858284177)) (node (lf 8523751535) (lf 6494001586253917896712) (lf 8523751535) (lf 8523751535))) (node (node (lf 117110136283283) (lf 123156845822019) (lf 117110136283283) (lf 117110136283283)) (node (lf 16711606441) (lf 6715371534432717832222) (lf 16711606441) (lf 16711606441)) (node (lf 6510288981) (lf 1008916280579457096) (lf 6510288981) (lf 6510288981)) (node (lf 2023543) (lf 8781451897892126474254) (lf 2023543) (lf 2023543))) (node (node (lf 8191210140627843104918) (lf 1008918479804039244) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125907840344261) (lf 1080950780444147742) (lf 125907840344261) (lf 125907840344261)) (node (lf 1585320401457348688) (lf 1117009264277127252) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3408153) (lf 1071984265401319528) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1597579) (lf 3424553) (lf 8560054953404329705510) (lf 1597579)) (node (lf 303139) (lf 6715299469142098378768) (lf 303139) (lf 303139)) (node (lf 13893165191) (lf 7527091329569755938856) (lf 13893165191) (lf 13893165191)) (node (lf 1892547) (lf 1004393985764278284) (lf 1892547) (lf 1892547))) (node (node (lf 7379454313395251101828) (lf 3342697) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128654404575394) (lf 8855337954478412857360) (lf 128654404575394) (lf 128654404575394)) (node (lf 1695823) (lf 136352328155256) (lf 1695823) (lf 1695823)) (node (lf 9150666052579048063144) (lf 14966718512) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 26939175837705) (lf 94568603475998) (lf 26939175837705) (lf 26939175837705)) (node (lf 7717969971) (lf 7379517368183718068248) (lf 7717969971) (lf 7717969971)) (node (lf 696403) (lf 1117009267901005908) (lf 696403) (lf 696403)) (node (lf 62129722499121) (lf 720657313635139596) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10268893319) (lf 136351522775160) (lf 10268893319) (lf 10268893319)) (node (lf 1007679) (lf 819754098831573022) (lf 1007679) (lf 1007679)) (node (lf 761931) (lf 1117015865776078944) (lf 761931) (lf 761931)) (node (lf 16712114409) (lf 96766955749396) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 10000375941) (lf 3260741) (lf 96768432144426) (lf 10000375941)) (node (lf 6641602578041397330052) (lf 711647914417700880) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 110514274869385) (lf 7822320299542938452008) (lf 110514274869385) (lf 110514274869385)) (node (lf 6778560549) (lf 1071979316391034894) (lf 6778560549) (lf 6778560549))) (node (node (lf 7453250302387237781643) (lf 3252619) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1062946280693858444) (lf 9150593946049359642640) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8781650092016033906830) (lf 1080977171810222158) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943819) (lf 15972810835) (lf 16040943819) (lf 16040943819))) (node (node (lf 88520417976457) (lf 1116999920575774750) (lf 88520417976457) (lf 88520417976457)) (node (lf 134702322458773) (lf 7600959361861928157208) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834406036) (lf 7600959378354602573878) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8892402629997261095088) (lf 8781442889593360089100) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10805780631) (lf 109964250579016) (lf 10805780631) (lf 10805780631)) (node (lf 8523341855) (lf 9150404802561591132190) (lf 8523341855) (lf 8523341855)) (node (lf 1728667) (lf 954873080621727816) (lf 1728667) (lf 1728667)) (node (lf 137455329968348) (lf 855775199403425830) (lf 137455329968348) (lf 137455329968348)))) (node (node (node (lf 11208351879) (lf 3408207) (lf 104465416306736) (lf 11208351879)) (node (lf 26940786663461) (lf 954857688666898448) (lf 26940786663461) (lf 26940786663461)) (node (lf 5167996939) (lf 954855488435683368) (lf 5167996939) (lf 5167996939)) (node (lf 6912794663) (lf 122609506451536) (lf 6912794663) (lf 6912794663))) (node (node (lf 918828891648401546) (lf 3506559) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7449436175) (lf 6715371531134182948888) (lf 7449436175) (lf 7449436175)) (node (lf 53331750395921) (lf 954863188640956470) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507057823917) (lf 81372987424776) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10109185075051545919507) (lf 107213659029544) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 12282290327) (lf 8265096191712208519192) (lf 12282290327) (lf 12282290327)) (node (lf 2023641) (lf 8855392018564662329398) (lf 2023641) (lf 2023641)) (node (lf 16712114419) (lf 792721504877281294) (lf 16712114419) (lf 16712114419))) (node (node (lf 1288081174635470870) (lf 136352529645688) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 614467) (lf 9150503881753393463326) (lf 614467) (lf 614467)) (node (lf 1810637) (lf 1117004866230616140) (lf 1810637) (lf 1810637)) (node (lf 3211529) (lf 882809991307231294) (lf 3211529) (lf 3211529)))) (node (node (node (lf 84122371432583) (lf 3473755) (lf 129755526299716) (lf 84122371432583)) (node (lf 11342766217) (lf 7822239221555506102288) (lf 11342766217) (lf 11342766217)) (node (lf 100344827939109294114947140) (lf 12081004670) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129453998121) (lf 1044957720237375526) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 113809185431687) (lf 107212048416784) (lf 113809185431687) (lf 113809185431687)) (node (lf 132503030833321) (lf 954857689203769368) (lf 132503030833321) (lf 132503030833321)) (node (lf 123709085556937) (lf 1008916279774150728) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523735119) (lf 7674638242969750470664) (lf 8523735119) (lf 8523735119))) (node (node (lf 117110136283269) (lf 13087637630) (lf 117110136283269) (lf 117110136283269)) (node (lf 16711688373) (lf 7600815249972386922526) (lf 16711688373) (lf 16711688373)) (node (lf 6510288969) (lf 927853686309896268) (lf 6510288969) (lf 6510288969)) (node (lf 8523800691) (lf 104463134605326) (lf 8523800691) (lf 8523800691))) (node (node (lf 88521357598865) (lf 954876383787122766) (lf 88521357598865) (lf 88521357598865)) (node (lf 125908377247941) (lf 105564660367400) (lf 125908377247941) (lf 125908377247941)) (node (lf 1013431976714764496) (lf 1004379691844468744) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3522841) (lf 6494001601647080685604) (lf 3522841) (lf 3522841)))))) (node (node (node (node (node (lf 1106053) (lf 3522845) (lf 93469494558756) (lf 1106053)) (node (lf 123708011454623) (lf 1080980471888609364) (lf 123708011454623) (lf 123708011454623)) (node (lf 8412634141899923931268) (lf 94569275310120) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 876645) (lf 1004399483054063624) (lf 876645) (lf 876645))) (node (node (lf 84122371432581) (lf 3408225) (lf 130855843250256) (lf 84122371432581)) (node (lf 11342749833) (lf 900825488254631952) (lf 11342749833) (lf 11342749833)) (node (lf 112713566560397) (lf 954863188104085558) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506789404841) (lf 1004410480452206634) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 7600770206283894702214) (lf 107214464548888) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 132504104607913) (lf 819754098428919832) (lf 132504104607913) (lf 132504104607913)) (node (lf 132505178579089) (lf 1008918478797406284) (lf 132505178579089) (lf 132505178579089)) (node (lf 1080995317913796814) (lf 8781505937789120135176) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 954862087250813060) (lf 12886376611) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 16711688361) (lf 98967590518814) (lf 16711688361) (lf 16711688361)) (node (lf 8120901657) (lf 112163071967308) (lf 8120901657) (lf 8120901657)) (node (lf 16712130743) (lf 747685509006147604) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1409359877) (lf 3326257) (lf 8560081975002093977638) (lf 1409359877)) (node (lf 1400995) (lf 8855121781696298680336) (lf 1400995) (lf 1400995)) (node (lf 40136939708425) (lf 819747499614322728) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990851) (lf 14161117196) (lf 1990851) (lf 1990851))) (node (node (lf 1006739467) (lf 3342701) (lf 1006739467) (lf 1006739467)) (node (lf 130303739125925) (lf 8855355968876922372112) (lf 130303739125925) (lf 130303739125925)) (node (lf 100949364644900102929432590) (lf 1008916279237279816) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449976939) (lf 14966833214) (lf 7449976939) (lf 7449976939))) (node (node (lf 82209907429028706310520840) (lf 878301993499017246) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 819754100241744018) (lf 9150404799263056248856) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1990867) (lf 1117024661063794800) (lf 1990867) (lf 1990867)) (node (lf 13577312605488242360368) (lf 855771899526365196) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12282224791) (lf 13087703166) (lf 12282224791) (lf 12282224791)) (node (lf 1414197357364789290) (lf 954862087652933662) (lf 1414197357364789290) (lf 1414197357364789290)) (node (lf 12765696389844770111562) (lf 7600977402648716738632) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 8523833459) (lf 107762072190996) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 13221798021) (lf 3375433) (lf 107763548586026) (lf 13221798021)) (node (lf 1368103) (lf 7379454313390888255504) (lf 1368103) (lf 1368103)) (node (lf 128107668971721) (lf 7600977385056530694184) (lf 128107668971721) (lf 128107668971721)) (node (lf 16443613413) (lf 14966489108) (lf 16443613413) (lf 16443613413))) (node (node (lf 5167521805) (lf 3473785) (lf 5167521805) (lf 5167521805)) (node (lf 4228259879) (lf 6198817661073102192664) (lf 4228259879) (lf 4228259879)) (node (lf 44535523155985) (lf 116559776301140) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129722712141) (lf 7010393326728413020168) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 97317584773257) (lf 107215269986344) (lf 97317584773257) (lf 97317584773257)) (node (lf 11437512784544503578662) (lf 900803496814116888) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 974937) (lf 7822338321638029361206) (lf 974937) (lf 974937)) (node (lf 16577896691) (lf 7674728317161321299980) (lf 16577896691) (lf 16577896691))) (node (node (lf 14563942553) (lf 116561118781524) (lf 14563942553) (lf 14563942553)) (node (lf 12886466718) (lf 954868684722700318) (lf 12886466718) (lf 12886466718)) (node (lf 6510321749) (lf 1117002667207360584) (lf 6510321749) (lf 6510321749)) (node (lf 14093884494345342271550) (lf 855777398426681386) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 1122313) (lf 3375445) (lf 8781695110963702595632) (lf 1122313)) (node (lf 57727112241161) (lf 819754097892048912) (lf 57727112241161) (lf 57727112241161)) (node (lf 15772262603) (lf 1080956278002286632) (lf 15772262603) (lf 15772262603)) (node (lf 16577847527) (lf 1826976) (lf 16577847527) (lf 16577847527))) (node (node (lf 43431850270731) (lf 94567663951888) (lf 43431850270731) (lf 43431850270731)) (node (lf 11142328850567661961254) (lf 7822176175558769311768) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 62128917192721) (lf 109964049154120) (lf 62128917192721) (lf 62128917192721)) (node (lf 15906676909) (lf 936836692550746120) (lf 15906676909) (lf 15906676909))) (node (node (lf 1220629) (lf 12886310979) (lf 1220629) (lf 1220629)) (node (lf 12282405033) (lf 9150593950447406153752) (lf 12282405033) (lf 12282405033)) (node (lf 1827015) (lf 1008906380545622070) (lf 1827015) (lf 1827015)) (node (lf 16712114357) (lf 90169483231246) (lf 16712114357) (lf 16712114357))) (node (node (lf 105014166282395) (lf 954873085252239432) (lf 105014166282395) (lf 105014166282395)) (node (lf 46734412161093) (lf 9150512888952648220702) (lf 46734412161093) (lf 46734412161093)) (node (lf 1843423) (lf 9150593980134220103758) (lf 1843423) (lf 1843423)) (node (lf 3440913) (lf 936856485370658884) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1597573) (lf 3473695) (lf 8560226089090658467876) (lf 1597573)) (node (lf 123708011454609) (lf 123158389571680) (lf 123708011454609) (lf 123708011454609)) (node (lf 5302198343) (lf 918833291304992808) (lf 5302198343) (lf 5302198343)) (node (lf 1892581) (lf 1044957718224109576) (lf 1892581) (lf 1892581))) (node (node (lf 110512261111941) (lf 3514795) (lf 110512261111941) (lf 110512261111941)) (node (lf 15637815465) (lf 1008911879311720464) (lf 15637815465) (lf 15637815465)) (node (lf 130305886822541) (lf 100067101884470) (lf 130305886822541) (lf 130305886822541)) (node (lf 132506789388457) (lf 1004400585250062384) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 927828394254614662) (lf 918841536568459288) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1080969475564863656) (lf 927840489486008344) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 132506252353681) (lf 954876382780489806) (lf 132506252353681) (lf 132506252353681)) (node (lf 1974385) (lf 8560226073697495678984) (lf 1974385) (lf 1974385))) (node (node (lf 1677910023) (lf 113261778591822) (lf 1677910023) (lf 1677910023)) (node (lf 1116998272919437480) (lf 918828892587393054) (lf 1116998272919437480) (lf 1116998272919437480)) (node (lf 14564368537) (lf 1117005970171428942) (lf 14564368537) (lf 14564368537)) (node (lf 2039929) (lf 10738630676) (lf 2039929) (lf 2039929)))) (node (node (node (lf 4630618117) (lf 3424567) (lf 8781505954281794551846) (lf 4630618117)) (node (lf 1315106069458231330) (lf 774706006990241808) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 57729259970569) (lf 954868685393788968) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315726437) (lf 1004393985898496014) (lf 7315726437) (lf 7315726437))) (node (node (lf 11476770955) (lf 3457393) (lf 11476770955) (lf 11476770955)) (node (lf 130304007577741) (lf 9150512881256066826256) (lf 130304007577741) (lf 130304007577741)) (node (lf 113813078204559) (lf 927853684967718988) (lf 113813078204559) (lf 113813078204559)) (node (lf 7181262891) (lf 1071979320820219984) (lf 7181262891) (lf 7181262891))) (node (node (lf 79724190736521) (lf 107215269904414) (lf 79724190736521) (lf 79724190736521)) (node (lf 12148170917) (lf 927847086555775000) (lf 12148170917) (lf 12148170917)) (node (lf 102762974726248130400632900) (lf 918839889314283574) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192107185) (lf 10738565132) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1261021641035644936) (lf 927848737836482614) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 8523341879) (lf 98966650732574) (lf 8523341879) (lf 8523341879)) (node (lf 2056413) (lf 9150503904843137646664) (lf 2056413) (lf 2056413)) (node (lf 2056427) (lf 129752305074196) (lf 2056427) (lf 2056427)))) (node (node (node (lf 2617319431) (lf 3244363) (lf 129753781469226) (lf 2617319431)) (node (lf 127005875314855) (lf 8855193839290336739344) (lf 127005875314855) (lf 127005875314855)) (node (lf 8560226109437932765320) (lf 918826691416653864) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443547813) (lf 96767761440816) (lf 16443547813) (lf 16443547813))) (node (node (lf 112711552835723) (lf 3219847) (lf 112711552835723) (lf 112711552835723)) (node (lf 7449600049) (lf 7822131139562495524888) (lf 7449600049) (lf 7449600049)) (node (lf 62128917192783) (lf 1117024660526923888) (lf 62128917192783) (lf 62128917192783)) (node (lf 1639370194860933196) (lf 720654014831771656) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 6493974569610265067656) (lf 927848736896958504) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 93696104730988573316399126) (lf 9150503878454858579992) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 778311) (lf 918834387998048310) (lf 778311) (lf 778311)) (node (lf 16846315699) (lf 127552744914956) (lf 16846315699) (lf 16846315699))) (node (node (lf 10671579275) (lf 123158187999299) (lf 10671579275) (lf 10671579275)) (node (lf 12953575585) (lf 105563720499230) (lf 12953575585) (lf 12953575585)) (node (lf 761941) (lf 9150512914241415659596) (lf 761941) (lf 761941)) (node (lf 3252619) (lf 855780696961564720) (lf 3252619) (lf 3252619)))) (node (node (node (lf 22541666230281) (lf 3539285) (lf 107764890763326) (lf 22541666230281)) (node (lf 57727649128457) (lf 927840488949137424) (lf 57727649128457) (lf 57727649128457)) (node (lf 8634004080183119200394) (lf 109963243782216) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15503777959) (lf 1044957720103157796) (lf 15503777959) (lf 15503777959))) (node (node (lf 5301739535) (lf 105564056190992) (lf 5301739535) (lf 5301739535)) (node (lf 3288670225) (lf 756688308737998872) (lf 3288670225) (lf 3288670225)) (node (lf 114912858316945) (lf 123158188687456) (lf 114912858316945) (lf 114912858316945)) (node (lf 69826572574827) (lf 6493992579054663139336) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 5704425477) (lf 113261241024547) (lf 5704425477) (lf 5704425477)) (node (lf 12953510041) (lf 1116976278928293912) (lf 12953510041) (lf 12953510041)) (node (lf 2023575) (lf 918844288031883336) (lf 2023575) (lf 2023575)) (node (lf 16443416757) (lf 7010555459613533536270) (lf 16443416757) (lf 16443416757))) (node (node (lf 105014032031887) (lf 927853686511222860) (lf 105014032031887) (lf 105014032031887)) (node (lf 97926681079912863791333380) (lf 954849990877544478) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12986944728738600517712) (lf 1008922873220038740) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3358995) (lf 1062963872007028816) (lf 3358995) (lf 3358995))))) (node (node (node (node (lf 1597575) (lf 3227941) (lf 129753378816036) (lf 1597575)) (node (lf 1008911880453079184) (lf 6198790635077291409424) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15503794375) (lf 98967321821224) (lf 15503794375) (lf 15503794375)) (node (lf 1876131) (lf 14966390792) (lf 1876131) (lf 1876131))) (node (node (lf 110512261243017) (lf 3309923) (lf 110512261243017) (lf 110512261243017)) (node (lf 1400875) (lf 7527172381168909221904) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132620) (lf 116561118855252) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132506789159081) (lf 936845485086998576) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 44531361898509) (lf 1080971123154092056) (lf 44531361898509) (lf 44531361898509)) (node (lf 8855301943827363070096) (lf 1116991673835913240) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 8855446076609906966672) (lf 113261778288718) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 62129856716849) (lf 130851011411976) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3691241495) (lf 123157383241824) (lf 3691241495) (lf 3691241495)) (node (lf 1116998272785121432) (lf 1080958479173025822) (lf 1116998272785121432) (lf 1116998272785121432)) (node (lf 16711885001) (lf 1117009268706312276) (lf 16711885001) (lf 16711885001)) (node (lf 13872496543863466164312) (lf 93468420816916) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 10000343173) (lf 3350935) (lf 8781695105466144456742) (lf 10000343173)) (node (lf 95119098552453) (lf 7822131135164449013776) (lf 95119098552453) (lf 95119098552453)) (node (lf 99135754527523827993837576) (lf 105564391587880) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7315693605) (lf 1004407180038225934) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624270987) (lf 3195253) (lf 13624270987) (lf 13624270987)) (node (lf 8707655931444491223180) (lf 9150539902853831098384) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8191291231262545068174) (lf 1117004869317623884) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15906726091) (lf 15571083368) (lf 15906726091) (lf 15906726091))) (node (node (lf 97316511015049) (lf 954870333990141982) (lf 97316511015049) (lf 97316511015049)) (node (lf 12148056213) (lf 1116998270905679896) (lf 12148056213) (lf 12148056213)) (node (lf 134704470204565) (lf 1080969475899916342) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507057856721) (lf 7010528436916257636364) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1261056275853262856) (lf 1116999922186387510) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 4228309023) (lf 7600878300367170224158) (lf 4228309023) (lf 4228309023)) (node (lf 1826971) (lf 9150512912042392404040) (lf 1826971) (lf 1826971)) (node (lf 16779215084) (lf 936838893184614436) (lf 16779215084) (lf 16779215084)))) (node (node (node (lf 9597689991) (lf 3440973) (lf 8560145030894435418160) (lf 9597689991)) (node (lf 8486322021408760414342) (lf 819749699845537808) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1663051) (lf 927833890671411240) (lf 1663051) (lf 1663051)) (node (lf 7986815079) (lf 104464342835262) (lf 7986815079) (lf 7986815079))) (node (node (lf 112711552835717) (lf 3408255) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449436199) (lf 711652312464211992) (lf 7449436199) (lf 7449436199)) (node (lf 62127843418185) (lf 900819993112412214) (lf 62127843418185) (lf 62127843418185)) (node (lf 15906726061) (lf 7674512142180183867400) (lf 15906726061) (lf 15906726061))) (node (node (lf 7674638256168252850312) (lf 1116985077504344104) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12819292327) (lf 8855364980474223640600) (lf 12819292327) (lf 12819292327)) (node (lf 103367511432038938879508502) (lf 9150512902146787754038) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 66528306045013) (lf 7674512145478718750734) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 156136825323532) (lf 131954281152579) (lf 156136825323532) (lf 156136825323532)) (node (lf 1597507) (lf 9150485867354883948574) (lf 1597507) (lf 1597507)) (node (lf 1843421) (lf 954875279644983372) (lf 1843421) (lf 1843421)) (node (lf 3514795) (lf 1071953479075741744) (lf 3514795) (lf 3514795)))) (node (node (node (lf 79791760605864921497911300) (lf 3490135) (lf 130854635290686) (lf 79791760605864921497911300)) (node (lf 128104447402149) (lf 1116991673299042320) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535388872717) (lf 123157383315552) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129454227529) (lf 1004399485067329574) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 87420906365067) (lf 954870333050617872) (lf 87420906365067) (lf 87420906365067)) (node (lf 1369155862660448272) (lf 900814493675225112) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 132506252353743) (lf 918844287226576968) (lf 132506252353743) (lf 132506252353743)) (node (lf 7584211023) (lf 8560036922513145774088) (lf 7584211023) (lf 7584211023))) (node (node (lf 99516071190661) (lf 123158389948512) (lf 99516071190661) (lf 99516071190661)) (node (lf 16711606425) (lf 864783498035396638) (lf 16711606425) (lf 16711606425)) (node (lf 5973385289) (lf 1080973874617516104) (lf 5973385289) (lf 5973385289)) (node (lf 8121147507) (lf 7231979438893234110478) (lf 8121147507) (lf 8121147507))) (node (node (lf 8191210140627843104910) (lf 112158642372643) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 112713432342661) (lf 1116979577463177246) (lf 112713432342661) (lf 112713432342661)) (node (lf 1585320401457315920) (lf 1080987064327864416) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3424537) (lf 15570567272) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1335443) (lf 3457321) (lf 93469628776486) (lf 1335443)) (node (lf 319523) (lf 864774701002719248) (lf 319523) (lf 319523)) (node (lf 15503777927) (lf 7600878305864728363048) (lf 15503777927) (lf 15503777927)) (node (lf 1892515) (lf 1004399483322499084) (lf 1892515) (lf 1892515))) (node (node (lf 7379454317793297612932) (lf 3391851) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 128654337392778) (lf 9150485859658302554128) (lf 128654337392778) (lf 128654337392778)) (node (lf 61028197556295) (lf 12886311038) (lf 61028197556295) (lf 61028197556295)) (node (lf 8855486620552901755048) (lf 1044951124778221630) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 44531361882121) (lf 107213927727134) (lf 44531361882121) (lf 44531361882121)) (node (lf 11289920813158002606098) (lf 7527091320773662916632) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 942163) (lf 116560313172052) (lf 942163) (lf 942163)) (node (lf 62129454063665) (lf 6567707499954620760076) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12282175639) (lf 136352529547384) (lf 12282175639) (lf 12282175639)) (node (lf 417835) (lf 105565197156382) (lf 417835) (lf 417835)) (node (lf 1007709) (lf 123158188245088) (lf 1007709) (lf 1007709)) (node (lf 16712114393) (lf 7674701299961603538964) (lf 16712114393) (lf 16712114393)))) (node (node (node (lf 11074117765) (lf 3293509) (lf 97867943788586) (lf 11074117765)) (node (lf 8412526040113757855906) (lf 774711504548462608) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 128107132035269) (lf 8265042157312772997160) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906709733) (lf 14966439950) (lf 15906709733) (lf 15906709733))) (node (node (lf 1155085) (lf 3375481) (lf 1155085) (lf 1155085)) (node (lf 3288686631) (lf 1008885489824694288) (lf 3288686631) (lf 3288686631)) (node (lf 1712209) (lf 1117005968829251662) (lf 1712209) (lf 1712209)) (node (lf 16040943787) (lf 15973736558) (lf 16040943787) (lf 16040943787))) (node (node (lf 97316510998665) (lf 107212987940894) (lf 97316510998665) (lf 97316510998665)) (node (lf 1098977826827436180) (lf 7822320290746845429784) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9002984002601856041108) (lf 8265042165009354391606) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1085498367919390896) (lf 96766418878476) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10805780629) (lf 112163072270412) (lf 10805780629) (lf 10805780629)) (node (lf 106115691372703) (lf 819742002056183838) (lf 106115691372703) (lf 106115691372703)) (node (lf 2056395) (lf 8855446071655795523656) (lf 2056395) (lf 2056395)) (node (lf 16376496348) (lf 936839992696242214) (lf 16376496348) (lf 16376496348)))) (node (node (node (lf 13355835527) (lf 3440975) (lf 8560226095687728234544) (lf 13355835527)) (node (lf 22542605918217) (lf 1008900884195442704) (lf 22542605918217) (lf 22542605918217)) (node (lf 7181295691) (lf 8855446054063609479208) (lf 7181295691) (lf 7181295691)) (node (lf 16040927463) (lf 130856850292846) (lf 16040927463) (lf 16040927463))) (node (node (lf 918828891447050372) (lf 3539327) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4228177935) (lf 864783497632743448) (lf 4228177935) (lf 4228177935)) (node (lf 62127843418129) (lf 1008906384169500726) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175177933) (lf 765699906710355976) (lf 16175177933) (lf 16175177933))) (node (node (lf 10134659219) (lf 12081004707) (lf 10134659219) (lf 10134659219)) (node (lf 16577388711) (lf 8855392002071987912728) (lf 16577388711) (lf 16577388711)) (node (lf 1777815) (lf 9150539923744552026166) (lf 1777815) (lf 1777815)) (node (lf 16443662549) (lf 855771899660582926) (lf 16443662549) (lf 16443662549))) (node (node (lf 1288081174635470862) (lf 12886237310) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1614019) (lf 918821193858514974) (lf 1614019) (lf 1614019)) (node (lf 794719) (lf 8855392031758801862734) (lf 794719) (lf 794719)) (node (lf 3293449) (lf 936853186835775550) (lf 3293449) (lf 3293449)))) (node (node (node (lf 92918464454791) (lf 3490139) (lf 130855037943876) (lf 92918464454791)) (node (lf 15637749927) (lf 8264961079325340647440) (lf 15637749927) (lf 15637749927)) (node (lf 100344237589254090412032012) (lf 105565331488822) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 66527500509225) (lf 1071979318001647654) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 113810124972175) (lf 878288798956634136) (lf 113810124972175) (lf 113810124972175)) (node (lf 106114751766673) (lf 1008900884732313624) (lf 106114751766673) (lf 106114751766673)) (node (lf 132505178579145) (lf 1080973873812209736) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192090831) (lf 8560081958509419560968) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 810731505810817156) (lf 100067638165539) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12148088985) (lf 8264898036627138740254) (lf 12148088985) (lf 12148088985)) (node (lf 8120967257) (lf 954875284074168396) (lf 8120967257) (lf 8120967257)) (node (lf 8523800679) (lf 8781587005880947834894) (lf 8523800679) (lf 8523800679))) (node (node (lf 106113677910169) (lf 1008919579315667022) (lf 106113677910169) (lf 106113677910169)) (node (lf 117111747289221) (lf 900814494748966952) (lf 117111747289221) (lf 117111747289221)) (node (lf 8302034753247350751392) (lf 1004380791356112904) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3375389) (lf 7674593222366639472676) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 1138821) (lf 3359007) (lf 7674638258362913259556) (lf 1138821)) (node (lf 106113677861009) (lf 116561319805012) (lf 106113677861009) (lf 106113677861009)) (node (lf 8412670170696942895236) (lf 819754099502661672) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 942187) (lf 855758701561626632) (lf 942187) (lf 942187))) (node (node (lf 92918464454789) (lf 3440993) (lf 129757942218856) (lf 92918464454789)) (node (lf 15637749925) (lf 918839886764146704) (lf 15637749925) (lf 15637749925)) (node (lf 130306155323589) (lf 1008906383632629814) (lf 130306155323589) (lf 130306155323589)) (node (lf 136904835915977) (lf 1071979318270083114) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 927820697673220230) (lf 105564056256536) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 132503030800529) (lf 105565197107224) (lf 132503030800529) (lf 132503030800529)) (node (lf 132506252353737) (lf 1080976072835465292) (lf 132506252353737) (lf 132506252353737)) (node (lf 131957436268750) (lf 104462731952136) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 1237015) (lf 13087801524) (lf 1237015) (lf 1237015)) (node (lf 16711688345) (lf 819749700785061918) (lf 16711688345) (lf 16711688345)) (node (lf 15101272277) (lf 954876383585796174) (lf 15101272277) (lf 15101272277)) (node (lf 16577880247) (lf 765699907515662356) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 2483101701) (lf 3309875) (lf 8781442903887011250214) (lf 2483101701)) (node (lf 1466531) (lf 9150269686876188377104) (lf 1466531) (lf 1466531)) (node (lf 57729796874311) (lf 900825489865244712) (lf 57729796874311) (lf 57729796874311)) (node (lf 1990819) (lf 14966423564) (lf 1990819) (lf 1990819))) (node (node (lf 5033271307) (lf 3285391) (lf 5033271307) (lf 5033271307)) (node (lf 130303739125901) (lf 918813497277120528) (lf 130303739125901) (lf 130303739125901)) (node (lf 100949364644899552838074382) (lf 1080973873275338824) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7315742795) (lf 1062972120760156228) (lf 7315742795) (lf 7315742795))) (node (node (lf 10035389090457605750796) (lf 105563719753758) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1089971177462849698) (lf 819738703521300504) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 1728659) (lf 131953475960944) (lf 1728659) (lf 1728659)) (node (lf 13577312604388730732592) (lf 882793497290637324) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12282159239) (lf 105565331415094) (lf 12282159239) (lf 12282159239)) (node (lf 1564735) (lf 1008905283181477918) (lf 1564735) (lf 1564735)) (node (lf 1827037) (lf 7822338331533634011208) (lf 1827037) (lf 1827037)) (node (lf 8523833451) (lf 8560226080294565445652) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 7231862348606289805445) (lf 3408201) (lf 114360618450986) (lf 7231862348606289805445)) (node (lf 3691323431) (lf 7600815242275805528080) (lf 3691323431) (lf 3691323431)) (node (lf 128107132035209) (lf 8265060171711282511912) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906676933) (lf 122606687879206) (lf 15906676933) (lf 15906676933))) (node (node (lf 9887797105876965343236) (lf 3506553) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3288653839) (lf 774706007527112728) (lf 3288653839) (lf 3288653839)) (node (lf 53331750412361) (lf 1080987067414872160) (lf 53331750412361) (lf 53331750412361)) (node (lf 1639371844329750628) (lf 7674476113383164837896) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 114909770817673) (lf 900827139132686376) (lf 114909770817673) (lf 114909770817673)) (node (lf 11437512784544503578646) (lf 7822338305145354944536) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 729111) (lf 8265060179407863906358) (lf 729111) (lf 729111)) (node (lf 16846332147) (lf 107761535320076) (lf 16846332147) (lf 16846332147))) (node (node (lf 14563877001) (lf 116561320345684) (lf 14563877001) (lf 14563877001)) (node (lf 105565935550622) (lf 1008911880251244574) (lf 105565935550622) (lf 105565935550622)) (node (lf 6510321741) (lf 7822347340931912024140) (lf 6510321741) (lf 6510321741)) (node (lf 115457101795695841518534718) (lf 936842191719497770) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13745036271623) (lf 3391829) (lf 127555160834096) (lf 13745036271623)) (node (lf 26940786647049) (lf 105565197041680) (lf 26940786647049) (lf 26940786647049)) (node (lf 13758980235) (lf 1116985075021316136) (lf 13758980235) (lf 13758980235)) (node (lf 16040911047) (lf 1004393987374891044) (lf 16040911047) (lf 16040911047))) (node (node (lf 43431850270727) (lf 98966986424336) (lf 43431850270727) (lf 43431850270727)) (node (lf 11142328850567661961230) (lf 8264898033328603856920) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 114912858317001) (lf 112163072409676) (lf 114912858317001) (lf 114912858317001)) (node (lf 15906480301) (lf 1044923083607834632) (lf 15906480301) (lf 15906480301))) (node (node (lf 1677893651) (lf 13087801516) (lf 1677893651) (lf 1677893651)) (node (lf 12282405017) (lf 1008889887871205400) (lf 12282405017) (lf 12282405017)) (node (lf 1826967) (lf 9150666024534118629430) (lf 1826967) (lf 1826967)) (node (lf 136905641074869) (lf 8781397854696597929998) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 88521357582479) (lf 1008916280780783688) (lf 88521357582479) (lf 88521357582479)) (node (lf 55530505183301) (lf 8265096195010743402526) (lf 55530505183301) (lf 55530505183301)) (node (lf 1827023) (lf 1117005965742243918) (lf 1827023) (lf 1827023)) (node (lf 3457297) (lf 1044942876427747396) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1138823) (lf 3490079) (lf 114360215797796) (lf 1138823)) (node (lf 864779649745617040) (lf 131954482593904) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 6912811079) (lf 1008905283852566568) (lf 6912811079) (lf 6912811079)) (node (lf 1925349) (lf 1062972116733624328) (lf 1925349) (lf 1925349))) (node (node (lf 92919001391241) (lf 3539297) (lf 92919001391241) (lf 92919001391241)) (node (lf 128104984289417) (lf 1080969473349779472) (lf 128104984289417) (lf 128104984289417)) (node (lf 8707854109071898132676) (lf 109964049088584) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 128108474212521) (lf 855780691794182192) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1187857) (lf 927848735823216664) (lf 1187857) (lf 1187857)) (node (lf 1080961228892078224) (lf 954862087250280472) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 8855446076609906966728) (lf 1008919578309034062) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 62129856946281) (lf 114358336749576) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3691192343) (lf 113262785364046) (lf 3691192343) (lf 3691192343)) (node (lf 1116998272919437464) (lf 927836091842150430) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 15101272265) (lf 113262583595086) (lf 15101272265) (lf 15101272265)) (node (lf 13872496543863466164312) (lf 6494001592850987663380) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 2483200005) (lf 3506487) (lf 104464745218086) (lf 2483200005)) (node (lf 10773348921001831055364) (lf 810734804009205776) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 57729796874249) (lf 1008911880922333224) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852597349) (lf 1004396184921784334) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624254603) (lf 3482023) (lf 13624254603) (lf 13624254603)) (node (lf 130303739076749) (lf 927820696531877904) (lf 130303739076749) (lf 130303739076749)) (node (lf 131405532717199) (lf 954875282731991116) (lf 131405532717199) (lf 131405532717199)) (node (lf 109412288176133265261412394) (lf 14966980688) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 88520417992845) (lf 900827138461597726) (lf 88520417992845) (lf 88520417992845)) (node (lf 12148170901) (lf 954868684320047128) (lf 12148170901) (lf 12148170901)) (node (lf 102762089264516544363790356) (lf 927847088569040950) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192074449) (lf 7010510422517748121612) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10330573011789929414664) (lf 1008913531129298998) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 516127) (lf 864791194616905758) (lf 516127) (lf 516127)) (node (lf 1810587) (lf 7822347338732888768584) (lf 1810587) (lf 1810587)) (node (lf 16846332141) (lf 130851816718356) (lf 16846332141) (lf 16846332141)))) (node (node (node (lf 4764803079) (lf 3342667) (lf 130853293113386) (lf 4764803079)) (node (lf 819747502366670982) (lf 9150341744470226436112) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 8560262138234951729288) (lf 8265069178910537269288) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15369543845) (lf 122607358967856) (lf 15369543845) (lf 15369543845))) (node (node (lf 95117487743109) (lf 3416479) (lf 95117487743109) (lf 95117487743109)) (node (lf 7449485327) (lf 8264852997332330070040) (lf 7449485327) (lf 7449485327)) (node (lf 53331750412305) (lf 131952939090032) (lf 53331750412305) (lf 53331750412305)) (node (lf 1639371844329701452) (lf 7010402333927667777544) (lf 1639371844329701452) (lf 1639371844329701452))) (node (node (lf 7674566190327676371080) (lf 954870334661230632) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12819292339) (lf 918817895323631640) (lf 12819292339) (lf 12819292339)) (node (lf 974919) (lf 7822347328837284118582) (lf 974919) (lf 974919)) (node (lf 9224480056519836713138) (lf 129751768203276) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 86871821664394) (lf 123158390112352) (lf 86871821664394) (lf 86871821664394)) (node (lf 106115691323553) (lf 7822320294045380313118) (lf 106115691323553) (lf 106115691323553)) (node (lf 761933) (lf 8265096220299510841420) (lf 761933) (lf 761933)) (node (lf 3293443) (lf 936845490254381104) (lf 3293443) (lf 3293443)))) (node (node (node (lf 40133852274697) (lf 3359063) (lf 8781587032269226901566) (lf 40133852274697)) (node (lf 10920940892388331929608) (lf 954862086713409552) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 1679437) (lf 112162267037772) (lf 1679437) (lf 1679437)) (node (lf 9076870068535266164902) (lf 1071979317867429924) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 2080497675) (lf 107215269789712) (lf 2080497675) (lf 2080497675)) (node (lf 7583703081) (lf 98967590469656) (lf 7583703081) (lf 7583703081)) (node (lf 123709085573321) (lf 131954281709680) (lf 123709085573321) (lf 123709085573321)) (node (lf 69826572574823) (lf 8560027915313891016712) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 99516071190675) (lf 123156845821987) (lf 99516071190675) (lf 99516071190675)) (node (lf 16711688375) (lf 774711505487986718) (lf 16711688375) (lf 16711688375)) (node (lf 9076798002143725928598) (lf 927851487286640712) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 134705544077493) (lf 8781442890692871716878) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 105014031999119) (lf 954875282128011340) (lf 105014031999119) (lf 105014031999119)) (node (lf 97926681115941660810297348) (lf 1008893186406088734) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 12986944728738600517712) (lf 9150666041026793046100) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3391763) (lf 1071971071261786192) (lf 3391763) (lf 3391763))))) (node (node (node (node (lf 1204363) (lf 3309861) (lf 130852890460196) (lf 1204363)) (node (lf 8265006124671624741008) (lf 774702708455309328) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 13490512007) (lf 864791195287994408) (lf 13490512007) (lf 13490512007)) (node (lf 1925351) (lf 1004380791624548364) (lf 1925351) (lf 1925351))) (node (node (lf 6198790635083801870468) (lf 3342691) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 876587) (lf 7822320286348798918672) (lf 876587) (lf 876587)) (node (lf 8707854107422429315212) (lf 123158188621920) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136904835670185) (lf 1044957720908464176) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 26939175854089) (lf 1116999920173121560) (lf 26939175854089) (lf 26939175854089)) (node (lf 1466419) (lf 98966248079384) (lf 1466419) (lf 1466419)) (node (lf 8855446076609906933904) (lf 1008922876843917396) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 62129722695761) (lf 720654015100207116) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10268893331) (lf 123157382692931) (lf 10268893331) (lf 10268893331)) (node (lf 516147) (lf 1116987276192055326) (lf 516147) (lf 516147)) (node (lf 14564270233) (lf 116561118478420) (lf 14564270233) (lf 14564270233)) (node (lf 1693419988264484952) (lf 7010555462912068419604) (lf 1693419988264484952) (lf 1693419988264484952)))) (node (node (node (lf 11074084997) (lf 3547567) (lf 129753513033766) (lf 11074084997)) (node (lf 125905692598437) (lf 8855148803294062952464) (lf 125905692598437) (lf 125905692598437)) (node (lf 99135754527527676485877768) (lf 7527172394363048755240) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7852564549) (lf 1004417075643023374) (lf 7852564549) (lf 7852564549))) (node (node (lf 11476885643) (lf 3277173) (lf 11476885643) (lf 11476885643)) (node (lf 1062946280693907596) (lf 954842294296150032) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8781650092566125297806) (lf 112161729790028) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15906726059) (lf 1071986468652433516) (lf 15906726059) (lf 15906726059))) (node (node (lf 114909770817679) (lf 1008913529518686238) (lf 114909770817679) (lf 114909770817679)) (node (lf 16443154597) (lf 105563317846040) (lf 16443154597) (lf 16443154597)) (node (lf 9003002018649834406084) (lf 1116998272918945846) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1085498367919587536) (lf 7010555458514021908492) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1261056275853246472) (lf 107214598553654) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 8523341879) (lf 7822239229252087496734) (lf 8523341879) (lf 8523341879)) (node (lf 1728715) (lf 8855392028460266979400) (lf 1728715) (lf 1728715)) (node (lf 16779215068) (lf 11007164452) (lf 16779215068) (lf 16779215068)))) (node (node (node (lf 11208302727) (lf 3457357) (lf 8707718983484380266544) (lf 11208302727)) (node (lf 1035927981061849222) (lf 105564660170768) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5302231115) (lf 8265096200508301541416) (lf 5302231115) (lf 5302231115)) (node (lf 7047274567) (lf 122608298491966) (lf 7047274567) (lf 7047274567))) (node (node (lf 774698310208405636) (lf 3441023) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4228210703) (lf 774711505085333528) (lf 4228210703) (lf 4228210703)) (node (lf 44535388905489) (lf 918834391621926966) (lf 44535388905489) (lf 44535388905489)) (node (lf 16175177957) (lf 8559955857719852957704) (lf 16175177957) (lf 16175177957))) (node (node (lf 7674638256168252833928) (lf 1116999921246863400) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819292311) (lf 9150512885654113337368) (lf 12819292311) (lf 12819292311)) (node (lf 1827033) (lf 927841587252805686) (lf 1827033) (lf 1827033)) (node (lf 1675405039932162148) (lf 747685508603494414) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 1302559) (lf 131954483134576) (lf 1302559) (lf 1302559)) (node (lf 565315) (lf 7822338308443889827870) (lf 565315) (lf 565315)) (node (lf 14832804045) (lf 8855446073854818779212) (lf 14832804045) (lf 14832804045)) (node (lf 3547567) (lf 11812470832) (lf 3547567) (lf 3547567)))) (node (node (node (lf 79791760605869320014209030) (lf 3359067) (lf 114362363281476) (lf 79791760605869320014209030)) (node (lf 11879653543) (lf 98965711208464) (lf 11879653543) (lf 11879653543)) (node (lf 59928820162573) (lf 131953476337776) (lf 59928820162573) (lf 59928820162573)) (node (lf 66528037642313) (lf 1004400584578973734) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 113809185431691) (lf 1008913528579162128) (lf 113809185431691) (lf 113809185431691)) (node (lf 106114751766697) (lf 918828892184739864) (lf 106114751766697) (lf 106114751766697)) (node (lf 123709085573265) (lf 927851486481334344) (lf 123709085573265) (lf 123709085573265)) (node (lf 69826438324303) (lf 8781397851398063046664) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 117108257235077) (lf 136350985551907) (lf 117108257235077) (lf 117108257235077)) (node (lf 12953493673) (lf 7379454321087469649950) (lf 12953493673) (lf 12953493673)) (node (lf 8120901717) (lf 1117002671636545608) (lf 8120901717) (lf 8120901717)) (node (lf 8523817079) (lf 7674701296663068655630) (lf 8523817079) (lf 8523817079))) (node (node (lf 8191210140627843072142) (lf 112163273293900) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 125908377215173) (lf 98967590600744) (lf 125908377215173) (lf 125908377215173)) (node (lf 123709890896033) (lf 1117015861346893920) (lf 123709890896033) (lf 123709890896033)) (node (lf 3473689) (lf 15839002732) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1597587) (lf 3457327) (lf 6567833615037838524454) (lf 1597587)) (node (lf 417827) (lf 7526956208386795044880) (lf 417827) (lf 417827)) (node (lf 8486430125394151096454) (lf 8264961092519480180776) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990891) (lf 882782498349154316) (lf 1990891) (lf 1990891))) (node (node (lf 7379454317793767399558) (lf 3178861) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 97318390292621) (lf 900799098767605776) (lf 97318390292621) (lf 97318390292621)) (node (lf 100949364644900102929465414) (lf 918844286689706056) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9150634525732254580904) (lf 1044957721847988286) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 44533509398541) (lf 98966649987102) (lf 44533509398541) (lf 44533509398541)) (node (lf 100617462112403) (lf 7822239225953552613400) (lf 100617462112403) (lf 100617462112403)) (node (lf 679955) (lf 1080987067951743072) (lf 679955) (lf 679955)) (node (lf 13577312605488510992464) (lf 7674512144379207122956) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10671546515) (lf 12080627747) (lf 10671546515) (lf 10671546515)) (node (lf 1007667) (lf 900818892124389406) (lf 1007667) (lf 1007667)) (node (lf 680011) (lf 1117024661869101168) (lf 680011) (lf 680011)) (node (lf 16712016089) (lf 8781505944386189901844) (lf 16712016089) (lf 16712016089)))) (node (node (node (lf 13221601413) (lf 3342661) (lf 7674701312056231444522) (lf 13221601413)) (node (lf 8412490009117514285188) (lf 810740301567426576) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 114912455598217) (lf 8855337967672552390696) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443580645) (lf 1004396185324437524) (lf 16443580645) (lf 16443580645))) (node (node (lf 1140957195) (lf 3408249) (lf 1140957195) (lf 1140957195)) (node (lf 4228259883) (lf 9150666003643397701648) (lf 4228259883) (lf 4228259883)) (node (lf 44535523156041) (lf 1008922876307046484) (lf 44535523156041) (lf 44535523156041)) (node (lf 16846250155) (lf 5239505895649074839560) (lf 16846250155) (lf 16846250155))) (node (node (lf 114908697043081) (lf 98967322124328) (lf 114908697043081) (lf 114908697043081)) (node (lf 1499191) (lf 8265042148516679974936) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 8855337975369133785142) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1085498367650955440) (lf 7674701295563557027852) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10268876937) (lf 112163273834572) (lf 10268876937) (lf 10268876937)) (node (lf 105565935550622) (lf 900825489194156062) (lf 105565935550622) (lf 105565935550622)) (node (lf 1663131) (lf 9150593976835685220424) (lf 1663131) (lf 1663131)) (node (lf 14093884496544902529118) (lf 1071947981517602854) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 11208417415) (lf 3457359) (lf 8707800048277673082928) (lf 11208417415)) (node (lf 57727112241189) (lf 1080958478233501712) (lf 57727112241189) (lf 57727112241189)) (node (lf 5302214667) (lf 9150593959243499175976) (lf 5302214667) (lf 5302214667)) (node (lf 16577798375) (lf 1310803) (lf 16577798375) (lf 16577798375))) (node (node (lf 918828891648401540) (lf 13087801379) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7449600039) (lf 7379454317788934766616) (lf 7449600039) (lf 7449600039)) (node (lf 62128917192777) (lf 1080963978207559734) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175177901) (lf 792721504474628104) (lf 16175177901) (lf 16175177901))) (node (node (lf 10403094675) (lf 13087703212) (lf 10403094675) (lf 10403094675)) (node (lf 105015642841255) (lf 9150539907251877609496) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728711) (lf 954863185017077814) (lf 1728711) (lf 1728711)) (node (lf 16443662517) (lf 936836692953399310) (lf 16443662517) (lf 16443662517))) (node (node (lf 10551960982613777367054) (lf 13087801470) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1630403) (lf 7822347315643144585246) (lf 1630403) (lf 1630403)) (node (lf 778319) (lf 9150539936938691559502) (lf 778319) (lf 778319)) (node (lf 3244301) (lf 1044939577892864062) (lf 3244301) (lf 3244301)))) (node (node (node (lf 110510650499207) (lf 3539291) (lf 8781695128555888640080) (lf 110510650499207)) (node (lf 128104447402121) (lf 8855256889685120040976) (lf 128104447402121) (lf 128104447402121)) (node (lf 100344827939109294114947084) (lf 900819992575541302) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 108807456308923179341512744) (lf 14966636582) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 113810124955787) (lf 878294296514854936) (lf 113810124955787) (lf 113810124955787)) (node (lf 132504104607917) (lf 1080958478770372632) (lf 132504104607917) (lf 132504104607917)) (node (lf 114912724066449) (lf 1117002670831239240) (lf 114912724066449) (lf 114912724066449)) (node (lf 132507192058063) (lf 96766150443016) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 954846693886673028) (lf 100067639058486) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 16711590057) (lf 8855193846986918133790) (lf 16711590057) (lf 16711590057)) (node (lf 6510288921) (lf 1008918479602712652) (lf 6510288921) (lf 6510288921)) (node (lf 8523800631) (lf 8781695092272004923406) (lf 8523800631) (lf 8523800631))) (node (node (lf 123705863954585) (lf 1117005970372755534) (lf 123705863954585) (lf 123705863954585)) (node (lf 125908377182341) (lf 954857690277511208) (lf 125908377182341) (lf 125908377182341)) (node (lf 1013431976714764448) (lf 1004392885984198664) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3391773) (lf 8560036937906308562980) (lf 3391773) (lf 3391773)))))))
set_option maxRecDepth 524288 in
private def p37025 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x163c2fd4ad791b2217e457885e947b1b742828494901f2fe48e18bfb147a2dbc8e98c0104162b5c6029181180616140ca85e30772426c403880f11a622343f888db036245643d191d6947b46046018779040208140fe8a3d18022b5c2ee857d0b9217c40c7888b110e464444688c302ca05ac46387f517fe1e4c0da85210ea201bc5fe85892341476e03781b4a3af05ac5fb8bff239f1db42ec87b6a3872fe48e18b6f0bc606548eb857123b630042c9858715ae2ffc0b581b1239e1fc28edc57123a3178c8e851d982d606c28ebd1d3180244e62f29138a3ab036c0628f2ca3a7178c8c08c030afa47462e485f11106473e4698807239b0ed484d51cb8afa17242f851c98de21c7a8e1d18118062fe43bc91c30ae2472460085930b0e2b5c5ff818f0b9a05ac0d891470fe21d4446988d10baa1edc60287a3232f17848cb51c997f215c48c08c030b9230148e3c5dd0ef21ea41d687c122c217c28e2c50d0c01470e6028bf9238a470c60051c58bc24604601857d0b9217c444188d311a20edc2f0918118061de43d487c0a38717a489c51c182f214ea8dfc581237b19dc3cb51bb8bc20eec8aa45ed8af6137c2f651b981fa430a34ec6630d393b960378ee4a36f424401051b58e0e39728d9c4f9097146c62a78436a35f174c28085faa35b01bc0d751ab8bc21dfc8cb51a98da21eb43d951a78c8608f28d2c1cb0041468e2bd84e10bdd44c62909130a343176429d519f8b92455a8cec6f30e4944862909120a337455c0c5888f03b6204641b8810a333174c28185fca32f0edc3e051958b821eda8c9c8c3105946462e4857f22ae463e0d8918d910e462e46187f4a3131e0c3c08628a30f15543f888d310dd46160c783ab230545962ee85ef1106234c0c583af22c9459e8b38806a30715fc2ee80a103b546065fd837b17ed45fe07e84b4a2fb14842eb853aa2f7148429d517987e214da8bbc0bd029945d62908536a2e7223444550b382c20c92050d0b30361027e04f8005014145c62ea87b6a2df178c07481dea2db1bac392516b80de10ca8b4c5e3075e076a8a1c5e12285459e4698882a2cb201c0ed51638bd20ef40d281f2a28717c444188d3100e23448a15149839a03d40f851478af2146c8a34831906e20c2433d14910cd4586441915f91a623428aec11103a9456e2ed86dd0f7145662f0877f07721f028abc57f0be1455637987c2a27f179489f5153882611428a8c0c500de3b028a7c439229b219c8a5c8cf108d21a64618868a293233c46a51478a6206c48a2c867119e1fca8a1c1db0aa61f028a0c867119e202289fc591227144f607581288ec31d6c3b08628a277223440747ff919e1ffa89cc5d50bfd44de0328128a26b222c44688c6a267201c46987fca1ef179487b51318bb2162c29d512f881a10ca896c1cd03e508be018822ea257175c1f885388cdb11ac85e466b8cda19ac2b751118d7a1c0a86ac2230cda4442030c22321aa0d742b7866d00c143561118251071a1e0c86a5129918e449e44687f881bf18f434d40db81b6001c06f51258d6e0a6a199c2270665448e35882b8866705841998892a243174429d406180c2094a41ec8811079447e20a8450a23b00ec0be511b8d521b32363c70f0d8d194e3878652a233105c0105117843618e411646c78d4a1b1a88ac5890add444e0218535030544460308254a1ab19b42b748b9808643523e9c7d31171443e2ed87b6a21b187c38147c98f92000a885c6bf0b8544262c4853a8ff706d43ebc7d70ff5194e35286530d8e227e305889f119622423dac7b50b5a1ef2883c1a9041d10261ee8408a20b01842b748b78cba1a6a453c8a7116d440e02d8252a203093c128800f0c2e0a72452c7d31149225e11080450c9e090235ac60b0fa6225a359c6b30d6a170a87fc3dd008a193c202449987ba01143278406892712642d58492a1fb0884022864f047d43ee45088159176205287cc635005e08c2449c74906511f363e688930c1543de2e885870bf943d63f090f391a6201a878c65d0d3143be32387b28217155440588c310e10426084800f021543b653a8b1500de33fa875c0b90b8543a605986b705392f4e33486b10e151a8e3518b7717aa19e45e950e7918a4396457884aa1c717942c785090bf92dfe5cf8bab0cee2ea2351c6a3170219dc5bf46a38cf619f45f846a18d46183435050e185e2326286fc5e50a42161c2b74eef84c6096c77750dd8bca16442ff50db8bca13a423184b4a17f179c85f50d98d761c0286bd0a903f2114e0e68020889b114c2ac844ca1ab0f7429a864b08111aee35d86b90b85434e44290d1919e219a05dc1cd0175433e2e6852f219b0754865c8692193230c40050c78b9207542f790c58ffe233c442486188ae11f23eac7d510c1430e2f3841308c6139c25a50c18bca13bc85fc413097142f620990bb8bca13bc25a50b98bca13ec2e985faa16f118c24747098d7a0a72383c7090c2e1c1a85ac1b52167201c46987f0a163178c3d481dd215f1f04856c80f111a236a855c7890c5142a60cf81cb03f1429e36986e30c5142960628126a1471b543728628a14326744cd8628a13f16143c9509d8bba15cc2e285f0a13706540ed50998b8e136c23e50978bba13942bf85f4a12b171c2ee84db212715fc2f65091815602bc2e1508f843608ba846c03b01b1) (ReplayFast.packedGroup 6 0x163c95050b98b1e42e2854c5e921514afe0cb81c8a4c3135c93052bd813e1a8477e52bb817a04aa0fcc5e903f14a3e94781b0a57310542b752b7882613cc2285265899a499492352b5831e424e2bf85dd036a463484952b388c612523fdc7fb111d460e0c59182a563452401052af8066025a956c6190d354aae0c7834aa40b14843b49204a5531ddc64e45378cfa14da953c65f0d3d1ef636b876b0f794a962f384130add45262f49148a547115405e8494a54317942e984fb0bf94a7e2f286eb0de2324c20984ef096616ac2fe52098bba4822947c18f18f9489e1798724a35f02f4248519f908e1fcc0d78551031610dc5c484e3244d455e2f291aea297103443084332296214a445c2ed0255212e8a684308feb17748ab888b110e223446188c70fea492a3fcc5dd233d14de29080730b0a4a3c2a9854f036a1fdc3fc88af111a212c46384350f320f8c3a88536980b30143ca529d81ea4a6e07c8020a4971614039867d24954a66226844b0c7e198434d5297917a201e469880723994a56048844a8be317742f852938a1602440e4856b08a14a463bc8792a51f14842c2867d251a1e5c2a888c5118e22bc446884b0ff210d40d683e302ca14e2946c58500e619f4945c1b522521e5a944c463250f174c274848ea50b178c0c581daa34f08848d3528382ca06b2940c16522f549fe3d687ab0c5149f62d785c10f7521264618848a4db46340d648378c521d843c087a0900b20dc40251c58baa4712925d257036948960cc81fb01220722901c5d516dd3bde25f8cb09d971e5c45e88d191a6178446887c0905344d43cb4315901e48944148c970bca17542c885fb1d96326490190b90a12324406d8a57062a3bda901c80f191e492c9128c9d24da2bcc2c1818f240649ee3f8927991a623448d54ecba44a20a464b85910baa17942fd924b15e6203c5b7850d0a02323c52b809f1922036c03980c51d9520a64079225249620a293bc5dd233e49d6441927391a62344938c7a922a920a664e882924db49b463e526f8dba1ed2936c36918d520a64148af2a4d7234c4689155876217848aa51ab8f5246aa92fc5c922871ea41d991430a8e1514857524ba44a0e046355235a46a295a912c80f1936492c579858524be325c9128c9d1936479e2f087a90eee1e5c8f388bca38b179410191c4a4bf327457991e98bba1ea43bb91e9233d492e92f8b891936203c9358c970baa48949258c9ca4ab01c492a524b99360ecc3bb924b216149ae5c485c9193a49a62be87a90766450a8bfc5e9082613cc8bf52678ef21e5a92fd25f1939499607e8c92a4c70bb41238fb8a4c319f403883e5087147062c691c0a3c3216442249678f5217848f04963897a17a44b1896709a6131c6488c930dba03f423181f1096a12540e581cd08360344010452f8a3614ba92fd221192e479464d51eb8f5217848f543f78a6e45e41fb86e8a4bb1434107525b8b9a49660b59146a4af154c3cb482d9016230c41691fca4ab484c094884911861f9283cc3e520f1494e2068436a4a321643f04ef785e63bda927c5cf23ad493610490e2a497164c2f2880f0bfe17ec1048a5701d6324c27784f50d42326418a82f320cd47668ec81b1197e05948d0c58b234149261f28430a48f136426f84cd1922323c8618c928f9f000c44087cea48b17248cdc5e3233547063b691c0a487062c0d84bfd8a4217645fe52418122142c0aa523f817a054291ec06d036948ee53180c5196d48e652a80c5190148de1778724a137178c1dc909aa46b324406d80c509b63ca28ead1d5192148ce0e4819d071947362f191cca463165c048815702aa02a406e803f0076112c917c56b039148b621b922ba1ca1fda907c7970de2483c4624ef7818a3cf23f5c8370fd53bc67888ef104be3bda42cc8d310b1487e036807115e948762f08777243d06de90e8724835b06dc2a381aca4531d9463552278406295a912c5d50cf219f464c8b6f191d488e1db91fca44317548c0c5e503fe460290fc6f30e4a1f1490ed15f1151486e27e8492a34314848d05219899e17242ee8457242a1f843f388d3115e216444484a10a8617ba90bc5470a8a0d2a8bcc52122f1485606284c5024d44ae290912aa42719f42c08071081a132c21b5211807e035a907c725115b22bc456520d8bb61b743d9520b8f061a043d05209831e4642903c6790f2d48161fb8536a40706c40da816502d601cc6358c95191e442629085d90eda44228d0c763234148062bc91d8a38314842ec91c090531dfc1db8247105147fe17690209053063c2bf834b1052234c3f881b102ca44c60b58c6b192a1d9489851fd848e0d2a8fdc4f1217d47e617491f791b2207e457881ea3eb062c8f9c7a9076642be2f090ae97ef16145fb51f18b9e0314864c7f5219207528f7cc050f2547b63a887b6a3d717c48f4c88323cf234c46891e082e705ec0b98020a3cb15f42ee85c90be2220c46988d10eee478e3d491e187621f028efc677086d47762ec87baa3af03140ea51d38ea21ed25fdc17100412fde0d891290f25203e5fd880f06c62fda8d8d1b10f1d42be85781da8a7714843b6853aa38717948c0c5930bfd45662f291c4980b434445f4c03810a01ec0104833919e20ca600c8d310512ffe8af88bc90df234c437855497fb163429d4bf98ea21e4a5b7c5e50a0e)) (q (ReplayFast.packedGroup 6 0x1bd4252522d8f520eac857522388ae12828dec0231fe125962f790d30a6125860cf81628fa716140b2816b192a17643b686c70a7e16241f18c8f086610e42068677192613e464c402380461f4c5799165193616144b082030a12143427b8b89191e3264649818b0cee103491681b492c30c545798c970b9248fa451c39f1069008e3e98af322ca326c2c280230bee080c28185090a1a13dc2fc8b891922323c64c8c930316115c206804b192a1b1c0d887f110b2127c3788c9c8d8f05948bd81ab8eda31aa025c5cf02d6488a011c7d315e6459464d8585062a096464b85dd0b924b444418885110e434442980690a96154c0d5804b0312232c6358023191e1b1c64a85d90eda46f464c84f90a0a324c6488457106a1e8c3db46c78b921614297842d24ad008e011810f12ca258421084ff00ea32443ec80c10f9101a6968888723162124442884f110621642e4858512ca258490081b1192a05940b4816725e617646358c990eda142c27c85050a7e323c6498c9107c601a4206886108ae0304218847b093e1f3c45186c690eb1f3c43a453b8b0e14ea3e9d2ff0fa6459464d820317122bcc0c5858525d206d297fcc9715e617243e98315247f48fc84947d38fa64b9610192e517114bf6942913b11b64bee37987c4a5cb4b94579818b25d2480297cc5d525df163c2fd52e98fe245a687991688fa70c5457987d3247f063c63e8e9586ca31aa3e9c31525d20c1c38692ef192a2bcc64b92d1110e462c42988830b92177403291651936161408782590362059491f8c6b191e1f4c9754825885621ba3e9c7790b0a427c3cb862f085621bc28e8e950eb20bd43e98824a5d34bbc64a8af3192e01948b28c9b25d2326297bc64108094ba696888872316214c442884f110621642e4858525e606c42a885530f261e5c3a886710cee4ba464783e30b1245e495b8c911926115c23d92f58e1e127a979c5d90b0a059496d8c6b191e1db42c4917aa5df2bcc64b92d1110e462c97752f18d2a1132977cc6b15e60c5490092ed831e4bae1b28c7ca4af462c429858524ae4802974c6710cee113464752e7a28a06ba972d2df19294b86970878ea5bf17442c385faa47f0c1c442884f110621642c48695256e44ac228844d1926324420583e308ae128423e80e1247d4b6e42992db25be0f8c971c7510a7d4b862a78430a5bf19dc3cc52dda1e6220c2fa52db9092214c33b843125b3153c3cb52d78b0a17d296acc9308ae1bd424f52d388ae127a968c5c925894b3e8ba917b02f61012966caf30afe172496288872597462c947c31515e60dcc947529380861012930d18b0361495637983b70f89435e2c5816521ae45ea911c3e50a5e21b43eb9200a397063c90051c7831645a28d9d18b2401120e24185c2a347174c2fd51918de2127a8b2c31506fe31aa892c641080144062098448a1f346343fc50d78ece31aa867c035007214e2863c1a700b215ba858c1a1004107662ef81d887ef14841fb4eef89964952469c5dd2321233e2f490d6919b146c86748cb8bba431a461c597252523062ba926091771dfc91148b58afe4592457c57d238d22761d990b09137179c8d948958bba468a117c63b045d22462ee91ca911b089488046c78c5a1b1a440c225224921fe1308eee90fb086c87c41dd8bc607722fac5dd0be90c7610f831c87db0f5c1f643ef87ae0fba1f5c3d707d508b610d822c8463086c11844a18bbe1282298c51b0a6114b628d852c8be717742f947c18bc21f0243dc5e303b1077e2f181de8f8717843e147bf8bc21efa3e3c5e10f8d129e2ef84a6894b177c252449f8bbe127a251c5df094508ae10d822a90e322344384841911a21023f4c88d0fd11f2e45d87ca90f3233445a4813919a204a42bc8af10ad1f9e45787e6903b22bc40e48439186210a40dc8c31035214e46188c08d5f233c357484d919e21323e8c8cf0fa1213e4678852906b234c427415b91a6056a3f7c8350fdd1fb641a87ec90ef20d444d483f906a20fa3eec8810fb9182e465860a8823232c20847c991961f22357c89d0d5d182e448860a90eb225430545a590fe1692439c87b0b4921c643e85a4909f21dc2d2484d90f216922aac8730aa9210e4388554908321d42aa4461909a11823f7c84f08c1104642084108fdb210c208415b8fda056a3e8c7ef02b5000e3e880028f971f2c00152c98eee47ca2f6c5dd0bd94b1e0ca81db8bc6076a962c57f0bdf17742f751798b12175c8bc47c58bc21f1284fc779213d48162ec9204a33317948cc52258b2e4892896c5e922594b0e1069158a167089c85951038446440a874c22521d1224e11388928e13089438442438442090a120c221048110061ee8400880f0f74203474f8a4a1d3a0b1c52702c508f6110823c847f088411f423b844208ea12ac22304a9095e11182568533089414c46018bca18022ffc5e50bfd17f62f285fc8bf717942fd42538446094a128c22304a1093e111824e8a7f148429f45398a4214e229ec5210a7911b61f0846c88070f7420152c181564232202c3dd080912d62f384b48c071794301441f87be107a14ec22505390a6e112829a896f179c25b44b38bce12ca25cc5e7097112ee2f384ba8653089c194432b844e0caa192c22706490c9e113832683ef17a40fb41f18bd207c20f9c5e903e507d62f481f4a543) (q (ReplayFast.packedGroup 6 0x10ca63ec0e9024517e63a8852c8623008c52b8af3062212f463e92d5191e01bc2c182190bee17e428084f51922324c06285cf22960f8c1f292cb19294cd62c187510a7e0f8c99a8432a62316f424b52d598fa0c4401185070431093612687890cdd48a601c8098a39303840fc519f81da048a63ec311097a008c52b8af319324cdc2fb85f9239232449148c9b0b0a31f464a85cf018a1b1c0ea88030ffe215c96a8c9309de323c0378677233d4b5643083e3259706ac8ba52a981d221ea908c18b0b0a115c075887b10162034429918b10be06c425081650a9e43365fc917a98fb2bcc9148c9b0b0a472464893371932008c52b80c502d631f4647806f0cee484263ecaf3266e05ac0118a572392324406283112452326c95485cb0b0a17dc2778c7d0ea243342984c7d9932324c579831518d60d9463e87b7031e4d2c947d33d240148a68e48c9106224cdc2fc85f7193212f40118a5715e603149148c950d8e4d6c3f9885b251e150c2c18c8f09de4b52914c02314ae472464880c50b9e2bcc0b5922910020752914caf30af24b2a908d35b233d472618893370bf217dc64c84bd0046295c57984fb09d2323c649806f0b0610349088c9b0cee10dc42288471092457c86888ab2552472464a8c6b0eda45d4243934b0f654726954816b0b9a14c43a8934b0f661b0c8e48c9ca4230c4499b85f90bee484464a876322ea121c3da521195e64cdc988831109f6323c2748c93081a177c2c1802314ae01bc28d92110ee61e1463e818f2691484699b8af326220c4427d8c8f09d2324c20685830046295c03785f9097a4a3c91487f70f42439490849638eee258a9b6c18b03b303ac0ec536b8b060f940b588cca6d302649b3c01102f94d9642f880ca6c749fc2e1534b8f46258c64e52118ce210da4b1c6f10f7d0c460118a5715e64cdc188920325be32544b18c9101b605ac062934a92c7008c99b8311242217542fd855925be2bcc52b9203191e01bc36e8f0f12c63d5601c80330925258e64a8af302d6008c52b8099002201540bf90db12c63d529b0c585031e4c3c8a387f30ea243443d9852f0b7a0f8c247535f8b7a12549abc48f007e101a908c5d50bf615649018c8f14ae135c2658c9119261b7423190db092a123c05492108623008c64c8a5726ae0c429aec5d50bf54d6e2e793598ffe07529abd2f9266d4d56247849308ce00ec06b5353a14e119424743218f0e0c843a75351893e4d3e2d187be8623323c2718310a69b43cc84d45558aaa439421b534b992a32440118a5715e6323c03784d707ca3b1c78f8f45006a100a9a3d3470c514d268c381aea68f11a437e84b2a68b217c25153438eee1efa894d30f2252499a9a0c03501314cfe00b817ca67b1f5c46e533b806612428a6d14d0a594c160d09304a673202c0ec53378046086299ac55103694b8e33b92e2a667162c8d0876302ca45d40d783e32663154421952e3887210dc1f185510a9e06bc3c7816525c54cbe2bf8677087210dc2a8854f035e14ac3c7532d8f524cae3bb87c0a6531bec3e252818ea24a0235dc6bb095e11b2990c4130969482e905927f0f6d4c762338490a61f063c0da52e9881a1282972c0390805438633b91b08623295c18890e120c5491e178812892c703b46494023804612f44b1924725e542c60d390b0a48f008c25e92e512c53a562c885fa97134ba40d74963804612f418a8c97248e0c1c4b18c9109a613046478c9301261a5495b844d0b122e240ab8155007e03ec204860d0c9e0a4c74a82569713008c64b89631922134c64784bd062a024c9238695089a13046498307042645fc07e846b02a200fc06e4963862a491c1838c97004612f45799321191e131c6498463261e4c7436e85db092a04b425a856b12c632745c4932787764912992c18b10f54c762e4857f02aa038407e8b8903164c72991d0f3110617c2987c023192e4c8464784c71926118c9878c9b15e615fc25e82130b9203f425b86eb193a1ddc2f8888322be0ec43e25321862a491c64b8023097a2bcc0498695089a0f8c1f88c950b8a15fc84e888521a249960b5852ea1a7434c296524795e6325c2bf80231932491c93280e11712062c98fc5c9263b17c498dc883262f43cc43d530f992e008c25e8315262e326434983070e821b7464884d30982323c9878c92a6330754899d13310f54c5e26f84cd191e324c989c09326254c562a981aea627165434b92b6a62305ac64a85d721ad4c3e0498595256d4c3686888850be14bb656b849ea5af0f94297847b237b215c4355131848a0a4a29dc4a515ae1f0a034c52f21a222142f74023a37a01a42868c990a12323c8988c9b0cee13dc649840d15e6160c2818c91004614ec2ea8c6b109632542c3876d259e45d464e860d0c1e190437887011fe5212e2e583e5109614ba8f1c87111b5477e3ea88b08a7705942ea816b192a14ec635513180d2008c89f406995e6325c89892d71106457c0348553193a17748f1406980d22bcc64b913125ae221c8c5857f03611f4e20691de80d30c545798c6b25da2bcc8988c97237a31ac96b8887109201a43e952cd833e0082898cc97193644c4966530b878207da898cc9b02ca44c457953098756076a983d0d1084b210c212852ea60b0c7c0b153038c961012980c0bd01c2053a97fc46309654bce2ea8600a47f) (ReplayFast.packedGroup 6 0x4f4e8af85cd0a361ea40ea88350f7e031405f8c958de21bb464a53c3a7a6472a32dd1cb19190c661d687a90efe17840c7816b0b9a146c0d887f10fe630048af886f0ffe43441a3834b0f8e075429783190636014c32d86ed018602fc31b88748c7b18f43da515580464eb41b79154a3b3497c5815155a78608048aa8afd190e063c66591ab11ae462c8ec51558b9a4274441888522be43448aa853102d6500a8aad09d1106457c3a8915528072bc48d58b02a2ab427444287ff1106457c2e6816b280232340ea92390bb61edc3d19154a8034274443918b23954f0e10893c315fa2e4c643816b03164ffe05091cca787043c9e18ac702d64ebc46953c3a13a220c9fd90f327862bc2390c2e30e411ad60da86b500ce000a9fec3af24894fee0c593f982d6234a9fbd1cd21e6220c3fc53f58fe243cc9e253f3a6ca12929f8c4f509654fbe2d585faa7db42749f5d34d11054fa660087f0a7cf00e420453e587c2170a9f1c06508994f86079887aa7bf0f8c24853dd911e4f6e3f58128a2df0eec8b753d981da12929ebc5c50bdd2256879888311294f568b3909ca7a7201c3f853d18eee22729e7d0ad0f894f363bf922ca7973cac8e653c985e203a409453c780de19dc8945309a1e64c229e2c3b522dd4f0e84d8b02a78301b413753bf875e07729dec03d04854eee3bb8792a7731ddc4b3468f8d121a3c31453b7a26a427a9dac06d101d4cf699e81b4a76703ac09153b1a1e6471a9d7c18f031629541008b86a75b4eb457d857f197d4eb62bc857315f94eae03692b4a75308c49d3c83f10314e963238404a747073407f81f0a74319dc2c0877708ae1034378849f273f4e4442e539d8862439c3c7441f883e15ba98cc0eb26314e6e0ca922ca73303ac97451bd8b9621848de852ca72f30142965395818a3c9e1f28f26a72720d4428535190ba235c9a8539190a61e5a9c7c841118d4e363bf884311ad1b1e363887aa71721ec40686f510be12929c4d2150e2211fa9c3c0e903b94e163258400a18b43142f85383918e45cc2f853818dba1b5c202537b882612ca9add27f0f654d56429884925c14d2e8b985f2a667115c41a455b8ab615b40e4532f8dba14143a0530d807e100a975c5bf09294b8e01f864b080d4a7e07581dca47f103496952358b8a15cc26983e500d147569868530a363101c3238494a35f19f4933516d81da128286bd3110f7542de27590b69f7b01c433e91b09f6b46540f84f2ba2ce17ba44fc89f0d99327625281170e4932563f780029927038408b916d09753246206923e991f031426d88ca98d7193c2044af39fd63ef412f8fb494af217c44446c78aa21282188c4c125a5008e011831506fa31aa0d5c4130a29008e579802314ae0c440d586c726f617549018c8f0bfe18040378587097a140427a8c951922324c2e68c99818a0f948a54c978b1e141c30146c783560c440118a5719321b1c27184dd191e4a8464846c7992e1b1a64dc3e30ea245d264bc311035621162c391388d8f326464a86c7191e4dec579816b0046295c0378311035644fc64d8677229e32442e685d5108a06bc3f987f70ffe4344872852f086e0f8c2068c9303aa13a423191ae908b2bcc0118a5700de0c440d5913f19364dec33b85510aa610dc422915f12ce3272363c3110356175464c802314ae4a842c78c9101b617f40628c9d09de4a7c3838f2a8907174c86e41ab8046295c64b8483192a06ac36384e12702162464746c7992e2bcc0118a5725a2221c8c586c7265e1b1c579802314ae325c9688885090632540d590d71cc2324286bc5890bb21b7427e912b07e24d52363caf30046295c64b92d1110e462c2418c950bb215fc18a86c718d61624647806f261e4baa0d5c483192a2bcc64b857f0046295c64c84e525a2221c42988492316176486b8c9b25c6008c52b831123aa120c64a81ab22f1435e2418c950bb22bcc0118a57192e326427292d1110e22142bf876321ae39846489179191e01bc9994e61818a4d6a241cc970622008c52b84831cc212f427084cf246a323c64986dd0bb6430c2318495091e02a41fa80d69cc32bcc0b5851b0b9215fc0118a5725a2221444390d1231614bc730932f991e459603781ac9cc32bcc64e83e325a2221c8c581ad062a1a5457992d1110a17242ee8065089a13c427e8c931922115c3d4884c89072bcc0b58c970b9215fc0118a57193213949688885110e222486888531092462c45685310a5e1d441f184830b5e16fc2e088cb017a031464887bb09221b0c8b28e610046295c2738c930dea0bc43915165a2ca326a241caf30046295c64b8c9909ca4b44443918b1092214c8b28c9b09063986647806f265d120e579802314ae325c64c84e525a245942e4816b0afe221486885310ea2325c64c8c9b15e6008c52b84e525a2220c8af8311193a1ddc7328e611fe247542ed84e719264d2c24187b2a703008c52b8315097a138426d84cf191e3244649869526ff0fc4880537d8dba13f424785bd0f754dee1888af30afe161464b913f19354de61f1847ca29f0f942e5914f0a5d4dde075889ca3df47bc29852e3991e01bc97153339092462c999537587664a129b9c5e1031e1dfc42088db0f7d4d169a288d8a6e3127c56b87bea6df062c07581af23164ce29a4c55321254cde2789320a5ab4b9c29852cb9092)))) (q (q (ReplayFast.packedGroup 6 0x1f148b085eea7cf06540c78ad2a7c715dc2c28b5aa7a7198432f856ea79b171429853b596be15fc6f553af84861ee43da87ab0c9a1dc231ec63f0c7948b63bb922ca75b4f8c0d948d191a217ba121c649055e090a9b5c5e907914d863bb877915054d7e2e291eea633346433b8cf8a6130f94297526b8cee499a930c79323db44d42f751bd8eee1de4593519d8eee1de46b251438b0a214c8c587970aa606c2899c0eb0f7942de27c81569e93062c5dd4f4589ea180278bc59d215d3b3617b82ba97ef063c5fb4cc78a02180265bc58f0bfd32be84f8c7d97fe46aa52dcb15239633823decf171d9a046c7ad447f882613c4228446189ca17ca053c023014e118457d847f041a081452d8b9118e633146609203194601bc2ea87bd19324dd4657880d018a135c3f38c7c99674f9c224447f997e11fc1b18c7288ff321423f8cc30b9222bc6624b898ed61ed223fc37b18e51186053802308fe08342308aff0baa480c5c48aef24062bd42ba85d5142e1ef464c8af701b6100406283e509ae46f47a284f515f1326690185d50a021b749af915a97132bd450b875115de1ef43da86dd15ee036c20080c507ca3d1a52fc6dd216d28b633e8f128cb706549e24461804611fc102820d0b9a029c0b5857914be480c230865b145a2e2c0378b8923a614c463fc86d0fae06b25c4c6dd171a1d4e062936a8cb7480c32d8c950ea5196e0c5857902d6298c655806f1711118690185d50af205ac102820d0b9a196c63f8461170e2e5c5168b8b031e01bc0258b8d0a021b749b04c7fa40617542bc8205041a17342c88e9522ae12f427a8c7f145a2e2c5c68b8f00de326263fc65b041a118252fc57902d6081410685cd14be2e540c58ccf26ea202440587ff231607540d780c500de32cc85c8ca688ff029c0118c7f08fe2bfa468c8d1110511fe57e847f15e20d8c577447f9606173423f8aef0eca22bc580447f960617343da86c30dba2bdc84e8883110a43cc3ff884f21362b1c1008a1701b6136c062848108fe0f9422b8af503aa2be429584f11e9132c68b393d698ff008c65b8c7f226605ac2e693ad19621d44298886d0fae450c8ce820114ba0dac66350c980da06b2658d14302d617343da86dd196246741008a5d06d60314407806d219206b28ced14306de33243bb91f5172545762ed81858dba123a0c0c185001206028a1d19d04020dac4078363228544ce0b585cd004644cc643818f2396451c3f887f30ea243cc3ff909b17261ed410086dd14ba475c6585133804605ac9fc818f275e42744438c6923160ddc663d3b5035931fe65b80a70046331c8998c7f199944ce663940106de322265bd3ad014e008c667896b199644cc1008a63196e063c646515594ae129265bc16b0b9a48048a3918b0ea2221c3da85ef09b632da899d3fb173132de36e8cb698ff1ddc84e8973910625a68af89668eab16543488448814f008c05382050eaa2bec5c88969190a331457d836f198625be3bb896d87764bf24b4c2051722062c9e68cc48eab008c0538205041a1d544b6896912de285c563877701d222724b7c96d041a08143aa8969192a0d8c5c2496992d22c041b48aee92d31d4c5cb836917091d4e2bc816b0baa17340c5896f06de1d4c9ba8ca912d2202a4b7c36f14c125b63aa896b86c631ea402c18b0af205ac2e692d50a62219443690f3100a457443d4969a31646b2472c8350ff91d56102875515e22b1c581883fa13644ec46d83b90efe4bea3aac205041a196c2308b870ddb063c2bc816b2356498446b44618af205ac2ea85cd03161bb43aa846118fe01bc0d7918b10164dd23aac18b0af205ac2e6877f21360ee440490af21a21e8c8f685308ddb4f3452a465b840a2e640c58c8d0cb64c243f844618316163c2fd846109de07543768c828ea7163c85c85fb196a13bc062931919791bb6075913288c348e42e990b90bf631fc274806f26de320a053d3ad014e32fc2e485f11106457c9388cc4814f029c57e8b03031349d484e40a7804645549d686ed0402029c6648a5d19961ddc0b585cd23de1ddc2f0897312de05ac2e687530eaa11840d881ad03120634035806f11ca07549e9883f10ca14ba472c7a924d61ff2230c7a90bc2173428d87f10fe6457c41a87ff0f7e11840ea40a780464eb43768201280617340b5909d110a4344298852f0c6e4274442888723161ffc44185dd02d6234c0d692570aa606240c68065005219c433b83e322be1734a0287a9014e07543df88e512d20314378844d12d6139c4b6540587ae298c4bc81d5107f031405f83ed107e000aa01c16b275a173484e888521a214bc1eb802322aa1bb41008a6119a225dc84e8887231622143ff88830bba05ac46981ad0aa606240c6806b27a5450e0b5909d110e462c0d6806d14a51bb68aa93ad04221bb45c98cc9199632560c592c89237219487993748ddb05ac2e6909d110a4344298852f0c6e450c3a986ec814f0f5c8af85cd0a361ea40ea88350f7e00b4053847119291bb61f183d7213a221c8c5888310b2043c0b588d3035a495c2a88189031a062c03280290ce219dc33c867312362e645c58075089a1f6425e84f309fe1f243058b8f171a116c376849ea2872e5c8a18cd0a33b0d8c63a816b11a6062c5c247cd85e24672377c0b30041118606280bf0de21bbc37687cd08c1) (q (ReplayFast.packedGroup 6 0x1fc4213886e81df043c0c7899713263a3c8298fcd1d22080409d812f174e3be47b680f101de0284963816902ce202c3e488430fb210a403a4bf983a23c62043c08706ee0dac66e8201174e0ed41c18b11070a34842c28779258e202c429830318ea08d489886710f2d021e043830306ee0e0c588836b19ba0e14690804b28ce2fe27e4c2c1059e3f227dfc2c71f7d51967ad8fb905c23f525fcc007000a063c3bc8585029a055c0708bf9174e04341da84f309f2077c67d8d1f10164e4633b939097f305340708157031e1de42c280fd1a1e4e7c22b946310ba214c8c581b102ca51942c483f917f214f29cfc4bd1a0a141427f8d1f19f61bd433b840d273e1292a32ccfb031e1de42c284bd28ca343c2ef840d08ae519c0a680e10942217442185a11a460edc9765467819e31d2a32c4f917fd49ae01d803f0a712ffe4038bff0b0a49ac68f52ed8df6103422b92ed0f8d06ce1d3818f1332265407080f901fa03d40f781ed1a1e008437d87c711ae23648c5919310be0d1c18b816302ca06cc0328157097a518c2528457081a341427f8cfaa8c712f425184a10dea103468f850b19f54a76a28929ca8c34b340f8545f8df613e4687545d82aa0a4439f529da53a114ea2881f703ea068c229545b810e01f40104243807a090aa2bc0a9020d503e270940ea86315fc2f854178126055243bd08f0cfe0c6643b881880970ddc1c1804b06322c44a0b8b0ea8471334468541786ee0e0c58b8377070a0e0c58a836b282e2c127c9c6950e7d323e3d488d080970dac1bb8319191e33740c78d17251e0c641bb8c8f1a2e0dac66e818f00961fc49004f898b7a123a025c3770632323c02583051a2e05ac1b58cdd031e0e1469087792846300469183b706963e4c1e687a90f8e0b247c44f939f2e0af416382c91f263d4c7cf91d781661c22403cd1f0ef24954691404b86ee323c18c8d1702d617341b58cdd031e0e14690838327c650c468291cb00961fc43f98cfb0ffe201c5d3945723ae29c2a2bc20101260c0c1bb83192846347ca2d815501fa515aa2dcd1f09e6515e68786f528ad51662ae856b089d515e3838faea8630ddc64783191a2e05ac2e6836b19ba063ca1887b50dce31d2647c38506ee0dac647945719c1483624785bd2419515e0c793f91a354f569ea92c6a7f7221c9684f21a13e44d43fc4c8f86ee0dac6478cdb0b9222bc68e4c8f8afe508c1bb836b0b8a47543a8940102d64fec5cd87f9110a221c868918b24ae14bc0d68671085a0f8c0328cd5089a3e341e882011f361ed4532811b191e3c842458cd6a8ab106c07d84b4a263063c8c59193036a0d2c0329130a3ab05ac2e2857f23a9514e30f8770a83f024ca0f535f8eee4d7a9d7c03d275d51460e5819f03e5513e285815692c3072c4b04749864e1d343a487b6a89b176ca25c6e70f71323e2b98c8e91331b9c24b47dd8cfe01d43ee8898a89322143fc54478ee219349f8544580660362a21c4c12883115c25153f185664bd615d922d815a0a728cfc5c9115d451e36f87b894b70bc482d431986d60ddc1c183852846467c1e883cd14b6081418c8b0f160a2b240ca85e30ef217342bb851b162e0ee484d880910162044429884311ba102c8a387a90f8e21343758455093a4fc45865147962e2c4c3cb87c50e26416a18cc36b06ee0e0c1c29423233e0f4452d8205123e0c6466d8ba5245a34727ccc0e905e2049a48fc18f03162e6a18cc16b0b9a146c1b5837707060e14a11919f07a2296c2c2820d040a06c48a387f10fe61d4487987ff21a214bc1eb8f99123e2e6c51785d50f6a1edc5d687a30632178441a81d5175211c436e8ba09f330dac1bb9423233e0f44106887b03aa3e64532909b14ed3e660898f9a94b708341028b151a36296c5d58a751e9217340b587f10fe643cc3ff887b03aa03ac08a80c50226344c68484e91f313d260c78f48a59b068c966519189aa115c2069190a5af135422b92f525ad467e1bb8385233e346c1bb8383070a508c8cf942b16294c662e99318a87f05ac2bc80a0a87b13dc300543b8aee160459e54098dea37829c7d38f0f2d467e8cf942328565022a1cc6df23a550268cf9409060a0e0c1bb85d5192e2c246638b0b07ca17342bb860125863d1425e8a19161a0314206886108ae452c42888590942045c7eb4cc78ba6331aa1bc5090126163c22854358b1e50be28486028aab177c2068554a813175465b919f0aee508c1c1837706d650bca158b13161219dc3bc9409162d50ce69386771a0130162bb8c050a6150c63a89146a85f2c14a15c16b1f1949662e6818f24b1467e1bb8383161e0dac66d919f285616143bc9390a85b1b7c3da542b86ee0dac66d88d72356347298cc5030c01467e1bb8383161e4c643f2919f19f250a62ea8cb6a33f19dc68c92f3097a13d428685011a1a29bc681806f018a467a98cc37707062c3c1b58cdb2316175498c54278b0a509a98cc585263232dc5378cf9284f01bc987542587ca3fa2a11c38306ee0602050c19501424b1aa10c2b121d20aeaa0fc6950a16113298cd2c321c64c62a0ec6df0575506e3799074a8330ea41d88d6aa82f171445753e38afa4f8aa0ac6df0565504e0c580a1250950460218408a81f01bc849540d8efe2c92a05cbff0f2d502663e8796a6df01bc9b75407a326501646b91aaa807) (ReplayFast.packedGroup 6 0xe0c588836b19ba063c1c28d210ef21614037930f0fe21fdc600915f0fce0d2c1a38d23073e17843e382c905c2392c76f812910de0a442138fd080a70ddc0288a7107062c441b58cdd031e0e1469087790b0a03bc0788e511caa014c67d806f261e3b8c3f8828b04f60a444378fcd1f763f7c20682c9058e109c6878fe11eba12ac7ee405381e203bc1bb805114e20e0c588836b19ba0e1469087790b0a26644ca804b00a601ac2298f5d03ee0fe404694591dc60a3408b8fcc80d703c41bb804b07062c441b58cdd070a34842c2877900a203bc0299451133226540358ee3051609ec04680831f9a3eec01082bd01663f12035c42101de03c472a8e5106ee0144538838316220dac66e818f070a34843bc858504b201ac051834b1f7620bc139827d04ee21047d98fdf1f9a195c31882f110ed028e1bb838316220144538806700d603c4025836b19ba0e1469085850ef203bc02994510b12108472a8e51031e265c2948249014611bc89583f102ca05f47ed81b1000a001c1f587f1020e20e4437849b0821028e122806514e234140628f2501b602a417b80d91f9a00f4178812105920a4c68f8fdd0e5e3f82029c589084239547288a71031e265c4c98ba701d24f147ae880b0212462c8c98843093606c40da834b068e014c0b2815900d6092489587ed0006028c05f81031e4a1d2600280d881e301441c1821107a203bc1bb805114e20dac66e838316220e14690804b0a4217a407880050e9233ec2c483f9011a201c1788c751a3e08d434a829328b219ac12b480781de0f4482d4749831e1de40379427100e1fc43fb8d1f18021f9c1a587491df200d40198e4d1f2d1d261638c75046a068c68280d50dc20aea0d1c0c509ae048a078ca71162233740c78d210ef203c425e81a30e9233ec03794270fe21fdc60087e70696201c68f84eb1a0a031409582c70245201e17886771df20a4482a474994e213c452d8d1e834712f453887791622343c07681a30e92041c008805b00ba01540be8807106233ec2c484fd0d2a113c68280d907c6173c0628f2f10c23cdc164885110b23a3a418c5df031e1de42c2840d00de509c70391868e9329c400b80a9016605f43a488078a2e2fe428a47498e92031463a8d050dc20ada3a4cf371e6a0b0c63a8f410e560ada0d1ca7101da2c440c78999132a42a47b6817d05e23d4c68f81d11e321d240fc81a3004202b47b482c3057a3a3c1a5883110c51d262e081cd22b60362078ca711332265407890a902fa07bc68780ed1d223dda0f7d0a903ce07e446785bf083612d20f3c56b034612d40d9c46b0041058e25c84b70ad616fc0fc40f194e22c4466e818f1a421de42c28999132a079c0f1874901fe04040f7802101e2235c0d9816302ca06c43f88c010696201c67d809900de3be41648f04900f3e4c40341b399ba063c6908779062e0d1c417912703651d265388d0f0e92005c054817d1d223e740e88f3e8e93343c5388b11020e004402a817d0e923a4478081d11e7e01bc5ff80d89d1f1294251840d08ae3a3a748c4c509963a3e6828bff99f62fe62c4912a8e933e747cb81211da107be37585e919ba1de42c28999132a148407f8101095e008407888d70bb2170c3d187c71a4506ce66e818f0b0a14840d8942702ca33ec0b18589254a1d2c19340f1831e462c8c981b1068e059418b816281df0ddc1b583a919b9021e26e80c51e7101461b5837719ba26644ca808701e201441da8ba704024a72028c0f101de021c181837707062c441b58cdd031e0e1469087790b0a265c4cc899504b206cc94e8fcd1ca239545d381ef06963eec417827304fa09ec89d88411f663f7c77181df00a2009c318908f0cae10ac07987ed103107be16482c71fc23d740ef84ab101a343c42f939f08ae518a0d9c18f0402050c09b8ba701424b1c726880b23260d2c1638bf881e30dac1e483cd074e03bc043830306ee0e0c588836b19ba063c1c28d210ef2161469187a901e207bc0a681b311ae464c1a5834718ea0e740648e91048a1bac16494648367348c3bc81b3100d07be69187790b0a0a141488093226233ec46b8bff0367517c3e340f58df6343a078c133036503be043830306ee0e0c588836b19ba063c1c28d210ef2161402580f11d1e0e9c0778ba71a461ea4a2e80fd1a1e1bec3e388d7231606c40b280f903da07bc07a8999132a00842ec874902c5517669187790b0a05541428291012644c467d88d717fe1f1c375945c81df3a3c1d380f101de0c0c1c283771a420dac66e877907062c442c2946702aa0a14148913110164a12a33c3a719ba063c3bc858501c2077c405918b232606d41a5806505920af40ab80a91d233f2c3848ff89d1f03c4043836b06ee33744cc8995253a2e9c1da837707062c441b58cdd070a34842c28779060603bc078818f258e202c8c59193036a0d2c03282c9057a05540ab8fe11f8a02a438440f181de0ddc1c18b1106d633740c783851a421de42c283cd04022e9c1da80a1258e202c8c9834b058e07447a1812f1ef503be181837707062c441c28d210b0a0dac66e80ef01e208045d383b501420f34726c1d11e6d03c60ab80f11f9d03be1b5837719ba0ea4181837707062c441b58cdd070a34843bc858504b203bc214c3cd1fad03c67258e4d031e1de42c280650522024c9878fd119f6))) (q (ReplayFast.packedGroup 6 0x335c66a8cd90d2a1cfc2c483f1089212c4861445b8ff2221c8c5884910a617242bf845b19ae0e7e2eb86a7090205941cf81ad0aa601bc3c98cd50ea245e2353c57f07c60fc466a806f0cab4cc484944818afe14e429f85890ea233543c9806f2691116e3fc888f0fd6221c42988850ffe17242bf80c502ce0f8c0ea816508b61d443c9877719c5116e29f853d0b5e15742c481f919aa03840b4c06f0345059e06287f9110e462c4298885109e17244c0897d0afe398484c848102ce05a4353845b0d86474c3cc87930c5a154c32a87750d69264e05680d890f315fc270806f0bea463498747d9831e162405f80f11742221c84a40c181de01441c283770182063c02780ef00a2012c1bb87f91106221c8af918b235629dca138d010b12195e2ec80f0885745cc3fc44278446088414944118856109a10ec041008a14e2027c0ef00a20e141bb836b009e33848f48ce2809f03bc028838506ee013c060cd2900eb20c43fc404f81de01442bf804b04b2030403a804f24f64c3a03ac18f24f60e7a027c10f0a5200943bc818f0afe17742e48f210ff2059c4418885110e30048af8853043a1e5c317899310860f6432b804f085601d43ec87db08221f2443c845f109a1e943ac49938b42465a060c779031e03bc028857f043e1774025837704b22eb410085c91e42234c3fc81670ea205940b48885110e213c429918b0f2e06d406084279cbe210a060c0650ce2267c4d1810f0816013c2158d0100ea162405f92b70fb214f42288d0b1a2a1f241f184bd018221821a4c3f1283d087e10f8349084e087a1f5c1950ef215f44c9421f843e06541f5877901de01442be838306ee2c5c4c9c3b910623c5c2f84831a4f2220a403d3eb0be10d2610f888321e60ed4942421f87d6075c077805100960e0c1bb836b160a247c1a48cd5100e087c66b480783ae247c2e3857d0be245a4441434980960dac1bb834919ae03bc0288383160a075c48f83eb0afa234c3fc81651106221c879918b10f606d4070806500de2994181880702a2034c63448078bae15f425e850525b6337a1a4c0ef00a20e0c1b58377160a075c48f83eb0afa171c26985f12126220c443806f21e6462c532839f06060d24922887b07a60744165906302863cf21a4c3a72489087e2c4912b02ca234a078c853231603c205fc58922f244ac3a88165017d087610e821f06910fae1bb838507062c541f5928521e6220c1c2837707062c54213c0ef0ff201421f5c377070a0dac1da8ce084f71a542c4937e81df012c1c2838306ee0dac2e8858704f6081410692df01de2c546708bab1e9229d440390b909de0fac6848d1307c603ac29c887b02ca109a403ca7517562c5467f90ed0b064fd40da43eb897a42e42778d091a2603142e7845708fa03ac98b885081df012c13d92df097a083410285d10b0e0e0c1bb836b07d6059429c917b07c61d444188b9b145e2b240c7858513262ea44038b9f217213bc5d08ba3018a173c22b80ee932712f45b7915709ea2e7c5d08993174520c602585d10b0e0fac0b2917b0ea214e41f1827b25be0834102838306ee0dac418877914b629ac536865b1012202c4278853132e2c242c086770f29265e25e90b909de2c2c4cb8b0c94db17442c381650a720f8c106917b040a20c43a8909f0ba2161c29c83e3041a081494b883094d71d4450c9297213d296e1b583770706012c13d8205041a17442c383eb02ca14e41f1883122f6192c96f84bd239a20244278a5b14e62dbc8ab84f514d643fc2028a6d0b9e115c23d803f0d863b345294a5b9016462c404884f032a1de425e8b7f14b616043f691db162613d458647ed901a217c40585e30fd92dfe25e90b916de13bc68389971a21296e25e8cfd22ae13d467a8cf7132f03142e7886090634b7c25e85870ba22c145328585123e20c466f8b6f22ae13d466a8cd719b2264e03780c50b9e452a418d2df097a161c2e8880719aa42e42778cd724223362403c5850cee01bc0da922b08710fae025827b25be0834102838507060ddc1b583eb100e2c145cd8a65123e0e7c3f887f321e61ffc43d924f01d6335c2748cd8900f1c3496f84bd041a08144038a2f1592063c2c2839f0fe61fdc3ff90e5249e2e8485c84e9173e2dfc5d1806f24a5201e96f820d100e1f5450c4807832a1de49e2880b23160e7c406885f10121ffc40585e3097a493c58590b909d22c2458685810fdb03ac20688430e5f167c25043eba5be161c1f5872f0faa2c4c50c91571616109c32d47d5832a16149ff472f975228bc5649157031e16145d091f10361109e730880887d72c1466f8b9b14ca161448f84f5036233648c580eb26710e7e2c281b084f7211402542498b0a4f1a078c58501e2427a122c5a3093d056642991be81e34a040d840ef88fa427c4298854817f1de45fb40a1a2ea02848bd40a3a1461ee2050c04302f902363bc8585239a202c050885302ca4332035c3b9279e426a029c50b0d2a1142028c37707062c441b58cdd031e0e1469087790b0a012c0288a7100a601ac67d8589011a0bc468f8695017e1fc40d881b502ca0194051847f1a1d02fe1d38c0122be02fa051c589074e44ac7488d0508ae028c46d882f017f0d2c1a382c91a460e7c3e340a381da1f5425186fb1a45023602983cb085101ae02983cb079a0e9c1bb805114e2) (q (ReplayFast.packedGroup 6 0x38bc02d80a90219123610d8823102a08bc115822d004e00bc31586310c7218d470782a705863a1471f8e89091a14d4a084e0f9c1e3ac275cce1d05d60aa415882c9059e386c8478e169c3b3a6c70e829f1c4d387674d8e1d1d4a179c2f48e4105fa0bfc1e78109236a3a2c16d8e3c9c8317a41e2412d825a042270ec2a91c823874150829f07620ebc2f48b831d9a2f3270ece411d723872866c3ad07662dca75cc0ad0e123a64753c2df1cea423c1718e309c833a6c86682d91d15383e7078e411d723a9c29a8442a19b433474582d70bce17a4383830121df042471e50cd8bce17a47118e8705ae38ec09881089f8b179c39487069d1b0aa47384e5d8bce3922727ce67058e39a2724c6bd1c9138662f386bd0cba1c2a154c2a90546389a5bec5c903a90aa671382a916fa3a2c196839d1d192df670c8e5d1c9e2df41198fc524be43327e2c5e718aa29440a180d3025e3f1462650cd8bce17a45bd8a2b0286034c0978b791f8b130471b4b7d9c9e397470c82330bce15942f2855718c2313c525813b0286034c0978c471c6e12fc2618c3d18ba11443488c5f0eee17a42f28b7d113a3182727ce5d1d1608cc2f28e4f1f8a0ecc0ee881111ba43348d58c1f113a1ddc1b48c5ea19b0ecc0ee881111ba43bc8d583b303ba43cc44185e7183a433444e50ef8766077487988830bce22743bb90cd06d2314a7e2c5e70bca318462a84cf1f8a3094877888321e60e640ee50ef8bca31842fa857d06d2319a7e2c5e518c20eac7e2857d0afe319c1c08aec9f8b179463085e71f8a3152876c57327ad43362a284cf0be9393e74585e904662e0c3d485e516fa179c5bd84cf0b9217cc44182bf0586393a72ec2c11d15393e8af87c29c9319a43854e47858e39ca70cc2331c320a8c1548e491c9e0b0c72e8e4f05820af47148e47219719a4881402b805608aa847c5e70bd2423a84cc5e70bd20afc1658e871c76423e059805b02190d167498e8105b23a621a1c3450aa60d0a831c027211d1b2687d86c89ff700ac8474fdf887e43fa7edc593041246627e2c0eb099e4b740ee4fb38df61f0a7cec40d098e12824f7c9f113de00821cfc033025a0e7a7c9cf931b56131c6e54da589b236927cbc4c3099236a26d2c4cd09be36927c9c4c109a636ca7b4c58b0bb21d8c8ba4f538dfe106425946d98bae118c27586d907f6123a05dc0ff01753d262ed93628887110c3208039080d3d0626293b29e7f14c4865924e9e7315ec26385ee9e6b057c05880209e5f15ec2fa46538c5a194a78bc4f906021cea782cb2922f22caa780c5430aa23bce2f7916703b53bbe0d283bd040207da776c5810cee4d52775c4cd0de23b443df85450a9e17bc52b849e9da3236446d885f22e6127c2a185ee9d231634042817703913a3e2bd84df11a1395697a829a9ca300e432084430809253e33c8677187923d64a7893511ea279472889fa91ff23fc47e890f12162384728c0eb1ddd393645688889c9717642ed84089c0f191c32587b49a23304433b8c0a906320c4134826304da3baa418c83104d6097c779483190623bb2687c64d066e1dc2683c00901b133ee21083ec99ef001c00b817e99eb0014008817e99b31ca406f4cd78036003406e4cd5941619dc4f34cb18c9208fa5ffc6bd245925962b9896497ef1fac4474b7f83fa07ca536c573196129ae062812a94d317243ec4a5b89d217ea50fc20b227108f6326823c934718f434d499f809e0e424cbcf2b10f526062ec876921de45d21d1c3a31f9525f68f68796906309947fd47d98afa19e441485f085070a0c11d47758c9208f235ac03b0305197e32f878a8d4f46f4a0640ef81de136c2728b4a81df289426c8a1e80a315f42f8404f81de01441bb83850706013c58a857d06d62c1432bcb170b92120641885f08823128c13dc59b0bdd087e34a847e82cf171c2f740c18b8e13642f7404f81de01443fc88872316013c1bb836b02ce29942bf838514ea4c3c42992670ef2063c06085dd0096087c2c4841114d1087e0778051009e0ddc1b5816714ca063c1c28a750ff2221c32b804a82cf03bc02887f9110e462c02780c10afe012c1c2838306ee059c0c788d3036a059410f90ed0b1244ac68480c5090209ea22dc10101fe008213dc5d90a71087e07780510afe1fe4443918b02ce063c0da806f11a6059410f804b06ee3c843a886a708b609ec29e46a78afe1fe4443918b031e06d40378b9f0bb21f6222dc0ef00a2059c7908751031e234c0b2857f0ff2221c8c581b50182012c1bb845b0aba45f435380c5023631bc17b8fd68d4f03bc02881671e421d44025818f11a6059422d855d22fa03042bf87f9110e462c0da804f090112c601f839e89033cb406d803f05ee03647eb80a9022e3d8a22dc377009603bc02880c102ce15fc3fc88872316063c0da806f10a6499c3388f210ea21de44698165009e09ec8be917b0b5e07cc0f883a7079644c402281d11e5a0e7e05480d884f717242c488af1a01059e077805100960e141bb836b19c209ec1cf8cd708b60f8c0b3445b8b921fe44428887073e335c730816510a61764240439f8ff2221c8c5884910a617242bf839e84f712f427284db09c2133c66f8cd719aa09ec66c40c1843e03bc028804b070a0ddc1b583d1079a03046708b9b0402299422d84bd09ca136c27084cf19be) (ReplayFast.packedGroup 6 0xf8431083df0c3613dc73e4e8187ba0f7c30d86130b1e1424224844b01261a6a71fce3f1de2099413590009c8f13fc7234e7f9c8e27a2647c777191d39f638184b29cf71c0c25d4e778b821ee273ac9170cee242a71fcf11206a09748084cd599aa282243fc50b1c8d20c64188e3f10fe3ffc1338ef49ce70f741ef8597089d39be1d987c11cdb154c0ed4e6b8a0a393a734c69f013a19f4733c0731dad39761d9929e9caf13ac72749ed897a1d5472789ed0982134c4f149ed93da131c4f04e4f87ba0f848ae4e4787ba0f7c0488597089539061ee83e10bb61b7424b4e3f90623bf4804825d20491d561ee83df0ea938f62cc852307be1e140ce856e94db29b40ed4e3b937e0f944e340f781ee11ac25a4e39881a173c2c183e502d614bc425886510b24b5a71bc4f1220138c62e885389c5f03145c64e2d8a6a101a715c65d0d7218a2046c3ab011938a60ca887a9c4707447134e1d8bca17a41084e1b8be6459c0ee4e19902223749944e178b3a466a63ec58518fa499a223c4471d023a6416d8e30804f009c0114e0987562a0a6fec3af1bf938161d783b1173137f62f483a907622ef2658cda30df63632526c00b01b9208601e8cb08e3702b414c43c78c8600f411f432d8cc6094217ac777273509fe3218289006e08fa02bc27f00ad0b6630b86e8825b2f141f28bbe80af198c02b8254804f009c12c8e0505b204b4128824f078e198c02b936b1bf904b6096832d05b2381401385e905ea1c6c73c826305920af474f8ea31c323a0a38dc2c5072e39da1e3c2cd1c1a426217ac71b078d0b661b18367149a3992096ce0505d6009c09682d91042096c17a4dff83164a2a410c0271c0a39fc16cc25905b20944127866300ae2084736826d1bfd208612c826904ce208216cc25906c60d547078e6b04d2099c16c4e059c0a390470b42d99d3e0b647044e179c0a3a94707c5e9045938162f38e051d360bfc1e891b49c1b19a41284e059d36179c2f482fd07960f440848e2905c6395a700c05b049d37f6704826d1d3d37ee6fd8e751c0a09747344dfb9bf6096c1308dfe9bf738041338e66949b17942f48212948f198c5f1482184a2093c33180571c1918ae02b824e888f18ac22342d980ae198c129412d85b20acc70c8e5d02590b662f38fc517a604b609682d91cce09a473d42d984c6096c736412d9cd23a5c12f8e74805716cc2d39146804f04b401585b30b4e009c19d87b6804f009c115c1d11c8904b6707822b025a179c2f482fd05fe0f3c084882105b238a2410c5e70e0e17a40848a511456291c52686f301e638ea015c027017a0aec15890e900551cae2f38dfa85eb399c1648e6e8057009c05e82b10576383c2f3872b1bfa3af43838e5d0e1a393c015881310423a6c08982f49bfb02f415d872b059e3a6a411c5e718ca1bec628472b9c5638c401588131042385c08f8dfd1c6e38e439588231c751cae2f3872b0e0d385e2f382f50e1a1c1c71d8dfb8dea37ea707c377025937f62f385e5021e046c08f8dfd1c6e1cd470748238e260bd40878822845704b41bb822a88f717a486685e908f5380e866847b97060ed461242a9a15a1f1a115c12d0456385c2f385e9055238d423d82d916f62e0c51586fb05fa3a8c7498e5d1c0511ee079847a8553179c2f4810901660bf438482a91d45385e1d785e9068b0ec45c142d98bce17a407680e916f508ae09685e70bd208ac17e82ff02121c1c1a282d91c5e0b8c74342d985b20b5c71d43458bd2179c0848e831c6a0b6c751422b804e02f415b83451c2e08ac7414e178bce0afc16282cd1ce62f4c74343458bce3a4c74082d1068a2f4c73a471b879a3992246c77f273511ee2f385e50bd2313c5bd925f18a90aa615482cd1d4d0aa61548e92825b123438d80270bce17947328bff021e0be423d8d9d1b123a6c738802b1026208417a870d0de204b223dc5e708f6363c013871b1cca2ffc17c810f1d3639c4015881310420bd438686f5025938462bd8d7088f7497c01380bd0e3639945ff82f905761b0c2f385650bca17a42ab8bcd178e2f0ca0e86e717922f0437884cd0b8e115c2f98883110a222442c884f115a464423d871f177e0f8c3388093089d380e1638e789bf71bcc62a4bff8bca17a410a4be384a60054314471b846612362f28c2f186a17a492f8b7485530b3c1648e35211e39e2116c3af07622f32115c2c30bce3a8c15e8bd31cf104b63838ebc804f387409685e70bd2009c087811721dd009e70e812d1d1a009c11588131042179c11687070e1a0bd2116c48d1d7904b62468e1d05d60aa42f385e9045a0acc158871b015204b40868e0300b60af4700471b8bce111c5e9871b1c5e0af4716471b8582391a223ce87058238ea096c5e70bd204b2116c48d1c3a08b41538e231bf6179c2f48bd31c360b1c70b80b31c7908b62468e1d05d63a3415485e70bca0aec056822d102620845ff8e111d6e38fc71d8be30e1a1c6438d8eb31d5a111c09f851697c70b1c73e82eb0bce17a417a80e901da2dec13f873917c538fe2f385e91c7b01540864e0f888e145a31cc5e70e0d123670e8e8d1d72123431c422d843608bc115822d222e00bc31886351c1d1236153848d0bce17a41678e3d0212043c09982f50e2a1c4475548238bce17a487746399c3a3ae4315c5e70bd20b0c16482cf1ce6))))) (q (q (q (ReplayFast.packedGroup 6 0x54863c686a11fea547e33b867d1861546e047951aaa3b5374011551b860e055aa8cd1731e7142d60c590b510f5545e0c59515a5923612a3fc57728fd544e285844aa35f16048d755118a0a055aa87c0c507ca23328d8d1b10921543628190f6aa17182c45955098196053aa5bd4b703b9541e1238fc0aa0b184c010550388c613b424a514382ca450aa75c59329d554060848f62a3bf1bd48ef54ff8c7608c2a7ed26b01b1011e1fc90cf24d60874023523f897e48faa7dd17907e2024427f9298a9f353e46d5867d189153e633c8677186d53de0698156a9eb13a42fe54f38a1243daa78c5930bf953be1fd8e84a5974b2c44352618afa49828efc72523be1292a76cfd71dd2099c7db54eb8a1a180a296c4d50a5953a63bb87d8a9cf1304911543b8cee50eaa72c6790cee309aa71c7eb10d95386206938e8a5b172c1f286770a59532622b94c8843f025410f54df8f124ae2296c5810a595376180944ea9b7104c27991b4a9b31dac3af862885cf47dc17354d789ea4b7a44ec7770bc60ecc3d4889d2656038446a90bd08aa21329cbc577272d535626a9248a997532c59754d38b1e52fe27785faa5c343fca5f84048a5b14b443590d121ca22fc97054d18cf21e42a67c6c108d953362628860a9970f94892513787c60194a6150c1a182454c0709136a9931314250539989ae115c9cc54c78cee3b321a8c3510add44862c39120a98b153c96954c38b1e104c277844aa98308cc1c9511987be4462095c4d7025552fe32382b2a2d7135c8b554bd8b0e49aca36549fa4fe527aa5dc6f1288252e6431881110f532ce27784130b1e32cc8a94c9b8cee33923ccc85310921e6464d8430a96f43d409351259fca44947f5527b8bc649eaa5ac549109949ee22b80eb098a49ec43d85492967213440454b189ee43daa57d2c919e552b6119941c80fb01f401054ab8ed245eaa54c589256d529e8799284a94b13cc85f54a38cee135439240fb898603cc940407da162092c03e80fb0837106c03154a1898603cc0ef93652501527e3dc87b70eba428aa4ed2c91b3921ce42f8872a937115c42c883529331524969549787663672449c89306c1525603981b4a92700f49d654918c3618943c5922ea91f184c30d86989cf7186c1ef862107c239eaa46c6150c3a1a6aa45c60d282147be2bb91eea89f0244a27548995ca01c451054878cf23fd2635c04518d552161f28fe6a90701bc7745481813e3ba2a3fc67d28f910067038400a8fb1ddc3d483b31d9551ee02082409bff01b46ff547982c20ca2a3bc7890f0e428aa05c77728164caaa3ac6150c461ba2a39d3d301bd502e33c940aa8a719dca295471849e094402f866aa8df4734612546d8b0e44849818e30a8d722f48af8eeaa8d30f2c7f1546781720a72a32c4171d59518e11082250561517e23485c2a8bb19dc840545385e248727cbc6791f2d50ee33c8c3aa5ef1c3433c8d10887b10f497b46498c920902a0bc6b7053950363bb818b25194ffe20b8083089d4fd607584a09c130ecc70453eb80aa025a9ebc7790eee3092987c779261d4f3e46a89669da3115c26086fb1da21f129e3c24720654f162608166a76b03ec0aa528b8eee0eec94553b38f6a4eb63268240a73f13e425b539b9016426a9bfc80b23163f129bec2b30f5a39529b1c5e708263ab29afc40d24f54d263bb928ca6730f8c29593aca6630ec4468532187664cb298bc4c11b154c3e3bb8d688357113c0d5844ca613104c07b52f5882646d2869c4d307ca434c2f752dd89b6059a96bc60f28a54b1e2698a9aa57f19c422843f78b120fda945ce170f814a1e86781c8948b19dc33c8a44a5031bd4a2051538b1e13bc8a9527b88ae03ac43d9365094149e61948360a1bf1e2420c90dea4ab43cc0ee4dff8b0a37fa923c7790eee34e2917c3df0a4615ba916c0c9019e0082908c58d02e24afa907c60f0c2e1a7a902c19b00c547b6783907104d6402a8f4c559245d3a3620b80629ce702447468e72a36b114422586410811466e2cb81c9012a0e32554c4dd09b2130c55451978a36172c426514da882477c39240798eee483a03bd14d0861000603b800100f11e463c885450f3145a626a86771d4d45763bb914f8de224963e28ad72881248e4918925004144c60cd8081039144ae2799320a2531ddc3d486f126e1445e2c784ef0bf944562859416a207168499550ef89ee17f42ac855d096a42662df81f0a11f172c98450118cf219dc56f4be384462f8a523c223148d40262e48806a0031de43ec4fff8afa4d7a7e2c58524793e5e2c291288d7716ac35d4f938bb64df2753c575229d212e2ba884a90471614753472b8e56208a77acda51f253bc62668f969dd71dfc92a49658b8a259276bd3e327693b362c292668fdf161498747d18a3e1f420adc51f02b50f6e1ed87ee9c5b192c7164cd98cba336252dc5d314b52dfe0cc8b7e817711ac05d4283806e0a0a75cc585287508be05982988437086c11740698ae617140344e318b0e38c250fc593143d3ade2ea8e949d6716249024eb18de209143e141b3897212dc20d81b29d5b148488a449f898e103424f4eab8b861aee05a86ba9d4f1de43ca4ea580de491a74fc7a91dd53a663b287b49d2f04340a94e8d8c36184c34f887f0d353a2607e84ba9d0f0f741f092869d0b161c2e891749cfb) (ReplayFast.packedGroup 6 0x55b4a5d93a106fa33a2a5dc37d19e551fe33b94bb274251fc6c354bba48e16042f18d971a72363c28d819529c1503691b85d5011a164c2fe84f7249245648db85812ad2178c6c98da11a6a33bc0ca947f06fa5032924d1b7011a492491b85d50b2617f425e84f7297655dc9d0836719d155de1b38ceea9770d9c6795237aa4648da924d52322b248de9248ceca36f55a404685e3297617542c9915921c617f46bc8d751ada35c427b8d6f246e34ac0ca83b92941158e2b1819b236d48de2e58371184e19e41b88c270de212f4abb88a9246d55de3d4949aaad3548cab4808caadb16042f18c17032a5032ab5c4190add55a62ec91c119da339c8ac90e321ee33cc6778ce5097a13dc9d08ce8aa4717ac9248ce70afa171c2f594bb09a617bc2f592492a4617ac9248ce7011a17aca5d8371249215f42e384d30bde221c4298cf318121ddc33e8796a9774924a5d8cecaa3b4f4c34d54bbaa3a52eaaafc04308955476a8b924919ce023492483710b8e54746798cef29d23022a8ec5c7011a02442cb819d039205942be85f1110a1ffc5be80bd2a393b462e38ed0aa6b1ea48cb5523910643cc8e68cd2a2ef45dc430531789b24c5a96cca570bdd4afe3d48ecaa493023495f924925b254eca5352d986ce34ca924d2bf0b0217242f8888321e647342e492bf0b0217c4443884910a6108404691c1292e34b4269837d182e19f496c9248a92f0d9c04652bf811a4704a658367292d20be45d8c01105e22f420592bf24cd46ce1be91b2a92f178ca8b8d7f292e36446ce8d330f5246ac0ca88d511b6465c89d9534aa2f15f42e485f1110643cc8e6925f1a71532e6b994bba4be35e2a57c67924cd529e1be8c2ea3fb1de48fe5301832e05bc0e451b38fb2305a046c08d26324c048d9549d8dce008a980c08d2632532ca5d9301293a36446ce85cd02d60eec3bb851b0b0a062c2f194a6a93b52bc980d30103165272980d3010ff154560b58530a603221c8c594bb0b0a062c046956b2ad205ac27f81af00ca4c02a5dd4bb299733b43fc88832abe33caa5dc18b011a1db48bc9569293a52be2e49577011a21d601186e701a621d29a9c5c920014d269a98022a60305ac2e6818b1106221487987ff10f64c040ea52fd82d633aa892c00b003a05f248dd3fd1ae5023648d85d522b2438c0468b2b16662ca426a8677166e14dc59684f721ee532a29bc4d52741023648d9159011a36144b78d80811b246c04691590baa438c29b818b2ad655b41f284d50cee449471c84f7295d14de6bc8d750eee35e4a9392fc811b062ca8a9349123643dc27b85870b0a062c8ac85d50bc655b4a578537248e46440468d38a95f4b246c74537a2b2062c2f1858521ee13dc2c385d50a6e50341b294aea81b30d46188c2b0eee46429a4c91b21ee13dc25e818b0baa438c8ac8d791aea35b46b780f32975246e48d91b39662497c59b491b8b0a46cca8b9349281a35fc6ce8d910b9e0f940b5891b0a5d4d268d995170b0a062ca918d7f1ae63644049816b2692490aa91d1b32a2e50360c587f9110643cc43d80e1110e462c44287ff0b0a50340b5956aaa2f062ca4e92452afa1db40c587f9110643cc43d80e1110e462c44287ff2af617642c29517281a548c0b2853f07c65604abf80650369560692f8da0aaff134c3fc8885109e1724183814d02aa02f427c886124be363aabdc18b293a4914abd957d877633caabdc18b0ff2220c879887b01c2221c8c588850ffe1614ab4940d2af30594884552382ca5562a06c18b035e0194a0653498b9e1fc43f990f30ffe21ec0ea80e1269150365be9349817a548a8d9c18b23661084a0685cf2aee30bc9a48d9caa431084a9055778fea55d692f8c34aae71d449dd556182d648d28d9d561075e46caab8c471232d55862c293fd1ae633b4ab09108a367062c9429245101646cc6c8535381260be4a7b46898bb613fc049917907e21d74226868926a61a3a8c8c4d523221bc422b840d10ba4dc42d08842aadf45ec29f858921fd55b69648da0aad74b246cb5569a59235e2ab3c4df09b235b2ab2c4c71b15558e3238408a49334ac9248d30a81b36146b68c29281a2caaab0c1652a61557e8af928aaabb3edc12d8fc0aab701040c14e2d808638b2aacc4df0b02176496d510389be5562420c4df0be920be3bb882f2326210446b9102aab3220c797555785923f82aaac19d0785554e180941caaa314e4981917aa7071ddc76587970b3a4e0a765c7771d95540e2ed80d30dce540a7f3c6771fcd2f8e3348be2aa9f3ba47db825d1f8155362cb8177008d45662ea9158aa971db48905115860e4452125c24b1d1955267038408a9ef13fca7b51dd8eda4772a9ec6792a7954ee3bc953b235d551e87391beaa8b1c1c7fc54878f1a1a846ba9487184d550e3708301057555061dd81dcaa7f03849df553da4ce54ee45e8c0123f910ce20684bf086554e602d8254aa6f4844010553583be115422b80e1225636228fec195076a47f2a99cce5181246bc669482d832a0ed441691ccaa630ebca0954a7a94e4a143f888651016109621281aeaa5f00ec0bf552d8602008a9c5c4c9081a03cc9c5552b81a6008a43ac23305f20aea1f4c3e910e954a65fc833922f10e8e1d18fd8aa4f0eec6bc55258a161142a20c4c101e651029bcc45726f1548e0a682f90045)) (q (ReplayFast.packedGroup 6 0x90415b860f2b1b02cc14e558b8a8e154421b55899d9a09b43f740478b12011a72dc3ad1d95396672c8e5b0b85561e2be85f4ab0b21648af951685d3091c1745349a2be216437d93490f7d560e19b93ac9ff709a47fd40c7814a031aac0c66b083d0a6e35f829aa203139c880557f8b8e136c2f953338bbe171c999521588ae131407684a324a24852abec15f02f955ee1e0956c9d4b138c75255778d2e3cae04a915290eb138443a499f89b63cac32d4549933e0e3a24ec549093a2132a8bc4a50946153c9a750ef81fa43bc10185ab0b5e12d4a5cc56b03e12df62678b7d1106545a9c4c457098a03ac2e780c510f652e4404880d109e1f9c9c4556d833207fc0fb556986aa09cc1275565a6963baaa9ec10f222a35cc2718d98aa7705aca0955338b9217c25bec85921e62df23c8c80d0f22217c2a184a4aa2f17cc2fa859b2a2d4fd69a8888327e94a062619280a1df080c87746bb8b7e1aea9e6c5732799423e2ba908ea263165c89854678d82519a64ec4d119393cfe2e68f3e9f7b16047de47ed89961fb2976c4bf25d9079e0cf81e6a6ab16049aa52d58af24b528a5c4bf229538e62618e38aa470ecc07584cf2a4554ae34387a0aa473974780827aaa43153c3e3551b8ec645e2a84c697089d4e1e1dd93869cdf457c87987a91cdd521e0ca9486a70f43cc9c353f581d6133ca8485f50b36150c0ee936527e9545e2a394b981d652e4251550ba69a5312797c4e11e5d542626785f326a2220aa7dc415089153860378f0ea31f463c2fa4e6da1e6457c73687c4a9970adc32482b0a98b220c2f954bba2ce17ca61dca4900de30eaa53d18d035d525ea85875688231bec2678410a75713949d54e178de6385c3e188db22764a12a43c77f215d51fe348844ca6974d2c46d540d91862d1295ac07325694f96325848ea7430eec7d95391802a006c1ef810309694d46879929ea6931304a625323a1e61b4a984c45508ae44ac5ac52db8cca1e2a91bc4f326111a2e3459236a59704447835299a6461b4a924c2ed025148de3418628a43734342668d18a36f148c9f251b389ca17d28beca85099e35ba88ad115150a13946ba471f8cee1c7a8a1c4e1098e2a2288ac4e109be2a3a873c6dd2435438636e84fd091d431623184b6a1571b9c3dd4f9d89ca133c6a94f3588c613ac24a4f0d8d2a1122363c85921e6168c36343fd87fa14e2649c57d0cee210426f888722864b6a5bec0eb16f910e664984389c8f01bc8704b7d83b2154425248c388c6139c9bd487580de04a213dc80d21e6217c441827b094120be879885908ae03ac3634791901a43cc42f888308211b4e07493be8d13050c0a08740886b106444d4349811a46dc7ed868919da230c21a808d16fa023c04280650d120d242c08421236e176c3c686d30d42547c67784df19d64274417888709da21249298ce88da702142ed85050dba28f424985bd080e192c3dd4435811a2df4047868906923c340468b7d037e02348db834916fa023c2c6852100ca16042ed917d0a721d441ee83e31c8e230c51e951f0f2210d4462840b21ca10e425e84df1e6a12544e985e70da621d251ec5db1479391e1f1858108c6391c21a867d1856172426392cb1e7110d62c0879121ce10d2723c46508c616c41ee8521081610344e0887496fb46dc0468fdb0d1233b434483490b022df47238cef09be17249e58cd29c8f391c1b8808c9e6b137cab24f0d8b0210842e485f1110e214ca994e47869254845bed1b70dba141434483490b02176c2e485f111062164461814f092a038422a84631f3a33a2461d52b236d0976786900d04ba40c243ac19d0b1a0fec2b7878721551a2604691b71fb61a24a4b8d33069254ec43a8c2e905f10847f591b109be131c2318d8a8d13525ca8b44858b9243145be4349890a0d248db86890f1a4d241c64485869202348db8fdb19da023434480910b2e06740e4816506e20d248db84ff090a15f42e485f11106221487987ff16fa02f40a780e110f6154c67787d918110d268db808d090a0d247ed882f1b3236442bb808d236e3f6c1b38d330ef20df4a9e8c2e905f0234344809106ce46dc27f84850f1a15f42e485f11106221487987ff105e05945be80bd029e038443d8553032a46cc69a482f8122165c98084ff1c8e0df489881c923d2061c228844b10f652341fa80e12a120082242d1b7011a1e342828e4f246e1a240488597105e0e34183941f222a1a54029951b084e0fd41f984851186157c2b28415082e3cd47a4482f811a1a242cb8091246e46dc28283491fb6178ca8b8d9d1a6636441dc81950aee20bca53523786921a240468597033a02440e4816506ce46dc7ed8ced19d615f42e2909d110a4344298852f0ea20f8c7c94689a36e02347ed94ca869302348db878d238216341a492370122391c27f917907e24a644c28688a46f48dc0469249236d47462be91d0a46f0d24046858d236e1e341b894fb069202341b89486869302348e091b70f1a48dc9a8834907194d4604691b7246e49267ed8d731af20fac6955237811a46dc2ed91c10a0a1b740ce8e910b1a33944c2809107e24844225848f08ce44628dbc08d2a4646dc2c092371afe17542c991590bfa36146c084bd09ee1ddc6bd840d0de24e449a85237811a48dc2c991b70baa17f425e84f724924564ab4940d28fe) (q (ReplayFast.packedGroup 6 0x235c868918b0849191e5638b8517324fac1b18b86880b1db42ec954b25be3a143da87b702f6191c24387ad080a2dbc37453eb970a063c2ec91ab11ae236c8b987f917260dec2c380f1172d489e33c9226a68b04440d7407989a201e2055c0ab01b14b560098019020d477e0cc81f0a0af03b48ef47ed8ef206541d5858101d61fb40ef505595220bc46cf40b5816a041a791cf2302223b7a6ffd05520b21c3c82b4cbb8cf62a722b1c1970ac52e2637986fb19752ade33c8dfe956b10342ef85830a3605ac2e692d5035e1d443f887f710de43943b992530ce21e82559c141026207c2558c0fd1ddd07360e681f08daf1b5c5c44a978dfa4dea545c1ff0c0529ee0e281bb0add29be0df8035051604d49f5406180c251c2524c6fb01da4d143df4a35a5a6153c3df4a218ba653d2215c4d90be5082e51a8ab504162adc3d483b1285e2882105c20b14f629242158ab10cfa19e454b8c971565288651085851d9528d6545837b14dd082e55b842b156229bc5458205041628d4510818b25920dec55a4a7b80962a2a215cab728b229ec21591aaa8b32a2c1b18a6e885750bc46d842b144150be545837914dd504636f8e98a7cb13a48625333ab0a220a98ec6f31cd906c60c781b09933140436e85d50f721ed464c85bd27c94bbe37d9370a5b345cc4485241a19e55428f7c0cd01aa00827dfc4c102ce4ccc4414c3b9f7e30ec039806d152d3efea448b3c8c07164c301406186b60182249c6e109253d6e7ad8fd51f7e3d827adcf5b059e0b847dc4f5b9eb60b247ab4fa5801e001c04b479f805e00c47d244458f3e1114350439f89620e7c22551db840650d28aec6410d3d453e28492eea1df08248e150a18b06476a751c59722320084040844a9ce7043c03794808cff03f427c867e9bf7072c0f84b9b8416470a4c4c4f721dd066e0cd81fb01f207c2389c0910b2e175c1f88bf909fe553422581712232032c98e46b78986453a1d1c3a31fc512160088017020d11ee38987192115111e003848484ab001400881832261037e1bc847b040e0bf404894f701be111c35b80cf13120e0c7398b9b02ca50d46828d170b960db466e8d210ef2165c0c1801104aa149c0dc8d2123de1d443da82430dbe51ca5f2c4c322b92e6e0488597226207240cb922c9313165c1038379070650bc60746b7840e0bf41e9837907060db41e482fd040e02440a6958f2449095612a948b0d6d11ee06f804b08f51ec6378958488f7111c06f820701220bf4a7b8e7308f6061c0cc8197033648b4a6e814d02ae038425e84f30b9226243d88bf117b62f945f5857325b11ec60ab84bd029a03843d849898afa081c04882fd29ee111c739847b0336065c91685c902ae13cc25e814d01c253740ce8199030e17bc441888710b2214c4cb898906f22ea24c4c989295e0de45cd498981c22de49408b7a8f634c6c2f9447b840e024417e8597039211ec06780410f620aea490d25f18cd1ec60488597040e072423d804105fa033c003941705611ade86a82550cc6113a242c0b3299511ee23d86e5090a560c3da448585fa11ec30786e527e111ee10383790122165c0e480df05fa53dca08824108f61054227844b097a198c338837906da17240c1852727a637ec60993d712f911ee103836d06f202442cb81c901be060c008825502c2057c293801704820bf4a7b941102ca39cc223847b017a1adc159927f21461b7c34d9473089a113c25e856909091ade103837901220bf4a7b85970392037ca088183002e149c0af816108f60db4008825504820a9c35b850b0e571c2439e46b7854e02f4103809105fa53dc2cb81c901be50440b28e73088e1a6c418844d089e12f42b4837924fe12143b887b4890b1d3c3a8848512ca316223dc241040e024417e94f70b2e037ca6d8e73088e537415d94cb0d361adc227846d0c5215a42b287ab0e9e1ec42e1444781be081c04882fd29ee165c30a861d001600741c1840906f2111c0c181c8888f02442cb856b28b2544c34d40df88f60bf410384472482024406f838329ee0de41b6872b131224844bf893f131b1de441649898c4e188c30e861521411cae1bc86270c46187430a90a101fa0db41bc897f131226341d487791da2268223dc20701be53cc1bc8994888f037c11082230c3a185404882fd06f20e0c34d8831127d037e06f83831ce5037e10380912422148417e94f70b2e568c06780c9245a4464898817907060db4ad38eb30bb2568445c95ab0dbe0a9c06f805b088d037e0cd836d0706024429085971d1a51cc099845101be33649e9872b08f64dac75155ab85661eec3d6829c888f51c47068446ab5319c44bec57d12f912162be8484a76b13cc9da55a7912e0904321844e932f15f42e48996ab4b15f498f52d9a5b24a02ad1c091040e0bf40a68eb30bb255348e0838304825082a39cdfb28e620c2ad0c0910b2e112c227850b02661a6c3319204ab3f080c871559daafe566e5fb8126ab331ddc3bc8ce2a26b15f433b85ed226a1e3aa82c2212a0a0902acbd05b205e098c130825b20e23c1c8059595806e4bde32182409a2333741238c0e99fb4bdc688867d19f9564e1d8941aa8f71ddc3d483b11d1d4a1e2c68177250d19fe0cc914903e205540e58c028c5b0ceca3d442f8c5a196421787170cfd564614581c3012d563ea1080410c92) (ReplayFast.packedGroup 6 0x1724a448b230afe14bc1f18115136226cc0c58bb901fa200469f908f1a92176c2768463096e12d4a2a8491091e199c2af80d101961b8c93f91a50b85200608a94891646062c5dc80fd0aa6061c2bf945903e2080469a418d8b925224591857f10d214bc1f1851b0bba063469f88011ad23cfc2a987a923c64ca279fd48924022c8a400d4891646045422a84571a92176c27f8491017a20020c6c5c929122c8c2bf88690a5e0f8c9e68751211e131c6a492d1110a1ffc0ea80bd21ae3222024c049031a06ba78ac20d21b93366106884494ff457c08a82012692354c07e81f103ea15ac1d394f7097514c62e69514822b14c425e8f15022a358469a85d51f690456a448b231ace161429884bd022a29fc4d889b30b924c3c27084db1f3a1fe469f8d4908c6104c461888521a254546ad85890bae0fc45fc93f92202112c2488cd9010602a40b98cde9e2b14c408a8a7f29122c8c78a8d610b9215fc27084db0ff234fc6a4888521a25454a8d8d5a9e2b14c425e8eb68a6334d42989489164629fc79f85d31e82424c6a990b91a7e01bc85d82051e2a2ee285dc11529122c8c53f884521ba356c6b385cd2a2a21ac872804b24263082849c5d309d23ed608a8a7f29122c8c96f86011ab608144028bb89e7f14c408a9489164629fc6a48f3f1ab6161c7da87fd21e656bc8e38bb89f6b493c0b2954b19bd3cfe0b585791e7d3d06a448b230b0642e469f4847818a20bc3f08f408cab17442c394be8a63337c08a9489164635842e4857f25a2221486895151ab614c46a485d7110e212453f8fb522f2211c69f816500de14fc1f186549f6b0454a448b231ac217242bf92d1110a4344a8a876d1ab5211e08a9489164635842e4857f25a2221486895151ab614c46a48887231629fc8bc91651a7d14c608a9489164635842e4857f25a2221486895151ab629fcad08d34823b00cc04c800f01b10456a448b2314fe1d442988bb90316045408e806f1a7e211c6b085c925a2220c44290f30ffe21ec08887c703aa356c0b285890bb245ea423ca7f29122c8c08e806f1a7e019408a853117721d4442390b91a91211ea448b23018a211c6ad816b0af223343e383e30ffa530c4178d52908f03142e794891646062c742912107c60594730924f1012200c897887b10ae354c070847d08aa42f208ec1150a622ee4a448b2303161d4453f811d1ab63ed46a485cf018a424c742912107c60594730924f1012211c3f98803225e21ec0d788571aa603842c1847d22d634fc22a90baa1273ed46a485cf022a14c45dc94891646062c8498d609f6b29fc2988bb9022a04746ad94891646062c3a891791a7e160c7da81af02ca4484ad18d6110924fea7daca7f0a622ee4a448b2303161fc487992a8823b5224591818b0b9a05ac2bc81af0fe21fcc8c590f30ffe434444381d90f8e493c29792d11aa602f46a483e31ac2118c2e9811989d2124208ac53117725224591818b0ea229fc08c811d1ab605ac2bc81af0fe21fcc87987ff10f604543e3411d94fe1d4425e959b25be358208cd4891646062c037811d023234fc43d88090ffe1f1c6ad959b22f235846a494f322411f1e2e6816b03a914c653f94891646569c6ad85310f8e01bc08e8d3f097a3ed497c8d609f6b5224591880182d651242e693588f8f14c425e94891646569c6ad857902d6173453f8d350f8e35842ea82050c011f1e6b484bd09c2136c7ce8d3f1a92118c9bd85db0dd6522459194730f520ec43fe880122be462c98a87c68a6329fc7da95a71ab656b429847e399ea4d02298c0e10ea235a42f087b521d214c4091812905d653d2298d489164615e40b585cd0a621f8aad6d5ad1ac229fca448b2300de34fc2c795af1a6956b6ad695a78ea229fcad88d612b4e566e27084db2b35568e3a89489164645e42eb95a2ab6334d42c395af840a44e28b5d4891646102c2098d3f0b0645aa897c80310ae20044249489164656ac6a491791a7e160c03784cb225d56ae2e780c529993ed6ad58d350ea208142ea91390aba3ed2ad5ca7f1ac24c3cad595ad9ab65224591816b0b9215fc2f788850bba14c62988c88ab57358453f930f2b4f522459185c90afe17bc443918b10921d4469a85d92b4235248bc95a39a7e01bc99ad28326695686a448b230b9215fc2f788850ffe337c443918b10a6493c0b291a12212013c6b38d3f24963082acdcd4922f234faa9ac5d90b85547637d8ff8aa27082489f530fa61e138469f54f78dd61f0a301c2090c053f9621083e509ae3ca49868fe4a85f03a4aa0530f89b63e748618d48a3d735a42be930f23d514c686885310a5e1d44a1754f5817a03146448d490dce0adaa79c165249d5376acd85f2a91720bc3fe54899a6a0de466f54818b2a4a92a2cc5c90b7e45fc6a994590be151ce0ea80bd092a1b9c64454599106457c6b4932987624ca2a17c7ff07c6075405e90d71a9235a42389534a1af176c37390d6a167165422844b1891212c2321c4ab0e0d0d161d783448c5b190ca8e43318c9a18b212ec331216508a61148ffd04ca0972114c22904d6097278ac0eb216910b678a9089085a41f29fcc5d707e2123a9f5c3bb237642b40ed526d85da0ba25c8c2b100452dbe93685f0884b1ddc2f08ac70c8e16145c8851b0b9a05ac5c28363170e063c9fc8b930baa32dc5c591ab11aa)))) (q (q (ReplayFast.packedGroup 6 0x257c4ae867f18e23b440c68c6f18da176c36e932f0f4e489438987b30d22059463987511ffe31e250bc3c1253925ae1ec8ccb12d6285c581496b947a25ac6464a3d8ff2221c8c5857f031e31ec51e880f241205940b581b5198a01cc8848caa947b013c0114a1780460de463d49779e7210348aa4973899a1bc44b948438dba176c3dc87a78a0a1b742ed85bd0b821eac51e848f15661d0439e86411c551d7e2d791948ddb171c8d588db22e613042f946b383e216fc8bf46479176203a212c677257d101646c885f247d0f6620283d90c8e29643598023143e56bc4228571084a334458086ed198518de0c7928e884b10940c78636884b2c0c1d687a91d9619f421246b3a27e191e1028022880b008c1ec81d71a7e175450f8647191a32dc4228af114b2101452a840f809639ca202d1c513121c1c5c48ff887b334fc1ec840f0046287c2028c69143e08342028a53143e10143598c77143e17543af8405032a12f405385872406455c27a8c6d18de4d7c63846b3943e083420285d50ebe1c343d38a1f080a17543af80a70bca46b47b4876300861acc85d87b48f4f287c386819515de31e41248c6d217213bc9a747a589ba460a323ca1f0c8d103e207921f158d103e20783d90352191c883440fa61e0f6669f85d514b244fc1ec9159081e2e5c5c38b950b021de498c8b8d1732178452c91c30c022b1c27b818f23222e3a207c40f263244fc90f8b0122b2333452c85d5196a21143008a611985103e2f1915914b217542c08349143e356c4229319081e06543bc863715fe2be457b9191160518de3bc928d084b012c407440f81962bc46418c851c7232021ecc3d90b2644e21eccd3f0046211452c8421227e46fc667842507b229545788b8b06ee39ca1ecc845269a1fc41ec8a172396082a1ecd09b102223740ca83b90efe42bc3d387a50b3a29647318e5f227215c49cd8843081e0f649a688650fe2211489f86371dd62bfa31bc06f0fde25dc31b8cc2a37f008c89f8cc701b63cb491c923b091a1092667ccd1191a298c5818249199d34fe69f896b92d6008a863d0c7219e025a122c40d09921bc41229342936301bc33b84e3237e231446390e5224e26c2202c405014d4d3e63b8a5318de4e24638475f8c024b7c05343218ebe0c8269fd21f1a7e4c545775349a15a50ba31bc53124ca18dca4b53418ea214c269fc02306c634fa999c16b197934fe01181a91a7e191c1b7818b259231e269fc845171706a469f8b8a884b10945cb53238b7e123a98ac36300454c3e1068022904b063c3bc8ecd104a1fba97cd09d25534c8c441529faa9e203a167c2cf1cd9487e50f8022908f131442351e38de232a49a1512983320f040f94ca9a25252d446a4a598046287c52c483b90764a7a52cca590045329e2e984e90c01328e3bf87c494b350a452c4b8b83023e3252ccaf51716296489c8587194605ac7c68cf526823ba490f8c9f809e203a5c5cca7171632ac2f08989194244fc89c8ca90b0e4c643bb8ca3193e146c2e684570f52478c4b34ca7994e44fc6544ca78baa4b0c653896f195549760c59388a47b1dfc1db92eca35b44fc8d080a69d4b522c9274cbd8b0646b2530c3e50af205ac71c88cd197a031427b8a6083bf062c0748ea503bd484e2e98b9aa20b4414ac040778aea0f9425f840d00ed482e0b5806f211e538c535518381d2460a8f5c01f001a05f4a364a5f8bb6297a0d1c7eb0345473e0c788baa36f00d49b44ea5a1ea3a924cfc5c7133d46962e493caa3070bc406294b6a2d701bc20680ed099604a492884a4a2cb151c2f7512f89fe1252880c3e52295407e18483d2a03340641ce901ea1f30d5470644038086100a85dc48727491ace2908f690ec646841fc87b52afa1acc1fb50938af254ea7dac57f1f3b063c91e4f419ed21d8c2ec8e0724153cfe19b83909def07040dc856e9d4f0944700824f0c3600142294d698036007c0e791b69acf1bac278937a9ac301cc0b58ea68eeb01cc2aa423d8eea08f43da4647814e08143234d5b841a50f26a9c06d2169352628092de9a7f05ac6394ab580de2ad269ac84524ba4b7a652cca5098e3bda652cca50982327a66fc6fb2429322625a870a984316348ba469d84f21a725dcc03927492c8e19b82810ee929fe05e82ba936708241a449b1ab164282453c1ff108903c60c780f09077204446e880d10be03ac3789516843718ec1f793a7043520e603784cb02451f46966856e8f93138c9e480e90fc21f9487988492b16077a3abc40d0996129229dc6fb0a7518263d487c287db0f5c31b83ed107220ec45387570c121d0c3e887c892e74ccc87648578eee0632400d193242d0c863d583208dc74edc028418d9e721bec441885922be4d3c24f408d84260232065d4891646032c66f816502d6356caa58d610b9246848f58d66822b25cc02840cb822a032c6b085d51a6a083478a914f2272211430093191ace34fc2b88d5b097a13dc6a485cd1aa6423c1f28457081a2194435884b10b2439442b867d094210cc4308c2101c2019405e83030299032e69a80cb1ab6337c644818d1ad21db42e487a90792473c3da85bd0b821b9c1bd8d491ace014453f8882831b35a41d8811529122c8c64482fd07a608048c18bb88197522459190f929122c8c06588870ff1032ea448b2310d206346a992010bce) (q (ReplayFast.packedGroup 6 0x493c46589f7017a25ec3b290d686bf0d7c323837b134924761ee816502d62534503464786be277a1e7c3dd098e3da4034435f839e00a448783dd0f520d7c4e7890911de15fc1e7892d0c8e26a43bf83ad0906508c4eb89ed0eaa3da403489ba8c8f17a44e781a5171e263c2ca89bb098e01a64e3857f07ba05ac465806912ca02f471d875121ae008a1e7c1cf06be242401489cf076615fc94290f31022220c46e890f13c642742fa89ed14010d7e0e789ab06be0dec482435f8c361884385801b053a243c37d83b100520054323810d1306250448e8f791ed60f3c7b7839d057a3dcc1af8f66923b188400d829d01e6413c16982c1123a0bf482c902706be0e7482849838c42006c14e861b002a095c1e48f79205a0b4c82049418df6191c310801b053a3d840798fc9123a0bf47ea46478df60ec410089831282063c3234983877a3f82323c3b10f5226bc3238fb292830e141bd89830efe4ca446b9193117625024d5c9ad1356238a4d6c02911ee073c47083b11c2e062c4ff49ab839e186c310870b121e1bec1d889ab0bd22384006801f034a0ef44c7820b02fe05ac7cf49ab805223dc0e788e1121e23ac3bf932911b645cc4878a6d25a124e61d583ad127924ce9a591aa9147006c00a81fd0332041c0fb44838b9217344d641cf870e0e044c34029921e00a40e784832a2623ba241c483125a07fc89f45f791b2217c9ec44838bca38f44d485df07ba075c0758e2910223da42ea8eb71ad2271c25e87a30a3617344ef85a517ee115c4eb89fd137d073e1c380298b22243c01488a30ece073cad78934839f243c01488a3039e120c22b846f001a1d9c00f817f0bca177c00d851b0b9644fc102820d01b2238c0b584c5018a493c78f87fd0bee20d43d18d6889071644ad788fc839f243c01488a30ece24cc0e7890d090623f2499c93513e2120e1028482839f243c01488a30ece24cc006801f02fe1794291801b0c3600544d585d313fa42e486e8099040a073c4718939125e05ac03790d9127a1bc476c49ab8b2256bc49849338b22177c006801f003600541068f15233250d42d7893113de27848b1851b0af210344d589fb13ed228e2c8892d12122e3c3b389a9138e228c4df893311de080c8cc4933831e27f44eb84d10b223adc27d8ab51375228e3b389c70a3624240b585cd0b222e3c00f8625065600340bf85df003611bc22b88e911de0364062924f1e3a228c3fe48e9840644fa014c90f07ba00a47b485d51d6e23a448489c7126623bc8a7850d137638e44eb493387ba3da44e385cb00ce1ea44ef48e9a27e17541ee8f6903ae17941068d690f46117c402820b0b9e019a402c4570bbe172c8cb806710124dd447d445f88ae177c48888e11232465c4048e5c83b3281c5078e3913d5019e0c5927a805344fc75b802900ce140c477837b11d1019e4df820d11e500a62ea83dd1ed2075c2f2878d121e177c006801f00360054499890d13de062c28d857903b235a4404880b0f461734402816b21a2462c426926526de06bc22f802900cd24ce49990b9172a062c0ec880b2316270c4f493331401270e75b84bd0baa17940c581d91016462c07581d71ad21e8c5fb89c3266627aa5fbc81111ba203442f86f1076654842524b95a17224cc0758eb7097a2454485840d12321bc49f98e5c94db13344f688f894030f747b48a0493d327f485c89e893ff0f747b488f9041627b453649fd8b22455a3aac50b0ea927ee0c7938d2355278e3d486f10f85270e1ee8f69140d26b61ee8f6914051d9e1ee800d003e38c4742876702f9263e2c58785245d25362c587670a7924ce2808e4e921f270c5008b9513fe2fdc4fe8a1f121e16144c789ad0baa007c006861b0c2600541d689fb282624cc1028845196e05fc4f1804b1cd225325fbc98f135a2e544ff919f140104563bb8114931f0d8c4c749698eee25a25cac37b131d0a261449594971f1e142f481a5245d27ee1ee816502d638c44fd4b8d8b7216cc2b745a78b4e16a49e94b8b9fae098c7e04b898b5e39da43acbf710e92be637a8d8e95ef087497b4af58bb245d2559c5c90fb2154c46943ed850a560a033c06707d9298607090a494b332749294a558aea4b9c8474a53866a42341584a3d82263b023a4c0a90e92515a4b8cedd073a3b82219c40d07ca115c21991e1094125ae2e489038f524cac8b080508f671ecc1ee8f6892031bc47fc47b38b163d021a1c7f9110e3f5c429918b2b11037640780dd067e24041008ea72a0d03764b583a7101e091c3d98201067e17a43bf91ab11ae236c8c99173242e0d0c1a58187031e452414c80dd1602240c86a8e011c1a07c42d785bb0b7e4374a3884bb15fa165457c85c90bde131c57a4903862e210a06ec201101e091c3bf83a72356235c8c9834b0f66063c90b8853295e037457f4901901e089411182271087091c815839d20391ece10083d912d603741c3880f06f231d463c857d18ee1e9ea3594ae81bb1e9c4b583d90f6603744ba807512051ece4b880751201191e8b087f881bb1e9c011830912d61ecc323807515f203f427c815502a600cc0f3914910860372323c3d90c8d1ece1ec87b30c8f31d457e91ab031e235c8c983770c8d1ece19f87b306ee203c37d82471ff238347e047b380ea2bba3d3c023061225ac3bf83d903320de41db8c750b92) (ReplayFast.packedGroup 6 0x220c4d290f31802238c49e820106c60f4c4db83a7009e1de40c7834b048e256a471d1cd11c30d8c4db48a38b92228a468c57d121a24643d48fbf1cbe080447e925f1231117e487845f0b9223ec451c77700a21be6441915f2651117e075890f08be1be448c85c90afa133c2f7888521a225ec503934128591be64bd89a50eda50b222fc5c9121e133c21643058b1209ee2ec83dd001a007c37c853881d70c14075887f121e117c13d85530eee24f44f584c701e6265a13dc87f0afa228c49e89eb081a131c1d780f304f60772451c5c924be0634497445f80d20db40758069033217a44878029060a1724184887f08be5242309c7a9075a234222fc0150c36095c006861307060de40e3869f048220c44a3895b27ae0632182c06901d60394487836d135e0ea43bc887f13ce28343d492ed1cd627ca075c0e5060a23dc00d801501d6041c03481fd0332243c310801b0c3600540fb829d0e160ef40768257114503ae072830511ee243c49b80eb27a22832182c069121e0c1422f84cf0afa17242f7888321e6238449c86d3001a007c00d801506da248a470c4cf0afa17242f7888326a2323c49e445f860a117c03481fd121e188400d861b002a0ef40768257053a041c38588a39eae3d6416a8f6088bf228c034430580d2117c47188fb0b9222bc18288ea8a030de44cc445f8b9249a447d4305877a228a072c0e5020b287c03440e580d20394106915881cb0c14034890f0bbe0394280810511fa243448588e10b9e081422b8919108a1ea4488851b07ca260a082c0e5001a005404c8501003603641828069121e117c478820511c60414497806f018a2412478c00d002a026400f884502fe23c4105915113c923c61ee816b1f163c6c1f280c511e1117e49889e111e60814a41430580d2179448781d7060a0834072850111ea117c2ea8d6888bf1e8c22f88ff100a082c4f2806f108d23fe64a89f691eb0f747188e85067247aa182c1d700d2003400f8c97108a05fc4a082eb06120c1447a942b11fd25064a0800d003e21140bf8c97198e075c48783dd003600544c78105013244cc47088f311e2082c1f2816b1f15263e4a081d7003600542868e96928300344228c97198e075c00d8cd701b2143403482ff001a006c00a804b013a04340aa445f88be243247cc4cf099a23e2072c3dd001a0f7c00a858f1282141c07246f98df245d24c5c0c114ae48fa46fc6f12111232e1ee800d003e38c474286f98eda05f237bc2032631124e28280d309250f5625f8457081a45b2072c097089501a6034802913b6243c07289cf07aa277a2fac4fd0dc24fe21eac8ef099e561c441915f07d1039603488ef121e277c1ea87a9240603922aac5851aa501a603480290aaa273c2fa892d0dee26ec9018e808def276c4d98909128a003430d8613002a108433e80730d3e027478945f5840625144ed83dd001a186c3098015026e476c98c8845121226ec34f809d1c7619f40398f0a8b8b103425f845725dd1556014890f0b8a17242aa45c5899a13042e289d68aab276c28ec9df085b1ddc073c7a90afa4cc2034c02913b6243c07388ef00d2242409b89cf085a0f74a0f89bb098e15f42fa888322be0fa44ef442d921e00a407388ef00d2242409b862113b6275c4e7857d011e0f7430d89df0e021474378948f085a26ea09bc593041244e2034c0e711de00a448783dd026e275ca0f89bb00d2273c2aa85c59cd626fa2aac46f097e14341ee92df1c7641da034c9d707ba507c4dd84c700d20f74a0f89bb098e0c1c4ed85850bb2261c3b6853f02ca232c05e94ad0045147e101950c87d31ea43bb86fb0f7d04de1f4870d01ce23bc014890f0c42006c30d851f08421324a47829d0e0a1bd4824907f00460be483282c11efe04dc7f9451f8052276c2c280e711de26ec28ec90f00521c3474089cf099a18844ed861b13be1c043d486f12686421446d84ff22e6059c4df43e98e1a039c477802913b6243c1ee83df0ce219dc4dd8e810126273c227844d0b1213fc4e389bf0b8a115c74f89de81cf039c1ea43e79c1615521eac90f13ae134401489db13be1ea4378934311b645cc1ea9587139d0f56487802913b6275c4ef86f10f524d0c46b884911b2217c45683d513762354310861b0e02043c2ef800d003642e44df80d908ae03142e78e2110990f5626885810cee103452c40e78052243c4ed89df0eee1ea407389cf099e15f42e4933081cf1ea44a080e59376103408788df0bbe0f741ea800d003614044df80d908ae131406285cf131638c40b2924f0ffa2164a4d883509421be437b851d0a3e387c07280e707ce0fa24c5c9bf0b9e115c2ef89c71c76146c4c1d3932b5525061ee83df0b1e141c786450187ba00341f0801b0ba6455c85c85010b0e46c424786e101ad24160768ebe8c8f01bc32385951375191e1ee83df00ca01bca8489ba879f03b49244029920a0dec014435f82d63b6a0e7c6e71d3100a64a081cf121215fc1af890f099e00a432383dd1ed2271c2e290ed2a46220c496915f235626a45c78595079e26ea4afc57321a52506482802906f6273a48ec0eb0f5213445fb4905805226640e78905121e0d7c0148483099e0f747b48991258a221486887ff0afe1f1c298816b249e02f44af875121ae262a323c919141a133c2bf83dd25a222144d287ff123a))) (q (ReplayFast.packedGroup 6 0x1bd490a4ccd81da4a02661c0171a0d32d62e085af2895327630c910c95cb176c85542f790222374775429fa8d20bdc14f836d05bd0d161cb8fd8853f51a417b834528d20bdc14f836f05bf0ec41d48c24853f51a414f83cb05fe0bdc1c881a503ee2b94080805b0e0e3f0416f8ff895cb0bfc17b8ae519390d0627291a4853f0f2c17b8363053e380c7f1429f87963f8c17b8363053e0ec4612429f9fc60edc4ac8ea71f820b441a08fcb1fb20a7c1978cab9e5a07447c64c9d87963f8c7e082d105be0b747e58ff923ae3d8a572c24f04a60d8c3348c11182a1bcc7fc4ae195c20f945724c8f86f2013c04f453b81da14ea641c597256d2646370849301a6141448582b70932519c4c84c8182d647c490040d18b7e16bc06884ed01fa124401c814e98ef42540c5931a98e71f843f390f31112459443d4c718b22296a5fbc16503612e5633b84e30e492e3e1d483af175d2b5e2ec94aa956b05cc5fc4a979d0a4a4c89042d98c1a0b623adc75b0e9d12562ed849494db04c4a2b4a598baa445a507c58b0add28363dc85db01b1282676b93e30ae615e45b24a07800a4d9a2aac0e90aa92816003933e9407067488283609403066c95849ff882a29ea4fdc2d11f8127de26f92b493e7190431f917493e315ec26f91a493df220ca99487590ea3cba45ac5c9116927b69548f2e93d7002404d41df875e077a4f4c3af0f49279e60181c893cb06640ff81f293c3453c10749c383164e2a4dbc4e908c64d5c95946c98c6a1b2443e49af83a2390a4d6c28725ed26ae29085272ab5266601c9562932f1494290863f0f361dc24c8c5d709290cc687f833122e9263e306860f0e05260e27084e51b5525ee00a801b020525d64ba84dd09b22a624baca9509ca36a2239c4731e8e41dc23b907a895b179c2af84ad0b8511ce239908308ea3d3a239c47308f23d2a4b1c8532316492a4afc4d71e11256e470821492af1c0c88891228a9b2294366449d8a9a1272223c0a9088d251e2be9382836316140d840778b9601da10dc031043525062bc9264927b01fc9da4939828a564249bc635223524d62e3895e896304cc25845318af214c2498c469152d24be2ea8f4490830f844204083834e020a491ce7b0051245e73e80288d7716dc35d43ed806e0fb2410c2af104102e605c94ce922b3a1c01449139cae00a23ccc5810f3124462c08e46921f15e499c441181da1042486c4c32299242e0699542920b176c8704841a72200a2125c57b1081014e04980528107020c12548ff8baa451a47ec5d129791efe3df88fb95ae1d5a47cc7251c9a43b247bc5c91de523d626d959c91e70664748929c90ef05ac58b43fd8c6200bc43b4269850e560a11dc041066a08ea12fc5d707f9096e134825b200e098c806425b84be096c82e4269a062408c1348ffc91e3130455548eb8c6a418a163c2c9058e3e0a308c611255923962e48e1a82db0824a7540c38b9a030c0b681d491c7062c9f548e18baa18049ae8593041d237e71883391d09091642e88d7048921be3bc818f10dd0cee8ba833b0a7123460328122914703b47c1483ba47e216c402c4570bbe465a380c20d28691be6268883a85530ee43bf82a921351446ac294c48a0313042e385450a9e17bc52b92d288bf03ccaa043e982d63ea21afc3bb1cd9035e33d925280d3062c9f0402980d2035c014835f06f226721afc0d7005201a448b835f136a0d8c4ce435f8052035c4878069142226743bf818f2652235c8c988bb06ee255a075c20d263103968b980c081af243c03480e50afa172407584cd0bde220c443915f231604141f4891901ae281c8e588e11349035e07285c9121e035c2be80eb099a17bc441915f020a0fa444488ad10b200a4310861b060a523c38089eb081a19dc1af43e980d2243c07280eb0b9215f426685ef1106457c082837913490d7e310801b053a1bd439284a505824122082c7a912c503ae07285c9121e035c2be80eb020a236c8b985ef1e7212f473f88f8820b0fa450740eb81ae243c0728a0f0eee245437c87f881cb03ac0348a1f01ae0394487800d0c42007c30d8915119628140bf8701141e05ac37d8fae81cb243c03480e501ae287c08286210c361c041af8a070eee1bc48fa8ff9040a24d21afc06903b3287c465410591962442072c00d0a52007c082817f01ae01a4014890f0c42186c38080e503b2163c85c95af121a23fc49841d9a91e07640b589191cea237a0eccfab1f5e19dc37889ea81cb14a42e68457098603941af81d912310d7e2ea85e50b1e3a04ad78d69127a1e8c402891881d703ac280806881d7035c5048029121e0f74489858501d628343d4877712c6235446b87ff21a20d7c1828a030a621d444ba90d7017a1f1a1afc8530b0a33543cb40eb941227cc22b84c30b9e2834072c5df0f52478a06bc0eb01ca117c48983dd001a0f8400f801b002a228c47b851113e6390406b86e10bb643843da809913ce01bc4cc876d02fe0d7c501451188be039445188f701d6244c48785df001a006c23784570b9e031426280d90a220c145068a030f52146c47287c68a2323dc489800d002a026428889e700de3b1a451c0eb01ca117c4878e6b13e628341d88a0d0eee1ea422b85df1146280c8cb88d52651228e18292ed13cd117e0758069121e117c73588d1061215f445189f7278a) (q (ReplayFast.packedGroup 6 0x214748814f0d6a47a20aac1550066054a168c23b060e516c0aa41e781fa0544067922d03ce106a162ce0d21aa226a14dc6df06020a4627c873c850f15fc5b7420781fa13e425b889b0b7e52e2053c0fd0042079c84c9454813b01dc1e0405780ee029c1b68383070e015c36f8379013a287c4078c7918ea31bc6368c6909a6171c33e877912f904ce2c681bf248103266078c0b09a63032053c077070e0db4103830907a60de43da80c90e821ce427c8029014e04cc2ec92d70e1509fe3a2878a82670c2403b820706f20f4c1b6838701921d0427c8029014e1ce43dc810d8f5a1c2a053c7b50c1a186430e87710bb216343dc83c90332029a064c7b5013a01dc1c383830612015c1bc8a1f0c7a4a9c34f86810cc217642c68af70f722e340dc81992aa214e401f941d045d027603b83870706015c1848505265e1b7465285db0d3e457431f920c80af01dc1848207289e027406983790a160db4997869500ae390204ec077070e01dc103830901be385a03bc309013a01dca0a86df056e033c3da80c904d21a22064c309013a01dca0a86df0f6a088415b80cf01922e2408683d304d204cc11d9461079109f6700862b029908fe014823b0bce03f46b44133861204cc3a0882106ee090a026c04d0cb21f7204ec04f0139029e3d7927f0e72199c3328b8c813b043404e80a700ee0c24407827d053208041e6823e84fb203c315830929da08041e68e0523d908fe70282bf20b5029e02780a684770f845f140a7847a1b5c11f8005021a093c184809d047a1b5c11f804121fa203c19b8dab014e2e2c7fa409d8612027413e827f014e1764143823d047643f419b853e84ff09fc14d815684fb0434184827d101e1cd413e8077061204341e6832d058909f603b8309078e027413e829102ae0f34162c2bf207640a4168905a857f0b1481782bf20390b1615e82c52085015e33180572a7205521e3c09d078e1ca436886dd021a0c24371880f0e56328405387358532015ca76472b86120f1c36e83d9013a1b4439486e3149a203c313863d00ee18a43308663053204bc44d8bee8dc7189c31e804b0d0a328452686288c4f0f7c1f084b300510f1e04e810d06121ed439e879b009e0e44407876d014e383414c429b850e0f1a04ec7350f6a13e4014850b021a0c2404e879b05360a1c79f429b8f6a18f414d804b07da203c331829885371ed43cd863d0bb21db43dc839112ba189a04ec7350f6a143410080a70eda08ba03bc077013a0a6c053409d80ee0c2414d809c8d0318643408770813b012c04e429b80ee176414d43ed80961e6c34f407786121b8c36f8b890f6a00ac03b820128ce1cac02585210bb2170c3d693f12b1a0a8c1f6814c8e57043436f83090dc601dc10087b50722223419b941d1caa1af439e81331eb51b8e1c28bb280ef0c2403b83a707a61b8c08685488dc71b7c3da8309066e5074056872a80ef1b7c3da8751021a0c2458d804b17660e4444083371216507405687090e7a1ce425e850d0a1613e43388a090dc636fc03b919d17ce4a5c3ca46e38b9217bc44190f30dc625ac4b24bb38dbe1ed43cd87390d7a1c249f88b1d800e560a440cb1b00961b7c3da8751021a0c241c883371216507405687090e7a1ce425e850b09f219c4286888096371b7c3da810d0ec61db42a4496ba39a05ac569890315a901de4b58bd916a601dc5a4496b967e50fc5e846e38b9217bc44190f3239a2b343718bea91032c6c58e88811ab235744b58d5e963b2ecc6a38cd7163922062e5807711012c6e69e8b1b19ae2ec2440cbb51aa2355c9348d548537220414d87b8994b1cf432e8740994317643d5875d0f6d2fbe014868b17de411c84282d520652fbe6528cb9195a134c6504be387be387c0144147940a005c00385d9014236ac2c493a4821b051c36f8363021a0804106822e828f0dac1b1810d079a2fbc2ec814704020c243da87b90ed21d743d68e55056637944078e0517c6565a6f2c80f0e72291c702959697df051c0868309014e1b7ca0e82b301921cae0a1872a949b00645264be1875e0ec45f7414786c6051a5ecc53110ca43cc9428be117b201dc5e84dbf9bca39346f580771b7d39365a68dd317b614c48a092849c8f134c47b46278d0a49fa0a3c10d1c8e1b7c0a38689019e26b20a3c309021a391c36f81470f6a0adc1b593ad000e189c2858e4d0e121ce2131ce4f04c609847644e4f9d8609b47984e4d8dbe0adc1b7920f0539189e1848626828f051c14487408c4f05448eb873c888f16f47a9927e821b0434313830906d6393436f87b507da560c067814c821b407c1de83090c4e393c36f87b506c60dac22383ed2b06001406790b70219393e3138e4d86c6391e1b5823c8c4f407c1848e4706d6189a723c3090dbe00ac5c487b505660d8c1b793f125ae519c3d6874f8a4254d2313c80f06aa0a62191c6270f0e0084191874e9c8718643c492789c83203c7eb8fc10532098c8d38ff4853355747eb422f98ea31ec92f8b84813b1c6c14c822f02a6053400780070a160272714c3b11c430ea46b24e1f89f212d270dc00b003a060a70bc50b2461354e6a98c1499b701d466d4e0b81fa4e7a701c0b703e136ae2ec853e9b534f4c34f4d53a4be2dc269fc5d9008d341e340876099af062c2bf88f699ab13949ee909699671c1c4c78cb2999f) (ReplayFast.packedGroup 6 0x1cea3c5c6770e8b103417890568e7702d423780d10da30de468b4681839e345a06bc1df1b7102d623780d10e761d1405a8b611abe37b46f987790b0a012c62d94af118e449c34092a1194e36ec06b8de08d031b447ce820a816b1d1439d80b50e1a11bc06887610f164a8402586810f522d7c58f90111d72396a340c70d0d421a046ae8db918b2063c8d5858300e64cf23cdc67718f91e2e368820500960f3485c8c8f18761a847898f0707661a8a3b0cb5b1bd6356463e86790096315a3a2c37b01691cee1b180b48da308341008b5b1bd637b464a8be68d132fac5e7854589c6514a05ac54508de034468b8d1d161e174c05a8f15174a325468d4545841611bc0688d171a3a2c3c2e98545174a081495090dd19f2346c3bb89b08a8b0ecc0c592852592247468d8c711a1912b61d89452888739bc44191b30a8e15148f9414f846629fa068c0d10d12053a15ac5050602034c0fd8157037e0ad20a7c0d100461cec0688443095a0b446c98d31138e27140cc85c90da2365c3d491ab0efe33ac46d8e8f22e635c4230820b01a607ec8a49225012213fc0ba816f2536053a230c5c908c11cee068873a856b1b842828301092607ec91282b48e77008c69885c90e7636544578d968e775044675444381a21cea15ac44305691cee5e2925f1b2d110e0ab81530886475c39d46d1875a365a340d43b1fe9034616884ad070e1b4437180d104161ca41b68df31be217243408d5e8e53172408a85c91bde13942f9888322be198a068c1fd033217241b687291be2357c6f9857d01a217bc4438853295e0e0c62d40d19be212f426680d11bc11ca60fe81990b921cb42be866311b645cc2f784bd01a20de490d40d1a292118c07e9455124607c425a90c50396034433387030c460082371c36d0dc51b4616884ad070e015c105872903fa1b441b687348da333141bc86d08e6b172439a8d5d12060e9c2398c848e6b1724457872d86f2346a394c72917da37cc395d2a911211ca62e4925f022a2faa371c6e317da357c8e88df28dc7172492f8bb7115e2faa15ac49905691b5e27294bb23991b4636e85db05fe451c3d687ab288e49ba34fc7f91106457c6c992711b2d1a5633c93c08cc749c44b387771bdd12b625686630d131a24346c5c90bee365c4818d948d130da4675466386de0d8c32cc5c91a3a045468d45f78762365a256c2d1095a17dc32c86630cc31fe4441915f0d12198406546898b9201d46f88df30d03400429f4663963e2d848cf8b5e8cb3196458f80cb0ff2220c8af8661a4e2357a32cc4350cb201d40e78cc48cb3073c57d44ad895a17de6988b2f0b3f01d46cb44ad8b9217ac03b820b095a28242f8855f9106221c8af918b0abe357c9dc8d5c8abf46ac5b08fb50a7f012c62d44ad86f610d621a8d1c88e70bfc1e9443599b62c3a213c0f319210f1e44a942e871f3f142a987d88677122415d430789ca5592168cd7d06762d1c168836d1a890b466ea83071ba60b448cf8dce867737541688dcf0b920cec08a8dd286770cec1b78d4486770b446e780751ba90cc61dd931c85a335f41688dd3060f0dec68142d1860e2f5c1688b47192a3752183c3071ba6164419843079afa0c1c6e892031b4e47141058dd50eee175410292f31e8a12f46e3840d26521bec2fb43079baa1ddc2ea833b060e082a19dcdd50eee0b445a389b11b4e163c198d5af1af90c1e4c4959f1b8e369c0acc15904890b4650f8d7c85271b7c39b42898122320a141d51911b5035e264954701ad095e5708ade82c7058c87f833a84a74dc42cf937283cf0ecc4f140d78b0601cc06b4163843a0cc49d6956e82ab041422b8ca882a316148f340b584024c6204ec59303fe06640e4405d80ba157c2e184ad0169021682c81eb1edd01f6718848925bd00f627c80fd047600f40aa830704a602744c4807d132a021409d84270ce21ca4349816313360e9c4a389a0810b0894158895c80fb13e407e823b007a05541838253010a0274100945b00fa0e3c349829301fa06cc11d84f904ae00141e081ee80fb055418380fd09f208eca2d8151013a08040f3807c84a70884121945b02a1079e067802283671bfc21a4155813a08040118085013a08041ca803d02aa03f427c89890dc206cc25b91fb11361cfc2d585590f36028414141b381fa02741008155047613e438481b302a22e4401b94ca8367080407e813b019e26140f390f903dd0556100952c807b02741008155036654b427c873d051203f427c815104a600f497b42538dfa08041298022851308040a2813b05120aec01141b382aa027407e823b060e06cc14482d083670c1c0d98221044a0acc4ae41b3860e03f427c815102aa1a3411d81b304ea079c9de41b381fa08ec18384f902a2027410080230566033c38481b285a304eca2d82bb12b90a0e5838ce719da3394ab08cea84a70c049f84207a5fa2c1a0aac09d040213e4a968740813b03f427c82070dfe0274002800b02aa0b44180872d04a60a0c1e3441b8ec21ed2141c155050600f40a743c7878e053c01c8f5508e631ba1e3c033253d029e0d281f0813b03f4053856b1c3e16fc0d281f5010a0272053c4f901fa08ec05381f7078e015c1e043c79dde2612042c0fd047613e40fd8199040e07c42df87091c3e0214053898515620e0c1118227061325fc421893e810b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1234065406b8efe01aa566c4dd14d529fe06990d6807754bc01d801701b129360d281f2936f174c4db4a4989d24bfa51ac8771f1928367d989f9900a2352085c77f0bc2426c0ca810a93c3103425f88592445270e2ba950e9097103425f884a884f132421349a1a1a2423a4cac75123a9264e2e69201228a25024b5cfb91fa2099476f495d941a0ae249fc70923ae380a47dc0ed24d9107e0088197083d23d61599493056d225687d8936910316ec0f848218b5e07c23e9c6c31d311cd633d87248e5f1bd424f468d8bbe1614a1384cb081a1fc442c872f10dd17de02585f70d1a36422fbc04b1b2a019c0258d970eee271c4e285f70f52480c6b880230dbe326447f87b519d60b443b592ed1b0e13d4223406780ce012c6c9468988ae130c2e786f30bc249c43d486888e5b1bd429fc0ed0ead019e033804b1b2914de2c98a5a80c703e4031406780ce012c6cb87770a7e164c2ea853704161cd439682d107624bec2a288d91ae2217c52c8ccd1b0d1cd60ff8bc5036f0eec0db45378b263f6c104924d05a217f46b884f70a6e361a29fc04b1b2e364429f80d08e5b174c95085fd1ae212f427486770e8a361a368c9e1196d1a7e1788cce80cf012c6ca869f0baa012c6c98b2f1b2e1ddc8fa8bc500ce0b442e786d1041613740aa8d8724e217dc17888d90a8a48743f38d710ce232cc86041558f5217840aa46d19312567c6c385371ae1019e0258b2f1b2e1ddc8fa8bc50baa364c033820b0bee151436840679b26080c4c485032b3e361c03387071ae21ca62648fee8d3f012c597869f1b211b8e37a84d101da1c8c25181270d864a8a368d0b91ae103ee271824510921b42034c0fb26ca01a2368c58500de1f4a331c6a50d9114fe2e384ad89b210b2073c5970122536a05ac9930565012e025838700960de405a80e7095a0db40fe87351a3912b602584ad06f22e92073c6d1009503969cc93651cb902d60728df10096287c6f480b505a2173c073820b0e52136c1b789332911039e0728df10096287c6f480b505a2173c1c38def0eee039c2698db701be3302072c04b0a7e02d416886d1070e198c39688db0afa0392368ca1f0da114fe05a82d10096287c6f683871be615f4060888710a60db46af94af0a7d12b602584ad143e497c36844ad8096287c6f683870dc510d6177906683cf13147bb40d79f9e3fb438c8fea80ef0eec3d2406780ce1bec3798ddc80cf50246f8404b80ce10d42ea8205196e02d402591c51e8a01dc5a888211b5d01de21a804b238a082c10292f3097a44fc05a82d108ae035c5b0807716bd035e05a82d108ae10d402591c50416081497984bd0baa32dc89f88211b7636e403bc7a903cd012e21a820525e612f42ea8cb7227e02d4168804b16ba2cf45b08b5f0a6e2d444c484ad0415012e21a85d5040a32dc05a82d10b9e012c10580c51e5a04744408ee8809717541028cb7227e2624383804b1bba36bc6f08ddf0cee0ec4a0d8c7d077a353a025d2f3097a177c22b804b0f521bec75d884d10b6235451a404b8baa32dc89f8dbb1be637c437a86772112012c3504067886a02d416880d7240601dc1058067159a22545a884f516c23adc3d483b316be238e99588db22761b4a44ac20b108e22060258c3a80cf02d416880d700ee082c06284352406019c44a8bcf11022f7a44ac06701ae01dc10580b505a2031421a9203112a1ea464a93750766204446e87c307b21bac47f86df05fe1eb43da873d0e7213d401489f91a0e377a44ac20b05a237846dd888189ea135c0378f4b023a3c3a033c0d700ee082c05a82d1086a115c2628067110223ec5f5488197da1ea403b820b03cf1ddc52440678baa173c03387a3228e0f6206bc4350baa02d416885cf01ae2b345ae81e716a2356c4f4820a83cf178c22b84c316c21ea437881e70d13235446c884d10be526206bc435016a0b44440889501ae1a2447d87a926ea20441bd88dd23763462344c37b1a39035e21a85d511ea238ca69820b01ae2fa41d8868881af082c64a80d71bdd23d610580b505a22fb44f48df0912b02d416888810416173c47a88950f52019c47dc37b174923d605a82d11102082c2e78895098a115c2ef87a900ce2fa48f18bea912b2fb492e8df0910317541068f15286a356c440889511c7377c64a8bde912b1ea42f085cf08ae22549ba8e5f296522565f48beb0a6e2f3a440c5d51ab63784106943517da37c44e18dba90430b4410580c500de3cb408e8ee88cc31ea4471455f818a23d221ac6610abe0dec1b784348ec316ac2de87b68cc3157c1bd8d168cb33e749f491ce8abf1d8432c8661016a0b443b0836300ee082c2af957e8473183c36d823927e119863b08a09016a0b443308b5d0182220c8af927116c119863b083630cc11d8668b87611bd237ac5ad8ded06c635646578751285a32fa3b0cd171bda0d8c3b042e385960b8c39147dda80e473a3dfc4eb14be381c2234681a6521bec07688fa881f115424a41b7a6924bea05ac1b70ba62e6c0db80b50d02331c5ae92a11b6e4c64207820a8d0306dc05a82050d0232645ae8be90316123496480cb06de37ba340c1b7016a32646f841b788de0344368846f01a206dc3408cbe836f11bc0688b5b1bda02d46f48deb24de1d446578d5906c6345a082c6770de206dc082473b8de21efa05ac0b52426) (ReplayFast.packedGroup 6 0x44246a14e99a39605ac5598c24932b26540254cd58e9e012a623c165069b44240254307899a13645ac9503169d0ba62e48a27060e2c920a9cb2524e2236c8b988d9103e235c8c983b10d4e1bcc575824705d20b94070829502a617bc2b88547069a28220a9c4bd09b2054c0698b4c8d2b0bc4514430385fa0c0c06e434d869a148418b947120310b862728fb500da35ac66a922705c21a522afc55f02522d3c623940c9d2f47dc1744daba3aa012a1ffc3ff1b5514ae33b85730b92076c7808553086214ac89a48f9a396032a060c0c111f13a1e37d916a9d03464c8e74e7f960201d46454e7da3564cb47354bdd97ba47346a642e78df60b9c7d94e7ba4ea118273bd149197e300a73ac189009539ce92f8bc891f32cac47c8b289cd7497c5dd4e69901e4eac03a8a629cc719e463e481d85de2072708c5731c2139762f984d91e0923e623085ef143a13348dc8b2c903b133437a88f884df46bc33e8071118a2074137408d83ae023207bc17b0b1203da488c4e300de214c424918b266a244264dccef193633c2401c8030fce3e624c0c5870eda26024f0c9e110a1396e1788efe9caf142430145cb8aea172a54bc16b160d04ae037812a9303260454b4e4f8a7e4d9422f4e4d85e21bd48b547a18b061e843389253245606b2340c7770d01391e914933a9c8336149968d8280b3016486d4e199b0a46ac6964e05a6da43d47024e178af205ac0d74e0589a244f2701c4e908c64f7a67cd1ab163110163d4840495f333e457c4a5580e62952135cedf1fa209ac7d84dff9f9a3c9408d8ee295c32b845e44dfb875a502a663d237198d37ce0388ee69be31de495547b189a21ec26f7c751195d172e2e591009bdb2f0c37d8bcc9bd737ac0368071168537ae54e8073144d37a626c8a8686bb062c2bf931e86b70d6c1ae4da591e22ae26b4cd7f0d9f1b3c26984c11add12fe77a8dbd1bae12fc6f14b6f9b4a35a2120c037048123ae0cf8dfa8e370f7c1f08b6e8d9f35cc25f8d8885470a8c38d46cb87623672302c6cb0c0a1b3a217c57b1c8d0c664758319085d379601b93ac9bc316bc9914ddf8b5a4c426eec5af25d537568ad8dd38b7a12526e8c19903f1373e10c81f492eb138c4ba4a6d80b629b2507c521141d371e3d5863d1c5536fe2c381629b77003400d891301b11f462f487d09b734b340fc4db78cca1c2a644d1d70d7a519c6444a499492156452d4a958f421e141c541c3838608621aec35d0add137e26f898389b6260a478c8f11549137e26f84d9258d137e55284df152936c651982f1179136bea938bbe9b4f34cc1238c2e9afb30bc1778d9884a71ea412946bf8d7e56326b4cef11b6213546e44d5f89aa2a8a6aecd5d01d203cc5444d5d946603b45e14d59944601c459f4d5797920ecc6d04b5ba8ce442a096c12d1781169628d894116b616926a8ca33018a2f026a7c3bb1c32117a6a3d1f90f89351667383e519c934f68d08cea9a3b0ee4a434be98a422fa2587c2f3161d346e58c8d37136629e268cc5851a2f19e48f34d0d8cf63b9a2e2cd751b02362c3d485c49a0f01bc0368c2682ab130c0aa4d0383c642f267cc6f30df6362a45dd193117524961d8854484a71324129473b82ba0282129c5830efe094a202c3b10809094e378840d04a505a60b48d768ad346ac07888d685d30bbc174443789e215a49b142458df613140768924820b19dc2c084e30eee1cec122840d020a212408b843699b71ddc0ac4cd7840a0f4a4fcc9f92355333e0628c28999b3acc2c494df176d331e8589362998b0b8481042c59c020b12660c0912a4932fe01480fd0476248a65cc5af033532b67489536995348940b8911899230ce49124c85a74a0aea641c30101a65442168c5cd0b9e0b42470c4f511c131be32089b698db434462dc3e31281100e2648104813b4b94201809c8f1713443c54c598a0e4bc262bd3791c612ede93f8bb6988f01bc0388aec91fb161c2e8926b01b2281447e48f383f623ca61dc4c51d4910be132842e905f1314417475b8f021d6a591c2ab164525062e68940981b016cab446318c623fea12fc58d04bd24c627889308d7716c435d48258b0a2092605c5291fc9244627189108ac7159c2b1486f8b0a21ba4c5c57b131528f61118ea68453019411447bd8f7a3c8c08b8a3c97df17442c382bb056602b4a7e4bed8f1215a25f5d11908a12fa684894fc8ad315a43c393468a9b153440c476f8ede53ba4f9c20f10891a664f9869897cf494441c4be389ee4b7a5efc76d0f692f6637a8e3e8a7f1bec29f4bd789c224ca233c6dd09fa119c9fc49e792c2279a5e8c5e70f1255aa5e7c6fb07f1119e2338bf907e213f40b88ea29737115c5cd49efa1e615ec4f749e7833207ec8a489e6976f428c8ee4bb3841252c25d2cdff08f641c25cdc4bf25d12c7e3488b1e84bf05dc12f4b918a42431a52bc485215123ee1f194cc8a7b1bec47d43f98982295ca2140f787f214f201ec0f70079101637d84051f65295e52b85f29717351c1238c4696df12d40144b61829641aa5adc3e316b5208641085fc886715d425f843296bf1b7c47f82fb26f92d7626b920a96b711542474b519bf600f25a3c4d320a52cf627889311ea6536210fc597043d2c7e048850b21652c6e6b2824718c12c3e26b807114d52bee032847e95ef1a442ca8e3695c3)) (q (ReplayFast.packedGroup 6 0x12c3e890cf256d0b1e0f982e9004a08042e48b0507621dfc3d48e8f15de0c0c584950309e64c4c49e8b0b049e2b6426c93c683e7009417485c906561c1c37985c9076249c457788d711b62c1458681f305fa464c8b984cd01c241ac2f782c7242d07ce0f98b0d00961a24577876316160fb637387b485d308040128eef15620dbc07083ed05d2349c1fdc7f91106457c9dc8d2485d31c1c3fc888310b249dc68a86f5099a0ba47f784a51a1613fc2068d0087db2ac4383802516260ef40129593162d0cae5868b15099a10b2175c3b7283509b603a8d2683eb032c93b8ce283e72c4c58b8973161905a636f80d31ba9053ea60833c81df50b4060c75125210096060859f01de00942f583c1029e05a436f81f3043212b4a2885f70eda47743af87ab0f5a07d4195958d074507ce07780250b3e03040a781690dbe1fe444287ff0782172413683010bee1db42ec91dd07da1d7c3d693f12ade05940ea80bd056e1afc0fc818711a505a63fc88872316214c43c8da11a72368ca6391cb036235e4abc85f6829f167c24940c181de030436f81a50b3e00942f485eb09261fe4443888f0fd6209410c84ad0bee1db48ee875f0f4607cc0f883a701c205a44ee89df1b462a4c6668d7912c613840378875186a048c175814e82d31fe444787eb1106457c2e489030f820a1c4ec89db15221dcc1fd936302d23902256c7f9110a43443ff88830b92177428d91d502d61f1c4a08751017a0f8c86b8761095a3612412c59f0182124c07786df004a0c0413685f70eda17648ee83ed0f5a4fc440dc3352add0a1e4818cb10f8509b618087f9110a43443ff888711061b7c2e485dd0a3647540b587c712821d4405e83e3057629fc11987611b46361461a8475246a11e46bc9257050e142c136905e8ec3457c3d4883508e20ec47204493804a172459a8115166d03062cf80250bd60694060881b0ebe1ed4249821903e607c48748fcb073a0d3c7ec44ada49e2a4a249c5c9004a03bc060881b0f6a1b9c2568761092512b64ee89bd13b212b44e947618bb232fc40d87b50dce1b9436187f9111222b43b081a50bd233349678559104a36846d18d792ace1c7c3758e890e8920963fc888322be17241d892711206367a249c81b0bee20940b58da11b462acc1b28c348183172459a8b37166615f493a80c087db124c1f883ec8b3f03bc01283690b3e21b24b2d0ff1909167ea08859f2342059443c92091a7121e63fc888322be01d493880ca8b3f1d94a0888250b3e500469c486d86d21d940779411004a1724599886d018217b42b98e5d165d21b6441915f19f22cda412c7f91106457c41292711b2520963d487f9110a43443ff888322be17242ee851b0f8e250442680bd07c611c486b92711b01167e2cf8d30818317b406043fb8bb21b7452f83fb09d6111c3dd481b8ea21db48ea806681df008c012c377004a206c0778057285a0d8c3a8876d009620940b5853110da1f5c8e58c2521922a0a412c2ff0dbe0cb402b8aed14522c9c1d482ed048e3ee41e6942d05fe408419b888d28291b6e36d93f081df009440d8363282217aca16876d1412012c3a886df05fe172419b941527e2185c35e873d0e7212f433880ef0bde25944988883110e05ac8af88530d4e1e549948b56865b38341968738903700941b1881b101e015c5818c8d14c615fc3fc918d1f39206e1b1837b23ca39fa3dfc4db14d51d6e63188af18c900962f580248e8b1c3457c47278aea5352233c91308cd107e20f915a83df1c6c0f744bf96de12fa376c10f12e91b8e2e88dbe8d2b165c66043ff8ed20ffa33fc04b178918963d5875a8abf0bc4371453d8b8e2f3a233c25f08cd107e48987be87f3149c20f43ed860226421a6c1fb0cfd0d0e2378c0a86470edc29e42e98b8e0fe2170c4e30e89054e312832280bb159402e40ef8c7e0fb2026c7510eda36aa012c15301de1fe4443918b004a0d8c065837b00ea37e456088790362472c6238dc2804b1fe4443918b10a6220c60085dd021e08041bd83631cbe032c03a8df91d9a1fbc84f81b1104a0ea4181862f004a37c41a1804c81df054c5b582e106c6032c57f85c9233e24cc5b481cf01dd0b860a98b6b06c60dec0658b690f520ec48d58aff0afa235c429804f27763b2c57487510cfa1d843da8b4122fe1b9c5aa86ed1695054e0a982e90ff2221c429918b05c249dc2af83631d4e0d322afd27706c639a2170c7f9111222b4443918b103649dc1b1837b15860bc4170837718cd0ba60a9836305d22244441888724e6462c0278e99009617646498ea51d710ba60a9837b04020d8c3fc888324e635ac181804f1fae0bbc63341538b92054c1748ebb0d2a28a42af8b2720020ddc576455f88c22224456888f0fd613941de81a506ee2bb433c92270e4e1bac37a86c316b22e248e4855e9d7749d444842e982a60d8c174837b16d90ba61bd82e882a717241b1837b02a646f48f28b03060e013c4be867915d9054e10083630bd217245928b6d1cfe0c0c027815305de2baa753c5c90ff2221c8c5838f1d4e012c2ec891106ee3ae66128c430b1203c2753c7f9110e462c44290d10ffe472c0b591d512821f1c927875107c602f486b8d4c9cd31724646804f1cd10d3654194c70362472c1a64ccd8a420c84666434d82ca0d3454f4ea58b922acc8008ea382ca) (q (ReplayFast.packedGroup 6 0x941be82d302ca055c3c6802502f2019c2e4857d011e09f488a85ef110a43449e687510bd61a8413287b52102008c373851884fb055c047827d00490b4e012808f02ae17ac13e85c90afa44542f788871092214c1be82d285bf0d9c01242d38f1a1a841328fab2102074428c8f4d09161ed43a8878f0eee2a4c6bc8fbd186909f63c681fb06fa1a847fa8265a9ca547c6ba4157811e055c1328a911b3e1184441915f24e2368a136c4cf1b1509960ab81f704c909ae679848119a509960478a6719de098e73d8cf284a349c467940b5816a0aea11eca93235629e20fbc3810049018e010911900c5071e4ec83811309055e04780250b92055c6cf8da30f52071c69b819f0efe0eb46788e8f1aee32443af41c7811e055c0e0c02506ce33c20abc025033207ec04785c907020dd40ab419f83f644a20abccd319de33cc8d5877f075a1ea446d8e8f22e633940ab8ce902c703f435941579d3e133422b90ed19ce546c6754131803e0f747b4818282430a6c0f8408f804a0e1c1c78121011e067c2e481310afa2244acc888710a61e4ca1c8384826334a453a826d133633842b9857b1266012c67f84db08ce3422090c057011f00941c1808f033e00940fe85c9070e04840328157079604c20abc02506f2067c0fe9451064a0d147f14121804a0e1c047819f03fa172409083cb1fae0bb41788162824300941c3819f03fa06642f48b7f0b76048451e81571f82553c7748265047a3fd2090c08f038200940fe819903ee067c0e382df1dc63f347dd81211fba190caab41c7811e07040128b7f0b760e1c0fe81990bd2071c11e82ed12d508f635085970c59071e0fe94ec838300940fe819f147904c631581c124c604c43ad41c1811e067c09880ca82c71d6c0654157811e043c01281fd053e0c3a098c02503fa066423084e505e2223c9ed80e11f723d6c169893f1f85023e0128383004a067c1c7807b05d2239c53981fd033217a451f8131038e52440ab83cb011d055e0df81fd033251440fb912d00aa00840198caa826300940cf838f00f628fc0fe813107962dfc3af8b89164628f4aa74139948a32ea098c025071e01ec51f8a7303fa023e1778fd680f700941c1819f004a0e3c047809103fa01ea047c19f011e032c18185eb004a0ba41c7808f033e032c6088cbf03fa04e406f86a10262091c0b1883102ae08f4131814d2b1e07447c241638332093c12883090336183430c858d0ee21d7a098c1fd03322dfca2881f7147a16bc2df80f901fa04c44184139833e023c06e80ca811f00941c1802503fa0e3c174819f011e037c03d808f05d2009406f82fd071e067c0fe85c90bd604e40b181c0847b090ca4987b48383172411e81c107f508f62e48cab0383034c24941638d4209ac177815782ae002432493b282af06648a4815703820fec02080d302c5055e0cc81c90b1a25ac606827d03e216bc9d7413981be1a8417e8cbf03fa06645bf945103ee28f42d785bf01f203f409888312842034c916894912b225540aa894a8263088444b922d02ae2264287408f804a0e3c0cf81fd011e00940fe8199197e0e3c174823d07962dfca2881f70b5e16fc3af8b89027204c41938491222632aa193c64528ea1ba447992d6847b00940fe838f05d2067c11e880f04d706642f482ef04d6070418488310d4218444d1865f27a610542d38b8d132e1eda135d2250d4209aa184c5e91c022204a38408f812201ee0df81c700f606642f481cb12c207c419380fd0c321d2c1fc407b811e01ec12781fd03320c9473b82250611058e35a95051972058a249c5eb182a304c064842c87f7563c0a6438f86f20092174c387004907d6a3385c283e71e0c95c419f86da009601281f319e607cc0128b070ff2220c0cf85eb043217249398cef03ea045467841f5960e26141748f8d0f6606020f9c18903e615fc0cf80250b920e3c0fa8549009e1fe4443918b0afe17241fd838512fe1b7c3d989950f6907d6012818903e6067c02785c90afe0e3c3fc8887231607d41fdc57f09023ed460a438f94ee1204532438598d2120463d429b8d7e519cac6874f25ad07ce1b5802503120dbc0f981a5077a17a414d86df05fe1ed45c4875111ea07e48ea86bf28ce335214dcc7b0ff2220c8af93b918f107ce02781f303120dbc3fc8887231600942e4829b0657349c694838f18290a6e3fc888322be49c41fd426d890233820f9c1890ff2220c8af819f004a29dc9388a7283130624025819f004a28640f98b17160a1ea42e485dd2356120449988db0a8215ec27284db10e22c245898b0b15de11542fa41f3804a2c5c2e4836f022a2c520c4c02503122c142b986568313009458b8573004a17242f8888710a62bbc0c48b1306de2c5436f95730f69067e012832b033e33cc3fc888322be07cc3d483b11f661f0c0118ce90dd60a6a0cfc32b04d900f627c83850ad6067c01e438581fa45245a8432b80ae07ca174c16502d634f2163d4a90e0d07ce01281f3058e33bc93b8cf2858f07cc136c025160d07ce01282e903e60b1c13680ca858f0094174854903e60094174820124ee338c1818fd705de0e1460a41f3804a2c4c0128b17004a0ba465f82010b9217740f980fd058e1a9c4b383b10f5223547478b0922fe104c91b94a50b5616dc22a85bf08d221340f887030a3615742b6861d0cba) (ReplayFast.packedGroup 6 0x49c49dc8bf08337427492f888321e647341b68ce282cf0e1c1bd8166830b009451741678096059c0bad09d24be220c9d88b1682cf055c73a8163804a2eb20abc025175104c630d86210e06189a07cc8c30bb6297c23186dd0dfe0fcc59e935a81df3a5c775408b8ce2251a029c19903f6280201ec5990d2211fc0458081004203fc2359336804b023c0b1898502c604c42be808f04a203bc029808f0262058c2f4802501f2119c01e8eb30bb22244442884f0ffe14842cb81990b92537c67380c509b6493c28e8165086e14e447d8ce8807b00f40ab816382ce03be098808f004a03bc4c28367134e467c4ee40c181821ed2077c0ef0262023c448888312d233ca077c2df01de05d409888911106457c01280530b2e03e40478e1906fa03149238891111e1fac44388531106457c2be85c9030a467c61a82ed02c6499c3df8d8f0ce22bea0bac08f01de17240988891110a008c86882df0afa014c07c802508de03440ba80bd06fa491c2e488910046221c429888322be06148cf8c35122613f42be92910ea2058c7c98ae51b1e0fcc223418592ce34e20bac4fd0dbe439c6e983e30bf22b92077c2df026215f401e80f9011e29e4448888710a603bc0114163899e0bb407694dc8263023c01281c702c60094029859701f2023c0cc85e902ea1764aa68cf11d661764290869123421d8c0f98131235220da0bac16302cf47040124163811e058c0b385c919d615cc1354163811e00940b18167804a014c04780f90b9217741c08d951b46146c84e87a91106457c41a84551b461ea41d886091ace0a1a029c08f02ce014c2e4803d14ce3394270842d19e5059e047805302ce1724672857b04d5059e012808f00a6058e1ba8cf080a700948e0808f1c2200f416f81f700a6023c01e85c90be2220c8af823d02ce13849238025085a058a0b3cd79233e34aa0b1c37d12fa19f461a4063a28645f2029c5c9152235dc6d18bd71a6d00f607c808f004a058c01e922502f226149128171012221fc0cc81fb1d2216348a48052807b023c0b38985004a058c0fd80f902ce00f401488f302ea018c04785c9078200a447983a703f606648a4858d0a4215f42f485eb06e20d3c1ac89e70ade06fc2058cad033616bc0e086cf0bde220c443915f265a35e461a867d0f3105d60b3808f130a00940b181fb01f2059c01e802911e6163404783c1069e279c0df8c830045059e01291c102c7018c01281fb011e06640b3816302ea098c2e48ce719d233cc260842c82eb00940b3819903f6058c04892250b2e03e428580632292023c2e48367260205d40c291b5223218544e089a7137a10243bc84c12b5211320c2c02502ce489419c836701f2023c36e927d033d059e1318167004a07ec07c803d00c6023c2e48185038335b46bd88571b0906166728ce9080a33ca0b3c0f9011e009416f8167044e18540058221138a26e42038185038226f40b289350ea20cf20c2c505033e16bc2df818482cf098c16f8025033207ec8a480f9011e067c2d785c1039608fc601816702ea285a0b3c025011e0b7c0cf85bf00c6491c2be81fb01f217248f4816704ee491c2e485eb0d9e49843a8875e84ef35b46968d7b1b0a131c309416781fa387a031c025033207ec8a480f9011e059c43f8597244a024413b8e91238205c415a89d900a723cc654806300a60d5418442b5833207ec7489149163e26146544277804a059c07c887f011e09dc4ec8cf104fb02449128597033207ec8a4837d02ea05bc1b382e884ef0244912850b10fe07ec1ba83810d22386c2268043142d059e012808f02ce4704678802503f603e40478167238200f401481991d220dd44c2929d011e0f020e0c9b9246a26f20b3c02503f603e40b3803d0382023c2e48cd319ca33a479c888322be46ac67941678382023c7088025070235dc69b82631b06134c0b3888322be46ac6d14263811e009407c82b500450706047802506ea070207cc08f04fa03e467742518b9209aa07cc27d011e098c07c827d02af023c53340f984a209f40ab857d0f1a023c01281990bd217240fd914902c600a4181838d061e019c18885ef110a221c4278853064e49843cb87510ce245e49128171033207ec7488163005202448a48597130a33a46738cad00c603e49ff827707c645da193c0910ee61de4a3289a719590c4626c84cd13821c4c6bd430f82ae09f41288303004a48940b2819903f6058c04885970afa023c2e48ce9099a17bc4418885110e334c42c90d110a61de4297879707c619c4227844d081613fc37a831119cd0c0e012819903f6058c0148091244a45242cb878d011e17a41b8830300ce1484748817129be018403182210c4652344a189c10e0a2f62181cc0919d219e440e425184fa023c2e482510bda3392128c08f1106457c128427d82ae023c012827d06ce032c8cf8da084fb055c012827d011e17241be82df06060c3c33c8c17233e30d2187c461110e214c2be808f248e1e5a181ca43200229e2094c2f101da04a2169c4e51bd109f6012827d0b2e055c3c6808f033207ec8a492250122058c1be817902ea05bc1b383390052019c16989d305d30c2403142d3833207ec0b18029012245242cb82d30ce219e44a1911900421144227819b09fe558c93e42d3833207ec0b18029012245242cb830900c6250c40e89c084fb)))) (q (q (ReplayFast.packedGroup 6 0x2d9c51483af164d05762be8dfa824304841b783870142012c0ae913f040a1734130827b02d6247c92d92010ea21fc43f987b521e61ffc373937503aa2e840628a2e84f70dbc1c38261159212345824261962e338c9e18bac82bb04841c380a100960dbc0168a7119ba2c440c7925919021d441f68d04814314842c585d90ec63da48d08ca104f61edc3da80a1224a010c85185b30dce4e940ae81f28243096409082ff07a2098450f85d522724bcc4228cb70ae211140258181013e0a6c6f581851dcd0a6e12c809f053606148f3429b90ee3404a198e67162d098609082ff04c204841e882ff07960a6c16f82b51fc6055c5f0429b82420f2c17f83d104b20db41c7802516fe514451e8b89064a0a844218cdc82430964090832b0536096450f8391064e175458a8a751a4a34a45d593750316202c48e918b1a264284a698cfe8657048413086df067a1ed4195836d1a52348458a8a75133a009401685c90afe01b45d585d90ed2548c85a914724fe344c07085bd08321bfc25d432b824234a46908ce1004a1dfc4168baa84c334a46908a751a4a00942218baa82430964130812105371b7c47f87b511ea1eb43d5829b1a1e395214dd2030dbe161c8ab86e317dd048612c81210722098419385d505361ddc19583590b0a0cec5d4867905e626c403c8b9f29a62e8a1acc7a916262b2433c83b31d96151c964432b945e325450c429b8242098412c8391064e17546938bad162e29dc33c82f300da38141ac8d1484c30964090839104c217a41de81a505360b7e012826b9a3e348c68c8b1084c309640908391042209ac36f84730f6a0d5413042b5962e2eb453b806d056909ae1358157174e29c419d8b1082af1ddc2e492690fb2055a135cd230b9209644488887231629dc1958b168243096450f826b0dbe00ac3da8b8911ea0b7c0fe819902410b7e50f826b06da0b7a188c6df0f6a348c5d689a5005a15f40ca83ab0bb21da447b914724fe12f465242df8dbe1ed43a8831107ae0b7c5d3431194ee348c36f87b50ea217242be85f11106221c879885325221b4c5de426b86da09641c7802504d63444188438f871e1ddc1cd83d7174e0a668cf829901950f5e3d4925f1a3a33721cdc7a914e619e4538857d24be3b2c1d68a30871f0e6c1c743af8ef20a621cdcce30ef2348c14c8d26871f2af41c2cac126c229a21acd4d325790a6e36f87b5171223d414d81f8853315f433c88292365098612c8fd71f820a641308de51dd10d165188a131472398c51b433d8032002c110822528c6036437082b286774dd40c5937e865b10a482d4327877a335a188d029111a3834700903b20d60b6c7b8430f841a0f4a183cf5103a23eba181c4b5096e106488842e98086259216fc57d27764b6446342c197462e7c5d48e3917410ad669480e90b0a42d2143c487067509de50a9093145509ae17682ef1571048e036812284c72fcc56a8bbd275628ea128c5850cb108fe7fa83d120cd071e5678ad114d22b120cdc97b1245061667e8c131a4a19ec67f411596da2c9c8008b6a81b715fc0c587fb2861031e2bf818b294e50c2060c911110d01364f791cc805b012c01692f9009a0454063404d809615cc016818506c600b40cd810f004a17ac060942d0dbe0bfc026837706f20cdc196821105322b12060c025009615cc0cd85c9005a17c4443885302c60d8c11f80c1021e17ac71780db038e3cb2060c6dd01822ef211fd1e502c507de2f888831cde12045dd4163809604541b1823f03ee50640b141f7822a00940cd81f7285a01341bc8ad2847f15cc2e485f11106457c01283b11cf9071e1bc8210833f497c694419b809615cc2e4802d0be2220c0cf8025038e066c5d441c7809600b40cf85730b9217c4441915f21e6009436981c6847b322c4038cd0833f0de40cf41f7804a2e5a0cfc02d009615cc0c2819e82eb00444f54115809605d4016810f009600942f581f7035205ac08a41f7804a0e1c1bd8ac8822b0dec08a41c7a4e22eb20cdd3871a4d06162e4929882eb4be40164167910e462c44287ff110643cc0b5818b264a4d143e34163a7aa35aa08ac18104223e32016c02d02c6059c0b181150059058e1bc8163005a015c92f8a2914c60134a16416382c600b401280571472015c01285c9147622bc1b18a3082c70e1c0b1416780ae497c53b416386f606040b1802d009600942f580570422497c51a4163805a0dec08ac0570309012633c8434805b059c025802d022a066c0128bad004a2ea408a8049004a28bc01280df1709012602480250b9251ec5cf415b90ce49c2024c115004a28e45fa836d009104560ba80c78b92058c08a80a5804a2eaa016c379005901263d480250b922fc45dd877f075a3a3c5ea80df172d00b6025819f213a497c44190f3005a471c514402d833e012c0b381c7213a221c8c5888521a21ffc44190f324be15cc28d85c90bba05ac922818b264a1f1c4a0804d07360e5c0ad8049005a02941eb83e3106a11c406387df0f9627d453f8978838f012c92f8b6d16d6476492f8307213a220c87988850a3617242ee93bf075e03840798b592a062d3c0e38b45225613cc9849467109a0e8482341c7a13a221c424888321e614ac91a41c1858240fa0cfc167009600940cf8bf515aa2fcc0b58ab306ee2e0a0cfc1670096009484e888322be) (q (ReplayFast.packedGroup 6 0x84460a40ad827201e402580ad06de301a056c08f038e287c03c8391015a07dc108cc13192a2dc20fbc23f03162e0a0e3c13900f207da09cc04f011e01e450f85d502720dec108858725be552c46f88452b5e059419a83d1050e09440c78261075a071c2b48b80838f4a14a0988090b0a1ffc52781c71895098663387d5170509465768aeb05ea2b12108c13906f6023c2ea8a1f00f2012c108818f02d608fc1d6877f04a20814ad792f3053e32dc2ae925924021d443f8942d0f6a1d7c60086e70daa07c41a385132b1a0e749d18a531f0d0946849818f04ee4964640875107da2de211fca5124b632043a883ed189908462ea8a1f142a2bb457583ad0422081465b8adf0a8a1a04574892f15c5084657687a91a3a2b1209cc08f143e0cfc03c8391014244fc025820515b205ac2bc8c1516e20eb4a0940ad840a0a7c193408f80f2023c056804f183e0d8c60740ad815a0bfc01686df0bb21ed48a3876d0f5a013c47a829d163a3952047c04f00f202b404786df0f6a1d440c7833f0352048492d876d0095023e0568079011e1b7c3da804f027200b43b681f795b20db4603413982720dac1c18b20811f01e4047804f15ce05761bc8c0e811f02b419f808f02ba0e0c10883c908e5057605682ff067a01e401686df0f6a1db43d9808f0b920bfc60988af062102b602780ad00f205740c4836306f6308c60f8a41019616144488025005a221c5b985d92316244492195791831062660780251aa5057605681a900f20cfc090837b02ba062462e8c5f049230f463091ab11ae462c0d891cb188d06260c78025005a17242bf940f241217c40b28883221243cc8e68b7682bb292c01293f7145504861c880a1005a303a056c079015a0ddc1bc836306f62ba450a8ae715b62bac0c4857d06822b12056c04f00f202b4090813995ce0db460f4121804a301c1b68aed24be2b12056c079015a0484573838718bd04860168c1301b70e1c05040ad80f228fc60780250afa2dc41a08c1080f3048405681f7015a1754090837b06c6096414c813901b601b403c815d019608fc5dd82052b5e4bcc65b8445191e34346a0423f876608fc9ba415d80f204e409080ad0532036c036837b04a205745f895af0ae219620aec121015a0a6409c80db00da094403c85d504b20bcc15a837b06f20eb413086a1191e1a8c0ae4261996e42e41e683d117b63be40628fa5288a3cda128c3b9213608fe849880b0096462c941954a80f304e409080ad0532036c2ea837b06c609643bb858504a2032c1798679156e08fc03c86a10b1e534cad78bb484a3048405682990272094406d41c7a49e320413140db8baa0dec1b1837904b2036c5b48b2505e60eb41308ad3040a56bc9798cb7088a323c5a18deb038d09861bc837b06c6123459240db86c6036c06587a90762098206dc5d506f209643d483ad04c2123456882052b5e4bcc65b8445191e2d0433e807101b5098617986791d9615c489c83d1065904e614c8121015a17541bd836306f2096414d8261157e2a041d6827b14720814ad792f3196e11146478deb02723c0c1e582ef1df909ee3d48a810baa0aa413d86f10b062ab4a698a9c84c304841bc836306f602b414c829b0b0a09841bc836306f60a6c2c287770baa09640c7827b068a0814ad792f3108a32dc25e84450096323c7318a9b0cfa01cc6b083e7154a13a4555429b944a286c51386790f520eb48d58ecb11b615c489d95af21360d1214cc121015a17541bd836304b20a6414d806d054237e46b582f305be2fd410295af25e632dc2228c8f1a1a371216fc18f239a38144058de72316534c8508dc4854304840568299053601b42ea836304b20a8406586790aaa2ef410295af25e632dc2228c8f1dcd0a860908363015a0a6414d806d0baa0a8415ac205196e323c77442a180da1fbc3f890f3239a1f5c46487f70fce2fcc179867910461d443da86e7159a2f7214dc121015a0a642ea837b06f209645b68b6b0cf20a6c56a82052b5e4bcc65b8445191e37cc5a2429b86f20dec5b68363237a20b459342998baa0dec1b1837904b228a45618a831582063c2c293610cf209ec51d82052b5e4bcc4228cb7097a11140258c8f153e01cc1f38d61155e13a4553427b9c12504ca1f826382ca552c02541f785fe1b7c47f942d0f5a0cdc9f841c78cf6057678183cb1df9036e78183cb05da3bf2056c12106f60d8c1bc80db05fe1b7c19e942d0ea20cdc3b6941d282a012c504802d017a36ec05687090e7a1ce4338815d038e14c486888bf03ee49646b141f78eee1e520e3c5e10ce212f42e6851b0eda00b41bc837b14121d441b186a714462d943d48795117a22fc46288350fce11544458d5909fa2cf45a4880516a505766b2925916cd036e090837b06c60de406d815d038e07dc1318d6300da19648d585711412235c2ec876d23164a0c8bd42638b0a1964130cd17019507de1bd8363004a17242bf81f70eee0a620e3c1c715762ae47318a7c838f009492f834482bb0dec1b1837904b21a9c0ae87a9038e2c845b18b65075a46ac33c8ecb11aa15c450485810bb21db459f917b2a5205947308b48838f009492f81c715a5057650d8a27144a288c3d4815c81b704841bd836306f2098413d806d053600942e480db04c50a6e6fb8d651f2e37d213dcabd070a2b0a130cb6d16d6) (ReplayFast.packedGroup 6 0x97c0038bd102a2143c1048512801314848e0858d033a002c00685d924d608740bb83ff06da0dc45fe875d04c609bc03091a12a9a36a4867928704be001c004883100c6052c0518bd10a26054636f8617053a0ae2031c2291e1d002625e85210b1a0674003800b001a097c2ec926b043a05dc1ff8bfd0eba09bc130954d06e2098c1b692870012470413b81ff03f6054403080630bb214842238bed0b860794449406380c635a213bc5d9033a0db49438277097a256a13bc58d033a002c006825f0bb249ac10e817707fe2ff43ae826f250e553410495530bb2148425f8bd101450986130862921461b0415c426f86e20db418a426386e20db42ec954d04be0c542f385e504d61b7c131426b8b6617643dc42638a1e12fc75742618c2e2f44236425786c60124117c5eb004a08ba129c1091f050326350818501924202128c5832929093e4d08808847f175c610423785de1cd2108d0d10ffe1f1cab88940841b0cc488140a5814a4a120a8c15109be2a646af8ab8840b352464c42018bb2527a0fbc63d0d3907ce0128d22838f006400580d928c506d61788f9a814749fc051419f8b1a225c10e93ad184106262c2920682bb1ddc2be897d0b3a3b2a0abc2f70cb505464c186ed1b7a135c6eb413980de257a090c3b704890456070808e81df2d6c14e40eb87be0f7422440dfa28a32f206dc59503e502b687983bb059e5502052c18b1016462c70b40a1848e3bac1db87a71002235a047c3b70de603ba03dc66d288901e62dc927f0cce1f4202fc6d521464624a95404f8c1e08dc36d404b85da09ba024c04f00f20124106913f00f2012466c804b041a017c03d8a1f0baa015c0758aeb21c6356c6318c4b188238e4629407b80be01e40248cd90096083417e807b0b9a05ac2ea8057061e03ac8718d5b074e424c047832727ae0284052908f10ca457c0568e3926523192056cc1d18a23bac62a40a5987e310c0aa8c38814330dc6248c45189a094c60d408f96f22ddc351884b16f501ee66c820d0e02287c02b80eb08022b7c12b8ae90d423f9a02fc07900923364025805f00ae02842bc816b00f60d8c28d820d0baa03ac97990e31ab612f4052808f0196350471c8d54811f063c52a8dc5011e36d2052cd4b1bb637646d68dcd031e1dfc33d87748143015c03d8379041a2da42ea80eb21c6356c5a68b6d16862d5c3d486f1107501ee2e6836306f2083466c82fd0aee175402b830f01d644e497990e31ab610041d384bd088a0294056807b0cfa358203dc577015a17546ad820d21c6015c03d80cb1a86055469d407b8aee02b42ea8d5b041a438c02b807b0f52398c0508db280f7063c3bc8057041a44e497984450aba17546ad90e305fa0c3c2bb8dc30cf201ea056c2fd061e0e9c10685d521c603ac02b94f9015a4afc6a640ad81d6015c10685d521c653e489c92f3088a15746ad82fd061e1de40c7807a814b15dc2e680a5015a19f4a4240ad968a2d040aa8b3a814b2d3c5a58425167102868e788051055023e3d489f880f70e9c1e487072292091c1a58c01117a1e543a887b50ebe1b540f8829d1c02406c81a82c32049017e03c804919b2012c10682fd00be0e4403d85d500ae0c3c07592f321c60c9c1d384bd162a424c3518bd51ac22f6a03dc07b00ae0e4466c804b041a175418780eb21c6356c19383a721260b0203dc05719b2012c2e685d501d6356c5898b0d162e0554585405f943e012603c82fd00ae01ec024837b06de0e1c05081211a3e012c0c08d2319ba2c441d6816b21262e9c100805f1a220bbc7c7404980f6012403c805718c20574573818906c6307c62f8777075a063c8d588d723260d1c18d834b231623548688c5d18fa19cc4a78671195e18bc3d4895312a21bcc047804b0eb254a44598b8b0c160a5c36284590d5d023e3a88c1f031e17344a083e3121e29fc2798b8b02aa313a024c07b009237dc690837906c6358ca028e8116c9012603d807900ae01241358363011e02945b187dd0195029633c81510f522c841d691ab1d96235c2a388ba811f01ec8ce807900ae2d9c6fa8d650b0a063ca5788bd180235947108b1b0695012602b82fd06f2037c350804880f701e402b807b005a028404780a512422e02052c07900ae01ec01680a1011e224444190f322be06241b180a5170646ac5b940a58b9249a4a3740a186f6036a047c02d00f2015c03d808f014202b41b1819f014902b61c880ad27ce04545fa807515a504568e6880b231604545b4857f230a06d40b280732212370208ac5c924be04544fb91852af23712050c079011e00b402b807b01420d8c09c81571a4d04e609c8157175904e62be85d924be54cc443885329a21d4409c81652ab245ec2c48d008273497c5598b16814317241c880a1019604e4a748bbc8273172492f8b270fea3a8c55940a18b924d4c4578bf327ee0452047c05700f60de41b680df011e0282056ce6b1ad502860cf8baa811f023c0658ba907d6349a047c5c926a6023c5de947b1761023e92f8ce28093012468f405f849e380402f81f106121e743af4079809e04e40478079143e02841b1837b14822b6c6118585184a02b42c3954b2b5e05945b990cd282502b62ea8c25143e2b6c0258c9516e6081414f8cb707a630641d387530a8a306c64c80ca8143023c50f8079038e02b42c380a12b5e))) (q (ReplayFast.packedGroup 6 0x2f7ca8240c78b0e296a036c06d0266282c09880c6826701b40638257004a17244da893b1422542c03584bd0dd6189a098c1d90059031e03689da805b01b40638131141600b44ed4131818e04c402489cf125a277c448888321e60cc49c3954113ae23bc070823a818f031c48b81310335031e2ea81310052244c27a920326ba164c0634131809200944e781310052262447789c7026604e448441318052480c2778130827305ac4dd89c3137e527448a41338052262447783dd001a006c2c981ff1442296406c89bf272a26ea081c5d529a5031e01484f50e36038442092c3121226fc4e389bb125a4c940b5824e80db01240368029020613b431380c70c42186c381410387ba3da408189cf018e275c4df89c709b20094876892d11060cc44ef410380da00a427b8eb6818f01b401484f91d6e031a075c2111011031e0368cbf018e040c0998049139e24b41dd818b01d504ce036805713bd040e0818919070e277a081c06d0206015c4e7410380da040c02b89088207031c014806d197e179c71e8387125a26a41dd819501d710bc06ec913137d031e036875500ae26ea036c04901d6273c09980dd001a005403681030132031c024802907ba27f427a92df137626fc71d813882670124477411fa822008a081c02907ba2bda075c0eb0092009449640eb818e15fc036804907ba23bc7b48913138e26fc0b392dc818f012406e890880db012406e8909009223bc036816507ba05ac4e3894d130d01b600a800d01ba03ac04b804913ae251403680c681d7012406e80290bce003429183df002a040c03280990b2a1a5c07584bd09de273c241857f0bde221c8c581af030e063c2b787851351040e02489d70c8e031e08189cf09060094063892c8207012406e802907ba003400f8767298605fc4dd8ed309c638ec2748ed481bb0124081913f07ba3da401485e71c7a273c06e892d1352047c4e340dd820644fc06e4103820607fc0fe80dc8207040c024c0490045040e0818214823f4fb44ef410380520f8431083df0036186c00a8103108212ec27a870281eb0adc01140dd804a273a060c2b9004501d60608f2e80470f6406e802300ea0dec11740dd98ea01d41bd802280eb037403a83d918e9037603a8025170a008c12b807518d2474463c807580464c541ec8075199200940b185c9172e4704580857f047901d61ec9315004601d4643811f262a0f6403a8c8701ea2bf4665858501ba29740998659101d04ce1bb802281bb008c1bb80dc823f2e4c3bc882d193d01d607a811f004a474456380751731047e07a80251122220c8af931515e22e1c9458c8c81eb0de401140c9a74202e685681dc813700944e5406193ba270437889d2800f33946778cf319d2336c678400186da000400384150c32186c30b861d0d161a54290858d033a537c5e885e9078a04247078d5d1c6900ae87d887c800314842c6819d000e537c2d985d90f6e00ac290858d033a001ca6f8421000247042ec852900c214d41b88ea9033e39c4018863b27520fba030c5210b1a0674a6f8bf91c8a0b641568e22805714842c6819d000e09aca6f40078002163430c800723821764030837106da00ac04d9479065255440ba9211042a0814189409b833a14842c68061005647045e8861906520d3c52b402b86e20184000836d033a1e24015830b06261b7c290858d17a209ac501402b86da0dc403080010616001c0ce85210b1a1e24000835506da0dc40308313005615bc20e809b0cce4f4c2ec91c1033e2f441e29221181238fc01280f503e5028e0128cec80c30dc41b691c10b1a000403091a10172001c2ec95510a721e240ce80a32702047a051c7b9171a028c6e940b9828204f49194061a38217640ce861d0c36001c2c6852102e202e4064800100c2047e373830c80c303242ec90ef0b1a14840ce8bd12382143c25f8eaf00c10326a96800080c30674290858d0f1215bc20e866b02e2390c1e2813300c102e63dc8b890b66014c33583c51c85028e0a4814b23d1018630e861b03f64524656400186e20db40008314801316cc3dc40018002185c9f891c10bb20022000d1c10bb20004004c371033d00063738007033a16342ec852100020a9c0048c2101464b82004c0010dce1b7c3c4861d0c36001c0ce858d0bb214843d780092122537c2b79551083a05c4916908c80130a9c74d8e8b0c720b0c75e40018dce1b7c00385d9056202e43d780090c72176400386e7056202e43d780090bca1b7c024858d0a4206745e881a90a52018428a850f021e02442108e711c4e3a6c70a82670002086c3ed8ea9102610f43188eb481731b9c0ce858d0bb214845fe8c2105d2028ea6f85b30f6d01862c68521033a2f4400385d90f5e4d7400485651d363af47578e270e2a12fc08f822b0b1a14d494a8a8e80131634290819d17a202e43c4861d0c36537c2b785c32aa2107405b8bfa800f16348e085d902ee097caa6926b043a46841b8826f0012001c030941d26ba0322030c061033a14842c682630f1215bc33380070bb205dc1ff836d06e209bc8d0954d1b52028c1498312814706740038009238217640bb837104de4684943954d04be082418080c880c3002c0bb83ff17fa1d74006826f0bb2028a003c26f02ee2ff43ae83ff0bb2003400580a30a4216340ce85d924d6087413792872a9a) (q (ReplayFast.packedGroup 6 0xc4a7f436d898a0f941b6811b022e278443040c981e603221b6c4330226172a1b5d3d3223d0d8e22a919686b335bc0378b2c80ab118c2e9805486ab16049ce40b987761bec05c87c4869f0124107434d828a027a19dc48506750d260c08a6719d6339c6728d45152e135c7d1434582660b04143c2870e790a3e27a828e868308d40d6433f83fe0664410433d984e135c614428f897212dc2ac93ee826b0a3c09a8312867702a402d8020866b00946cd4099804a34ca02cc0251519015602a8e470131015602a8058865b43cc441880d10be4f142a194e6854317a4150414b82963f2a195c4d51ae50c9e0688d90864b401480b831d85aa400a18dc5570ace0722169c31505a6054218ac315151a137414e431589b6136454742d3862a09b446182d31b0109b6187826d151d0c5614e8d7f11860c3a188ca7b042d0c263868308861f0c3c6c484d115190c3e27284cd15110c2698b84cd1af50c160b8802086030c041828308861b18cc88d43098322034c18482f2861706443da43099bbe225c06780f4860b064406982f30f6a16f42ed87af0eda125c89784988603176c024819101a61ed417994671bbe374c897850309321db405142ff8c2e11940f9426384c6283a17ec7810f060ace0cd829b82ce1eea104c049000733bc6d08003004a39ca001c29b1b3e368414e820900060bf45e492211666552c2c381650ba21ddc2b480cb12ce235c8c582b285fb000c14d8d9f1b42470464a8b32853736844e982fd1792497c14d42fd93a6009414dc29d00be000a011c29b004500360068022838f071c011404f809e008a17dd42100450a6614c8022816b02d4011414f829e008a17cc965004508e611c802282d305a4011426f84de008a17bcb5f0045073e0e7802285eb257401142f3a89a008a174d50300450b7e4ab802285b317d401142cfa1ae008a161c90b00450b0647f8022845708ac01142298452008a15dcf170045059e0b3802285731b5401142af855e008a155c2ab004508d611a8022855b0ab401140d581aa008a152c2a5004503360668022846708cc01142b78602008a15ac2fb00450ac63708022835b0aec01141938dca008a071c2b10045033e17c80228187033c01140038092364c14e82b50ba608246d080031666038c6cf80c31aea01bc0c984e90d02362a0c9cda102d617843d481930359030e6d085e11666038c061802d02d6174c27d87a903260ace86483651861064e2e687f30fae43442d281918dce008a071ceb709f60acc6ba40c39666032c0c7851b1b3e23e43f887d7132621bc46483e308163b3433884231aea163c27d84488007012415a8d93053a08246d0802d0006032c8d588db2276426c15b4003867e11bc6d083691b3e0adc0eb87770b9a27544e8851b0bc2355c3d492c926ee39bc9e89321032606443fe80e311aa030c419884d0f9e000c41383db0c0e1ab418e83a4856b01246c9829d1b42360401682b5056e12341b380ca856f48845e442b5856a367c59987770bc21ea410893ce856b17843b2836922e2032c3d1838123562ccc10888d485371eac3d7829a856705ac2c882b31b16296c4e18d80856701bc0b585790a36132c20682a701961e143d0875118fe14c2153c5e10efe063c8c38cbc80bf4b7c2e8858723421d8c7b48ca1053e45c43da80430f5a121c9d2805f07ed0a860d294de853f381c3b48e84841308240248a8f00920a746d0802d06d223a4570420980922a3c024829d053e08245998d9f04062f2464a8da0853f0a742ea804921c6367c1a48bc91b420a7c4c487770b8a034e0698022853f367c1a485d521c62f246d089890eee0a7c033851b0b9a17842e287a912ce140c46a8023109a1b9c207429f93121754871851f0b890a760248d9885371b9402f4245898a09142a7853a839b073401042018baa1eea006c00d0401017e006805e80f3003403c4053801a014a14cc00d23dd0a5e006845a81f3003407c403d801a00f213ec00d04f90a4e0068cc6850f00346e3427b801a1f4213bc00d1b7109be0068bb684d7003420d4267801a111a131c00d231109860068ab484bf00341a64257801a536211ec00d259908ee0068562845f0034345422b801a51da114c00d2459086e00690b083fb003471541f3801a3d220ecc00d08a506be006868e8337003493f4173801a05ca0bcc00d119d05d600690a682cf00348514163801a18a2010c00d0041054688a953d1519052e4fd8fe28293052c0a48151098a133c6eb41519b4a052e554814b099a1344551414b95522a842728dc88293378c47884db1b9504f601a955e82731ed4099c6df004504c665a8022824301244c240dd8092272a03ad463004501b6159802280af1dfc090402d809233ba014c5ad1f11007e00682250ddd006e19994790e9a1eea003c007002b012467640078baa287ca898593041245642fe924d09ee001a006c049005a0f74006892d004a273c71888cb02f2261a006c06d005a003400a88cb0119005600a802c801b00b4477800d002b47044c3400d801a275c01685d900da0c144658909137601d44e7400d805200b4a6b800d00ae273c036857d002a171c00d85f1110643cc11d80e12a82277a00dc00d197e015c4964015801a015c06e400d801a188400d829c801b003400d891301b200b400f801500461b7c06080f505f6) (ReplayFast.packedGroup 6 0x422c7d786a90d9105be35582d51f221b2481b4161a08e403c841801b1f5101666958d371a5e100c69c401b912a21f2008c049003601640c880c10022028c06a911d0306031e02480c680b30ce4185401b83220304069801b009208540c887b5078a0ccc1d1401b8092064406080d300b206442ed8161065e006a0b0c1910182176c008816f091205843d680d5047e0f0c0908183223a0e940be416fa1ee53c4a9741618322030406680d501a60bd202cc1bd041d00460c880c102c200441aa87b4802305bc0b080490322004406080cd01a6041c02c83c38322012410280c101a601b41b2831280b30814001870719d201643a288a282df01240b082050322000c06080d30e0e0f0452b8b8f02dd08fe02483c3074505be3a2907482c305840088191018203340698049081e05bc083823f11d505be02481910182034c0b0840f00da007420f816f28a20f041898365014505be10c816f0145103e0248215078a0e8a205c04900b1101e399864283db02cc0f680ee827f04fc7ef81ac84d742e45248c71131e43c20c2c60f0c1a18543da863d04d61dac0c2904b073241c211dc58d24d608ea11fc1bd043105f60be823f03050a1610a8fca84830a14120429d804a0a721ffc73904120ffc84490870e22419a1ffc47b20d21c3c38c906a87f701044d643f99f5a3ebc3878faa87ef066c887406380c6051457943f3a90216dc89543f18bbe532422b8872875b2e3c0128099075a36720fec63f03f90fbe3ae876902c50fb62bf918e84db09b4187829c87d749c410443e79ed20dcc44b432b89b20caa1f0c4fd07050f7e3839084870716241c183f10d0653ea1eec02516610c160128da682ef05dc182434183325552061c0c3068100b60d1802c87b7333c521429f898a0a7a1ebc3b1166d02de01080b721d50e963b4875d0002058a011c7b500461eda1cec2f30322377a1aad0b9251213a496f92e2841713247f541cf84420894036410b88164e3a02cc10b151a2a4c02c839c821723b4085820b074a1ecc1ed410b87ba146c02c8a3315262a442bb835514f2042c1eb8a85081a2a2447081cf151d0f5e1aa8a7900b228cc90183d7151d0d561aa836714cd0f761ee8a7906d2299a1eec0591466123454943db91da017c1d243d7907e2a4a1d2c3552382299a064c3bb019107ce29084eb08c61b647a981f2839f19dc2c0805928fa28ca02cc059244201640e7913f06ab2a441ed8a66839f2a4c1d2820f0432073c548835514cd073e5498a670f5217841b483d714f2082c0c781ce86ab0f5c1aa820a87b70f741d28a93192a28cc1eb83df04150f5e2c3876d2a962bd41ed817b07ae2a3a1efc3a515260d563bb8355279d0f7654683a500b24ff451943db80b20f6c8bc8a870b9e1c34476805f152217640aa94d315110f6e02c83d98f6a4484742804303224e921ebd20327021ed21aad0d10ffe1ea42f082110f8e14c44a08a87017a1d441f182ce82eb0c840b340c7834600b40638ce90ba205d49268a6709a2460485c8b9d19ce0a7e2e780c5187620bc0b2885118ad05d609081a300be33c467280c719d204842c385d1034646042fd90ef173a299c28987ed19a6174414f8ca10002066c0ba87b8818f04845d98a67114e2e740d1802d00be33c40638ce709ba173c06283d907ae38c45fe83e30ea20f6c32a8ce50b024d541aa878f10162154455840b0aa2231423e887b21ca115421c43db99e2068c0168671193619e47958c0887b31ddc67943d79766299c0638ce7018a229c5ce81a3005a13740b28803249d0f4e3a3836f00021dc2039c07307490f466c78a93098a36121e6c50728fd0cf619e8a428797009461743c98a1a1d021bcc3b906f10ef642f84a687731af4358806c8767047c0d143af8702068a1d5c88306f50e960248a1c873b497c51941cfa4021fcc10881cf150d0e6e10794370425090e12183370b5216e43db439184261424107424393560e4412185b90b521ee21c8c9af1c490d263d7874e868b188c38141d9a8a20a5c0ec4149829239620d1c049069233b41c8834919da068c583857f068a04840c58cf322de2034879885f11064b742088ce7083e33a20d1c1a319ce0d246768345021e04840128b9d042a03a4679841f078a0eec0848f5c8347068c090839b0f6633aa1cdc34919da15cc1a281a3004a2e744cf837519a50d260d18591069233a41c7c4f526b90d26901834501da081467380c519ca2e6c42d8863109e1facad583e31a8a33ac4228e3102ca20e461d8b0703fe2e720d1c1a3173a0d141a48ce901da0e3c676820519ce1314062882f1876211c3f0885102ca019409395ab05da0f8c6048e3119d631646a241a3868a0d2467480ed071e33b41028ce7240648846728b07173601bc0d1886286930e3c676839b068a043c27a82052406535c1a4439b871e33b41a2810f11c10d26910840106910e3e678838f072300945ce438f868a33cc1c3c3bb070d03ae0759284868b0e3c024839119da143409082b702660d143a04391809200945ce925f19e50e3e0248a66870f4e1c44180510b3a238a1c2c8a9116221648b9872f0b3617b21c1c3f122f22414759875d08ca058a1bdc5c708550cee111833a85ff183c17f404f856a013a094c4d1025105a6282816886f339540364251831e09421bbc04913650dbe090819a8063))))) (q (q (q (ReplayFast.packedGroup 6 0x53320b0c37d003505560248dd11b9d00ae024802a826f138ca2e404b8092006c182804a820b01c400d40fb8466030205cc049078100be024802f01722a1407d8137165103ee0248ce5009200bc07d8d710eda0f6207dc04901722a1401780fb1aee23a46d79093177d03ee024816b0af203eca988bbe81f701242e680b9150a00bc8e289890dee35d407d8d6d02aa35e205cc04902c202e4695836919c902e602481051ae200bc05c8bbf24422ca42bc81611af21964613837f19c905860248d77009204146b885771af21ddc2e685e101722efc0179221165205ac3d4896711aa1ffc868821103aa06142974105805e0f643b6804919c902e602480b9009204146b8802f03ae043c4f94105809203a40828b290af24c940b5880b2316490a082c049017302e40b08d76817301246bc8777009203a40eb810f005e06dc05c8d7511c203ea017c049020a17240be8d77005e2efc9348d7882fb01240b0817d165106166b680bd07c60e720bec049005e246c5df416180920e046724105809235ca07dc0491add03960248218810f0dfc09087b28037012400d83cb16ea55d4617401b80920614521801b035205f44a18087184e341c04f858301ca30ac2068105186203ec619805f1c2630b40b58edb054e05840c0410580920394615801b010e309c2c181850352290c6838943040a30a41ed85cf0b96452c61683e30b0e1ecc57a876d072903960248185010e309c521801b020a039410294d718521d4c61640e580920614072801b0352027c5218d0718620c4c1788efa820b01240c2801b0352027c5218d0709ea30c41898e5a81cb01246138a4309c60cf41028c30810f040c0249203186206145218c2b09a205f43788087185213ec024831305e21c1c830408788de041200dc049030a290c0be8add0b26006c61882051852021c61385d50bf6460427a8b7501ca30aa043c0490036480c618401b80922b7400d804902fa061452181f7010e4a840ff8b75009206dc3bb8eb71865021e02481f70e1a164c0c28a4302fa30a418982f1020a01dc043841316ea0e7c19f41f789de13ec082c04902fa30ac378818507b61c34521831305e21c1c0768f3b0e923dba00dc0490e1a06145218c2709c6006c75b8c330d420994840401b80920614521817d15ba0414619801b185244fc0ff807716e9006e024817d09d230ac37885d3020a30cc8c08b7506ea006a082c049030a290c613817d03ee30a42748c2b020a1e8c17941f780921c343c686a104ca01242378c2703ee30b4200907883ef01248e08c08830b01242ea818521de2b720c2c0490baa05f40fb8b75030a30c42868e95192a30ca0c2c049030a30a42ea89430e1a07e46198eb700be453c27b8c2d184e38e461541f9809205f40fb896f16e907de02485d502fa23a48e289892b3e30cc6188c2b19b6309a0c2c0490baa08142818c311d6e30cc0c28b751312080cacf8c2b184e1a84132820a830b01240be85031d6e30cc3bb820518623f6c4b68adc82fb012461a411f8baa164475b8765023e008c289416186d2058202ecdd300b900ce0198037035900be024802e82df012454a41618092305a098c049004a35fa066c0492acd01f602483c480070884112800280f34c9440487ff21a21f1c035c47503a214ba031c049077d0186031825a80630cd433b802f804a35ca015c0251b1100a62ca8687223d006e61a806b182d00468e083a50719000e2ed81910f721eac3da81310056004406080d5019a034c237801b00060d541cc801b00da01248028f95209a18d443e8819114a181436683970d4a40f4827822703fa412c38b8161080e09dc1424003832200ac00880c101a601242378003005240147ca904d005e18d443e8817103220f445286050e1a0c3c0b084890a2e33ec82240298732006a001c46f0322004401585db0f7216cc2dc87b50262030406a80cd01a601b4024820500fa42e400192e3005205f4018806103f2101c03c816f030701243a24061809208f430e90d900c205bc03c40318092083c0188fb682fb012410290b908de0644008802b0036176c3dc87b523022e3c1ba837106ce06141e9401b9f42402c821801b20e500ae0c8802b040a03043da83552172004403e92e30092000c237806d0e0e030403c816f030605f41fc81f705aa3e420c1d0150e1e404c0fb831c82fb006c16d8f8114da0b5481b416fa02e422c00d8fae80f305f482740319fd23f2c7fb803121f60c32015c01103220304069804908de00ac10c8fcb1f1a3edc00d8ff6805701240158371078100ae0c880c100da00ac03c804901a60c4a03cc0d300920ad420f83c10026088c090894306ce0864957954e8057176c0c887b90f5a1ed400880c101aa0334069806d009211bc0158db70e160f14383860d0c3a1974334873300f200a429992e30b2e110410c81612a9e3ba47e08fb71fee0c647fa402b832203040b7848900220354069846f030600ac16d82d5018208fc118832506763d92118c79f046108fe81b833b1f0108c631a893711422054118402b89120644237907d202e422c7d7802b0619060e827819101821224008846f02fb40147ca9045209a21f431986a50a9905be2ed81910f721eac3d680110182034c036804908de00a47038161061e082415a8737148e0c940b78f95209e198c826416f82de) (ReplayFast.packedGroup 6 0x4d602481348133012404c435980920d62051c04901450c56024831486130124184426d809209b2169c04905a50546024815086230124188422d809208b2208c04917fd053e024814e881f0124699440780922f32046c0490119100e0248a9687f301246f643f5809226f20e1c04903850fa60248db087b701246a843cb809235f21e2c0491ab904b6024812c8787012468d43c180921b421dfc049171d0ef60248d34873b0124abd43998092466a1cbc049248d009e0248026871b01241c64215809208521cac04912550e4e0248926871701244e04383809230ba1c0c04913990db602489c886bf0124494431380920c4a109c04904250d56024838a842f012410b43438092241a19fc0491a710cf602489a6867701246c24339809235ea19ac04919cd0cce0248bc0865f0124696432d80923602192c0491afd0c760248a86863301246c3430f809233a2186c0491b150c2e0248d8e85eb012459642db80922f0a16ac0491a5d0b360248d88854f01246cb429f809234c2142c0491b210a0e0248b2a84cb0124598424f80922c62125c049166d08fe0248394847b01245834231809233c2113c04913b908660248bc6841f01245e441fd80922eba0fcc049173907de0248aca83bb01241c941d5809233ca0d4c0491b3904be09780d882bf057ca974073805e01c4039418585063eca04dc049013505f602480251b3904f6024930a825316ac2de87b880ab00bc2718054819308cc3b8400180020032044c3e5005d017626389768077012401d8a9100ba07dc064808917960cd428685031b3e06143448da281cf17243c8887b0a8e15448aa85ee8193012402e81f71b4632c4064833500f22f2a064c04900ba32c40fb803b152217540448bcb04064714acf8d9f0e0e1ca40174089809201746588da303ee01e607980c908be353c2d1880d0a9e0ef202ec04900762a4402e84f701ce04a45e585e30c062cd403c91c7030a202486882110a621e8c3a8917080f313dc2e98463194e468c2ac84b501c204bc992849118da202202ec04900f206a40738129179615cc8d28d3700762a4409e84f900ba02240178185246a05ac6788367166904f602481a900f204a45e580e721da220c0be8d9e81cf012403c81291796039c017805d1b3e04f40d485c90be6220c0bec3311b4504f6024803b1522039c01784f325be3652073c0491b2a012401d8a9101ce2cd45d981a90af601e42e485ef110604a45e58e6f1b45039e024807902522f2c07388b50351039e024803b17c62a4203cc04901ce04a45e5803b1522368c03c8185040a3f6c6cf8661166901e602481291796368c1dd80e700f200bc25e804900762a4430192df166a36540b5824f2509039e03c802f097a06a4269857b030a02260248129179654cc44190f32a7e012486286eb06be368a03cc049097a04a45e5803b1522104c02e8d9f00f206a426c81852186230c070835d166a07542cb80910512220c225865d21e619048e6869b06e234da03cc049097a04a45e5803b15224b7c6ca85cd0112534c2d585d32256061407380e1166a15e403c4089809212f496f8d950b1e04a45e5805d1b3e104c01d8a9101124adc225867107c60fd40c285d5249a2cd40c5816b0af22504466886510d611dc87988ad264a076c1658720808f04f40234129809200ec54889890669017602e920303510176024925f1b4500ee02489d9007606a419a8bcb00ba12f427284db09c2367c0c2802f1b4650bc8798383110642746ca405d809200ec19a8bcb03520174024812900760cd4087821502fa06142738ff082fb012401d8335179606a42e480e918e604a463b80c5166a3e640938d9f05da087c00d4129809200ec19a8bcb01d2043c10a81a903ee04242678b7d1ebe1bd46cf812909fa061490c832d059a0772094c04900760cd45e581a900bb27b4017403b8092043c0fc817d1b3e41540fe803b03ee03b437a869f030a368c38387b10fc222a409481270f9a1c8c03280bd0ce21b0c02e802f1c9a1d5c59a886303fe2044a178bca80bb174c2c784fb08a23df46ee805c807701240be8d9f00762f2c10789e90309083e024810f03f200ec29b820e807701240fe81f903fe2cd401d90b900ab13a4087802f00aa538201dc04902fa367c6d181f903fe2cd40879055030a031401d802f025649cc3f0403b830a03140fc81ff03fa043c277803a8417104c277858f217a42fc33685b708d21c0c332865d04f632cc09e8d3e83fb01240be8d9f09ba138c0c290b9005d05f602481f9021e07f45e5817d12b507f602481f903fe2cd49018049040a0614062802f0ea6365496f84f503ee03b45f383d483f307f40fc81f683fb012408781fd030a08142e992a109d2367ca78802f00aa2cd42718ee483fb012406281fd09ea43dc6ca8343192e00ba0fec049018a11bc0878d9f09ba07f42c7911709de104c2d58f29073e12d20fec0c5009200bc23788451e5a3654986942483f3012408781f9030a08142e992a11b3e41548e1802f0dea45ac59a41f9809221146ca85cd0d3e367c64b802f06da337c6d141f7809236320eac04913b211841bd909d04962a440c28d950e2600ba0d4c0491b3506160248d8282fb01241028d830b9e13d42838d8d005e0a7c0be8d948077012459a92df1e96365401d83e882fb031441783e510a2)) (q (ReplayFast.packedGroup 6 0xe5c0ac401f91ca0eec19f4017899a1bd407980e6801b3d0c9658f7a8013000411080450c9e090c63590ff1c9616240048337112e26b41398281001a021c3b191a100be0bf41f3816504ba18941598029082a19bc25e801723ae0a8c152814d0f7616cc5c68187058e102c18881e90042044400f811702363c62010c3d707da38a200fcec502263b3a00bc273066e1d8c1f382810b12005c21b80da802f37f49b58e791d260af4741400d802e002400685e904263992006c009063a31ac3278221001a31ac022864f1c960084ab78337112e0a044d6800921fe162412182210002105412682a129be009c1cd821b06ae069c0d08023029a007c35d80b10691008e15183a2804331ac022864f1c960cdc00490ff0b12090c11088b9140a281c21b94df0336054c14d401780120c7463590ff0b1201143278e4b0486088400692df0bfe0a841c84013866a0754344830e801f060c104400998d601143278e4b2382067c1408001008a090c63590ff0c9e392c00780130012000411080450c9e090c63590ff1c9647040cf800f2ade004c011801701ea1d741b891a1005a1af496d8020805b0004022864f048631ac87f8e4b001e55bc009826907fd00864ff83ee802f005c054812e802f06ec8e0819f04e655bc134801304423a340108017001a162488f814301b100868e08589004208a405580af08221d3c1b78415171a19941ff4023800201141218c6b21fe193c725800f002616248e0819f226248440e482730502007c15183410295007e07a801f0299004eab7875d2382067c11082b905560abc3d78167035e1054009831b226248442ad814d004209cc0588eab0cdd004e15782ab00263e6c0e88f3c802747040cf82a5026609cc009820903f6105a009c37100c60afa008d1c1018d003e0de8c6b02e222e48e080450c9e392c0cf90ff0b1208840008013001e0e241fd82730502020c5f584b10f6e05c42c4800f17d647041c4808306e2170435f80f5026621141d68011081614546ff829700f9004e63591c1008a193c725819f21fe0dc445c8243044200040bb83fb071209cc14081b900260abc0e687bb00c60efc2d987ab0336105477b92db174a00b2009c1b906e205c42c4814d016602c407a81330f6e16cc0cd836b108a0eb4008840b0a2a37fc05d807c80230dc402980630295000601c80130002193c63590ff1c96470404a819e8003004c01c80231172192c9818e4b0812025422091c12342048403f80010572004203fd1a1238204843d680108003024405a91c102424684040807f012602dc0008398816f14842b3823b032e02dc06040938122470409085210102104410a8be902f207d4060407f812a024490183128047004c3da8999037e2ff2009c0392a92004c03f80230f6a1d8c11f407f802600e4120807f051602d203fc0230026394401c8093019e0be409f813b21ee068c10480cd01ad018607780c0804700e40119548804f0d4c1a8402397be004e1208e510072064c09989991772392c2c4843f0876051c00980230bfa09dc7f84023a5be070a009c0130266024c10481dd00363adc011822307ea037426c80608047024c0ee876d0b12008a009d1090b12009c290813306d20c841b2835b0076006c009807f041219e4071816702e60a840a2825b26ba10ca0a2c07f127205147f540e386ca006c01d82090cf218741fa8149044a096c07184d90276438c06e4149841201fc1568a6f12720b7c8719081217e0c22009cb91012e004c1154145829208240a290e3086505261a785fd04ed051e5dc843b087e00e40c98e4b13320904728814711724b7c15c812107de19443b184210b12148411f854904b2024c14582a1042e3edc7c6842507fa3fd20a3c589028e024c0b7823e828f04840a3858922f604840998193057215241aa809302921cec1314147845604cc0a48ead028e086a120c0390c9e31ac7258337048105262f285b10b6616d42f38e1d029110de39d956e83c303947f8417983c205e221ad1df07b910ce0669237061110be1d9803a82f3078c0f28178819b00bc06684d5064910ae34f840a879b23441e640a5a50a202486880a5226e2502214c53f005d037e2c180df0a5d105e178840a8107105c04192050a9110967eb8ff10e3a3fd2211c6930e7d0c26184832509860b3220ec3dd03ed0cde19b881a82233be479b81111ed905360a687bd0815073600780a911d6073220dc785290108c60168335061e07545f28230863b07741198548829f2fdc0a743158ce219dc795802e84ef0c54192831d09ca0cb202dc259021e0c4c8ff400584460014007805b04ed0e3e18e806f05050d3642c84c101e65104a7386c70939099e13690c302a101ee2c78413073e01ea02cc2670dfe016427a838f0ab23222147c7770209099e02c85d502661ee435f828e8283092c3a9833a820b4e5c60283e502d60a0a039c40b020a00ba02cc073026601b406084f5025217549ae892f0ab2164c0a084b3069e1cc402c4073844204cc27a87b505821934133405989ea3a5401d82b500361804a698a8b00e60d34516802e8093012402c401180920042018c04900610eb602483ac86570124195441980921b2a182c04906090d060248340864f012419343dd80920f72103c049040d0f4602483d0873701241cd439180920e421ebc04907ad) (q (ReplayFast.packedGroup 6 0xec2c2805311ae1f143e086eb0b420aec44d86710215014e0038209026613e407e82b72326473c00d80c300a5006602b810f01ca00341ee8099076e1dfc0c7802507020db40038209076604cc01d80190b0a1fc43eb86591802457c464801b1be20d1c3e287931d9a0ad43a182c90ca63f4a02bc049000e0824006820500b20b5419c83b7238a480c20580b906b20314783811d1e8501260038209001a1bec024824f07ba1dfc1db87c511b2217c0144049800e082400680250092103c102832f238a0b0420587a307620912024c6fb000e08243bf83b70f8a235c4298133076600ec8e9909e8053471490184290815008637d8078801b003400fc00700230ecc104400d80760034008808d081603a400f824f06ba103a00fc03b011a102c0748195239a56944058265231600660149427005d0046006803b000e07f4107821903ee04cc8e98f20801b00ec003800d03fa083c0fb81330f6a37bc203400d8076001c00680cb049e0b040c587a3077e0e5c857833e801b00ec00391cd1016464c8fe801b041204cc16082f70f6a1eac02783bd0191001e00f8021001a0124008803b0bd600641bb8007080e0df4050801a8033006402b802e80b71d44082405780da00ea00cc5d5078100460068021002200bc2ea801880ab0c5400d40118816007c0248011001a0efc01d85450cee1c3403385770ef2101c27182f10b9a146c2f1819501d247343e494b71012202c0e89306809300440068021003e018c1d4805500ae016c017807708160bc427187a501d201248e68157296e21a440682a7067602f40e981d110be15d42e984270a5e380c185407780aa544c010405b80aa008402d8e570815016e00f8021001a0044031805500ae0ea438687a5239a055c19d880d0ba613ec42f87e7115a157c18595772186006c700824700b5015e1d484071dd6236442f87e7115a01dc01780570666174c27d8fdb0816157c16d95772186045400d40579cae101c205805702060b6a03bd5130842101c379870d08160fa4271872d0e460b6c361807709d226dc4c7906e80ef04b4200906c80ab0044006801f00aa19fc0fb84070c6e3baa02ac01f0022020c1d49285102223747759093054d00460068021003e0154017801100ee00ec03f8081010720fc125408187524a140248811231623741288eeb03aa0dfc00d407f8e1a0d7c02f407780220154017800d003e01b603691cd03ee1e6c203406d9016204442988dd298e3bac12540118022008202ac0210ba2003400c40499016235c8e68eeb080d0066386914f29a604241e281830e0e3e0a006c0490816008400f870d00aa003401d801900da470400f802100921c3402a800d0076102c00c80c700db102c12583b70a8a01dc01740198076161c2ea824901e200bc46b80bf1dd601fa006c5870baa102c02f8f690ec60f64a69801900064b5405c83a9000253f4006405580420124205801f0e1a015403680811dd6235c8c59193239e006c0418eb70d2e13ec65980b905d5020e8e585f68103102c02a90b900ff0cec34f8103061501b6010806d0042007c024840b00aa0edc03b81ff073a2964950913f01c2023c00d837d046101de77588d9115a1f9c42f85d508160bc4386834300ee01fc17a90b90506082c26e8a6080ff0bc466f855f050501de27d84ef0506015c17a4055805e138c02a80771dd61bcc1db854511b200ec456913f046e07fc00d837f047901de017805500db4884125405589c60bc40c78e4d21421fc48af8eeb054e173403782a7061605ac5ae8e1701be0cec3fb83e30ba613a423187e725761242029c0b903dd012601091db0042080c024913f0075012601089890dee00bc00f80490cee16043bc88bd0f2d01260c1885922be3bac19d923f06150116011801a8073038407690c3005500b609484ba805306c48e58165050a442400a402787ba07ec21a40218042007c0be8eeb11ae464c8c58853004e00ec050801b076e00a41be80a2805300ec3bc802504ca063c84f83470ea20c5c051802504ca053c01d40278042009400f870d02fa3bac37983b711ae23648c987e7103e22b4013838307960c148e7808f05ca0f7407082950332166409e81fb08160c4c191802b0052099c8618237005d00a6205870d026209dc58787250e4629ac01786710d8601940d5800900d9009e010837f0145008e1be80148043007c0108219080e3bac46d917300460dec199402384323bac46d91730ff207dc230840b0b9217b4017835f08de1c4c84e83268043007c010883f08de0ed40d482270b924f5436b89f1248a0c9c205802f0e26092a010c83f03520cec8e6916706f5007e19f8021081e026400f81fd065e0cc41d540218042175401180272b3e07f2011c0212172102c010832f0d3e040c16a401f881e02640fe801705aa008417490c308160384272801e804300840fe802f067e008c013820d081d009e087833f0776009c28184f7065e0b54a5080f30aa61ada013c33f1d6e00ec1e1839712d9008e01081fd067e0eec017840b00ee151437c820d065e00ec16a8c71081d008604c833f0de6008420582f100464884205802f0e1a093c013803b00aa2e5419788b1018a1fa40954027867a3adc02f84e9053e1d4c197402385e20cfc01782d5009244fc0ff8e87049d008619f8099005e23a44c4803b05aa) (ReplayFast.packedGroup 6 0x9420c80a30f520b9c042829501f60c4a010c49b001e551200bc029004a00841048017099a1bd424d8707080e00ac0178045066614f42808ed105960f7c5b08900808b13fc842402b804208240148017004a101c1ca8393099a172437a898b081a3ce402e8385031a220c3be877b10b2457c24f8eb108ba0b2c17187250cea227a014c02104121bd4006849b0e0e06a434483250322176c17980d302521ed46ef912f1c5a0c1a010c02b00521724010802f001a3ce4441915f10b2131c20682b709361beca8b849f25a603cc2d18013030a14140244029801a06a402280290649011600681a9004210140174021856e003409981cf005601140148325001a008410c8133000e10643d48a0d050a14842c48eb30542066c8ee81a280530b0c1808028808b0ecc01d802b0eee142c15b80450b921bec24d84c11da21444024c2cb05ae0b7483090391c92408a022c02502d20112015c00d076600ec0be81a9080e17242be9533110622141a68169067500a60108218802704c4199400d801a173c24d80490026480c09982c1045a01f401787a30052103420583c5021238cc1f840138092004c00d85d5005600ec006849b0412003c26182ef0cf21c9448688a911560f14079885910a6101c91f8777005e062492681f68093004c00d85d5005600ec006849b0092082400784c305de19e4392890d115203b442c840b247e567c01740498026006c0069203238a102c07680c505da0122009c02b001a11bc24d800700260824901813305820ad402782f70f6a073c3d5819b005208cc11a868507a61dc447e946d0e7203d450287088027003426186f50e1a1754015803b08de126c025804d005e103491f86770b02217442487270862019c1f1858715ea1db4009404d801a10ac006800706e2567c1258069080d012e344800c80570034003802b00961bd42618eb70a1200bc91f88591152006611b8018809700ac104850d1d6d00ae0068007081603b4062802b04120dcc00d82ed2406012620584c500e600bc0929251173500ae34f800d8936003410481830e0e0124015810f01da094a015c02b001a082424d81830e0e102c28190b9210a132401740498056012437b840a809300341048007005642e4017878b05c200ec33d801880570cec015804580420cca015c33b001a126c19683f5000e00ac01d8777066a0ec44f188d710a601141b38282808b001c01ec18906ca006a015c00711d2017c89f811f06e6102c0ff820703020c4c0da400d840a0fd4006801f081500a628682b70e7a3294086401f856e143409982c1050e0f22006c205000e043c19d800d240600a4910802f10c60e3c34084cb0fd60f3c01d801986e6006a006c20506760ccc7278076800f003400f8593000e07fc89c4007801a00ac24d8007003e05b42058205021200f40fe84070666011400c8507247a00ba01ec00d0056126c003801f02da0424031840b040a00f41da865b101a217c024833b0df60064154404981da13141ea8f770a0e00ba022c06301da07f419983a903cd007e022804d00921724003801f007615f42f8888710a64a443a881388093011402680070056003406e821903520edc02588d711b2214c40f807900360c8c205842f0f1a46bc017827d0719011601e8007001a01241d7803b131a0112025c6fb1945012601580f3032a001c00695a5075e00ea01ec02b00420cfa01cc2152a01001e00382088057001c1048049005e012c01c82cd00560b5418582db201215f42174039801a087c01c81d700c600f4207833f0b920eec1d9803b070e01442058883056e0b1492a80ad198a39b201ec1d7043e006c4c68247076a00f401d4039801a087c00d85e70b2e013412380390432018c20383a9007a00ec029808b0511014e10a8fbb1ca651c201ec21f082613c43488b1f216608543158fba8073003410f801b048e104c278809b02fa01b43bf83b708160bb401c813100a6031401d8691216600f43158cc31e6500e646180390dd6351a029c78d001a026c0cc89310b2e04cc0298683045e1494952827f0f69014e71b800108fd013604c81fc809701dc024c0070092012c10480590615012e024817d03520cfc026840680930124029800d000e082402b809b00da102c04c83b30076012c03cc007041200341be81a280db0adc12f4057800e0824031805703fa08643bf83b70b9215ec1d98133007601b419984d328061bac7f18215057619c40ae406d89d60ba4205821509c23f7202bc06300ae123420740578776001c10485c90af60f1ca99900908160ba4441832f056e13e40568b4680a70b3401582d50af6402416d4049800e0824006804902da102a024c0070412081402c833909ae0314087800d084201240ff839d0e92211418c809d1e4d01260038209040a016419c80c5021e0b541db877f00320f1416d91cd032a0aa4a5b880b0592464c1a540198f460b02006c0070412012402c8205000e003400c805308160cfc125833b07a20c2c2e780c501da115c02b801b056a01b401d868d00ef480c017406d88ae01b442d8863109e1fac430883907c60f34017406d89464ba4375802f0a0e108a02bc1230fc21f9442c918b0942150c7ce4053a38a0822024c01902fa003200cc00d000e1784104804900ae02641ee809b0056063c3bf83b70032102c07e83b30266)))) (q (q (ReplayFast.packedGroup 6 0x72c2e08989002e001c013802902be05fc020802d035a0c4c1b9803b003617da016c02d004e00a40e5817f0016005c0ba8006805b009c014800d02be072c0bf8043005a0b4402c8025041200bc2e085bb1312102c00381a517a2164401d85f7028219dc3bb805b22e100b62df85af023100a600680250b82016400b8007034a161c86f817b130213a451081e503c607bc1a293e4804f003402c8025004e0822012c5bf0049009e017800d1312102c2e08017000e0da4aa5803b0bee006c0c88023924a050200dc5cd005e19dc10087510ed614b44db828f0675005e0068007034a17a40908017003601644c4840b04120bc42ea80210076008c290858721be009c8908e3115ae1d441f783e3033611a42e1802503aa00bc37984e31dda22ac5ca4027800e0694006801b0046437c2c385210baa005c09085e9004e104c27793631d66011c3c38163033655f4a2f4027800e0694006801b0046437c2c38521002e01644c4840b04120bc4010803b0baa04842f4802f0d3246dc33b80271d0a0fbc23487ad0572170c944957d2582087416f81d50de61514788806f07ad009e71683d8804b340c52c4023801a005c00d80591312102c10482f1004200ec2ea85f70302100c011802f09c619dc01284e908c606442478c6f1f4d009601785f70806270c19a402380b208244c4840b0242163c20984ef2172082c1cf8335018a137478f40218242001c02f8373040e06041898f9a803700141874017800a0c3c00681ff000e048402c89890412102c178913f14b200ec0178017074e15140ea401783fe29640178059041244fc01d86770b2617542fe8989081606942f4956d13ca07641b884a90b76006c18986a10ade01c477e822b0065003604d8005004a0b3400381a502fa1784006840b002e0ecc01d877701461ea44b388d511ae2124010802323820a1428d85cd109a115499b802f083e0c944608160804704cc072802703e204c42d785c124fa430c52f8f3523ba4b8a010c17d002e0ecc01d8777004a001c00282cd001a028c4b388d50ffe235c3d4840b0bc2026c1b3826501ca0084192924f04220594142910906ca00bc4b1801a80430404099840b0bd213ac23185db01f2297c24a802f2452035414c806f03b2149c18f81ed12e1005e051800d08160a74178817d0de6009420c927111b222b400b802f02a2151439187d30075005e010801702fa0a74012800724e2236445688d50f52003420582f10de6178400282cd034a430c19282770f9a1c8c36180270046006c189867906f200ec121841a804f009413280e5042207c4142876d24f9008600b817d053a0094003927111aa1ffc20c800d0136001416680ff020212ac257802106ce099401382770322125413080bd0f8e0a12013c00d03c100862058007005e00662a28020802f05f414e8025000e49c446c88ad0fce003420582f1000a0b3416987cd0032038400b802511864294192401982fa0a74012800724e2236445686f3001a102c17882d30e461b0c3e68005059a0064209802c80330a7400bc369006100360be809b000a0094166800701460c8400b8019053a1bcc93888d511b222b4006802186d200ea00cc0fd056e06cc705823908d2058a00bc007004a001416680fd01460c8404d801704120adc0d986fd0472058a00bc025000e001416680fd083205f4375860911b222b446a82e9064a0694006803b0f0a0fcc017832b0031003607e80a321a205f401287a905d20c942f0809b034a0034361822b002e4d8c8bf83630509005e017832b0e3d00360128b890f6a2f7c01387510a620a12002c49b001a005c20580ed004200a400283a70072042496a802502fa1bec3d48609048a235c46c813110a6217c3ab82b1005e0ecc2ed87bb07c200ec3a882850aee4eea01cc005074e00a400b840b001a00e40be87a9048a0bcc0984039802e102c076800d0089001600b840b01da00340028045000a005c20580ed001a009420c8f7a800b0084217800d002e126c084817d007200140f180e50df6009400381a50bd24b540148021081610643d486811d42091401781310b2e443c0d182ff29be095a01cc00d002e126c084817d0df6009400381a50042102c0768a4d225a16fc20c81070f52182412288d511b204c4868885f0eae0ac401784fd05b2378414283e3128209941b38254800b005c24d810903c600e45e9800521963924a2b80f504e2030201cc017093604240f1800d01ca05f40128007034a17a496a8485081600e4385861f08321ea412281310056158417f403981ca069430c878900570d841b383288053005c20580ed001a126c00385c100521ae43858db70cce00ac0248109034a29345c681c501c900ae24d8017081603b40068039074e00a424d86b90e16199c6db86eb0b7a1e8c0108017081603b40068007034a00940be8b8d1f66091446a88d90262434442f8757005e165c16c890504ca316c14240298b82005c006849b00560e9c014810903d654740be4029802e102c076800d1f0600a437d817d042900ae2e08017081603b4006802b00930554022c2151ec500ae00b800d09360424012817d0df6106483a4029800e029c00b840b01da003424d8f610df60fe49fa81a88043003400b8021042a0a7437a840b05e2126c13680ed02fa1ec445487230d861f8409380bd0e0e) (q (ReplayFast.packedGroup 5 0xc004803b001a001c005800f080e07dc938877711ae214c01e400f85d20004001800900760034386822d001e0cec12591c71012434400c80671282029404440198b0a552c0b29412801f178c27b82e90002000c004803b001a1c3403e822d0f521bcc93893eb27a239bc64a88d50a96038445482830b9e213444e8455005e0c0c26a81c12945002e001800d0002075411e866103f1002689f8eb709ee0d3a001c007001200ec00583690005002e002800706d20c3a004c00d0e1a0004002800b00320b6c00783770011006600b80038002075400181f8802f0d9c003400b8f1a001c0ce800d0e1a000403e822d0e0e263c64e800b002e15842938e9d0056197445b827504f20ee43814017801a1c343838c9d131e17543c68593000e06745e887030c460acc1b380c725ad00360068001000a082402c838b040a0ce403e822d000e480c1608133003e00bc3d687b5078a04241d2938506320f947ba400d800a082402c830b0f52000416d85e3040a0ce411682f501d60ef418c400b8cf20152004c001078a094a001c00700b20824001840b05e206dc3bb803b06ea0082001c4f71d6e00ec3bb837712da08f2000c0050002000c19c8017001a002417a800b061a47149018133081600bc5ef87530631002e002800106160014000800905ea005c00383b10de6182446b885306d200ec3bb803c8013488400640038002005c0068005000e0814186800306320024005802f06160ec493888d50ffe434400e82f51fb60064205401d92820f8c00dc7c7017a0b3a005d0b9001900263a880050002000c18c800d040a0c34185815b0002005c00280070a620d9c17a4003800a00040068205061a005c003851f08160da43b6803b061645e41d88545005d000600b800d000e069400490df0eda00043b7800307ed00063b68e852a9605ec1908369034a437c4c4805900022f7c9d2816722a6523414681c6801300240038369002d002600680090076016410490b909d226242058059005e09ac09b4009800e003400b83670bee00ec4c4840b00b2006c1048009004600ba004c98900b2163c277915329864bd4004800b007e082c17d828d0625006e003800d002e0d9c4c4805906ca0c4c04f84ef00f601d400d8017000e00749828065001a0d9c2fb803b1312102c02c8209004e00bc012814102d60f5c2a240278002262402c858f082613bc03d820b08920a5c09a803705f50076003800d002e006c1b38989034a17a467b8cf50fc6423401a80970b1e104c0bf801d0a4e09ec5e887870baa059c11980608037005c003836700350096104803b00ce45a4492833a8037003402c80250412) (ReplayFast.packedGroup 3 0x10743fc888521a21d443b685310cfd00260018009002a005c0054009801200341dd800f007622441c3888308160cc473682090dd604cc15b8290801f0034003800b033a00243c283b304120834198802f11064d8c84e837b01a10036005800706ce0752005c003001600ec046840b0e56000c0d4800b0076000c64a82648017000c00581a9077609940c581db10222374938801080170004116924524be092a004c005000e002417a8367061d00260028003059a4c9c185400380020014006800300120b6c185866105e9002600180010012002c01d8003001a0004116840b069e29640178545080e077c125400b8002))) (q (ReplayFast.packedGroup 2 0xc10c8017083a1fe4441915f000a0b6c2f3835f000e064493e840703e60faa003c0010016001c19080030012086400b841d0ff222143ff835f000a0b6c009800d1d66442407b826f02ca1e2492782930815003600180090026000400382190b9200bc1b484d3007610b4203400b800600040048219002e) (q (ReplayFast.packedGroup 1 0xb6c00b8213083a1fe42bf88850ffe434400580070cfe25043e383e30036004c09683db042211e4035923709e60e847f694171f8d001e00480010016) (ReplayFast.packedGroup 0 0x9000207e40018001001208642e485dd000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37025 : (runProg 6 (evenMask 217) (s37025,get4 s37025 0) p37025).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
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
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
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
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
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
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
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
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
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
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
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
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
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
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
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
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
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
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 51] [40] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 33] [40] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 54] [40] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 30] [40] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6247 := (m.poolC false [15, 23] [46] 0 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6263 := (m.poolC false [15, 30] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 30] [40] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 30] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h14 h16 h23 h29 h30 h64 h78 h87 h92 h93 h126 h127 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u94 := (R u30 Z1519 30)
  have u32 := (R u30 (R u29 (R u14 Z1522 14) 29) 30)
  have u26 := (R u30 (R u29 (R u14 Z1525 14) 29) 30)
  have u22 := (R u30 (R u29 (R u14 Z1527 14) 29) 30)
  have u62 := (R u30 (R u29 (R u14 Z1529 14) 29) 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s37025 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3454,Z7408,(R u1 Z3 1)⟩,⟨Z811,(R Z4672 u127 127),Z811,Z811⟩,⟨Z1778,(R Z5322 u22 22),Z1778,Z1778⟩,⟨(R Z2485 u128 128),Z5976,(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨Z176,Z3756,(R (R Z7836 u64 64) u128 128),Z176⟩,⟨(R u92 Z1026 92),Z4846,(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1969,(R Z5446 u22 22),Z1969,Z1969⟩,⟨Z2659,Z6404,Z2659,Z2659⟩⟩,⟨⟨Z344,(R Z4062 u22 22),Z344,Z344⟩,⟨Z1243,(R Z4963 u22 22),Z1243,Z1243⟩,⟨Z2089,(R (R Z5624 u26 26) u127 127),Z2089,Z2089⟩,⟨(R Z2834 u127 127),Z6857,(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4423 u26 26),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u92 Z1455 92),Z5205,(R u92 Z1455 92),(R u92 Z1455 92)⟩,⟨(R u43 Z2250 43),(R Z5764 u32 32),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u107 Z3028 107),(R (R Z7169 u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3546,Z7504,(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4745,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1837,Z5359,Z1837,Z1837⟩,⟨(R u113 Z2516 113),Z6089,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z193,Z3813,Z193,Z193⟩,⟨Z1125,Z4876,Z1125,Z1125⟩,⟨Z2018,(R Z5474 u22 22),Z2018,Z2018⟩,⟨Z2679,Z6618,Z2679,Z2679⟩⟩,⟨⟨Z372,(R Z4202 u26 26),Z372,Z372⟩,⟨Z1284,Z4997,Z1284,Z1284⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5644 u26 26),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2862 u64 64),(R (R Z6916 u64 64) u128 128),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4466 u26 26) u127 127),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u30 (R u29 Z1475 29) 30),(R Z5239 u26 26),(R u30 (R u29 Z1475 29) 30),(R u30 (R u29 Z1475 29) 30)⟩,⟨(R u45 Z2307 45),(R (R Z5785 u32 32) u127 127),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3099 u128 128),(R (R Z7271 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3642,Z7609,(R u65 Z69 65)⟩,⟨Z933,Z4787,Z933,Z933⟩,⟨Z1878,Z5387,Z1878,Z1878⟩,⟨(R u113 Z2551 113),Z6220,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u14 Z256 14),Z3860,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u23 Z1151 23),(R Z4900 u127 127),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2051,(R Z5495 u22 22),Z2051,Z2051⟩,⟨(R u113 Z2726 113),(R Z6715 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z393,(R Z4264 u26 26),Z393,Z393⟩,⟨Z1371,Z5025,Z1371,Z1371⟩,⟨(R u43 Z2210 43),Z5677,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R Z2892 u128 128),Z7013,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u92 Z607 92),(R Z4562 u32 32),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R (R (R Z1620 u87 87) u93 93) u127 127),(R Z5269 u32 32),(R (R (R Z1620 u87 87) u93 93) u127 127),(R (R (R Z1620 u87 87) u93 93) u127 127)⟩,⟨(R u109 Z2327 109),Z5811,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3234 u64 64),(R (R (R Z7319 u16 16) u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3686,Z7675,(R u65 Z130 65)⟩,⟨Z995,(R Z4810 u22 22),Z995,Z995⟩,⟨Z1913,(R Z5411 u127 127),Z1913,Z1913⟩,⟨(R u113 Z2604 113),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z300,Z3976,Z300,Z300⟩,⟨(R u23 Z1167 23),Z4944,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2067,(R Z5595 u26 26),Z2067,Z2067⟩,⟨Z2776,(R Z6768 u16 16),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4329 u22 22) u32 32),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1412,(R Z5046 u127 127),Z1412,Z1412⟩,⟨(R u107 Z2233 107),Z5698,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z2983 126),(R Z7065 u16 16),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z751,Z4592,Z751,Z751⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5293,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5842 u127 127),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3392,(R Z7374 u16 16),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3462,Z7429,(R u65 Z21 65)⟩,⟨Z821,Z4696,Z821,Z821⟩,⟨Z1782,(R (R Z5342 u26 26) u32 32),Z1782,Z1782⟩,⟨(R u49 Z2503 49),Z6000,(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨Z180,Z3761,(R (R Z7847 u64 64) u128 128),Z180⟩,⟨Z1031,(R Z4861 u32 32),Z1031,Z1031⟩,⟨Z1982,(R Z5450 u22 22),Z1982,Z1982⟩,⟨Z2664,Z6444,Z2664,Z2664⟩⟩,⟨⟨(R Z350 u87 87),(R Z4084 u32 32),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1247,(R Z4982 u26 26),Z1247,Z1247⟩,⟨Z2093,(R Z5629 u26 26),Z2093,Z2093⟩,⟨(R (R Z2838 u87 87) u127 127),Z6863,(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨(R u43 Z516 43),(R Z4438 u26 26),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u92 Z1459 92),(R (R Z5212 u22 22) u32 32),(R u92 Z1459 92),(R u92 Z1459 92)⟩,⟨(R u107 Z2270 107),(R Z5769 u32 32),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u107 Z3045 107),(R Z7176 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3572,(R (R Z7511 u64 64) u128 128),(R u1 Z39 1)⟩,⟨Z883,(R Z4750 u127 127),Z883,Z883⟩,⟨Z1844,(R Z5374 u32 32),Z1844,Z1844⟩,⟨(R u113 Z2521 113),(R Z6108 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3826,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1133,Z4884,Z1133,Z1133⟩,⟨Z2029,(R Z5478 u22 22),Z2029,Z2029⟩,⟨(R u49 Z2688 49),(R (R Z6652 u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4214 u32 32),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1305 u93 93),(R Z5012 u32 32),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨Z2155,(R (R Z5651 u26 26) u127 127),Z2155,Z2155⟩,⟨Z2867,(R Z6926 u16 16),Z2867,Z2867⟩⟩,⟨⟨Z565,(R Z4476 u32 32),Z565,Z565⟩,⟨(R u29 (R u23 Z1583 23) 29),(R Z5243 u26 26),(R u29 (R u23 Z1583 23) 29),(R u29 (R u23 Z1583 23) 29)⟩,⟨(R u109 Z2314 109),Z5791,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7282 u64 64) u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3654,Z7624,(R u1 Z89 1)⟩,⟨(R u23 Z954 23),Z4793,(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z1884,Z5393,Z1884,Z1884⟩,⟨(R u113 Z2555 113),(R Z6244 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z276,Z3864,Z276,Z276⟩,⟨(R u23 Z1155 23),(R Z4924 u26 26),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2055,(R Z5500 u22 22),Z2055,Z2055⟩,⟨(R Z2757 u22 22),Z6726,(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨Z398,Z4282,Z398,Z398⟩,⟨(R Z1384 u28 28),Z5031,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u43 Z2216 43),Z5683,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u113 Z2928 113),Z7025,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z613,(R Z4569 u32 32),Z613,Z613⟩,⟨(R (R (R Z1624 u87 87) u93 93) u127 127),(R Z5273 u32 32),(R (R (R Z1624 u87 87) u93 93) u127 127),(R (R (R Z1624 u87 87) u93 93) u127 127)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5818,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3317,(R Z7329 u16 16),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z150,Z3710,(R (R Z7684 u64 64) u128 128),Z150⟩,⟨Z1002,(R Z4829 u26 26),Z1002,Z1002⟩,⟨(R u109 Z1930 109),(R (R Z5431 u22 22) u26 26),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2614 113),Z6304,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u23 Z308 23),(R Z4000 u26 26),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u23 Z1173 23),Z4948,(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z2077,(R (R Z5610 u26 26) u32 32),Z2077,Z2077⟩,⟨Z2783,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2783,Z2783⟩⟩,⟨⟨(R u14 Z470 14),(R Z4333 u22 22),(R u14 Z470 14),(R u14 Z470 14)⟩,⟨(R u92 Z1443 92),Z5051,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u107 Z2238 107),(R Z5704 u127 127),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 Z2989 126),Z7099,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z756,Z4608,Z756,Z756⟩,⟨Z1744,Z5299,Z1744,Z1744⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5853,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3397,(R (R (R Z7382 u16 16) u64 64) u128 128),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3467,Z7480,(R u65 Z25 65)⟩,⟨(R Z825 u78 78),(R Z4728 u127 127),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1807,(R Z5348 u26 26),Z1807,Z1807⟩,⟨(R u113 Z2508 113),Z6020,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z185,Z3765,Z185,Z185⟩,⟨(R u92 Z1035 92),(R Z4865 u32 32),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1991,(R (R Z5465 u22 22) u32 32),Z1991,Z1991⟩,⟨Z2671,Z6463,Z2671,Z2671⟩⟩,⟨⟨Z354,Z4100,Z354,Z354⟩,⟨(R Z1251 u87 87),(R Z4986 u26 26),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2097,(R Z5634 u26 26),Z2097,Z2097⟩,⟨Z2844,Z6875,Z2844,Z2844⟩⟩,⟨⟨(R u43 Z525 43),(R Z4448 u26 26),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u92 Z1463 92),(R Z5216 u22 22),(R u92 Z1463 92),(R u92 Z1463 92)⟩,⟨(R u107 Z2274 107),(R Z5774 u32 32),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R (R Z3074 u28 28) u64 64),(R (R Z7214 u64 64) u128 128),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3579,Z7552,(R u1 Z45 1)⟩,⟨(R (R Z908 u22 22) u26 26),Z4772,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1858,(R Z5378 u32 32),Z1858,Z1858⟩,⟨(R u49 Z2526 49),Z6124,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3831,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1142 u94 94),Z4889,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2041,(R Z5483 u22 22),Z2041,Z2041⟩,⟨(R u113 Z2708 113),Z6676,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z382,Z4224,Z382,Z382⟩,⟨Z1341,(R Z5016 u32 32),Z1341,Z1341⟩,⟨Z2178,(R Z5666 u32 32),Z2178,Z2178⟩,⟨Z2873,Z6954,Z2873,Z2873⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4498,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u29 (R u23 Z1587 23) 29),Z5249,(R u29 (R u23 Z1587 23) 29),(R u29 (R u23 Z1587 23) 29)⟩,⟨(R u109 Z2319 109),Z5797,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u126 Z3201 126),(R Z7295 u16 16),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3671,Z7640,(R u1 Z101 1)⟩,⟨(R Z984 u87 87),(R Z4798 u127 127),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1888,Z5399,Z1888,Z1888⟩,⟨Z2575,(R Z6261 u16 16),Z2575,Z2575⟩⟩,⟨⟨Z286,Z3880,Z286,Z286⟩,⟨(R u23 Z1159 23),Z4933,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2059,(R (R Z5507 u22 22) u127 127),Z2059,Z2059⟩,⟨(R u126 Z2762 126),Z6756,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z402,Z4293,Z402,Z402⟩,⟨(R u92 Z1389 92),Z5036,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u43 Z2223 43),Z5688,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2946,(R (R Z7035 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u30 (R u14 Z688 14) 30),(R Z4573 u32 32),(R u30 (R u14 Z688 14) 30),(R u30 (R u14 Z688 14) 30)⟩,⟨(R u92 Z1668 92),Z5280,(R u92 Z1668 92),(R u92 Z1668 92)⟩,⟨(R u109 Z2356 109),Z5824,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3327,(R Z7338 u16 16),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z160,Z3719,(R (R Z7811 u64 64) u128 128),Z160⟩,⟨Z1016,(R Z4833 u26 26),Z1016,Z1016⟩,⟨Z1950,(R (R Z5436 u22 22) u26 26),Z1950,Z1950⟩,⟨Z2628,(R (R Z6348 u64 64) u128 128),Z2628,Z2628⟩⟩,⟨⟨(R u23 Z317 23),Z4016,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R u23 Z1211 23),(R Z4954 u22 22),(R u23 Z1211 23),(R u23 Z1211 23)⟩,⟨Z2081,(R (R Z5614 u26 26) u32 32),Z2081,Z2081⟩,⟨Z2795,Z6790,Z2795,Z2795⟩⟩,⟨⟨Z489,(R Z4350 u22 22),Z489,Z489⟩,⟨(R u92 Z1447 92),(R Z5195 u26 26),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨Z2242,(R Z5755 u32 32),Z2242,Z2242⟩,⟨Z2996,(R (R Z7117 u64 64) u128 128),Z2996,Z2996⟩⟩,⟨⟨Z772,Z4628,Z772,Z772⟩,⟨Z1768,Z5307,Z1768,Z1768⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5859 u127 127),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3432,(R (R (R Z7387 u16 16) u64 64) u128 128),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3496,Z7489,(R u65 Z29 65)⟩,⟨(R Z829 u78 78),(R Z4738 u26 26),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u107 Z1827 107),Z5354,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2512 113),(R Z6040 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z189,Z3799,Z189,Z189⟩,⟨(R (R Z1089 u87 87) u93 93),Z4871,(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1995,(R (R Z5469 u22 22) u32 32),Z1995,Z1995⟩,⟨Z2675,Z6484,Z2675,Z2675⟩⟩,⟨⟨Z360,(R Z4120 u127 127),Z360,Z360⟩,⟨(R u29 Z1266 29),(R Z4992 u32 32),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2101,(R Z5639 u26 26),Z2101,Z2101⟩,⟨Z2853,Z6893,Z2853,Z2853⟩⟩,⟨⟨(R u107 Z545 107),(R Z4452 u26 26),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u30 (R u29 Z1468 29) 30),(R (R Z5221 u22 22) u127 127),(R u30 (R u29 Z1468 29) 30),(R u30 (R u29 Z1468 29) 30)⟩,⟨(R u107 Z2278 107),(R Z5779 u32 32),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R (R Z3078 u28 28) u64 64),Z7232,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3632,Z7572,(R u65 Z65 65)⟩,⟨Z927,Z4781,Z927,Z927⟩,⟨Z1863,Z5383,Z1863,Z1863⟩,⟨(R u49 Z2531 49),Z6152,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3849,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1146 u94 94),Z4894,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2047,(R Z5489 u22 22),Z2047,Z2047⟩,⟨(R u113 Z2718 113),Z6696,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z389,Z4240,Z389,Z389⟩,⟨(R u92 Z1349 92),Z5021,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨Z2203,(R (R Z5671 u32 32) u127 127),Z2203,Z2203⟩,⟨(R Z2888 u128 128),Z6976,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u92 Z594 92),(R Z4554 u32 32),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1591,Z5254,Z1591,Z1591⟩,⟨(R u109 Z2323 109),Z5804,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R u126 (R Z3208 u94 94) 126) u128 128),(R Z7308 u16 16),(R (R u126 (R Z3208 u94 94) 126) u128 128),(R (R u126 (R Z3208 u94 94) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3680,Z7664,(R u65 Z118 65)⟩,⟨Z989,(R Z4804 u22 22),Z989,Z989⟩,⟨(R u45 Z1898 45),Z5405,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u49 Z2579 49),(R Z6270 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3884,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u23 Z1163 23),(R Z4939 u26 26),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2063,(R Z5591 u26 26),Z2063,Z2063⟩,⟨Z2772,Z6761,Z2772,Z2772⟩⟩,⟨⟨(R u1 Z414 1),(R Z4310 u127 127),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u92 Z1393 92),(R Z5041 u127 127),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u107 Z2228 107),Z5693,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R Z2971 u26 26) u62 62),(R Z7055 u16 16),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R Z4578 u32 32),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5287,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z5832,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3351,(R (R (R Z7352 u16 16) u64 64) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z167,Z3735,(R (R Z7826 u64 64) u128 128),Z167⟩,⟨Z1022,(R Z4839 u32 32),Z1022,Z1022⟩,⟨Z1962,(R (R Z5440 u22 22) u26 26),Z1962,Z1962⟩,⟨Z2646,Z6372,Z2646,Z2646⟩⟩,⟨⟨Z331,Z4036,Z331,Z331⟩,⟨Z1239,(R Z4959 u22 22),Z1239,Z1239⟩,⟨Z2085,(R Z5619 u26 26),Z2085,Z2085⟩,⟨Z2804,Z6821,Z2804,Z2804⟩⟩,⟨⟨Z501,(R (R Z4365 u22 22) u127 127),Z501,Z501⟩,⟨(R u92 Z1451 92),Z5200,(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨(R u43 Z2246 43),(R (R Z5760 u32 32) u127 127),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u43 Z3009 43),Z7149,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z776,Z4650,Z776,Z776⟩,⟨Z1772,(R Z5315 u22 22),Z1772,Z1772⟩,⟨Z2479,(R Z5870 u127 127),Z2479,Z2479⟩,⟨Z3437,(R (R (R Z7396 u16 16) u64 64) u128 128),Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3455,(R (R Z7410 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z812,Z4676,Z812,Z812⟩,⟨Z1779,(R Z5324 u22 22),Z1779,Z1779⟩,⟨(R Z2486 u128 128),Z5980,(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z177,Z3758,(R (R Z7839 u64 64) u128 128),Z177⟩,⟨Z1027,(R Z4848 u127 127),Z1027,Z1027⟩,⟨Z1972,(R Z5447 u22 22),Z1972,Z1972⟩,⟨Z2660,Z6420,Z2660,Z2660⟩⟩,⟨⟨(R Z347 u87 87),(R Z4064 u22 22),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1244,(R (R Z4965 u22 22) u127 127),Z1244,Z1244⟩,⟨Z2090,(R Z5626 u26 26),Z2090,Z2090⟩,⟨(R (R Z2835 u87 87) u127 127),Z6858,(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4424 u26 26),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u92 Z1456 92),(R Z5207 u127 127),(R u92 Z1456 92),(R u92 Z1456 92)⟩,⟨(R u43 Z2251 43),(R Z5765 u32 32),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u107 Z3033 107),(R (R Z7171 u64 64) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3547,Z7506,(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4746,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1840,Z5360,Z1840,Z1840⟩,⟨(R u113 Z2517 113),Z6092,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z194,Z3816,Z194,Z194⟩,⟨Z1127,Z4878,Z1127,Z1127⟩,⟨Z2020,(R Z5475 u22 22),Z2020,Z2020⟩,⟨Z2680,Z6620,Z2680,Z2680⟩⟩,⟨⟨(R Z375 u16 16),Z4206,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1296,Z4998,Z1296,Z1296⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5646 u26 26) u127 127),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2864 u64 64),(R Z6920 u16 16),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4467 u26 26) u127 127),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u29 Z1477 29),(R Z5240 u26 26),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2309 45),(R (R Z5787 u32 32) u127 127),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3105,Z7272,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3651,(R (R Z7611 u64 64) u128 128),(R u65 Z70 65)⟩,⟨Z934,(R Z4789 u32 32),Z934,Z934⟩,⟨Z1879,(R Z5389 u127 127),Z1879,Z1879⟩,⟨(R u113 Z2552 113),(R (R Z6230 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u14 Z258 14),Z3861,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R u23 Z1152 23),(R Z4902 u127 127),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2052,(R Z5496 u22 22),Z2052,Z2052⟩,⟨Z2734,Z6717,Z2734,Z2734⟩⟩,⟨⟨Z394,(R Z4274 u32 32),Z394,Z394⟩,⟨(R Z1381 u28 28),Z5026,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u43 Z2212 43),(R Z5679 u127 127),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u49 Z2902 49),(R (R Z7015 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u92 Z608 92),(R Z4564 u32 32),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R (R Z1621 u93 93) u127 127),(R Z5270 u32 32),(R (R Z1621 u93 93) u127 127),(R (R Z1621 u93 93) u127 127)⟩,⟨(R u109 Z2328 109),(R Z5813 u127 127),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3235 u64 64),(R Z7320 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨Z139,Z3688,(R (R Z7677 u64 64) u128 128),Z139⟩,⟨Z996,(R (R Z4812 u22 22) u127 127),Z996,Z996⟩,⟨(R u109 Z1918 109),Z5412,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2605 113),(R (R (R Z6291 u16 16) u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z302,Z3984,Z302,Z302⟩,⟨(R u23 Z1168 23),Z4945,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2068,(R (R Z5597 u26 26) u127 127),Z2068,Z2068⟩,⟨(R u126 Z2777 126),(R Z6771 u16 16),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z455,(R (R Z4330 u22 22) u32 32),Z455,Z455⟩,⟨(R u92 Z1440 92),Z5047,(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u107 Z2234 107),Z5699,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 Z2984 126),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z752,Z4596,Z752,Z752⟩,⟨Z1731,Z5294,Z1731,Z1731⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5843,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3393,(R (R (R Z7376 u16 16) u64 64) u128 128),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3463,(R (R Z7467 u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z822,Z4700,Z822,Z822⟩,⟨Z1784,(R Z5343 u26 26),Z1784,Z1784⟩,⟨(R u49 Z2505 49),Z6009,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z182,Z3762,(R (R Z7850 u64 64) u128 128),Z182⟩,⟨(R u92 Z1032 92),(R Z4862 u32 32),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1985,(R Z5451 u22 22),Z1985,Z1985⟩,⟨Z2666,(R (R Z6448 u64 64) u128 128),Z2666,Z2666⟩⟩,⟨⟨(R Z351 u87 87),Z4088,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R Z1248 u87 87),(R Z4983 u26 26),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2094,(R (R Z5631 u26 26) u127 127),Z2094,Z2094⟩,⟨(R (R Z2839 u87 87) u127 127),Z6864,(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4440 u26 26),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u92 Z1460 92),(R Z5213 u22 22),(R u92 Z1460 92),(R u92 Z1460 92)⟩,⟨(R u107 Z2271 107),(R Z5770 u32 32),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z3047 u127 127),(R Z7181 u16 16),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3574,(R (R Z7521 u64 64) u128 128),(R u1 Z41 1)⟩,⟨(R (R Z904 u22 22) u26 26),Z4768,(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨Z1847,(R Z5375 u32 32),Z1847,Z1847⟩,⟨Z2522,Z6112,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z225 65),Z3828,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1134,Z4885,Z1134,Z1134⟩,⟨Z2032,(R (R Z5480 u22 22) u127 127),Z2032,Z2032⟩,⟨(R u49 Z2694 49),Z6660,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4215 u32 32),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1306 u93 93),(R Z5013 u32 32),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2175,(R Z5663 u32 32),Z2175,Z2175⟩,⟨Z2869,(R Z6929 u16 16),Z2869,Z2869⟩⟩,⟨⟨Z567,Z4484,Z567,Z567⟩,⟨(R u29 Z1584 29),(R Z5244 u26 26),(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u109 Z2315 109),Z5792,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R (R Z7286 u64 64) u128 128),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3656,(R (R Z7626 u64 64) u128 128),(R u1 Z90 1)⟩,⟨Z970,Z4794,Z970,Z970⟩,⟨Z1885,Z5394,Z1885,Z1885⟩,⟨(R u113 Z2556 113),(R Z6245 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z277,Z3866,Z277,Z277⟩,⟨(R u23 Z1156 23),(R Z4927 u32 32),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2056,(R (R Z5502 u22 22) u127 127),Z2056,Z2056⟩,⟨(R (R Z2758 u22 22) u62 62),(R (R Z6730 u64 64) u128 128),(R (R Z2758 u22 22) u62 62),(R (R Z2758 u22 22) u62 62)⟩⟩,⟨⟨Z399,Z4286,Z399,Z399⟩,⟨(R Z1385 u28 28),Z5032,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u43 Z2218 43),Z5684,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u113 Z2934 113),(R (R Z7026 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4570 u32 32),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u92 Z1656 92),(R Z5274 u32 32),(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R u45 Z2334 45),Z5819,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3321,(R (R (R Z7331 u16 16) u64 64) u128 128),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z152,Z3712,(R (R Z7686 u64 64) u128 128),Z152⟩,⟨Z1005,(R Z4830 u26 26),Z1005,Z1005⟩,⟨(R u109 Z1931 109),(R (R (R Z5433 u22 22) u26 26) u32 32),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2616 113),Z6320,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z309,Z4004,Z309,Z309⟩,⟨Z1201,Z4949,Z1201,Z1201⟩,⟨Z2078,(R (R Z5611 u26 26) u32 32),Z2078,Z2078⟩,⟨Z2787,Z6779,Z2787,Z2787⟩⟩,⟨⟨(R u14 Z472 14),(R Z4337 u22 22),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u92 Z1444 92),(R Z5053 u127 127),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u107 Z2239 107),(R Z5706 u127 127),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u126 Z2990 126),Z7104,(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z758,(R Z4620 u127 127),Z758,Z758⟩,⟨Z1753,Z5300,Z1753,Z1753⟩,⟨Z2435,Z5854,Z2435,Z2435⟩,⟨Z3399,(R Z7383 u16 16),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3489,(R (R Z7482 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R Z826 u78 78),Z4734,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u107 Z1815 107),(R Z5349 u26 26),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2509 113),(R (R Z6025 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z186,Z3769,Z186,Z186⟩,⟨Z1038,(R (R Z4867 u32 32) u127 127),Z1038,Z1038⟩,⟨Z1992,(R (R Z5466 u22 22) u32 32),Z1992,Z1992⟩,⟨Z2672,Z6464,Z2672,Z2672⟩⟩,⟨⟨Z356,Z4104,Z356,Z356⟩,⟨(R Z1252 u87 87),(R Z4987 u26 26),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨Z2098,(R Z5635 u26 26),Z2098,Z2098⟩,⟨Z2847,(R (R Z6877 u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨(R u43 Z530 43),(R Z4449 u26 26),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u92 Z1464 92),(R Z5217 u22 22),(R u92 Z1464 92),(R u92 Z1464 92)⟩,⟨(R u107 Z2275 107),(R Z5775 u32 32),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R (R Z3075 u28 28) u64 64),Z7219,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3591,(R (R Z7556 u64 64) u128 128),(R u65 Z62 65)⟩,⟨Z920,(R Z4774 u32 32),Z920,Z920⟩,⟨Z1859,(R Z5379 u32 32),Z1859,Z1859⟩,⟨(R u49 Z2528 49),Z6137,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3842,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1143 u94 94),Z4890,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2043,(R Z5484 u22 22),Z2043,Z2043⟩,⟨(R u113 Z2712 113),Z6680,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z383,Z4228,Z383,Z383⟩,⟨Z1343,(R Z5017 u32 32),Z1343,Z1343⟩,⟨Z2195,(R Z5667 u32 32),Z2195,Z2195⟩,⟨Z2876,(R (R Z6958 u64 64) u128 128),Z2876,Z2876⟩⟩,⟨⟨(R Z589 u28 28),Z4500,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u29 Z1588 29),Z5250,(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u109 Z2320 109),Z5798,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R u126 Z3205 126) u128 128),(R Z7299 u16 16),(R (R u126 Z3205 126) u128 128),(R (R u126 Z3205 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3672,Z7661,(R u1 Z104 1)⟩,⟨(R Z985 u87 87),(R (R Z4800 u22 22) u26 26),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1889,Z5400,Z1889,Z1889⟩,⟨(R u49 Z2576 49),(R Z6262 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z289,Z3881,Z289,Z289⟩,⟨(R u23 Z1160 23),Z4934,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2060,(R (R Z5588 u26 26) u32 32),Z2060,Z2060⟩,⟨(R u126 Z2768 126),Z6757,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z403,Z4295,Z403,Z403⟩,⟨(R u92 Z1390 92),Z5037,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u43 Z2224 43),Z5689,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2949,Z7045,Z2949,Z2949⟩⟩,⟨⟨(R u30 (R u14 Z691 14) 30),(R Z4574 u32 32),(R u30 (R u14 Z691 14) 30),(R u30 (R u14 Z691 14) 30)⟩,⟨(R (R Z1675 u94 94) u128 128),Z5281,(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R u109 Z2357 109),Z5825,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3328,(R Z7339 u16 16),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z161,Z3721,(R (R Z7814 u64 64) u128 128),Z161⟩,⟨(R u92 Z1017 92),(R Z4834 u26 26),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1955,(R (R Z5437 u22 22) u26 26),Z1955,Z1955⟩,⟨Z2633,Z6352,Z2633,Z2633⟩⟩,⟨⟨(R u23 Z320 23),Z4020,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1220,(R (R Z4956 u22 22) u32 32),Z1220,Z1220⟩,⟨Z2082,(R (R (R Z5616 u26 26) u32 32) u127 127),Z2082,Z2082⟩,⟨(R u23 Z2796 23),Z6794,(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨Z495,(R Z4351 u22 22),Z495,Z495⟩,⟨(R u92 Z1448 92),Z5196,(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u43 Z2243 43),(R Z5756 u32 32),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2999,Z7125,Z2999,Z2999⟩⟩,⟨⟨Z773,Z4632,Z773,Z773⟩,⟨Z1769,(R Z5309 u127 127),Z1769,Z1769⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5861 u127 127),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3433,(R Z7389 u16 16),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3510,Z7496,(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4739,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1828 107),Z5355,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2513 113),Z6048,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z190,Z3800,Z190,Z190⟩,⟨(R (R Z1090 u87 87) u93 93),Z4872,(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1996,(R (R Z5470 u22 22) u32 32),Z1996,Z1996⟩,⟨Z2676,(R (R Z6492 u64 64) u128 128),Z2676,Z2676⟩⟩,⟨⟨Z365,(R Z4193 u22 22),Z365,Z365⟩,⟨(R u29 Z1267 29),Z4993,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5640 u26 26),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2856,(R Z6901 u16 16),Z2856,Z2856⟩⟩,⟨⟨(R u107 Z547 107),(R Z4458 u26 26),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u30 (R u29 Z1470 29) 30),(R Z5235 u26 26),(R u30 (R u29 Z1470 29) 30),(R u30 (R u29 Z1470 29) 30)⟩,⟨(R u45 Z2299 45),(R Z5780 u32 32),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u92 Z3093 92),(R (R Z7237 u64 64) u128 128),(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3637,(R (R Z7577 u64 64) u128 128),(R u65 Z66 65)⟩,⟨Z930,(R Z4783 u127 127),Z930,Z930⟩,⟨Z1867,Z5384,Z1867,Z1867⟩,⟨(R u49 Z2532 49),Z6160,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z244,Z3854,Z244,Z244⟩,⟨(R Z1147 u94 94),Z4895,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2048,(R Z5490 u22 22),Z2048,Z2048⟩,⟨(R u113 Z2719 113),(R (R Z6705 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z390,Z4244,Z390,Z390⟩,⟨Z1353,Z5022,Z1353,Z1353⟩,⟨Z2204,Z5673,Z2204,Z2204⟩,⟨Z2889,Z6979,Z2889,Z2889⟩⟩,⟨⟨(R u92 Z597 92),(R Z4556 u32 32),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨(R u23 Z1592 23),Z5255,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u109 Z2324 109),(R Z5806 u127 127),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u126 (R Z3209 u94 94) 126),(R Z7312 u16 16),(R u126 (R Z3209 u94 94) 126),(R u126 (R Z3209 u94 94) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3682,(R (R Z7666 u64 64) u128 128),(R u65 Z126 65)⟩,⟨Z990,(R Z4807 u22 22),Z990,Z990⟩,⟨(R u45 Z1899 45),(R Z5407 u127 127),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u49 Z2591 49),(R Z6272 u16 16),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3885,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u23 Z1164 23),Z4940,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2064,(R Z5592 u26 26),Z2064,Z2064⟩,⟨Z2773,(R (R Z6763 u64 64) u128 128),Z2773,Z2773⟩⟩,⟨⟨(R Z429 u13 13),(R Z4312 u127 127),(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R u92 Z1394 92),Z5042,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u107 Z2229 107),Z5694,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u126 Z2973 126),(R Z7056 u16 16),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z4580 u32 32),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5289,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z5836 u127 127),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,⟨Z3352,(R Z7370 u16 16),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z172,Z3738,(R (R Z7829 u64 64) u128 128),Z172⟩,⟨(R u92 Z1023 92),Z4843,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1964,(R (R (R Z5442 u22 22) u26 26) u127 127),Z1964,Z1964⟩,⟨Z2647,Z6384,Z2647,Z2647⟩⟩,⟨⟨Z333,(R Z4048 u127 127),Z333,Z333⟩,⟨Z1240,(R Z4960 u22 22),Z1240,Z1240⟩,⟨Z2086,(R Z5620 u26 26),Z2086,Z2086⟩,⟨(R u23 Z2807 23),Z6823,(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨Z505,(R (R Z4368 u22 22) u127 127),Z505,Z505⟩,⟨(R u92 Z1452 92),Z5201,(R u92 Z1452 92),(R u92 Z1452 92)⟩,⟨(R u43 Z2247 43),(R Z5761 u32 32),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u43 Z3011 43),(R (R Z7151 u64 64) u128 128),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z808,Z4652,Z808,Z808⟩,⟨Z1774,(R (R Z5317 u22 22) u32 32),Z1774,Z1774⟩,⟨(R Z2482 u128 128),Z5956,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3439,Z7399,Z3439,Z3439⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3458,(R (R Z7422 u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z813,Z4680,Z813,Z813⟩,⟨Z1780,(R (R Z5326 u22 22) u127 127),Z1780,Z1780⟩,⟨(R u49 Z2491 49),Z5984,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z178,Z3759,(R (R Z7841 u64 64) u128 128),Z178⟩,⟨(R u92 Z1029 92),(R Z4859 u32 32),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1976,(R Z5448 u22 22),Z1976,Z1976⟩,⟨Z2661,Z6424,Z2661,Z2661⟩⟩,⟨⟨Z348,(R Z4072 u26 26),Z348,Z348⟩,⟨Z1245,(R Z4979 u26 26),Z1245,Z1245⟩,⟨Z2091,(R Z5627 u26 26),Z2091,Z2091⟩,⟨(R Z2836 u87 87),Z6860,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4430 u26 26) u32 32),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u92 Z1457 92),(R (R Z5209 u22 22) u26 26),(R u92 Z1457 92),(R u92 Z1457 92)⟩,⟨(R u43 Z2252 43),(R (R Z5767 u32 32) u127 127),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u107 Z3035 107),(R Z7174 u16 16),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3551,Z7507,(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4747,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1841,(R Z5362 u127 127),Z1841,Z1841⟩,⟨(R u113 Z2518 113),(R (R Z6098 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3817,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1128,Z4879,Z1128,Z1128⟩,⟨Z2021,(R Z5476 u22 22),Z2021,Z2021⟩,⟨(R u49 Z2682 49),(R (R Z6628 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z376,Z4208,Z376,Z376⟩,⟨(R Z1301 u93 93),Z4999,(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5647 u26 26),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2865 u64 64),(R Z6924 u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4468 u26 26) u127 127),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u29 (R Z1492 u13 13) 29),(R Z5241 u26 26),(R u29 (R Z1492 u13 13) 29),(R u29 (R Z1492 u13 13) 29)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5789,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R u45 Z3117 45),(R (R Z7277 u64 64) u128 128),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3652,(R (R Z7617 u64 64) u128 128),(R u65 Z71 65)⟩,⟨Z936,Z4790,Z936,Z936⟩,⟨Z1880,Z5390,Z1880,Z1880⟩,⟨(R u113 Z2553 113),(R (R Z6232 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u14 Z262 14),Z3862,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u23 Z1153 23),Z4921,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2053,(R (R Z5498 u22 22) u127 127),Z2053,Z2053⟩,⟨Z2737,Z6723,Z2737,Z2737⟩⟩,⟨⟨Z396,(R Z4276 u32 32),Z396,Z396⟩,⟨(R Z1382 u28 28),(R Z5028 u127 127),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u43 Z2213 43),Z5681,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u113 Z2921 113),Z7016,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u92 Z610 92),(R Z4566 u32 32),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨(R (R (R Z1622 u87 87) u93 93) u127 127),(R Z5271 u32 32),(R (R (R Z1622 u87 87) u93 93) u127 127),(R (R (R Z1622 u87 87) u93 93) u127 127)⟩,⟨(R u45 Z2330 45),(R Z5815 u127 127),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3236 u64 64),(R Z7324 u16 16),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3707,Z7679,Z141⟩,⟨Z999,(R Z4826 u26 26),Z999,Z999⟩,⟨(R u109 Z1924 109),(R Z5414 u127 127),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2612 113),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z304,(R Z3989 u22 22),Z304,Z304⟩,⟨(R u23 Z1170 23),Z4946,(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨Z2069,(R (R Z5608 u26 26) u32 32),Z2069,Z2069⟩,⟨(R u126 Z2778 126),(R Z6773 u16 16),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z459,(R (R Z4331 u22 22) u32 32),Z459,Z459⟩,⟨(R u92 Z1441 92),Z5048,(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u107 Z2235 107),(R Z5701 u127 127),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 Z2985 126),(R (R Z7081 u64 64) u128 128),(R u126 Z2985 126),(R u126 Z2985 126)⟩⟩,⟨⟨Z753,Z4600,Z753,Z753⟩,⟨Z1742,Z5295,Z1742,Z1742⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5844,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3394,(R Z7377 u16 16),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3464,Z7474,(R u65 Z23 65)⟩,⟨Z823,(R Z4708 u127 127),Z823,Z823⟩,⟨(R u43 Z1789 43),(R Z5344 u26 26),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2506 113),Z6012,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z183,Z3763,Z183,Z183⟩,⟨(R u92 Z1033 92),(R Z4863 u32 32),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1988,(R (R Z5453 u22 22) u127 127),Z1988,Z1988⟩,⟨Z2667,Z6452,Z2667,Z2667⟩⟩,⟨⟨(R Z352 u87 87),Z4092,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1249 u87 87),(R Z4984 u26 26),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2095,(R Z5632 u26 26),Z2095,Z2095⟩,⟨Z2840,Z6869,Z2840,Z2840⟩⟩,⟨⟨(R u43 Z521 43),(R Z4442 u26 26),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u92 Z1461 92),(R Z5214 u22 22),(R u92 Z1461 92),(R u92 Z1461 92)⟩,⟨(R u107 Z2272 107),(R Z5771 u32 32),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3052,(R (R (R Z7187 u16 16) u64 64) u128 128),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3575,Z7543,(R u1 Z42 1)⟩,⟨(R (R Z905 u22 22) u26 26),(R Z4769 u22 22),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨Z1853,(R Z5376 u32 32),Z1853,Z1853⟩,⟨(R u49 Z2523 49),Z6116,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3829,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1137,Z4886,Z1137,Z1137⟩,⟨Z2035,(R Z5481 u22 22),Z2035,Z2035⟩,⟨(R u49 Z2700 49),Z6664,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z380,(R Z4216 u32 32),Z380,Z380⟩,⟨(R u92 Z1335 92),(R Z5014 u32 32),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2176,(R Z5664 u32 32),Z2176,Z2176⟩,⟨Z2870,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2870,Z2870⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4488,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u29 Z1585 29),(R (R Z5246 u26 26) u127 127),(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u109 Z2316 109),Z5793,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R (R Z7289 u64 64) u128 128),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3665,(R (R Z7629 u64 64) u128 128),(R u1 Z91 1)⟩,⟨Z971,Z4795,Z971,Z971⟩,⟨Z1886,(R Z5396 u127 127),Z1886,Z1886⟩,⟨(R u113 Z2557 113),(R Z6247 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z283,Z3868,Z283,Z283⟩,⟨(R u23 Z1157 23),Z4931,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2057,(R Z5503 u22 22),Z2057,Z2057⟩,⟨(R (R Z2759 u22 22) u62 62),(R Z6732 u16 16),(R (R Z2759 u22 22) u62 62),(R (R Z2759 u22 22) u62 62)⟩⟩,⟨⟨Z400,Z4288,Z400,Z400⟩,⟨Z1386,Z5033,Z1386,Z1386⟩,⟨(R u43 Z2219 43),(R Z5686 u127 127),(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R u113 Z2937 113),(R (R Z7030 u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4571 u32 32),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u92 Z1657 92),(R (R Z5276 u32 32) u127 127),(R u92 Z1657 92),(R u92 Z1657 92)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z5820,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3322,(R Z7335 u16 16),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z158,Z3715,(R (R Z7802 u64 64) u128 128),Z158⟩,⟨Z1008,(R Z4831 u26 26),Z1008,Z1008⟩,⟨Z1939,(R (R Z5434 u22 22) u26 26),Z1939,Z1939⟩,⟨(R u113 Z2617 113),Z6332,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u23 Z310 23),(R Z4010 u32 32),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u23 Z1207 23),(R Z4951 u127 127),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z2079,(R (R Z5612 u26 26) u32 32),Z2079,Z2079⟩,⟨Z2789,Z6781,Z2789,Z2789⟩⟩,⟨⟨(R u14 Z477 14),(R Z4341 u22 22),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u92 Z1445 92),(R Z5055 u127 127),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u107 Z2240 107),(R Z5753 u32 32),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u126 Z2991 126),Z7110,(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨Z764,Z4624,Z764,Z764⟩,⟨Z1754,(R Z5302 u127 127),Z1754,Z1754⟩,⟨(R Z2456 u64 64),(R Z5856 u127 127),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3401,(R Z7384 u16 16),Z3401,Z3401⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3491,(R (R Z7485 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R Z827 u78 78),Z4735,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u107 Z1818 107),(R (R Z5351 u26 26) u127 127),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2510 113),(R (R Z6028 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z187,Z3773,Z187,Z187⟩,⟨Z1042,Z4868,Z1042,Z1042⟩,⟨Z1993,(R (R Z5467 u22 22) u32 32),Z1993,Z1993⟩,⟨Z2673,Z6469,Z2673,Z2673⟩⟩,⟨⟨Z357,Z4108,Z357,Z357⟩,⟨Z1253,(R Z4988 u26 26),Z1253,Z1253⟩,⟨Z2099,(R (R Z5637 u26 26) u127 127),Z2099,Z2099⟩,⟨Z2850,(R (R Z6882 u64 64) u128 128),Z2850,Z2850⟩⟩,⟨⟨(R u43 Z531 43),(R Z4450 u26 26),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u92 Z1465 92),(R Z5218 u22 22),(R u92 Z1465 92),(R u92 Z1465 92)⟩,⟨(R u107 Z2276 107),(R Z5776 u32 32),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R Z3076 u28 28),(R (R Z7226 u64 64) u128 128),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3613,Z7558,(R u65 Z63 65)⟩,⟨Z921,Z4778,Z921,Z921⟩,⟨Z1861,(R (R Z5381 u32 32) u127 127),Z1861,Z1861⟩,⟨(R u49 Z2529 49),Z6140,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3843,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1144,Z4891,Z1144,Z1144⟩,⟨Z2044,(R Z5485 u22 22),Z2044,Z2044⟩,⟨(R u113 Z2713 113),(R (R Z6688 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z385,Z4232,Z385,Z385⟩,⟨(R u92 Z1347 92),(R Z5018 u32 32),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨Z2201,(R Z5668 u32 32),Z2201,Z2201⟩,⟨Z2878,Z6963,Z2878,Z2878⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4504,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u23 Z1589 23),Z5251,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u109 Z2321 109),Z5799,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R u126 (R Z3206 u94 94) 126) u128 128),(R Z7301 u16 16),(R (R u126 (R Z3206 u94 94) 126) u128 128),(R (R u126 (R Z3206 u94 94) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3674,Z7662,(R u65 Z115 65)⟩,⟨Z986,(R Z4801 u22 22),Z986,Z986⟩,⟨Z1890,(R Z5402 u127 127),Z1890,Z1890⟩,⟨(R u49 Z2577 49),(R Z6263 u16 16),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z292,Z3882,Z292,Z292⟩,⟨(R u23 Z1161 23),(R Z4936 u127 127),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2061,(R Z5589 u26 26),Z2061,Z2061⟩,⟨(R u126 Z2769 126),Z6758,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z404,Z4302,Z404,Z404⟩,⟨(R u92 Z1391 92),Z5038,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u43 Z2225 43),Z5690,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2960,Z7047,Z2960,Z2960⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R Z4575 u32 32),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1678,Z5282,Z1678,Z1678⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z5827 u127 127),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3337,(R Z7340 u16 16),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z164,Z3722,(R (R Z7816 u64 64) u128 128),Z164⟩,⟨Z1019,(R Z4835 u26 26),Z1019,Z1019⟩,⟨Z1956,(R (R Z5438 u22 22) u26 26),Z1956,Z1956⟩,⟨Z2640,Z6356,Z2640,Z2640⟩⟩,⟨⟨Z328,Z4028,Z328,Z328⟩,⟨(R (R Z1227 u22 22) u32 32),(R Z4957 u22 22),(R (R Z1227 u22 22) u32 32),(R (R Z1227 u22 22) u32 32)⟩,⟨Z2083,(R Z5617 u26 26),Z2083,Z2083⟩,⟨(R u23 Z2797 23),Z6801,(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨Z499,(R Z4352 u22 22),Z499,Z499⟩,⟨(R u92 Z1449 92),(R Z5198 u32 32),(R u92 Z1449 92),(R u92 Z1449 92)⟩,⟨(R u43 Z2244 43),(R Z5757 u32 32),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u43 Z3002 43),Z7145,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z774,(R Z4645 u127 127),Z774,Z774⟩,⟨Z1770,(R Z5311 u127 127),Z1770,Z1770⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z5865 u127 127),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3434,(R (R (R Z7391 u16 16) u64 64) u128 128),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3512,(R (R Z7500 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4741 u32 32),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1830 107),Z5356,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2514 113),Z6056,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z191,Z3803,Z191,Z191⟩,⟨(R (R Z1094 u87 87) u93 93),Z4873,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z2008,(R (R (R Z5472 u22 22) u32 32) u127 127),Z2008,Z2008⟩,⟨Z2677,Z6610,Z2677,Z2677⟩⟩,⟨⟨Z366,(R Z4196 u22 22),Z366,Z366⟩,⟨(R Z1278 u26 26),Z4994,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z5642 u26 26) u127 127),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2859,Z6906,Z2859,Z2859⟩⟩,⟨⟨(R u107 Z548 107),(R Z4460 u26 26),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u30 (R u29 Z1471 29) 30),(R (R Z5237 u26 26) u32 32),(R u30 (R u29 Z1471 29) 30),(R u30 (R u29 Z1471 29) 30)⟩,⟨(R u45 Z2300 45),(R (R Z5782 u32 32) u127 127),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u92 Z3094 92),Z7266,(R u92 Z3094 92),(R u92 Z3094 92)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3639,(R (R Z7587 u64 64) u128 128),(R u65 Z67 65)⟩,⟨Z931,(R Z4784 u22 22),Z931,Z931⟩,⟨Z1875,Z5385,Z1875,Z1875⟩,⟨(R u113 Z2549 113),(R (R Z6168 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z247,Z3858,Z247,Z247⟩,⟨(R u23 Z1149 23),(R Z4897 u127 127),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2049,(R Z5491 u22 22),Z2049,Z2049⟩,⟨(R u113 Z2720 113),(R (R Z6708 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z391,(R Z4252 u127 127),Z391,Z391⟩,⟨(R Z1358 u94 94),Z5023,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2205,Z5675,Z2205,Z2205⟩,⟨(R Z2890 u128 128),(R (R Z6981 u64 64) u128 128),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u92 Z603 92),(R Z4558 u32 32),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1604,(R Z5257 u127 127),Z1604,Z1604⟩,⟨(R u109 Z2325 109),Z5807,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z7314 u16 16),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3683,Z7673,(R u65 Z127 65)⟩,⟨Z992,(R Z4808 u22 22),Z992,Z992⟩,⟨(R u45 Z1904 45),Z5408,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2602 113),(R Z6284 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3886,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u23 Z1165 23),(R Z4942 u32 32),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2065,(R Z5593 u26 26),Z2065,Z2065⟩,⟨(R u126 Z2774 126),(R Z6766 u16 16),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4318 u22 22) u26 26),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u92 Z1395 92),Z5043,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u107 Z2230 107),Z5695,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 Z2978 126),(R Z7060 u16 16),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z4586 u32 32) u127 127),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5291 u127 127),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5839,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3357,(R Z7371 u16 16),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z173,Z3739,(R (R Z7831 u64 64) u128 128),Z173⟩,⟨(R u92 Z1024 92),Z4844,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1965,(R (R Z5444 u22 22) u32 32),Z1965,Z1965⟩,⟨Z2648,Z6392,Z2648,Z2648⟩⟩,⟨⟨Z335,Z4056,Z335,Z335⟩,⟨Z1241,(R Z4961 u22 22),Z1241,Z1241⟩,⟨Z2087,(R Z5621 u26 26),Z2087,Z2087⟩,⟨Z2816,Z6824,Z2816,Z2816⟩⟩,⟨⟨(R Z506 u78 78),(R Z4421 u26 26),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u92 Z1453 92),Z5203,(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨(R u43 Z2248 43),(R Z5762 u32 32),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u43 Z3016 43),Z7160,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z809,Z4656,Z809,Z809⟩,⟨Z1775,(R Z5318 u22 22),Z1775,Z1775⟩,⟨Z2483,Z5960,Z2483,Z2483⟩,⟨Z3451,Z7405,Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3460,Z7428,(R u65 Z20 65)⟩,⟨Z820,(R Z4692 u127 127),Z820,Z820⟩,⟨Z1781,(R Z5340 u26 26),Z1781,Z1781⟩,⟨(R u49 Z2499 49),Z5997,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z179,Z3760,(R (R Z7845 u64 64) u128 128),Z179⟩,⟨(R u92 Z1030 92),(R Z4860 u32 32),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1981,(R Z5449 u22 22),Z1981,Z1981⟩,⟨Z2662,Z6440,Z2662,Z2662⟩⟩,⟨⟨(R Z349 u87 87),(R Z4082 u32 32),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1246,(R (R Z4981 u26 26) u32 32),Z1246,Z1246⟩,⟨Z2092,(R Z5628 u26 26),Z2092,Z2092⟩,⟨(R (R Z2837 u87 87) u127 127),(R (R Z6862 u64 64) u128 128),(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨Z512,(R (R Z4432 u26 26) u32 32),Z512,Z512⟩,⟨(R u92 Z1458 92),(R Z5210 u22 22),(R u92 Z1458 92),(R u92 Z1458 92)⟩,⟨(R u107 Z2269 107),(R Z5768 u32 32),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u107 Z3041 107),(R Z7175 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3560,Z7509,(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4748,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1843,(R Z5373 u32 32),Z1843,Z1843⟩,⟨(R u113 Z2519 113),(R (R Z6100 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3823,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1131,(R Z4882 u127 127),Z1131,Z1131⟩,⟨Z2022,(R Z5477 u22 22),Z2022,Z2022⟩,⟨(R u49 Z2687 49),Z6640,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4213 u32 32),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1302 u93 93),(R Z5001 u127 127),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5649 u26 26) u127 127),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2866 u64 64),(R Z6925 u16 16),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4474 u32 32),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1572,(R Z5242 u26 26),Z1572,Z1572⟩,⟨(R u109 Z2313 109),Z5790,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 Z3119 45),Z7278,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨Z87,Z3653,(R (R Z7622 u64 64) u128 128),Z87⟩,⟨(R u23 Z941 23),Z4792,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1882,Z5392,Z1882,Z1882⟩,⟨(R u113 Z2554 113),(R Z6240 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3863,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u23 Z1154 23),(R Z4922 u22 22),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2054,(R Z5499 u22 22),Z2054,Z2054⟩,⟨(R (R Z2756 u22 22) u62 62),Z6725,(R (R Z2756 u22 22) u62 62),(R (R Z2756 u22 22) u62 62)⟩⟩,⟨⟨Z397,Z4280,Z397,Z397⟩,⟨(R Z1383 u28 28),Z5030,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u43 Z2214 43),Z5682,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u113 Z2924 113),(R (R Z7021 u64 64) u128 128),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u92 Z611 92),(R Z4568 u32 32),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R (R Z1623 u87 87) u127 127),(R Z5272 u32 32),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u45 Z2331 45),Z5817,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3237,(R Z7326 u16 16),Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z146,Z3708,(R (R Z7681 u64 64) u128 128),Z146⟩,⟨Z1001,(R (R Z4828 u26 26) u32 32),Z1001,Z1001⟩,⟨(R u109 Z1925 109),(R Z5416 u127 127),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2613 113),Z6296,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z307,(R Z3998 u26 26),Z307,Z307⟩,⟨(R u23 Z1172 23),Z4947,(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨Z2076,(R (R Z5609 u26 26) u32 32),Z2076,Z2076⟩,⟨(R u126 Z2780 126),(R Z6774 u16 16),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R u14 Z460 14),(R (R Z4332 u22 22) u32 32),(R u14 Z460 14),(R u14 Z460 14)⟩,⟨(R u92 Z1442 92),(R Z5050 u127 127),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u107 Z2237 107),Z5702,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2988,Z7092,Z2988,Z2988⟩⟩,⟨⟨Z755,Z4604,Z755,Z755⟩,⟨Z1743,Z5298,Z1743,Z1743⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5851 u127 127),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3395,(R Z7378 u16 16),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3465,(R (R Z7478 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R Z824 u78 78),(R Z4720 u127 127),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u43 Z1792 43),(R Z5347 u26 26),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2507 113),Z6016,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z184,Z3764,Z184,Z184⟩,⟨Z1034,(R Z4864 u32 32),Z1034,Z1034⟩,⟨Z1990,(R (R Z5464 u22 22) u32 32),Z1990,Z1990⟩,⟨Z2670,Z6461,Z2670,Z2670⟩⟩,⟨⟨Z353,Z4096,Z353,Z353⟩,⟨(R Z1250 u87 87),(R Z4985 u26 26),(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨Z2096,(R Z5633 u26 26),Z2096,Z2096⟩,⟨Z2841,(R (R Z6873 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R u43 Z522 43),(R Z4444 u26 26),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u92 Z1462 92),(R Z5215 u22 22),(R u92 Z1462 92),(R u92 Z1462 92)⟩,⟨(R u107 Z2273 107),(R (R Z5773 u32 32) u127 127),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3073 u64 64),Z7203,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3578,(R (R Z7545 u64 64) u128 128),(R u1 Z43 1)⟩,⟨(R Z906 u22 22),(R Z4771 u26 26),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1856,(R Z5377 u32 32),Z1856,Z1856⟩,⟨(R u49 Z2524 49),Z6120,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3830,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1140,(R Z4888 u127 127),Z1140,Z1140⟩,⟨Z2038,(R Z5482 u22 22),Z2038,Z2038⟩,⟨Z2705,(R (R Z6672 u64 64) u128 128),Z2705,Z2705⟩⟩,⟨⟨Z381,Z4220,Z381,Z381⟩,⟨(R u92 Z1336 92),(R Z5015 u32 32),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2177,(R Z5665 u32 32),Z2177,Z2177⟩,⟨Z2872,Z6951,Z2872,Z2872⟩⟩,⟨⟨(R Z587 u16 16),Z4496,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u29 (R u23 Z1586 23) 29),(R Z5248 u32 32),(R u29 (R u23 Z1586 23) 29),(R u29 (R u23 Z1586 23) 29)⟩,⟨(R u109 Z2317 109),Z5796,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u126 Z3189 126),(R (R Z7291 u64 64) u128 128),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3670,(R (R Z7631 u64 64) u128 128),(R u1 Z92 1)⟩,⟨(R Z983 u87 87),Z4796,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1887,Z5398,Z1887,Z1887⟩,⟨(R u113 Z2558 113),(R Z6248 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z285,Z3875,Z285,Z285⟩,⟨(R u23 Z1158 23),Z4932,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2058,(R (R Z5505 u22 22) u127 127),Z2058,Z2058⟩,⟨(R (R Z2760 u22 22) u62 62),Z6740,(R (R Z2760 u22 22) u62 62),(R (R Z2760 u22 22) u62 62)⟩⟩,⟨⟨Z401,Z4292,Z401,Z401⟩,⟨(R u92 Z1387 92),(R Z5035 u127 127),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u43 Z2222 43),Z5687,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2942,(R (R Z7033 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R Z4572 u32 32),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1659,Z5279,Z1659,Z1659⟩,⟨(R u45 (R u14 Z2338 14) 45),Z5823,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3325,(R Z7337 u16 16),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z159,Z3716,Z7805,Z159⟩,⟨(R Z1014 u28 28),(R Z4832 u26 26),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1943,(R (R Z5435 u22 22) u26 26),Z1943,Z1943⟩,⟨Z2626,Z6340,Z2626,Z2626⟩⟩,⟨⟨(R u23 Z314 23),(R Z4012 u32 32),(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R u23 Z1208 23),(R (R Z4953 u22 22) u26 26),(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨Z2080,(R (R Z5613 u26 26) u32 32),Z2080,Z2080⟩,⟨Z2792,Z6788,Z2792,Z2792⟩⟩,⟨⟨Z488,(R Z4349 u22 22),Z488,Z488⟩,⟨(R u92 Z1446 92),(R Z5193 u22 22),(R u92 Z1446 92),(R u92 Z1446 92)⟩,⟨(R u107 Z2241 107),(R Z5754 u32 32),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2992,Z7115,Z2992,Z2992⟩⟩,⟨⟨Z767,Z4626,Z767,Z767⟩,⟨Z1755,(R Z5306 u127 127),Z1755,Z1755⟩,⟨(R Z2457 u16 16),Z5857,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3403,(R Z7385 u16 16),Z3403,Z3403⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3495,(R (R Z7487 u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z828,(R Z4736 u22 22),Z828,Z828⟩,⟨(R u107 Z1819 107),(R Z5353 u32 32),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2511 113),Z6032,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z188,Z3774,Z188,Z188⟩,⟨(R u29 (R u23 Z1057 23) 29),Z4870,(R u29 (R u23 Z1057 23) 29),(R u29 (R u23 Z1057 23) 29)⟩,⟨Z1994,(R (R Z5468 u22 22) u32 32),Z1994,Z1994⟩,⟨Z2674,Z6476,Z2674,Z2674⟩⟩,⟨⟨Z359,Z4112,Z359,Z359⟩,⟨Z1254,(R (R Z4990 u26 26) u127 127),Z1254,Z1254⟩,⟨Z2100,(R Z5638 u26 26),Z2100,Z2100⟩,⟨Z2852,(R Z6885 u16 16),Z2852,Z2852⟩⟩,⟨⟨(R u107 Z542 107),(R Z4451 u26 26),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u30 (R u29 Z1467 29) 30),(R Z5219 u22 22),(R u30 (R u29 Z1467 29) 30),(R u30 (R u29 Z1467 29) 30)⟩,⟨(R u107 Z2277 107),(R (R Z5778 u32 32) u127 127),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R (R Z3077 u28 28) u64 64),Z7230,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3620,(R (R Z7563 u64 64) u128 128),(R u65 Z64 65)⟩,⟨Z922,Z4780,Z922,Z922⟩,⟨Z1862,Z5382,Z1862,Z1862⟩,⟨(R u49 Z2530 49),Z6148,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3847,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1145 u94 94),(R Z4893 u127 127),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2046,(R (R Z5487 u22 22) u127 127),Z2046,Z2046⟩,⟨(R u113 Z2714 113),Z6692,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z388,Z4236,Z388,Z388⟩,⟨(R u92 Z1348 92),(R (R Z5020 u32 32) u127 127),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2202,(R Z5669 u32 32),Z2202,Z2202⟩,⟨(R Z2887 u128 128),Z6974,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4512 u127 127),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u23 Z1590 23),Z5252,(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u109 Z2322 109),Z5803,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R u126 (R Z3207 u94 94) 126) u128 128),(R (R (R Z7306 u16 16) u64 64) u128 128),(R (R u126 (R Z3207 u94 94) 126) u128 128),(R (R u126 (R Z3207 u94 94) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3675,Z7663,(R u65 Z117 65)⟩,⟨(R Z988 u87 87),(R (R Z4803 u22 22) u32 32),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u45 Z1892 45),Z5403,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2578 49),(R Z6264 u16 16),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3883,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u23 Z1162 23),(R Z4937 u22 22),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2062,(R Z5590 u26 26),Z2062,Z2062⟩,⟨(R u126 Z2771 126),Z6759,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z405,Z4304,Z405,Z405⟩,⟨(R u92 Z1392 92),Z5039,(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u107 Z2227 107),(R Z5692 u127 127),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R Z2968 u26 26) u62 62),(R Z7054 u16 16),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨Z724,(R Z4576 u32 32),Z724,Z724⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5286,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 Z2360 109),Z5828,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3339,(R (R (R Z7342 u16 16) u64 64) u128 128),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z166,Z3733,(R (R Z7822 u64 64) u128 128),Z166⟩,⟨(R u92 Z1020 92),(R (R Z4837 u26 26) u127 127),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1959,(R (R Z5439 u22 22) u26 26),Z1959,Z1959⟩,⟨Z2645,Z6360,Z2645,Z2645⟩⟩,⟨⟨Z330,Z4032,Z330,Z330⟩,⟨Z1238,(R Z4958 u22 22),Z1238,Z1238⟩,⟨Z2084,(R Z5618 u26 26),Z2084,Z2084⟩,⟨Z2801,Z6803,Z2801,Z2801⟩⟩,⟨⟨Z500,(R Z4357 u22 22),Z500,Z500⟩,⟨(R u92 Z1450 92),Z5199,(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨(R u43 Z2245 43),(R Z5758 u32 32),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u43 Z3005 43),Z7146,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z775,(R Z4648 u127 127),Z775,Z775⟩,⟨Z1771,(R (R Z5314 u22 22) u26 26),Z1771,Z1771⟩,⟨Z2476,(R Z5867 u127 127),Z2476,Z2476⟩,⟨Z3436,(R (R (R Z7394 u16 16) u64 64) u128 128),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3540,Z7501,(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4743,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1833,Z5358,Z1833,Z1833⟩,⟨(R u113 Z2515 113),Z6073,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z192,Z3810,Z192,Z192⟩,⟨Z1124,(R Z4875 u127 127),Z1124,Z1124⟩,⟨Z2017,(R Z5473 u22 22),Z2017,Z2017⟩,⟨Z2678,Z6612,Z2678,Z2678⟩⟩,⟨⟨Z369,(R Z4201 u26 26),Z369,Z369⟩,⟨Z1283,Z4996,Z1283,Z1283⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5643 u26 26),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z2861 u64 64),Z6911,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4465 u26 26) u127 127),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u30 (R u29 Z1473 29) 30),(R Z5238 u26 26),(R u30 (R u29 Z1473 29) 30),(R u30 (R u29 Z1473 29) 30)⟩,⟨(R u45 Z2306 45),(R Z5783 u32 32),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u92 Z3098 92),Z7269,(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3641,Z7606,(R u65 Z68 65)⟩,⟨Z932,(R Z4786 u26 26),Z932,Z932⟩,⟨Z1876,Z5386,Z1876,Z1876⟩,⟨(R u113 Z2550 113),Z6184,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u14 Z249 14),Z3859,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u23 Z1150 23),Z4898,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2050,(R Z5494 u22 22),Z2050,Z2050⟩,⟨(R u113 Z2725 113),Z6713,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z392,(R Z4262 u26 26),Z392,Z392⟩,⟨Z1360,Z5024,Z1360,Z1360⟩,⟨Z2206,Z5676,Z2206,Z2206⟩,⟨(R Z2891 u128 128),Z7010,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u92 Z605 92),(R Z4560 u32 32),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R (R Z1619 u87 87) u93 93),(R Z5268 u32 32),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u109 Z2326 109),Z5808,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3232 u64 64),(R Z7317 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3684,Z7674,(R u65 Z128 65)⟩,⟨Z993,(R Z4809 u22 22),Z993,Z993⟩,⟨(R u45 Z1905 45),Z5409,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2603 113),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z299 u78 78),(R Z3934 u32 32),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u23 Z1166 23),Z4943,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2066,(R Z5594 u26 26),Z2066,Z2066⟩,⟨(R u126 Z2775 126),(R Z6767 u16 16),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4320 u22 22) u26 26),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1397,Z5044,Z1397,Z1397⟩,⟨(R u107 Z2232 107),(R Z5697 u127 127),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z2979 126),(R Z7062 u16 16),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4588 u32 32) u127 127),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5292,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5840,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3375,(R Z7372 u16 16),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z174,Z3741,Z7834,Z174⟩,⟨Z1025,Z4845,Z1025,Z1025⟩,⟨Z1967,(R Z5445 u22 22),Z1967,Z1967⟩,⟨Z2651,(R (R Z6400 u64 64) u128 128),Z2651,Z2651⟩⟩,⟨⟨Z341,Z4060,Z341,Z341⟩,⟨Z1242,(R Z4962 u22 22),Z1242,Z1242⟩,⟨Z2088,(R Z5622 u26 26),Z2088,Z2088⟩,⟨Z2819,(R (R Z6828 u64 64) u128 128),Z2819,Z2819⟩⟩,⟨⟨(R Z507 u78 78),(R Z4422 u26 26),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u92 Z1454 92),Z5204,(R u92 Z1454 92),(R u92 Z1454 92)⟩,⟨(R u43 Z2249 43),(R Z5763 u32 32),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u43 Z3018 43),Z7164,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z810,Z4664,Z810,Z810⟩,⟨Z1777,(R Z5321 u22 22),Z1777,Z1777⟩,⟨(R Z2484 u128 128),Z5972,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3452,Z7406,Z3452,Z3452⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37025 ok37025)
