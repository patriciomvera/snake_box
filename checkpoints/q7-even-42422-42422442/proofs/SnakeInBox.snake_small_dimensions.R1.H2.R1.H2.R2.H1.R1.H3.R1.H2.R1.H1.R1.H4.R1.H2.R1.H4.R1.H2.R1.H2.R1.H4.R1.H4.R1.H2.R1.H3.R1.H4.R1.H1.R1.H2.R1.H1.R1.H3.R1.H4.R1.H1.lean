import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s36999 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162383) (lf 57349) (lf 57349)) (node (lf 8560118005452542083208) (lf 139648178307096) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 117111478853765) (lf 1144046258291195948) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852597349) (lf 8707691946493453205524) (lf 7852597349) (lf 7852597349))) (node (node (lf 110511187370119) (lf 3408201) (lf 110511187370119) (lf 110511187370119)) (node (lf 16040468655) (lf 116560715481146) (lf 16040468655) (lf 16040468655)) (node (lf 44535388921925) (lf 8265060184905422045248) (lf 44535388921925) (lf 44535388921925)) (node (lf 16846282987) (lf 9445525690541763067942) (lf 16846282987) (lf 16846282987))) (node (node (lf 954846693886673028) (lf 3187075) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 7852236821) (lf 9371720692151699734552) (lf 7852236821) (lf 7852236821)) (node (lf 48933972254741) (lf 1044951123436044330) (lf 48933972254741) (lf 48933972254741)) (node (lf 9445818464107210014896) (lf 9445795912016963928112) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 125905692598437) (lf 89620801847326) (lf 125905692598437) (lf 125905692598437)) (node (lf 1126002723126591642) (lf 7527109338470707314718) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1810635) (lf 9445561702846107680776) (lf 1810635) (lf 1810635)) (lf 8523833403))) (node (node (node (lf 1597579) (lf 3195173) (lf 1597579) (lf 1597579)) (node (lf 8633913991695816810658) (lf 95668786282536) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 8486430125394151096454) (lf 1080980470479093806) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443547845) (lf 9445480653445977653284) (lf 16443547845) (lf 16443547845))) (node (node (lf 1171595) (lf 3391829) (lf 1171595) (lf 1171595)) (node (lf 35737416605737) (lf 123158724870216) (lf 35737416605737) (lf 35737416605737)) (node (lf 15906480325) (lf 1144024264971583560) (lf 15906480325) (lf 15906480325)) (node (lf 8855504637150434525356) (lf 6789194546121779052586) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 3825410069) (lf 10201096216) (lf 3825410069) (lf 3825410069)) (node (lf 12416639143) (lf 7527109335172172431384) (lf 12416639143) (lf 12416639143)) (node (lf 974937) (lf 122608700391484) (lf 974937) (lf 974937)) (node (lf 7852679253) (lf 1044936275599523896) (lf 7852679253) (lf 7852679253))) (node (node (lf 8486322024707362447522) (lf 878307492936286266) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12953510047) (lf 954849990474891294) (lf 12953510047) (lf 12953510047)) (node (lf 794717) (lf 6272631653468280750094) (lf 794717) (lf 794717)) (lf 14020074998952721350716))) (node (node (node (lf 1351813) (lf 3178801) (lf 1351813) (lf 1351813)) (node (lf 97318390292645) (lf 109962706092076) (lf 97318390292645) (lf 97318390292645)) (node (lf 128106595147973) (lf 8265042165009354391606) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911015) (lf 9445525689442251440164) (lf 16040911015) (lf 16040911015))) (node (node (lf 43432789794823) (lf 3440993) (lf 43432789794823) (lf 43432789794823)) (node (lf 864788446912544936) (lf 16107864148) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 8191291231262545068174) (lf 116007604027400) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507192058063) (lf 936842186350624810) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 972878684850651272) (lf 13691805772) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 66524816023607) (lf 1080976070956122136) (lf 66524816023607) (lf 66524816023607)) (node (lf 2023623) (lf 1153037516237963332) (lf 2023623) (lf 2023623)) (node (lf 8121147495) (lf 1098986069003108412) (lf 8121147495) (lf 8121147495))) (node (node (lf 26940786647049) (lf 107215269593152) (lf 26940786647049) (lf 26940786647049)) (node (lf 1144019870952112302) (lf 8264979106917989695528) (lf 1144019870952112302) (lf 1144019870952112302)) (node (lf 2089183) (lf 9445561706144642564110) (lf 2089183) (lf 2089183)) (lf 2105473))) (node (node (node (lf 11208302727) (lf 3391803) (lf 11208302727) (lf 11208302727)) (node (lf 61026184060967) (lf 16107552814) (lf 61026184060967) (lf 61026184060967)) (node (lf 7969930299079227113608) (lf 9371810782835944980538) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1080992019110461640) (lf 1153011673150750756) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 927837191354310790) (lf 3309933) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 3825623061) (lf 711652312061558808) (lf 3825623061) (lf 3825623061)) (node (lf 123709085556937) (lf 116009483075620) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192074449) (lf 828759092486406192) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 999886538786652302) (lf 17047249022) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 105565532897448) (lf 8264898036627138740254) (lf 105565532897448) (lf 105565532897448)) (node (lf 14564368537) (lf 9445471630853560107016) (lf 14564368537) (lf 14564368537)) (node (lf 70926621122665) (lf 1153055653616320572) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 101716168335497) (lf 1144037463741677664) (lf 101716168335497) (lf 101716168335497)) (node (lf 141300197695665) (lf 7822203208151649861676) (lf 141300197695665) (lf 141300197695665)) (node (lf 1925349) (lf 9445471637450629873684) (lf 1925349) (lf 1925349)) (lf 141304291786944)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326223) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 32438747504683) (lf 100066161770526) (lf 32438747504683) (lf 32438747504683)) (node (lf 7822338331541218279556) (lf 9371765740242601426990) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693637) (lf 1062930883168141332) (lf 7315693637) (lf 7315693637))) (node (node (lf 110512261111941) (lf 3375437) (lf 110512261111941) (lf 110512261111941)) (node (lf 131403384971431) (lf 139650460008506) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344827939109294114947140) (lf 1080987068756918336) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15772246187) (lf 882796790993616934) (lf 15772246187) (lf 15772246187))) (node (node (lf 10268893331) (lf 3416479) (lf 10268893331) (lf 10268893331)) (node (lf 11363716799950965997588) (lf 783709906099617816) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 102762974726248130400632852) (lf 116010288382000) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9445818463007429755056) (lf 8707691962986127622194) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1026913085091496068) (lf 131954482970668) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 4094124077) (lf 7379562407478526738462) (lf 4094124077) (lf 4094124077)) (node (lf 2056415) (lf 1062924286098374664) (lf 2056415) (lf 2056415)) (lf 16846315707))) (node (node (node (lf 1089541) (lf 3162407) (lf 1089541) (lf 1089541)) (node (lf 1417261) (lf 109962437656616) (lf 1417261) (lf 1417261)) (node (lf 57729796874311) (lf 1008901982096457774) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892455) (lf 7674611236765148987428) (lf 1892455) (lf 1892455))) (node (node (lf 11476787339) (lf 3539285) (lf 11476787339) (lf 11476787339)) (node (lf 1369129474381430828) (lf 113263388508236) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 61028331806735) (lf 131955086524492) (lf 61028331806735) (lf 61028331806735)) (node (lf 1957999) (lf 8707655929791062081578) (lf 1957999) (lf 1957999))) (node (node (lf 84122774184073) (lf 13087522846) (lf 84122774184073) (lf 84122774184073)) (node (lf 12282388647) (lf 1080966175351324696) (lf 12282388647) (lf 12282388647)) (node (lf 103367511432038938879508502) (lf 129749620514876) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8121131093) (lf 1153022668267028536) (lf 8121131093) (lf 8121131093))) (node (node (lf 1384489) (lf 1008913531397734458) (lf 1384489) (lf 1384489)) (node (lf 17114341535) (lf 9371954882630858309662) (lf 17114341535) (lf 17114341535)) (node (lf 15101305045) (lf 747675607495917582) (lf 15101305045) (lf 15101305045)) (lf 115457138711704186634747998))) (node (node (node (lf 13221798021) (lf 3326257) (lf 13221798021) (lf 13221798021)) (node (lf 130303739125925) (lf 123156845821996) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595147913) (lf 8265069186607118663734) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908841) (lf 9445534696641506197540) (lf 1908841) (lf 1908841))) (node (node (lf 9961593105864873598986) (lf 3195235) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1080969475564863656) (lf 15033368672) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1712209) (lf 116008006680590) (lf 1712209) (lf 1712209)) (node (lf 140203773452495) (lf 1098971775351881770) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1269899) (lf 15033172003) (lf 1269899) (lf 1269899)) (node (lf 4362543145) (lf 8265096191712208519192) (lf 4362543145) (lf 4362543145)) (node (lf 1777753) (lf 1153055653616320595) (lf 1777753) (lf 1777753)) (node (lf 8523800631) (lf 1071971067906097212) (lf 8523800631) (lf 8523800631))) (node (node (lf 57727112224777) (lf 1008916280780783688) (lf 57727112224777) (lf 57727112224777)) (node (lf 1144016572148727966) (lf 1080969474959999016) (lf 1144016572148727966) (lf 1144016572148727966)) (node (lf 106390194929471084095537232) (lf 1062927584633257998) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 70927023808609))) (node (node (node (lf 13355835527) (lf 3350935) (lf 13355835527) (lf 13355835527)) (node (lf 61026049810447) (lf 105565330604086) (lf 61026049810447) (lf 61026049810447)) (node (lf 8560262142083443753096) (lf 1080976073237823546) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1080992019110232232) (lf 8781695104366632828964) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 12013707411) (lf 3244399) (lf 12013707411) (lf 12013707411)) (node (lf 7852236851) (lf 7822176175558769311768) (lf 7852236851) (lf 7852236851)) (node (lf 1008921229322191048) (lf 1098994318561935396) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 132507191877809) (lf 882802288551755824) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 6510092313) (lf 878304192119652376) (lf 6510092313) (lf 6510092313)) (node (lf 105565532782744) (lf 8264916051025648255006) (lf 105565532782744) (lf 105565532782744)) (node (lf 1008925627771322520) (lf 8781397851398063046664) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 70926620893241) (lf 9445831958406169002064) (lf 70926620893241) (lf 70926620893241))) (node (node (lf 97318121808009) (lf 94568200896536) (lf 97318121808009) (lf 97318121808009)) (node (lf 614467) (lf 1080963977670213676) (lf 614467) (lf 614467)) (node (lf 1925351) (lf 765693304540315668) (lf 1925351) (lf 1925351)) (lf 3162371)))) (node (node (node (node (lf 1335429) (lf 3522841) (lf 1335429) (lf 1335429)) (node (lf 90068884532266470469812234) (lf 112160789856286) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1630279) (lf 7600923345159537033262) (lf 1630279) (lf 1630279)) (node (lf 6778560549) (lf 9445669795834234535956) (lf 6778560549) (lf 6778560549))) (node (node (lf 900812293645844612) (lf 3359055) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11745419407) (lf 116561118134336) (lf 11745419407) (lf 11745419407)) (node (lf 14027432139) (lf 1144046259633373248) (lf 14027432139) (lf 14027432139)) (node (lf 13429720636300764741676) (lf 1071947978161750054) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10671546515) (lf 3359103) (lf 10671546515) (lf 10671546515)) (node (lf 65424767508519) (lf 7527091320773662916632) (lf 65424767508519) (lf 65424767508519)) (node (lf 134705007206597) (lf 1098994319367241776) (lf 134705007206597) (lf 134705007206597)) (node (lf 16846332147) (lf 1098976173398392882) (lf 16846332147) (lf 16846332147))) (node (node (lf 88858040197222780681601030) (lf 878304194132918326) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 532541) (lf 1080973872335487006) (lf 532541) (lf 532541)) (node (lf 1728667) (lf 9445615746041636225032) (lf 1728667) (lf 1728667)) (lf 8658002029))) (node (node (node (lf 2483200005) (lf 3326247) (lf 2483200005) (lf 2483200005)) (node (lf 33538124898341) (lf 123156577386536) (lf 33538124898341) (lf 33538124898341)) (node (lf 57730333745221) (lf 1144009971320422446) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047274535) (lf 9002776810074652622884) (lf 7047274535) (lf 7047274535))) (node (node (lf 1417355) (lf 3490135) (lf 1417355) (lf 1417355)) (node (lf 132503030849709) (lf 13691191372) (lf 132503030849709) (lf 132503030849709)) (node (lf 100949364644900102929432590) (lf 131955623395412) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13503584176538450182190) (lf 6789203553321033809962) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 119307280490633) (lf 13087719478) (lf 119307280490633) (lf 119307280490633)) (node (lf 9076626847213796245654) (lf 7527136356769936703512) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2023641) (lf 130856044576828) (lf 2023641) (lf 2023641)) (node (lf 16443654372) (lf 9445777902016500924472) (lf 16443654372) (lf 16443654372))) (node (node (lf 57727112241189) (lf 900827140743299136) (lf 57727112241189) (lf 57727112241189)) (node (lf 12550791327) (lf 7527055300772736909352) (lf 12550791327) (lf 12550791327)) (node (lf 1810645) (lf 8707628892800135020558) (lf 1810645) (lf 1810645)) (lf 14093884496544902529118))) (node (node (node (lf 2617319431) (lf 3506485) (lf 2617319431) (lf 2617319431)) (node (lf 15906250925) (lf 100067235512366) (lf 15906250925) (lf 15906250925)) (node (lf 128107668906181) (lf 9371900852629469298742) (lf 128107668906181) (lf 128107668906181)) (node (lf 108807751456828358694338600) (lf 9002839860469435924516) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 96217938911367) (lf 3178857) (lf 96217938911367) (lf 96217938911367)) (node (lf 133603213631667) (lf 17046683768) (lf 133603213631667) (lf 133603213631667)) (node (lf 53331750395977) (lf 1062965520469164052) (lf 53331750395977) (lf 53331750395977)) (node (lf 9372026984762365821102) (lf 9445777894319919530026) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 12550660251) (lf 1966243) (lf 12550660251) (lf 12550660251)) (node (lf 8120639513) (lf 1008889887468552216) (lf 8120639513) (lf 8120639513)) (node (lf 5973385241) (lf 639585917903945736) (lf 5973385241) (lf 5973385241)) (node (lf 17114783975) (lf 1071984262045827132) (lf 17114783975) (lf 17114783975))) (node (node (lf 57728185999369) (lf 112163273244748) (lf 57728185999369) (lf 57728185999369)) (node (lf 4362575921) (lf 8265060171711282511912) (lf 4362575921) (lf 4362575921)) (node (lf 1153045214564942040) (lf 9002893891570336563214) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 8658034753))) (node (node (node (lf 1122313) (lf 3547567) (lf 1122313) (lf 1122313)) (node (lf 97318524510375) (lf 123157516910646) (lf 97318524510375) (lf 97318524510375)) (node (lf 99740291179273090748661770) (lf 1080987068354265146) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742795) (lf 9003074047650059616292) (lf 7315742795) (lf 7315742795))) (node (node (lf 5704458261) (lf 3391859) (lf 5704458261) (lf 5704458261)) (node (lf 4094107685) (lf 6715389545532692463640) (lf 4094107685) (lf 4094107685)) (node (lf 1080987069898653896) (lf 122606687060006) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 141303419347153) (lf 1071953475719888944) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 319523) (lf 83570937323544) (lf 319523) (lf 319523)) (node (lf 11585104750433446281242) (lf 7822203200455068467230) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 761883) (lf 792708305234821128) (lf 761883) (lf 761883)) (node (lf 113643491687329514818043960) (lf 9445831973799331790956) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 128104447385737) (lf 105563317338136) (lf 128104447385737) (lf 128104447385737)) (node (lf 1613893) (lf 1080966176693501996) (lf 1613893) (lf 1613893)) (node (lf 1990891) (lf 792714902304587796) (lf 1990891) (lf 1990891)) (lf 3293443)))) (node (node (node (node (lf 1335431) (lf 3522847) (lf 1335431) (lf 1335431)) (node (lf 129205167038635) (lf 16107421726) (lf 129205167038635) (lf 129205167038635)) (node (lf 15503794375) (lf 864786794020339758) (lf 15503794375) (lf 15503794375)) (node (lf 15638241445) (lf 6494001601647080685604) (lf 15638241445) (lf 15638241445))) (node (node (lf 2885804043) (lf 3539279) (lf 2885804043) (lf 2885804043)) (node (lf 8781442908838841073806) (lf 139650862661696) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027432133) (lf 918844283200045128) (lf 14027432133) (lf 14027432133)) (node (lf 132507057823917) (lf 8781713119864653971494) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12282159239) (lf 3473791) (lf 12282159239) (lf 12282159239)) (node (lf 11437512781245968695318) (lf 1080963976328036376) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 9003002018649834406036) (lf 116010825252920) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007157) (lf 9003074055346641010738) (lf 2007157) (lf 2007157))) (node (node (lf 88859811120685952352403462) (lf 1008906383028650038) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12953542831) (lf 918821193455861790) (lf 12953542831) (lf 12953542831)) (node (lf 9224371956932425629850) (lf 9003074032256896827400) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 14020102023849557459036))) (node (node (node (lf 10000343173) (lf 3309867) (lf 10000343173) (lf 10000343173)) (node (lf 59926672416805) (lf 95669054717996) (lf 59926672416805) (lf 59926672416805)) (node (lf 99135164195684672269221896) (lf 9371783759039157452854) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040927463) (lf 7674638258362913259556) (lf 16040927463) (lf 16040927463))) (node (node (lf 1679533) (lf 3490139) (lf 1679533) (lf 1679533)) (node (lf 106114751766697) (lf 16107814990) (lf 106114751766697) (lf 106114751766697)) (node (lf 131405666967695) (lf 1144046261780856928) (lf 131405666967695) (lf 131405666967695)) (node (lf 110621361574202983892762670) (lf 8707691958588081111082) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 972861642219094152) (lf 12886237248) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 3825655833) (lf 7600959361861928157208) (lf 3825655833) (lf 3825655833)) (node (lf 1728663) (lf 140751649374268) (lf 1728663) (lf 1728663)) (node (lf 16443539668) (lf 936856480001851452) (lf 16443539668) (lf 16443539668))) (node (node (lf 31338833174537) (lf 954870336271843392) (lf 31338833174537) (lf 31338833174537)) (node (lf 17114259631) (lf 7084369471799921393704) (lf 17114259631) (lf 17114259631)) (node (lf 1040479) (lf 9002812826777043746830) (lf 1040479) (lf 1040479)) (lf 17114816759))) (node (node (node (lf 2617434119) (lf 3424567) (lf 2617434119) (lf 2617434119)) (node (lf 26941189349415) (lf 112161863598126) (lf 26941189349415) (lf 26941189349415)) (node (lf 119311039013001) (lf 1144046258962284598) (lf 119311039013001) (lf 119311039013001)) (node (lf 132506789404841) (lf 1044925280483246116) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 783713206178758790) (lf 3342697) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1089973376418857106) (lf 7379409281792660979736) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 132505178595533) (lf 1004396186398179364) (lf 132505178595533) (lf 132505178595533)) (node (lf 141303419363565) (lf 9445831937515448074282) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1302559) (lf 983107) (lf 1302559) (lf 1302559)) (node (lf 106115288719529) (lf 1143997876692516888) (lf 106115288719529) (lf 106115288719529)) (node (lf 8120901705) (lf 6493992579054663139336) (lf 8120901705) (lf 8120901705)) (node (lf 66528440393833) (lf 1099008059235991612) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 128104447402149) (lf 1144030864524427348) (lf 128104447402149) (lf 128104447402149)) (node (lf 11806492703664571351088) (lf 131952670605352) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 876645) (lf 6567779561946705330196) (lf 876645) (lf 876645)) (lf 141304358904001))) (node (node (node (lf 79791760605869319544422404) (lf 3293509) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11879702695) (lf 105565599039546) (lf 11879702695) (lf 11879702695)) (node (lf 15772278987) (lf 1144016568390189114) (lf 15772278987) (lf 15772278987)) (node (lf 16040960235) (lf 765703200144965670) (lf 16040960235) (lf 16040960235))) (node (node (lf 10268876933) (lf 3424633) (lf 10268876933) (lf 10268876933)) (node (lf 7852204069) (lf 7822194189957278826520) (lf 7852204069) (lf 7852204069)) (node (lf 1728707) (lf 950360687853895722) (lf 1728707) (lf 1728707)) (node (lf 141303419314353) (lf 8707908134668730171440) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1400995) (lf 918841536971112478) (lf 1400995) (lf 1400995)) (node (lf 12550758555) (lf 7822239229252087496734) (lf 12550758555) (lf 12550758555)) (node (lf 614427) (lf 801715504489578504) (lf 614427) (lf 614427)) (lf 1040507)) (node (node (lf 128105521160329) (lf 116558433779736) (lf 128105521160329) (lf 128105521160329)) (node (lf 97926681115943859833552900) (lf 954857687056285740) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990819) (lf 8707664924895688933396) (lf 1990819) (lf 1990819)) (lf 3211529))))) (node (node (node (node (node (lf 90117) (lf 3211535) (lf 90117) (lf 90117)) (node (lf 8560118009301034123400) (lf 92369580261406) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 125908377247941) (lf 1144008871808794668) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047258181) (lf 9002839851673342902292) (lf 7047258181) (lf 7047258181))) (node (node (lf 110512261111943) (lf 3424585) (lf 110512261111943) (lf 110512261111943)) (node (lf 131403519221903) (lf 123157785346106) (lf 131403519221903) (lf 131403519221903)) (node (lf 59928551710789) (lf 1080976073640476736) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943819) (lf 828753594928267302) (lf 16040943819) (lf 16040943819))) (node (node (lf 2080579607) (lf 3219847) (lf 2080579607) (lf 2080579607)) (node (lf 7852040213) (lf 6715398552731947221016) (lf 7852040213) (lf 7852040213)) (node (lf 64327135043605) (lf 1062965521945559082) (lf 64327135043605) (lf 64327135043605)) (node (lf 8892402629997261095088) (lf 9445831940813982957616) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 774711505958748292) (lf 1144021518340046878) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 4362575931) (lf 7822257243650597011486) (lf 4362575931) (lf 4362575931)) (node (lf 2056413) (lf 882780298319200264) (lf 2056413) (lf 2056413)) (lf 17114816755))) (node (node (node (lf 1335443) (lf 3227941) (lf 1335443) (lf 1335443)) (node (lf 8633859947400709554314) (lf 100066832859176) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1646665) (lf 954858786567913518) (lf 1646665) (lf 1646665)) (node (lf 16443547813) (lf 6494019616045590200356) (lf 16443547813) (lf 16443547813))) (node (node (lf 1269899) (lf 3424597) (lf 1269899) (lf 1269899)) (node (lf 11215908654132681343016) (lf 16107765832) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 15906611405) (lf 1080987069562224716) (lf 15906611405) (lf 15906611405)) (node (lf 1080994218401956012) (lf 792726996932493354) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 31337759285257) (lf 13087473688) (lf 31337759285257) (lf 31337759285257)) (node (lf 16577405111) (lf 7600896311467144855576) (lf 16577405111) (lf 16577405111)) (node (lf 729111) (lf 116012436029500) (lf 729111) (lf 729111)) (node (lf 8121131093) (lf 1062950674377441336) (lf 8121131093) (lf 8121131093))) (node (node (lf 8486285992611741450374) (lf 900827140340645946) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 17114341559) (lf 9371900839435329765406) (lf 17114341559) (lf 17114341559)) (node (lf 6241820749) (lf 738668408241160206) (lf 6241820749) (lf 6241820749)) (lf 14020102020550485573692))) (node (node (node (lf 1613957) (lf 3211569) (lf 1613957) (lf 1613957)) (node (lf 11879686315) (lf 112161729380396) (lf 11879686315) (lf 11879686315)) (node (lf 110514274869385) (lf 9371846809433940754486) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781927) (lf 6789203550022498926628) (lf 16577781927) (lf 16577781927))) (node (node (lf 43433863667727) (lf 3490145) (lf 43433863667727) (lf 43433863667727)) (node (lf 1080961229026328744) (lf 14228062292) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 8781650092566125297806) (lf 122604673794056) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203907735759) (lf 1044928579018129450) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 3959676955) (lf 13826023502) (lf 3959676955) (lf 3959676955)) (node (lf 31339772715033) (lf 918817894920978456) (lf 31339772715033) (lf 31339772715033)) (node (lf 1630359) (lf 1099008065611399276) (lf 1630359) (lf 1630359)) (node (lf 8121147447) (lf 1153029265336860732) (lf 8121147447) (lf 8121147447))) (node (node (lf 57727649128485) (lf 1144019869408149568) (lf 57727649128485) (lf 57727649128485)) (node (lf 1144019870952112286) (lf 1080966176425066536) (lf 1144019870952112286) (lf 1144019870952112286)) (node (lf 1826975) (lf 882783596854083598) (lf 1826975) (lf 1826975)) (lf 8658083961))) (node (node (node (lf 13355786375) (lf 3440955) (lf 13355786375) (lf 13355786375)) (node (lf 61026184060943) (lf 11677925422) (lf 61026184060943) (lf 61026184060943)) (node (lf 8560226109437932765320) (lf 900822188109135930) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1080992019110461608) (lf 8707800041680603316260) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 7600842271574514024582) (lf 3342701) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 7852204083) (lf 9371657641756916432920) (lf 7852204083) (lf 7852204083)) (node (lf 132505178579145) (lf 122606552842276) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192074417) (lf 8707691961886615994416) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 4362330137) (lf 734173610880778264) (lf 4362330137) (lf 4362330137)) (node (lf 105565532897432) (lf 1080956280149180446) (lf 105565532897432) (lf 105565532897432)) (node (lf 15101272265) (lf 6789149491433807593480) (lf 15101272265) (lf 15101272265)) (node (lf 70926621122617) (lf 9003074065242245660740) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 128105521160359) (lf 16107724920) (lf 128105521160359) (lf 128105521160359)) (node (lf 140750441873584) (lf 6863008545114027376684) (lf 140750441873584) (lf 140750441873584)) (node (lf 1990885) (lf 6494019607249497178132) (lf 1990885) (lf 1990885)) (lf 141304291655872)))) (node (node (node (node (lf 1106053) (lf 3375385) (lf 1106053) (lf 1106053)) (node (lf 90067113590792198824411146) (lf 102265185058846) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8412634141899923931268) (lf 1080966176827719726) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693605) (lf 1071938082557100052) (lf 7315693605) (lf 7315693605))) (node (node (lf 110512261243017) (lf 3391821) (lf 110512261243017) (lf 110512261243017)) (node (lf 11745452175) (lf 109964048269376) (lf 11745452175) (lf 11745452175)) (node (lf 12249052440094493458500) (lf 1008911877701107776) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 9224444023324234301610) (lf 936839987327369254) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10671562903) (lf 3441021) (lf 10671562903) (lf 10671562903)) (node (lf 1499191) (lf 9371729699350954491928) (lf 1499191) (lf 1499191)) (node (lf 102762974708232082422267924) (lf 122607358148656) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1990771) (lf 9002839868166017318962) (lf 1990771) (lf 1990771))) (node (node (lf 1026915284114751620) (lf 107213927415852) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 499771) (lf 7527136360068471586846) (lf 499771) (lf 499771)) (node (lf 1826971) (lf 1071931485487333384) (lf 1826971) (lf 1826971)) (lf 16846250171))) (node (node (node (lf 1409359877) (lf 3211559) (lf 1409359877) (lf 1409359877)) (node (lf 26941055131685) (lf 112161460944936) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729259986953) (lf 9371954891426951331886) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449944167) (lf 8560054952304818077732) (lf 7449944167) (lf 7449944167))) (node (node (lf 13624270987) (lf 3359063) (lf 13624270987) (lf 13624270987)) (node (lf 1369129474381430824) (lf 116561923440716) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 61028197523471) (lf 1080987070099095636) (lf 61028197523471) (lf 61028197523471)) (node (lf 61030076637231) (lf 8781442906086034505770) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 101715094462613) (lf 13087637548) (lf 101715094462613) (lf 101715094462613)) (node (lf 16577388723) (lf 837753101628162072) (lf 16577388723) (lf 16577388723)) (node (lf 1777875) (lf 129756532932668) (lf 1777875) (lf 1777875)) (node (lf 7852564565) (lf 9002893914660080746552) (lf 7852564565) (lf 7852564565))) (node (node (lf 26940786663461) (lf 131954483085370) (lf 26940786663461) (lf 26940786663461)) (node (lf 12550856879) (lf 131951999516702) (lf 12550856879) (lf 12550856879)) (node (lf 15101305037) (lf 8707610878401625505806) (lf 15101305037) (lf 15101305037)) (lf 14093889002893577470046))) (node (node (node (lf 1105927) (lf 3375413) (lf 1105927) (lf 1105927)) (node (lf 15906218155) (lf 16107536428) (lf 15906218155) (lf 15906218155)) (node (lf 119311039013061) (lf 927841586850152502) (lf 119311039013061) (lf 119311039013061)) (node (lf 66527500509225) (lf 828752495416639524) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 9961593105864873598982) (lf 3228003) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 3959873587) (lf 139653010145376) (lf 3959873587) (lf 3959873587)) (node (lf 44535523156041) (lf 1062972117136277518) (lf 44535523156041) (lf 44535523156041)) (node (lf 9372026984762366017742) (lf 1153014971685634090) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1532059) (lf 15033720928) (lf 1532059) (lf 1532059)) (node (lf 4362543129) (lf 1080980469002698776) (lf 4362543129) (lf 4362543129)) (node (lf 6510288981) (lf 1153055659186454644) (lf 6510288981) (lf 6510288981)) (node (lf 7986798647) (lf 1098992666072973372) (lf 7986798647) (lf 7986798647))) (node (node (lf 31339370061833) (lf 131954818703432) (lf 31339370061833) (lf 31339370061833)) (node (lf 1581121) (lf 864783495485456424) (lf 1581121) (lf 1581121)) (node (lf 141302345441489) (lf 1071934784022216718) (lf 141302345441489) (lf 141302345441489)) (lf 70927023808577))) (node (node (node (lf 11208417415) (lf 3375425) (lf 11208417415) (lf 11208417415)) (node (lf 61026049777679) (lf 109963377180726) (lf 61026049777679) (lf 61026049777679)) (node (lf 1663051) (lf 8265096210403906191418) (lf 1663051) (lf 1663051)) (node (lf 1080992018976014504) (lf 9003056033251550101540) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 7748434236364146507923) (lf 3285391) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3422855189) (lf 8264898033328603856920) (lf 3422855189) (lf 3422855189)) (node (lf 1080978823360118984) (lf 1099000915631702052) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 141303419347177) (lf 936845484885508144) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 158336117096472) (lf 1008913529116033048) (lf 158336117096472) (lf 158336117096472)) (node (lf 1531963) (lf 774706005379743774) (lf 1531963) (lf 1531963)) (node (lf 778333) (lf 6789167505832317108232) (lf 778333) (lf 778333)) (node (lf 113643749955258445950943320) (lf 9003074085033454960744) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 128104984289445) (lf 95667712540696) (lf 128104984289445) (lf 128104984289445)) (node (lf 1614019) (lf 819749698234925100) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 9002776801278559600660) (lf 1990887) (lf 1990887)) (lf 3187075)))) (node (node (node (node (lf 1597573) (lf 3359007) (lf 1597573) (lf 1597573)) (node (lf 90068884532267569981440010) (lf 113260301500446) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5302198343) (lf 7822284274044454305838) (lf 5302198343) (lf 5302198343)) (node (lf 15906709733) (lf 9003074038853966594068) (lf 15906709733) (lf 15906709733))) (node (node (lf 900812294652502150) (lf 3408207) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 16040452263) (lf 123158187999296) (lf 16040452263) (lf 16040452263)) (node (lf 13758980293) (lf 1144019866925072448) (lf 13758980293) (lf 13758980293)) (node (lf 132507057873101) (lf 1098969576328626214) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 12282159251) (lf 3383707) (lf 12282159251) (lf 12282159251)) (node (lf 30239992635415) (lf 7600878297068635340824) (lf 30239992635415) (lf 30239992635415)) (node (lf 134704470204565) (lf 122607492366386) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662515) (lf 1153019369732145202) (lf 16443662515) (lf 16443662515))) (node (node (lf 88859811120685952419553314) (lf 900827140072210486) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 4362575917) (lf 900806794946347038) (lf 4362575917) (lf 4362575917)) (node (lf 2056395) (lf 8781695088973470040072) (lf 2056395) (lf 2056395)) (lf 8658001981))) (node (node (node (lf 4630683653) (lf 3162411) (lf 4630683653) (lf 4630683653)) (node (lf 59926403964965) (lf 16107503656) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729259970569) (lf 7822257256844736544822) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927719) (lf 9445498667844487168036) (lf 7449927719) (lf 7449927719))) (node (node (lf 1679499) (lf 3359067) (lf 1679499) (lf 1679499)) (node (lf 106114751783081) (lf 139651667968076) (lf 106114751783081) (lf 106114751783081)) (node (lf 131405666967755) (lf 1144046260975550548) (lf 131405666967755) (lf 131405666967755)) (node (lf 13503516619794991923246) (lf 801734196187250730) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 119309428007061) (lf 12483584058) (lf 119309428007061) (lf 119309428007061)) (node (lf 1515577) (lf 8265006119719660945432) (lf 1515577) (lf 1515577)) (node (lf 1777815) (lf 134154579509308) (lf 1777815) (lf 1777815)) (node (lf 16443654356) (lf 9003074058645175894072) (lf 16443654356) (lf 16443654356))) (node (node (lf 31339370061863) (lf 918841539252813888) (lf 31339370061863) (lf 31339370061863)) (node (lf 17114292399) (lf 8264925063722461151272) (lf 17114292399) (lf 17114292399)) (node (lf 1810637) (lf 792711603769704462) (lf 1810637) (lf 1810637)) (lf 17249067259))) (node (node (node (lf 4764803079) (lf 3522869) (lf 4764803079) (lf 4764803079)) (node (lf 15906218149) (lf 102266258800686) (lf 15906218149) (lf 15906218149)) (node (lf 119310502109321) (lf 1080987068085829686) (lf 119310502109321) (lf 119310502109321)) (node (lf 13282196222757367775272) (lf 9445561718239270469668) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 113810124955783) (lf 3211625) (lf 113810124955783) (lf 113810124955783)) (node (lf 837769598262853778) (lf 6346391613663047041048) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1513254010252525640) (lf 1098959680724262932) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 9372026984762097385646) (lf 8781713122063677227050) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1269909) (lf 1966147) (lf 1269909) (lf 1269909)) (node (lf 35737953443865) (lf 9371954879332323426328) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510288969) (lf 8707502788712033533960) (lf 6510288969) (lf 6510288969)) (node (lf 17114783927) (lf 1099005860212703292) (lf 17114783927) (lf 17114783927))) (node (node (lf 97318121824421) (lf 1144026468625399884) (lf 97318121824421) (lf 97318121824421)) (node (lf 4362543153) (lf 1080976072029863976) (lf 4362543153) (lf 4362543153)) (node (lf 1153045214564942032) (lf 9003056021156922195982) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 8657838145))) (node (node (node (lf 40134926082057) (lf 3178821) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879702699) (lf 16107618358) (lf 11879702699) (lf 11879702699)) (node (lf 13893214411) (lf 1008908579166224442) (lf 13893214411) (lf 13893214411)) (node (lf 7315742763) (lf 9445795905419894161444) (lf 7315742763) (lf 7315742763))) (node (node (lf 5704425477) (lf 3252619) (lf 5704425477) (lf 5704425477)) (node (lf 4094107669) (lf 6862963498122637312024) (lf 4094107669) (lf 4094107669)) (node (lf 696403) (lf 950356289807319082) (lf 696403) (lf 696403)) (node (lf 141303419347121) (lf 1098975073886765104) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 352291) (lf 107212585238552) (lf 352291) (lf 352291)) (node (lf 11585104750433446215706) (lf 6863008537417445982238) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1007699) (lf 8707655911099364409352) (lf 1007699) (lf 1007699)) (node (lf 113643749955258445145505848) (lf 9445831974898843418734) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 101716705222793) (lf 109961363914776) (lf 101716705222793) (lf 101716705222793)) (node (lf 46734412161093) (lf 837764096744439852) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925315) (lf 9002803822876323872788) (lf 1925315) (lf 1925315)) (lf 3350935)))) (node (node (node (node (lf 1597575) (lf 3277089) (lf 1597575) (lf 1597575)) (node (lf 102816082649227) (lf 10604183582) (lf 102816082649227) (lf 102816082649227)) (node (lf 13490512007) (lf 8265042160611307880494) (lf 13490512007) (lf 13490512007)) (node (lf 16443613413) (lf 747687702123823140) (lf 16443613413) (lf 16443613413))) (node (node (lf 5033287691) (lf 3244369) (lf 5033287691) (lf 5033287691)) (node (lf 1450033) (lf 112163608428616) (lf 1450033) (lf 1450033)) (node (lf 14832771277) (lf 954873080219074632) (lf 14832771277) (lf 14832771277)) (node (lf 132507057627309) (lf 9003074048749571244070) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 6715326495144419672198) (lf 3506559) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11437512781245968597014) (lf 819738703118647320) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 9003002017000365523092) (lf 1098979471933464632) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 66528306159701) (lf 9445831941913494585394) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 100617059377319) (lf 1008913531129298998) (lf 100617059377319) (lf 100617059377319)) (node (lf 12953542815) (lf 9371864810638310735902) (lf 12953542815) (lf 12953542815)) (node (lf 1810525) (lf 9445795890026731372552) (lf 1810525) (lf 1810525)) (lf 14020102023849557459004))) (node (node (node (lf 11074084997) (lf 3326251) (lf 11074084997) (lf 11074084997)) (node (lf 59927477755949) (lf 100067101294636) (lf 59927477755949) (lf 59927477755949)) (node (lf 99135754527527676485877768) (lf 8265006136212335362102) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577798375) (lf 8560081973902582349860) (lf 16577798375) (lf 16577798375))) (node (node (lf 112161729888388) (lf 3318163) (lf 112161729888388) (lf 112161729888388)) (node (lf 132503030833321) (lf 13825409102) (lf 132503030833321) (lf 132503030833321)) (node (lf 113813078204559) (lf 1144037459111116896) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203907735787) (lf 9002839863767970807850) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 972878684850667668) (lf 12885450816) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 8120639543) (lf 7822320290746845429784) (lf 8120639543) (lf 8120639543)) (node (lf 1827015) (lf 140746079068220) (lf 1827015) (lf 1827015)) (node (lf 2023543) (lf 1044942872669356092) (lf 2023543) (lf 2023543))) (node (node (lf 57728185999399) (lf 1008911880586788928) (lf 57728185999399) (lf 57728185999399)) (node (lf 17114259615) (lf 8264961092519480180776) (lf 17114259615) (lf 17114259615)) (node (lf 778271) (lf 9445534684546878291982) (lf 778271) (lf 778271)) (lf 17114816751))) (node (node (node (lf 4765048839) (lf 3506487) (lf 4765048839) (lf 4765048839)) (node (lf 26941189349391) (lf 113261375242286) (lf 26941189349391) (lf 26941189349391)) (node (lf 128107132035209) (lf 1144014369366933558) (lf 128107132035209) (lf 128107132035209)) (node (lf 132506789388489) (lf 1062939679261163556) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 927828394254614662) (lf 3178861) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 8929061901273685835922) (lf 7526983234382605828120) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 123709085573321) (lf 950356289404665892) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192107217) (lf 6789203556619568693296) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10551960965571011592206) (lf 1597560) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 106115288719513) (lf 6715371534432717832222) (lf 106115288719513) (lf 106115288719513)) (node (lf 8120901657) (lf 738665109706276872) (lf 8120901657) (lf 8120901657)) (node (lf 70926621139049) (lf 1153051255569743932) (lf 70926621139049) (lf 70926621139049))) (node (node (lf 101716705222823) (lf 1144030866671910996) (lf 101716705222823) (lf 101716705222823)) (node (lf 12953526449) (lf 1144046258022760488) (lf 12953526449) (lf 12953526449)) (node (lf 876647) (lf 6789140490831622602772) (lf 876647) (lf 876647)) (lf 141304358772929))) (node (node (node (lf 9740205152083657170950) (lf 3342661) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 97318524477583) (lf 109963645616186) (lf 97318524477583) (lf 97318524477583)) (node (lf 13893197963) (lf 7822320312737077985344) (lf 13893197963) (lf 13893197963)) (node (lf 16846266603) (lf 8707628905994274553894) (lf 16846266603) (lf 16846266603))) (node (node (lf 14295441557) (lf 3449251) (lf 14295441557) (lf 14295441557)) (node (lf 7852204053) (lf 8264916047727113371672) (lf 7852204053) (lf 7852204053)) (node (lf 1990867) (lf 116009885728810) (lf 1990867) (lf 1990867)) (node (lf 132506789224625) (lf 9003056039848619868208) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1466531) (lf 954870333990141982) (lf 1466531) (lf 1466531)) (node (lf 16845856939) (lf 8264961087021922041886) (lf 16845856939) (lf 16845856939)) (node (lf 1007643) (lf 828737102253850632) (lf 1007643) (lf 1007643)) (lf 1007723)) (node (node (lf 6789194545579406164104) (lf 123155503644696) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 117111747322053) (lf 1080987067414741036) (lf 117111747322053) (lf 117111747322053)) (node (lf 8929278100447367282850) (lf 9002812830075578630164) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3227913))))) (node (node (node (node (node (lf 548869) (lf 3244303) (lf 548869) (lf 548869)) (node (lf 8560118009301034107016) (lf 94568603549726) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 117111747289221) (lf 8264961095818015064110) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047258149) (lf 882786895388966932) (lf 7047258149) (lf 7047258149))) (node (node (lf 92919001325701) (lf 3457353) (lf 92919001325701) (lf 92919001325701)) (node (lf 11745452199) (lf 16107651130) (lf 11745452199) (lf 11745452199)) (node (lf 59928820162629) (lf 8265096213702441074752) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943787) (lf 8707691956389057855526) (lf 16040943787) (lf 16040943787))) (node (node (lf 3691192343) (lf 3375485) (lf 3691192343) (lf 3691192343)) (node (lf 11363716799950966112292) (lf 8264925054926368129048) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 102762974726248130400632900) (lf 1062972119015325738) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9445818464107209818288) (lf 828760191998033970) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1026915284316102818) (lf 783718705078321192) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 35738222026797) (lf 8264979101420431556638) (lf 35738222026797) (lf 35738222026797)) (node (lf 1810587) (lf 936823494652952584) (lf 1810587) (lf 1810587)) (lf 17114816747))) (node (node (node (lf 1597587) (lf 3309861) (lf 1597587) (lf 1597587)) (node (lf 8633913990596238000266) (lf 102265856147496) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 57729259987013) (lf 9371900848231422787630) (lf 57729259987013) (lf 57729259987013)) (node (lf 15369543845) (lf 6789167521225479897124) (lf 15369543845) (lf 15369543845))) (node (node (lf 1400971) (lf 3473749) (lf 1400971) (lf 1400971)) (node (lf 11215908654132681343016) (lf 13422755912) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 8707854109071898132676) (lf 1008918474770874444) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1067481769849749676) (lf 7674638261661448142890) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 3825410057) (lf 10940039198) (lf 3825410057) (lf 3825410057)) (node (lf 101717107859607) (lf 7822257240352062128152) (lf 101717107859607) (lf 101717107859607)) (node (lf 974919) (lf 127557509644348) (lf 974919) (lf 974919)) (node (lf 991349) (lf 1071957873766400056) (lf 991349) (lf 991349))) (node (node (lf 8486322021408760414342) (lf 954870335869190202) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12953444511) (lf 1080987066475216926) (lf 12953444511) (lf 12953444511)) (node (lf 761941) (lf 8707601871202370748430) (lf 761941) (lf 761941)) (lf 2089087))) (node (node (node (lf 11074183301) (lf 3244337) (lf 11074183301) (lf 11074183301)) (node (lf 130304007577771) (lf 113261241024556) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107132035271) (lf 8265060179407863906358) (lf 128107132035271) (lf 128107132035271)) (node (lf 15503777959) (lf 801730897652367396) (lf 15503777959) (lf 15503777959))) (node (node (lf 9961448981879698046982) (lf 3514795) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1080969475564880044) (lf 139652204838996) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 8781650092566125265038) (lf 1004392886386851854) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203907735727) (lf 1062942977796046890) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1302683) (lf 14228414548) (lf 1302683) (lf 1302683)) (node (lf 66524279136297) (lf 7822347312344609701912) (lf 66524279136297) (lf 66524279136297)) (node (lf 2023575) (lf 1099008066416705644) (lf 2023575) (lf 2023575)) (node (lf 8523800691) (lf 1044949469739221052) (lf 8523800691) (lf 8523800691))) (node (node (lf 31338833158153) (lf 1144021520621748288) (lf 31338833158153) (lf 31338833158153)) (node (lf 1144019870952046750) (lf 7379562412976084877352) (lf 1144019870952046750) (lf 1144019870952046750)) (node (lf 1843297) (lf 936826793187835918) (lf 1843297) (lf 1843297)) (lf 8658083937))) (node (node (node (lf 10134610055) (lf 3506491) (lf 10134610055) (lf 10134610055)) (node (lf 25841409253391) (lf 139649654702126) (lf 25841409253391) (lf 25841409253391)) (node (lf 8560262138234951729288) (lf 9371846811632964010042) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 8855486620552901755048) (lf 9445669804630327558180) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1204243) (lf 3162479) (lf 1204243) (lf 1204243)) (node (lf 4094058533) (lf 6715371531134182948888) (lf 4094058533) (lf 4094058533)) (node (lf 132506252353741) (lf 1062965521542905892) (lf 132506252353741) (lf 132506252353741)) (node (lf 141303419363537) (lf 9002839867066505691184) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 6509813785) (lf 878288798956634136) (lf 6509813785) (lf 6509813785)) (node (lf 101717040758936) (lf 756691606870229022) (lf 101717040758936) (lf 101717040758936)) (node (lf 15101272217) (lf 747672308961034248) (lf 15101272217) (lf 15101272217)) (node (lf 66528306077753) (lf 9003083072441500418116) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 128104447402121) (lf 86871619387416) (lf 128104447402121) (lf 128104447402121)) (node (lf 565315) (lf 7600878308063751618604) (lf 565315) (lf 565315)) (node (lf 1876163) (lf 6567806583544469602324) (lf 1876163) (lf 1876163)) (lf 1157564758318907584)))) (node (node (node (node (lf 1138821) (lf 3408153) (lf 1138821) (lf 1138821)) (node (lf 90068884532267570048622626) (lf 105563719991326) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8412670170696942895236) (lf 7379562416274619760686) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564549) (lf 1098959680723976212) (lf 7852564549) (lf 7852564549))) (node (node (lf 756688309476966532) (lf 3457357) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 16040452267) (lf 112163071557696) (lf 16040452267) (lf 16040452267)) (node (lf 12249124504285802504266) (lf 9371954901322555981888) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 1941613) (lf 1044926379994873894) (lf 1941613) (lf 1941613))) (node (node (lf 10268893319) (lf 3506557) (lf 10268893319) (lf 10268893319)) (node (lf 31339772796967) (lf 6863008534118911098904) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704738771141) (lf 1062965522348212272) (lf 134704738771141) (lf 134704738771141)) (node (lf 111830139851395719213236274) (lf 9445561725935851864114) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1368103) (lf 878301994572759086) (lf 1368103) (lf 1368103)) (node (lf 4094124077) (lf 7822284265248361283614) (lf 4094124077) (lf 4094124077)) (node (lf 1728715) (lf 1098953083654209544) (lf 1728715) (lf 1728715)) (lf 1144052310303654074))) (node (node (node (lf 2483101701) (lf 3227943) (lf 2483101701) (lf 2483101701)) (node (lf 33538393350187) (lf 113260972589096) (lf 33538393350187) (lf 33538393350187)) (node (lf 57729796874309) (lf 131953073258542) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986815079) (lf 8707628904894762926116) (lf 7986815079) (lf 7986815079))) (node (node (lf 11476885643) (lf 3408215) (lf 11476885643) (lf 11476885643)) (node (lf 1369129474381414440) (lf 123158993305676) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 100949364644900102929465414) (lf 1008922872817385556) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826438094895) (lf 9002803834970951778346) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 101715094462601) (lf 13087653934) (lf 101715094462601) (lf 101715094462601)) (node (lf 12282290327) (lf 9371783742546483036184) (lf 12282290327) (lf 12282290327)) (node (lf 1827033) (lf 129749620613180) (lf 1827033) (lf 1827033)) (node (lf 958549) (lf 9445669815625443835960) (lf 958549) (lf 958549))) (node (node (lf 31338833174565) (lf 1144021520219095098) (lf 31338833174565) (lf 31338833174565)) (node (lf 12550856863) (lf 1144046257351671838) (lf 12550856863) (lf 12550856863)) (node (lf 1843421) (lf 6494019603950962294798) (lf 1843421) (lf 1843421)) (lf 14093889002893577404510))) (node (node (node (lf 1006706695) (lf 3391797) (lf 1006706695) (lf 1006706695)) (node (lf 11879686309) (lf 11543707692) (lf 11879686309) (lf 11879686309)) (node (lf 128107132035269) (lf 8265096208204882935862) (lf 128107132035269) (lf 128107132035269)) (node (lf 13282196222757368004648) (lf 8560118002699601379364) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 113810124955787) (lf 3309923) (lf 113810124955787) (lf 113810124955787)) (node (lf 7717969971) (lf 1966200) (lf 7717969971) (lf 7717969971)) (node (lf 53331750412365) (lf 950352989795991572) (lf 53331750412365) (lf 53331750412365)) (node (lf 9372026984762366017710) (lf 8707800044979138199594) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10671579283) (lf 15033172035) (lf 10671579283) (lf 10671579283)) (node (lf 8120705081) (lf 954846691940007960) (lf 8120705081) (lf 8120705081)) (node (lf 5973385289) (lf 1153055659991761012) (lf 5973385289) (lf 5973385289)) (node (lf 17114783987) (lf 1153035862406725692) (lf 17114783987) (lf 17114783987))) (node (node (lf 57728186064937) (lf 1144024269602144328) (lf 57728186064937) (lf 57728186064937)) (node (lf 35738222010417) (lf 7527172394363048755240) (lf 35738222010417) (lf 35738222010417)) (node (lf 9445746397716005191888) (lf 1098956382189092878) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 70927023611969))) (node (node (node (lf 13356032135) (lf 3440961) (lf 13356032135) (lf 13356032135)) (node (lf 11142328842871013457934) (lf 112162400469046) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 5302231115) (lf 1080980471284400186) (lf 5302231115) (lf 5302231115)) (node (lf 1925227) (lf 9445777891021384646692) (lf 1925227) (lf 1925227))) (node (node (lf 1220629) (lf 3342703) (lf 1220629) (lf 1220629)) (node (lf 7852154917) (lf 1080956279746527256) (lf 7852154917) (lf 7852154917)) (node (lf 1080987069898670284) (lf 950352991003951142) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 132507057856721) (lf 1044931877553012784) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 158336117375006) (lf 83570937061400) (lf 158336117375006) (lf 158336117375006)) (node (lf 11584825526706189451290) (lf 9371720695450234617886) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 761931) (lf 765686707470549000) (lf 761931) (lf 761931)) (node (lf 113643749955258445950943288) (lf 9445795942803289505896) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 101716168319113) (lf 100065759117336) (lf 101716168319113) (lf 101716168319113)) (node (lf 1630403) (lf 9371765739143089799212) (lf 1630403) (lf 1630403)) (node (lf 1892547) (lf 6567833605142233874452) (lf 1892547) (lf 1892547)) (lf 3227907)))) (node (node (node (node (lf 1138823) (lf 3440927) (lf 1138823) (lf 1138823)) (node (lf 102816082665643) (lf 116558836432926) (lf 102816082665643) (lf 102816082665643)) (node (lf 98531217785703672605851654) (lf 8265006131814288850990) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443580645) (lf 9445831925420820168724) (lf 16443580645) (lf 16443580645))) (node (node (lf 900812294652502148) (lf 3440975) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 131403384938639) (lf 16107700288) (lf 131403384938639) (lf 131403384938639)) (node (lf 15906480331) (lf 8265060189303468556360) (lf 15906480331) (lf 15906480331)) (node (lf 132507057873069) (lf 1153012772662378534) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10671546503) (lf 3408255) (lf 10671546503) (lf 10671546503)) (node (lf 11437233557518980268054) (lf 7822239225953552613400) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 9003002018649834406084) (lf 1099000916571226162) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16846315699) (lf 9003056040948131495986) (lf 16846315699) (lf 16846315699))) (node (node (lf 88859811084653856798556166) (lf 918841538581725238) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 499757) (lf 9371846796239801221150) (lf 499757) (lf 499757)) (node (lf 1663131) (lf 9003056017858387312648) (lf 1663131) (lf 1663131)) (lf 8657936445))) (node (node (node (lf 4630814725) (lf 3195179) (lf 4630814725) (lf 4630814725)) (node (lf 59927477723179) (lf 11275272232) (lf 59927477723179) (lf 59927477723179)) (node (lf 57729796874249) (lf 8264979114614571089974) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986798631) (lf 6789194542823244169252) (lf 7986798631) (lf 7986798631))) (node (node (lf 1417349) (lf 3391835) (lf 1417349) (lf 1417349)) (node (lf 132503030849705) (lf 116562057658446) (lf 132503030849705) (lf 132503030849705)) (node (lf 114912858300559) (lf 1144030862041350228) (lf 114912858300559) (lf 114912858300559)) (node (lf 13503584176538449985582) (lf 9002812842170206535722) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 119309428007049) (lf 12482797626) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362543159) (lf 864774699392434200) (lf 4362543159) (lf 4362543159)) (node (lf 1728711) (lf 134155384815676) (lf 1728711) (lf 1728711)) (node (lf 134706416615636) (lf 9445795916415010439224) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 26940786663433) (lf 927847087293972544) (lf 26940786663433) (lf 26940786663433)) (node (lf 17114292383) (lf 1080959579355201576) (lf 17114292383) (lf 17114292383)) (node (lf 794719) (lf 8707655914397899292686) (lf 794719) (lf 794719)) (lf 17249067255))) (node (node (node (lf 2617368583) (lf 3359031) (lf 2617368583) (lf 2617368583)) (node (lf 1062946280693907620) (lf 105564793733166) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 128106595131529) (lf 1008906380142968886) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282196222757233557544) (lf 882795691481989156) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 113811198697607) (lf 3228009) (lf 113811198697607) (lf 113811198697607)) (node (lf 1089973376620322978) (lf 6715326495137909162008) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 114912858317001) (lf 1153037513016737812) (lf 114912858317001) (lf 114912858317001)) (node (lf 9372022478413690945710) (lf 9003074050948594499626) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1810581) (lf 1966275) (lf 1810581) (lf 1810581)) (node (lf 66524816023593) (lf 131951596863512) (lf 66524816023593) (lf 66524816023593)) (node (lf 8120967257) (lf 666607515668217864) (lf 8120967257) (lf 8120967257)) (node (lf 16577781943) (lf 1153049056546455612) (lf 16577781943) (lf 16577781943))) (node (node (lf 101716168335525) (lf 1008922877850550356) (lf 101716168335525) (lf 101716168335525)) (node (lf 70922862534705) (lf 8265096200508301541416) (lf 70922862534705) (lf 70922862534705)) (node (lf 1153045214564909264) (lf 8781713106670514438158) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 70926620958785))) (node (node (node (lf 9740061028098481635332) (lf 3195205) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 97318524510351) (lf 12214796342) (lf 97318524510351) (lf 97318524510351)) (node (lf 15772262603) (lf 9371954898024021098554) (lf 15772262603) (lf 15772262603)) (node (lf 7449960491) (lf 9445831934216913190948) (lf 7449960491) (lf 7449960491))) (node (node (lf 10268876947) (lf 3375481) (lf 10268876947) (lf 10268876947)) (node (lf 7852236857) (lf 7379472332187444281368) (lf 7852236857) (lf 7852236857)) (node (lf 680003) (lf 1004399485335765034) (lf 680003) (lf 680003)) (node (lf 132507057660081) (lf 1153018270220517424) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1351843) (lf 1144021517937393688) (lf 1351843) (lf 1351843)) (node (lf 12550824107) (lf 7379517371482252951582) (lf 12550824107) (lf 12550824107)) (node (lf 679963) (lf 9002803816279254106120) (lf 679963) (lf 679963)) (lf 113643749955257345633878072)) (node (node (lf 128105521225897) (lf 112160387203096) (lf 128105521225897) (lf 128105521225897)) (node (lf 97926681079912863791333380) (lf 9371783753541599313964) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925283) (lf 6789203541226405904404) (lf 1925283) (lf 1925283)) (lf 3547567)))) (node (node (node (node (lf 1204363) (lf 3293473) (lf 1204363) (lf 1204363)) (node (lf 129205167055019) (lf 139648580960286) (lf 129205167055019) (lf 129205167055019)) (node (lf 15503843527) (lf 8265060175009817395246) (lf 15503843527) (lf 15503843527)) (node (lf 15906676933) (lf 8707610890496253411364) (lf 15906676933) (lf 15906676933))) (node (node (lf 2885902347) (lf 3342673) (lf 2885902347) (lf 2885902347)) (node (lf 35737416622125) (lf 113263120072776) (lf 35737416622125) (lf 35737416622125)) (node (lf 15906513101) (lf 1008916275747618888) (lf 15906513101) (lf 15906513101)) (node (lf 1080994218402152652) (lf 9445831935316424818726) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1253401) (lf 3539327) (lf 1253401) (lf 1253401)) (node (lf 12416639155) (lf 9371765728147973521432) (lf 12416639155) (lf 12416639155)) (node (lf 778329) (lf 1098994319904112696) (lf 778329) (lf 778329)) (node (lf 7852679253) (lf 882806686598266936) (lf 7852679253) (lf 7852679253))) (node (node (lf 96218610196615) (lf 100066497855542) (lf 96218610196615) (lf 96218610196615)) (node (lf 17114341563) (lf 8265096195010743402526) (lf 17114341563) (lf 17114341563)) (node (lf 6510321749) (lf 9445831918823750402056) (lf 6510321749) (lf 6510321749)) (lf 14020102023849557327932))) (node (node (node (lf 13221568645) (lf 3391789) (lf 13221568645) (lf 13221568645)) (node (lf 59927477723173) (lf 102266124582956) (lf 59927477723173) (lf 59927477723173)) (node (lf 99135754527527676485861384) (lf 864791192066850870) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638257863) (lf 8707655926492527198244) (lf 15638257863) (lf 15638257863))) (node (node (lf 1171471) (lf 3375457) (lf 1171471) (lf 1171471)) (node (lf 132504104607917) (lf 139651802185806) (lf 132504104607917) (lf 132504104607917)) (node (lf 131405532717199) (lf 139654083887224) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507192090831) (lf 9445561721537805353002) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 7969822186296669536392) (lf 13087801408) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 35737953558569) (lf 900803496411463704) (lf 35737953558569) (lf 35737953558569)) (node (lf 2023647) (lf 140752454680636) (lf 2023647) (lf 2023647)) (node (lf 8121147507) (lf 1062957271447273532) (lf 8121147507) (lf 8121147507))) (node (node (lf 57727112241161) (lf 1008913531800387648) (lf 57727112241161) (lf 57727112241161)) (node (lf 17114194079) (lf 819747499211669544) (lf 17114194079) (lf 17114194079)) (node (lf 1843423) (lf 828740400788733966) (lf 1843423) (lf 1843423)) (lf 17114783983))) (node (node (node (lf 9597689991) (lf 3522871) (lf 9597689991) (lf 9597689991)) (node (lf 61026184060971) (lf 116559910174766) (lf 61026184060971) (lf 61026184060971)) (node (lf 128107668906121) (lf 7379562422871689527354) (lf 128107668906121) (lf 128107668906121)) (node (lf 132506789388457) (lf 1071946878650122276) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 927837190347636870) (lf 3195245) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 4094107699) (lf 7822131139562495524888) (lf 4094107699) (lf 4094107699)) (node (lf 132505178595529) (lf 1004399484933111844) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192107185) (lf 801737494722134064) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10671579279) (lf 17046986878) (lf 10671579279) (lf 10671579279)) (node (lf 101717107875993) (lf 6862945487022662680606) (lf 101717107875993) (lf 101717107875993)) (node (lf 15101272277) (lf 8707601867903835865096) (lf 15101272277) (lf 15101272277)) (node (lf 70926621139001) (lf 1099009158747635772) (lf 70926621139001) (lf 70926621139001))) (node (node (lf 97318121824393) (lf 123156242038880) (lf 97318121824393) (lf 97318121824393)) (node (lf 17248559289) (lf 7379481350381815316524) (lf 17248559289) (lf 17248559289)) (node (lf 106994141370981130044981282) (lf 738671706776043540) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 141303419248833))) (node (node (node (lf 9740205152083657170948) (lf 3162439) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 131403519221927) (lf 112162668904506) (lf 131403519221927) (lf 131403519221927)) (node (lf 8634004080183119200394) (lf 900825486644019264) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726091) (lf 792724797909237798) (lf 15906726091) (lf 15906726091))) (node (node (lf 117108257235077) (lf 3506553) (lf 117108257235077) (lf 117108257235077)) (node (lf 4093943829) (lf 1080958478769815576) (lf 4093943829) (lf 4093943829)) (node (lf 1728659) (lf 122606955495466) (lf 1728659) (lf 1728659)) (node (lf 141303419117745) (lf 8781713125362212110384) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 3020234789) (lf 1008895937332641822) (lf 3020234789) (lf 3020234789)) (node (lf 102816351084699) (lf 9371765731446508404766) (lf 102816351084699) (lf 102816351084699)) (node (lf 104576584825608356753915930) (lf 8707691939896383438856) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1007675)) (node (node (lf 8560118009301034123428) (lf 16107372568) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 125907840344261) (lf 1008900882584829996) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876069) (lf 9445534687845413175316) (lf 1876069) (lf 1876069)) (lf 3293449))))) (node (node (node (node (node (lf 90119) (lf 3293455) (lf 90119) (lf 90119)) (node (lf 1400875) (lf 95668115193886) (lf 1400875) (lf 1400875)) (node (lf 8412670172896167502018) (lf 819750797746552878) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852630117) (lf 936830091722719252) (lf 7852630117) (lf 7852630117))) (node (node (lf 110511187370117) (lf 3293515) (lf 110511187370117) (lf 110511187370117)) (node (lf 96218744414351) (lf 12483231802) (lf 96218744414351) (lf 96218744414351)) (node (lf 59929625468997) (lf 954868682172563520) (lf 59929625468997) (lf 59929625468997)) (node (lf 16846250155) (lf 9445561719338782097446) (lf 16846250155) (lf 16846250155))) (node (node (lf 3691241495) (lf 3391869) (lf 3691241495) (lf 3691241495)) (node (lf 11363716799950966112276) (lf 1080959578281459736) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 102762089264516544363790356) (lf 1098994318964588586) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9445818464106941382832) (lf 8560118010396182773810) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 8412490009117514285188) (lf 1008898686447255592) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362575931) (lf 1080966175753977886) (lf 4362575931) (lf 4362575931)) (node (lf 1827019) (lf 1044909887320457224) (lf 1827019) (lf 1827019)) (lf 17114816699))) (node (node (node (lf 7158066364012550996100) (lf 3326245) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8633913991695749628042) (lf 105564391079976) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 40136939708425) (lf 1080987067548958766) (lf 40136939708425) (lf 40136939708425)) (node (lf 9003074085041038983332) (lf 765702100633337892) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1663115) (lf 3490133) (lf 1663115) (lf 1663115)) (node (lf 1369121227842879528) (lf 139651399532616) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1695823) (lf 9371954907919625748556) (lf 1695823) (lf 1695823)) (node (lf 1080994217999302828) (lf 8560081977201117233194) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 84628054252196339615170568) (lf 10603749406) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 135802102669479) (lf 8264979098121896673304) (lf 135802102669479) (lf 135802102669479)) (node (lf 974871) (lf 127558314950716) (lf 974871) (lf 974871)) (node (lf 66528306045013) (lf 1098979471933276216) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 8486322024707295297670) (lf 1008908582051905594) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 17114341551) (lf 1008893186003435550) (lf 17114341551) (lf 17114341551)) (node (lf 761933) (lf 9002749776382260445198) (lf 761933) (lf 761933)) (lf 70927023792239))) (node (node (node (lf 13221666949) (lf 3260721) (lf 13221666949) (lf 13221666949)) (node (lf 11611234469) (lf 116559775957036) (lf 11611234469) (lf 11611234469)) (node (lf 114912455614601) (lf 918834387595395126) (lf 114912455614601) (lf 114912455614601)) (node (lf 9076870068535266164902) (lf 9002812838871671652388) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9961593105863866925062) (lf 3162467) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1080969475564880040) (lf 16107962464) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 8781650092016033906830) (lf 950352989393338382) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507191861423) (lf 1071950177185005610) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1269907) (lf 14228676692) (lf 1269907) (lf 1269907)) (node (lf 66524279136281) (lf 927825094175735832) (lf 66524279136281) (lf 66524279136281)) (node (lf 9076798002143725928598) (lf 1153051261945249900) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 7986896951) (lf 1062963868517138492) (lf 7986896951) (lf 7986896951))) (node (node (lf 57728185999397) (lf 918844288233209928) (lf 57728185999397) (lf 57728185999397)) (node (lf 1144019870683611294) (lf 8265006128515753967656) (lf 1144019870683611294) (lf 1144019870683611294)) (node (lf 8657838161) (lf 1044913185855340558) (lf 8657838161) (lf 8657838161)) (lf 8658083905))) (node (node (node (lf 11208351879) (lf 3522875) (lf 11208351879) (lf 11208351879)) (node (lf 61026049810471) (lf 102266795671606) (lf 61026049810471) (lf 61026049810471)) (node (lf 8560262142083443769480) (lf 8265060181606887161914) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1049465172316979368) (lf 8707908128071660404772) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10134659219) (lf 3211631) (lf 10134659219) (lf 10134659219)) (node (lf 4094058517) (lf 7084306412609045069848) (lf 4094058517) (lf 4094058517)) (node (lf 132506252353737) (lf 1062972118612672548) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419363505) (lf 9445561724836340236336) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 6510092319) (lf 783709901133471768) (lf 6510092319) (lf 6510092319)) (node (lf 864792845495894168) (lf 6715389548831227346974) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 14564270233) (lf 8707610875103090622472) (lf 14564270233) (lf 14564270233)) (node (lf 70926621024313) (lf 9445831951809099235396) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 101716705222821) (lf 92369177608216) (lf 101716705222821) (lf 101716705222821)) (node (lf 581699) (lf 8264961094718503436332) (lf 581699) (lf 581699)) (node (lf 1876131) (lf 6789167512429386874900) (lf 1876131) (lf 1876131)) (lf 141303352131776)))) (node (node (node (node (lf 1204357) (lf 3490073) (lf 1204357) (lf 1204357)) (node (lf 90068884478223274941366282) (lf 109961766567966) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8412670172895966150788) (lf 7527136368864564609070) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852564517) (lf 1153002877057728532) (lf 7852564517) (lf 7852564517))) (node (node (lf 900803497552822404) (lf 3490125) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 131403384971407) (lf 113262583201856) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912724082885) (lf 131954281218112) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315497005) (lf 1062940778772791334) (lf 7315497005) (lf 7315497005))) (node (node (lf 12282175639) (lf 3539325) (lf 12282175639) (lf 12282175639)) (node (lf 31339772698647) (lf 7379517368183718068248) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704738771093) (lf 1062972119417978928) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577896691) (lf 1062947375842558002) (lf 16577896691) (lf 16577896691))) (node (node (lf 30239724216359) (lf 878307492130979886) (lf 30239724216359) (lf 30239724216359)) (node (lf 4362575917) (lf 1080969474288910366) (lf 4362575917) (lf 4362575917)) (node (lf 2056403) (lf 1152996279987961864) (lf 2056403) (lf 2056403)) (lf 8255348845))) (node (node (node (lf 4630585349) (lf 3309863) (lf 4630585349) (lf 4630585349)) (node (lf 59926672416811) (lf 116559507521576) (lf 59926672416811) (lf 59926672416811)) (node (lf 44535120437257) (lf 1144046258425413678) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274567) (lf 8781415881189735350308) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624500363) (lf 3424599) (lf 13624500363) (lf 13624500363)) (node (lf 97318524526761) (lf 16107798604) (lf 97318524526761) (lf 97318524526761)) (node (lf 100948774286038799349235726) (lf 9371954912317672259668) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13503584176538450182222) (lf 9445525692740786323498) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 101715094446217) (lf 12214362166) (lf 101715094446217) (lf 101715094446217)) (node (lf 16577388711) (lf 7379562404179991855128) (lf 16577388711) (lf 16577388711)) (node (lf 1777863) (lf 129757338239036) (lf 1777863) (lf 1777863)) (node (lf 134706416615636) (lf 8707908139066776682552) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 22542605918217) (lf 900825489529700416) (lf 22542605918217) (lf 22542605918217)) (node (lf 17114292407) (lf 7084333443002902364200) (lf 17114292407) (lf 17114292407)) (node (lf 14832804045) (lf 765690006005432334) (lf 14832804045) (lf 14832804045)) (lf 14093889002893308969054))) (node (node (node (lf 1543577607) (lf 3424565) (lf 1543577607) (lf 1543577607)) (node (lf 130304007577765) (lf 139649520484396) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912455598217) (lf 1080980471015964726) (lf 114912455598217) (lf 114912455598217)) (node (lf 13282128667113555558440) (lf 8707691955289546227748) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 113811198697611) (lf 3342691) (lf 113811198697611) (lf 113811198697611)) (node (lf 63225878470707) (lf 17047617662) (lf 63225878470707) (lf 63225878470707)) (node (lf 53331750412361) (lf 116008409333780) (lf 53331750412361) (lf 53331750412361)) (node (lf 8855513644349823500462) (lf 8707908131370195288106) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10671579275) (lf 15033983072) (lf 10671579275) (lf 10671579275)) (node (lf 8120639529) (lf 9371900836136794882072) (lf 8120639529) (lf 8120639529)) (node (lf 8120901717) (lf 6789041405042750504968) (lf 8120901717) (lf 8120901717)) (node (lf 16577880247) (lf 1062977062656868412) (lf 16577880247) (lf 16577880247))) (node (node (lf 57727649128457) (lf 131955087138892) (lf 57727649128457) (lf 57727649128457)) (node (lf 4362575929) (lf 900812292504485928) (lf 4362575929) (lf 4362575929)) (node (lf 1013431976714764496) (lf 1152999578522845198) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 8658034785))) (node (node (node (lf 7305658333200028598407) (lf 3522881) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11142328842871013425166) (lf 116560447045686) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 5167996939) (lf 9371900854828492554298) (lf 5167996939) (lf 5167996939)) (node (lf 7449976939) (lf 8781713118765142343716) (lf 7449976939) (lf 7449976939))) (node (node (lf 5704425491) (lf 3482023) (lf 5704425491) (lf 5704425491)) (node (lf 7852154901) (lf 756688308335345688) (lf 7852154901) (lf 7852154901)) (node (lf 1080987069898670280) (lf 116009617293350) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507057856689) (lf 1062946276330930224) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 303139) (lf 89620399194136) (lf 303139) (lf 303139)) (node (lf 11585104750433446281258) (lf 7379481342685233922078) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1007709) (lf 8707628889501600137224) (lf 1007709) (lf 1007709)) (node (lf 113643749955258445950812216) (lf 9445831971600308535400) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 128105521160357) (lf 102264782405656) (lf 128105521160357) (lf 128105521160357)) (node (lf 1663171) (lf 8264979109117012951084) (lf 1663171) (lf 1663171)) (node (lf 1892515) (lf 6789194534027151147028) (lf 1892515) (lf 1892515)) (lf 3252619)))) (node (node (node (node (lf 1204359) (lf 3490079) (lf 1204359) (lf 1204359)) (node (lf 102815948431499) (lf 123155906297886) (lf 102815948431499) (lf 102815948431499)) (node (lf 13893181639) (lf 1080969475362652206) (lf 13893181639) (lf 13893181639)) (node (lf 15638241477) (lf 6272640672762163413028) (lf 15638241477) (lf 15638241477))) (node (node (lf 1138699) (lf 3457359) (lf 1138699) (lf 1138699)) (node (lf 16040452239) (lf 12885884992) (lf 16040452239) (lf 16040452239)) (node (lf 121510062301381) (lf 1080976074177347656) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507057823949) (lf 8781695105466144456742) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 12282224791) (lf 3441023) (lf 12282224791) (lf 12282224791)) (node (lf 11437512781245968695334) (lf 8264961083723387158552) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 8117540287063797563540) (lf 101160640282680) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9224480056519836713138) (lf 9445777898717966041138) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 88859811120682653817520134) (lf 954870335600754742) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12953542839) (lf 8265060166213724373022) (lf 12953542839) (lf 12953542839)) (node (lf 2056347) (lf 9445777875628221857800) (lf 2056347) (lf 2056347)) (lf 7852630077))) (node (node (node (lf 1122437) (lf 3244331) (lf 1122437) (lf 1122437)) (node (lf 33538393350181) (lf 139649252048936) (lf 33538393350181) (lf 33538393350181)) (node (lf 99135754527527676485877828) (lf 1080966177364590646) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 6912794663) (lf 792723698397610020) (lf 6912794663) (lf 6912794663))) (node (node (lf 1679493) (lf 3440987) (lf 1679493) (lf 1679493)) (node (lf 132504104607919) (lf 123159127523406) (lf 132504104607919) (lf 132504104607919)) (node (lf 114912858267791) (lf 131956428701792) (lf 114912858267791) (lf 114912858267791)) (node (lf 13503584176538181550126) (lf 828755793951522858) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 828746454143238280) (lf 13087752250) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 3825655849) (lf 7527172385566955733016) (lf 3825655849) (lf 3825655849)) (node (lf 2023635) (lf 140746078969916) (lf 2023635) (lf 2023635)) (node (lf 134706416615636) (lf 9445831945212029468728) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 57727649128487) (lf 927848738507571264) (lf 57727649128487) (lf 57727649128487)) (node (lf 12282355871) (lf 783718702192640040) (lf 12282355871) (lf 12282355871)) (node (lf 778319) (lf 801718803024461838) (lf 778319) (lf 778319)) (lf 17249067247))) (node (node (node (lf 4764852231) (lf 3408183) (lf 4764852231) (lf 4764852231)) (node (lf 1433647) (lf 109962840309806) (lf 1433647) (lf 1433647)) (node (lf 128107668971721) (lf 9371954895824997842998) (lf 128107668971721) (lf 128107668971721)) (node (lf 132506789404873) (lf 936838887815741476) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 113811198828687) (lf 3309929) (lf 113811198828687) (lf 113811198828687)) (node (lf 1089971177395601554) (lf 6862900447727854010392) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 123709085573325) (lf 950352990869733412) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507192107241) (lf 9445795908718429044778) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14765211796) (lf 1335416) (lf 14765211796) (lf 14765211796)) (node (lf 66524816023577) (lf 1144046256949018648) (lf 66524816023577) (lf 66524816023577)) (node (lf 6510288921) (lf 6272631650169745866760) (lf 6510288921) (lf 6510288921)) (node (lf 1144050111280365750) (lf 1071986461069115452) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 92919941079177) (lf 131955624009812) (lf 92919941079177) (lf 92919941079177)) (node (lf 8657575985) (lf 1008898683561574440) (lf 8657575985) (lf 8657575985)) (node (lf 843877) (lf 9445831922122285285390) (lf 843877) (lf 843877)) (lf 141304358904033))) (node (node (node (lf 9740205152082650513412) (lf 3227973) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 131403519221931) (lf 139650191573046) (lf 131403519221931) (lf 131403519221931)) (node (lf 13758980235) (lf 1144046259230720058) (lf 13758980235) (lf 13758980235)) (node (lf 7181262891) (lf 6494019617145101828134) (lf 7181262891) (lf 7181262891))) (node (node (lf 14295408787) (lf 3408249) (lf 14295408787) (lf 14295408787)) (node (lf 3825508373) (lf 7600833261072361553944) (lf 3825508373) (lf 3825508373)) (node (lf 1745107) (lf 950357389318963242) (lf 1745107) (lf 1745107)) (node (lf 141303419314385) (lf 9002893910262034235440) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1368227) (lf 878296495940796446) (lf 1368227) (lf 1368227)) (node (lf 16845856947) (lf 7600878300367170224158) (lf 16845856947) (lf 16845856947)) (node (lf 1007691) (lf 9445525674049088651272) (lf 1007691) (lf 1007691)) (lf 2056315)) (node (node (lf 128104984289417) (lf 113259898847256) (lf 128104984289417) (lf 128104984289417)) (node (lf 97926681115941660810297348) (lf 1080980470344876076) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990851) (lf 801722101559345172) (lf 1990851) (lf 1990851)) (lf 3178761)))) (node (node (node (node (lf 1335435) (lf 3178789) (lf 1335435) (lf 1335435)) (node (lf 6862972516324592599178) (lf 94569274638376) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893165191) (lf 8265096203806836424750) (lf 13893165191) (lf 13893165191)) (node (lf 15906676901) (lf 8781397866791225835556) (lf 15906676901) (lf 15906676901))) (node (node (lf 5033517067) (lf 3375445) (lf 5033517067) (lf 5033517067)) (node (lf 35737416622121) (lf 116561655005256) (lf 35737416622121) (lf 35737416622121)) (node (lf 14832738501) (lf 1144046260170244168) (lf 14832738501) (lf 14832738501)) (node (lf 1080994218402152620) (lf 6567833617236861780010) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1677893641) (lf 10939990040) (lf 1677893641) (lf 1677893641)) (node (lf 101717107957927) (lf 7379535382582227583000) (lf 101717107957927) (lf 101717107957927)) (node (lf 729159) (lf 116011630624828) (lf 729159) (lf 729159)) (node (lf 958579) (lf 936849882932019256) (lf 958579) (lf 958579))) (node (node (lf 6715398561535624495238) (lf 1144021519950659638) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12953510063) (lf 1080980469405351966) (lf 12953510063) (lf 12953510063)) (node (lf 6510321741) (lf 666610814203101198) (lf 6510321741) (lf 6510321741)) (lf 14020102023849020457020))) (node (node (node (lf 1220741) (lf 3359023) (lf 1220741) (lf 1220741)) (node (lf 11068532865974057410602) (lf 105564659515436) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 114912455614661) (lf 9371810780636921724982) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257831) (lf 9002803831672416895012) (lf 15638257831) (lf 15638257831))) (node (node (lf 43432789794827) (lf 3408225) (lf 43432789794827) (lf 43432789794827)) (node (lf 132504104607913) (lf 123159530176596) (lf 132504104607913) (lf 132504104607913)) (node (lf 8781650092566125297862) (lf 950352988990685192) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203907735783) (lf 882798990016872490) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 972878684850667656) (lf 13423370312) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 35737953558553) (lf 8265060162915189489688) (lf 35737953558553) (lf 35737953558553)) (node (lf 1826967) (lf 1062965523690389572) (lf 1826967) (lf 1826967)) (node (lf 8523817079) (lf 1071964470836232252) (lf 8523817079) (lf 8523817079))) (node (node (lf 31339370061861) (lf 131954483134528) (lf 31339370061861) (lf 31339370061861)) (node (lf 864793395251757214) (lf 7084387486198430908456) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 1827023) (lf 7231952417295469838350) (lf 1827023) (lf 1827023)) (lf 9445881521099734106334))) (node (node (node (lf 10134560903) (lf 3359035) (lf 10134560903) (lf 10134560903)) (node (lf 26941189316623) (lf 123156980039726) (lf 26941189316623) (lf 26941189316623)) (node (lf 8560262142083443769540) (lf 7822284280641524072506) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789159081) (lf 1098968476816998436) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 927837191354310794) (lf 3244397) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 3825623077) (lf 8264852997332330070040) (lf 3825623077) (lf 3825623077)) (node (lf 132506252353743) (lf 1004400584444756004) (lf 132506252353743) (lf 132506252353743)) (node (lf 141303419363561) (lf 9002812845468741419056) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10671546511) (lf 17046683715) (lf 10671546511) (lf 10671546511)) (node (lf 106115288604825) (lf 7379454321087469649950) (lf 106115288604825) (lf 106115288604825)) (node (lf 14564368585) (lf 8781388844198808289288) (lf 14564368585) (lf 14564368585)) (node (lf 66528440295481) (lf 1153052355081388092) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 128104984289447) (lf 123158389522528) (lf 128104984289447) (lf 128104984289447)) (node (lf 17248559281) (lf 7527055302971760164908) (lf 17248559281) (lf 17248559281)) (node (lf 1892581) (lf 9002749779680795328532) (lf 1892581) (lf 1892581)) (lf 141304291786976))) (node (node (node (lf 92919001325703) (lf 3375433) (lf 92919001325703) (lf 92919001325703)) (node (lf 11879702671) (lf 113262180548666) (lf 11879702671) (lf 11879702671)) (node (lf 1679437) (lf 9371846814931498893376) (lf 1679437) (lf 1679437)) (node (lf 15906726059) (lf 8707655927592038826022) (lf 15906726059) (lf 15906726059))) (node (node (lf 14295408773) (lf 3539321) (lf 14295408773) (lf 14295408773)) (node (lf 7852236837) (lf 774702706844860440) (lf 7852236837) (lf 7852236837)) (node (lf 1744981) (lf 950367284923760682) (lf 1744981) (lf 1744981)) (node (lf 9445818464107210014928) (lf 9003074054247129382960) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 88255274378863047984037892) (lf 1008913529518686238) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 138001260109995) (lf 7379535385880762466334) (lf 138001260109995) (lf 138001260109995)) (node (lf 1810643) (lf 8781478916191355863048) (lf 1810643) (lf 1810643)) (lf 8523833459)) (node (node (lf 8560081976655523119240) (lf 10201530392) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 125908377215173) (lf 9371954890327439704108) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315726437) (lf 828743699323617300) (lf 7315726437) (lf 7315726437)) (lf 3326217))))))
set_option maxRecDepth 524288 in
private def p36999 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ea87bc4f30e46142287ac41f012143ce25c80dea1e3195447b50ef8e521dba876c73f212d3f8e27b8fe2a1d70c64874c37110ae439e4848860a1cb13cc1f98504a1c71de485250e1806e02ea86fd031063121564898854a16716b40a285c3021615947d785d107ba42cc0ab50a78b62429a86ec76f206340c442a50dba15223d2455c913115614a286cc74d0ea217ea7f0c4f71fc1435e2de84e70ac61732437c87110dd43560768156a1a7246444bc8ef112d4346392876e9f071d0c19d8f82a19f13ec2cc50cd8c7e1992865c5ab09ca173228cc4f70a3120664388818a1930bfc724485991f62162863c6c3097d43163c287830bf5430e27d87830e2d43061348ef08a2b0fec28a50bf8c261a7a85ec4f70a29230e46288c2a177045404ac41b0a8d024e049800b012942e63be83870f3942de35d86bf0bf542d619c8318a16704fc050805d214142c62d6815690bb21c442e508d87224232857d093114142b633f8222a15722f4854c9131221429e07d8156a14b16e43a487aaa1471d2484b50a181f203d4013509f882e119a84ec909120d228e451879d11f6242a183c2cb060d426e45088819212220284cc8fb1145425e2dc87790f8e42343d59095920e424e4848914a12318e43df4817918a205a847c8c3118a23f2846c7c721171de43ce46a78b7a1a9a0bfc03502fd42262af85b10a2d421e2d783fb0a2d3f3e05282891f9d421603b8829905224043fb50838c8a190c2a350818d0a1b3283fc6010ec2193283ed05d0e2600942fd503982ee191481c507b8bea17a403081a2901f231440750798c26198a83bc6150cc541d62f58730a0e717c4398503f8cfe029481f5013a0262082836c63f20d941c605685989fb702947ed504182f64102837c5e30cc541b603381a6a0d71bbc309863f03be198a471c17b11c541a63db87e0a0cf19d41348099041d419613d863f03be4052831c0e905a705ec16950618132099410745198b52146282dc0a920b5417e05280baa0bb05ec38982d690f322ec43c505b84ea088a82cc6130d39415e806881ea0ab178c2f886a4a0a712542518598a0a3186c398504f8c2a1cc2826c4930b31412e1ed827f058d41261218224a08f106c013504587ca140c1fb504382f617a42f881a7002e0b6a820c015003a069c2f582daa07f092c1124fff8c2a3ffa81ec55f0a8d40ee30a8664a07301b40d24fa9808e3ea281bc0a101b140d642288d591e62352819c6191fe540c648988f4a05f20dc3f78fc6a05b17c436647e98fd20022815c28700ce088c2f481a6a03318e436f9018854720a448088410545057e0af80d8a0531a1c2cc502791e6237a812c2291fe5408e41982aa881f0fac250840ea0430f94306850307f13de60ba8f7890230c741b047f58fea20420c4c1750c32062280fc175031140761f5840ea03701b42a350198f6e1b3280bd01311b9405603381a2a027240c4215011833e068400a85e9044d403e311818582ea06127e4c1751f91238e0748fdc8fe71fcc471500d920220a20c1c1750305402e1238ff8830708a40c1500982ea0124312818891d705d43118041031120b638587348fdf1fbc41648cf8bba1fcc467481b91d6206a803c6730419401634e90038cf619f42cc48339052240442047eb90661fac800c841054d062e0ba86230e26062c00782d69fff1c4c3984835920620d27fdc1d31ff53f9e0e9817504e23ff40c385df0bc23f9a7fec00b001a068c2f482229ff709347fcc175030701040c14ff78c463fca7fac17503153fce0ba804103153fc61f580490c4a102a7f7c3eb009218942064fed82ea18640c24feb920220ca7f4c561027d3f9e0d1801504453f962b384669fc7157c7f0c5b10a313f7e47988769fbb1c4c16c4fdb84e6087a7ecc17503053f5e0ba80490c4a061a7eac8df104723cc4114fd38d1202bc1124fd18cfe1a92465c7ef119617727e7c68504453f363488fcb9066240446d4fc985a60b5400785e303151a9e2d4855d0b9d1a8e35185e10d4d3f1e0b9805504ca0652409c9131025038631c866081bf037c00a80e09f8b2a8c55784cb15713f0e1aa834106ae2b927e0c7c30fa232427dfc17b028e052c16c4fbd8e5a2b0a7ddc0510c6206527dcc52d0a5605247dbc0af0b313ed63898b918c2a1cba5b1c0a90cfe089a436c8f911f621b2335c66b1721221647788848cd72d8c3258baa8cd319ac2ef86689f671bf41634fb18b7a13dc2ae85469f5f05140b04f938b7e3e4a7d6c17102de05cc70b4fab86ea0b6c2f882268f131a1c11144698f161e242fd446388d214bc2314fa987d6144c310840e9f4f05d4312818a8d031a0c34085989f4b159c09e4fa3828e05240134fa18ace04fa7cfc8bf0cab242445046538caa175c3294f9d88da122a7cdc47b098d3e660ba817704013e5e2e085470f7216627cac5bf082e11cc26a84c09f27105c2624f91882e16f426d84c09f1f16f427085ab0b993e3623984a48da71a1411346d18da617a43684f8b8ea60f120a0c21f0446052c34386890b3104de0a08533026d3e2631586750d653e1e14a81a69f0b18543304f8385960c627c0c55b068e1dba2b5ca971592059c50d451d89e614742b585089eff3dfc1a5833918793dfe59a833516353df605180a70b313dee2fa85e11ef301140c54f7781d20b5a7bac16f02fd) (ReplayFast.packedGroup 6 0x22b28dcc87d11f946de08390e30e9246d629489169f0b185483a8f8490cf0dc4433890ea3671c4439851b186761dba8d7c417097d46b6087813ea35701fc0868138a3531b0c3df51a788da22b28d2c5310a8a04e28d1c04308114686021862108193ff62098ffc90e3019c438519f8b663e8c0ab4f8d89b23e328cec6252039466e0858faea33315fc0ab51978a8a04fa8cac10b027d464e086913aa32301840fe518f86a21dba8b4c5df22d146368818508a317010c2055189a2421e628c3c0a10175461648a86550a11458e26e9162a307045c7d746718ce21fc28c0c5a501e21cb4284517f807a023a8bec05d011d02560328094a2f7149c3b75179894a010c20651778aee1ea28bacf7d01753e9e2ae8fa6a2e711e435e84bea2e319bc2ff864f0d2222ec469516f8ef21cfc3d4516da14a436c7c0516b8c2a3e148b4c5eb0e5d10f621e909ba13614128b3c0370176005404751658d0212f423e5163882e13028b0c413095d457e45888d2a2bb00f4204515b8c361a7a089c119022545663bc87989f3f3e7c2825157911a2292892c8551f05434e2ce9124896312c486987aca0fb41f47d748a18b460fcc4508506a2ab22bc48d4881886e220424451538222009a8a8c73f229f1de43d5514d82c205441e0514b8c42102a878d0f10a091ce623984be8e671ce42f18732a29316b42e751479eea404c1565145882611b425751438c0a3dd28a0c59d0f9e449639185c91f3e142288bc11101d5431e455889ea17719040d3507d817a12ba830c6550a0d1fc63f888b2a0931e043d5502b8c2e102a808c7cf200f1c8c7c04ffd88da12b27edc41d21893eee01c803d0a2d3eae03185469f4f16a42e64f878d1a1e62089c113004d244e24484ad11222222484c5a1222d05060bc814092071d24883490182f641f247dc0411f4d23e60bd8faa91e70c0489248f189ba431a150c2a1149505fe308817e91df170c85d48ed82f24042472c179205523761218fda91b305e482448cd82e24182464c1bd1f75231e0b99006918b05e47fe419182e20642438c1771f0d06560b88194833305c40cc419382e2064a107c173041d082e0b9820a842305cc108420d82e60832109c17304250fd61f283f487ef0f941fb43f987ca0fe2285c4f30a1512be2db84ae8a1313cc284450589e614122e4c5b50b911eae2dc87aa82b716ec0ad47ad8b721eb23d4c5b90f511ec62dc87b0896316dc25844ad8b6e12b2433c87110cd214e4388852915f2314457487d918a21f2004c8f300111fee47987fa9163240c4584875920621d2410c903104122ee48188dc911b23bc446452991f614a245cc8fb11f1213e47d884e8e1b242438648879212221a445c90911152136484884c907b242441e48ad922622b242fc91310bd20fe489883e90d321a447648b790d2236244ec869113921ee434887a88e322ec238481d91762072403c8bb100d1ff645d87fc8bbb24042ee4415920210523f4c9010fd122d648088e490032404400470d91e21c322eec8c70bb922ce46685dc916323242ee457d916e15f2457c8b90af922b6459857c910f22d42be4529915e14a243ec8b10a511fb6456852888e3221c238441590fa1052004c7ed001144fe318819782e2065a89ec375044217c410f801d05b114562af85af0a291ebe2dc87ae9f031d0c7c050918b824242844c4f7211140860199020a0db05dc836506782e6419a82dc17920b540560bb90149f9f05e47e74faf8b863eba5b1c17916c53f760bd8fdc8f1305e43c44f9b8b7e3e6a369c1790da5101e1f58406881b0fac206471789f61c5a075c4fd01d5061e0ba8186834b05dc0d241a782ee069a10fc179043d174e2de85d28b9f16f42e745cd8b7a17320d1c177034506860bb81a0833f05dc0cf451b89ee146a28bc4f70a2d11f61f7847c88130fac204440b87d6102a260c5bf098117562de85d488430fb4210422782f2089a110c179044108960bc8224844705e411144c38b7e130a25fc5bf097d13162df84c4898f16fc26347bf8b821efa16cc17b05b10b6e0bd82da85af05ec16b42d582f60b527bbc17b1eed05862e1816089c3158c27050c38e9a430a81fc179207d41960bb90649fa705e47e94fe784823f9a7c7c5631f1d44ee01390a1021204e289cc5ad0ba316f42b185d0a26f16b42de856309ce173a89ac58302ad44ce20c8546a263005c080512fa1b61dba896c037011944ae2d087790e7e445a848c751212144a62a2813aa24f16fc20b8546a24b0bec1818e4aa04f11242a344e18b7a138243bd02710ed448e486888f918a223a890c8a71219432e2de90ca91032204445511f831e3a52450d09b086d203645085271212203409344e18b5613842e751178aaa1f3c88b511d868a1d0c3b7511b920e1e7288cc5ab09ae129288bd0ff0f39445647b876a90db21b41ec511390de0f62441c8fb110544463b9910f91ea244648985b912221eaa849c7812149218684988608a0f13cc283510d8b7a17423f8c00911761fc2885c1d11ac1431e20b90c6a213150c09c48a7918a229a6b4c5bd0aca17426afcd931abe06c46b4489192262242856c1792159145627b8514a10f13dc8435107831e0c6a882c4dd1f2543fe3b78907a1fe241a881d0f10edd44062398598a1ff242447b50fd8efa1c9487dc38b0f3943e607d810f0ac2)) (q (ReplayFast.packedGroup 6 0x21448f8842b01da29c42ce87290a124264485859d0f9e43f40b28b0ca3e33a6c626485186be47ec2158b4d0e660d64612906301da0ccc3a1885123e247fc3e785a11866059459251ff98d64804392838b1e2147c619987430e46169428488a910a6482c3e78307150521463a1842b10a22c465ce8b8311431f3c2d08c3290a31d0c2d28723241614243e788a9170a214c1834771a3f61dc43ed835f0b5a44342a48b4d06b2309407688a114121c945058333060e21444538a1523022792450c5ad0ee21f6c2e891fb0e4a44342a4873306b2309483180ed06662c4445091ff071647c28ffca8116271d0c08185bb0e4a109c53d48a194de299c08185bb0e4a44342a485d3099217442d291812132242c53590fd084e14943ad8a73114247e45364b118b7647ec39287710fb60d7c2d6910d0a923094076835923fe2c5458684f30b4a1df40a18509113e22b458c8ceb23f22c4c2368b10a3ff47ec39287710fb60d7c2d6910d0a923094076833313f227bc2d291fea40b1d0c905520198d60b2c62651fb86b229d46128a87059647ea8fec68f0f3d47ee3998359184a418c561838b0e5a3c425a6c3a90ee1202e8fe83068ee330941af83590ee2418c0768333169a202c561484b860e31ca405c72d23ed1dc661280ed06b20ccc3b8880b0e4a1f0c8fd8a770f8616b43e0910d0a92169428488a910a60c1c544480b984a03b41af83590666480439f920b101648142ad8b150e4a212a902c33301da48048fac73f221d30ce39291f490170ccc076873f241630941ac920518651dc61ac8c2506be03b4199842b246a1dc4405874324024824902c779184a48123b8c35906be03b4612923508560ccc9008771240f1c941c5912aa40b1c9490247718e7e1dc48498917117243423b8c771240e313291ac333246e1f0c3e7923518ad48de3e187cf18e948d621587c30f9e32bc5a98725060e47f48c051d3845608e411b8ec4823708c41198eee81cf039c08d5131801644c261cc0451693188c7fa48ff801a0074080480b98721cfc40547f5820e3e0a3b8c729189910ae2aa8b48884f13cc213889f1152195445587f511ee049c2158770901730d46198c390e52488228ec0472039142e3a48b1a884f13cc28e850b084e049c40587f5115623fc8e94427884e10cc45588f50ee142ae85585c8a467041c0828ae09693153c2ad8b48a463168c284522f88ae11142a3522d8c7a18ec2a3522b8d960a62913d227098148a62ce8508a44f0a5c25f52258c461cd2911cb6b02ca2bfa910c7c9242505ce0b9822b02fd483611882371d5d4326906922121923c4a910c2e905da3982906ce75241a3d82488c9110b91487e30f82531fe948762e185c10791485639f9214a42716748c64c25873a30941af80ed06b248745688ac313fe1694909521d86be0f7401f810101d200741cc873307b60e6c00b839d184a03b406c83330e4a3d847818f1b1bae0b9473a81d51d3a097c53289eb14ba1cfc2ad9208a437153c90cc7290b4646326a3cd470f2e3532283c3f30a0d485e890908aa4272b0c7de921314e948563a18a76a42715448c290e2a4231de4392916c969f48440b2910f169d48465d1910f8e4a423e3bc910e9d372c540b28b7898a31cfc3a18c509c7f1dbc84785c89b4f1cfc3a18b1c9a2b1cfc3a18c5699bf27fc50d8165159130960aa835f029600fc08080e909fa007400b839d07320f6c1cd87c101da0d6419987331a2a337c1c087771b4e1f0c3e780bb01b230945ff91f91801309639283951de63b246e68e3f04b6309271fc3950e4a153c2d2850911524264429890b061208e43d04d1581b234546d3cad10f821f142dc8ac314ea27fc5668ac909e615448c081050e92174c86b889f09be2a944558413157534563e087250f861f3c68a8dcd159e28745328acb0186174c26f8abc9a2b1f0c39287951d36369c1728edf1e32092c68a8a649b4f38fc7388da7049638c412d8a649d37075412382531d363b5477f825914c936e61f98f9c9a2b36e412d8eb49a27026412d820a99d7137c2e94cdf844605047bd8cdf1a6a338c1768d1299bf33ac68a82ff19bd33ae17482e519d5483e12590aca41b0b9478d51f3843217ea5a6c733169a1cb48f9485d90ba2472887d10f0edd482e2a792098e46481e2d2918ca40b1cfc076835f0666212c592910f1f01480e01f810090970c1c84990a9109548069008b4f18a231bc3928f81060e214c47f52018a9e1c8c2d2918d0a121d0c84c8c39121643f28ffc3070a1247f64538850a3f71f0c56251f989ca174a8fbc551230222a44298a75150e0c1e1c58306a26b165c89a51f396560e2c8f951f5a1fe43f28f9cb1b23e30b2c78851ef906a210a8f6c41709ba119a8f5c08b06ba043c7d04401880203fc84451d9a3b2117a8f4c7f30d21244648888bc96cf0d1c5b351e78c7e069a168c2d10e6d4796006808e91cb02a447251e38d0a0a2411151e185c20dc28efc0a50445477626c84c2a3b7018489651d9807a40728ebc3ef0b31463e392918ea3ab1f1460151d3884a1dc28e8c6c3097d473e39690faa39b43143df50fb8efa43ea8e5c27d0d9d47262d98598a38f070477351c590f6209a8e1c56522ad470630e840aa37f1d0c19d8770829f053c0668160a37b10842a351578b5a44327cec5a31f3a455c28251bb8efa) (q (ReplayFast.packedGroup 6 0x1e446974d459a8e1e543c98d448a7f1f143e18bd68a7b14f42e0853f0b860cc41e340e3850e038a954c05125294a9e32081a2a54b210c15352a380a2065a950c5bf0b860284942529f8cea083a94ec62b0c9d4a6e1ba83c2a533015413592948e1b1c343f65297824a01d294ac63303294a4e04c91eea52302a4369528f80ee4a363fd8844a5170654944c64f250f22dc418528580ba036a941ca03146205944f352818c824052071c5bf0b8602a403380e2862f0bcc17b8e5e862b0c5c293831481cf04a4073527f81520a1c111527d805a3dd293dc06d00ce130293ccfd50d2147be33a825d054e47bc107527580aa49d293bc28f044549d6318927384be0a9c4198194a4e3175c2ed8690a4df01dc43d87fe9beb49bc6fa82fd1c8549be17382e51bb51eb635687aca4db104c26784aea4d7159409d52698cf21a728a8c7c322a1499e2a984cf0b9149962a985a10b91147e48c891b112e230c256851f0b91498e0528226a4c300f430b845508152b961a7833b06a22b9292fc2770445497607d8516a4b7108c3304e3b9c763b0c72c822b1dd938ee71d822d046e38aa71dce3b04623a9a92cc68523bd495e36184e90e11495607482da9da33b441188e6ca4a706c40db8e36a4a31b5c83c524f831e287a926c01900364362925c28903414926541924793de49160b28a0aa487015c1b2524184ee3c6e34282209e2f07a47ec4f1598e60b2c62a4f0d9e1a3c5472382fb1bb13c5617c82f71bf53c367858df50606390a783cf071e1a3c6c3b28f169e0f490478a87631e0d49063b387611e1548fe30f818490e31904438523d8b5215748864da78c761d5a285c7a51b4e142a8f6c65f23d948ee39f9048a473167c2e452378bce17e439852358bca17dc398523381a60334013522189d2487e38484b90e01457e8af864ea40301140248516a3ff16c485e51bf8b622d32843c7310c42145a808c65f08cd1ea63e187790ede436c3d44f83a106069a74dc4ef18a213b2637c47b004d31462af9086969f157c2334b1d8bd21982586c03f0086145a4b3c85b0c2607fa42dc041243d214e3be879c90a3028406e484b89ba1b0c38348178bc60b523f4c64f0ee322dc4134415828a16cc0ab43058f02244202bc84b10a61674428872906be0c1421583590666015c1cd839d082a03c40b28509169e31bc5be441580ae0e7442888530e520d7c182842b10960d641998da70f9e484c20a910f16391056199876f11ea21541ce839b07ba105457181070e660c641738f60882b0ccc887405787ba212c429859d10a20d7c182842b0ee20d641998c5100ae369c3e78415221e2cb220acda71865015e1ac8771060a212c428835f0856214c1ee8c510e520ea41d38057082a2c32317c5f10e69105639987cf07163d8202bc59d0e520ccc3a1841500ae1f3c90944158e862b5c3e78c3280af06a44f7810701de03cc3a1859d0e5213cc2da87f5102e215c42d88550caa21f447a850507ce015c8df8603084a18bc32788d1082a030c05f89670fd131be32a88f72021314639480f10e661f3c70a4b4f8e7e4882429c35f060a2144425835908560ccc5a7839d0752214a5a7c33318a23a6c3e785a118662d3c6374e9b98a20ccc3e4910e969f0e6c5a74b15820e2c46849885d1f05214e74d87430b421f3c2158b1102ca2c545928743186521465618851060a0d7c1cd8cde90a31dc41af872d0e6627fc07891ff150d212e182835f06b221441998c5516a2337c656855101e21cb48c088a910a60e6c4254851860a214455f5153a38a0fd2428c359060a29c48a980f10ee20c1442883330e86482c3e18a83060a47e61ce8aca90a31ccc42851f78a62119288bc14d222d3ace759822b1db929760a1838b0efa297240bc1070fea050c42d881702b5454e1af830513f543a63b789070f45334e327807716271ff446b4ae1897213b256ac11522a5297616590e90fe925c62a7855916751dce8dc877292db1f0c56748af8d8a1c023d0c5ab23f11d2e2b184e70ba9109e20991b8860b0d641af877115aa0c143a584270e660b2c39485ad169a0e2c3d04427a3e216b45a683330e66153c27987430e52109c56b85bb020e25b43b788f511ee42a4455865521c62cb43ed85d30ba22c7c457841309ae2c8a4b6c7290a9e13cc3e085d116522c7c67591f9164622bc20990c6884f1ca42a7874301e20414669920b084e1f042e88b1316fd22be2d291810a0a2c7c1f98b2090cb051c23e85988e971dc48f8874b14291e860ab8f11028e0b4a3a5c3dd0b5a1dc45a68a8115aa041c182874306660b2c18c8859122e1d2c56287810f8642923a5c143020e1d0c19982cb0632216c40b815b0b5a0e9c52e80c3156a33ac560430595860d7c1ac877115aa1cb42d68333169a47c418280f123ed19c6169814702ad0c16279923312e225b45958ae10596050c2dd85a50e5a1df41c5837110c6219442f884f10b2205c4578905060e0c1418a831902b61e8407980ef0e8e1d2c04d80550c1619c28ffc38b1c192b561ac8a7515aa0d6453751fb8b4e30ca8f8c5ad184b05140ab4ad58ee216b456a8b4d8296055a56ac7710e660d64533885106be0d644f6485187161ca40788e0c8ee31dc45a691fb184a0d7c1ac842b10a247c48ff8b7315aa2dec2d287cf2302448487e51ff86b20d7c61291fb169a) (ReplayFast.packedGroup 6 0x45629c7c16513d94d06347848ca21f13749a04c5398a6443c54a538781da4e1a887d38f0e860ea41cd939718e232e419d8b110a46443a9cbc3a9271e1d0c19d85550e4a1dbc47a90a922a22b3a62cc73f18b14e563948f9ea71f0e845394cab8ef22442629ca9526fa28645638c5306b643e439287330b4e4e3c3ef8f370aaa32ac8f5834f14654e3e1d18c5299572b047cf8aa298a711fc9c7939518a632e468a833b221e153c9c68caaa72b15549c9538d81f64e329c9cacf242a29cc9c8c33b221d4e3e9c78ac6a3631d0c8d8538f8aaa1c941ce87f4a71b49742d8856126724c4c85380430c424d7c398933f0bf23e8a9c5c1dd0eeb01840484483a13a19542d3854f0e46141424187749f3f13441f98f9f0b914df69be8a18a713188c3985315a62a2412241c4830f3146161238ff28f572a145678ac10e7e1e0439491850f551fd65398a8506761fd258aca73150a2c54567538794e62b0490a833b24354e162688aa2a707158499c538184120dca9bfc35106762c629becac726f705944fe537981f64d7c9bbcfbb02714dd61c887250f394dce005800d01b14dc62b184db213d4dbe07b80ff004d4db64838798a6d705e40528026a6d3196432e90c4a407480c0ab53679c7a046c7544e719daa3d641188e70987f1d0c39f8c3e9b4b37246d282311b6148ae2f781790bea48aa9b2ceb90eca3b529b1c2250bc23fd29b0c3ed09f2151a432c01d09fa2192878c54f21e14d7e92e856122964ce28c9c53323254d762f085e90ccd03ae08480eaa6b714ac29c813aa25314c48945359821a01ba198c17b02ee0cc29abc53709f60b6419851098a5e44229aad355079e0f4c77a53559dce0f44794535388ce118430b901ca6a316c42b0933ca69f01749a6c03701214d2e2b381390276022c1b0534994e2059c5045343a68640f29a3ca1502ce2afa877c54f21dd4d162b3925d01f6113c09c53438ace497407d84430271426e48a90e706e1221e88685cf09ce1f823bac4f30b46221a21bc5590b4e0fcc391807da13610da03dc07b000201f23b6c76d0a421dd29a0c6c7235d4cd639f85a70e4a0e4484b51bb8e860d0499a50f1a1e21dd286ec14323751fd63a190dd0fe942962a790a4a67f04340408138a67b497499c8621161a102a99dc21b042a02ea99cc0fb1fc14cde1c393368c5f178431753378e7e168c3919096a66b435490553338ac6136c2e7533187221c9487f532f8b4e0fcc88152198ab603c490c532d8b4e1c8c1f990b922421412995d15114ed15ce2dc90a9115615cc99245078b46141a994c9e502ce27ea93ac1b724e91ea639f87a8a2cb16048b250d38aaa434a088c11102c10c5e17d8316823708ac08d447187d211c2993c7cb247546262ce918886df1de41b751db83ba476a928c63924a1492e320924a81cf017c073525f8d0a497a78bc03b1e2d25c62ad8970a30315448c048f18b8223c20bfc16f02fd23760bc88dc8f4715743d1526b86b6043c93553258e7e1eaa637c4c50986107c637503d89ee40f2881c72322061412256c4cf082612b28b2c0ab22c943fe39f90ff2115108603184430841244e2368912a64705440b0531187d617dc2f285b126214c863e987cf13814c7e98f932105ea0bfc72753219e463d6417c8e5aa63f3ccc73882f11eb1228e39688a2a63b152c2d287230f9e228e45185089313273c3478988a6371cb44a35319922a42743cc525d8b62497298bd09d211544661f583ef22311dae3b588f5262b42a48a84e1f8aba16a485e4d9387d617dc2f2855d0b524c426afcd931abe06f40e48e1ea6270fac2fb85e50ac24c4639890bca61f1e342cc530d81721a72852c72321494c2e18b930985ce3c9a983cf0d1c060b7c6ef53058d9a131a74bc1e9030d39a64a781651245364e6c98e97035e39a2981c3790b314c061cf8364a5ff498c12a52fd80ae0afc1f152fb857a0f8a978c75325e14be67748dc304b63afa92ec56124b94bde0a28598a5eb0fbc1f691d0a5e707ac7f652f1821e151a977cff50572407a976c9b307e626e296cc9d3139a0fcc4ed48d9814a236293bd2690d3a19ec3df51898a961722852c5a5231214223d1c5a90a2d0dbe3e390a486db0dbc2bd836c8f371e6c2b787a2a28329140618a3899fb15548a04cf581521a1493b4cdd881a129266cccdd19ea33f411b8cd899eb08b496c4cdd9a1633741188cf4a41f02949078399207d4bae30a8666a5af002c687c0150175339e96b8ce7046e08f46874ce799ba08ec673440f8086187420752e982ca2802973c63f03a618640c3800b03454b9665b87c519794b8e052920ea5c305ec0bc83808e2f1c5c2fd4d059a0a33f41198d2e9a0b08c411e8d04a4e7015493948c982e2232296fc06101194b762f48222a5b71dc432652d98456338a96bcd2f1a1608e467152d583c61c0a969c0a5043d4b4619092cf8c7e0682966c61903e200ec0c352bd83ca4af2965c8b511a14b2641287fd00e94b1e03b92c58ffa2092961c1f70df60b22960c4a91571211e42382a8a57f18fc0d24b8d80c2017414c4b89971a0fcc5c452bd8c7e01840d252bb8ce6083a7e5cfcb20cd4ae632081a0a56f019c0cf52b58cde1a42959c4a91f114ac63e18c28a55f338c68581ab19e14ab601c8090a55701840d14d4780c2067a6a2c63f034534d66a28d351a7a)))) (q (q (ReplayFast.packedGroup 6 0x375c74e81b511ff097c510488f879605645bc85ad0fba44342958b290eee33ac5f885bd0e4a3d840ac88ff2262490c06d8dd707b60e7c7818141228208b476c477797e20f2c0ac8b790eee2d2c44787db07c60ae41d1872515da3cda447cb290eee03b45f4888f079605645bc8777169630025f4c3cb02b22de45a58b18911f0f2c0ac8b790eee223c5a5c7dd25f51dde5948bf1079605645bc80ed08fe30dc35187770fb60e8c1ce8be9189e1c8c5fb8b4b0d1e0d1c79a4c4f88fe1a8c79b8f71068e1a3c57e47778e4a2ca401f810101da2ca461b803f01d21dda58ac5a7162a1c8c5fb8c6d272e32ca61bcbf1079605645bc85ad0fba33ac2e983e3056e1bd437d8dc1186e1d947aa87971ed930de0ac80df1ee24e4c6eb4c01872e4dfa5f8cb290e652fa65f4877d186d2c66567873f24162b023bbc47f162a052c82f8381072e1ddc58c93b2962b169c2dd8b15189e1a3c5f881431801313e58a90a5024232ca5f4cc4f273e2fa29d9cb4b15fa4e7e34790a49b83056406f8f351b824e4e3479140a6331c443c652198b5a16f48ba50738bc241ca594c3cb02b22de491e87dd0fb6223c4fe855b072e4e4a447cacf09022a12427c88f20a1049e02e808c82431de498c4119824e046409085ad00ae0ccc5a683650746213c2d38b29159e1cfc240921918d904869d981270b5a2d3408c884f273e04843ed83a30e4a4dfc79b41218b4e1c945948121049a0d449dd539f8b5a2d341f187db27713006600939f17ed4ee642793b90b4e1c94594835123ea380c0788cb2a777380c9d8cf2705fa3942090c47f0d461c942d38b292762384c0908f32a773153c2ad8b4a98b31d0c62c53b78e7e4cba9dac24f0d454ece08c8732a2db090c82f4c77868e29c208cc1270aba14643d186210d4e48f43ed9311237e16f42d884f708fe055c586918b087e046258cca7322da2b3a576c35115da0d1458c4b158efa1de463b41198c42213c39885f90e1e3e8c2a3811916292ca6594939d16ad4ec63478c0109022fc2093c3cb02b2049a98cd31922a14ebe12886a2a72314b42cc534194ba29c286ec5c11fa602942cc87850449352638993889673186c30e851a911f178c2f8869c909f0f2c0ac8b79226e1f7491e89710b5a174c2648b4d19d61ccc3928e15109e0ccc02b92430126367408f83a323ea2802427c72507c60af439989710b4e352470a8f370242213c482890d111e229c59c846d168a4d045794b458b76437259ccb4521ca2ce2843c54f23e9310652e8bc096ef1c942d385bb186a421c62681430efa43f4279854f120a243445688a716ee14141f98c4096f3049c5bc8a168f5f11b426686ad0a3e1eba878c41b08cd2de68788b79272215541ce8ae3067647d29c8cb79272215541a391f496f315542cf8b7915ae1d0c19d8c3296f31d0c2cf8b78a73719fc11050f193ca43c41cb8a08a7230e7450e50f18b3e43c439f8b798aaa0d445bc50f1a7362822093c127272243c29d2c4cd24714e469d285550e860e749c892e8a74b297492352119026056a878d0f1024d47e630f8ff4a1e327ec9d287251f0223d485490e323f1049e093938f024e0e5c87883a325d143c62409246909f1c9487e90f115e5049e09389fa8903169c9ce41278902314c093884f075e29c2878c68f072a1e6a427cacb0ab60d448fa480f8c46407a184cc7518d6454485790f6824f03b487885a706a24844924872506a2040c2ad90fd07162434485880f109e22e409383090eda29c40e48359146148463ec83a31e520e2c61a50f18b4e43c2843cc35273a315a240c481142e421c240921127494eb630d872ea42327ec1ce9210a7571ccc3928f36a42348441a38743243246fc65753a99d963abc11b8e32a74f107c26353a594ba49229d1c5b10b31464678b8e60a10f12044fd848114e2169c1d1908721e349249ce8acaa10f0e8c56591bf0e7e2afc7f0c351243131268438fe096fb192c2d183f321e12dde235846d11e231223d4c0d5004d12062408b7d13ca1ea42aa8b77118222e43928f808f530d1c3a185550b3e30cc39287a9248d2df624081650e8615543928a5d067627bc3b788f5073a42a48718a0096ef48e42688a0e8f530d1c2aa8f8111fa230c91c84c9099a284c5a68581073a46bc50e86a90f512dd62c0859502ad12065bb848113c92dce1028037232112065bb8c5309022dcc2aa859f06a21c941d18a0f143a134439f8e3e96e715542cf8b7506a21c9426885c9117e230484e88b921fa1dbc5b9873f073a2df29cac25501752dde629848102ca15542cf89f309a2172445f909d21fa491c8df8b76a32346441024b7793e627e42aa859f272912062408b7713c946a61048eca96ef12045bb83970aaa167c1d18351143a1cfc5bccc33248d2dde1a88b791fc642248df83ff16e61c642aa859f186643ec8d9873b0e7e24345be88c3235248e42668b7696f30d449218b7901e21ca43998e02a743044c893539d8e4a4e729cfc483122a45428d4c7d9235112062cf938f09023f8c1cb87190746491c974939da62a43ea240d38f02ca15542cf85b5072e1c9492389f921f6050c3be84f3120a243445688c3114e48e42408504a7370e8c50e51fd8efa47f28c8d191011d495e92b8700a73313445355397a2a21de484a91fca6cb4d9476751fd871a47f28acc7230d1e) (ReplayFast.packedGroup 6 0xf62433c08515263e9451883551786444c2b3933924ba188407d8f9d08fe1cc4804871310ce0d843d5486781f617044334fa59786444c07d8fa514e2021404585672672497431084010b6213dc4a7894b1f3a170452e91b31506052c9a5932d8b32029c8c944078c3a101a889caa10ab202145498f9d22262afc9968a83075e4e345385113978611fc9a848a9a22622a29eac74321d14f4e1f98f409f4b043c045835d1f4941d62d390b89f3b41d499a8aca978702147ce8bc2a7a3158c26d85cca79f1b1c261536b9fe24dac20553c98d1211f27cecf9d245644dc4fe538d8e860d04997517b917245ea7cecf9d245627f27ced22b279e4e344b889f913e627dc1f9872309963e729c6d38d27914f3e2d68c6127934f24915933514014f2691589f0a78f3b841218eb6a78b158c20b84db08c1411e1f69046a76f42743cd522b82c648aa9b5c61d04a948ae915936b274316b49878a94a6d74dac91553718e7e4342915d37124564dc4399872508fe2a2c54a8a910fae0fcc8d18f66a71b1f5c91e537186a2156c9b853878aba2c348525371a3ea2a629b5c5630b5a221a8ecc4db082e158c8ec9370a6c307d41b44c618fae33aa62fc7530f7d317662f8c61276e3172987c7d721ad4c1607888a2a5df08ac730522ba47a486e3eb8a949f6f3edc0a051fd8e860d043b751e18c26198289dc5a723f942ee391879ca0eb02145494f9b8da637040a485989f33225c4524df5968a241262cc5df20e92f0e0428a93162b05640b1932890cf157c8448fe307fe4c448398731236617e4387840110ce05247d18113189d219e200855f0b6213dc2cc8f7d274211f23d5cdf51c963c141758dfe8613219c87d4119a6222c347d1408582320c248e183dd08fe02149c685ad169a1eac8e187dd0fb64e1a447c1a7083a19042634129a1060692070c5e50bda198a043c5df111d02168e187db0fba021404387ab01f603b462c8bc2810f16b42b291c30fba16f423f813b026e4d6c084810d01c2021c858859722ea25549b58fa30bce05d42fa869d07be0952070c0850aca04ec086934d026d02163d5856523861f743ed85bd010a0384094808b00fe3dec58a80b105722ddc8504b1588fe4f0c0768b149ef717b42fb875726c103863d5808501f203b423f93c30b5a15948e187dd0fb6056409f810d01c24ccc58a80b10572036c1e48f7b12aa44ea7bdc177245530062fb85f307de4c3a070c565027e043407c91c30fba1f6c2d685cf0b7a30046598f7b214213ac05880e09ef7179c2f7866081c3150c29c917501764e7c05080e11f3532ce2f285ed0cc130062b2813f021a150c07c91c30fba1f6c2d685cf1f32300405882b92276080c1f783c909d60a4414984c69803159409f853901f2470c3ed8cb3040a3fd47bd8c0099673e642b2813f021a150c07c91c30fba1f6c2d685cf0b7a0acc27591e108f632cc05d92ef0142080485d84c688f70fbc23d90a09967043429c85e5273e428423d859898db07ec8368204810b11fc8e187dd0b5a15942de813726b646ac042808b2162165c8ba82b916ee25547d147ab872e470c3ed87dd24d60d6c87c80ed18da153c2d187aa978731b490d834f17b612045e14c6d9966120463651e182923e8c06c918d8bda0fb42f983ef260935362f385ef0cc514762ef851c97ab091c61c4b778bce17bc0bb81750cc207f2184c3090796314a184c309278a1ccc8f081190b4e1c945ea80ed1a9a0ccc1ad839d16ee4f1c3a18e158a9e46326a6c7251e6e0e741d1833b16ed2f568f093c50e661c947b083091c2a0e8c5ea83331a99421e00580ba9a9b1c941ce8b770e86041c9e3854f27921dba5eac725279d0c269e2873323c204643928d4d1a96421c07680f927a20ccc1af835b026604bc68a8d9d24160f6c5ea83091e0606d41cc90f71d394f467b083e31e6e0afc15e8fd905e239d2843d3c50e6647843928e15279e0ccc5659087157d4f3e7b082f31e6d4f3626386e509814f2e0509316a3c30f748f044838b76050c3be8482a3c30f2c8f08c52a7930b9c86f53c798d62974626539d849a3c5a8f0c7d923c20e5c68a93c50e4a169c565877922a2245448b8655213a22e43ce939d06760bcc5f48c4ca73b43bc55f531780ba03628f0c7d9278a1c9439985a7061247846358c750a9e45448fa891505e64c5a8f0c1430efa43ec1c589051e4e217c8f043098b4e0c242a78caf090231aa184c3090efa4e741c588a3195d4f1608c847f27194f0e07d925d06be04dc045803d26bd2c6602b8b18a33b01248ce53c18812101c7f8803d0c2e08129dfc6db0f7d15f6294857ca77b1cfc3c09110a7770e7c92153b9808a407a9d9c45b0cd14e7e2f085e30f194e5e07482d8967316c428d8fe31672462a9c9cc391fe2387a90cc70f0e62177c3ab50f7833e06840359082a14b157428c914b0f4540ae2278fbb08153de6310918a9b8302bc1134c4f883640f261bc67f044919f633e861d0b321e2c34e4c018bc61e3490c4bf1889a40aa3bbc6251ef104663bb811897d3153c87b4b79896a1662594c1530b3119f630e867d0d392c6615c83e295db184c330888f8bd21a723bbc7771652223c19980ed24860e8c58c488f96521ddc5f883cb02b22de42d687dd226e33ac44780b1057a1c9402b809302b2367478180572262490c06d8321073e)) (q (ReplayFast.packedGroup 6 0x10162b091ab0a2e1014013510790d220c287ac08517a143a639f9110808b01147ec48bb9176239a59bc085166d42e639f912f264d3ff60da92a89f4b4dbc7f14f9d808a203a21cc413099610e27c6c107220d3d9630e861b21793cae39291b08ee7156c1a387430ee538fe2f4869e97d3454485780be978b16944514b7d8b4a1df41c588a2962b169498249b58df21f9a4a4c05d004d22b62ac932e910f1c8c8fe40f38aca03ca409c26904251fc624c91a28ef71c8c85c476f8ace4cfc01344038806146a3b6d3b7117d1d062d584e50b9d0a861508a328a4f03b4905447180ce03621fdcc610d860fc626f85810b0612fc2a087be86ab2c8c2658b1e8637132c7fe42cd8296429a079c5ab01e5030607680bf8b4a2fa204dc2cd01820d540ac8167013602fc2a78559268e2ab455083fb24b9026e0b3809b01822b2a166cb150183026c1e580c10b560b342b280f39ad203cc2e742cd87960b342708971017e058c50042cd8d4e48f4079c4e50fc1030604d8355079616b40608565110e2acc54d8559017d03060b189f4817f0d348fa409b869a059c1aa85bb02b21c941c8809b0182149c2389349268e2ab44a4894d0e86041c279854f0b4a16cc90590ef220643a407980ef11ea23dc1f8868d0c12204c42a88ab213a3e3418d83190c6e016c9ba8ab7059a15ec3bd815b017e1fc239ec5350b31149e06083910e4a0f2c3f38dd108e3030404d816302ce17041aa815909ee2ab42d79329269249749c18a5d08062a0c8d989b48183026c392834d079603043eb923d0e663cdc210d1c306c5030604d872506aa2f1406084710a4e1082238c5650e7a13842d585cf09ae0d342dd8a7315462ae42388ac08e7b16b40a58aab237629b2238c743020e156420984f3237243ba060cbc501361c9406084710a4f13843b7447186aa10865368a5d14f903062d480fb1699026e1c88725069a059c1aa85bb02b22df421083af268e2a0c4a4894d09e6153c2d281430efa30cc87e88a30a4e1d0439e8905121a242c07980ef1026217c45688a71172056c1b9809b0cee14143b686030fe222cc06084709ba31ccc7b0442186aa2df461f87530b8213dc58a810f0ac2151c87c80fb24ba4d0c210835d0272101487a4c3f82ce2ab25becb7d09560ebc61f8b7d0b562f142b285cf09ae37441a68ac1150a2ae42a785a50286030c61990fd0a4e48444824dd18772298262ec5a5217130fe5be87530d4e157427284d7178a043c7d88421a70603ec92e8c59084204e25e2c16313f92f0e07d813896fb058c1aa8aaf0fae470c4fa49b7992e192c5e949b582961664249925c910b21a441347f58b4214962aa8e3e8a3307d433444ab8fae1e821ffc52322f50d560b383fe810b2f0c1aa808501f611fc2d693870aca03ec23f925d0b5a173c28c862120560fac27b84010aca04e408685ad0b7a2212042c3ff010a12ac54843ff86aa16b45e1856508fe0ffc99e85248edf2a8c2ac87f487ff1dbc5e183550aca16b42e785bd0116149427b840124ba03ec28c934526260ffc8d58885a3661cc42fc8fa326591dbe3b78bc3010a11fc1b088850a4a26be92e935f01f600f409b4885810a1dbc1b08bc306aa15942d685cf0a4a497407d844f026d1dbe23f83550b5a2f0c2b2810f0ede4de4292476f97860d542b285ad0b9e043c9a285258a4a12ac5604525a66a2f0c1aa91c30aca16b42e784e70fae12ac23f933d158912ae2928bc306aa470c04287e1010a2df429284ab187e2f0c1aa85650b5a173c6fa876e89572f0c1aa8525238602143f08bc306aa043c2b28c5d066604fc038813b01f203b45be85250b46153c27f85ad0b9e13248e1808509ce137c37287330e4a14244529099110a242c54c84ab00fe26bc1f98439082626d44db8bc4935f168c2a780ed0a12426448589af13622f168ac90a1016228fa255c4ff08fe1024038854f012201745e283f31ba23d9421c84ab151d2f161a78bc498bb3cac39f8bc316fa14941aa85650b5a173c8e180850fc21dbe2d1854f09fe16b427387250ede23dc6198f9d18b93cae5be8525010a2a625bec34d0e522df42928f2b1f49219e1f988669f4b153c7d2908f8e7e423a7d2c54f242a4cbc5534f2b8a4a0d542d68bc30aca02144434b7d8a4a2f0c1aa91c3010a1f8429285a30a9e13fc5e183550aca16b42e791c309ce1bf43998fa5265e1cfc39283f309fe11fc5be8a3706ba4f047954fa5a6622a9a6fac33b14d1149604283551786470c90d872906aa2f0c2d691c30fae14942a787f514e6052c8dd45258e520d346fa8bc306aa043c8e187d70a9e15942d685cf09922a8c5be83f3265e219c29288a5110a10e4038813f06ba28ca6facbc306aa470c2d687d70b4613cc9998ab908da0ebc5428df520e93e760a5854f0caa435491848678a9e168c28247558eaa44ca235c24720bd1046114917486ab02145498f9d0b4e219c55f854f0e461044518835508d629c43a18107223a3e9447a8a8310aa0c6c0c783b314bd11ae042886722263e7455f8a9308d60ebc541446b8e4613cc2d390b9120a2d14563846b08da23c455b441190ce2afc391854f09e6169c5e191130ace021454985bb011647ac53887430682041c3b7910311ea0fc4455841108ca197c5634fa58e860d541c390b9120a242c4878855117221bc18d876d036e) (q (ReplayFast.packedGroup 6 0x1eb44309048903320643e68a911586251c3e18a14928f2b0c40c8a81128e2aac562923b156b245484e933c928f2b0c4a389f906a2156c55a8aab8f9a0e8c5484a1587462b124a3cabf0f9a2a448e189458fba2b0240ccaab228a28543e68a91128e251485983a9157e2b143e28818a28b29bc8a28a8095572a045558a1514de451652e8ac2955729bc4fc810506722a041658aab158a1d2418c8859122e424c84dc7c3158541f69ff920295571f341d48a9091330b2c84d909290332a043e68a91128e251485983a1157e0ea45378ac5212624542d0909d21fa2b0a3d6c77d071a4e0228fc6ad08da147c3d647cd91321f345408abf10322b142d0838715861cfc39290968f9b20645628899157e4d1c1d687cc9033206450a8899077650ec5554a9f83360a6244cca9f142a206604d8ac28aeb16ec44a88990a5220642ba4a9f953e2b02555c3b515012a7e561914514de0d0489b8a9f0ab21f44a208aab156b47d45624aaba26e2a7c2d687d7095631848ab85d315562ad429984c9082611b483e544195861f4489b8a9f0ab245145378743112a22e48ee514595860eec1d68ac515021cfc99387cb122e22e48a289f90ab647728a2c3ad15022b0c1dd8ac5264e246444b83cb228950fe03681a2a87b079404851458216470c8a48faf0fc2132427284df017a44dc5558ab5228a2a7aa1dca6f157e0cd456194398e862282184c77d061150de3be82cb07160c228a4c56522911f3653787cd21c6245c45c8ac30aaa1c948fe5435821a02047d054339eb639841198ecaa8631a5c2fd51a7899a48e48d388bca85f0a9442287ef253150b61118399044940be81788cca8571edc14b86d0a8530a1c31f9014a84f27e45178073153d509630b840ca81f121421783f4997315942ea44d38952134a0d2c533064a0692648cc91197108463398210a04f117481341a5a0720694035854685cf1bbc83c428184fe0a041735321a642277e4de87d113bd453622a940e9c8f391c61487d11829391e3e987cf183137ee2548a5a878f45341e34da78c6606ac939409b8fa2026a31dc015001a0242173c32303f20d84a108da703f218ec83c86ef241e0a62172c2e7284a509c17f82e51bf50b9ea1482e71cbe0bbc72242e785ce0c0472354299bb237741748ddea84f50946fb82ed1c19509618182fd05d63c42a11c7cf0f862b2a837c015001a02326d3c32303f2508c1b083230c7607e41d3906f1b4e116c2f18666a0df0c8c31d83dd074e1c148378da6a8470c8c0fc83db06c13816a118031006a3812a11cddd00663952a10c3272579507e0978156a83b04d422e8092a837115c33452c5805e4b1403b54198132419ca0bc0c7100e20e2a0ac8311076504e0ca8007041d504636190d92399503e30b8666a81b159c8238027010211827ccc7dd19d512be2838f99095d502e02e8850a0574e0c92e862101f616c42b0813720561a9aa04c31d05a530fe5468c3f14214ca64f481631409392651f8169149137f699489f09bc350246fe8de105ce39226fec2fd05ca37f2a04ce611c1e0bac78954079b1e10cc7a154058042004c05d5403803e004405d540188f2131a9ffc017003a037265ec435154532e66478cb70f9a32f2648ccb919221f246444cb98f961f5465c53fd8716324a9fcc7cf27f14a36946807aa58b4b140bf5009a012407c30c8464a7f702a411353f98e4a1fd29fbc20503fa01840d353f58f9e1f0c65c53f3921a230c8c453f1807606229bbc0a9043d03f62b080fd26ed4fbe38982d482b7050c083815aa7db17fc31884350c9d4fae30188c927d30fd49f3c87510554e36308887527190536050808d004e4c5c0a680eaa7cb1a1c1124f0ba7ca391c78882f11e154f969f28e5f05be3c9a9f2c2dd05ca39429f1c5c3028a475a9f0c7db24794f7e1ad90f8a7bb05148c38160a7b712fc261841f01b14f6602a825f0329376e6ed82ef1ca146f684191bca7af0f2c1a68f7ea7831a1c11051a78b6e167c8d353bf89ee13ec39b43458e860d147c653b7875e1d4c11386870f7d15d62ba815aa74f1e1c3df534986424d229c6c0f107ed4e1e21983f4a6f30dd43694249849247e29a4c29103aa067a701c13306c537fe6ff8e0305fe376a451c72d0a43228c2909096a67f1a2411148a18aaa228286dd0db06dd035606a872a91671f4c45952438032007c06c5229a4860d8a8b2c59522c9484e2a59228a423152c90845078a9a141a821c567267d04460a681109b831a246e0504186520a141ba90412086089a8dbc54f242516e62dc91b6887b153421e534583be0b1a649c5a10a96228a201cb4908063fd2459c7c519251cae23993a68e3b1c7439588b28e7b16fc23984d90e7a1ce299cc65b26714d0e020846aa67b168487e53398cae17ea8ebc4f923ad4cc62d0879ea65f1b0c8dd532d9eb23b241178ef2a6271bc49df53058b42422a970c6c30fcd48c623984c2a3631ca48d852118b3a14120cec19d26b147761a690d0a3a3197c22f51bb88e64772880c5bf22013cd67948f35046a3af23d4c49d092a12fa067c0cf0f5146e693783f4a357193c1fa919790ea234a8bdc47309aa46ba867c5fb08d2433a8acc47309b247423d7c59f0f5d44ce07d8136a16f430c85b48838a62465a21cc895110610e2897c14b25c1444e1a8834f15cd44467db80ad0445) (ReplayFast.packedGroup 6 0x219c3ad90c687e3292c36183f0808f011c8ae813682b7056c3e083a317d6535c5fe415b9472374c57e94770ed21d743e083a3073a2ff41d4874b15a616ec1f88a3b15ee041c1a380c315ea2bcc0ad8413102a14a4279923d15f10fc65fe87c107e2318257bcbe5068e2bdaa6bc33923862bfaa6ac5ab1ad12bf6a3b8afc9ba7374c5254afd95fa0d1c1d18a7294730e9c51c5477a8ee2ff26e9cbfd0f82470c3628bfd07521b0c06f87c129aa13fc1d18ad3228216b42e987330dc229343b387631ba553565fe94d527c22be2a6aca4d068e48061d18a3a96cf48045a44ad396d62d9c56951bda03646f203ec54d07e6132c209807ca9a709d49bb54d19486134452054cf88b613c25b4c10716d1532e2d294caa99b043409f5359883e4d627eacfd502fd4e1e27f87329aff00bc9c34d6b8d761a2a405c72d01e2460419c880a9a9f35fc6b582691a9d532e2a68508a99337fc6b254c79cfa36cc1328ea2a98b13f427b85912405530e14992b8a9830c8495c50eb80720402023c04708112da61658143071643aa210cb6908422922a5fc4dd235d52ee30a872f17df17ac33344218f822fbc21094b9a3860d929eec14527ba488e01f8156a3ab251c3524c03899252f25f7cbef147e29341d18bff8f86293a5fecb6914912fbea5c87c117de0eec8e1932897df1f1c3e88c0296d31f3c52644218f8210841af8359296e2da45f787cf0f862ffa5f7d1d517f92da61ce83a916d2488c5fe4b698f9e2f9c5b48a5d17dd52d698985d2884352ec3e08421147e0d743e894b4a97b16b42e954b5947e2bfca5a87c7180552d61dd94b4a97728fca5cc7d30fa22ff2a5bd23d00ad52d60b18b6aa967184c36b869ea9634f6c06f54af982e1f4c6134baf975e1f4c5d94bf189322fc2a56c617231552ae3b2843503a2194aa0bc09904d212a4a0b8212a95309f495354a7824600ac03c54a58a8e0c9c09454a18c625282a51c62b0c9e234480682671191528632792871f8d202631984a9018e1acc4348808a09b010c8269174a93f22d4359549d8ac242f2a4dc6fd0fcd4a260de9288a547403446b87ff254619441a38078a51318c4219860925122322822c033208904b602f812d01194a2e0d8863100aa4a2aa4cc27d0345525e2279495a4da023aa49c1df21993f8e021840b1fc64072a48d1c309e1523e46988d7271a1ff403c548d8c6251ba74bc03b1d2d522e01e91c0a91319445898078a90f41cc3525485a32e194a936d35f0811471613d8470a24718441fb9091a38a05fa48cc037011d225e891850691232b542a3456fa122199a258c6ad096115b63e48555099e15b49368891112e22f448c85c90ade4c922b6c5550e7e15dc2b68910a90716c4a40c0fb184951fe1c3877d0e860d04a2f8908a2ef3ebc2e1801b00423dec1db80dca11f1c8c847414d80ba00dc0a644af88da12ba256d2670d5a22f444890a922ee12b2891c89f11220c6a3cfd1230f3d36e62ac87231b711a0e341847ca8fb48f43998f36a8f7470c43187e08a3f167c266851ea8f33a8c1ef8ecaa327464c09f54778f82470a3d8c6ad0f021ec2a3ac4b90da14e1e3019386a82718cc33a8267282551ce8068feb1f8e176c466453b8a7614bc2a18535245a07dc2248664a8e33b0c74682651b8d51be0ca92870c9951b67af8ecb04ce3a52a35c5a50e4643b2a34cad10f8a2b22a33c08b1f4151960338287033d518e3e78c8e9c2b1ca41a88e14a8c33f4c33f90710449517e38c945da7063ef200fc019003e0372a2dc673205d51663a18526a8af195405f54558e324e0ca21545380c24ab2a28c10b02c15136a268a96a437482c3e6486390c6470c3ed921aa24b03b45e2498b81362822431d1c30fae1f044c583b5077629cc5428acd07ff1df43928391069a0b2c3a183ff0ae24dd461989050a4644921ffc74306e243ac1ff88629317470c3eb944e92ef262c04d8976a89f2b3404d8a1885430a8454a544d941a512e0428a8ca89302ac06e54478e4a1cb45d052eda5da26c2978c5c125e1321e64383f318f932a60868faa936f26dc6544e3f8bbe38faa22c62f22b53ef63928fbca8871c943968c86a8831ff403d4cb18e4a1cb4658543ba7623ebc1df53b1821e042c1df53ab8d0212cc23e53818dfa0b125bcc15d16f14d1e0a5837b1f6d3c6e1d793c11e361efa08dd34723a6046c75153479c6e396c1178e26a28b3ca473081ad1d2943460428c1ca137426c3b387631ea5426e7b087651ea937fe0e281b91c3523ce6ff88f32761390e17f8e42a0930ba47854bf797ee0b8c17c8e4497ef392c1768f04958b0c5c4798f26958303a47bb839705b110f61f9843c957f1af48d74aab8b1a449a548c02b0c0210cc28183f7232e1942517c12f145d29be01692a3148f415c7ba4a2f807207cc09349f984c21aca40cc68f17ed1f363e68a91103225141ce8ac4928b27e44a285ad157d27e64fc8abf128b2b0c2aa909b128a1f3454887330e4a3d841ca8a47163228bc1a791f493f320643e68a91072e2b0c4a28d6913f20d4484d9229275525165378945157d29be8248ac30aaa2aac53787430f822b0447a90d0a0932b0c555833b14dd2b068548aab14de1f0456090e315892b0640c87cd073a2a424a2c7cd128a2a42555c7cd15220e5c40c4a8183be351250ac7dd0e95251e3ee87a090c3))))) (q (q (q (ReplayFast.packedGroup 6 0x25943e5856513a51f2e4b28929126e0e6c08584ad0b86256c4de89e10f960eb44cd8f7b068215242b0908f13a9259649483b5126f24a425683051352218c8ae44ad925212b4182839b126d221e3a18105115515b61828936895b24a418284ad134225d41828929095a26844cf895b0aaa250c1f5810b24ba3ebc4d280bd0b3a25944d192670ada23044d688b90776221c4c849659252159c9098964895b267c4ad8943076a25ec4c689c50e7e1684988855f136212b41d8898e93a70eb47bd498d92f60fac92e892292f70ed42e287e3156a24f42fb85e50e5e25142d0899f12b61c8c4e983ad076225ec4c64ab5876a25824e9c9430be617b412b86ad0daa3dca4cfc7cf12b526562d2897b87224c2a4bac16912d124c63c385c107de13e40a591c8912f052c2d6802524050c16182895a88c31cfc2aa87810f922442215c7c313a50c1644b8943060a255421585ad08c2364c3ee89470ba613243e6893f1b722502215c42b060a39a23fac72313b51ec639189d6860b25542158897060a1ec41d189608f6329744984305912e1da41f5925d0856250c39f878102860fac1f7894f128a15542ce87c909e60c148d3923b0992250448a85b3094a42743918f86885724a444b894312f643ec1d483a1028a170c1b584f91802166c2d885b3156a1df421589e10f9e1fd2215c73f0f861ec448a89171236427445c88c30856266c28f8994885710ac9f893a512d6401c4ea47f5933e27844ba89d313b61d0c1a384cd0e461fd2752cec11d4a08dc71450fb912e05142e1836b09f216b4863c3a9180125ee863889792aa225c4bd9137129d2596010801b0b86042c7d789651ef525de4bb877a92f724f44bd89229307157c8ff492382d2248a4bdc897127a008400d856728ee0514085816112ca45da4bcc3870b4a153c3be87d10f3b1c8c3ce446187d6004c1f6801b0ac643ec273846092ef241c87749738ace4bc23b9c1050ee5225e44b895492cb0ef406e4897927a535c4b2889710c6248c0b18928912f1f5c010801b22ae14cc1de889692cb364c4b2895b0b5a17dc1b585f30f1a4f8c04d897913064cdc4bd49658b5a17dc1b585f30f1a4f8c6c984e5017245244bb94d912e6026c4b254d9870a256c0b1898328d625eaa6bc93f129e535c4a193210aa64e9445f909d267a256aa6bc941129e535c010801b01ba24f41b5816928ee248c0a293b102c1535e49e894f29ae0ef4a3b54d786d617cc2d985f70f1a4f8ca3bc16712514fce7658ef5045e3d6a9f8d0fd13a111860468460a3a31c8c4dc51158f4630e470f479d8f3a427488a50fb87d60fb42b184e723a13e7e14a80dc9e1b152c7cf4ddba1f63c3417182ed1bb536fe6df8914a18f042c8634e439e164fc47218bf6a7e33c2c17a8bf6a18f008400d90c6a7ab169c27983f30a9a2d14444889f09121e44282530b8e5a428a983c5f30bee1e342d693e2a427045c010801b076e225e06e8fae88730fcc2a888970636047c21c51f5817a12c28f3c3eb07de475e2d984a4a39f1e1c2de85ad0296475a6c8c3f31b2146de3cb8488a2bf052c1e1515d8aca042c8bb45178ac2145a8a0c5c302a2475a87dcf0d26164c1a865c1f127e1431e7d783a501b91ade33f927e8d6b1ad42ed86b6a16b42d44598cbaa16b1f443e78c8ca10f16ac2e64e8184f64052618c869107520263378808985f10d403d4c218c0210cc8224c0b84823a5a5f2c1ed101d2c1e24c926c947328e42d08be507360e841d283a914e6302c61787c510ba438c5838915290642748e78c20984716849f991ce947328e45f283a5184d301e12792f294730e941d48a6517ca0e9451c87c3185928e65f283a114e6308c8498c2314722c262d28e80947328e45f283a5184128e61d283a914ca308c91e87c117ca0e841d28b0922a21cfc48b8a7310b2520c51c8b0696130e841d28c070e92424c48b88591862520c5844c31874a0e8451c8c0698472f941cd83a518152f9655a8be5181316b47cc4be5828a2ad43ee8be502c23016299915697cb0e949ff8ab50fba1da491e85ad24052c0e050908710a12ad61cd83a514a62c0c602948307420e941d48bff18462ad491d8c0906762f92611cbff1862301c2d08c2321263a0684a91ce980b2c0ca4183a1074a0ea46028c2b1852307c630c54f16170cec582c7c323e92c0e1d083a507522c145ff8c6116062c2c5848ab5212531861d283a914ca0e841d28c6114a12c161d083a5075230146158c29160a04143e18b109ba71cb49094dbfa13a43ea630c7c510b92ffe3e787c518612ff63e1908e97cb50e46184aff87ba470a467c1710c66233a40bc817203d2bf66ad81b51c352be60df8e8095ef07ec8f3820490bb1d2442e909295eb0cfc1a08afe95a71664248917490bb217451c43fb8fae0fea51cc105059642d240ac7290e860cec8db47698aca1f748ab475d85060b123a5d43510a11c9e27386a68e3744dca3d4421884229022ddc54f0e464f52294d05724f9108689b8a4a87e31c9c38d915e82b702145264047949a2ffc0238a3f0fa22932023c15b07e2011a0adca4b17fa1f043a58a40808f0ea450284231496056c5fe83a908421f042948565247a432c3e68a43008e0e9c1f980df228236fa294ca450b76104c526855914962ff43e0923d128e27a43e68a43020613cc2d1872300fa) (ReplayFast.packedGroup 6 0x42f61f6830522de1b0c2634d038672340a7b2cf650e02185c30a90bca597003c048529f8bfe19bc3269225a5961ac24c8d083132145e602a863104be51ba69fcd3f1d1931262b08c48a01f21c474a500784ca09a47484f059cfa09ac7784d439ae206f47764d3f8392386a683c4d708e645e2681c2cb1e09340614593768fcb1c0c3f24cff850e4dda67dc4fb09fa0dd418e82da832709840c94cf984c60a9a668ccd11a86140c69f4af186ae2bd45784a9184c22a4267bcce103863492679c1b725a133b60ea900699af19e48ad4ccd89721b94a154cc78c5618040e687650c9932fe1908291256d2cee3208293034d2ba60eb92aa952306cc18681938c66064a4c7c1cd05491dde12e929e85ff21e447088d724e2193a151d1970c9d048e7fe8261036a0a8a03cccfb0b22163c27d84fd02460e0416b830b06520c74676807919e633e41e681b305fe335c0ba885b1a0608ec3bb90cb09f23404663863104be12b23bbc2ff19ae010467c84f709fa062c08082f31999062e29c852b027d048e27d84fd05b233dc67d82ff19ae13dc091413d83de0622091c2e9244a341a03cc2ff19ae093417f8cd700f2403c9818cbf05fe335c03c8c39199a00ac0d481d303ce07ac6768cf91a020144318812319fe10cc4c787f7201a065c185830d031633da091c2ff11f6335a03cd30305fe335c6838123027a06a40e981e703d633b467c8d010c021d943bb8d010c6232fc0288cff005e10cc32888d111ae40343fe8197067201e209ec2ff008a335a091c2ff19ae048c67c81e7027a3fb4680413d999a0bfc66b812319f2079c7eb8cff0a064c0c29c852b027214d429593030c92119465f8cff086613dc08f8b3a82474c0c65f8ccd00560bfc66b84f70a7214ac1998123027a2ba40d481d303d633b468080510c6218043b28a9119fe3fbc211948895d34c0c65f812305fe335c27b8fd719fe140c57481b903a233b4680827925cd4c0e17f8cd71e2e0bfc1268cd6a5eb1bc434e52d18c624f62948c605036218c432751998b224662875c2ad02d201ea85ac6e115c13ff61308ffc85ff4a4417f8cfa9c1b04bc87548b3a16a38344598c8aa1b710cc86d52919a0e13dc3994bf98e5a1c945fc52818dba19e436752678ece2a5a91fc45b2699484e1da87e2a413013403b49498c2a4efa27cc03709f213f40508948a3ff47fc672823519ad47fe11e82311a0547762959390a39306bc8e0489b890a226a8e0c6332532441c35951b18952469e94c882f100e031a8c7c62b005a072421a87e98fd23dd28c6c5df0bc21b328bbc4f7274545be00d802101b142d63e190b4a1cb15348724f0b89a22b22721c5410f7a12fa25dc5bf0a6a12ec2cc4e0d8f8e42d217acf2d1e9a0bd47b44ddf8f8e2b42479c3bf18be0f12408c2e510220c5e4798ddf062e377417c8e0c97ef390c5fb8f0aa09315645824e43a092390a6efc8f3062e0bc417a8ddea2cb18cc537515d8cea099c1064f8b9f160efa8a9c17f128a3cf28a0c37b260525d60ee89749137423c2178fdf1136134a891c42d12f542ae2d0855521563dea433c72310cd446621983f6a2271bbc9d74f9f814212e40338f9ea2071ba457041a58a8a069287dc26928310ffe3e883fe9bf7098c6fd50db805e4faa86ac031271927562d289d492f700d44bd407d8b4601f26b5c7851ad5067603f819ca18f00d48914f1b8ea63c6a847c609281d41163e7933ca0370ceca1c4f0d8b3e3c324dec4fd1379266e308899a928708bc4a1501587ba52da803c29329813e6e33c94b2957f11e455f4f8783f25072306c60d20893dee3e1916e9ee7078c9684e99851a4de2734d18d060939462c6916497cb00ec5f24e4d849a4bca68dc253247d300605793c8969f02bc99f4ab5a5ea0c124f0d119060916be14390150bd249fa202c5af0809277e3428f9a8ae71cfc2b949d58a9e440a201c5af0805274e2ad918e93931f448ee41218f8604824dec53926ad26b63e893749353153c8d849a18f8a4c124cfc34d2225266e01a83f8932348740d3806b2035263e0918078931b16cc2d8901c92f718448a9817e92eb0184a54496b878228e41e449698086103c2508b4f23810a5614a9280928b182c7ba494384b6026495d49319ca639343b08e509257133455c408983f607f40448660912f208c419c60b24f91f2e3e58e9904c636aa3e5c26104be375229fc53f146d15b614792908a37210c15244ad854a20cc0c94427973a1c8c5d34305884e0c142568e690a3615b4256895b1286253c4a087cf0aaa4e9445e90a922a20e744b0451b92b615b416684ad126216cc05c8b4d01da253c4958961128a0e543bc931c895b12b43b48954895b225c2b64427927a0c1404d895a860b256c3e58305084e25a42ad84ad135224a40a285ad0a3626841ab896b0776364c4c887d1134a1d0c86a920892d70c142138929095a4c1c4d4496589f2300228dc929060a12b421389a90b5a05142e184f9218d109e494839b12ca12b4494895b0f9625ac2ad8943137a277c1ab897513361d0c213851b13aa03c4904451b87d616c428d91410e321e1c8fe90db13c1109e4b5899b020a1d0c4de835713be156c2db83eb0bee17940768731241627544c183630e4a27248ee8d1b084d25d61d6892892cb1f2c44bcd93112d24de3e189c48f9724a42e1810b126e)) (q (ReplayFast.packedGroup 6 0x2bb65d68b870cd626de556808519bd19ae91e913922ae14c4a888f5b0d462bb493b89b71632187c33549b78d462bb458c89b695bb2b6c56e83f315b12eb6a278bac979f53944ff4bad9bfa2e3e91e8bad2272468c5c74bad951a48f489c91a31e8602146434b9f9f8a13ac7a64b8f97123d0a5c3cbcf158e48f4557938d171e2eb45d58b87266e2e7a9c6c085191e058c5aa466b9eaa024c3358e87271926de4db8f548d9717843654bcf958e54447ad93b51dea1a8c91e8b192272468c57680931eaa363c33589b7280e073c0428bcea76b1a8c91e8b19276a4e4489c8aed01263a1aa88d23d2272468c7a188191632544404986691dea363c7aa81cf14652066557868f10320fcc2105511a72248f458c91392a1f024c334824d1d0d543612a92ff205337048144ca39e5239848a281c512ea363a5fdcca317f52e2e343878c8f3b1cfc3bc879c97132e245c5549d88ea50b2651c68f19452d9e2b088fb16ce52725a0c68f1681542e72d82df1e1d320e3478c82aa13289c0398a8a9207245c42c8902aa0f3b2c2b68f5e98f31de43be8c78aa0b1f7491e550387ba0f7c770550183563982a7fc1812861403e7af900f1b9d53f60ec8702a9f719d4028863304ce53e60ca91070d612f061048c35031e2f02a7bd2b903424adc3a881610b2e1efaa7ac7651dd953cea798a70862b0c5447a54f387fe2a0aa78ca5f053e28c2917d22f0cc153be2a787230a1153b63a1834112ee2a12a75c74312ed21b61a0886d23f92c1e0218b0692ef16944bb480984d620224fcc63313f129be0d78a6e91331e0444c53ab8b1a4eaa6fac34d1be931be7118c6ea98b17fc95a433d87960cf244dc02f113544663019118a1571f3c855477b8b4a1dea9f6c57f29892ff62a78bfc834b14e40d25349837a4fb2985c02d2615335e36c8cd6a11f00bc8474e5180ce4d225f8c04317e12afe26e8abe8b0f161c72854e98d7e1aec36183050bf5539e14190f2a94702c435149778fa225da404c055101116ee2d285baa91f00c4a475487837a528a5b4c77d16d12de62df8b78a85f097ca1753ab8b024eaa443c55b110d1dee3e8877aa517181494552b38c36521a6dcc26925652c562658db88aa3154458a4e1581e238528b8c62b22e1539604d89e488cf411c23354e3895209ac8e0447991f6445210cc6bd043211e28b0c46d22c139961f683ef1cc953867928eb704d236f2a6fd23d0f9953762218090a2c3132c8b054db85121b52a6cc2e10611535e931930697a33074622818f17a113062608304895f104c26584aea9830a7453254b38ca62c4c03d4b81802a069a5bfcb7f07e62e02683c5ab1a0d50fe26b873890ab151c841943e8ccb185c3324509a42e142218ac85510be0c52a44c6c3220951265318a1b159a1f5c1fd80df1576030c6e74b9387e62e4aa18c5df0cba4fda9d4ca63053a2932860cdb321823a8a782cf051b654d9e248849b0b314d7676d8254a5df0cd458b50bd87de42f21aac355164148360e28e36862b0c5412c836c829f053c0698026a3a706ac72b447988f21a2a8e3d35d0449276e79182391c9527664ed89d9004d3cb634994309ccb131c1824e1182861e048e342f585ea3d3479682f105e639947ce8e10a38f0e2c44c51bd98024502848c327064a46f2258c0c3096112ee03485350b3212eca244f7fa122266a773c2d705c93b6e02081889d6705ec0ba82e49d4b06c47414e879b1e39840e48f549bdf37bc77282ef1db5267e4cf8f7e9c733a9471c823123a538e671c8e5697df178c5f74e41805a334e028863119a537a6300876122f1378e6f182eb1d65378e6f8822b1bd10bf6118823705fa378a710c52f0a62191a6bbcec704c636ba6b0d03505552be66b08d77257a2be477381ab1d0d2be60d68af89ac3394c72081cb0366358495e8e209aef471c6c081bf1aed471e0e291c68baf175c2ec86b29c733a941168e38a3a73b041158eea9c5b4ea471692ef1de938b6906822d1c81388e1f683ef097e0c1208dc11b23a6388c116823b1c59388e71e82351c45474e08d91d3047a4d9aa3bc1ef1fd951be0528224a87312fca15ccf50d8e2d3c260541d814a50b2872c5a321c9386670b8e19045a386aa0bd4171cf208ac73e5417846e08c473b4eb58cea505a758c25f1cf137ae01d91f89bb700fc0208dda9bcf00ec0eb8fd89bcb37946f38ebb05de3ac26f2cde51bd60b8475a4de585f60b8c6f25419a45a199aa07d3e50b314fc60e58e4ea7d707647f653e380763f629e4d391143d4efe84192aa97b744e42754bd997b22f6a9d1d23d238604029c8c2bd057228ca816c5eb20594e360428a34a6f304741b2511b8b261eec2634fc38fc2174a5ecc7c317b12fae2c187be95eb135c2d585d295e316943bc87c706ae1cfc391911b21dd0cf65778fc306790d4e5788af517d50cf61a9833d16354dd61a4829f07b137f66fe937502d2058c50b5375952605945065357851e017425c933f81520372577d33f15ce3f0c577533fa67e2ee41a38bcaa67f0cfc7e18bbca67b1b8c3748466a63b12e4275482980ea20a4954530b8c0a07247ba471782f23a6438b415fa14204da032c06502bd1e7e0ec82948af708bc12d87eb128515e62bc857b0f3e1232983c2550236011a982c631205d4c0e18b939717ed4b9e6c68d8f0f22362269fcd3f1ac9) (q (ReplayFast.packedGroup 6 0x44e415c923d23463d0c35188191eb51dbe9e8873b81be2bb46e7466b869619aa38ecb3715b119ae89c881a869706a48e185ad0296455ca5e83b50a6615742b183ad02ae468c1cd93230762028401f917d01760d2c26f93ff02010d2e1148f4306d634e469e84eb28ea034c25a8f5f22823b2c5c48ef5049a3984308817f103e209c7f588b722ba3a549a281a71eaa18a4a03864e81af035c06683ad069518de48389ac87b3108c274434b81ae03341cd80d7019a0d2c640814b19160f6485383b5190a32342d1877922a2425485d43d9991630ec5998347266d0d2e06b80cd02960d2c85383b50e663d843928cbb18aa2654656434ba66e0d2c977405b8c6e016c0ca426d99e63a520b6c65521c9035e3b78a16819b035c0b68145019a455ca5e85ad238644dc299855d09be055c7d780a1007e45f405d8d8f045241f412b829704fe0a447af8ef51d2a3ff40da816ba01a400208acd8f057a1bec15d824d2a123a1c57340cd82da04541db80cd02d62a0c5388acb10ba27ea0b5c16d019a04540a28159023a466c8538291052e0a2c74a8f5f1d9605c4319867504da25345568a7115961f340b585a3103a1c74851426d82da045412b8a391525057e11480ba822b033406b816d022a057c77a826d07b24d541908a5f1d2a098412c950682bf05b406b80cd05360f645418acb1592057c99343d9822a0e84549426f806e049a136d1830229057e48e886f069a0f6208ac3c102be3bd451c8c871d9604545b1856d0e023d7c8368b96822b373c08a8fae82bf0f0415e82bf02be4ddc95b8ecb1d2a297c5e0924f17cd057e69c8d3d1b9e3ebc2998a3921ee3a54132866a819b05b41dd816d077a05b40a280d71a7a0ea454980cd1dea53c40af826d14be321c5418ecb1b822d8c2b68b7124ae1efc8bb864915921cec4bc87cc84db3bd432f8a5f190e3b2c5b1856d0e01057e6e78faf14be045608a826304be3d7c59d8e94819b03345d183a915262de405e829b0846057c52f87bd150629c419f8f2907b221ac41f826d0d5209bc15d88ee84df29c495b911f146109b614d826d04de08240c78b5f14611ef659387bd05764ddc8d48afa8f7b2c5c95b911f15d5057e06683a915262de469c810b0ace297c0af87bd0576519c477d37703b651b23ded2b728da4cfc1b0943482bf1ef44778850819b0ea45498b790d8603340698b9302be297c4fd8a83173e0aec72493772351057e0a2810b214e468c7a18c1b11ba51b40bb94f7034e07740ed85ed02bd306e60e8c1b07e6307a5c9cb9314bd2de68cd8faf14be14cc2a18545022a2de45d08ba389d23d345568ab709962a825d0c6c322361efa5bccdcf14e227ec19f8f29173e076c0f98e95267a2de25cfca711462067c88f4b9784c23a525c9c6c301a623c42c98dc10f7e51b43a881a6970708a41644b7984d63d7a5b7d4071ea9035e0b68d39028a2b1c8ab94bd0b5a470c299855d0ac6055c0b091a3007e02847a1917d173e4c7405d8d8f01ae2de47af822916de2dc47658b8307820c2c5c48ef5058e093412881a91cc23d6c30591651d2a0c841948f2905be3c4a5c4c25d14b21f341f98a5697070e8451c8b19256e51b25b8c68727f52dbe0a285ad02ae00fc8ab853302c20284a5e80bb0452158c98e8f5f1a722e7c5bc80d301ae129c8e1917d1b1e15743d283a907761e149fd8ecb0cea2dbc77a82c7049a09440d48e611eb653ec4198e95103e069c45a86290d5d2dbe5668c870f9a2944a768a5496bf06a40fa81f303ce076c7aa8d8f1cc23a54302927d0ee24a423aac5031e8519ae46e8eca82db19ac0b68754966f2cdc59e4b3594ae01cc5104b0d93d6030c4fb4aed941a29540618a8e867b0cf41b38f2895bb329c0428cba8eab1d5489b923d23463d0c40d884797262e2240dd23d23463d0c8e18ba116691d565768a1688730da47944427856a0d820b6c4270cd605b42d691c32272455c675855d23463d0c21c8481056e4eec1f1448181be373c3e68b0d07e649da21cd13922ae15748d18f430a9216b467591c317062e8c5bf878108720adc77a83e3066652dc04990e91b1e501c0e78b5e887310e47a1416d8ede2e9c2138ba9172e2e143358481056e3bd412b83cb2476245484e816d103644ec423448189020f244db835b27be0f8c15e82bf0eaa25fe87a8a348eab3ca43aa91a31e860d3c4bf4755821e34e469e8567286a1d547d081a327c64512240cb85172e2ea42408ba6884f19ac2138add07f60e9c06f8dcf161a0214a244b0d94b2030c5544add87f6470c89c93e123463d0c1d3843995ba037c6e7843916de3bd221cc7cd141e284c5088b0d04c610e25b7c2bf07b6024c79481251b1d2c365b783f316e1109e21389b7142d109e7e2842692ff329465683f319391dbe5d68ac8884f25fc4be842724ba15842d8938301f6429c0a381491ef22c343b74427884e37425d0c16327192e4ea258a9697072e645c98ba096ff2dfc5c14b3594221f341f98a0e96632cc40428b34a71b27fc04289f4a66f0d8c7945277810a2a925d1cb9b17460fcc5ca500f96a232ec639885d18a9321e12c825b04ba403a5d6c085155919ae3358c8717593f167e2808515913f161d18c67194a29746224c878cd6470c5568085196d2eb68e18ba4970f1cb47b04aed955a02142b5466b970e2eb4576866b142d) (ReplayFast.packedGroup 6 0x378413a913c841b45b4052925f1ebe1bec22284ed094e08345a792d3058a131c1cd9372841b19bc12b827504e2373c8e48e9480a7108c1198ecb014a08a492f8f5f005a13240298dcf009a01dc3ff889d0d1e134a029c0a524be416c13a8689235e2c0a027cf5b014a497c7af866f0c1600b40b785c51a6e34ec1068f4d22da13c4274803f00861bec2538e0f1e863d541f28451086618ac46888d3291e177445a8875009e014c357830307ee1d143bf82eb0a961c32106c0a524be08347a1804322d9083610e8f5b099212148478bcd192e21ec37f87ff22da176c01f8e0e834b39843058d8f005a17142208f4d034a20cc106881f104a209c5f88043116a1ff445b8f5522da3b2c30b8423253a3d7c88192091b9d185e3398f4d0b8a452c27884e91ec21ba42538f5f0b421e3c315929d0c9a1abc2a98759122106967308d8f1a7234f40d48e87035e071437d8e951e5213b4278863f2836069420b8547064e09e487b45db83be07d474a8f2900a2529a106cf431e9a17146c7860b02fe209c45b845109e2108c8639189117a152c69b8d3b041a3d54962804f00a622ac316864e841b4b1402680510419114637d86e91eaa3d7c219929c888339846c78d391a7a13242ed8f43008625e40d48e87035e0714a56861708a2110474a8f2926a618fc0d2903d064e198c87b81290562343a4bcc4c90c16363c0168833104a209c3fe88b712f2177c30b86211eaa3d8421a93490c9e52ac03b8e950c563ca40258f5f16be52624bcc0431b1e462c80e84230abe01dc025804d00a2373c74a906504f6427c42845db9cc2182c6c7842f090a423c4bd887903523a1c0d781c511c23a5479492b50c7e3d7c371827d259e0c7c83b90c88bb347bc7af891d054e211442088d51fd6083c2ec85db0c9d247612d82591b9e3a540eb829490d708a447d48478c3e093c74b481d84523c5a40dc6db15c11dbe88189751b9e3a540d89473103e05fa39dc22923f11a8621683f48cfb00ec02e921f03e20242335d385155d10e611486a284373d347ad8709090a086a1a5c61d2315087621a842f1eaa086ea568f4284231a8433f8e2c841b373c8328e948417363c7308e87035e184ca498e94822b06c47aa40d7884607dc0ee8f5525223a52066c0d7238616b4066834b0cd6435c0498d8f022a082c1068ef50436287c1088d1b1c5a052c2d692232675086e0e081cb039e398479494771ea908467ad8ef504ae0dac50f881d0e75083610686f52979083610591c30b5a435c0498d8f02963d6c106821104f23a52108c1af037a39847268f54841b363c50f820d1d9608cc7308fed1fae3d54a03868f1799083615b82571a7234f410e821b04e209d413b8e951b9e3d7c33791c1094e12a423e8f4d0b321bec1bf8f551e264a247a18fd71cc20b7c21c420b84ae470c2d690d70126363c1b582b1042a3bd476582110416070468d8e60841708a4800900d1fd6344c105820d1b9e001c2ed8675032a3d7c14a8e9484233b2c77a8229238616b486b80931b1e0dac7ad88c71fd6210440d82a6822b035c8e1834b0b5a033433590d70126363c08a82111dea19f450f848125c6346c71644819a7234f443593f28423470c2d690d701260b048ab8f99247a174c8d185330df63d0c9ee8f550902501c507411581ae470c1a585ad019a19ac86b80931b1e045477a82110cfb07040da81cf1cc23a547aa863f067b18643334211819a035c1a5866b238616b486b80931b1e48f46758a35284e28ac5148b151459045612882bd238616b486b8093022a09346c791c31cc2071421c4115848609347ad8ecb057a08a48e185ad21ae024c6c7836b1cc220cc40f8feb042202646e785d319d6045406f83ad067919ae33586a31eb619f416482a11de919f68e195108cd719ac3b79139108e3bd48e180931b1e19f40e081b5039e398474a8f550c3e433233ec8472386024c2d6814b1a7234f480190590cfa23be7aa94071451211e77a8215108d1dbe335821504ae0dac1288ecb0452470c7ad88c7106e208c89c82290126363c1268e61106619a4743466ba38619ac1618ef50d460a84a888f5a8cd7470c2d6814b0cd63bd43b791390126363c69c8d3d2006416433e8f55280e073c514476f8ede19ac77a8847a38644e40498d8f1466206e0e7935d1ea91fae519829f14c11dbe3358ef5238644e43b782471cc11dbe0498d8f038228ca335d1c3058e44e4a8793908697035c2d680cd029634e469e876f06960ad441f866b103628fc42393f31c5a400c3f54847856a3bd441f8a3f103a3d6c2d6821d21ae470c8b386a52676010c32e8f55280e2a2a40ec2391cc2010499d47eb8c3e1a9239dcf5b1dea3b2c9f987eb118d17360508dce86970d2c2d688470cd6207441f873b147e137c2e6852f22e623bc352865d0c3e1c1c92c8e2c91df4fcca158704903b19ac2d68d391a7a2074435c0a50281207633588471dea0d2c40e93f310b638b240eca05148602149d4466b8b5a435c1a5866b247a2c6440e484786960afc3358b8e8edf035c066876f073219ac1a58b8e8f7b3a5433791c08edf035c3b787bd107f52dc1f147bd819a035c1a591c3103628345668b3124562a323b7c0cd01ae0d2c2d687bd10361dbc40d80cd01ae1ef41a5881da47a468c4238f429037033433580d6903307a40f58b6e8f7b)))) (q (q (ReplayFast.packedGroup 6 0x1bb4278842309920704016868d24fa431c4bd881f104a16748c4900d1fd61ff445f92091116373c246881b08de3d7c3bb8ffd1d963a5414392e2809f033402781a5273a00dc7ad8d391a7a398406b81a9041a3d540e381b11e523a5409691db00c204bc09a8129063e3782106c5c51cc208347a681a9006e45b476582330c1619cc9308f43006a121410d842307ea21e44708690843749847a18485006e45b476586730cd64d3c3718dcf0d223f2c7af420d835200dc69c8d3d04363d540e381b11e523a5409691db00c204d40488129088e0c9c2a340d79eb600dc8b68ecb0466182c2e284571e9a08347aa84d30846035c50f8a33057a0ac437f89751d2a18c4a5092911b9e2344469805d024e4f2c428900d104205143618945214e28dc0008a270f9a26540cb40d7806e45b476582330ce607cc0ee80d701163ca474a88d111a618c48068821064a25144fe80010672065a269cf551e9a3d6c01b916d1d9619cca68866b05761bfc9a7897509a6373a106d2611e86154c211820c88af00dc8b68ecb0466182c339821b1eaa115c211844f1e861dbc0bf8f5f0b3f209c45b929c88af086c7aa803722da3b2c27886e91ebe18ac192934f0122373c030902f1d290c9601b916d1d96077415d8e95017640bc2e6421b8df6533a0d2c04f006e033477a81a5043606a48658f55036e073474a8f2900c22f947b0808d270604bc8ce8e0f0eaa1f32019c3f50066383a136c12d0122111c22c94a484373d6c77a85c504da00dc2358ecb27e619cc10d8423064a3d5438485ff0c2e28cc0eb8e94864b3d347ad926103e23d0c2428a2a843717141368f4d0cd61c2410d81f1145509b677a803708d63b2c9f9826d0846116c3868f551b9e02642ec426d806e11ac7658ef51eb613c427484a70cfa373c19289431eaa1c0441b86c10d8e1fbc574826c864b07c4966923f0dc2091c0308f5f28da1ef20d2cef5009e34e469e8e61034a06a40df81c303563ca47aa8e9500c24af4a108325204e4d320d2cf5b1dea398411c804f019a069421184571e9a154c7a192610e12292c7ad8e611dea08e40d284231e9a154c7a192610e1228cc04589fd01063d5412a859f1b9e49d43c78e951f26190414481a70d0a42041d792fe8b3f3bd411c8f4d0aa63d0c9308f55155e254c2cf84cd0c5a3d7c147856d27960e6c0b48a948c5b08e4305816f0cde18ac94e88d1116e22d42ee88490d5e1c7c1568745212d154e242897a88af108c11c860b0992113c22d8f431eaa05fc8638827231222dc460864f0ca622e43168cfd05ee43ba0d2cf5b1dea398411c81a51e9a0834384866a841b182c32492611e8605fc242882712f63dfc3f984cf0aa6167495a866b15523d7c3618ab10f3a2aca0d2cf5b1dea398411c80370b8a13c427484a7041a115c3808dcf0d8e069482f91671d9649b492e825b1e862f845ee83f317bd06962e284f109d23d6c01b8ef51cc2129c10687010d7a12cc36086c708ae34f412a92ff029606947a18409229645dc1bf90c8834b373c7aa8f5b1dea398411c860b006a05fc40f900d19e63a5495581e10349083611c92610dc23d0c7af817f0cde207c45a89f91d2a0184a1e404f809e2274106492b83523f6244ecd8f1eb639347aa824d008245b405d8ecb0142373c7fd8e9504ca4a243cfc8fb1e85134e9828e94841b013c0208d8f019a3bd410681a9039e06247aa420d80820834114905f27e511461149032841b363c7ad85c5041a134c7a6870908a2118c8ce855f213e1e3e4958aae89a73d6c7aa85ff1dea134c211870d1b9e49d42bd8e951d96029412391e31ebe4a743acd03519f11c367ad8f550bfe3bd402080a10176091c76586730c2e3a547cf8f5f0e024a74315825d09da2344253949e8c2f0964318864f116e5052269cef51eb6134c22bd22109e1083677a8d8f1eb618641068f4d08a2115c6e7857b230a3b2a22bc0a10082171405d82471d96115c5198aaf03de2b34794834d18a5115e7a68ef50e0a197c3cf8a2b1d2a133412c8a2d0d8e2882228cff1043a3d0c222c4851535083677a80411b1e17145f88f43005e083421184451b9e48243fb8feb12861142222c5c51b1e083422b844508462fc47a1802f008242d47af85db1d2a076480445db80a242147fe420d841a134e6e780410af611462358eca841b186402084e9216a129c7af866f00a63a540ec901e80a73ff488389f8809f363c7ad80cd1cc2013c77a8053005a08e40e08833104a1ff4211860b00f605a48a340539b1e3d6c73080cd009e3bd411c81c1106620844218827116e20943fe860b005a1714029820d1eaa1144a039209253a4a446e78f5f1f3e3a52228cf5b1cc23bd411c81c11066207c7f5804308a23b2c12a8943230e373a228c043081216c40528d391a7a13c4274870109661b1c8a086d28883049403d420d819a398477a81c11eb608e441988250ffa208442180530b8a083476584f10dc23d7c12e82a6841b3bd411c81c110662084421881f201a182c01680cd0b8a13c43708f5f1ffa3a5467c8dcf2852078c0d2d355228d014e77a8f4d043a43aa027ce611b1e3d6c0d282331d96013c74381af038a3a5479482711ee5013e7ad8e61034a08cc76580a50452497c7af860b1b1e1714027842300a63d348b6803f0086383c7a1820d1eaa4a74a47804d1b9e) (q (ReplayFast.packedGroup 6 0x17fc77a803b1a6e34ec7af87010cde00cc74a805904524fcc240842503da3f62212c0a51ebe3bd474a82611eaa06dc69c8d3d1e520a2c6e791792382450484d84a7044a2f5431791151d35016613081b702e218ac33783e50bfe45c4a628431084a236c46f900d116a177446a8193032a1ac43a3877f0c9a01648da9324806700ec7ad8ef500c2075c048808d084600cc22bc2291fb100ce2ff9171298a073446f8f291fbe04bc019443b80b6106e865809e8323017404840cd8ce609648f4941480b73984066805b0e123d6c77a8239013903367ad8ef5009e398411c860b08fe064474a81ab07b23d7c20c8dcf019a3b2c33982590d22236c46f8feb10464aec0018944819b033467a441984be49cc153901724e10f660d582390c164ad413088db11be40344119295000225120c8cf5b1dea398411c860b013e013c23f863f03ca4aac0c882950512373c76583138ce63f344a141919eb63bd402d8e6104721c1404ec04f0172292a02dcf5b1dea398411c860b013e013c23f84991e8600d402d8f55038625147bf882709fe1fcc45b92710c9a1c8c6e8405b9cc200d47ad8ef50472182c69b8d3b0c9205cc74a81ab128a25ec7bf881f104e15348068feb0fe64ad47af81911d96095412c8a1f2576016c0fc8007013a3ca20c8c4c900e234dc69d80a526ae373c12f805527b2016c0c88635087621fc45583131d323c4a0b9c06103ca48fa04fc09f10b605ca19cc49d009d0c9e3208685097215b443883af0da9027e7ad81731b1e3bd404f822927e60ce47a6832724b23f3c12b8e9520663d54464928726910c9e7af88fb064d0ce66c7804f08fe12647a183271ebe49647e782571d2a436c8198f54864f3d0c3048d8f009e11fc8198f55039e0c46a0382ff9afe465c94e409f813e03345258709206605ca04fcf5b02e6363c77a804f08fe12647a18609019a40cc7aa81cf280e0bfc6bf409d8c12207c412900d1fd621e40c892bb118e0fe4188830f013a027c2d2877d0af908360ec8eda82e7363c02781731dea39840e0802d08fe12742508f4d1e861844217897b07ea08a4716887b0ffe482403b8dcf00a21adc74a4173809e11fc77a8f5b1cc2182c11c8d8f005a07044a288270fe64ad47af882110861a44153867304ae3b2c05c925881af0a3492c40cd8172013e066804f01ae05cc10688471cc108360b9825101ae00dc05d83271eaa02848b68ecb041a0ce436e93ae867318147a68dcf1ebe12a433a82691f1223a447388d5106a419c0be862b2382193c74a842303ba18ea193c6ef294508360b980d7006e08320b9c85b02e5087625383d8841f3bd47658e2d252505ce06b820f1e9a00dc0b9905f017638b405080a729a2290c2668a4522c6292a0b9c0d7041e3d347308ef5006e08a412580b11d9608747aa81c30c0a0ce40b98423064e3d0c1f5840f0c3a263420d84191d29106e0e18259069510660bb80611f464dbc0ab434b8c0a18c494888d111a64034410819500023dd2193cef5006a0c9c12c8c87228e3a54190935482e718140e1866b29163d0c01a842d02e6431c4bd8827099a22dc54e91470ca651ac3618aa686733d543028ef503863d347af87070cd6108c94e88d111a63fac410877700063dd210ec24b1d9608a49308f43043a3d7c36b83390352494219cd2611e8628cc0f2832704b23a5210ec0371a7234f412e821d0892117419381a9037e06ac7948e95284204b42a3432782e60c9641092a4843b00dc10d81a9035602440308e94843705cc40f900d1fd6504c8338e951b9e07949a7420f9cc23bd401b85c5041e417c765821d1ebe1b6c351420f8b8a086c7aa81c309921a34114824b1d9608747af86db15c213c46e78423089e096c04c8f4302e6431c4bd881f0b3a46247f588bf041e222c33b848c843b086c7aa860503860874211844f253a3d0c469882102e5087612e821b1eaa070c274948b094e3d0c7c4888502e5086e37694ce81af216c06b421189524702106c2510dea528c05d40d79cc208447aa86051d0e08347a68d8f01ae094469c8d3d0436118c021861d131a45d433d86a4843710d433586dd1ebe18ac32788d70ffa01ec51482bf02d22a2a108d11301ad083606b86f5275d035e42d80d6834b00bc301920916264a7206bcd8f1dea39840e0802d1a7234f406b8f4d034a3d5421a860519a63a540bb820d08c60fac021840f0c3a25a42d88419082e106c7d190030bf61a9405890471f4a1c44432420d9eaa3bd46c78f4d1cc200b40e08605086a334c74a866b14522a6c3838205099a2a7436392e314ae3b2c1908c86834b3bd47308613034a0834309821124d23d3410886131a7234f43c791af0b02165480242118846070401686d70cbe3d7c50f824b1d9609748f782a7000e4a3a0d2c6131dea3d34730866b295a087436b8f431ebe0694106c2291fa238b20d2c611038249f49628a41103e001c1258feb0eee3b2a06bcd8f1dea39842e280d71eaa0694211820d261608a4716905f014a4b8c61b800f007e383c6f083031ec20eac82e420d8c0a07040168825104e1ff445b9209253a373c40d8f5e834b39843028d8f1dea070401684f10db63d7c1a58f43280e4a7446888d311ae403441087fd02fe48241148e2d1b9e1adc7fe8e9481af398477a86130dda035c114821081af2fc47a186110b8a) (ReplayFast.packedGroup 6 0x3b2c119860b0c721b8c1498dcf28e6207c419817f1b1e3d0c0fb82a388aa1992149ce4d1cc21b8c14182a31e5209c46c781f7052509c6016927d104a1ff413842a383ea0a4e9e482c684e3014494b40d784ee1a1404f409d80b200cc371804f04fa077c05c82c280b300cc0278f5f00b202744238d8f01ae3d541388e95037a18ac6c7847f09423d0ca03860305130a8c6bf42718066016404e824983a6346a06bc03300b2301c04ec059009e398404e8f5501ae3a5424e84a101de3d347a18879085a235c94840ef8c0a11fc24e84a11e9a3d0c01a86a081af3d7c04e8f550c56398430280590066013c23f80ef1d9612742508f4d1e8600d421683f510e621e445a88d71b72193c6e780d71d0d03be1248058813b398404e80591ebe00cc027847f0dde184c8358e9501de51b424e84a11e9a3d0c1388d8f0a7607dc39c821b0586451413f8dcf095228b2138c611006a06bc028842f27d24a52124c03304e24b8a10dc3db059103be01980590dde027433f90be819b3f7c0b783e51336002427f80e501de3834707409d80b2094401940598066013c7ad8059045202740668ecb04664642066c5b30452029469c8d3d04e6050204ec05904523d7c7ad8033009e11fc6c7809d019a3b2c0208e4d1eaa17fc10d892b0491086e7268f551fae12640e98f4d1d2a084621a9486819b363c7ad866f0066013c23f8fe71d2a08447aa85ff037a092469c8d3d019908469798032813b363c02c82291ebe3d6c3378033009e11fc69c8d3d1cc2182c1198ecb04363a540d7809d1eaa0924066c499019a3d34a718dce813b3d7c31981af1eb601641198ecb045219bc027809d1b9e09ac94c882b05123d0c24c82111e990a2643a8f5b0c1605bc337847f07ca266c45884ff0e421c2c5c88f60813b00cc0278d3d1a72033413a8b4f013a475a066c275014a033204ec2750139086e7ad80591cc208cc76580a50c16363c1148f5f0066013c23f8d391a7a09c410d8f551d0e0334124cd8f06223d0a10dc05904523d6c1198ecb014a00cc13882230bd217847af804f1a7234f483281df1b9e198c37d8f4d11363d0c066c49f028101667af8f5b0cde00cc027847f00b23d5431594c511b6237c7f588b51fbe033410d8d8f04920a24765946d20ce1acc6e784a700ba09fc428428983d2302c12086230c4a3d847a19021008a383a124c03b03d234e469e8fe700c23b2c8338dcf1d0209ec09380911a8e043c2b39082843703347af804f08fe531446f8fdf11aa236c80680331a7234f46bf8f4304363a540de934911924a647a6825728da373c2478497048245049bb421b8066074c1268fd6819b3d7c027847f298a237c41188db1fd640340198e612616363c0668ecb20ce373c06b8e950362504a06bc27b03ba0174428917b269d0336027847f298a237c4118e612616363c46a88db201a05e40668e9503624a444a2929902fe108c0188dcf1e860294707805d07d642848bf40cd9cc24c2c6c7803303ba09c483d809f8486477a02cc0591c9a00ca02ccf5b1ebe00cc02780591b1e07dc730860b0cde11fc04f8ecb019a373c7e69066819b182c9a7842308aa3d0c95a803510ee0fd204fce610c1619bc23f8d391a7a090c05285b30282095c13a82711b9e3a54319809f1e9a4ad4254949f11b5027e0fb86fb27650166730860b1ebe00cc02780591d96027c74a946d00a206bc31985290329027e305847f20ca373c833809f10750166305804f08fe016474a81af24fa209c04fc7f3256902765a793770936450202cc0330486077c1388a1f259e071410d4033813a3d3406b8f5500b20334019809f009e3bd423f84a11a363d0c0d481d70c0610b474a84250c623b2c327891d041f2344469900d10ea065400083f481af106c02cc0cd013a3d34019804f1cc201647aa80d7045238b47e78cf509424b8c74a8dcf1e86095c216928a81af398477a80591eaa070c04e8f4d0066013c23f80d680b3398401980cd00b208a47cd4059809e027c01980cd1dea016474a81ab0dae18e423f84a11e8625ec21191e080b318e40f28058819b00cc04f804f019a08a46f58d391a7a38b42518495228240fa066c09d1e9a3bd47af8033013e013c066841b1eaa083c76586750942346c7a181a903ae10b430186171d29083e0668033013e00ec12440cd813a3d340198ef5009e11fc73080cd1eaa070c06bc4a122463d0a066ce611dea3d7c0668dcf01ae369c74a40d79dea39840668dcf1ebe027c31f92bd03ca4aac06b820f037e086e1908f2881af00cc1d5903e819b3bd47af8033013e013c23f80cd1d2a06ac25080d71e863b2c4bd84230435035e14592e2819b02747118033013e013c69c8d3d03ca4af431f81770c2600dc050934f0226112422e86630a8e1a4c3a79338813b0ce4019405b83ca50a2019cf5b08763d542ff8ef500b6027c027847f0066027474a81b70c62035c066409d9eb63bd40eb82950c82373c95582891d964fcc1894033887600cc7a68ef51eb63d5402d809f009e3d7c337809d04524fcc6f38e95036e09841088dcf0b660a2c240409d806610ec384809c806710ec02d809f009e3d6c7aa847f0936126424880330526035e11480d727e50a4e2ff8ef508fe0a4c74a81b70c6203360668ecb084b091c06b429383ae190402cc293255500ce7a18f5b1eaa))) (q (ReplayFast.packedGroup 6 0x1da13bc05102d63d5c7a48e5d005a20cc41288790ffa423c03b8f3f084652b20b5cffd04c205aa077c033009e4c1c0778eeb1c6e3bbc7788e7d052608a41518db304ee226c7744293805a3bac41988250f2221e43fe8ef3211e3ba4a568fa9084637c414992091b650a4ea1481e305ee3b82077c033009e4c1c077804706220a8c382930704ee18d414942778086417a077c033009e1c14114848f08de09dc7ab8e5d0c6a03ba13bc229009e1c1413b863583c628ca13bc033009e1c14983862d04ee03bca568f471b923e4c960462d9b461736131857d850a2982077c02d04ee182c41994ad104a108c3fe920901dd123e019804f0e0a4c1c11480531c363a3c13ec02d0c16451c0b8c7d11599014e052828700ce41b406c93b7074252f4648404f80664c1c0528bf1009e05c40298e371dd2342c7778d091de2182c1f2866f0c66123c13e8db3253209ac8e4882b094e22c4600870b0afa3b842e6830305d63bcc76e861520e6316418e89008afb0bdc16f8df11dba0dd49cb427d9a12342c98380a50516417c969814126e60ed42d6839b1165014e0278bf1006609f4029857c8c273d5c11c8e5c80a72fc413e9307014a014c25385d985162c0a2e6cdf102a605548a0940e88d305e423493e48afb06342be8dc90f963d5c29d92988b5f3c3c1758e088afb011c11c8e5d1ffa098429dd00d10820f5c1554053808e4c1c24b8f5700a619b41458222892f08e472e866f00a5123e5f8822904fa38dc7748eef1de200b48a9860b07ca19bc41388cf0e16413c212427d845209f47ab8e5b1ffa00b482b915284fb08a413e8e5d0cde18cc7fe8261106240344348841091b1ac43e382a484fb08a4164404f8066013c13e8047091a123c777868f17a5123e246803304fa011c188804f17a614ec3478e5a891b00cc13e804706222fc498381e305460a4c24b8e368527123472a8e5d1b46392c0178292891b011c24683128547029403382a286230c4470d42a399fe0a1c47283ad01b109f60278a330452013c247846f17e2078c151863f17e200cc13b8db3084a18540268bf11dd2496c9624277805a09f4308827701df03bc6de448f809e00cc98380a5091e38dc70d81e3050e019c8368e4b01b20f541d08a94891f08a40278033005a123c73e8e8f0c16134e1eb9146891f00cc98380a5050e019c83680d9276e0e84019809d9f822b32027c033260e0274023848f1c6e396c72e8e1b009e16bc6d18263050a1a3c5d8404f97e239540178e5d1c6e4c1c02781e31b46392c149c04d0525123e019809d008e4c1c18884d30a760a14247856d9ee63b8229dc033008e4c1c2d78313091a14a61428f7289a700cc023930703c6013c189848d092f3b84247c2df20823b72246c04d005a011c11c8f231eae0a4e1ea826305260aaa189cdb304723722188ce7d04723a3a027d05f014a0a1c4728b03009e4dca04ec03304520274188831308dd12066e18dcb1b92184495a446f9cfa386c7478e911b521156419843ba02633e2189c033260e0a141898e371cba368c218c26314410c4e11480331ee62fc413e83130c2a0ce413b84259dde106e3c88ef2867337243c88dcc862718fc0d1804b17e209f496284230ccd0c46114930728520c4204ec22900660274188ce7d1c363a3c164c8331042210c127c3d7055902761148bf10066078c04e824f054738dc72a8e5d1c96368c0178cf9009a0a4e42287fb252d093e114824f04fb00b479e8f1d1dd2182c077424f845205fc41287fd0c2200b4127804d00ea09dc0928ee084ef05fc41088430c2200b467c914707aa3c92127c02d045236f46d980ef87aa451a066c4e911664c84a08409d80664c1c02cc0a5050e019c836885101b2013e9db84df074222ca019c03300b202740668847049e187c6c792f31eaa013c0d481bd030e3a5400594a8809f00cc04e80cd009e211c6c7847f0942393468d8f431eaa074c0f388190c0600bc6bf8e951e5221cc43c887b00a218c495140cd80b200cc04e804f1cc203340d480ef1b1e25d474a81b124a23d52105c037025903be73086790dba01c40d78e8704163a5431c90651f2a472a066c09d00b200cc02780cd1b1e09dc76589751d2a3984128827d1b9e3e6c7aa863101de4f9c7e3427d84a219e436e828327961d741d4918d0d3d0336730809d009e09f474a80cd1e9a0144016847f09423d0c308842f237109de04e8059006609dc971427d9cc2016404e867900661b74027827d0c824a043668473019a49ec0d181a703b60ebc79482f905ee0b7c7b08e0f11c63c4a066c339013b0164019804f1eb602747aa80cd1cc20104126892b019a398412682931e2e363a149c0cd1cc2093423f82931d2a0a8c1648f4c8547035c765847f09323d0c86d82650546373a164d34911a621d46bf879e85470a0c37494e728ea0ea4162429380e209f432081d303463f5c0258f43280e35fc017926e819b035c765867308fe08cc0668d8f12ea3a540d889751d2a18c406b8ecb046619cc2ff902f1b9e1a4446d88df201a208c46a89450c9a0004018913f1c1e0cec5178f28819b17fc23f92792615027602c8033009e027474a86390dc63d6c23f8e4d1cc2035c765867304660a4c0d48ca3035e363c1648dcf00aa02644668837019a0a8c7a140cd806a0332164c6e320950a4e7268e6101ae) (q (ReplayFast.packedGroup 6 0x146c2ec86091b923cf4331d29920ae05fa304c2610c662fc4205817f24e6370a2ecce891b5205fc131882110860f5c152451b97e205cc6c18d5102fe098c4108843054a0f5413bc2851ee635ea0c9c033009e4c1c0bc848d032634bc6c482770a363a3c269c26105160174052931701ba12d42698a390b5a52ba28dc05d1a5e08a498380a5050e0ce40b980dd1e9e12d430284d30b5a05542788e090846113c018929d0ee2454a13bc04f1b1201741148033260e1c0402c8bf1247e3a3c79e81f904c205fc791882107aa146a0c9c033260e013c13b828b260e05e424680e30c1602d411481930b6216b40aa84f1084618242ec8261176a2c64a5745d99d1a176431ad29d0c5b1dc40bf460997e2116c7028d6522a60a8e31982610815064e9838179091a038c05a80a50546064c2ec8261176a07fc98b92a100ba037425a84d28bb33a246b2844f0b3f49b48be41938cde4c1c0bc848d045202940bf881f104e208480688b50fe6210c12784870f22064c6788d65262e05142cdc3f92a190a8e33780b504522fc4151817f103e209c410900d116a1fcc421824f090e1e440c98d6508b614ee02e80efa922023a071c0a501c60a1c19c806701ba12d426985830b6216b40778b1919224edc3df8643034d134e0a291412a19123627c8cc087f30ed41cd809c84ef00cc02793070e0201641fc828b04ed102e337881f104222d4421848c87f32fc433782290b3616c40aa8e0522a6207c410900d116a210c3c881930e663a4a13bcbf1016a08a498380a502f20a8c0bf8277104e1fcc12742a39b063a2498b845b00ba09848be892d2142309213bc66f045205fc243881f1042403445a88430f22064c6778cf104ed064e319826103260a9485186b084ef02d498380a502f2359498b845b00ba05148be80dd02ae33aca86839b2642428202cc0590e01013e019804f04ee1c14151847f1c6e3bbc778866f059208a46848d0b260e02941fc840b090316cc0a0440b85164c1a1fccef105263baa151c04f00660a8c1fbc613062702e402342a384ee0c4c72b8e5b0cde33840199307009e02e40238ce7014a16cc0a082a31c36538c1458da285471c1498382a30c590c4e13b8033009e1c1405c804704723d1c695930719ce02942d9814105ff0a2c149c31324624b0213bc04f08fe126413b8e371dde3bc4774860b05263bb421982fe852709dc019804f09363bc423f8e371dde19bc16482931b66126477483e50c1600b40b783f71cfa18cc94c882b10ea22c41fc870b0e4213fc5c88ef287ef00cc027849b04ee11fc71b8eef1de219bc16482291a12342c1fb4293845234246859307014a0a4a164c60b24f220ca13bc033009e126c13b80470c260b242408e5b1b4619bc131840b1c3618cc7fe848f9062403443488410d621f1c155440b893600cc670840b008d1206019804704720c4c13184811d1e14ec7fe4481893600cc02382391a56102e67383f7a60e029414281408593011c6739307014a0b2467082928593011c6739307014a08e469582938516050213bc033009e11fc24c8491093609dc114848e84ef08a498380a50526338c6708e5b1caa19bc304869111b61fcc80688491ffa33e470d82771b450a4e1149307014a00b48a9881f104e208480687f310863ff467c8481049e34ac6978e8f04ef0ce4143914102ba5432127c60b2569013e019804f049e4c1c13b8e371de23bbc305802d1dda417c01f80431be23ba4219929d11a621d418183f7270e3bca13bc0470e024c1c052861304ee396c72c85ff0526368c13181a51caa010c1eb8c8305562114a1688d50bc24a74211840a8527396c72c85ff20be00a401f80431bba3954219929d11a2234c80688751ffa30841fb83111cbe13fc317927e84ef011c983823904ee3d3a0d2c433034909de302823920be00fc0218e091e7a10cc94e88d311ae4354a20424f809e00cc114829304ee093c7ab8f491ea239743058833086a00b441288271042451c66987fd116e210c1ea8e9100ee193c1538f25009618a412b8321034d093e01982290592396c72c8e570bfe10d494e88b71092093a164c22905923d1c7a78497886a11c6302859f26150b2611482c900650ce6143847084ef00cc027822905261c040388277031a07fc51942939c6e3bbc7788eed0c1620cc3c888271de622dc94e842308663de477442778452013c019827706723d5c7a88e5d0bfe0a4a19cc3391cb637247a78cf920264c2a19cc66f067239646d185ff0c56098c67c88451082235445a864d0f861ac219cc60b1066209c41088b7108633e46e38339253a108c2198f791b8509de019822904ee123e7ab82c91cb90a4e01684d284ef00cc114804f0e020a4c13b8f4f0c0a18ac9858827116e4a7483f842308663d647bc8f3c852700cc0278701260e029470d828700ce4cfc06c84b519c64c1c0a283d7152a0e6c5b88a3304fb45dc58c4277806608a413e40ef8fd6067c1d08bc8809f00cc98380a5009e1c140778277008e339c1498eeb1dde3424778866f29c636cc14581410b5a171c5fd42938066013c0778277008e01443098ffd105e1ff424782390cde125c72b94e3094e0a4c6d1448f9e8e396c016807708df108c21794ad1e790a4e01985d9260d09de028822904ee3bac71b8eef005a20cc41288790ffa423c77494ad0846) (ReplayFast.packedGroup 6 0x1c142ec8e8a84ef016ca3283211e41093e1278d5b039e3962127c1c30382361a077c005009e00cc983824f1ab6073c0e580ef1cb1093e0198005009e4c1c0e181c1037e09dc6c340ef8a52392a02cc3ad044d013e57e81c103563592002c033260e029402780051a163bbc6848ef11ae219bc02c822901c603bc775824f1b66538c18882850901093e11480e31a12342c151930681df08a407180371a124c1c248849b0ced038e01b905f260d01660028033009e35c402380590e0a3bac05c8eef1de219bc71b80e31b66538c73e80ef1dda49840f28ee9090a2f4a077ceef1de2182c31583d91dd203bc469907f253a3bcc2118f7881df3bbc4108945084a00c47d48df081c7182c2ec8ee924c2167c7768423253a1e444698ef310423ea44a280311be1016602780051ae200dc7778ef10cde38dc07180591b66093c3808eed01de018473e826b23820d2c253842309d503be305949701de3ba42118634849f2fc40b98ee90cc639f2071c60b08fe12643488fd51dd1016602780051ae2017401980371dde3bc471b860b292e3ba40bf8827116e109402c853b0846116c94e8eec80b300140278d71006600dc02e9307292e3ba41f28e371dde182c778866f0e02016422d86151cfa45f4467935f10590016019930701c61c14002824f0c260a4c6708e57055a48c49608da28527093c3098033260e038c3828005047234ac7a38293055b339c11482a3814a1992127c03306260016019804f260e001411484d280a70f8c60b400581c61c14019804f260e001472d8d5b006e39743378e5700a6368c25494e3155e2ae470d84851f260184a4a8e5480a7147451981e100a6392a002c03301c61c14027800507f2093c7ab8f491b9628cc55784851e7e49847a892751d22078479287671599093e019804f01c600141fc82ad049e3a3c6e4863324e5093e350866f05da093c930867d0816251400082a7108a21043f788b5252a1acc2548da8849f19bc12782a31d12538c6e142ed8c161a847458dc50c660154205817f128a3ce401892610aa50ab61fc8705260e0ab42e68dc8855b182c24692610afa098c6e390411b6e0ab44a2803105da367c7d48dcc855b18ac4138821116e210c32687d10559123e850808c891b1234247857d04c6371c1ec8dc2891f3d1479c8dc50c5605fc131840a891b079451943f98e0a4c1c0528179091a01742478f571e92166c74885d91e7e49847a8859f08460d2c12b931701ba46bc1fc8dc08b3f00dc2cf45d9890a2aba2cdca3303c23c94029c3e300a5123e9838705091e147628e82611d1652f42e38ac68aa73d147458e07291a3ea43b08f4a8a3b0a2c53042a382fe12141518e8a891f1c147119307014a0ce40bc8037050e01740138fa32542011c820911702aa166a1fbc1e107c5014e1ea8a94800b038c0278d851b12362c0028d5104c612a415388451082208c40089450002000c0634005809e00cc0718d851b12362c0028d65008e1c14711930700a6361c1ec8d83014a0ce40338179016a009c5198205050e019c0bc90410642445c0d3936f0a390f66216855280a71c1402940058c1619bc0b7863304c20f642058485128a360c000800500624a546aa882b1f5222c438f8d8c81c700cc07183f70066038c0279307014a17641148ce70cfe338472d84810d6e0a146d182570cde386c319848f25311ade98380a519ce08a467086648cff126c2489307047234ac6c480370cef339c11480a522824f941128ad30bc217c40a98fbf0e620b92332c28b090118a6308803507ea465c94845d980660c4c071424f849e236c46f900d104605fc4a28e890002146e130929483273f5412740e38066013c98381931eae39743098d8b0c1600dc0718dcb0a361c047a885d91d2233cc318882b104219fa2ecc061292e3cfc0bf8827104222dc42185d904ae03bc211864f0ca618a43b381a706423c922ecc2a507aa0a1479281e11769146e5f881731e7e3a440bf825f0649038e019804f0326362c98380370c26011c6988e5d01c63a4428d853b0846116c2278f511e7e18b4948451b809e064c6c5805d00664c1c052803702f21c0422d923f22fa196432e81f926be470c1f1851b0be64284705862f1589146e0bc80cc81c7016407141938066013c983819309a7011c82f80371ab608e46c441938066013c11481931cb6356c33784d31b46098c28d87011cb217fc3328e4b0cee386ca1787d122f1146e131817308b6386c8e0942f094e0f542748e4b238607e404944d38326013c6ad8ce119c600cc983851b01c6134c70d451b809e064c6ad805d1cb619bc01980b504524c1c380805908b648fc70d917d03f218cc13091c31c9613a41ea84a7054a1acc4348848832708a4019804f260e064c28d87010bb219f435b8dc924e63a3a35bc6a10cfa102c33f46a184c2098c6d4467f82fe19fc350844f234648f427846a19b8649cc744467f9aca361c93a8d508cfb18ac3198e8c8bb34c1c114851b0bb236246e48f4f04c618143328f230cef078451946658c561d9c1ea864d206a0a922ecc0a502f20a1430582290bb205fc4a2803114c2098c6a88dc31b3e018422783eb26de468a2ecc66f103e209c45a88b70bb2098c6e3862b253a193421187c309d6182625386ae8bb320844218bb508160a9431583d51b0e0784790451b97e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15ec9c440e381c61f443e98cb680b3016400287011db611ae0f783e280b31c0438280531dde3bc43378033000a016427284d908d615be05c8fec88d70c142d986191de234240ba81a903e207646b88e7d116601443d29369032e53ec3df825704d63a8c29885450a8243646d9868901be05147cb4059800a1c04029803300b207bc23591c306d111ae30c81ef277200cc459932108d618640f781750cae431462f836088d744d42b740598e0218643828ee100b2139c8e186350cce024c31f8d711cfa06e423546358e0206a40f881d91ae211ae7788e7d008211ac75194fb0c271f1c226c7c3152d016677080590e0218643828eef11664c8422686670c7e39f48658d71037217662698bc709a61f3c5e5444d8c3205d432b844d218a1efc3a687911de63e74844872e80b31c043828eef0cbe3bc4337817511664c843d293690f7e317c3a6805909d1065e31994f880b33bc40ec8e7d03e235c40d494fb1d4618cc0288ee1094e1abc47487ef032e0c3476e837505a9014e019800500a6176402c858f808202e47ec405980b220fc18945378a6e163c3df45dd94c61f3c52f456f8ade22ca2ecc053000a1c0430c80b91fe517360ea83e28b3f14bc298859b8c8e473219cc0a9067105c60b88a948afb04b41f1455381520a2c032450d945a27dc0398a9c85ff508ca3442ada8862bb46e64053855a014c00280330e020bfc020846b0a1914ee8e191390125143628691c3062514360468127171a06fc53042ff83da0f8c38081ed062648f465887331ea63c9c3b383d5191d0ab602990cb000904f67928f231d0636f478f866f29c5038ea318c8880a7038c002803300a604f40c48d87036e35920c4c1cf036a3a3209ec033000a038c17f8053808211ac09e8299037e014c5da81890e01014e020846b027a06fc14c80530e022982151cc270f9e30b2029c04108d604f40df829903de0a4c1ea8053008211ac3828bf10cbe04f40f7829307aa06fc14c82ad09be20fc60882a3181e303460c80b1162a445460942ad87c6391a152cbff256230aa09ec04108d6028405d8229027a1c0415282ad14650a966b68d891b16361c6b282a504ce17fc339862b282a22dc3e8864c855b0ab441f813d0e020c4a246d3f525c90ab602080a1017604f4380848d045211ac156850d227248f47f885528a1b1c04648853b01f646742a942ad8082028405d8181027a1c04246822908d60ab48ce898d1fc614348ab8c910a7631242bdd1b30e9a1efa156c701055a1e8c2a9c73319623d4c7498f591e823b242ff86730866185a156cc910f4a14ec92e873319620ab229dc3630a3b0eec6fe413d891a010409e44d38fa21f4c5eb448d891a1c041018a32891b02841f182a2884b34cc68f8503199d0a966b68d8b1aca0964152884510821fbc176cfeb28250a8e02080bb04520bb4151818885db0f546bd8f2502d63a0a151c0410c3211ac0ba8a950e0a197c32c8a9705461c943e182ed055b3a4c7ae94fb1d910a8e8398733247a0332071c0e3000a01042358033055a06fc151870102e22a5453083a7081725b456642a3800a010415180e287f31f443e98ac887b32a5c3e78a928623367c6e682ef1b6d0bfe02082a285db36243c88d8c855b010472882a305530aa46c381cb1e410aa60e781cd1af50a8e0d4818881c7001401980e305461c0451942a39db6038e0ec81d501c50a4e6de8f230af63ada0dfcd7704ba096c6e540ef9d863d3c2bd8dc681c71c041f1805987ae2a52002c033260e00140d480591c6e03bc07181bf1cfa494c77682931dd61c147788d091a16029405c848105fe011a149cd091a1602e415641bf81de038c01982930009038e02c81bf1dd61c1401980ef01c608a401b8eef1de219bc71b860b02de3424685800503520a8c73e9253035a18cc7768ee124c23e1c0968ee9245a0f9401a84850d22236c46f85dd1fbe266c1fa8721084640ec77942a3806603bc01b9307014a06fc71180591a12342c71b8005035205e403082a3011a02440138fa31dda159c85080eb0212071c094831f1dc106fe07780591c6e00140d481bf1cfa494c0d68eed1dc248fc02e82ec837f01640778d091a1638dc00281a9054609b477681c71dc103be02c8d71006601649838e37000a06bc73e81c91dda07142948ee080b300140d4803300b208a467380ef037e0aa41889253035606cc72c8e4b19c24c1c7c382ad0e0a421c189cac70f9e2b32156c0a50b66124422d9141238d0aa6019800500b203bc0df829383524c1c0308037014a05e4046809122f60c1413bd0a1233d06fe038822909a64c1a02cc033008e02e400281a901de06fc72d80591c36494c0d98e591c96498472a829305da09da149d2611caa396c02e923f04ef1c142ec8e5680b300cc07781bf1cba396c3378ce119c600140d493070546396431581cd1c9609b472b80591b46098c25486b3116a21041eb82a880b302941439465067241ec02c41bf806600140d49307038606fc0d58277055a3a347418e8f24c23a2414982eda47e116c0318093238604bc2748b75098d0ab60199307000a09dc0df81c3006e06a403082a30e023d446e38cf71a4e3c841368f45095202447c98ab884db018401b826c854700cc00281a9260e18fc14292aa84ef06ac0df81c303524d3c13b8e8d1d1e498422d8e890527) (ReplayFast.packedGroup 6 0x52c0d481df03ea22cc2e08c5f0f7e0ed48bb85310a8a390c06f813f0c5e04f49eb82ac86d31bec2c984b30cbe46bc32d865706d211ac0bb9403057a0ac4723801f0b1318d47488e7904d236a2235c3691c46431445982bd056e011c96b846b054a068c31c841a86d3165c2c985890b061a1c1218368896712cc2f385ef28060aec33344b3a95a164c37d8e2305fe4da43c3878511b20f5c15e82b70746011c23592cf0af61734261841b090a12cc5e884cf155118d631a900704ce372a31cc63504ce08cc72e46359d8e09ac6d745cd9caa08cc75f457b9d8208cc72b446ba5ae164c2c188510142036425f854327b9106e70d82331cf1100e15b88b280b3001402c8eef0ce600ca13ec44d03031f446ef400580b200cc002818104fa3bbc31a8eef04fa12341eb87911de6352476e839d07520e8c53983e306be0b2c924427da60e0a3413e43d9835e35c213ec3d7080612320c0c033000a09f4019800500b206042c7866307b20a4e1ce82fe83030014019818104fb1b1417f418180b20014019858f08d61c240c0827d1dde02e47fb841a830311ac384827d1dde3bb42ff82ff0352495c21181811d460a4c6d994a10b9a39f2149c6c30af5060635d829303020e74110446b85fe0e7423583d884fb342c98383d9014a49640a580b927560dec13e458f87ae00ca2bdd40b0d0112ce64a87cf19310f66983868529ad085e10b8ad4867b08bc75b417182e206ac0db8e5882e3386c0e18e8c80b300140198059067a0f6425983a702e112ce18980b9016e49649838171107e3f621ecc0b9016e0bfc259809d107e0f64a5e818709ae177c36544b39f1e1b448c684d71f4e341a12ccec104b23a2a19ec33d00b200142598032897308a411044b38af6163c18985ad008205d42e0934302e244e48ab853b297a14ac29785330f760e8c1d394c309d612e425985990d7a01bc4968fa28b1f4c1c3428171073a0e9ca6b457b862620fc0b8456f87c6038a201d3070d0a0e74a6b4369814a05e41129405219d0cf602c800500660cf41b4809d0d9a12321ecc28d260d0cf68c6833d0082407c1b4c2ff107e027219ed307210218e417f809d107e14ec1278bd8853f170c44840ef95aa3eba02cc0050066016407786c30d8a02e4023925902360da44a3833d0e1215bc0ec83a901be0a7a19ec3690172011c362925902361a0c1f180b70b8216cc3dd8ad302a60cf42c743698f420f5a077c059006603bc4a382fe867b100c02b40ef8f4222ca02cc059000a19dc07793430d861b141f183a307520e7467680df0d7a298c5038a5314ba2942149c6c3060a1b140ba83a305260e742d886d3003a1ccc16990b6853f1af42ee40ef8066001402c867701de1b1414f85ad261e0cf438491c30b5a4c3c049833d00664d0c91e83690b5a1b0c362867e853f0a7c72342938d860c1435f86c50b820a4a1ebc3f907b10a4ea7490c509f646f44ef40ef8d861b14020934301de075ca0586bd1c8e16b48e190d7247a023c02f87330af503be9a183d70e1206a436186c50d0203bc35b829303aa1af472385ad21ae48f43e68a5b14b2295c58a8a628d6f0f5493346818d860c1435f86c50b8205d42c390f327fe2c0c7cf8145076a060410190c522ee502439990b687af1b84a5e83d707b119de35b867700b2001401986810d821b368e1930107c51b0617f80328c1b3f7c30646819db61c2436693430d0214ec15286bd0c822ba2340c04102ea0bfc2de85ad22ae137c295852f0a660f8c1828ced00de3e8c0ab86810d824ee2366c4b921e60e841f1804110a2017403494b9074213a4804856706c91af635e8daf04b236a2360c5df0da91ade01986b70ced1af612d8eb08d6f20fc17f46a19aa2096c6b646839a5608bc03c467fa1e64ffc0a2920286d30da4154829301de0f543b38bca867b18e419e467780660f5c226457b9f5e0f5c156444d889a2a6202cc00500664c1c34280a500b215ec17f86c524b20e7497f457b8d0a16f42d691570a563e64341828d285a450497f44ada2ee1cca193d42319bd016602c91c3095a0da402c85ad21ae470c25680930b7a4c1c0528685064e1b14361925925fe1a0c1d787870296492c2cc804f15de3462193c059247a4c1c34283270e12137c2699169051a1b52269d1c30b5a0c5c5fb815301d219da256c0590b5a4c1c0528685095a1b14361925925fe1a0c3c3814b23ba4432256c0590cca016426981a90b5a435c8e19307064e1c2426f857b03fe00dc8be808f22ce005c11486a109be15ec0528683064e06a48e185ad0b7a0d8c185867f0b32052c91e86d304ae0f5ca218f531d2618c425646a19a4a33bc6648de91a6519fe2d691c30b2e19de91e92028af71a1432094da89a716b486b91c316e60c9e37094bc80b34c1c0528685264222cc2e086c50d86496497f8e470d061e1c0a59177053e15ec02c8733064d0a7e1ec829f09a50c9e38488b324ae4c1c34286c524b24bfc3618677011607fc19383b507f20ab233bc8b3075e0d8a02cc7870b82052c8bb86bf014a1a140bc865d00b115ee3c385c1029645dc1d786bf0d8a029434281792862016686c87330e2d014e01d92de800b01640298033000a15ec33146738f223bcc332d1570aba1cca331ceef0c6b1e444758ef28af73bbc31a883f0af6027231aceef091a15ee3c88ef30c46)) (q (ReplayFast.packedGroup 6 0x254969839701a5025605c80b30066011c05b82bf0eea0adc32b843f012a1ba432092b9052a123c0d183a1062210d433f8a57153a030c507467f88e649ea04ac43f057e1bfc24c8095086628a41ed84028cef00cc002858f057e084c15b8629a59e0a4e1d182fe842700142c782bf00b202dc05c8fd9000a163c15b82bf0066016405c80470166084c37186e901ae10fc247841b05264d3c2e38593036212cc52f4293827a195c21a8a2884271b04002858f056e0afc01980590172011c059839d07464b4c31486fb0932084c9a78589052619ce1ed81328c5302e4023848f0836171c5188a5f031e29c2109c47f0cae084c339848119e2338c69086291a4d19ce6778ce11a3e3494314c4330c51084e23f813d0426195a144c5c31bf9084e21f841b012a15ec3188433051104ce09982131e4206b472c4663877a37f232bccc3198212042a246479cba08cc7634639966a27aa2e6c06710a102562e68f3c80b3016404a858f0c6b0afc15e8ff88bdf17bc79d84351b0517be216842f1b0d02560198059012a163c15b82bd057e4b5c95382bd008e1ba406b848f057e1b8c2c9804701ae10fc1ed82128b27171c518457b8bfe181472d443f887e3d3a2b4c41b062251c425982650c0a35b421a8e408a8b356c6c482331ad912ee25b8e4505c2377225bc2df05ee37da259ce271c3609946d14213842604ca247c57b1e8d100e2018e591ab607447254403880607140e38d8688073c840e48d7a86d33d4476182691b8d0b3e92e8734842706ec0d88e4a833f06840cf85df0016061a04ac09500b209340208213057e3f62149cbb70f9e2eca109c0950082016412680bb014245b402c824d0066084c16081d30b12391a109c0590333093402082b51fb104fe02e8039091d04f61498d3e81cf45dc39b40d3833e068400a92dc812f1efc9d393c0812b00cc02c813d0dfe04fc04a825705620ad415b804725ae100c3d283b9076609fc18882791f5a106c0698055006e525c05d8091003a025c21183690b9a10fc2ff83e50c624a2c72e8e270cde1ac447488e70fde232c41a81990e16084c16782db1c89034e2ec80d301ce106e20d8e8e887f39641198ec286d33d3c72d928b1d1d0a4e06980e7836206f46ad4095827e00cc02c80950b1e0afc09e86ff25ae500ca02829305fe14dc1d1819f0b120da41d4843f006e023422c844701763e8c05383db089605540738f968897055c8948bea887f4b5c1d1819f07b6288409980d3037606f46bd4369857e0e8c0cf8589027a0f6c52f934d0dfe13a41d48369110604dc4d787330f7e2e8401f84090c4e3f6a1b4c7cf19bd0c461058dc885274b5c050903701760e840a2800f007e055c2d883db07361ccc1698dda8417368c1198dae812b04fc0198059027a1bfc15e82bb012a3d5c7a78e5b04163b12140c60503924b6c985420b8bb2391c0e482691b1203346e441139ada362c1348d5081a739646c381af1d19025605880b500b20aec15e813f006604f437f88b31c8e4c8404a858901a613a408985370b82016414d81a1033e43dc2ef85eb0ea2005c0358c4f0ace1cbc9d3836705b644c44cf8311278e09a4792411382ee14dc2e083bb0ea6044c42a85671bf9034e0bb85370b82034c62f87530226446c297885481a740e40d087511741025602c82bd006622cc29b93211c8e0aec2ec80b1016a04fc09e86ff0536019414080cd1abe025406984dd087e112c00f80df028a0eec105858108fa055c2f08fa9203a4e0c1b3899f0266099c9e3420b8b82151c6b590d90c423e5c0aa881081a7462c2748409160e179c2d88dfd029e051407b8156812b00cc02c813d0dfe0aec06682bd1166170404a85810b26165425a84bb0f7e47dc27440cda69e1374a05409580b20af401988b3027e35ac09e86ff057602c4140820b012a490c81b80df1f1637f403484dd24ba191c06687330c4d025602c8033027a1bfc15d80b1057a22cc14085d91abe19f409f8e4700ca082c29b85c1264208a40a283bb052605542cc87b90f06495406984dd003e214404a85670b3e0d9c2fe813304ce063c7138a6f1ad904ce7468e1b038e3a0a069c14511664c8427484b701a63e5c3c883690ad204cc850923717ed0da692e850f06ce397c79382df1e210a4e0a281570b621ccc4084281a56e0eec8e2420b8a6e052c1da93a700ca4c5c06f85310a8212d47cb8dfd02aa469209fc059048600cc09f82b725a60a4c019413f84e604f48b68037007e090c96b809f05824b4c2f488b31e364e9c0d391a506c6080209ec6fb027a3d5c7a38e5b027e3b1433a820b057e0af415b804725ae35147478267050237240be94e285030af496b82b7147240da105cec50cea1bec7a38d2f1a560da412b82b1056a4b5c2598e8f04fe372425494e3239206b46c48f23006e0244224845d04160a042a344b3856a4afc1dc88b286d30da416081df09650da637d8f4704520aec1b484b39d1e099c7234369a0ca18fc9558dc91b12013425490fa827f04f472d86fb1e8e3d5c052824322da4b5c01b8d8907ae0afc15b88c5013e4b4c747866d027e06bca718dc8827b1bec1b4813d07ae0afc15e82b7008e4b5c2bd82ff18be0ea496790370b1211ae2e38a5e827b090c09e82b7055b0a4c969413f8736036209ed16d006e0da413982430df6027c96982c1169e) (q (ReplayFast.packedGroup 6 0x7746a2897504b60da435f81c729c1049e0898327014e04cc9558d470c8219140938e47116606fc29b93b720de25cc31d4127814e044c1938133255619046a380050746049a099c13307ad05c60f0856e8267044c1fb80a68227001419381130266029c835817105fe15ec1eb82bd07460f6c0cf8402826700141938133024e044c05383d703be1772093c1270549077e15481be8267044c19380a702664ae20b8c251058504ce17f83a307ad044e0b881330626029c0b881db03be06a419380050546123407182b907460e74351829302260da4a70876704b10c4e0b880050dba0c4a0b8c327000a4b8c0b881bf0bb905c6193800525c6029c32083130dae1b6c1eb85dd0d4205c41f18359034e01b44b4846325f210cc55087cf154905c60b88eec864f0f5c1d382fe85cf1e3c5634297954a3c2c558425b9cba368c1348e2684b311fc25086771e7e370c1348ebe84a7210445a86b4831300bc88c41719b8e096c7614127a5c606fa053c189014e0c4c36186c5024e502c00286db0dae2144034896908c6094c06f86dd01b605c497183a9175e133c12c41278312029c18986c5000a1b74971812684a71b5c36e825284b30964775421782f20f1c10b83c084a7216c0ff41fd9e8a36142198f38831312341938005031222cc05382e70d36161c36b86dd0cf2094c05081ff03fa00dc02e92a106be015c8be85b1052e157c9e59311073605148bb81570f1a17e49b742e785ce0c9e00280a70dae1b7468d8326831300140c48deb116615f400280a70dba1b5c0fe805706be19e40c481710ad200dc05982e700ba45f42af851518a24c4491b936e85cf0014459920f1166001405386dd0b1e0a941d282e68afb001405386dd0dae0c9a2b4c6a50c3a186c29f81fd06be015c4c191668313001442d80a7000a1b5c36e81ff031214fa260c9c30f8a26ea22ec1611bf9092e0a2915e83f70fb41f784c0814f00141258005014e07ec05290ad076630da22cc5b31699111e00a91e48497092c05342d3801e0b4a193c1710a7d08861cb839f0441086e05290e083f722cc002920f014d06262b48e7d0ad206246b240db90b60012053c00510b6029c17f821b000a07ec1d380db092a1274151858f0142162206dc21b05fe07ec1d380a70a6e170406d80050546163c1f183a900ae4f2c4278967167216c40a9900483f7038c053c21b05fe0f5c1d3800501b6029c3498697093a1c1c711832700320ea481b8126814f086c17f83d7074e001406d81fb08ba07f402b835f0dc21c1c01b85370b82399405386950d321164223844f0afa48dc4c1457da1b2166a22cc4e9011e018c9268ba0814f00dca0180bb25ae459c7d180a7292e16c422c89830b323d948d9445d83f6086c1eb868101b507ee10d82ff07ae0e9c00280db03fe259c3768e23024e02840fd8695064e0ea49214327a1b219fa173c3e306be0c9a0fdc0bb007e00dc0fd896700ae1a948398b3884370b9c10d800504a20b1422e857d01424ebc24a849d0b130ea4a58457d85ce086c2c482a288bb086c24643d98022008c08042e781b60acc071821b81b604ce15f83d681b715ec099804f006e05c433983d7000a15f406d8171009e4abc6a690792766086c31e83d909f233246848d31098a37ea06dcb8d247e036a10dd0790cd2117491641338ce600141288133217e17a41734133843604ca13bc0b304ed19ce1eb8673009e05c400286ed01b60bfc36a86e187524f2a36ac00507ae19cc02781710dda036c093c58f0bb9036e01b8299074a2e34050934f024e036c22492270b021654a0f83e28ce700141eb86ef0ce50f6677591d31d1505c60b88e7d24a63bb2027c3d9009e39f2369c70f27110a4e14980968da34adc366d2b9037d0aa61ce83a311d906fe0df90c083a30aa47768ee103a235c235fc0610d7e44b2127c24f1c6e35c40e48eec8d431a846b846cb83b2116c01d87748d83098c6a846bf86b6351a35ec26b0cde065a35bc83300a24b1a341c26120463ff2340c1f907c519fe9b487be8cef10cca428d7e8caf20cc3b893488c5300b496488328b8f017c7d545939f0e04b4916458f8d7a531a140c7670501133e5188a290a7e133c3618a2c8af728c43e78a348ad3350c0db81b51b0d0f6602783d91c6d12ce7ef902088d706bc6c743118a06382a156c4ef0e5613c2149c6431702087a109c3a31a8d068e3898fbf02ad04fe75b8f230466392a002c005062600ca069c0d329923a0a069c0d3035e37fc72540d39ab606b46bd40958642100a02cc067267d00160698059012a138c002858f056e0afc019813f0dfe0a4c95c413f8066034c002858f056e0afc31440d380b200142c782bf017202dc7ec8059000a163c15b803301720ab402c809509c6479c002858f056e0afc01980b9008e02cc24780d3087e068c09f83110426106a188c09500b2001401980b9008e163c15b84e308d6123a09fd317082a04fc51785c70266261a109c4b30362164a0d1c03300b202e4023841b01a610fc318857b012a138c2478423000a163c15b80b308c6195c09e84930c9e234480688c90ad2068c47883a901bd068e01980050b1e0afc29f40d380b2025400286e322f6138c01980b9008e123c2c782b705fe11ac1d480df0b110256002858f057e016405b80b91fb20164002858f057e084c15b80b90cee) (ReplayFast.packedGroup 6 0x48d431080b9016a462c338d0431f450c2657f8308888f418c33843098efe157c63884471e2a2e9c656838b0286169439685dd0611111e22387f387161772223c33314e61d0c1c58a5d088e2e723bfc7f30efe2b32406c5a114361ffe0a18fbd286d1fce2af8a848fd71f7c01947cba46e3aca2a8c38b0aa10b4e16988168f7b17747aa407d93e627dc03e89f48f731d245b447a987162e1a291cb110a462c123cfc7951b311dfe80d8a728e0f2a0c9a08a168abf0e5c383855f0edf2bfc1b24345868a29da383c39b07320e5c1ce876f0b6616c4383855f06661dfc3cecba717522ff45ce477f854a14fc17f872195ba1c843bf478f96a22b7c0428b3e8eff31545fe8c4c8edf1c1c2af839d072e02e45a6853f26f21dfa29fc53f0edd1dfe50b80ed06660a943c780ed06660d9416682a505fe1c843bf8c548f1f2d4c62b8cbb059a1d0c7c68caf28ae215a3c5c71f15911e1605c811d136d0a9661482a521a11dfe68a921a8edf25fc5b0470787320e6c1cb87068ebb314c5e9474782ca2822383c7470abe0ccc1b282cd0eba1dbc3838bbc8edf1f148718917117228d42aa8f2a8ebb0ccc3ae870714e91d763e283330eaa298c3908a1a8eab2ff43e647478abe0d941668747073a28da3a3c39d14ee0bfc1a2ca1d15a229943e68345206226a23a2c73f13a51cf639f87790f861c8c9b690ee8e6b15545854721820e240c87147098e4a15541a2903122391c1e2aa8b048abf40542af46cd94120214536455f86be0e6c66f855f073a508a2afc39b06be337c1ac835f073a0ccc383872100ae0d641af839d0e121c1c50485551e5623f446191bf017202c4492892914221b349d2936f141e284c2af808323d91c5e2aa8b0515c51c1e39a80850e2e1c1a39ac16513da1cae2aa8b0b25d11c263848bab0e120d7c65b816516a91c263848a188e432b7c5d4871f8ab62c12384c35906be0e749bd80850e121c5e2ad8acb161602e4622470986be4dec384470d8e86437c7954709810a1c1e05c8b3e8dc345bc73446d985ae2fda36bd2e309491b5600b92ca8da3540c79446cd89a2499235fca8717d22a22351ca251446406c51a46a1a03627b2340cb2320362d1a33fc6cd0b1d19de84d8f288b0f161c568467391da1b422c3ca87212629d2296c52d0b0d0da61a883688807100c5aa443d8b4610f223bc477293909b60f0826c869706c41a54643807a525a320c62b253d15a62658568812b1f0c04a41d18f86074225bc2f1096d06960e781a48c7b17fc94e42198f16086202cc28700b1173613d85cc80a7075c02942fd85fa378a2bcc1bd19a515c62b885788c77505c70c4637835e4592002c0051de917763e080048bb31344545459b8b661cf22c4c1430f59161e295814127823ee22c1c04702b515f63e880848af70eec535456987e6168c2b4448988da104c26588ab11121222284c5a70a1115be0b18a108ad3104c489450987e6153439692170a09133e23684cb27a912fe26f94bc88971f440b844478e461694877890710a5100e3e18b5687ef1f0ca7743c78b4a1f321b4c55b0b4a0da2128c251155d00667dd8c510032023a1b4c0f12302203470a424984922d0a198c10f06ba04ea02fc9950f99006602f80631f61002e005801b1231002e48c84470016006402e80ee86270c4c4f843278b8a5132189c351152d0aa62b291948547169470a42938bc22c7212dc1170662053c0b0415b9486056c502425982c62872128cacd010a2862124c163173109160b18a18844313944f082138db2388a0fec7790e7e18dc4e441e59566021450e41df833e1f320e8c54f0e46169428441bfa12a067e2d290ba82e327fc093c1631435044e552807313fd038e9c689e481b728d4055c09b1405029e04d8a12812b1694391854f21fd021e0268eb480cb1a9c3e640338066001600280a70226019413d808703ba25d49558d470c8a036c16386f5012a0eec459409584f6037c8e280ab097d021e053811300ca09ec832808701b6038c95b80950bb1038e002806501c6036c08980a704f6019c15d88b3206e0eec0d385df0c8a1bd436e827b0b9a1ea48b986a481c7038c06dc113000a0194053827b01b61b7437a82bf057a3a0495b85df0bd2191435287390742037a06dc0a70226019413d80db256e0e8c24640db814e044c032827b00ce001415c848d1c7e0e8c0d34087814e0194124800480cb029c089806700ca0a5406d81271a8a021c07180cd0e0d036e053811300ca019c0938d45256e036c19081d10bb1036e053811300ca021e65f83e280cb029c089806702ee049c03281e503c20f8c0b880370142502c459932110961b0c013917d028e42842254065824e029c0898067000a036c043819f014240dc42885c311660ed43618537077641b40d38af70e0e190c989806502ba26442c18e0302ad067e04380db024e029c089806702ee00140509037033e078c1ac805710e2069c38385eb0bda127462c81bf004e03dc59c41bf801e00fc773408781c6029c0898067024e214481b80db000a067c1ac81a70c8a21c43d48086833f0e8463641338bde07f2093c1130522029a089c0a7000a0c9c0898061024e07744ba88471a8e351409982c1048a1764723825b06d2071c19094e08267044c0538327024e07746a3907b000a211c109848d054a14fc15e822100c2)))) (q (q (ReplayFast.packedGroup 6 0xe2c87e8f27120a0cec854914f18ad154663a855117fa31aa29fc01905720d941f187c1086f0f241acc3591f7a161c6df8a8687930f2453b84cf14cd0f2680d870886cb02e49e1435587520a9438383a90032053c15c83e30f820a941aa85a106c90d5600c814f05720f8c3ec87c1079602e41aa414f803202e43aa814f054a0b4a1b2ca1b14ea1ffc54342d38e66093438f414f854a00641f187c1029e0e9c1d280b90eaa0b4c29f873506b61dbc3ce870d0f723152169c3e30fbe1f041b28437150d053e00c82a5016a487405c87550e661c841e481452336042c050871f02ea407c16985e10bca4e7c35181370316055407a814f0b311a8e02e90a102990d962aa86a3242a0d3c45083648e430f8c3ec8721158d1d569c189af214e48dc91a84008e430f8c3ec83a90f820f2c1a2ca7306aa203454342a5803202e4166839b054a2c641ce87c106120d141ad470da2a2245c45c870d010a2dec4d48b9c8e1b31144d487cc868b1f345388c6115910c263e68fbd06b21ccc1848a091436287419d87548613152c18487790ed6245448d8655213a230c90887990b9212145588b0b14d90c262a58a7715a2041c40a833b26121c32152c39907360b3405c82a5057a0e74246834506110a9600c83e30f820e741cc839b059a02e41528345878e3ef43e683450a961de43b58915122e246c32a909d1172230c9088799231212145158ab1223a29b2152c53f0ede1e7439082a48edf0d3c19b8c548ed7438c8a88a74868b0d1451b475da052089a38fcbf720c60c5a338cd4b1a82140c66a455f810643c22abc07f2999154661a833b18e5133e98a904488fb0d3c9b8443d9cda3cc40e28d9686bf1cfc391876a86b72b745d4414f829e11f21acc59d0f990c261848ac886ab314c5574309891a0c1e5d68a1680330064184855f06b20ea41aa835f06660d6c1ee8307087a31cc38f8c74887b155c1b2c43d150d0d6e1ad83dd00650d6e1c589ee86b3006418483a10abe0d943b483dd07520ccc1838a83150e155421e43558fba52da184c01906aa0c241d1835906660d6c2d687dd221a152441f8a3486b70d54184835b06b20e8c26780b90a7d133e2e29282861300642af83330aa2015c1af8309099e19c4a828ba717522e145bd87c30a4519c62e2875d2491133e3ec93e1099d0c26184855100ae0d7c00c855f0ce2541438346718666491c0b286708613154402b93e100321f642d8835f0abe111c383924907161774184938e8aa30d5400c855f06ca1da42a88b6516c22d6c80d8b5c8aa31a8c5dd8c4117ad133e50589e514120e2c165880b0bba3c4c3e685b1088d0d561aa81a90032157c05c85510efe1dbc1b283a30fe61f0c50d87c105fe2ac42d68f99142a48f455d84cf15491fce50e87c105fe2acc2d68f99142a48f455e8aa7099f133c3e6476f86b61dba3bfc55106661dfc1ad83a30352038c3f58ac9142a1f7429d838b0226363a3f5c55b160a07923bfc55103520d943b7c7690e0f1c1c56445518b8a1fcc199855106b60e8c3aec6710b8a337c0b29207143919c64ff9207140115460d4833306ca154421bca75143610dc7088ad0880303ec20086708aa315542d08437242a30ca21bc7d9074e42f42a89351086d154621b9383214e03ec20092370ce110de39987a90f990d560d48355023a0d9400c82bd0abe02e41d18437150e1f0c5444437835204741b292450e6a28543ee8093247a1ccc543872506423c0c6ce81b51d390d5600c855f0aa216b47cc8a150ed21f744a38b23163e0d54595923d1642104c3258437164915462a8855f15061f3c54345518abe15441ad92488aa3157c05c87350aa2299a39acc73170a021463345518aa21c265438735151115461d38a8714161c24529430985960e2c7894307871600ca00cc3090032157c18383a90fd60e2c5434307860e0c2600c8aff074240541b243078abe006405c8309060e0ccc1d487eb071627f42ad843d960a2a22183c3cb06be0c1c3ae430980320e840d4876f0352006405c83a10abe0d941e59483060e0f7439987251ec20e2c40b4019887a00641ac8a350efe10f400c835906b6157c18487c1247a44e429d873302262a1c7de882c86130d6c4ff8309150e1544561477f887a00641ad8cde887b206400c83590efe206c3e0923d196210f2416c38b1b1910f62d687c10ba6132489c923d0f9a28cc05c843c90371dfc2ad881900320d641ad855f0666206c9f08a85105a20fe5828a36905b28642e28085107e0e2c416483f8c962abc2708aa2905b156c2e293bd03ca13840498669154e01cc6c3481b8abe1dfc54285510f9920662af877f10320c1e3f98306903320645d287851033059450c481798a631a23bfc01906b627f22a8c77d0aa100663bf801906130f7491e401980320c2466f43078f9e31c200cca730efe16c4184855f102e206440d8447020a48f43e093e10aba1d0c19989d30e4a23dc426909d14160b2c1c58b11060e43f478880ed023e169c90c8d7900322e6a40dd3e10abe156c52e8b0b151120663bf923d0f824f84184855f0666206456b852315c520663bf923d0f824f842e283090abe021452e8b21165a13845858559163d205e40b855f0e0d205e184855f066620463a188a124911dfe1849228887b2abc551864b00e610f2184c3092706497485380fb246e) (q (ReplayFast.packedGroup 6 0x10dc9f98eaf046a3c021a8c3d11dc9030623a90030949011e52680c106a2011c52783bb14760ed480d8a3c862b0cd416583830e5226a418a886c86a7011c527835107420d4c0608a3b147a406c5264353876a0d4602380c1140a293c0b38a3f06a20e7451e4351818228145268047149e059c51f901b24010c663c3814b0b820e041d9934682b7410c25b40f786a21c944844047818203dc0b28453147e011c50283a10736108451d40f793d2056c3e68453147e4f7c51d8453147e056c3e682cd27be0d4c0838a3d0286011c51e9093122e21643a4815b0f9a03ec9c185b116ce4fbc165889901ee0c62229c0c102d2059c4f48353940a056ca4187cc82b7056c229851f16d5056e0ad83ad06a5056e526852302b628fc9938915213a1dea291cbf30a3f056c51f80c10a17152c2ce81fc88a7056c51f81670181056e0ad835394762934060854b1615056e0608397149a133c51e40c1818229242d68a05028a055c0768a4906a6293c5268be908a5030652480c1147e011c0ac8a4b128e056a284c3911e5103060608a4c8843217451e4369a24a3092060c35306d20d5c21080c117ea058c0a58a4908a60d4c2d6804716da0eb40ab945917d9030621083691492114c1a985ad02c61dec5b6890d028a229c060815688430da41ab8a4917fa114a1b4ca4908a616942a781fd06d2052c1e5835314922c042b2947b2162026c3a080f916da461c8cd43699492114c39183cb06a6011c21083690aca51ec3a0850915662fd4433912120e9142622984618b4a153c0fe436986a629245808af3070e11821a9ca4906d228fc1a9886326510d4e43185ad076a05141dd815706a603b4526804708a602fc902909917c6242c3bd43699492218c9f087db073a1f34210804717f21ccc3d48af317e60da41a8807328fa52dc50f44b7816e09da246c5a11955120e97087e288c351ac229c7cd08a61a9c91e85a90b7a13dc0a2948102ae27a407f8ad30f66053c52744538f9a157422987411495114e2e28582888b1a9c24c87a2888708ec1178ec31d921d9475b4437a7e608b411d8ed68803110c2298546879350cc1e48e73046a38ca1e4c231047a3b5a1b2c17923e50d7e04c880886b702448844359846a36821aad2d302350d160548b4f0f1216621a1c9db1dc10bce08d83b925a509461c58d0283cb19ac563418f8f5603de25b82f305ba376200cc01901ee063c1d18b4b0816079407b8019031e2d2c2e283a1074602e456683510fd507960c780b101ee00641cf8b4b0b8a0e841cb83a30dc209444fe926b27be03b43e686bf017207945f48ab1154a0e2c28442a58aca155c85042518b8a0e8427081e513fa49ac815943501da1f348508be912ad063e0c7825101ee0e8450d418f854a063c1288ac885731df49fe418f82ca063c12880f7003227fc56893df0ef20e5c543814305710b4e5ba93cc85731f342d087331f7a0e2c64994d91e4d094612882a5831e0b4a128c0b901ee0e841838251017203dc00c83a1031e0e5c15290f90b420d0c0b28a11141e287415c8a0a868727cc4fa8a0113de0ae62688460854b16842aa87cd0e460a943bc873f22a20d7c0908911122a1954282842d0889094605c80f707420c1c07b83a1031e0e5c12882b902ca28742678a0a857327bc2678a0084a3155407b818f072e006408793df0ace04ec07687cd16fa1afa0c7c3a301ed053e2ad8351160903de00c80f7169629cc0a780f7075200645a5840b01ee00645a5814f031e2b341d480b900322d2c1cd855b068e1d0c128885d1509094655991fb1511063e07b814f0b5a02d40a283a5075200645a585bd031e0e6c4b289fd2386466c15490b307be2ddc0c8418f8b5a4ccc4fe874b2335053e00c80f71696094405c82b913fa053c20585c503ca0d641a2414f80322d2c1d387db2272053c530818f15450ae605c8251003203dc5a585c52056470c43187cd0f820794871891505722b3450c848315090ae63e082b91421094600c80f7169617141ce80b9081609420f2c1e515a10c267088a82857b100485342b99c2229f2152cab31e1a2a9a0c7c1a9068601cc0c780931ac623b4a6192b71a9d053e00c939107c503de0a782a50b620af415c85c3017205140588157073602d407b83a905a6259451c900f061231e41a28c5b133a311c07792330a3e312a1a2cad110ba2a1a184c96f16362d642858b4301de48cc3d7868085730ae415ec14f057a0e6c1d482d307920c2463b878b15950c2658b8b53164e0cec29142d380320d1215ec2bd28460b4c53882d3057a0c241aa8ba906b3156c1a38b0486ab0c24169878486130b4c0a78308868b1f0497d848c85a70d143a382d2868b0af41a28165068e15545828a1c868b0af40a7834506761c5a1a2c14f0e560af615e839d0e0d0c2605c878e857b0af43a382bd05a7053c4f642bd829e0af41a3839d10210af60a7839d203627ba15cc14f19bd0a960a78019054a0c2415e82b90fbe1234169839b068a0d643998ae51f7a3cda184c2a5029e00641f187c106120e6c21b83458aa2403a184c14f054a00641f187c105a702e4184835b0e1a337a152c2a500320e7416942a580320f2c1f1839d07521f043ec80b9068a1c1a0a7c019054a053c15c83e30f820d941aa853f0aa232ec62a8cad18e62c2487145518e661c9468a83c70aa2) (ReplayFast.packedGroup 6 0x4c1b240cf8026033a28fc0132465096e009825a84ef004c13b42178026085a26cc0130b3d11a60098468853f004c14f40ef802603ba25fc0131e5912ee0099192829b004c0a644b780265032241c01328211016009840488a7004c9b4443d80264dba21bc013233d10ae00990a08843004c85943ef802643621f6c01321890fae0098fa287b3004c2fd40278026009a1b6cd3707ba345a07bc73f0ef20e5407b4355845a4d920fdcef903f63b8a1a7cd571c2e06e471241ad847a0d3c6be81ad1acd0d3e0e281af1d090cde19b8e6704623b3a19bc23d046a38aa182c305038e3a92182ce1b0376392a177c43d05de071c0e48d8085df442c72942df80325072165c01906aa0d4a147c337069e30f2058c0e1003202c41a94283849a074c0c24255805a06bc35b4221871249220fec1fd04423c241778f32844307f417d82e11e3107f67098df905c63802073c5e10be2039a008c0bb002224e20c7c5a10aaa07f2008c255126600440c787cb044203ec076877d27fa1f3212ac0bb0022063c08d814b0b8a17e40ba85e702f6088485387370fc64322110c221002102e605c8046844305a448f421384120e14765418f8fa600460088023031e084c4be83b50776269c4cc83ff13b9084e04d89dc831f00444318023017605d40bd923717ee0d8c431818f02c6084a0c7c3bb1249046e3c3912e802302ec0088938804702ec49c40118236252c4ae80110176008c11089632292063c8e14221829e2602011c94b0236008c0b182212386247a110c6fd0441008e0b1802284434524109c09b12dd008e4a580bb28f6247a008c023002247c49d182130d4e1bf405d87e08427008c00891f1274605142d680bb240645240c7c6fd0fc1046e4a5817902ea03842d685f90bce046c2b2855d0e6e0f64759411b8bea179c2e7811b221904860c784ba8237127497a40e184aa046c02340bb80320d4c2fc817902ea05ec0708121023602ec1ee905117ed02ee00c80bb06a50486070801906a60f7c05dc395017503862fc81750bce05ec07083db17ee1cdc1ef923c81c300641a985f502f205d42f3811b23aa1a7a05dc01906a605e40ba817b0bba39847898ecb1c5a0b7c11583db0da102c61ef83c8802b004c0d3801500ce03ba012c0b1008d00867688f548037424c48a90e700320d4c1c482cb06da082451c40138026364c4a7801307d6497449180bb1279004e010812100261f444f14013a6360c1401280e12386004c00d85ad27a2023c2f285ed024219842fb872f07d63dbc6ce8f67086624fa090c305004a137ca5e80e1804a0c14070812109be084a090c0e1024217942f9930c81c3009418285f313c208841418cb309b6038480c8e228507088401289e10bca0c148ec89cb004a2784110802107961f844e791cf004226ac1c385f70bca1cbc1f589d7086e4f4a110c02513c200842fb85e50e5e0c141f584df1c461b9c36f91d904424c6c3e6893f12820fcc1e88ef684430c1401284df1c461b7c98d85e5004a278418291d90bee1cbc1f58f4b1ea63d0421689c7090a3d62090d405004a17cc2f289e102421a7a010c955004200943ee8220804300848e889c08443009425f8304824308843d04021804a17dc2f2872f060a0fac1f7812105060a3c26f8e230d8e00842d5822113c21b5c7b08ed90d361b74023822d1e050086182802509be388c36385f70bca1cbc2f98021136600641a987dd04461a947b08ed9046a3dc2147c121051e0fb429189b287db009418285f30bca16ac4f084d70d3e00647e1428f804a0c141f68421287e1edc14744218506048401285f70bca1cbc2f989b30d3a00643ed89891ee10a0e09080250f820a0c4e7828f896e0092141c30507f60a3c4a3842b13a1048601285f70bca1cbc182801307de17cc1f6847f02420a0c1fd84df051e00641a986a528721a3c76a8e711eb208b40c382bf1dfd0a3e49b89c0850726fc00c847f280903862f285f30d3a009418283eb00260fbc01093c509b63e448ec8e2305060a3c07081f12729048623f81210a4626fa090c025060a0fec26f8e230d52048421087dd138226e44e289b11ef642bc433442182420c1401284df08fe17dc2f2872f07d617cc7b38f69090a3dc4352801925d9048689b8025860a0fbc05d9321129e108401289c1137226cc3918f0d1362114c47894bf0fc61aa40904453817626fc012c421128225544a7895b0aaa168405d9321060a0fbc2298e23297e13242e488bd21524544012872501764c844a785a10aaa388c26485c9118222e445f909d20ea47f42418f0d134a0ebc4cb448393460ebc4c94025929e02ec9908013004a008400d89d90fea3c344e6445392aa256c05d83050d52120c3618725024310844a780bb264217dc2f2872f060a0fac7b381211ed242ac26e92d882430fac05d93210bee17943978f67129e1684242812112c110864aa8421125a02ec05c804708a60a7449e4453860a255426c91e7263602ec99085f70bca1cbc28f84531e05147e3f186f1156902ee05d8954886f1ec44f141fb8eca3bfa05dc019060a004c1f680210a3e0064009802101760c142df84d9084216cc0fd843722dd148e00c94048a3f456405d44b795ea0c121e7c3cf07a20f4c79143cf9dde0f3c77144538dea1b747114437828a0e6c4b24421860a13643638e228703))) (q (ReplayFast.packedGroup 6 0x1c8c05f854f0caa426447b890b23fa31745f48c65075a310a13ec27d022e0f1c0e887d70f82049c079854d23e203b47de94cb113e195484c90a911ee242c62e82a317d247f454483ad26550a8e8468ad084fb1f3408bc1d10fae049c8f8803f0b5a44dc03285bd0aba1a9c26f86f10dfa004413e815f087a03bc07f80d1022e1adc07086d31c3d045e27b91bd022d09f601280a50d4603820e8d23d0f9a07442d691f11ad2049c07980ed226e09f44f983570fa22fa4902857b154d09f60e88065024e03cc13e85ad1ad227d41ab91f101da1f445f4920515660eec536427d83a216b42e984c923e2049c07980ed0a0e0fcc2d188a521322234485848b0aee26b20e8c065226e16b4675923d0b5a44342998faf017a1f348f880ed154a2ac42578aba824f16b403280190fba30143a340f3a3e216b454b91371516156407680f30f9a48f4a4087d706262c1454c40f380ca2a3458a8be9151e0fec54c406589ca01944a3812709562a6454b873f04fa0a8c079412789560f2c13e80b909ca07441c98779024e47c4353874101da1f342a48bc4824f219c09380f290cf074407980b909ca0e4c578806483a312ac1e5827d017203cc2728ad106ae0e4c0e891f10d4e03b43e68723017e482c84c921512160eb443341d189560964079c0b9128e12ac07984ab128e222c2728a0113fe0e4c5e791f10d4e03b40e887cc911712ac07989f0910b31fc63e8be918f501e603c8885045a08d468648859a1208bc695487f810200dc013487b93ca037c58687d10726373a43cc80b0b72178466e48778de652f2439d3ff10a921c6a8489f0827f04fc4388e25047a3ae2438c231046a393a1bfc37f1715219e3e6821718ba2a223cfc79f19b6339411d8ce08f3f1e7c11b823d1a191e7e69582391a1108ce8ff80791a5608cc6704797a5ce1e5c3cf8d9c8f2f1e4c3cb8d9a905b1c2441693da8dab3e4c36a8c6e90cb48ac5684861952e1cf454c485d887a429242cc85d10c221646ac4861847208ec6ad485d9ae6357411b8d8890b308f46b8481b8c3e206a42bc4b10e76206a409c6750132204a42ac0a100ce009a427c02f10212136839836c9097208c4a248498c2a50623c6c7150f19211e1f793a68977143c39940f981f210ac65484ba8bb3170c97b45698072023218dc5d915250a7e1908298842f1694845416d863615a4449879102d903fe07f84f7087a03bc034829e822f05142e18dc122ee2dc40b08117042d1c6638c9383288d06f62ff8631037a193a41fc685044920b6342822290371864381481990d6129240bc5dd1a712046301842d0c5646aa406c603086615e22c3c49d297914861c88520845308a42c3480b845251ba2a8c2290aa10d961149054863308a418c434584520d12179c22905e5011e1b28046901353fc02340198032011a3ffc229230d14b6114852c8feb08a496b40978452025a10dc2290435085e10b804688ef08a423b448184521202234c22908d1086610c804688f308a423c47f3a6ba011a3f5c22927c51f7e11491148f9708a47fb47b9845244423d8c22927d51ebe1148de68f4308a4a30479d84524b4a3c7c22929a51e2e1148d008f1308a467f47858452335a150c2290541011611480448eff08a4581476f84522b4a3b5c22925651d561148e968e9708a4826474784524f7239ac22928891cae114942c8e5308a49c0472184524f9238bc22927811c3611493768e1308a45a747078452500a370c22916911b1e114915a8d7f4f1c02346b7a6d6011a352c2291f6d1a8e11493928d3f08a49cd469d8452417a34dc22921b91a6611493628d2b08a4966468184524b0a335c2291fd9198611492588c7308a492045fb845230e22fcc22922cd17de114913c8beb08a447245f38452416a2e4c2291fad16e61148fd28ae308a47e4452784521e22258c2291fe9091e1238046849b093402340b5816a011a120c241008d090e1218046830b08a40c241878452061a160c22905810b0e11482c2843f08a410f42c584520b121fbc695008d0aee15d804685630ac4023436d84521a92112c2290449088e114822286a71a64023414184520502157c2af008d085610a8046813b025404e8095158e1f8454a8acf159a51ec39f89fd06ae2b34a27923d23e2149c3e64095958e00641a98951159e102c566836d13fa172404a87cc86db2b1c566836d0d4e1f3439f82a286db2b1c1fb84e115462b343bc89510992135c55c84130ae228642588a610ab600641a9839f073229cc54285b9068e0e341b64571a3e200fc0598a3923ea03ba1fbcac7159a1cfc2d6801906a62abc042868f14324f741cd8533150a28e42e7838d10c213242b84095812a169493580ed072a0fda2f6c5dd1e51047e01b803f1b12047c70445e78bba3b2a2f2c7b71b9d14862d2872d0ef21482210ca19084251ec3f344218752004421087de812b00641a9809514e509de05b8276812b0e5419d80948b934e0c92e80fb057a11147bc422b80f21724116822b19c11726684823119b516fe23184e30fcd167e1ca80328b0f00fc0a9905322e9160e13486388227044c51a45579e461d947a741fb83f6155c11a932d29ea3b822abcead1d421d9475342eda01a0bb22a8c0a509024b5a29fc5e105bd148e2ee8f5a82b7055459440138026056a152c01305490af600982bc86cb) (q (ReplayFast.packedGroup 6 0xe6c00d8934820325640c5895f020224ec2e789270cf70eec49783b507fe24d22e7c101013624ea0c5c1011276062c49083570fa225341f287a5022e1cfc3f089d529bd062e080893b129a218ca3d811712bd04064a6895900fa254a022c24d103a01140c5804109ee13f408091988aff173c6fe4045849a079c2bf8591008a055a232c55f004d022e045886b011613dc05c919c8117466402084f709fa14d429c852b020219ec045946703de119233dc4f709fa010408081750a6a14ac0c19009004a0204215463b926218ec73a87671cd518ee3b287631cd9185e18b80e917ed167e25880188a5b0f7c01942d785ae0064296857b0fba10e22bdc03f003200749d1452d8a5a0f741b2c59f00310b5e00c852d10b600741b2876b05ca0c7416b452d90b600641b2867b091f15ec18b42fd853a2a52114c73b1031088631d822918b20882114c7330c7508861ef8019091e18ec1158cd90442186c82891b320a60d92110c3df0032123c29686f11c721bac3ee863b0c361e141158cd90b0a165c114867b08fe1284349851702f60bf471d814b0c2e088472e8e551c0a204233dc61b109a0062296c3df0032123c31d843909421b1c33d852d04563364114867f0e6a1e8c9be467f803210e4250852d0a2e1cd2325c5ef145118ee1ef80190456336424783dd0c6b006418b8bf702aa08a438a8ac08c2f06a471d8221049e494c89680610c7515ee5608bf68a5b128c21c448f87be0382245c597214e1cca1a7c4ed091502ee05d8276860b1fd42d6857a85cf1784812420b89920b9c7c981e4837717143ed809483731c842cc406f8a5e14cc03741ad827e06b4049845b066e0c140dd861681c73694105823d01c506b609f80d3035a0d641a781b9046a3872245c2e707c3123c1f08235047a38a21f0cecd0462398a1accd57046a3572071c3591b49022603e80190112038c24583e1087204fc34e85ad008600fc3d18b4d0c69122e044807d0032192c2d69157227252f4245852f09d614b409f464b87b6038a296c0190a5a0b7c146828b2801038e03e80190872038434e80a50b5a010c01f854d0f462d3411285f10c5e3efc172408980fa006419980e30b5a10e407082df0d3a14b42f085e90b4a0e7c142808915c9038e1ef80e28c6b202c2f8862f260516a67698f57046239ba296c79d02961532286c5bd09ee16a434f43798f3a0de2071c0e30917006403e8438856709fc81b40e380fa006407182b3227219a41398379866e1d9c1e440e386f2038a21fc70922821a7a1bcc0190b5a0de48ab40e380fa00641e487670ec644e48e1923d066e038c7c281279ce208d411e8e3081c700642fc91a30a8a049409380e31e79049e5a0801880fb006403287dd00fa0f8c15b85ad22ae52f437d86f5024e0de409f80b10ece0cde19b843e86f315341bc852c824f1f7403e863507c501f600c80652a0a285402b86b718121da43ee853b297a132409389710f9a1c5c03e868d0dea1bb428686db22ae14c4199848b154e0e741d383a3012e29ec06f8a57071a19fa286c7cd12e2192c28687231b2914363e680730a1a27d4071846d0826168c440407d803201943ee8a152a0a015c35b812718121da44b894bd09921f3438b853b0e4e192c391879700e601f2393c01900ca1f7450a86b7024e30243b4950500ae14ec4b894bd09921f3438b872706661c8c2458f59154e0e341ce8a7a8e4f1c9c395c68f15351c9e34789f500e61e5a38bc4f30b8a279c5148a2d1456280c1f985a302060214347841308da1b4e440875b078d1adea8287328d4711e400c46778cee426c79087611e4d1a7e384871720e2087a00ec01d001e057a30bc1c71c3a08d470b45a5806e00fc09b459380321a7c165457b87d6055a2bbc05d123101e6115885b00f115360ab803f0d3914860bb8872891b1f14246447d8f8611f2283c2bb1011139693180e0895f00bc40644ab8f861d12245c5a50e7911de23b801886ff1c541bf448982ee215210cc3f70431121e395801882f705ec38983d8878f16dc24443c3836e185a1c1c1f90b2507461f98889113e46dc87240e38f9a27d41f989f2807300e4a6f803901c6058c01c806501c607445088a1b0e7e3f82071c1d1238601942e280e2822f00e40e891c302e21f1c01c85ad21ae07448e180650b8a1cfc071835702c6284450788ad29bd00e601c9335022d00e613e81710072052c08b87c100ca44dc858935101da1f342d3848a81872aec50d80c314c500e613e8039022e4cd40b84039822e1e941e58065229244dc37286f709be1bc437e827d00720f0c2b283cb06ba0cc400882a5078a02940508a9e807315942d687a5079616f41c18333078a0f0c08791ad027600e40c89453255a0a644de8ca918021d3c5c58b2887074d448d187a507960f0c2b28fbd0e66092439985bd07223d4c7ac8ef31e8234cc24390911d2606dc8768a3486a30e0c543424986a23c9a08bc1170f82092489b85650f9a1e941e585bd0a4203b485882a38b22092c0878331027204ec01b8091064632a2124c27d00ca045c3e684610491045e39380650f82045c9a882490546053c56d42a384920d342e2816320921c7213ed1f1226e03b409380f303a21f043eb811704fa0f1c1518ca11936122e3bc839111450a8e13e811703a21f5c3e0812701e644dc3e691f101da) (ReplayFast.packedGroup 6 0xb2ca5e88b307d217b2183c2b7084d035683983610e3d029e20883a308ae1f0437386fd0df20354139827904fe0ac415a818507c21c1c1419149056e118401b86d50ad60c1c61f84cd014e2a3a230c2b1056a06148a482830e0e1fd415b8461279e131423d910888c30f842b58307187e13345168a8f072604f206ac3a308ae1bf48a484610766004422b83a30dfa4524230841101aa11d41398d6a894b371c6d48da31b9606c40cb4467814e2aea06ac3a308ae1bf48a484610822035400b827681ab0ac415a8185101608cc1f780b3016e170437e86f90dce009c08680d5094a12dc2b38466896f02dc206856117851296013887f0b8e158420640d5804e035415883e1046616cc2e084a5096e165413c827f01c612e42e3813102ad12e615882b7056a12e41c98305151e12a46af44b9827a192a230c457056e1f8a22bc4570746470c15b83d688af0ac420882b5030a09cc1e44411856e0ad41b083a305961bcc1588411072a17b2208c6f50de632e21d1c2b7056a267c1b383a30de61bd420894bd0bd910461ca82b087d33af41188e5287470ad41588273030a04fa1bcc16903150d26518816714050cee2ee8e570dfa3982182c2b7056a289a174c6470b510b2e15b82b5051f0a3c1a4834d066a2ef2147c28f17960cec5dc42c38e7e16743e48524850709fc8cd41ad8c0618042ff8f62834f0c1400c4149a38644e4089404582920f6c02241498292068404b839d074e0b2a0d0c0410b3d052602283db008a00640a486a30082067e02b84568293178404b82df01c101be0898796808b067c43180450bc20a0c04b83a700de006409f85e3073a05241bc86152605052603783a7012e01142f08283075200640a485ab0ba6135c06f80c301c505261d3801907c601142ef85e10506025c1d1806f02920b0c119923d0bc60e741d485c10fea00742d69157227252f40d3903705b614bc2fc84eb22360804208916b1bb5052600c807d057e470ca5e81a1035a28d2037c863008201141f1923d07460e9c04b85e105060e741d480190f4a16b4a5e806f02be00740a4920280df186431185e10bbe006403284d705861b3c0d481d303d215c400c83e90cee01bc783823505d20b7475d43e981be030c1f484611bae0ba46dd44618f2a37546d58d5329f636c21f4cdcd1b921e446e74283873a00641d384b8812f161c16b40458022011403282d7074e0fec03e839d0752006406180df0f3a038c8ab83e907c501161f184610b56025c02282831c9a136488640458f760112037c06f1e6a3ccc3b08f2e80df01bc7b887651ed901be3b387631ed50116230809700321d5402285ab075217041d3910d0ba60b0ca7381d300de01041f5876e812f11842d594d5012e0ea400c83a70746174c26b849d01be04fc071937f018511868ab852b0a66158c2b2855d08c213d400c83a7074652f42e084eb0fea17e416186c9034e48bc10044f5873a1efc1d187830e5e1c7a230c3e922ad025e1ce80190c720e9c04b43e98a5600642e082831c9a010426c815f0b5a1eec7be412182421eaa1f3c4e507031a1433c80e086e72194559437182c6063e1b989f106e228040c783bd179d0dce1b883e714010dc623089f100320e5423089f1031e0e6423089f1031e095c1b88a3913c90dc623089f100320fa44fe868f13ea01944fd89ef09ea245484e89a121ce063c15b868d0ef2041c0a1837306e2081c117838107ba0b8c36844f5820e48ec4ff43e988c227c4083818f07d2241485484f513de424c1cf89ec89eb063c230839913e10fa6083879b0e4a27fa0c7c18f14020fa44f88461831627ec08b89fc87d30fa44fd89ff00fa27f21f4c019072a27fc0c78a01262a1c944d0418f831e0fa41d489f087d327fc0c783b5031e27bc1ff83bb13d9063e0c78019179e27c20c7c9eb031e0a744f883e793fa0fa44fd89ff073a0e8c35089ee831f27941f3846113e213d41ce818e833f14c48ab418f93d627bc104877d071a162442f890513fe063c0cf94790a1a1f3227ac39508c214b44f84461879637f41e582c50fae0fec43d89fe87cf27942e089eb07ce27bc104838d0b12217c482846113e2059c7518d0913f616b421f446193de27f41f489fb208a27fa1f4c07d13fd0f9e5e7839d13e1063e3e789fd00fa27ea0c5c18b031e27fa17fc50b0f99062e1e585c5020e1e940c582ff29060eb43e684610fc60dbc54343c780ba009a1b7c7330f510bfe0b3818f1435062e0b385a1031628241b78915213a517c846418ba9061f340c7899514e905b62e383ea820f184c080c10100321f043d282ff081644e48ab80650b5a09f4675807d0a9215745588a1b157627fc55287cd0b4e1a3c1f9810302da13cc3d383c682031f043d291c305fd006e4ac867b1276173c4af801b020216d427a83e90f92062c3e6859d020e0f9c1cb893487cf050c3c091552475041e080818b0f9a173c4af87c90aaa006c1f3892f020e15cc47a89a88317173c4af873f02021f242aa867b1276062c00d85b509ea0f9c9ef892f020e21f448d82cd212624d233dc01b02ce04022e7c01b0202173c0b3893a8b9f0e7449a810112b200640c5801b09ea0fa42d087cf168a0e34482945f10a5062e00d810102ca248200dc92712b2006c4af867b075224ea00dc95902021f24493801b031e24ea00dc3a1125e))))) (q (q (q (ReplayFast.packedGroup 6 0xad41ef801919b2088411580c107360ea43c69052856b006415a814504410ad62cb858b0b2216141be87a0854b3efc0ab80e924050a8e3c38720851f0c041818e5a83fb0f7c070837503f90a261a181cb241907f61ef80e10032164c40585f1073e0b520b6d073101504e60b681fc81fb043c27b80fb0b62497487c856125e203f41ae813900c65372117c05903fd05b60b6822f1bc90a0e0f9812a808b1f6c022406d8a8e01b41d98f8282db05b46f742518df21462124c31d2535068e2d981a2846f08dc11c823b1cb908de7ab82371cdd06fe18c869a82db05b417d82e11dbd05b66f982e31bd904ee2de828882570b040108b82810b470c8a4886328f61c6c03284270de2137c9a88199025606fc0b68733010a4d0c5fb813b1a3a34cc1788ce882db15942d685bd02ae4d6c89481370b4a05b20dfd47b084e470c8a486f1033204ac2b285ad0b7a16940df815726b644a40b68136837f0214a3d80650e364d4439984272386452437881990256218c0df8f271de60f4c07941bf810a51ec032871b26a21ccc21391c322921bc40cc812b10c606fc07983cd049106fe042947b00ca1c6c9a88733084e470c8a486f1033204ac2b285bd1dfe34447568ee5046a0b740128edf054a03e4195828e833305d40bc80e0825751ec032871b26a2109c4318733010a04ac0df80f51c1a35d40cc8d8c837f1c6c2b288630b5a16f41518156825701c4a3d80650e364d448d1914923861bdc213856510c61ccc042812b027203b40df8251050610cc0cc8efa8507066477b4251a8f6019438d935110c60e4444241bf810a51ec032871b26a21ccc8d1914923861bdc4318f411ea610cc0798117154d06661e880f2810b51ec032871b26a209f48e187c110c61714a219447022e2acc3968085196904ae2d6810f021a04ac0ab814b07d6111c02082e4827716b42de80e102a630041bf8598820b127421c40f794d203cc07b88630b5a0d8c0c78105076a29e42238250820b03cc431818f020a2a5c2ad8743141a297453c93a1152a2a2c1fd806507662a3c5768a8d082615d48b040f781ee37f4079813b076a29e209dc28314d103de54b8a9314d203cc6fa874320364fe453c814b076a0b0a079c44d01e6171407b82b5289903de09d80f304fa51ea079c0f3042e0662079c9391bfa03cc3e690a7057a03ec2b0858b054503ce6fe8a97089a2a6454a80f70ef203cc2d980b9169a29e491d838d037d0b0e54a80f705850666549813b153229a43a4844d29061f342ce854b28aa1de4871848d122a195484e8dd30a0a1e64076848503310b0e54981570b0216cc54684cd06362a3c821910f206e458a09dc18f152e053c54c40f381e617145468a99152e1cfc2268939056e1f342d180f70e463c34545856718c229a4087813b06660b0c430848513a903ce54980f308210ade9c1925d057a3de210bc3ad042d0ad60328a9485630b346fe42839526406c54b421794f22a4c54b82170776133c54c421794d22a5c53c901b152503de1eb82170f9a03ec18987251bfa0a0c53c83ad06c60ed43f180f71e6d0a0e39282831525085e07683d70e4602fc32a88f7042e063c6fe8f8114d20eec5f48a98842f03b405f90991216195447b8a9319fa0f5c2aa9045102a29e4534821701722a3418d91eb075e289c23e8a98842f205453480bf2132242c8228a790e460e5410b83af15310a0e1c5901b225629a428e8a988333105454640f7831e2a4c49c850f1bfa0ed41d68a99243203dc01280fe823304640ab408d971a0232010c199004109e66e484851b85033e0678c6e82fb01043ff40a78b520ba411a823d1c5d008613c80210de60ac413986fd07c21b9c1b98359050609fc071834902fa0e541748e1b1c4e0d7c72d4021814e0ee423d82cb0dea1b74377827306b20ac415b82b508fe12844598021072a3a1c6c78e611ebe3d0c7a6802d10210ad61c480a7077211ec1b9810f05961bd4377835905620adc15a836d1fd2103c23188b305de0bd45148305071e17ba1b6c8b306da41cc18e90c88713029c1dc847b05961bd4377835905620adc15a861b0c3a22cc864831d08c60bbc1ca88ee814f11ec15b82b5014d0b2e23d82b7056a0b2c053c0a70bc6186c1d142cb88ea0dcc15a82b1076e11ec16586ef06b20adc1d5856b096e19dc31d8389071e05f45df44b781f61cca23ac47b06e60b2c158831702421c4c23a801d07563f7223ac61b0946128428b872e85970dcc1ac82b7025e0b2c1dc831d11663782165c47b0562029c16585e30d2e186c1d9847488f70d6413982b107920e542ee4475803a0fa21a4c2b506920c12230c3e1066e10d44f9845782d22a821b9c2b706b20dcc16583b71bf90dce15b866306b30adc213845706b21f0401cc27d00ca17140c7841100720dcc50e435988ae0ad41588065084e1fd489685ad056e435ca5e86f504e608c4438811700e701cc55342318a8a0d6411e82311add01ce51b8073031d115e1588427056e0ad41dc8367133e09cc09f86f510ed109e8a486fd23851046226944c87d30b6c17243a386c2185c36c430787262a5a165c2b1056e0ad4139830705960e8c20886fd07d2470c4cf4411856e0ad42089149133d104615882b507d3060c09f43a384e60c1c16582b1056a0adc3f188b3051e3cd2165c0a705620adc37986f50c3e) (ReplayFast.packedGroup 6 0x84039836b0fc617041da80d9010e33ec0a4408788c6029c19b83e1046210d40d680e3010e15e43958e7a824f0444039800f01c2339c3cf87e3024e05260a580a505460dd41d986a502aa0b92093c0e1014a003c08880730fc60a8c3cf8ce7033216e4179815b05ca06140a4411180e6003c1eb81a1024e03840cc8073001e04441d983b910160ef42f890c905b637f400b8277003904460d0812701c202943cf8ce7001e0a2c14687050222052c1bd837526ce0b9401f815e8223029439085b92192056c18b8249022205b20d0c12701c202943cf8ce70f3a1c2429381a0824f049c06b802100e6003c69a81b9116606ea0dcc0a50a4e1c240dc879c83770084093879d06ea43220dcc5370343056c1ba82e4824f003c03983d7079101ce0398c0300ca16b403990d7247a468c3fa827d0b7a003c0938021206e1f340dc83e109be06820dcc0a50d3a050401f84250ce21e5466841a181c60f24576813b8fa2030a093c065003a038405281a10d3901ce007808500731f043eb8038801f01cc052812719ce1e7c007869d0b6612040dc8153073204ea0dcc073001e1a7409385b30f3e339c05282e50372202c09d85f11f7d06e6039800f08b21a72007c073014a003c0d0c03f062e05b41724127834201ce07083df079201cc2ee8793024d069ea58847301bd01ce07082bf07be019403941a18042027c2f883db091d061600b800f086e00720c1c5850b22052c34f416d863a0dd40a4c2db0be2089209fc68902b5046601088ae820b00dc05083c6815f0184540409784d2419c2548c310d69022624c80430d3901be032801c804b009421e811880af002c91e80af0032409404b8105011204fc02b806f00e504fe00c80af204a002c269408980161992039c0190112052429d823080df00641e480451f1e5354049879700de1f0c0394105814a121c005923d00321ccc05790250be2123c1ed800b247a02bc00c83e300ae061404b80e1014a121c2f48381012a1c0438280b189ce199a04ac0450b8a025204bc00b012d02be00580450b8a0254057801908f2006497e8182815f02bc16b80110bbe178c0b6800b0b56006408285d2815f002c058923d0b5a178c6b482a527da1ccc31380af00ca15ec17240b1a47a16b42e887f10ba502be005923d0ba235a402280190b7a19a402b83e3015e07dc058813f04620494201416d897e0b5a077c00b0fc5032601b81790016086c2d980c9086e055c20a85910b16052c81f880b0bd217c40778dfd09c2111443c85cb0b8e1ed4191875681df00dc052821b0b6603240ab814b0016237440584151bfa0194270809305261a645b940c98016054c07780c8827716e40dc40ef825607cc0ee821b0b6605e446e827306ea0dec162853d0d4a01940d040c9806e02940a9821b0b6605e400580c9027605b43cf80cb01f20a2c2dc80ef06ea069c6fe416d8d2a002c064803702a6086c0b684e1056a44c404741a780ca16cc05280f9037e12447e1416d843605e4005816d034314e427c845c82db16cc0528481051a03e42dc849107661f9207cd141037103260a9821b0b66125424e903f25c60dec1d880c88197339c3cf8480819347742bf40af8bc2121c05680af003210fc8a08599074e4e7a05dc0c9000e032a005c3dd001501e603f80ba802b00ec370400b8016005403c803b003214fc258407980160f7c03c82df0d121a1c00c879f19ce07f40ad8120802b002c03c83df002a00643cf8ce701f200fc34e815502a611dc2cc868705bd03e607c801503fa05b409091bf00ad05b600a81fd00160b940b6801881f30f7c07c800b002a0e941cd859281f30f7407c819f8fba06ea07cc3df00f2005400580a505be1a1c34480f9003221649418289033e08f411d8e35024a063a07cc0190f3e339c0cc8137110605540a991dd01f1067e0cf81c127e1067e77181c51c79030600c878b072e17d200ac01900160b9c16f400b80160f7c1ee80c107420e9403c80e1003200540c18451040500560708041033200542ef902482c31bdc277400b8182051403c83df01c2066400c800b28a204e60be805d04ed002e06083df00f20384029800b003201e41ef80e10d2a0f74060839b14720e841d483a5028a068408881610b1e14cc2a18139047608d40cf8dad1cee09ac75581a70dca21ac22f41a787be40b416d8e9f061a29ca09cc3df018228e42c78079003204e41168db104be39ea0d0c04102fa502c2d9847309aa08a209cc0c107be01e451c83a501c2010400c8ea91cfe09941338db51dfa05f4a058ccd097a16cc11440c187be0f7409c8079003203040d0419f87be00640cf82351d4103061ef807901c200643e583df00f20064a2e82210181068666f80e100821b8422881fa833f0064791833d2a0504e600c807907be038423c807907be038409c80190bf60f7c00c819f1f7a03020cfcfbd044104e62d683df00f203840ab81390342178c7df413980f20f7c07080410332069c00c82b5033e03840208199034e006415a8733027107ee0fd822108860d542ab42b58d4e12643ef40c1a65a030477f4221a65a08ec1168ed4818308d47564079a41e0b5c24e8495094612841ef8019016e08842e1814500f20e6c11480c120a60f741d493190c690886907885b044108ae033903683fb07f416b85b303fa483c16b849d0942)) (q (ReplayFast.packedGroup 6 0x70c07080a5004e10ac70480eb0062031c8a181270346057a063cd2b1a5e207c80693d91d1e0bdc062c26d1e4501be91f86f702e606a40fc85231eb63a3c791806f07aa50ba057c01b0012038477781991b92396c3548703018a031c13b80ae818f37240048eef1e8e1aa472d819901c2006c38180c5246212a46fd870500c2018c74781ab0c6628b4939819d01910316052821b24c203140308da71d1d031679e8037004e0fac057925d08561f3470480eb0a063ed47ac40af806e023c32f912c803700dc6e486a900363d1c2548ab91f26131491881e5083e4524047401b806e00246e48eef04c6396c05781a90036018406280b90c863cf4192817e818b0384052815f050a032a00dc0af035200dc00480e1014a372472d8d2b1a5e3a3c31980c502be16cc24880f92282006c0a98147281216ba062d2731ddd02be01b80091dde372472d80af1d1e01540d5851b10562084062817f1e7a113c5838092818b396c0048eef1d1e06ac6e480550a3620ac43a80e1014a06643548d2b1a5e057c150808908fe16cc2488f3d006a184407c83f507d6108c02b82ac815f00247778e5b02e63d3c0e18a328013372472d8d2b1a5e00246c48037012a03141218ec520ce20dc41187ef015e3d1c063814901ca3a3c0b9938b04da3d3c2278f230c0a3cf40e380351ee905260d481dd0359039694c81b127663d3a063c6fd0576148c2738085012502be0628dc904863b14833883b10d209a433a80091b1212a46dc8f4f018e008435980af0c663a3a063c0091b1203146e484a904863b14833883b10d209a433a86a9012a1acc3198e8f0172476c042820a818b00246c480950536372472d8d291a5a04ac14180c5035207740fb8f231e8e3a3c7a794e300aa09ac302866d0cea52349458ec5047e15643af8429013e202c41e87ed00420c3c1d58a72812b0f7c1018523057e0252062c0091b12372472d816f0d0204ac1418f4f0352077479186050c563a3c94c882b106a006c10d801d0fea3b14321867510263cf41b583e511621c2c16c950a80373c8c72d8d2b1a5e124498f82f72a163824074871305b20ddc0ad400980e207f46c48e5b005a372402686a9041e031410b812b001209cc16287290df20522004c1a91cb600b46e4804d1d8a088423f8009094e12a47a386fd093213bc79e84230c2246e2004c269013206a400d8e5b005a01340b781b9018e3a3c402880303b6002441a8f2301ca08a2110cdc91d8a09a404c81a9009a007411081b9018e3a3c40181db106a3c8c114c8132a164c7c1b58fdc8443129c254834f0dfa3d1a10bc24301723b1487d84a709523d1c37e84ec818b1f0402685c5010a063c10b812b048602e4762809904d2419c41c8807018a05640b1944c842f02140c78217035200b435481251e4607d40ed8f4f02923a3c3028729148e4a6210bc1a9005a0134354825700420abc0928f2303ea076c7a781491d1e232441787fd00ee108c2198f3d0112126476284eb0132129c0dc420f9b92148c042818f042e0084110820f02550886291804d048602e476290fb094e12a45ed8f46842f148c2d68085042e04ac163824321ae160c76242178a4602140c7820f8a4652f489c923d024a1fc47918f3d03ea076c7a784af1d1d080e1ef853b0a45080609581fd87be07ee02b8522837f019429141bb8f8217542ee41b980aa09ac8d341b580aa09ac8d841ada5323a3a0d3c66b048d0686539843503420d041a3928d05550686a598653067e35820bdc61502f506160da805104c220a20b6c3b3044905ae0b38169084227f20a4cf5703523d1c7a784350c5618142bc864f1d1e235c0ed87fd08823c8a088c1cf03823d3c3358e5a81b3078474740bd9e9e12bc4358f3c816f05ac74740b3808a1f6429140878dba1bcc3df407387960d8c28440698cc20f2200fc42b025e4d62007c631041e193a006c00f00e60444093802102561be437e800d016602dc2d9801f02f2027c3ce87090a4e17840a586d723ba1f8c2e080f922ee13f4232840c803f044409386fd0df208cc00685b3016e02cc373802100e6003c05e80e3034e0514909801f08e6440439c94bf0a821ecc1e08217028a04ac1e0815700d203d41ae825a80d315dc2308230803f003c0398111024e04ac37386f90dfa00342d982330166008405e80e3034e170c0a2801f281621442e683e1066e08c421a814900d2021c05380d902d905260798a8b0abe05242df416d94a629ec356855f0b7e2a240a4ce210e960ff41f640d9801e01cc08881270df21bf400680bd01c60084a05885100d20f8419b8231086a04ac2e680871f5a006c37380a70c5606a41c280d91542297c56485150d5608243e683f11d91036605e80e3024e0084a0581110df2003c09585cd04021bf41f08337046210d4428806903521f040b4818f29664e0c1ae8fe50aaa1f34535831514ad021e55b8a8f153a3f9404340bd8222049c37e83e10df20cdc37380a7001a003c095802100e602f425491bb1576296c547826904d6036453f83851d9239e43b281db1d6d036654787e3076a119a006c111024e1bf43738073001e1c1c00e800d22da1ffc05383e101c631bc2548ab7151e059c509919b010f05a44fb400d803a00fc17283172812003c093812b007e0c5c0ed82e5006e010c014800d0fea044437e86f90dce) (q (ReplayFast.packedGroup 6 0x69c22d808d1e8e1b546fd4035801206a480580351e4604d40d48009008204b477780310d5234ac6978ec5007e3d3c0db8e8f00c24efc14f8128807f00d4791812f1c1204d40d48009008204b44078f59006237246958d2f0c3219ac1c19067229a506441b8f3d0846183201ac00900823bbc0d48d2b1a5e07340e581b31e9e36247478053257a1dd42b3810f08920cbc2a34031801200c46c481a9006a3bbc01ec201049900d60d481cf1db63d3a018c0090352006c777803500623d3a01ac1cd036e3c8c7288e8e80633b6c004401b840604ac12640099cb6002400d8031006a362402e81a91a5634bc91f8f4f0362071c0628e8e806b07240e081af010100c601880e1003600246958d2f006a00fc02d8e8f007a02d4244403d80b212d41159041007a055488b405b807e00d4004806f1b12016c9e5406f80623bbc00d8e5b1ffa415c037405b806200d401f800903323bbc02d83cf04c218cc070801b1cb634ac697805d020a502c25384b5007a126c32181551e7a445c0bf8375063a207c9fd896b116a19b43d286b880b73bbc13080190012038400d84c91a5634bc0918d8900ba4f2ca0584b5007a126c3218c0f0b5a16c40aa8f3d0bba30546098e090a0614043b69238807f00c4070828b001100d6004803101c20a2c72d8009003600fc79e8035014203847778d2b1a5e1c342938551206e05441d693670bea1ffc10d8e8f023e06146c4403d815205748a0875c8063016c0188d890036002472d8071003201bc121881f104e3b1445b82ed1d1e05dc03390650b9a08ac7a786050c5600f40ed82bb1e460a047ad80950ca2526c79180191b12136c1548125069a2cba04ac0a1084610cc79e84990086102442e84f0807b0b1c7d9803c80e307f416287290a46019426f877e80b709fc004403f8932010c3ff4031801200c401f403d89be148a018ce5b001228bc7048031012a0a0c00d803d0846116c7a786050c561fa201ec1f3269d006e0048e5b1e8e006c6c4805d00e202dc02d8095145e07cc05882831c123d3c01886050c56450c41388b70c9e108c2168091007a3cf202dc6a90012006c6c48071016e3bbc070805b0e0628cc06c80090036362403886a9016e3bbc070805b0e0628cc72d8f4f033200dc050805d1a5634bc13080bb22fa108c1a5815f0516120205dc0371cb604bc1ae8e09051e0bac5308f591e1e09dc99d93ee80b707e402d8e8f04c20a2c51040b79cb602dc77780e1038606ac7a7805b1d1d02de0d48e5b145e02c47a781b11d1e05dc13d92b7063e0532058ca2f1c1234ac6978f87006e0e0c0dd8f5b0df241dc1478f5881033bbc7a790651d1d01c6004801b1b1200fe7918e5b2a160bdc0088e0901d2041200dc0091cb601c400d8eef007e02c483280811d1e3c8c06982710bfa18443078f3d1eb2542c17b87131c12238c7bb851305a102c67a38f4f0c0a463a040c03f00363bbc0048e5b20ca3a3c04082431d8902060d78019005a020408e9360807f006c777803f016234bc00482751a561aa405487090aa203748d780b71e4617dca8540b783ea09440fd812a8163396c00490651d1e06bc0168ec50102049479181f50401020613392a9105e1ff40288074807f006c7778e5b1e8e00243548f4f0c0a18ac0e484350c9e234c46b88750ffa07f4095803f1d8a084474781db1e460494617403f83fa3d3c6958d2f015209d42f9878f058a1c242f085f1001a52c40a883450e6e13fc28881891e79006e0388f470012396c354829b0382038400d803f1e9e1c0c5198cbd03fe0a1c02c8709235d00fe00d80090536038401f8e8f06721e241d685f4807f006c004829b0142038472d81c11e8e00b46958d2f0bb610bc2378f3d093e0a2c0a0401b8536038472d81c11e8e002401f8f4f016e006414d801a807f070424b401b850e0ce48368081077603ca004ce5b1b92002477780e104c6006c6c4802d038200fc7a384a9015e33e44228841104622d42eb927c815f3bbc7a38dc9014a34ac69780af024a3c8c0588e8f0bb6538c21a842f0cda3d3c79e822508de127c249914081633d1c6e484a90d5202c426192310b0216542a640b195724b5451640af9e8e12a402682630d52061403a8e8f0fee200405d8159050a37ec38493da807f37240048eef0036362472d81c1005a013407080a51a5634bc01f811d030a01d474787f9104201bc04480b11e7a3c8c0d282f91e9e3d64a8582f70c7e1854704817b08d204fa01fcdc900123bbc00d8d891cb60704016804d01c202946958d2f031e02bc0448f3d034a3d3c0928f2301623a3c28d85db1056108c43a80c7007e057c0aa8153092203e2063cf3d1c1203c43e6899b0f4611fc29186f709e102c60048eef1b92006c6c480e101123cf40d28f4f0c7e396c0e081e31466003437b86150162148a057ceef038210ec03740818a520f3a037d30b02fe3d3c5f88f3c803700247778dc91cb6006c03780611d1e06ac319808124e600dc07080a502be019406485228103396c0048eef00de018474781ab0096146c4158821015e006c01b80e1014a34ac6978081160e3cf40bf812702be497424d8491228218bc405406f815e006c01b800901c202946e48eef0332396c013806f1e9e18ac06580c7011d032e0e186050846138c227929d043618b479e40c7833200dc1f58eef1cb6) (ReplayFast.packedGroup 6 0x814017806b0a8e380c5a6402f9bfa10ac5a640258d86029401593a706ea0ebc1da85c10a5e150c29a841d083e01b40ff865d0dee20b426180470b02430c012873280571b0c1138dc10d0e50042618541083e1efc37b81ff040a0c84447401781c2029499794890d86170401b821b0032005c1138dc10d0e50042978535083e056c04783312875005e00c80e1033200ac0a583af29120dd400b802700fe0d8a00bc017011e10ac075402b84320ebc36194890a0e211c1ba8bf702421cc42f593f70dee1314637841f01ea023a00ac0a1002a0aec0cc80e1005600bc1da9316805f00d415d802f03fd00d61da8338805f086405086c30b82196432e848307de0f6437b83b509f640dca5883750aa6107c2c090c30a8e12ec5a6402b802a0aec070801901421b0c5b88dc100564f2c11594b103fe1bdc479402b802a0aec07093fb1b822dc41dd85f1057606642e080b5028a147c8bb84fd0c5e056c16a82e4802b028436184a7035200242ee87a50006005438682e901c20f2433786fd0df20f8419b862b0d5e23a446a863d084610d4118803700ba023c008827702bd005605086c30f0e0ed49b9815f0296166a007c261032d002613e8863001e05c400787d7001234ec69b85ad261e218c13e83fb008a01940c783571e5200545088a13141e132c2098f4d005600bc08c83b90c921dcc504402f81be281c6e783bf06423a5412f826b1dea1ba47af402b90c61f5c014c3af00e500564318370801f002413e804500ca0c9a004c04507f609f42d6930f0012000c3eb8065151a1e445478a8b001e22548b08aed077203da007d09921ca537a004c86304fa112a001c0031eae0024017827d001e00543eb83fb0d8a3d6c06f8028802b00bc004800f022e0f2c00a400f805e002401580f3033e003a015c009005e09f40018f5701660fec362802a805f00bc00480031eae00d47ad840b008a2a5201ac7b70063002c3f0402f80063d5c1e58acd0fa241a47ad402b81be2bb46e440298276372200dc0f3022e0056042827d04b2063a007cf5b00fa041c56840098a46002c0018f570a461edc3f14007941a0a7450340038006001c004800f03a600ba007c003000e3bbc00d800f04c6097417e8dc901823b12007c01b001e3bbc001803100121aa400a802a8037000c003800f00121aa43d88702802b003c7a380030062002451981d703aa07640cd8d891e4606847a740038006003c747801b1dde00c400a8d890d060f2c130800700121aa46958d2f00523b14a7d87a5020e3d6c01a816b013900d60208856805302a4145878b0e1229840a094b10e0a16b49094003802a3624747801b001e3d1c00380311b92538c0da8675000602bc76240159d1e006c0148eef000e002401d869503da3d3c791801500b2372200ac6a9001e001c00486950e063bbc00a83d3152900a600480070b923cf40078f4700363bbc01886a914661c0c40d8695030e3624014842f0bb5006e003801b005f00fc095401b800e002400d8d8903d602f2015ca2129fa2982003c009049a3bbc1238ec504ba003c01886a9000e362401587031466075c74782ed200100ae8658008800f00241268eef048e3b1412e800f1e8e00c48f782a70006001c42288410ff60bb403b8e8f086a08347a7400f807a003c6c480351dde1324018800900a6177402d8049144e28c40b381691406063c8cd94831ca21f34747854b0b3a46240c288bf005600bc83040498062132401a800f007a014c02d8d8900923bba02dc5dd1b123c8c1e781251526063c09b913301da1f348698a9680a7003c6c4803d00a63c8c0928085031d014e01e803100a6289c042818f02c6280c13e8a3280a7003c6c480351dde00c4024c00903de07547a78e8f04c23ff4257900d1e7a2104024862509620a9a01ec0350062002c2918f5b07c601140839015146d005600c803b02ea0414050817d002a45ec94283a527fd00569a7807922f9003e004803b006a3bbc01880151d8a097401e80531d1e18cc02d81f103da3d3c791800f22fa2c1c79e860300de0bb442088d1131e0d34326406f801205d401e803b001e04e48be400f806a002402d81f11e9e014c747803d1dde0054762825d0cea00c4211844f001d016e0298e8f007a017401a8eef002a3b1412e8675001200ec0188191247e108c2278f4f001f3cf4301800f078611fc0be4053801205d401e8105007634ac69781d700a61dd42b3810905224efa01ec035002a3b14004803b1dde00c46e48099007a3a3c0eb87750d96108c2278f4f1e7a180c94e88d11fd61ebc3bb403d9b923bbc762825d0cea00c400486a9031a18cc9ec8299205e20c45108695116e07b47a78f23198e1f2c7ac40158012091c004803b006a3bbc34a8f4f007a07b40eb8f231d1e01646e480151eb2331c468900d15223c3c1ba878a802b00540044059801233cc41888b7198e1b847ac403d8fd6002201ac1fd001200d4139824126860b1439481be806b3b140048035007900fe01883df0a463d6c0808045146d00d6004801b1b1200c40f381eb03a63c8c33e8e8f024a01441338195105e1ff40c7807500f644cc01784231fde3cf200dc00903d2006a018c031035200f400440318352002477780311b12073c0888f4f048e1fca018c00900823bbc0188dc9035205d4354803500a6024c74781b71e9e)))) (q (q (ReplayFast.packedGroup 6 0x3a2c74684971ac9014e74a8051a56e019c1dd82b2809704ac3ec83c9073a1e72020c02f005a00242ee87a50006010402584c90dfa1bec19d8f5f1b1e1ef433788330592207c413847f116a22dc028821d0379012e020802f005a00242ee87a50006016c37c805300aa19bc025819704ce0174036c2431c4d0176337819704ce0174035c2431ad90176337819704ce20cc164881f116a014402e82431d810176265825480b73d7c6c794fb00b3090c7654055808200bc01680350f4a000c4288243094e014c02888e911ce1fbc41a94131d82389c76186571ad9014e72e8f491ea2195c6c540518cde0142020c035002a03340c6802f005a00d400a800900821be4023c5c128164f2c9a7826f0ace23c420b845f021616343da84008083177440b86ff2816090c9e5934f04de51b42b38abf0cb6042c4c283ef224d00be0168035002a00242ee80030d861b9c37186e9052a398403487bd1e9a3a5432b940b1b1d00b601a802f006a0384023802d023a0284004801d002a17743d280030056010402980df206e129c02580550c52362a02ac66f0c66003c3578d71112e23a2029c3b50142038401a82270776005400e801901a9014631986ae808f00b408e80a1001200d400e80e1002a000c0158051008d00aea059317269e2afc01540478bba011c748866f1c363a543d28d6510660b2440f8825116a1ff43148a3100f6012c26880dd1d16129c37b867d0d5d011e36182952816214470d8d65009618a2016c009006a00740708015000609bc023802d00a34adc1dd8338805b39f470d802d1ac9011e00a826f001200d400e801901c2081c2ee80030082182c02380511de235c431b830b06ce267c35f4051805a362c1308a20805b182c016818f228e01260b48a30808f00d4017c6c3005e0f9a020c7a51cc238dc6ad8051001e1edc72e400f8cde003a01ac01f0012005401a878300320ef41dc8dfd09160e8a01dc66f0c661a4445d86b0803f1b141dc802101c200d410a8019014a066400a80090b8202e405a801f0e0601041de8dfd056e011c600815b0076009c82194bb17de0fa201dc3b91bfa0adc0a380eb1f6a00ea023c6c5019e051c07a81570b020a2c9e7404189f625241d1401f806a008405a80e1014a0664362825700121e94001801f09fa205c6848d31004e1bdc337828b050a012c67b84a50d7a33ba00fc3bd006a008405c83b901c200640cc8015001217046fe82b70e66007c26e8c0102b600ee1b08316803f0ee40048035003200546fe8021016a02e40708215014a0664274803f02320a2c142803b003e418c5fb403b80760b4a01fcbef074500ee20f835a806b008407080a5002a002400683a707660ef41128dfd0bc217c401a8089059d00d62f4802103321b1438192eb057a18ba00ac015004203841458015004203843628257035200242ee87a500060a1401280351de2372c7488237007649d47a8403b8352197c32e86f71e92106423f848523163cfa01ac1a90cde00d46d98da31b5208e4319819700031ac4000884b11d100d633781a9002e39f470d8239006a3a2c37b867d0d6222d480040358952094c15340259ebe373c74a801780aa1af200ac009002a005c070801d004a0f9c05c8c010f0e17742e087b706ea205c0ad8de0805f0ed406f4025802a005c070802f007e1c0c0128009003a02940cc81a90f4a000c05a80b909d2108c01a803b089e00f40208e591b461d6431e40418082371c22a8d868083182c337862b0c7a234446988b510421ac493e86c0807b38dc77684711ae100ee2118003007638dc7748eed02fe1dc431e403b8cde1e9401e82630076396431592250c7900f601e8da2807f502c117403d9b86373439690c680771e94131843b02fe3d0479d87250c8100d621181a91ea23bc472e80352816020c2278dcb004e3cfc30b817f03c2207c748900d25a100d672e81a903fe362c2908833005a372c41287fd241100be0128009002e00740708199002a06a42e080030cbe114c01780b9180252b401a8d311e9239747ae8f3f02b612141888f7e806b197c00b801d017252b400a80e11802066422980a503521704001803500763ba468f8f3902b637ec172827901be4ffc1dd88f88077197c05c94ad007612147a58d2302b60c0c703403b9cae121472a40358cde00d472f8ce11caa181c0ad92b51bba12cc46f40358c161a4446f8823128a05fc7028d1f02b500be2ee816117e213a47308f5f1e8611fc0c9402b876a089a012c015002e038400e80b9180202942e09073044e1e1c0a584ac803b038405285c1001a1c240128222802f0aec006802b0576003415f8015035200242ee85c10f4a000c1e482330dce526c37c82e907c20cdc33785ff0c56005c23f801d046210d4427863d11a222d435784a901c6037c2e681450b66106c1088ebf0f661d2a00ec0030cde06a40ee940b01c6538c20d40178c56000c33781a90efe038c25494e30d5e23a446a863d084610d42168f7904620774744401580121774361801529124cbc00b82bf05760034383801d1ef200ac1e4949b0df231bc01b800302661caa015c5c1014a027c38480258a4e060c07340178012005400b80e103324cbca4486c3004a15043a8874d0f6a50041ec865d24ad0096052802b073a0ebc36183b50b824e9c01284c5279a1bdc2c0858d03fe) (q (ReplayFast.packedGroup 6 0x126400f80210b2e16542c885850bb2052ca5893db10d60004005838d14fd009e00f80210036162c0c1401f8036165c2ca858b0b22161401386930d761a2c014869f10d6165c1ca801e8053052c00d40278036009c250886b01c1009e2cb858b0b2216143dc80ad02d9009600482b0803721ac250800d093e006c289815680371284006801b0c421c4439b401d80120fe4260401b8012128424984990086127c8ee801b0a6a13f427b801d0f3e08cc0bc80a5001a04ac01391a10106404200ec4f701163fba00dc4a10926127c03291010b3200244358ce70042170c06f801b071e2bb4665823d1989006e004886b19ce003401085c319c634140528223043e0ac43174019801215aa00bc01b002e007400c8b1e803b00ac551803704fa2a8400b8169003a2cf41ff8b0e803b00d41dd8036803300ac551803704fa115a00bc02d141e00d400d802b29060eec00b801918c5005e01a83bb290600ac552801714d5006e00e802f00120074015801b0b8a02144fe8065167a1f4438e401b804a006c015402580562a8400e802900490076014802b076a327c13e801c806f283c016c02b02ce00d45508863005a00aa01ac029154d00b604d802d167900be0168a0e805300a401787a50067171404e4029805200aa017c02b022e00a2016c16300570024545402986f22a82012c1671729007600d8aa106f22a9a00dc3b5141e059c550401994d629ec00bc743068225dc3e6401580121f9c019400f90160382005c0e307c212a4053400980ae002c1b2400580ca00140cf804500fa44e43b4950525fa468c5588aa515a21f34089809302023642002c085007202140c7827d001e00240428005247a063c13e817106ae1f4401480650b5a435c13e81710f9a1c8c3e884070b8a00549d687110e1e16b4a5a40159ec23d9c1c3801516fd00161fd80090d1a16b486b8085031e09f403285c5151a2a5c5478a0d289a2a2c2ad8103000900262d690d7010a063c13e80650b8a006c1fd8009002e2a3454b8a8f141a5134545855b02061e54002c00529bd005e91e8016802b005453e4017810a063c13e80650ade1f34279801b00120fec2d690d7010a063c13e80650b8a168c00b8a1b1426283c3e885b708da104c26581d1070e221c50583af0d99005e0428370802b15f40b8400f81e6045c12c4005899611b420984f30b460fcc369400180121e9400180150056001400787d9004a000436f824f0031000600480030f4a00540158005001e1f640128035003a00b400b8db31aa207040008da9144200bc06d8a26805f0ed41dd8672802f002400a80350056001400787d900061e94012802d003a00bc6c58ef1009a070400b402f8006002400a80350056001400787d90f4a0094016860b003a19bc0178703049e00dc93e82c9103e208423f88b5108633e401e8eed084618ac30484e8806f10c46b8402f8fb21e94012802d0dee00bc6b88d8504c637ec51084c5009e107c6a2402f809a005c0e081c50ada013a016ce371b4639741318a2114c62954127804f01364b3c1dd8a06804b26d4373949b025600fc095803b004a362c6a88d85012e01aa012c12b03924c2c41388b7004a372c6e284350c790096026812b0392005e3148049144d003e0048032800b00d400a8025001e00140158035002a00242ee87a51d2a386c6d487d9002e39f40e18e8d0dbe1bdc0178e911bf63a2a00bc5dd1d2a1b9ca4d812b0059003e002802b006a005400485dd0f4a003c00b86e70fb2526c02580251b5200b67488e8b012e090c73c40258b82351c95587530bbe17ac3228061065a0c84194812117ee4ab481e872e802f17742e088171d2a351c03092ab0ea6191419683210652151c09081310ad1003e01a80050056005400c800f1b5239f451082631d22003e6a3907b075e1392002c02b006a00543d28003000a009400e8019006e000400b88ff1de100066e58db30cde18cc0078261000100660048035003a006401580150bba1b0c1f383b50bca2bb405580c2804b06340158035001217743d28003005a01046e780251eaa01a431880d728b6179a020c02d005600d400a80090bba1e9400186e70fb2526c025803b0c6201046e5824328b63b1a020c017048636bc1338a20806f368c00b8e5c800b00242ee8005005a00dc37380090bba00b401b802b006a00543d2804b0032526c01d81b1007f0cec6d18e5d012e01b201dcdc71ea23d1404b82431d8500de08a8e60805b00ac01a8015001217743d286f90df61b8c7af8dcf1e9a012c04b8058800b002401680050dbe00b400480050dee00d400e818d00561e94001802f006e38dc7828ef11dd6182c01d847f090a498477440378356368c72e8dfb1cad00162ee9501000900be0048035003a006407080a5006e066401580150bba170436a91050126024408680632802131c113858d075e1bdc57c8f87109200fa016d2531dda06ac72c402b806a00540168041031a00bc07080a10056013a017c009006a00b402080150bba012c00c8047005e06347309145036228bc7aa8e0f06063d847ff8de0808f063409e86f908d63982020c02d006a005402080e1014200ac0279429049d01060168035002a00242ee804b00a60064017cfb30df2011c028813c805b00d400a80090bba00b4017804b003201040298fb30df2011c0288e1b1d22) (ReplayFast.packedGroup 5 0x2400383910bba53cc00a8043002200342d880fb0a2e002c15b400d80660e44017800d0f9a0d340208a670e8648142dd93f913aa03b4242841514f901062aa83ff0efa0ae4611836901da16cc016939914d900de0038169031e059c1a6803300120e442ee83bb01fa282c38c8a070e664114793890f06ba21bc9ba8a02802b00241c88014800f001c0c781690012026c1da8a168057026c50b40078296429c3e6854f007e00d41da8fbd069a026c1c88a1700660ebc4c587430b764fe44ea886d090a001c015403380660ee402040338faa17140b48167008e00dc0c7834d076e1c6401940378b8a010407787d502d2063c1c88037214e3ef46e8404782d2063c0b3814b0762429c17f8a1c80830ef40b38040808b05940c740418766282c504874306822282019ca0b142e28742aa90b880130044004402380021f3402091f101da02fc84c890b0066002408d80230ef624ca019c005006501060028a18805702e450840198b5a00140048031221900260018009007e063c0028244801300fc0c7800100060d5c00283bb076a00243e68a7329d62a12004d1f10b5a16f427b855d247a1ecc3da8f7d01fd000e002801a800300040028acc80030064564802b02d20004015800315a20ed41a840039592062c015400180062a1c3be8000800700ac5648379076a2b42000c02b15920de456885dd00122b344ab8169031e520c08580b90f9a2ac42a5800100064cc41a983f7121a0fbc4619189274a0a5c55d8567155623c2000c009159200ac0b4818f01722ac41bc8ad129061774566868d000246743e687331f7a308c2428f4080132b34564802b006a01041bc8ad1008a2a1c0b4877d031e00648cd9483077a1e2c3e68a630a96084c00487b50f66021c001868f156216cc1b4404580562b241bc8ad1076a0062021c169031d00261c28209053a3a8a003c009000d01060048306807f0024042403d801203ca01dc00901ed00e6004831a806f0024125403580120f5a017c009276100b6004934a8057002454b4029801229a2013c00914f100860048a92803f0024546401d8012283200dc0091529004e0048a8e801f002452a400d80120efa005c0b909420024005886b01c2006c0518499008600742cb85950b22161403285d9001a051c0a58153001e20fc2f48dfd0e06004ca12840525d5002e010800b003600242cb85950b2216142ec814b07890076250800902ea05e40058065003a1f8c1e4400b801612840ba83950001002e00f801b0b2e002c30e869307de021a005c02700161b0c004801b003e00842cb85950b2216142ec80df10d60004071839315d9002e013801b0146))) (q (ReplayFast.packedGroup 4 0x29c41848aca801f063c0008003000a001e0c5816714390006000800f0006001404d8011000e282a008c00b000a000c04d947f1411003e0008005007e285c04d8002801b00fc01a400b80060004006800b0006026c0028379143900260048003802202e40008005003a00f401d8003004200d41d780270efa050c1c683b9001e1eb40b2885f031e241407e81de8023001400e8011003e00f400a85c5099a006c01c80130076105c478858d12e60112008c01f002200560018020802300042d3803d0f9e155491c803b117e427487e83af004d0016002830b007600440028181002a05a41bc818f12ba520c8cd87cd002e2acc05c8277082a0e4c06880ed2982374c19a88a8802f520c3e6810b061600041a09215240a22b4076802d002d0056002801500be520c0c7814f000100560ac895d159600642ae8022800b05140158005077600f400a85c502d21f4c1bc818f1512429c3e680ef06dd00561dd801500790016014802f031e05a4538800514e500be014803f14e20de453b8011005100ae1d6802900560de41da8a7680570eb45388005076a027200ac00d000100460058000801b002404d8a17075a0eec5418acb264e0e1ca3589170f9a22e4a4184ab031d0026002803f031e058c0048031247a008a005c00900160eec01b802a8017) (q (ReplayFast.packedGroup 1 0xc00281690012285a000c003000a063c0008007001a063c000803f0016000c0028a711596265401287cc801b063c000800d007e002c002800f142e) (ReplayFast.packedGroup 0 0xc00081630002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36999 : (runProg 6 (evenMask 217) (s36999,get4 s36999 0) p36999).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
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
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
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
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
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
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6561 := (m.poolC false [27, 57] [40] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6709 := (m.poolC false [57, 63] [40] 0 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h56 h62 h70 h72 h78 h90 h94 h95 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u31 := (R u95 Z1572 95)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s36999 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3382,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1039,(R (R Z4750 u8 8) u72 72),Z1039,Z1039⟩,⟨Z1772,(R Z5505 u56 56),Z1772,Z1772⟩,⟨(R u49 Z2524 49),Z7253,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z176,Z3653,Z176,Z176⟩,⟨(R u95 Z1183 95),(R (R Z4853 u8 8) u72 72),(R u95 Z1183 95),(R u95 Z1183 95)⟩,⟨Z1944,Z5763,Z1944,Z1944⟩,⟨(R u113 Z2718 113),Z7511,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z509 u90 90),Z3866,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u26 Z1326 26),Z4965,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2170,Z6430,Z2170,Z2170⟩,⟨Z2888,Z7684,Z2888,Z2888⟩⟩,⟨⟨Z922,(R Z4242 u124 124),Z922,Z922⟩,⟨(R Z1517 u94 94),Z5260,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2315 109),Z6847,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u45 Z3121 45)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3489,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1090,(R (R Z4785 u8 8) u72 72),Z1090,Z1090⟩,⟨Z1833,(R Z5573 u56 56),Z1833,Z1833⟩,⟨(R u113 Z2556 113),Z7410,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3708,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1212,(R (R Z4871 u8 8) u72 72),Z1212,Z1212⟩,⟨(R u70 Z1988 70),(R Z5815 u124 124),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2783,Z7568,Z2783,Z2783⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z3975 u8 8) u72 72),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u95 Z1391 95),Z5004,(R u95 Z1391 95),(R u95 Z1391 95)⟩,⟨(R u43 Z2213 43),(R Z6576 u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u26 Z2956 26),(R Z7736 u94 94),(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨Z984,Z4516,Z984,Z984⟩,⟨(R u95 Z1604 95),(R Z5300 u124 124),(R u95 Z1604 95),(R u95 Z1604 95)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z7069,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,(R u62 Z3183 62)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3545,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1122,(R (R Z4804 u8 8) u72 72),Z1122,Z1122⟩,⟨Z1866,Z5675,Z1866,Z1866⟩,⟨(R u113 Z2614 113),Z7433,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z318,Z3760,Z318,Z318⟩,⟨(R Z1248 u72 72),(R (R (R Z4890 u8 8) u56 56) u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2044,(R Z5994 u94 94),Z2044,Z2044⟩,⟨Z2819,(R Z7599 u94 94),Z2819,Z2819⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4020 u8 8) u72 72),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1420,(R Z5032 u56 56),Z1420,Z1420⟩,⟨(R u107 Z2238 107),Z6650,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u43 Z3007 43),(R Z7780 u94 94),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z1001,(R Z4580 u124 124),Z1001,Z1001⟩,⟨(R u95 Z1620 95),Z5368,(R u95 Z1620 95),(R u95 Z1620 95)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7136,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3264⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3591,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1155,(R (R (R Z4822 u8 8) u56 56) u72 72),Z1155,Z1155⟩,⟨Z1885,Z5716,Z1885,Z1885⟩,⟨(R Z2675 u124 124),(R Z7460 u94 94),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z351 u72 72),Z3816,(R Z351 u72 72),(R Z351 u72 72)⟩,⟨(R u26 Z1310 26),(R Z4934 u124 124),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2086,(R Z6314 u94 94),Z2086,Z2086⟩,⟨Z2872,(R Z7643 u94 94),Z2872,Z2872⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4048 u8 8) u72 72),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1461 u90 90) u124 124),Z5203,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u107 Z2272 107),Z6792,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3063,(R Z7796 u94 94),Z3063,Z3063⟩⟩,⟨⟨Z1023,Z4708,Z1023,Z1023⟩,⟨Z1669,Z5425,Z1669,Z1669⟩,⟨(R u113 Z2507 113),Z7201,(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R (R Z3312 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3390,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1044,(R (R Z4772 u8 8) u72 72),Z1044,Z1044⟩,⟨Z1779,Z5531,Z1779,Z1779⟩,⟨(R u49 Z2528 49),(R Z7261 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z183,Z3671,Z183,Z183⟩,⟨Z1187,(R (R Z4858 u8 8) u72 72),Z1187,Z1187⟩,⟨Z1964,(R Z5779 u56 56),Z1964,Z1964⟩,⟨(R u113 Z2726 113),(R Z7532 u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u107 Z542 107),Z3875,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u26 Z1333 26),(R Z4976 u124 124),(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨Z2178,(R Z6458 u94 94),Z2178,Z2178⟩,⟨Z2892,Z7693,Z2892,Z2892⟩⟩,⟨⟨(R Z933 u90 90),(R Z4356 u56 56),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u26 Z1524 26),Z5268,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u109 Z2320 109),(R Z6852 u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u109 Z3150 109)⟩⟩,⟨⟨⟨Z35,Z3498,Z35,Z35⟩,⟨Z1095,(R (R Z4790 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1843,(R Z5578 u124 124),Z1843,Z1843⟩,⟨Z2575,Z7417,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z232 65),Z3715,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z4876 u8 8) u72 72),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2006,(R (R Z5832 u56 56) u124 124),Z2006,Z2006⟩,⟨Z2787,Z7574,Z2787,Z2787⟩⟩,⟨⟨Z593,(R (R Z3984 u8 8) u72 72),Z593,Z593⟩,⟨(R u95 Z1397 95),(R Z5008 u56 56),(R u95 Z1397 95),(R u95 Z1397 95)⟩,⟨(R u43 Z2225 43),(R Z6585 u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u26 Z2962 26),(R Z7740 u94 94),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨Z989,Z4536,Z989,Z989⟩,⟨(R u95 Z1608 95),Z5306,(R u95 Z1608 95),(R u95 Z1608 95)⟩,⟨(R u109 Z2356 109),(R Z7086 u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3232⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3551,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1128,(R (R Z4808 u8 8) u72 72),Z1128,Z1128⟩,⟨Z1873,Z5688,Z1873,Z1873⟩,⟨Z2628,Z7443,Z2628,Z2628⟩⟩,⟨⟨(R Z324 u8 8),Z3767,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R Z1253 u72 72),(R (R (R Z4895 u8 8) u72 72) u124 124),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2049,(R Z6134 u94 94),Z2049,Z2049⟩,⟨Z2830,(R Z7603 u94 94),Z2830,Z2830⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4029 u8 8) u72 72),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u26 Z1424 26),Z5042,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨Z2242,Z6709,Z2242,Z2242⟩,⟨(R u43 Z3018 43),(R Z7784 u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z1005,Z4604,Z1005,Z1005⟩,⟨(R u95 Z1624 95),(R Z5378 u56 56),(R u95 Z1624 95),(R u95 Z1624 95)⟩,⟨Z2456,(R Z7141 u94 94),Z2456,Z2456⟩,Z3270⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3613,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1164,(R (R Z4839 u8 8) u72 72),Z1164,Z1164⟩,⟨Z1889,(R Z5728 u56 56),Z1889,Z1889⟩,⟨(R Z2679 u124 124),Z7480,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u65 Z440 65),Z3821,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1314 26),Z4946,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R Z2097 u72 72),Z6342,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2876,(R Z7653 u94 94),Z2876,Z2876⟩⟩,⟨⟨(R u16 Z796 16),Z4080,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R (R Z1465 u90 90) u124 124),Z5217,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R Z2294 u124 124),Z6803,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3071,Z7842,Z3071,Z3071⟩⟩,⟨⟨Z1027,(R (R Z4736 u8 8) u72 72),Z1027,Z1027⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5450 u56 56),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2511 113),(R Z7218 u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3439,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1067,(R (R Z4776 u8 8) u72 72),Z1067,Z1067⟩,⟨Z1784,Z5544,Z1784,Z1784⟩,⟨(R u49 Z2532 49),Z7282,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z190 u72 72),Z3680,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u95 Z1191 95),(R (R Z4862 u8 8) u72 72),(R u95 Z1191 95),(R u95 Z1191 95)⟩,⟨(R u70 Z1973 70),(R Z5785 u56 56),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R Z2757 u56 56),(R Z7536 u94 94),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u107 Z551 107),Z3880,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1369,Z4994,Z1369,Z1369⟩,⟨Z2198,Z6486,Z2198,Z2198⟩,⟨(R u113 Z2924 113),(R Z7703 u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z957,Z4472,Z957,Z957⟩,⟨(R u62 (R u26 Z1532 26) 62),(R Z5281 u56 56),(R u62 (R u26 Z1532 26) 62),(R u62 (R u26 Z1532 26) 62)⟩,⟨(R u109 Z2324 109),Z6868,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u62 Z3169 62)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3506,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1100,(R (R Z4794 u8 8) u72 72),Z1100,Z1100⟩,⟨Z1851,(R Z5585 u124 124),Z1851,Z1851⟩,⟨(R u49 Z2579 49),Z7421,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3722,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1231,(R (R (R Z4880 u8 8) u72 72) u124 124),Z1231,Z1231⟩,⟨Z2021,(R (R Z5857 u56 56) u124 124),Z2021,Z2021⟩,⟨(R Z2809 u56 56),Z7578,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z606,(R (R Z4004 u8 8) u72 72),Z606,Z606⟩,⟨Z1410,Z5013,Z1410,Z1410⟩,⟨(R u107 Z2229 107),(R Z6590 u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),Z7762,(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z993,Z4556,Z993,Z993⟩,⟨(R u95 Z1612 95),Z5332,(R u95 Z1612 95),(R u95 Z1612 95)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7103,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(R Z3237 u31 31)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3569,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u70 Z1137 70),(R (R Z4814 u8 8) u72 72),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1877,Z5697,Z1877,Z1877⟩,⟨Z2652,Z7451,Z2652,Z2652⟩⟩,⟨⟨Z343,Z3793,Z343,Z343⟩,⟨Z1293,(R (R (R Z4902 u8 8) u72 72) u124 124),Z1293,Z1293⟩,⟨Z2060,Z6218,Z2060,Z2060⟩,⟨Z2837,Z7626,Z2837,Z2837⟩⟩,⟨⟨(R u109 Z660 109),(R (R (R Z4034 u8 8) u56 56) u72 72),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u26 Z1429 26),(R Z5048 u124 124),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u43 Z2246 43),(R Z6739 u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u107 Z3042 107),(R Z7788 u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z1009,(R Z4640 u124 124),Z1009,Z1009⟩,⟨(R u16 Z1639 16),Z5392,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R Z2484 u80 80),Z7156,(R Z2484 u80 80),(R Z2484 u80 80)⟩,(R u62 Z3277 62)⟩⟩,⟨⟨⟨Z141,Z3620,Z141,Z141⟩,⟨Z1175,(R (R Z4844 u8 8) u72 72),Z1175,Z1175⟩,⟨Z1913,(R Z5743 u56 56),Z1913,Z1913⟩,⟨(R u49 Z2687 49),Z7484,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u26 Z475 26),Z3835,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1318 26),Z4954,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R Z2101 u72 72),(R Z6368 u94 94),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2880,(R Z7657 u94 94),Z2880,Z2880⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4111 u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1489 u31 31),Z5229,(R Z1489 u31 31),(R Z1489 u31 31)⟩,⟨(R u45 Z2301 45),(R Z6820 u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3076,Z7851,Z3076,Z3076⟩⟩,⟨⟨Z1031,(R (R Z4741 u8 8) u72 72),Z1031,Z1031⟩,⟨Z1731,(R Z5460 u56 56),Z1731,Z1731⟩,⟨(R u113 Z2515 113),(R Z7229 u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3467,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1077,(R (R (R Z4780 u8 8) u56 56) u72 72),Z1077,Z1077⟩,⟨(R u107 Z1818 107),(R Z5548 u124 124),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2552 113),Z7399,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3688,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1197,(R (R Z4867 u8 8) u72 72),Z1197,Z1197⟩,⟨(R u70 Z1982 70),(R Z5793 u124 124),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2773,Z7561,Z2773,Z2773⟩⟩,⟨⟨(R u107 Z558 107),Z3884,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1383 u31 31),(R Z4998 u56 56),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨Z2204,(R Z6534 u94 94),Z2204,Z2204⟩,⟨Z2946,Z7728,Z2946,Z2946⟩⟩,⟨⟨Z962,Z4494,Z962,Z962⟩,⟨(R u95 Z1600 95),(R Z5289 u124 124),(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨(R u109 Z2328 109),Z6879,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u62 Z3179 62)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3524,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1108,(R (R Z4799 u8 8) u72 72),Z1108,Z1108⟩,⟨Z1859,Z5662,Z1859,Z1859⟩,⟨(R u113 Z2602 113),Z7428,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3739,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1238,(R (R (R Z4885 u8 8) u56 56) u72 72),Z1238,Z1238⟩,⟨Z2032,(R Z5865 u56 56),Z2032,Z2032⟩,⟨Z2813,Z7593,Z2813,Z2813⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4010 u8 8) u72 72),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u26 Z1416 26),Z5022,(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u107 Z2234 107),(R Z6598 u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(R Z7776 u94 94),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z997,Z4568,Z997,Z997⟩,⟨(R u95 Z1616 95),Z5353,(R u95 Z1616 95),(R u95 Z1616 95)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7126,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R u95 Z3250 95)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3575,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1149,(R (R Z4818 u8 8) u72 72),Z1149,Z1149⟩,⟨Z1881,(R Z5704 u56 56),Z1881,Z1881⟩,⟨Z2661,(R Z7456 u94 94),Z2661,Z2661⟩⟩,⟨⟨(R Z347 u72 72),Z3800,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1305 u90 90),Z4928,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2078,Z6300,Z2078,Z2078⟩,⟨Z2868,Z7632,Z2868,Z2868⟩⟩,⟨⟨Z724,(R (R (R Z4039 u8 8) u72 72) u124 124),Z724,Z724⟩,⟨Z1444,(R Z5055 u124 124),Z1444,Z1444⟩,⟨(R u43 Z2250 43),Z6781,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3054,(R Z7792 u94 94),Z3054,Z3054⟩⟩,⟨⟨Z1019,Z4690,Z1019,Z1019⟩,⟨(R Z1647 u31 31),(R (R Z5412 u56 56) u124 124),(R Z1647 u31 31),(R Z1647 u31 31)⟩,⟨(R u49 Z2491 49),Z7191,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3299⟩⟩,⟨⟨⟨Z165,Z3639,Z165,Z165⟩,⟨(R u95 Z1179 95),(R (R Z4849 u8 8) u72 72),(R u95 Z1179 95),(R u95 Z1179 95)⟩,⟨(R u109 Z1930 109),(R Z5751 u124 124),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2708 113),(R Z7492 u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u78 Z496 78),Z3860,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u26 Z1322 26),Z4960,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6410,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2884,Z7678,Z2884,Z2884⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4224,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u95 Z1506 95),Z5252,(R u95 Z1506 95),(R u95 Z1506 95)⟩,⟨(R u45 Z2310 45),(R Z6830 u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u62 (R u45 Z3108 45) 62)⟩,⟨⟨Z1035,(R (R Z4745 u8 8) u72 72),Z1035,Z1035⟩,⟨Z1756,(R Z5496 u124 124),Z1756,Z1756⟩,⟨(R u113 Z2519 113),Z7244,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3384,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1040,(R (R Z4768 u8 8) u72 72),Z1040,Z1040⟩,⟨Z1774,(R Z5507 u124 124),Z1774,Z1774⟩,⟨(R u49 Z2525 49),Z7255,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z177,Z3654,Z177,Z177⟩,⟨Z1184,(R (R Z4854 u8 8) u72 72),Z1184,Z1184⟩,⟨Z1949,(R Z5764 u56 56),Z1949,Z1949⟩,⟨(R u113 Z2719 113),(R Z7522 u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u43 Z519 43),Z3868,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u26 Z1327 26),Z4967,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2175,Z6434,Z2175,Z2175⟩,⟨Z2889,Z7687,Z2889,Z2889⟩⟩,⟨⟨(R Z930 u90 90),Z4252,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u26 Z1520 26),Z5262,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u109 Z2316 109),(R Z6849 u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u109 Z3143 109)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3491,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1091,(R (R Z4787 u8 8) u72 72),Z1091,Z1091⟩,⟨Z1837,(R Z5574 u124 124),Z1837,Z1837⟩,⟨(R u113 Z2557 113),Z7411,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3710,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R Z1222 u8 8),(R (R (R Z4872 u8 8) u56 56) u72 72),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u70 Z1989 70),(R Z5828 u56 56),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R Z2784 u126 126),(R Z7569 u94 94),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z579,(R (R Z3976 u8 8) u72 72),Z579,Z579⟩,⟨(R u95 Z1393 95),Z5005,(R u95 Z1393 95),(R u95 Z1393 95)⟩,⟨(R u43 Z2214 43),(R Z6578 u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u62 Z2958 62),(R Z7737 u94 94),(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨Z985,Z4520,Z985,Z985⟩,⟨(R u95 Z1605 95),Z5302,(R u95 Z1605 95),(R u95 Z1605 95)⟩,⟨(R u45 Z2334 45),(R Z7073 u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u62 Z3184 62)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3546,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u70 Z1124 70),(R (R Z4805 u8 8) u72 72),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1867,Z5679,Z1867,Z1867⟩,⟨(R u113 Z2616 113),Z7434,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z320,Z3762,Z320,Z320⟩,⟨(R Z1250 u72 72),(R (R (R Z4891 u8 8) u72 72) u124 124),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2046,(R Z5996 u94 94),Z2046,Z2046⟩,⟨Z2821,(R Z7600 u94 94),Z2821,Z2821⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4024 u8 8) u72 72),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1421,(R Z5033 u124 124),Z1421,Z1421⟩,⟨(R u107 Z2239 107),Z6694,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u43 Z3009 43),(R Z7781 u94 94),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z1002,Z4586,Z1002,Z1002⟩,⟨(R u95 Z1621 95),(R Z5369 u56 56),(R u95 Z1621 95),(R u95 Z1621 95)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7138 u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R u62 Z3265 62)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3593,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1158,(R (R (R Z4823 u8 8) u72 72) u124 124),Z1158,Z1158⟩,⟨Z1886,(R Z5722 u124 124),Z1886,Z1886⟩,⟨(R Z2676 u124 124),Z7475,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z352,Z3817,Z352,Z352⟩,⟨(R u26 Z1311 26),Z4936,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2087,(R Z6316 u94 94),Z2087,Z2087⟩,⟨Z2873,Z7648,Z2873,Z2873⟩⟩,⟨⟨(R u16 Z783 16),Z4054,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R (R Z1462 u90 90) u124 124),(R Z5204 u56 56),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u107 Z2273 107),Z6796,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3065,Z7828,Z3065,Z3065⟩⟩,⟨⟨Z1024,(R (R Z4712 u56 56) u124 124),Z1024,Z1024⟩,⟨(R (R Z1677 u80 80) u94 94),Z5443,(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R u113 Z2508 113),Z7215,(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R (R Z3313 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3432,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1063,(R (R Z4773 u8 8) u72 72),Z1063,Z1063⟩,⟨Z1780,(R Z5538 u56 56),Z1780,Z1780⟩,⟨(R u49 Z2529 49),(R Z7262 u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z187,Z3672,Z187,Z187⟩,⟨(R u95 Z1188 95),(R (R Z4859 u8 8) u72 72),(R u95 Z1188 95),(R u95 Z1188 95)⟩,⟨(R Z1965 u6 6),(R Z5780 u124 124),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2731,(R Z7533 u94 94),Z2731,Z2731⟩⟩,⟨⟨(R u107 Z545 107),Z3876,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1360,Z4978,Z1360,Z1360⟩,⟨Z2179,(R Z6460 u94 94),Z2179,Z2179⟩,⟨Z2893,Z7695,Z2893,Z2893⟩⟩,⟨⟨(R Z934 u90 90),(R Z4360 u124 124),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u62 (R u26 Z1526 26) 62),Z5269,(R u62 (R u26 Z1526 26) 62),(R u62 (R u26 Z1526 26) 62)⟩,⟨(R u109 Z2321 109),(R Z6853 u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u109 Z3151 109)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3500,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1096,(R (R Z4791 u8 8) u72 72),Z1096,Z1096⟩,⟨Z1847,Z5580,Z1847,Z1847⟩,⟨(R u49 Z2576 49),Z7418,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3716,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R Z4877 u8 8) u72 72),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2015,(R Z5853 u56 56),Z2015,Z2015⟩,⟨Z2803,Z7575,Z2803,Z2803⟩⟩,⟨⟨Z594,(R (R Z3992 u8 8) u72 72),Z594,Z594⟩,⟨(R u95 Z1399 95),(R Z5009 u124 124),(R u95 Z1399 95),(R u95 Z1399 95)⟩,⟨(R u107 Z2226 107),(R Z6586 u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u62 Z2963 62),Z7752,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z990,(R Z4540 u56 56),Z990,Z990⟩,⟨(R u95 Z1609 95),(R (R Z5307 u56 56) u124 124),(R u95 Z1609 95),(R u95 Z1609 95)⟩,⟨(R u109 Z2357 109),Z7091,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3234 u31 31)⟩⟩,⟨⟨⟨Z88,Z3563,Z88,Z88⟩,⟨(R u70 Z1131 70),(R (R (R Z4809 u8 8) u56 56) u72 72),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1874,(R Z5690 u124 124),Z1874,Z1874⟩,⟨Z2648,(R Z7444 u94 94),Z2648,Z2648⟩⟩,⟨⟨(R Z325 u8 8),Z3769,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u26 Z1255 26),(R (R Z4897 u8 8) u72 72),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2050,Z6156,Z2050,Z2050⟩,⟨Z2834,(R Z7604 u94 94),Z2834,Z2834⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4030 u8 8) u72 72),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u26 Z1425 26),(R Z5043 u56 56),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u43 Z2243 43),Z6710,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u43 Z3019 43),(R Z7785 u94 94),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z1006,(R Z4608 u56 56),Z1006,Z1006⟩,⟨Z1625,(R Z5379 u124 124),Z1625,Z1625⟩,⟨Z2478,(R Z7142 u94 94),Z2478,Z2478⟩,Z3271⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3614,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1167,(R (R Z4840 u8 8) u72 72),Z1167,Z1167⟩,⟨Z1890,Z5738,Z1890,Z1890⟩,⟨(R Z2680 u124 124),Z7481,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z455,Z3823,Z455,Z455⟩,⟨(R u26 Z1315 26),Z4947,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R Z2098 u72 72),Z6344,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2877,(R Z7654 u94 94),Z2877,Z2877⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u14 14) 16),Z4104,(R u16 (R (R Z799 u8 8) u14 14) 16),(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,⟨Z1466,(R Z5219 u124 124),Z1466,Z1466⟩,⟨(R u45 Z2297 45),Z6808,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3073,Z7844,Z3073,Z3073⟩⟩,⟨⟨Z1028,(R (R Z4737 u8 8) u72 72),Z1028,Z1028⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5451 u124 124),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2512 113),Z7225,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3460,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1068,(R (R Z4777 u8 8) u72 72),Z1068,Z1068⟩,⟨(R u43 Z1789 43),Z5545,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2549 113),Z7288,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z192 u72 72),Z3682,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u95 Z1192 95),(R (R Z4863 u8 8) u72 72),(R u95 Z1192 95),(R u95 Z1192 95)⟩,⟨(R u70 Z1976 70),(R Z5787 u124 124),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2763,(R Z7537 u94 94),Z2763,Z2763⟩⟩,⟨⟨(R u107 Z554 107),Z3881,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1374,Z4995,Z1374,Z1374⟩,⟨Z2201,(R Z6500 u94 94),Z2201,Z2201⟩,⟨(R u113 Z2928 113),(R Z7704 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z958,Z4480,Z958,Z958⟩,⟨(R u62 Z1534 62),(R Z5282 u124 124),(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R u109 Z2325 109),Z6875,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u62 Z3171 62)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3517,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1102,(R (R (R Z4795 u8 8) u56 56) u72 72),Z1102,Z1102⟩,⟨Z1853,Z5657,Z1853,Z1853⟩,⟨(R u49 Z2588 49),Z7422,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3733,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1232,(R (R Z4882 u8 8) u72 72),Z1232,Z1232⟩,⟨Z2025,(R Z5859 u56 56),Z2025,Z2025⟩,⟨(R Z2810 u56 56),(R Z7579 u94 94),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z607,(R (R Z4006 u8 8) u72 72),Z607,Z607⟩,⟨Z1413,Z5016,Z1413,Z1413⟩,⟨(R u107 Z2230 107),(R Z6594 u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),Z7764,(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z994,Z4560,Z994,Z994⟩,⟨(R u95 Z1613 95),Z5335,(R u95 Z1613 95),(R u95 Z1613 95)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z7109 u94 94),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(R u95 Z3241 95)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3570,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u70 Z1140 70),(R (R Z4815 u8 8) u72 72),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1878,(R Z5698 u56 56),Z1878,Z1878⟩,⟨(R Z2653 u56 56),Z7452,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z344,Z3794,Z344,Z344⟩,⟨(R Z1301 u90 90),Z4922,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R (R Z2072 u8 8) u56 56),Z6227,(R (R Z2072 u8 8) u56 56),(R (R Z2072 u8 8) u56 56)⟩,⟨Z2838,Z7627,Z2838,Z2838⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R (R Z4035 u8 8) u56 56) u72 72),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1430,Z5050,Z1430,Z1430⟩,⟨(R u43 Z2247 43),Z6744,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3044 107),(R Z7789 u94 94),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z1016,Z4648,Z1016,Z1016⟩,⟨(R u16 Z1642 16),(R Z5393 u56 56),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R Z2485 u80 80),Z7165,(R Z2485 u80 80),(R Z2485 u80 80)⟩,(R u62 Z3280 62)⟩⟩,⟨⟨⟨Z161,Z3632,Z161,Z161⟩,⟨(R u95 Z1176 95),(R (R (R Z4845 u8 8) u56 56) u72 72),(R u95 Z1176 95),(R u95 Z1176 95)⟩,⟨(R u109 Z1918 109),(R Z5744 u124 124),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2688 49),Z7485,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u26 Z479 26),Z3854,(R u26 Z479 26),(R u26 Z479 26)⟩,⟨(R u26 Z1319 26),Z4955,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6402,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2881,(R Z7658 u94 94),Z2881,Z2881⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4112 u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1490 u31 31),Z5247,(R Z1490 u31 31),(R Z1490 u31 31)⟩,⟨(R u45 Z2307 45),Z6825,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3077,Z7852,Z3077,Z3077⟩⟩,⟨⟨Z1032,(R (R Z4742 u8 8) u72 72),Z1032,Z1032⟩,⟨Z1742,(R Z5461 u124 124),Z1742,Z1742⟩,⟨(R u113 Z2516 113),Z7236,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3472,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1082,(R (R (R Z4781 u8 8) u72 72) u124 124),Z1082,Z1082⟩,⟨(R u107 Z1819 107),Z5554,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2553 113),(R Z7402 u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3691,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1201,(R (R Z4868 u8 8) u72 72),Z1201,Z1201⟩,⟨(R u70 Z1984 70),(R Z5804 u124 124),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨Z2776,Z7562,Z2776,Z2776⟩⟩,⟨⟨Z559,Z3885,Z559,Z559⟩,⟨(R Z1385 u31 31),(R Z4999 u124 124),(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨Z2206,Z6561,Z2206,Z2206⟩,⟨Z2949,Z7732,Z2949,Z2949⟩⟩,⟨⟨Z967,Z4496,Z967,Z967⟩,⟨(R u95 Z1601 95),Z5291,(R u95 Z1601 95),(R u95 Z1601 95)⟩,⟨Z2329,Z6880,Z2329,Z2329⟩,(R u62 Z3180 62)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3525,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1110,(R (R Z4801 u8 8) u72 72),Z1110,Z1110⟩,⟨Z1862,Z5667,Z1862,Z1862⟩,⟨(R u113 Z2603 113),Z7429,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),Z3756,(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨Z1240,(R (R (R Z4886 u8 8) u72 72) u124 124),Z1240,Z1240⟩,⟨Z2035,(R Z5867 u124 124),Z2035,Z2035⟩,⟨Z2815,Z7595,Z2815,Z2815⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4011 u8 8) u72 72),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u26 Z1417 26),Z5023,(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u107 Z2235 107),(R Z6599 u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2999,(R Z7777 u94 94),Z2999,Z2999⟩⟩,⟨⟨Z998,Z4570,Z998,Z998⟩,⟨(R u95 Z1617 95),Z5358,(R u95 Z1617 95),(R u95 Z1617 95)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7127,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R u95 Z3252 95)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3578,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1151,(R (R Z4819 u8 8) u72 72),Z1151,Z1151⟩,⟨Z1882,(R Z5706 u124 124),Z1882,Z1882⟩,⟨Z2666,(R Z7457 u94 94),Z2666,Z2666⟩⟩,⟨⟨(R Z348 u72 72),Z3810,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1306,Z4929,Z1306,Z1306⟩,⟨Z2080,Z6302,Z2080,Z2080⟩,⟨Z2869,Z7633,Z2869,Z2869⟩⟩,⟨⟨(R Z750 u31 31),(R (R (R Z4040 u8 8) u72 72) u124 124),(R Z750 u31 31),(R Z750 u31 31)⟩,⟨Z1445,Z5196,Z1445,Z1445⟩,⟨(R u43 Z2252 43),(R Z6784 u94 94),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3057,(R Z7793 u94 94),Z3057,Z3057⟩⟩,⟨⟨Z1020,Z4692,Z1020,Z1020⟩,⟨(R u95 Z1656 95),(R Z5414 u56 56),(R u95 Z1656 95),(R u95 Z1656 95)⟩,⟨(R u49 Z2495 49),Z7192,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3300⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3641,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1180,(R (R Z4850 u8 8) u72 72),Z1180,Z1180⟩,⟨(R u109 Z1931 109),Z5755,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2712 113),Z7497,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u78 Z498 78),Z3861,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u26 Z1323 26),Z4961,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6414 u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2885,Z7680,Z2885,Z2885⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4232,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u95 Z1507 95),Z5253,(R u95 Z1507 95),(R u95 Z1507 95)⟩,⟨(R u45 Z2311 45),(R Z6839 u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u62 (R u45 Z3113 45) 62)⟩,⟨⟨Z1036,(R (R Z4746 u8 8) u72 72),Z1036,Z1036⟩,⟨Z1768,(R Z5499 u56 56),Z1768,Z1768⟩,⟨(R u113 Z2521 113),Z7246,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3385,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1041,(R (R Z4769 u8 8) u72 72),Z1041,Z1041⟩,⟨Z1775,Z5527,Z1775,Z1775⟩,⟨(R u49 Z2526 49),(R Z7258 u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z181,Z3656,Z181,Z181⟩,⟨(R u95 Z1185 95),(R (R (R Z4855 u8 8) u56 56) u72 72),(R u95 Z1185 95),(R u95 Z1185 95)⟩,⟨Z1955,Z5774,Z1955,Z1955⟩,⟨(R u113 Z2720 113),Z7527,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u43 Z522 43),Z3873,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u26 Z1329 26),Z4974,(R u26 Z1329 26),(R u26 Z1329 26)⟩,⟨Z2176,Z6436,Z2176,Z2176⟩,⟨Z2890,(R Z7688 u94 94),Z2890,Z2890⟩⟩,⟨⟨(R Z931 u90 90),Z4258,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1521,Z5263,Z1521,Z1521⟩,⟨(R u109 Z2317 109),(R Z6850 u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u109 Z3145 109)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3495,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1093,(R (R Z4788 u8 8) u72 72),Z1093,Z1093⟩,⟨Z1840,Z5576,Z1840,Z1840⟩,⟨(R u113 Z2558 113),Z7413,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3712,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R Z1223 u56 56),(R (R (R Z4873 u8 8) u72 72) u124 124),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z1990,(R Z5829 u124 124),Z1990,Z1990⟩,⟨(R Z2785 u126 126),Z7572,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z3982 u8 8) u72 72),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1394,Z5006,Z1394,Z1394⟩,⟨(R u43 Z2222 43),(R Z6582 u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u62 (R u26 Z2959 26) 62),(R Z7738 u94 94),(R u62 (R u26 Z2959 26) 62),(R u62 (R u26 Z2959 26) 62)⟩⟩,⟨⟨Z986,Z4532,Z986,Z986⟩,⟨(R u95 Z1606 95),(R Z5303 u56 56),(R u95 Z1606 95),(R u95 Z1606 95)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z7078,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3547,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1125,(R (R Z4806 u8 8) u72 72),Z1125,Z1125⟩,⟨Z1869,Z5682,Z1869,Z1869⟩,⟨(R u113 Z2617 113),(R Z7435 u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3763,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1251 u72 72),(R (R Z4893 u8 8) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2047,Z6112,Z2047,Z2047⟩,⟨Z2822,(R Z7601 u94 94),Z2822,Z2822⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4026 u8 8) u72 72),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1422,Z5036,Z1422,Z1422⟩,⟨(R u107 Z2240 107),Z6696,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u43 Z3011 43),(R Z7782 u94 94),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z1003,Z4588,Z1003,Z1003⟩,⟨(R u95 Z1622 95),Z5373,(R u95 Z1622 95),(R u95 Z1622 95)⟩,⟨Z2435,(R Z7139 u94 94),Z2435,Z2435⟩,(R u62 Z3267 62)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3595,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1160,(R (R Z4825 u8 8) u72 72),Z1160,Z1160⟩,⟨Z1887,Z5724,Z1887,Z1887⟩,⟨Z2677,Z7478,Z2677,Z2677⟩⟩,⟨⟨Z406,Z3818,Z406,Z406⟩,⟨(R u26 Z1312 26),Z4940,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2089,Z6334,Z2089,Z2089⟩,⟨Z2874,Z7650,Z2874,Z2874⟩⟩,⟨⟨(R u16 Z784 16),Z4056,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R (R Z1463 u90 90) u124 124),(R Z5205 u124 124),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u107 Z2275 107),(R Z6797 u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3067,Z7830,Z3067,Z3067⟩⟩,⟨⟨Z1025,(R (R Z4734 u8 8) u72 72),Z1025,Z1025⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5447,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2509 113),Z7216,(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R Z3314 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3433,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1064,(R (R Z4774 u8 8) u72 72),Z1064,Z1064⟩,⟨Z1781,Z5542,Z1781,Z1781⟩,⟨(R u49 Z2530 49),(R Z7263 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z188 u72 72),Z3675,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u95 Z1189 95),(R (R Z4860 u8 8) u72 72),(R u95 Z1189 95),(R u95 Z1189 95)⟩,⟨(R Z1967 u6 6),Z5782,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2734,(R Z7534 u94 94),Z2734,Z2734⟩⟩,⟨⟨(R u107 Z547 107),Z3878,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1362,Z4991,Z1362,Z1362⟩,⟨Z2195,Z6478,Z2195,Z2195⟩,⟨Z2916,Z7696,Z2916,Z2916⟩⟩,⟨⟨Z936,Z4376,Z936,Z936⟩,⟨(R u62 Z1528 62),Z5271,(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u109 Z2322 109),(R Z6854 u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3153 u126 126)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3501,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1097,(R (R Z4792 u8 8) u72 72),Z1097,Z1097⟩,⟨Z1849,(R (R Z5581 u56 56) u124 124),Z1849,Z1849⟩,⟨(R u49 Z2577 49),Z7419,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3718,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z4878 u8 8) u72 72),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2017,(R Z5854 u124 124),Z2017,Z2017⟩,⟨Z2807,Z7576,Z2807,Z2807⟩⟩,⟨⟨Z599,(R (R Z3996 u8 8) u72 72),Z599,Z599⟩,⟨(R u95 Z1403 95),Z5011,(R u95 Z1403 95),(R u95 Z1403 95)⟩,⟨(R u107 Z2227 107),(R Z6587 u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u62 (R u26 Z2965 26) 62),Z7758,(R u62 (R u26 Z2965 26) 62),(R u62 (R u26 Z2965 26) 62)⟩⟩,⟨⟨Z991,Z4552,Z991,Z991⟩,⟨(R u95 Z1610 95),(R Z5309 u56 56),(R u95 Z1610 95),(R u95 Z1610 95)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z7095,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,(R Z3235 u31 31)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3564,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u70 Z1133 70),(R (R (R Z4810 u8 8) u72 72) u124 124),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1875,Z5693,Z1875,Z1875⟩,⟨(R Z2650 u56 56),Z7448,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z341,Z3773,Z341,Z341⟩,⟨(R u26 Z1258 26),(R (R (R (R Z4898 u8 8) u56 56) u72 72) u124 124),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2051,Z6182,Z2051,Z2051⟩,⟨Z2835,Z7619,Z2835,Z2835⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4031 u8 8) u72 72),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u26 Z1426 26),(R Z5044 u124 124),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u43 Z2244 43),Z6712,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u107 Z3037 107),(R Z7786 u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z1007,Z4620,Z1007,Z1007⟩,⟨Z1636,Z5382,Z1636,Z1636⟩,⟨Z2482,(R Z7143 u94 94),Z2482,Z2482⟩,Z3274⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3616,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1172 u31 31),(R (R Z4841 u8 8) u72 72),(R Z1172 u31 31),(R Z1172 u31 31)⟩,⟨(R u45 Z1892 45),(R Z5739 u56 56),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2681,Z7482,Z2681,Z2681⟩⟩,⟨⟨Z459,Z3825,Z459,Z459⟩,⟨(R u26 Z1316 26),(R Z4948 u56 56),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R Z2099 u72 72),Z6350,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2878,(R Z7655 u94 94),Z2878,Z2878⟩⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),(R Z4109 u124 124),(R u16 (R (R Z801 u8 8) u14 14) 16),(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨(R Z1487 u31 31),Z5221,(R Z1487 u31 31),(R Z1487 u31 31)⟩,⟨(R u45 Z2299 45),(R Z6809 u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3074,Z7845,Z3074,Z3074⟩⟩,⟨⟨Z1029,(R (R Z4739 u8 8) u72 72),Z1029,Z1029⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5453,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2513 113),Z7227,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3463,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1070,(R (R Z4778 u8 8) u72 72),Z1070,Z1070⟩,⟨Z1807,Z5546,Z1807,Z1807⟩,⟨(R u113 Z2550 113),Z7292,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z193 u72 72),Z3683,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1193,(R (R (R Z4864 u8 8) u56 56) u72 72),Z1193,Z1193⟩,⟨(R u70 Z1979 70),Z5791,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2764,(R Z7538 u94 94),Z2764,Z2764⟩⟩,⟨⟨(R u107 Z556 107),Z3882,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1381 u31 31),Z4996,(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨Z2202,Z6528,Z2202,Z2202⟩,⟨(R u113 Z2937 113),Z7725,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z959,Z4484,Z959,Z959⟩,⟨(R u62 (R u26 Z1537 26) 62),Z5284,(R u62 (R u26 Z1537 26) 62),(R u62 (R u26 Z1537 26) 62)⟩,⟨(R u109 Z2326 109),Z6876,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u62 Z3173 62)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3519,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1104,(R (R (R Z4796 u8 8) u72 72) u124 124),Z1104,Z1104⟩,⟨Z1856,Z5658,Z1856,Z1856⟩,⟨(R u49 Z2590 49),Z7424,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3735,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1234,(R (R Z4883 u8 8) u72 72),Z1234,Z1234⟩,⟨Z2026,(R Z5861 u124 124),Z2026,Z2026⟩,⟨(R Z2811 u56 56),Z7586,(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨Z611,(R (R Z4007 u8 8) u72 72),Z611,Z611⟩,⟨(R u26 Z1414 26),(R Z5018 u124 124),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u107 Z2232 107),(R Z6596 u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z2996 u90 90) u124 124),Z7765,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨Z995,Z4562,Z995,Z995⟩,⟨(R u95 Z1614 95),(R Z5336 u56 56),(R u95 Z1614 95),(R u95 Z1614 95)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7114,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u95 Z3244 95)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3572,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1143 u94 94),(R (R Z4816 u8 8) u72 72),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1879,(R Z5699 u124 124),Z1879,Z1879⟩,⟨(R Z2654 u56 56),(R Z7454 u94 94),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z345,Z3795,Z345,Z345⟩,⟨(R Z1302 u90 90),Z4925,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2076,Z6230,Z2076,Z2076⟩,⟨Z2839,Z7628,Z2839,Z2839⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R (R (R Z4036 u8 8) u56 56) u72 72),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1431,(R (R Z5051 u56 56) u124 124),Z1431,Z1431⟩,⟨(R u43 Z2248 43),(R Z6755 u94 94),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u107 Z3045 107),(R Z7790 u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z1017,Z4676,Z1017,Z1017⟩,⟨Z1643,Z5403,Z1643,Z1643⟩,⟨(R Z2486 u80 80),Z7167,(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3283⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3633,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1177,(R (R (R Z4846 u8 8) u72 72) u124 124),Z1177,Z1177⟩,⟨(R u109 Z1924 109),Z5746,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2694 49),Z7488,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u78 Z486 78),Z3858,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u26 Z1320 26),Z4957,(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u45 (R u43 Z2113 43) 45),Z6404,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2882,(R Z7659 u94 94),Z2882,Z2882⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4120,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u95 Z1503 95),Z5249,(R u95 Z1503 95),(R u95 Z1503 95)⟩,⟨(R u45 Z2308 45),Z6827,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3078⟩,⟨⟨Z1033,(R (R Z4743 u8 8) u72 72),Z1033,Z1033⟩,⟨Z1754,Z5463,Z1754,Z1754⟩,⟨(R u113 Z2517 113),Z7238,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3473,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1083,(R (R Z4783 u8 8) u72 72),Z1083,Z1083⟩,⟨(R u107 Z1827 107),Z5561,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2554 113),Z7407,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3696,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1203,(R (R Z4869 u8 8) u72 72),Z1203,Z1203⟩,⟨(R u70 Z1985 70),(R Z5808 u124 124),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R Z2781 u126 126),Z7566,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z565,Z3886,Z565,Z565⟩,⟨(R u95 Z1387 95),Z5001,(R u95 Z1387 95),(R u95 Z1387 95)⟩,⟨(R u43 Z2211 43),Z6562,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u62 Z2952 62),(R Z7734 u94 94),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z968,(R Z4502 u124 124),Z968,Z968⟩,⟨(R u95 Z1602 95),Z5298,(R u95 Z1602 95),(R u95 Z1602 95)⟩,⟨(R u45 Z2330 45),Z6883,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u62 Z3181 62)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3528,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1113,(R (R Z4802 u8 8) u72 72),Z1113,Z1113⟩,⟨Z1863,(R Z5669 u124 124),Z1863,Z1863⟩,⟨(R u113 Z2604 113),Z7430,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z300,Z3758,Z300,Z300⟩,⟨Z1242,(R (R Z4888 u8 8) u72 72),Z1242,Z1242⟩,⟨Z2038,(R (R Z5870 u56 56) u124 124),Z2038,Z2038⟩,⟨Z2816,Z7596,Z2816,Z2816⟩⟩,⟨⟨Z615,(R (R Z4012 u8 8) u72 72),Z615,Z615⟩,⟨Z1418,(R Z5026 u124 124),Z1418,Z1418⟩,⟨(R u107 Z2236 107),(R Z6600 u94 94),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u43 Z3002 43),(R Z7778 u94 94),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z999,Z4572,Z999,Z999⟩,⟨(R u95 Z1618 95),(R Z5360 u124 124),(R u95 Z1618 95),(R u95 Z1618 95)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7128 u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R u95 Z3255 95)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3579,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1152,(R (R Z4820 u8 8) u72 72),Z1152,Z1152⟩,⟨Z1883,Z5708,Z1883,Z1883⟩,⟨Z2667,(R Z7458 u94 94),Z2667,Z2667⟩⟩,⟨⟨(R Z349 u72 72),Z3811,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u26 Z1308 26),Z4931,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2081,Z6304,Z2081,Z2081⟩,⟨Z2870,(R Z7634 u94 94),Z2870,Z2870⟩⟩,⟨⟨(R u95 Z764 95),(R (R Z4046 u8 8) u72 72),(R u95 Z764 95),(R u95 Z764 95)⟩,⟨Z1447,Z5197,Z1447,Z1447⟩,⟨(R u107 Z2269 107),Z6789,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3059,(R Z7794 u94 94),Z3059,Z3059⟩⟩,⟨⟨Z1021,(R Z4698 u124 124),Z1021,Z1021⟩,⟨(R u95 Z1658 95),Z5422,(R u95 Z1658 95),(R u95 Z1658 95)⟩,⟨(R u49 Z2505 49),(R Z7193 u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3310⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3642,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1181,(R (R Z4851 u8 8) u72 72),Z1181,Z1181⟩,⟨Z1939,(R Z5758 u124 124),Z1939,Z1939⟩,⟨(R u113 Z2713 113),(R Z7503 u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z500,Z3863,Z500,Z500⟩,⟨(R u26 Z1324 26),(R Z4962 u56 56),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6416 u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2886,Z7682,Z2886,Z2886⟩⟩,⟨⟨(R u26 Z894 26),Z4234,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1509,Z5257,Z1509,Z1509⟩,⟨(R u45 Z2312 45),Z6844,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u62 (R u45 Z3115 45) 62)⟩,⟨⟨Z1037,(R (R (R Z4747 u8 8) u56 56) u72 72),Z1037,Z1037⟩,⟨Z1769,(R Z5500 u124 124),Z1769,Z1769⟩,⟨Z2522,Z7247,Z2522,Z2522⟩,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3388,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1042,(R (R Z4770 u8 8) u72 72),Z1042,Z1042⟩,⟨Z1778,(R Z5529 u124 124),Z1778,Z1778⟩,⟨(R u49 Z2527 49),(R Z7259 u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z182,Z3668,Z182,Z182⟩,⟨Z1186,(R (R (R Z4856 u8 8) u72 72) u124 124),Z1186,Z1186⟩,⟨Z1960,(R Z5776 u124 124),Z1960,Z1960⟩,⟨(R u113 Z2725 113),Z7530,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u43 Z531 43),Z3874,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u26 Z1330 26),(R Z4975 u56 56),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2177,Z6442,Z2177,Z2177⟩,⟨Z2891,Z7692,Z2891,Z2891⟩⟩,⟨⟨Z932,Z4294,Z932,Z932⟩,⟨(R u62 Z1523 62),(R Z5264 u56 56),(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u109 Z2319 109),(R Z6851 u94 94),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u109 Z3147 109)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3496,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1094,(R (R Z4789 u8 8) u72 72),Z1094,Z1094⟩,⟨Z1841,(R Z5577 u56 56),Z1841,Z1841⟩,⟨Z2574,(R Z7414 u94 94),Z2574,Z2574⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3713,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z4875 u8 8) u72 72),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z1996,Z5831,Z1996,Z1996⟩,⟨(R Z2786 u126 126),Z7573,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z589,(R (R Z3983 u8 8) u72 72),Z589,Z589⟩,⟨Z1395,Z5007,Z1395,Z1395⟩,⟨(R u43 Z2224 43),(R Z6584 u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2960,(R Z7739 u94 94),Z2960,Z2960⟩⟩,⟨⟨Z988,Z4534,Z988,Z988⟩,⟨(R u95 Z1607 95),(R Z5304 u124 124),(R u95 Z1607 95),(R u95 Z1607 95)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z7080,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3216⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3548,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u70 Z1127 70),(R (R Z4807 u8 8) u72 72),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1870,(R Z5684 u124 124),Z1870,Z1870⟩,⟨Z2626,Z7442,Z2626,Z2626⟩⟩,⟨⟨(R Z323 u8 8),Z3765,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1252 u72 72),(R (R (R Z4894 u8 8) u56 56) u72 72),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2048,Z6118,Z2048,Z2048⟩,⟨Z2823,(R Z7602 u94 94),Z2823,Z2823⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4028 u8 8) u72 72),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1423,(R Z5039 u124 124),Z1423,Z1423⟩,⟨(R u107 Z2241 107),Z6700,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u43 Z3015 43),(R Z7783 u94 94),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z1004,Z4592,Z1004,Z1004⟩,⟨(R u95 Z1623 95),Z5377,(R u95 Z1623 95),(R u95 Z1623 95)⟩,⟨(R u16 Z2455 16),(R Z7140 u94 94),(R u16 Z2455 16),(R u16 Z2455 16)⟩,(R u62 Z3268 62)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3596,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1161,(R (R Z4838 u8 8) u72 72),Z1161,Z1161⟩,⟨Z1888,Z5727,Z1888,Z1888⟩,⟨(R Z2678 u124 124),Z7479,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u65 Z434 65),Z3820,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1313 26),Z4942,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2092,Z6336,Z2092,Z2092⟩,⟨Z2875,Z7651,Z2875,Z2875⟩⟩,⟨⟨(R u16 Z787 16),Z4065,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R Z1464 u124 124),Z5210,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u107 Z2277 107),Z6802,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3070,Z7832,Z3070,Z3070⟩⟩,⟨⟨Z1026,(R (R Z4735 u8 8) u72 72),Z1026,Z1026⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5449,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2510 113),Z7217,(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R (R Z3316 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3437,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1065,(R (R Z4775 u8 8) u72 72),Z1065,Z1065⟩,⟨Z1782,Z5543,Z1782,Z1782⟩,⟨(R u49 Z2531 49),(R Z7264 u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z189 u72 72),Z3677,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1190,(R (R Z4861 u8 8) u72 72),Z1190,Z1190⟩,⟨Z1970,(R (R Z5783 u56 56) u124 124),Z1970,Z1970⟩,⟨(R u62 Z2754 62),(R Z7535 u94 94),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u107 Z548 107),Z3879,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1368,Z4993,Z1368,Z1368⟩,⟨Z2197,Z6480,Z2197,Z2197⟩,⟨(R u113 Z2921 113),(R Z7701 u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z941,Z4384,Z941,Z941⟩,⟨(R u26 Z1530 26),(R Z5273 u56 56),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u109 Z2323 109),(R Z6855 u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u62 Z3163 62)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3505,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1099,(R (R Z4793 u8 8) u72 72),Z1099,Z1099⟩,⟨Z1850,(R Z5583 u56 56),Z1850,Z1850⟩,⟨(R u49 Z2578 49),Z7420,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3719,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1228,(R (R (R Z4879 u8 8) u56 56) u72 72),Z1228,Z1228⟩,⟨Z2018,Z5856,Z2018,Z2018⟩,⟨(R Z2808 u56 56),Z7577,(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨Z605,(R (R Z4003 u8 8) u72 72),Z605,Z605⟩,⟨(R u95 Z1404 95),Z5012,(R u95 Z1404 95),(R u95 Z1404 95)⟩,⟨(R u107 Z2228 107),(R Z6588 u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R Z2993 u124 124) u126 126),Z7759,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z992,Z4554,Z992,Z992⟩,⟨(R u95 Z1611 95),Z5330,(R u95 Z1611 95),(R u95 Z1611 95)⟩,⟨(R u109 Z2360 109),(R Z7098 u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R Z3236 u31 31)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3566,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1134,(R (R Z4812 u8 8) u72 72),Z1134,Z1134⟩,⟨Z1876,(R Z5694 u56 56),Z1876,Z1876⟩,⟨(R Z2651 u56 56),Z7449,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z342,Z3774,Z342,Z342⟩,⟨Z1267,(R (R (R Z4900 u8 8) u56 56) u72 72),Z1267,Z1267⟩,⟨Z2054,(R Z6198 u94 94),Z2054,Z2054⟩,⟨Z2836,Z7623,Z2836,Z2836⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4032 u8 8) u72 72),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u26 Z1428 26),Z5046,(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u43 Z2245 43),Z6738,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u107 Z3041 107),(R Z7787 u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z1008,(R Z4636 u56 56),Z1008,Z1008⟩,⟨(R u16 Z1637 16),(R Z5387 u124 124),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R Z2483 u80 80),(R Z7144 u94 94),(R Z2483 u80 80),(R Z2483 u80 80)⟩,(R u62 Z3276 62)⟩⟩,⟨⟨⟨Z139,Z3619,Z139,Z139⟩,⟨(R Z1173 u31 31),(R (R Z4843 u8 8) u72 72),(R Z1173 u31 31),(R Z1173 u31 31)⟩,⟨(R u45 Z1899 45),Z5742,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u49 Z2682 49),Z7483,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u26 Z469 26),Z3830,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R u26 Z1317 26),(R Z4949 u124 124),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R Z2100 u72 72),(R Z6366 u94 94),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2879,(R Z7656 u94 94),Z2879,Z2879⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4110 u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1488 u31 31),Z5226,(R Z1488 u31 31),(R Z1488 u31 31)⟩,⟨(R u45 Z2300 45),Z6814,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3075,Z7848,Z3075,Z3075⟩⟩,⟨⟨Z1030,(R (R Z4740 u8 8) u72 72),Z1030,Z1030⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5459,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2514 113),Z7228,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3465,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1076,(R (R Z4779 u8 8) u72 72),Z1076,Z1076⟩,⟨(R u107 Z1815 107),(R Z5547 u56 56),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2551 113),Z7398,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z194,Z3684,Z194,Z194⟩,⟨(R u95 Z1194 95),(R (R (R Z4865 u8 8) u72 72) u124 124),(R u95 Z1194 95),(R u95 Z1194 95)⟩,⟨Z1980,(R Z5792 u56 56),Z1980,Z1980⟩,⟨Z2772,Z7558,Z2772,Z2772⟩⟩,⟨⟨(R u107 Z557 107),Z3883,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1382 u31 31),Z4997,(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨Z2203,(R Z6533 u94 94),Z2203,Z2203⟩,⟨Z2942,Z7726,Z2942,Z2942⟩⟩,⟨⟨Z960,Z4492,Z960,Z960⟩,⟨(R u95 Z1599 95),Z5287,(R u95 Z1599 95),(R u95 Z1599 95)⟩,⟨(R u109 Z2327 109),Z6877,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u62 Z3176 62)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3521,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1106,(R (R Z4798 u8 8) u72 72),Z1106,Z1106⟩,⟨Z1858,(R Z5659 u56 56),Z1858,Z1858⟩,⟨(R u49 Z2591 49),(R Z7425 u94 94),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3737,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1236,(R (R Z4884 u8 8) u72 72),Z1236,Z1236⟩,⟨Z2029,(R (R Z5863 u56 56) u124 124),Z2029,Z2029⟩,⟨(R Z2812 u56 56),(R Z7588 u94 94),(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4008 u8 8) u72 72),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u26 Z1415 26),Z5021,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u107 Z2233 107),(R Z6597 u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z2997 u90 90) u126 126),Z7768,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z996,Z4564,Z996,Z996⟩,⟨(R u95 Z1615 95),(R Z5337 u124 124),(R u95 Z1615 95),(R u95 Z1615 95)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7119 u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u95 Z3246 95)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3574,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1148,(R (R Z4817 u8 8) u72 72),Z1148,Z1148⟩,⟨Z1880,Z5701,Z1880,Z1880⟩,⟨Z2660,(R Z7455 u94 94),Z2660,Z2660⟩⟩,⟨⟨Z346,Z3799,Z346,Z346⟩,⟨(R Z1304 u90 90),Z4926,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2077,Z6298,Z2077,Z2077⟩,⟨Z2867,Z7629,Z2867,Z2867⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R Z4038 u8 8) u72 72) u124 124),(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1432,(R Z5053 u56 56),Z1432,Z1432⟩,⟨(R u43 Z2249 43),Z6780,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z3047 u124 124),(R Z7791 u94 94),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z1018,(R Z4680 u56 56),Z1018,Z1018⟩,⟨(R u16 Z1645 16),(R Z5409 u124 124),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R u49 Z2490 49),Z7172,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3298⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3635,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1178,(R (R Z4848 u8 8) u72 72),Z1178,Z1178⟩,⟨(R u109 Z1925 109),(R Z5749 u56 56),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2700 49),Z7489,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u78 Z492 78),Z3859,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u26 Z1321 26),Z4959,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6406,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2883,Z7671,Z2883,Z2883⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4196,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u95 Z1505 95),Z5251,(R u95 Z1505 95),(R u95 Z1505 95)⟩,⟨(R u45 Z2309 45),Z6828,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3105⟩,⟨⟨Z1034,(R (R Z4744 u8 8) u72 72),Z1034,Z1034⟩,⟨Z1755,(R Z5495 u56 56),Z1755,Z1755⟩,⟨(R u113 Z2518 113),(R Z7239 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3488,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1089,(R (R Z4784 u8 8) u72 72),Z1089,Z1089⟩,⟨(R u107 Z1828 107),Z5572,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2555 113),Z7408,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3707,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1206,(R (R Z4870 u8 8) u72 72),Z1206,Z1206⟩,⟨(R u70 Z1987 70),(R Z5813 u56 56),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨(R Z2782 u126 126),Z7567,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z3974 u8 8) u72 72),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1388,Z5003,Z1388,Z1388⟩,⟨(R u43 Z2212 43),(R Z6574 u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u62 (R u26 Z2953 26) 62),(R Z7735 u94 94),(R u62 (R u26 Z2953 26) 62),(R u62 (R u26 Z2953 26) 62)⟩⟩,⟨⟨Z983,Z4512,Z983,Z983⟩,⟨(R u95 Z1603 95),(R Z5299 u56 56),(R u95 Z1603 95),(R u95 Z1603 95)⟩,⟨(R u45 Z2331 45),(R Z7044 u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u62 Z3182 62)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3536,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1119 u6 6),(R (R Z4803 u8 8) u72 72),(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z1864,Z5671,Z1864,Z1864⟩,⟨(R u113 Z2605 113),Z7432,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z315,Z3759,Z315,Z315⟩,⟨Z1245,(R (R Z4889 u8 8) u72 72),Z1245,Z1245⟩,⟨Z2043,Z5978,Z2043,Z2043⟩,⟨Z2818,(R Z7598 u94 94),Z2818,Z2818⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4016 u8 8) u72 72),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1419,Z5031,Z1419,Z1419⟩,⟨(R u107 Z2237 107),Z6638,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u43 Z3005 43),(R Z7779 u94 94),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z1000,(R Z4576 u56 56),Z1000,Z1000⟩,⟨(R u95 Z1619 95),Z5363,(R u95 Z1619 95),(R u95 Z1619 95)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7130,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3258⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3589,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1154,(R (R Z4821 u8 8) u72 72),Z1154,Z1154⟩,⟨Z1884,Z5711,Z1884,Z1884⟩,⟨Z2673,(R Z7459 u94 94),Z2673,Z2673⟩⟩,⟨⟨(R Z350 u72 72),Z3813,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u26 Z1309 26),Z4932,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2083,Z6308,Z2083,Z2083⟩,⟨Z2871,Z7641,Z2871,Z2871⟩⟩,⟨⟨(R u95 Z767 95),(R (R Z4047 u8 8) u72 72),(R u95 Z767 95),(R u95 Z767 95)⟩,⟨Z1456,Z5199,Z1456,Z1456⟩,⟨(R u107 Z2270 107),Z6790,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3061,(R Z7795 u94 94),Z3061,Z3061⟩⟩,⟨⟨Z1022,(R Z4700 u124 124),Z1022,Z1022⟩,⟨(R u95 Z1660 95),Z5423,(R u95 Z1660 95),(R u95 Z1660 95)⟩,⟨(R u113 Z2506 113),Z7200,(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨⟨Z175,Z3652,Z175,Z175⟩,⟨(R u95 Z1182 95),(R (R Z4852 u8 8) u72 72),(R u95 Z1182 95),(R u95 Z1182 95)⟩,⟨Z1943,Z5760,Z1943,Z1943⟩,⟨(R u113 Z2714 113),Z7508,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u78 Z503 78),Z3864,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u26 Z1325 26),(R Z4963 u124 124),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2155,Z6422,Z2155,Z2155⟩,⟨Z2887,Z7683,Z2887,Z2887⟩⟩,⟨⟨Z906,Z4236,Z906,Z906⟩,⟨Z1510,Z5259,Z1510,Z1510⟩,⟨(R u109 Z2314 109),Z6845,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u45 Z3117 45)⟩,⟨⟨Z1038,(R (R (R Z4748 u8 8) u72 72) u124 124),Z1038,Z1038⟩,⟨Z1771,Z5502,Z1771,Z1771⟩,⟨(R u49 Z2523 49),(R Z7248 u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3359⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36999 ok36999)
