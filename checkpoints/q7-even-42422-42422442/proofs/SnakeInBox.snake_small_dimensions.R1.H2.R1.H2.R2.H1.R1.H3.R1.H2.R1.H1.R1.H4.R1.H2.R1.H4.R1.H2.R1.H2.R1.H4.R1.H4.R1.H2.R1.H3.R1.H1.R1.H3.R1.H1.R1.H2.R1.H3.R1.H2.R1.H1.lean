import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s28111 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309929) (lf 57349) (lf 57349)) (node (lf 837756402512576650) (lf 6862945487022662680606) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1630279) (lf 122605076807694) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 882808890587643918) (lf 16040911047) (lf 16040911047))) (node (node (lf 13745036271621) (lf 116561320181844) (lf 13745036271621) (lf 13745036271621)) (node (lf 10847144904496058220550) (lf 131953476337716) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8707854109071898083468) (lf 122606686961702) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507192107217) (lf 114361827065936) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 918813498284261508) (lf 139654084190334) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1369129474381381648) (lf 116561655005256) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 120960574963860) (lf 130856850522222) (lf 120960574963860) (lf 120960574963860)) (node (lf 3162371) (lf 104466221613104) (lf 3162371) (lf 3162371))) (node (node (lf 12013723795) (lf 112160387203096) (lf 12013723795) (lf 12013723795)) (node (lf 9224227823600260169882) (lf 9372081009808703979598) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16980353229) (lf 747672312719130632) (lf 16980353229) (lf 16980353229)) (lf 3326251))) (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (node (lf 105014166282391) (lf 138549069316126) (lf 105014166282391) (lf 105014166282391)) (node (lf 99135164195684672269221896) (lf 116008409694228) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040960235) (lf 846766899831537684) (lf 16040960235) (lf 16040960235))) (node (node (lf 92918464454789) (lf 13087801408) (lf 92918464454789) (lf 92918464454789)) (node (lf 11342766245) (lf 131955086950476) (lf 11342766245) (lf 11342766245)) (node (lf 1712209) (lf 122606955397162) (lf 1712209) (lf 1712209)) (node (lf 13724904574675183108148) (lf 129753110446188) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 9731956871) (lf 92368640737296) (lf 9731956871) (lf 9731956871)) (node (lf 133603213598867) (lf 16107864148) (lf 133603213598867) (lf 133603213598867)) (node (lf 1827015) (lf 1071972723750453328) (lf 1827015) (lf 1827015)) (node (lf 3326217) (lf 103366039339058) (lf 3326217) (lf 3326217))) (node (node (lf 117108257235091) (lf 1144046256949018648) (lf 117108257235091) (lf 117108257235091)) (node (lf 69823350956063) (lf 950357387037261832) (lf 69823350956063) (lf 69823350956063)) (node (lf 1585320401457315920) (lf 1071960074534895624) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3408193))) (node (node (node (lf 4630683653) (lf 878300893584719896) (lf 4630683653) (lf 4630683653)) (node (lf 1008911880453079184) (lf 11544100904) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15772262603) (lf 116011228725310) (lf 15772262603) (lf 15772262603)) (node (lf 132507057823949) (lf 90170691747876) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 2885787659) (lf 1966243) (lf 2885787659) (lf 2885787659)) (node (lf 8633913990596238000266) (lf 7379562419573154644020) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 132505178595529) (lf 12617146416) (lf 132505178595529) (lf 132505178595529)) (node (lf 16846250171) (lf 936852087592583204) (lf 16846250171) (lf 16846250171))) (node (node (lf 44531361898509) (lf 112159850332176) (lf 44531361898509) (lf 44531361898509)) (node (lf 99517816152213) (lf 7527172407557188288576) (lf 99517816152213) (lf 99517816152213)) (node (lf 104576584825608356753915930) (lf 630578721601978376) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3408153) (lf 129754989428840) (lf 3408153) (lf 3408153))) (node (node (lf 10671562903) (lf 1008898681950502940) (lf 10671562903) (lf 10671562903)) (node (lf 12953575613) (lf 1004380791624548364) (lf 12953575613) (lf 12953575613)) (node (lf 1876131) (lf 747685508469276684) (lf 1876131) (lf 1876131)) (lf 3391821))) (node (node (node (lf 4764803079) (lf 116561319460892) (lf 4764803079) (lf 4764803079)) (node (lf 10773348927598900822020) (lf 1080969474959999016) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 100344237589254090412032012) (lf 122606552743972) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1648378493627318350) (lf 93469226631210) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 15944059559941) (lf 1135012667535654947) (lf 15944059559941) (lf 15944059559941)) (node (lf 12819194023) (lf 109963645616186) (lf 12819194023) (lf 12819194023)) (node (lf 8855446076609906933904) (lf 1062965522482430002) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 17114718399) (lf 103365233934374) (lf 17114718399) (lf 17114718399))) (node (node (lf 114909770817679) (lf 1135039057157390352) (lf 114909770817679) (lf 114909770817679)) (node (lf 34638576115755) (lf 9298167925027583557696) (lf 34638576115755) (lf 34638576115755)) (node (lf 1810525) (lf 103364831543304) (lf 1810525) (lf 1810525)) (lf 3178789)) (node (node (lf 10805780629) (lf 17046683676) (lf 10805780629) (lf 10805780629)) (node (lf 97926681079912863791333380) (lf 122606285078542) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852630117) (lf 76972793659404) (lf 7852630117) (lf 7852630117)) (lf 3318163)))) (node (node (node (node (lf 548871) (lf 3244397) (lf 548871) (lf 548871)) (node (lf 1279072873654468620) (lf 11544018974) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 15503794375) (lf 116008007139342) (lf 15503794375) (lf 15503794375)) (node (lf 1621353597059760168) (lf 103363623419918) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 40134926082057) (lf 12080930868) (lf 40134926082057) (lf 40134926082057)) (node (lf 1035920284480454790) (lf 13423181896) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 100948774286038799349235726) (lf 950363986120392742) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1990771) (lf 12617777268) (lf 1990771) (lf 1990771))) (node (node (lf 918828891648401540) (lf 711647907975233552) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1369129474381381648) (lf 113263388508236) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 974937) (lf 116011228266558) (lf 974937) (lf 974937)) (node (lf 3227907) (lf 129754989428784) (lf 3227907) (lf 3227907))) (node (node (lf 15944596496403) (lf 16107372568) (lf 15944596496403) (lf 15944596496403)) (node (lf 139100906021045) (lf 9372081019704308629600) (lf 139100906021045) (lf 139100906021045)) (node (lf 778319) (lf 855758700152225800) (lf 778319) (lf 778319)) (lf 3309873))) (node (node (node (lf 1335443) (lf 3506557) (lf 1335443) (lf 1335443)) (node (lf 8191210140627843104910) (lf 7379562407478526738462) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 114912455614601) (lf 116009483894820) (lf 114912455614601) (lf 114912455614601)) (node (lf 16846282987) (lf 7674647256766074994708) (lf 16846282987) (lf 16846282987))) (node (node (lf 92919001391241) (lf 13691805772) (lf 92919001391241) (lf 92919001391241)) (node (lf 92919873962120) (lf 139654084264062) (lf 92919873962120) (lf 92919873962120)) (node (lf 53331750412361) (lf 1004407181917274154) (lf 53331750412361) (lf 53331750412361)) (node (lf 2056315) (lf 846768000416923684) (lf 2056315) (lf 2056315))) (node (node (lf 13892722831) (lf 7600815242275805528080) (lf 13892722831) (lf 13892722831)) (node (lf 8929061900174174208146) (lf 138553498501216) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 6510288981) (lf 14160920680) (lf 6510288981) (lf 6510288981)) (node (lf 3293453) (lf 104466221957182) (lf 3293453) (lf 3293453))) (node (node (lf 117110136283269) (lf 864777994168942620) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953575583) (lf 122608164077576) (lf 12953575583) (lf 12953575583)) (node (lf 843877) (lf 8781505937789120135176) (lf 843877) (lf 843877)) (lf 3522881))) (node (node (node (lf 11074084997) (lf 13087473688) (lf 11074084997) (lf 11074084997)) (node (lf 319523) (lf 113260972589096) (lf 319523) (lf 319523)) (node (lf 8634004080183119200394) (lf 14161281128) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132507057627309) (lf 765703206855852070) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 5033517067) (lf 16912769148) (lf 5033517067) (lf 5033517067)) (node (lf 103915460059277) (lf 8265006135112823734324) (lf 103915460059277) (lf 103915460059277)) (node (lf 123709085556937) (lf 122608297689136) (lf 123709085556937) (lf 123709085556937)) (node (lf 1711436586065690716) (lf 7674701308757696561188) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 26939175837705) (lf 16107307024) (lf 26939175837705) (lf 26939175837705)) (node (lf 103915996881045) (lf 8265060184905422045248) (lf 103915996881045) (lf 103915996881045)) (node (lf 2056413) (lf 846754804398145544) (lf 2056413) (lf 2056413)) (node (lf 3522841) (lf 882809987549134910) (lf 3522841) (lf 3522841))) (node (node (lf 711652314142883974) (lf 1409052) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1581245) (lf 1004393985764278284) (lf 1581245) (lf 1581245)) (node (lf 1892515) (lf 882793497290637324) (lf 1892515) (lf 1892515)) (lf 3457359))) (node (node (node (lf 11208302727) (lf 139651063988252) (lf 11208302727) (lf 11208302727)) (node (lf 125905424130181) (lf 7600959370658021179432) (lf 125905424130181) (lf 125905424130181)) (node (lf 112713566560397) (lf 950363985986175012) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192058063) (lf 104464342564912) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 9887797105876965343236) (lf 1144021520621748288) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16040583339) (lf 123157785346106) (lf 16040583339) (lf 16040583339)) (node (lf 1745107) (lf 116011228954686) (lf 1745107) (lf 1745107)) (node (lf 2089201) (lf 882796793409601574) (lf 2089201) (lf 2089201))) (node (node (lf 114909770817673) (lf 1008889885857382424) (lf 114909770817673) (lf 114909770817673)) (node (lf 11585104749883086422042) (lf 8265069196502723313736) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6510321693) (lf 1062937482117349384) (lf 6510321693) (lf 6510321693)) (lf 3309861)) (node (node (lf 1269787) (lf 1008911876090232860) (lf 1269787) (lf 1269787)) (node (lf 125907840344261) (lf 1004393985898496014) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564517) (lf 1062952875548573708) (lf 7852564517) (lf 7852564517)) (lf 3473761)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10551960965571011592206) (lf 102265185058846) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 15503777927) (lf 950350790772703252) (lf 15503777927) (lf 15503777927)) (node (lf 1621353596925313064) (lf 765699907515662356) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 79791760605869320014209030) (lf 954870335466537012) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57727112241189) (lf 15033794656) (lf 57727112241189) (lf 57727112241189)) (node (lf 131405666967695) (lf 1004417077253636134) (lf 131405666967695) (lf 131405666967695)) (node (lf 137455262646450) (lf 936856485370658884) (lf 137455262646450) (lf 137455262646450))) (node (node (lf 43432789794827) (lf 918813493921284112) (lf 43432789794827) (lf 43432789794827)) (node (lf 63225878454323) (lf 138552156323916) (lf 63225878454323) (lf 63225878454323)) (node (lf 679959) (lf 1071972722542493758) (lf 679959) (lf 679959)) (node (lf 3318163) (lf 104460584468528) (lf 3318163) (lf 3318163))) (node (node (lf 46731190542357) (lf 7527136356769936703512) (lf 46731190542357) (lf 46731190542357)) (node (lf 139100905971885) (lf 116009215262728) (lf 139100905971885) (lf 139100905971885)) (node (lf 1827023) (lf 1062924286098276360) (lf 1827023) (lf 1827023)) (lf 3227955))) (node (node (node (lf 872488965) (lf 3408255) (lf 872488965) (lf 872488965)) (node (lf 106113677910169) (lf 8265006123018195828766) (lf 106113677910169) (lf 106113677910169)) (node (lf 110514207752328) (lf 116009886548010) (lf 110514207752328) (lf 110514207752328)) (node (lf 9224444023324234301610) (lf 7674701299961603538964) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 6198790635083801870468) (lf 14228414548) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1342130965958639626) (lf 113261777895476) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 44535388905489) (lf 116009886089258) (lf 44535388905489) (lf 44535388905489)) (node (lf 8523833403) (lf 103365099257892) (lf 8523833403) (lf 8523833403))) (node (node (lf 10671480967) (lf 98965710602256) (lf 10671480967) (lf 10671480967)) (node (lf 64324987412517) (lf 139654889193596) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510288921) (lf 5239505895649074839560) (lf 6510288921) (lf 6510288921)) (node (lf 3293455) (lf 936856487249707076) (lf 3293455) (lf 3293455))) (node (node (lf 7822230218758660702340) (lf 1134993975837704220) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 17114325151) (lf 950373879711924232) (lf 17114325151) (lf 17114325151)) (node (lf 876647) (lf 8781587002582412951560) (lf 876647) (lf 876647)) (lf 3227973))) (node (node (node (lf 13221601413) (lf 13087637532) (lf 13221601413) (lf 13221601413)) (node (lf 1368227) (lf 138549740404776) (lf 1368227) (lf 1368227)) (node (lf 59928551710789) (lf 130856044986478) (lf 59928551710789) (lf 59928551710789)) (node (lf 9298240007368016167116) (lf 882796797167697958) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 13624254603) (lf 918841538850160698) (lf 13624254603) (lf 13624254603)) (node (lf 130304812884133) (lf 7822320306140008218676) (lf 130304812884133) (lf 130304812884133)) (node (lf 123709085556881) (lf 14966128688) (lf 123709085556881) (lf 123709085556881)) (node (lf 1139548160517701820) (lf 846770199574429734) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10035389073414974177288) (lf 7527136352371890192400) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 12148088985) (lf 7822347334334842257472) (lf 12148088985) (lf 12148088985)) (node (lf 1826971) (lf 720657313366704136) (lf 1826971) (lf 1826971)) (node (lf 3473693) (lf 1071961172301643838) (lf 3473693) (lf 3473693))) (node (node (lf 1261056275853262868) (lf 12885426204) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1614019) (lf 122608164110348) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 6567779557548658819084) (lf 1990851) (lf 1990851)) (lf 3473749))) (node (node (node (lf 13355835527) (lf 13087522846) (lf 13355835527) (lf 13355835527)) (node (lf 8412526040113757855906) (lf 8265060171711282511912) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 130306155323533) (lf 1004417077119418404) (lf 130306155323533) (lf 130306155323533)) (node (lf 140203773485263) (lf 10738368560) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 95117487743115) (lf 927853686511222860) (lf 95117487743115) (lf 95117487743115)) (node (lf 16040386703) (lf 109964048269376) (lf 16040386703) (lf 16040386703)) (node (lf 1744981) (lf 114361826435152) (lf 1744981) (lf 1744981)) (node (lf 2072801) (lf 103365501911082) (lf 2072801) (lf 2072801))) (node (node (lf 936836693155233928) (lf 131952939302936) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 103916399648939) (lf 9372081006510169096264) (lf 103916399648939) (lf 103916399648939)) (node (lf 8389369933) (lf 846766899026231304) (lf 8389369933) (lf 8389369933)) (lf 3227943)) (node (node (lf 3959660571) (lf 1008918473160097820) (lf 3959660571) (lf 3959660571)) (node (lf 125907571875973) (lf 1004400582968360974) (lf 125907571875973) (lf 125907571875973)) (node (lf 15369543845) (lf 87970460073998) (lf 15369543845) (lf 15369543845)) (lf 3162467)))) (node (node (node (node (lf 1335429) (lf 3277173) (lf 1335429) (lf 1335429)) (node (lf 88521357615255) (lf 113260301500446) (lf 88521357615255) (lf 88521357615255)) (node (lf 44535120437257) (lf 122608164175892) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315742763) (lf 936836693356052500) (lf 7315742763) (lf 7315742763))) (node (node (lf 110510650499207) (lf 13087752250) (lf 110510650499207) (lf 110510650499207)) (node (lf 26940786647049) (lf 131953878990906) (lf 26940786647049) (lf 26940786647049)) (node (lf 8191291231262545068174) (lf 1062972118746890278) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727329300565) (lf 1071971071261786192) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 87420906365067) (lf 86871082516496) (lf 87420906365067) (lf 87420906365067)) (node (lf 92487031319405306755432466) (lf 16107814990) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 974871) (lf 122608700686404) (lf 974871) (lf 974871)) (node (lf 3178761) (lf 114356189265968) (lf 3178761) (lf 3178761))) (node (node (lf 83418980840614172431630340) (lf 9298086838244058185752) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1135012671898681516) (lf 950350789967396872) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 12986944728738600517712) (lf 882808890184990728) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3359035))) (node (node (node (lf 1409392645) (lf 13087408144) (lf 1409392645) (lf 1409392645)) (node (lf 123708011454609) (lf 1080976071358775326) (lf 123708011454609) (lf 123708011454609)) (node (lf 5302231115) (lf 122607493185586) (lf 5302231115) (lf 5302231115)) (node (lf 1639370194860933196) (lf 90170691289124) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 7379454317793767399558) (lf 15033720928) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 15772000427) (lf 138550545711156) (lf 15772000427) (lf 15772000427)) (node (lf 123709085573325) (lf 1071972721200316458) (lf 123709085573325) (lf 123709085573325)) (node (lf 17114816755) (lf 7231925407792333471780) (lf 17114816755) (lf 17114816755))) (node (node (lf 7600770206283894702214) (lf 9371756716550672252944) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12685058227) (lf 9371864826031473524794) (lf 12685058227) (lf 12685058227)) (node (lf 761883) (lf 846753704886501384) (lf 761883) (lf 761883)) (node (lf 3522833) (lf 114361826607184) (lf 3522833) (lf 3522833))) (node (node (lf 1677910035) (lf 864783491727163420) (lf 1677910035) (lf 1677910035)) (node (lf 21475369022) (lf 1062965519663857672) (lf 21475369022) (lf 21475369022)) (node (lf 1892581) (lf 639588116121894924) (lf 1892581) (lf 1892581)) (lf 3408201))) (node (node (node (lf 7231862348606289805445) (lf 1597468) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10773132748219717271556) (lf 9297996775047603634216) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 44535388872717) (lf 950350791846445092) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 801734202898137130) (lf 1957999) (lf 1957999))) (node (node (lf 13624500363) (lf 918839888039215168) (lf 13624500363) (lf 13624500363)) (node (lf 1062952877763674276) (lf 9371873829932193398836) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 132505178546321) (lf 1004407182454145074) (lf 132505178546321) (lf 132505178546321)) (node (lf 14093884496544365527102) (lf 91266444820518) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 88520417992845) (lf 1080973871395962896) (lf 88520417992845) (lf 88520417992845)) (node (lf 1581209) (lf 8265096213702441074752) (lf 1581209) (lf 1581209)) (node (lf 2056395) (lf 747685508200841224) (lf 2056395) (lf 2056395)) (lf 3408159)) (node (node (lf 88520954929289) (lf 14227767324) (lf 88520954929289) (lf 88520954929289)) (node (lf 46734412161093) (lf 1071979316256817164) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315726437) (lf 747674510937079820) (lf 7315726437) (lf 7315726437)) (lf 3359067))) (node (node (node (lf 1122313) (lf 98967590559796) (lf 1122313) (lf 1122313)) (node (lf 1368103) (lf 12081004596) (lf 1368103) (lf 1368103)) (node (lf 8117504253868195217548) (lf 1062972118612672548) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040911055) (lf 1062947379332612146) (lf 16040911055) (lf 16040911055))) (node (node (lf 112709673787525) (lf 131955624009812) (lf 112709673787525) (lf 112709673787525)) (node (lf 130853293572238) (lf 123158187999296) (lf 130853293572238) (lf 130853293572238)) (node (lf 102762974726248130400632852) (lf 14966816872) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1974497) (lf 103365502369834) (lf 1974497) (lf 1974497))) (node (node (lf 10134659219) (lf 9371756720948718764056) (lf 10134659219) (lf 10134659219)) (node (lf 9224227824150620029098) (lf 9298167931624653324364) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101305037) (lf 747672308155727880) (lf 15101305037) (lf 15101305037)) (lf 3195179)) (node (node (lf 10671579275) (lf 1135020364117164060) (lf 10671579275) (lf 10671579275)) (node (lf 7822338331541218279556) (lf 950367283044712462) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047274535) (lf 747675610448707598) (lf 7047274535) (lf 7047274535)) (lf 3342691))))) (node (node (node (node (node (lf 90117) (lf 3342697) (lf 90117) (lf 90117)) (node (lf 1279038238836817932) (lf 7084306415907579953182) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 5302198343) (lf 1062965520066510862) (lf 5302198343) (lf 5302198343)) (node (lf 16040911015) (lf 936852086116188174) (lf 16040911015) (lf 16040911015))) (node (node (lf 22541666230281) (lf 16107724972) (lf 22541666230281) (lf 22541666230281)) (node (lf 11342766215) (lf 1144013272942362676) (lf 11342766215) (lf 11342766215)) (node (lf 1695823) (lf 950357389050527782) (lf 1695823) (lf 1695823)) (node (lf 16175194321) (lf 12617777256) (lf 16175194321) (lf 16175194321))) (node (node (lf 7527046280383705464964) (lf 1144052856904466556) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 167130062790696) (lf 123158724870216) (lf 167130062790696) (lf 167130062790696)) (node (lf 117112082825364) (lf 14161510516) (lf 117112082825364) (lf 117112082825364)) (node (lf 3187075) (lf 107764756545584) (lf 3187075) (lf 3187075))) (node (node (lf 12013756563) (lf 113259898847256) (lf 12013756563) (lf 12013756563)) (node (lf 106115557187765) (lf 9371954912317672259668) (lf 106115557187765) (lf 106115557187765)) (node (lf 1135030266232471756) (lf 846770197561163784) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3178801))) (node (node (node (lf 1204363) (lf 3391869) (lf 1204363) (lf 1204363)) (node (lf 105014166282383) (lf 139648580960286) (lf 105014166282383) (lf 105014166282383)) (node (lf 99135754527527676485877768) (lf 122605479460884) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16846266603) (lf 7674584206371291693076) (lf 16846266603) (lf 16846266603))) (node (node (lf 110510650499205) (lf 13423108168) (lf 110510650499205) (lf 110510650499205)) (node (lf 92919941079177) (lf 1144027566593523790) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535523156041) (lf 950357389318963242) (lf 44535523156041) (lf 44535523156041)) (node (lf 112434676543674628493180980) (lf 6272640672762163413028) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 113809185431687) (lf 7084306408210998558736) (lf 113809185431687) (lf 113809185431687)) (node (lf 837768498751226002) (lf 138552693194836) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1826967) (lf 1071979320820219984) (lf 1826967) (lf 1826967)) (node (lf 3178765) (lf 936846586813218866) (lf 3178765) (lf 3178765))) (node (node (lf 117110136283283) (lf 9372080980121890029592) (lf 117110136283283) (lf 117110136283283)) (node (lf 69823216705567) (lf 1004400582565707784) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101304993) (lf 103363220766728) (lf 15101304993) (lf 15101304993)) (lf 3440961))) (node (node (node (lf 4630814725) (lf 10200834072) (lf 4630814725) (lf 4630814725)) (node (lf 8265006124671624741008) (lf 102265856147496) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 13758980235) (lf 122608298491966) (lf 13758980235) (lf 13758980235)) (node (lf 132507057823917) (lf 1062939682751217700) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1812062219) (lf 1966147) (lf 1812062219) (lf 1812062219)) (node (lf 103915460059301) (lf 7527136372163099492404) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912858284177) (lf 14161510448) (lf 114912858284177) (lf 114912858284177)) (node (lf 9372081034555501134010) (lf 103365099716644) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 26939175854089) (lf 113259361976336) (lf 26939175854089) (lf 26939175854089)) (node (lf 12685058213) (lf 7600959383852160712768) (lf 12685058213) (lf 12685058213)) (node (lf 1827037) (lf 720654014831771656) (lf 1827037) (lf 1827037)) (node (lf 3424537) (lf 130854501073000) (lf 3424537) (lf 3424537))) (node (node (lf 10268893319) (lf 131952669949980) (lf 10268893319) (lf 10268893319)) (node (lf 12953575585) (lf 116009215295500) (lf 12953575585) (lf 12953575585)) (node (lf 1925351) (lf 87970325856268) (lf 1925351) (lf 1925351)) (lf 3457357))) (node (node (node (lf 2617368583) (lf 123158389325852) (lf 2617368583) (lf 2617368583)) (node (lf 99517413531813) (lf 9298023796645367906344) (lf 99517413531813) (lf 99517413531813)) (node (lf 100344827939109294114947084) (lf 950357388916310052) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1648386740300103758) (lf 93469226729514) (lf 1648386740300103758) (lf 1648386740300103758))) (node (node (lf 42333143965709) (lf 1135012670153392192) (lf 42333143965709) (lf 42333143965709)) (node (lf 11476983951) (lf 112162668904506) (lf 11476983951) (lf 11476983951)) (node (lf 8855446076609772716176) (lf 1062972119552196658) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1148555359906676926) (lf 1062952877293404198) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 88520417976457) (lf 9372080975723843518480) (lf 88520417976457) (lf 88520417976457)) (node (lf 67623924949035) (lf 1135039060378615872) (lf 67623924949035) (lf 67623924949035)) (node (lf 6510321749) (lf 882793497022201864) (lf 6510321749) (lf 6510321749)) (lf 3195173)) (node (node (lf 10268876937) (lf 864793387331960860) (lf 10268876937) (lf 10268876937)) (node (lf 97926681115941660810297348) (lf 950349690858405902) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693637) (lf 855787292689154060) (lf 7315693637) (lf 7315693637)) (lf 3375457)))) (node (node (node (node (lf 155659) (lf 3309933) (lf 155659) (lf 155659)) (node (lf 10478164980977407000588) (lf 98966650126366) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 13490512007) (lf 116009215361044) (lf 13490512007) (lf 13490512007)) (node (lf 13282128667113555558440) (lf 7674728318260832927758) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 79790579942186610048679940) (lf 12080144436) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1384489) (lf 13691617356) (lf 1384489) (lf 1384489)) (node (lf 100949364644900102929465358) (lf 1004407181648838694) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8255348851) (lf 936853186835775550) (lf 8255348851) (lf 8255348851))) (node (node (lf 1171471) (lf 756683904920027152) (lf 1171471) (lf 1171471)) (node (lf 1369129474381381648) (lf 116561923440716) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 729111) (lf 122608298033214) (lf 729111) (lf 729111)) (node (lf 3252619) (lf 130854501072944) (lf 3252619) (lf 3252619))) (node (node (lf 46731190509587) (lf 138548666662936) (lf 46731190509587) (lf 46731190509587)) (node (lf 139100906021037) (lf 950337595827666952) (lf 139100906021037) (lf 139100906021037)) (node (lf 1040479) (lf 882780298319101960) (lf 1040479) (lf 1040479)) (lf 3326257))) (node (node (node (lf 1597587) (lf 3539325) (lf 1597587) (lf 1597587)) (node (lf 8191210140627843072142) (lf 7527136360068471586846) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 114912455598217) (lf 122606553661476) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040943819) (lf 936852086518841364) (lf 16040943819) (lf 16040943819))) (node (node (lf 110511187435657) (lf 13825761358) (lf 110511187435657) (lf 110511187435657)) (node (lf 1400875) (lf 102266661453876) (lf 1400875) (lf 1400875)) (node (lf 44535523123217) (lf 950367284923760682) (lf 44535523123217) (lf 44535523123217)) (node (lf 8523849851) (lf 7231871364596804927524) (lf 8523849851) (lf 8523849851))) (node (node (lf 10671480971) (lf 8264898028930557345808) (lf 10671480971) (lf 10671480971)) (node (lf 1089973376418857106) (lf 139653010145376) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 5973385289) (lf 14966227048) (lf 5973385289) (lf 5973385289)) (node (lf 3326221) (lf 1062953978281427006) (lf 3326221) (lf 3326221))) (node (node (lf 810731505810817156) (lf 918821190502694940) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12819325087) (lf 950363984107126792) (lf 12819325087) (lf 12819325087)) (node (lf 876645) (lf 7674728314962298044424) (lf 876645) (lf 876645)) (lf 3547567))) (node (node (node (lf 13221568645) (lf 900827138058944536) (lf 13221568645) (lf 13221568645)) (node (lf 352291) (lf 116559507521576) (lf 352291) (lf 352291)) (node (lf 1679437) (lf 14966587496) (lf 1679437) (lf 1679437)) (node (lf 139104127590605) (lf 91270202916902) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9597722763) (lf 16913031292) (lf 9597722763) (lf 9597722763)) (node (lf 130304812884139) (lf 1080969475765305396) (lf 130304812884139) (lf 130304812884139)) (node (lf 132505178579145) (lf 116011630624816) (lf 132505178579145) (lf 132505178579145)) (node (lf 16980599021) (lf 882795693897973796) (lf 16980599021) (lf 16980599021))) (node (node (lf 44531361882121) (lf 138548129792016) (lf 44531361882121) (lf 44531361882121)) (node (lf 846776247694688404) (lf 1080976073640476736) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1810587) (lf 7010402333927667777544) (lf 1810587) (lf 1810587)) (node (lf 3375389) (lf 936853183077679166) (lf 3375389) (lf 3375389))) (node (node (lf 1253401) (lf 12080021532) (lf 1253401) (lf 1253401)) (node (lf 12953559201) (lf 950352989259120652) (lf 12953559201) (lf 12953559201)) (node (lf 1990891) (lf 936836692819181580) (lf 1990891) (lf 1990891)) (lf 3539279))) (node (node (node (lf 13355786375) (lf 10603487262) (lf 13355786375) (lf 13355786375)) (node (lf 99517413499013) (lf 7822320299542938452008) (lf 99517413499013) (lf 99517413499013)) (node (lf 130306155323589) (lf 1004407181514620964) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175194343) (lf 114359947362352) (lf 16175194343) (lf 16175194343))) (node (node (lf 9887797112474236461066) (lf 918844288233209928) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 16040419471) (lf 16107651130) (lf 16040419471) (lf 16040419471)) (node (lf 1728707) (lf 122608298721342) (lf 1728707) (lf 1728707)) (node (lf 2089185) (lf 936839988938145830) (lf 2089185) (lf 2089185))) (node (node (lf 720655664502898824) (lf 1143997876691763224) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 105016045559987) (lf 1080977173688991816) (lf 105016045559987) (lf 105016045559987)) (node (lf 6241820749) (lf 6125057697579801018376) (lf 6241820749) (lf 6241820749)) (lf 3326245)) (node (node (lf 2080612379) (lf 1008916274136809500) (lf 2080612379) (lf 2080612379)) (node (lf 112713432342661) (lf 950352989393338382) (lf 112713432342661) (lf 112713432342661)) (node (lf 6778560549) (lf 855760901994168332) (lf 6778560549) (lf 6778560549)) (lf 3490145)))) (node (node (node (node (lf 1106053) (lf 3342703) (lf 1106053) (lf 1106053)) (node (lf 10551960982613777399830) (lf 105563719991326) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8486430125394151096454) (lf 950352989795991572) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925227) (lf 87970862727188) (lf 1925227) (lf 1925227))) (node (node (lf 79791760605869320014209028) (lf 1144013272338382900) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 26940786663433) (lf 1966252) (lf 26940786663433) (lf 26940786663433)) (node (lf 131405532717199) (lf 116009617653798) (lf 131405532717199) (lf 131405532717199)) (node (lf 68727329415253) (lf 107762877792324) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 43432789794823) (lf 927820693310242832) (lf 43432789794823) (lf 43432789794823)) (node (lf 11289668610479358230546) (lf 139651667968076) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 778263) (lf 116011228364862) (lf 778263) (lf 778263)) (node (lf 3326211) (lf 107759119401008) (lf 3326211) (lf 3326211))) (node (node (lf 46732801155093) (lf 9371810764144247308312) (lf 46732801155093) (lf 46732801155093)) (node (lf 864795044787683500) (lf 122606285029384) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 2089183) (lf 1071931485487235080) (lf 2089183) (lf 2089183)) (lf 3277107))) (node (node (node (lf 1409359877) (lf 3473791) (lf 1409359877) (lf 1409359877)) (node (lf 123705863954585) (lf 9298023791147809767454) (lf 123705863954585) (lf 123705863954585)) (node (lf 114362699792520) (lf 122606956314666) (lf 114362699792520) (lf 114362699792520)) (node (lf 1941613) (lf 936830094138802196) (lf 1941613) (lf 1941613))) (node (node (lf 7379382255801213173892) (lf 14227767363) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10994736881380117200906) (lf 116560312827956) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 53331750395921) (lf 122606955855914) (lf 53331750395921) (lf 53331750395921)) (node (lf 16980599027) (lf 936838887815643172) (lf 16980599027) (lf 16980599027))) (node (node (lf 113810124955783) (lf 6862999522521609830416) (lf 113810124955783) (lf 113810124955783)) (node (lf 64324987412501) (lf 7527136375461634375738) (lf 64324987412501) (lf 64324987412501)) (node (lf 5973286937) (lf 720652915320127496) (lf 5973286937) (lf 5973286937)) (node (lf 3375377) (lf 107764756840516) (lf 3375377) (lf 3375377))) (node (node (lf 954862087049461892) (lf 1144001175226662940) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1144019871287689374) (lf 1004417075240370184) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 942187) (lf 936823497069035528) (lf 942187) (lf 942187)) (lf 3260741))) (node (node (node (lf 11074183301) (lf 107214463729692) (lf 11074183301) (lf 11074183301)) (node (lf 1400995) (lf 139649252048936) (lf 1400995) (lf 1400995)) (node (lf 42336231399437) (lf 130856850292846) (lf 42336231399437) (lf 42336231399437)) (node (lf 9298240007368016167084) (lf 91270203375654) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10403045515) (lf 954870335869190202) (lf 10403045515) (lf 10403045515)) (node (lf 130303739076749) (lf 9371846808334429126708) (lf 130303739076749) (lf 130303739076749)) (node (lf 132505178579089) (lf 129757338239024) (lf 132505178579089) (lf 132505178579089)) (node (lf 2089087) (lf 103365233475622) (lf 2089087) (lf 2089087))) (node (node (lf 10035389090457605750796) (lf 7600923328666862616592) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1482921) (lf 8265069192104676802624) (lf 1482921) (lf 1482921)) (node (lf 1728715) (lf 846758102933078024) (lf 1728715) (lf 1728715)) (lf 3490077)) (node (node (lf 1261056275853262856) (lf 13422362652) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1630403) (lf 950363984375562252) (lf 1630403) (lf 1630403)) (node (lf 1597603) (lf 7231862344203410636812) (lf 1597603) (lf 1597603)) (lf 3490133))) (node (node (node (lf 11208417415) (lf 918841536971112478) (lf 11208417415) (lf 11208417415)) (node (lf 8412490009117514285188) (lf 8265069178910537269288) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 130306960629957) (lf 116009483436068) (lf 130306960629957) (lf 130306960629957)) (node (lf 17114718443) (lf 103366039699506) (lf 17114718443) (lf 17114718443))) (node (node (lf 112709673787531) (lf 1008922877850550356) (lf 112709673787531) (lf 112709673787531)) (node (lf 16040583311) (lf 112163071557696) (lf 16040583311) (lf 16040583311)) (node (lf 64327135043605) (lf 116012436914256) (lf 64327135043605) (lf 64327135043605)) (node (lf 2072769) (lf 93465468076074) (lf 2072769) (lf 2072769))) (node (node (lf 936836693155217544) (lf 1144008873553674264) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 103916399648923) (lf 8265069198701746569292) (lf 103916399648923) (lf 103916399648923)) (node (lf 6241755165) (lf 7231862342004387381256) (lf 6241755165) (lf 6241755165)) (lf 3309863)) (node (node (lf 2080595987) (lf 1144026463994478620) (lf 2080595987) (lf 2080595987)) (node (lf 125908377247941) (lf 116011094360078) (lf 125908377247941) (lf 125908377247941)) (node (lf 129757741613220) (lf 103364831592462) (lf 129757741613220) (lf 129757741613220)) (lf 3195235)))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 1597573) (lf 1597573)) (node (lf 88521357615247) (lf 116558836432926) (lf 88521357615247) (lf 88521357615247)) (node (lf 57729259970569) (lf 950363984912433172) (lf 57729259970569) (lf 57729259970569)) (node (lf 8255299691) (lf 87970863185940) (lf 8255299691) (lf 8255299691))) (node (node (lf 110511187370119) (lf 12885426211) (lf 110511187370119) (lf 110511187370119)) (node (lf 57727649128485) (lf 918844286689706056) (lf 57727649128485) (lf 57727649128485)) (node (lf 8781650092566125297806) (lf 1071972720931880998) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68727329300533) (lf 114359947657296) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 9731956875) (lf 7084261372214724771856) (lf 9731956875) (lf 9731956875)) (node (lf 102816485367955) (lf 138552290541646) (lf 102816485367955) (lf 102816485367955)) (node (lf 103367511432038938879508502) (lf 1071979320014913604) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 3211529) (lf 129749620686896) (lf 3211529) (lf 3211529))) (node (node (lf 83418980840616371454885892) (lf 9371873814539030609944) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1564735) (lf 1004393985495842824) (lf 1564735) (lf 1564735)) (node (lf 12986944728738600517712) (lf 936852085713534984) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3391803))) (node (node (node (lf 2483134469) (lf 864780748316999696) (lf 2483134469) (lf 2483134469)) (node (lf 864779649745617040) (lf 1080977170870419486) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 7181295691) (lf 12617777235) (lf 7181295691) (lf 7181295691)) (node (lf 1639378441399468108) (lf 801730904363253796) (lf 1639378441399468108) (lf 1639378441399468108))) (node (node (lf 7379454317793767399556) (lf 15033172035) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 102815948431499) (lf 139650057355316) (lf 102815948431499) (lf 102815948431499)) (node (lf 132505178595533) (lf 116009886187562) (lf 132505178595533) (lf 132505178595533)) (node (lf 17114816747) (lf 7674647265562168016932) (lf 17114816747) (lf 17114816747))) (node (node (lf 1187857) (lf 102264245534736) (lf 1187857) (lf 1187857)) (node (lf 12148170917) (lf 9371873833230728282170) (lf 12148170917) (lf 12148170917)) (node (lf 1007691) (lf 7010393326728413020168) (lf 1007691) (lf 1007691)) (node (lf 3277077) (lf 1062963873886077008) (lf 3277077) (lf 3277077))) (node (node (lf 2080579607) (lf 918826688060915740) (lf 2080579607) (lf 2080579607)) (node (lf 175926223028272) (lf 1062972116733624328) (lf 175926223028272) (lf 175926223028272)) (node (lf 1925349) (lf 846754804666581004) (lf 1925349) (lf 1925349)) (lf 3424585))) (node (node (node (lf 1105927) (lf 107214866432028) (lf 1105927) (lf 1105927)) (node (lf 10773348927599102173218) (lf 9371783751342576058408) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 59928820162573) (lf 1004393987374891044) (lf 59928820162573) (lf 59928820162573)) (node (lf 69826438324303) (lf 103365502828586) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7453250302387237781643) (lf 918839882200670272) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1062944631225090188) (lf 1080980470881746996) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8855446076609906966728) (lf 950367285460631602) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 14093884494345342271550) (lf 855787294433984550) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 114908697059469) (lf 8265060158517142978576) (lf 114908697059469) (lf 114908697059469)) (node (lf 1384601) (lf 1080980471687053376) (lf 1384601) (lf 1384601)) (node (lf 1663131) (lf 765699906710355976) (lf 1663131) (lf 1663131)) (lf 3473695)) (node (node (lf 10805780631) (lf 15033171996) (lf 10805780631) (lf 10805780631)) (node (lf 55530505183301) (lf 122604942688268) (lf 55530505183301) (lf 55530505183301)) (node (lf 7852597349) (lf 103363488645132) (lf 7852597349) (lf 7852597349)) (lf 3391835))) (node (node (node (lf 13745036271623) (lf 1409187) (lf 13745036271623) (lf 13745036271623)) (node (lf 1324080283297005574) (lf 837768498280611892) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 8707800064226900869260) (lf 1071972720797663268) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114718415) (lf 97867273240626) (lf 17114718415) (lf 17114718415))) (node (node (lf 112711552868493) (lf 1144030866671910996) (lf 112711552868493) (lf 112711552868493)) (node (lf 130854635782286) (lf 16107700288) (lf 130854635782286) (lf 130854635782286)) (node (lf 121510330671253) (lf 129756533588076) (lf 121510330671253) (lf 121510330671253)) (node (lf 1974465) (lf 1062952877561839658) (lf 1974465) (lf 1974465))) (node (node (lf 10403094675) (lf 102264782405656) (lf 10403094675) (lf 10403094675)) (node (lf 9224227824150620029082) (lf 9372081008709192351820) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16980386013) (lf 846767998537875464) (lf 16980386013) (lf 16980386013)) (lf 3244331)) (node (node (lf 12550660251) (lf 1144037459110920220) (lf 12550660251) (lf 12550660251)) (node (lf 8412634141899923931268) (lf 950373880114577422) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986864231) (lf 103363622862862) (lf 7986864231) (lf 7986864231)) (lf 3178857))))) (node (node (node (node (node (lf 90119) (lf 3178861) (lf 90119) (lf 90119)) (node (lf 10478164980977407000588) (lf 8264898036627138740254) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 5302181895) (lf 1062972117136277518) (lf 5302181895) (lf 5302181895)) (node (lf 15503777959) (lf 103363623321614) (lf 15503777959) (lf 15503777959))) (node (node (lf 40133852274697) (lf 139649520484419) (lf 40133852274697) (lf 40133852274697)) (node (lf 15503532199) (lf 12483657786) (lf 15503532199) (lf 15503532199)) (node (lf 61028331806735) (lf 116011094556710) (lf 61028331806735) (lf 61028331806735)) (node (lf 16175177937) (lf 129754989854828) (lf 16175177937) (lf 16175177937))) (node (node (lf 918828891648401546) (lf 83572547584016) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 167129056083984) (lf 16107765832) (lf 167129056083984) (lf 167129056083984)) (node (lf 729171) (lf 14966816884) (lf 729171) (lf 729171)) (node (lf 3195139) (lf 114361826410544) (lf 3195139) (lf 3195139))) (node (node (lf 7748434236364146507923) (lf 116558433779736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115557187757) (lf 1135039061720793172) (lf 106115557187757) (lf 106115557187757)) (node (lf 1826911) (lf 7674611221371986198536) (lf 1826911) (lf 1826911)) (lf 3211569))) (node (node (node (lf 1335435) (lf 3416479) (lf 1335435) (lf 1335435)) (node (lf 8191075032088930599054) (lf 7084387480700872769566) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 114912455614661) (lf 1071972719723921428) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906726091) (lf 747678908983590932) (lf 15906726091) (lf 15906726091))) (node (node (lf 110511187370117) (lf 13423370312) (lf 110511187370117) (lf 110511187370117)) (node (lf 11342766217) (lf 131955623821396) (lf 11342766217) (lf 11342766217)) (node (lf 53331750412365) (lf 116011094589482) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523800691) (lf 747687701318516772) (lf 8523800691) (lf 8523800691))) (node (node (lf 10671497359) (lf 7379454313390888255504) (lf 10671497359) (lf 10671497359)) (node (lf 1089973376486105250) (lf 139652204838996) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 1630359) (lf 122609506091088) (lf 1630359) (lf 1630359)) (node (lf 3195149) (lf 882809993186279486) (lf 3195149) (lf 3195149))) (node (node (lf 117108257235077) (lf 756691601501437980) (lf 117108257235077) (lf 117108257235077)) (node (lf 12953575611) (lf 103363220496392) (lf 12953575611) (lf 12953575611)) (node (lf 15101206689) (lf 7231979435594699227144) (lf 15101206689) (lf 15101206689)) (lf 3473729))) (node (node (node (lf 9463472261) (lf 10939990040) (lf 9463472261) (lf 9463472261)) (node (lf 1008911880453030032) (lf 105564391079976) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 15772278987) (lf 116011631378500) (lf 15772278987) (lf 15772278987)) (node (lf 139104396091597) (lf 1071946882005975076) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 2885804043) (lf 1966275) (lf 2885804043) (lf 2885804043)) (node (lf 95119232770189) (lf 7600923348458071916596) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085573265) (lf 14966816816) (lf 123709085573265) (lf 123709085573265)) (node (lf 2072701) (lf 1062952877159186468) (lf 2072701) (lf 2072701))) (node (node (lf 44531361898505) (lf 116557896908816) (lf 44531361898505) (lf 44531361898505)) (node (lf 12685058197) (lf 7822320312737077985344) (lf 12685058197) (lf 12685058197)) (node (lf 1810643) (lf 6124958618387998687240) (lf 1810643) (lf 1810643)) (node (lf 3473689) (lf 12617416808) (lf 3473689) (lf 3473689))) (node (node (lf 10671546515) (lf 1134999473395925020) (lf 10671546515) (lf 10671546515)) (node (lf 1581247) (lf 122606285062156) (lf 1581247) (lf 1581247)) (node (lf 1990887) (lf 103364831576076) (lf 1990887) (lf 1990887)) (lf 3359055))) (node (node (node (lf 9597689991) (lf 16107724828) (lf 9597689991) (lf 9597689991)) (node (lf 95119098552453) (lf 9371810772940340330536) (lf 95119098552453) (lf 95119098552453)) (node (lf 114912724082885) (lf 116011094540324) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507192090831) (lf 97867272699952) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 9887580933094851559428) (lf 1135012667535679552) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 16040419495) (lf 113262180548666) (lf 16040419495) (lf 16040419495)) (node (lf 696403) (lf 1071972721737187378) (lf 696403) (lf 696403)) (node (lf 2089213) (lf 1071960076548161574) (lf 2089213) (lf 2089213))) (node (node (lf 114908697043081) (lf 711652306021744664) (lf 114908697043081) (lf 114908697043081)) (node (lf 11585104751532957909018) (lf 9372081002112122585152) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6510321741) (lf 936836692550746120) (lf 6510321741) (lf 6510321741)) (lf 3227941)) (node (node (lf 10805780617) (lf 918839882200645660) (lf 10805780617) (lf 10805780617)) (node (lf 97926681115943859833552900) (lf 1004392886386851854) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693605) (lf 936852085981970444) (lf 7315693605) (lf 7315693605)) (lf 3408225)))) (node (node (node (node (lf 548875) (lf 3342701) (lf 548875) (lf 548875)) (node (lf 1279072873654419468) (lf 7084360459103108497438) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 15503843527) (lf 122606285127700) (lf 15503843527) (lf 15503843527)) (node (lf 13282128667113555558440) (lf 936826794798612494) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 79791760605864921497911300) (lf 13087703092) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786663461) (lf 13825835086) (lf 26940786663461) (lf 26940786663461)) (node (lf 100949364644900102929432590) (lf 950367284655325222) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7852679219) (lf 104464342908990) (lf 7852679219) (lf 7852679219))) (node (node (lf 17043571204103) (lf 9663905808) (lf 17043571204103) (lf 17043571204103)) (node (lf 1466419) (lf 123158993305676) (lf 1466419) (lf 1466419)) (node (lf 680007) (lf 1062965523287736382) (lf 680007) (lf 680007)) (node (lf 3285391) (lf 882809985133166640) (lf 3285391) (lf 3285391))) (node (node (lf 15944596496389) (lf 139648178307096) (lf 15944596496389) (lf 15944596496389)) (node (lf 106115557138605) (lf 1004380791356112904) (lf 106115557138605) (lf 106115557138605)) (node (lf 778271) (lf 936823494652854280) (lf 778271) (lf 778271)) (lf 3162419))) (node (node (node (lf 7158066364012550996100) (lf 3359103) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8191210140077751713934) (lf 7600923336363444011038) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 114362699792580) (lf 116009618112550) (lf 114362699792580) (lf 114362699792580)) (node (lf 16040943787) (lf 103364025974804) (lf 16040943787) (lf 16040943787))) (node (node (lf 110512261177481) (lf 13826023502) (lf 110512261177481) (lf 110512261177481)) (node (lf 1342104577679573002) (lf 105565196386356) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 53331750412305) (lf 950373881993625642) (lf 53331750412305) (lf 53331750412305)) (node (lf 8389615723) (lf 7674593222366639472676) (lf 8389615723) (lf 8389615723))) (node (node (lf 113810124955787) (lf 11543904272) (lf 113810124955787) (lf 113810124955787)) (node (lf 1482805) (lf 16913399932) (lf 1482805) (lf 1482805)) (node (lf 5973385241) (lf 1071986468652433516) (lf 5973385241) (lf 5973385241)) (node (lf 3162383) (lf 1071961177536184382) (lf 3162383) (lf 3162383))) (node (node (lf 954846693886673028) (lf 927828389891653660) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 17114325179) (lf 1004407179635572744) (lf 17114325179) (lf 17114325179)) (node (lf 942181) (lf 936823496263729160) (lf 942181) (lf 942181)) (lf 3178821))) (node (node (node (lf 10000375941) (lf 954870333587488792) (lf 10000375941) (lf 10000375941)) (node (lf 417827) (lf 123156577386536) (lf 417827) (lf 417827)) (node (lf 59928820162635) (lf 129756533358700) (lf 59928820162635) (lf 59928820162635)) (node (lf 139104127590573) (lf 801732003874881574) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10403029131) (lf 17046986878) (lf 10403029131) (lf 10403029131)) (node (lf 130303739125901) (lf 9298023803242437673012) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912724066449) (lf 122608700391472) (lf 114912724066449) (lf 114912724066449)) (node (lf 16980484317) (lf 936838889426518052) (lf 16980484317) (lf 16980484317))) (node (node (lf 44533509398541) (lf 139647641436176) (lf 44533509398541) (lf 44533509398541)) (node (lf 12953493673) (lf 9298077853035035983936) (lf 12953493673) (lf 12953493673)) (node (lf 1827019) (lf 7674485120582419595272) (lf 1827019) (lf 1827019)) (node (lf 3391773) (lf 8707800055974254477374) (lf 3391773) (lf 3391773))) (node (node (lf 1261021641035644936) (lf 864790088797028380) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1581217) (lf 122604942131212) (lf 1581217) (lf 1581217)) (node (lf 1925315) (lf 87970326315020) (lf 1925315) (lf 1925315)) (lf 3391829))) (node (node (node (lf 10134610055) (lf 10940039198) (lf 10134610055) (lf 10134610055)) (node (lf 125906229502117) (lf 8265042157312772997160) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912724033677) (lf 950367284521107492) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114734831) (lf 10738270256) (lf 17114734831) (lf 17114734831))) (node (node (lf 9887797112474035109892) (lf 927851487487967304) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 12819161231) (lf 138550948364346) (lf 12819161231) (lf 12819161231)) (node (lf 1990867) (lf 116011631607876) (lf 1990867) (lf 1990867)) (node (lf 2089153) (lf 1062940778773151782) (lf 2089153) (lf 2089153))) (node (node (lf 936828446616682632) (lf 86871619387416) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 105016045559979) (lf 1080987069293789256) (lf 105016045559979) (lf 105016045559979)) (node (lf 8389369941) (lf 738665108900970504) (lf 8389369941) (lf 8389369941)) (lf 3162407)) (node (node (lf 1946378259) (lf 927853678659469340) (lf 1946378259) (lf 1946378259)) (node (lf 125908377215173) (lf 122605076348942) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676933) (lf 846758103335731214) (lf 15906676933) (lf 15906676933)) (lf 3514795)))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 1138821) (lf 1138821)) (node (lf 10551960982613777399822) (lf 109961766567966) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1646665) (lf 950357387842568212) (lf 1646665) (lf 1646665)) (node (lf 7449976939) (lf 801728704534691860) (lf 7449976939) (lf 7449976939))) (node (node (lf 84122371432583) (lf 12482723875) (lf 84122371432583) (lf 84122371432583)) (node (lf 57727649128487) (lf 16912842876) (lf 57727649128487) (lf 57727649128487)) (node (lf 131405532684431) (lf 122606687420454) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727329415221) (lf 1062957274937262148) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 9961376916589078724614) (lf 1008885487810871312) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 11289920815357093109794) (lf 116562057658446) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 974919) (lf 122608298131518) (lf 974919) (lf 974919)) (node (lf 3350935) (lf 1062957271447273520) (lf 3350935) (lf 3350935))) (node (node (lf 46732801187861) (lf 8265042148516679974936) (lf 46732801187861) (lf 46732801187861)) (node (lf 1135012671898730676) (lf 950349690455752712) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1826975) (lf 7674647250169005228040) (lf 1826975) (lf 1826975)) (lf 3309875))) (node (node (node (lf 2483101701) (lf 3506559) (lf 2483101701) (lf 2483101701)) (node (lf 106113677910161) (lf 9371810767442782191646) (lf 106113677910161) (lf 106113677910161)) (node (lf 114362699776136) (lf 14966587440) (lf 114362699776136) (lf 114362699776136)) (node (lf 68726792478797) (lf 747687708834709540) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 7379454313395251101828) (lf 14228676692) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12550774955) (lf 123157382692916) (lf 12550774955) (lf 12550774955)) (node (lf 53331750363153) (lf 1062965521945559082) (lf 53331750363153) (lf 53331750363153)) (node (lf 16980599019) (lf 90166933192740) (lf 16980599019) (lf 16980599019))) (node (node (lf 13892706439) (lf 7084360451406527102992) (lf 13892706439) (lf 13892706439)) (node (lf 64324987297813) (lf 7600923351756606799930) (lf 64324987297813) (lf 64324987297813)) (node (lf 761931) (lf 6124949611188743929864) (lf 761931) (lf 761931)) (node (lf 3440913) (lf 1062957276816310340) (lf 3440913) (lf 3440913))) (node (node (lf 954862087250813060) (lf 11274616860) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1581121) (lf 116007604387848) (lf 1581121) (lf 1581121)) (node (lf 876611) (lf 74774576168968) (lf 876611) (lf 876611)) (lf 3293509))) (node (node (node (lf 13221666949) (lf 286748) (lf 13221666949) (lf 13221666949)) (node (lf 1466531) (lf 7084387486198430908456) (lf 1466531) (lf 1466531)) (node (lf 59928551710733) (lf 14161281140) (lf 59928551710733) (lf 59928551710733)) (node (lf 8855504637150434525356) (lf 1062940782262845478) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 11476787339) (lf 1135014320964337722) (lf 11476787339) (lf 11476787339)) (node (lf 130304812884109) (lf 7822338320538517733428) (lf 130304812884109) (lf 130304812884109)) (node (lf 132506252353737) (lf 130856849883184) (lf 132506252353737) (lf 132506252353737)) (node (lf 14093884496544902529118) (lf 882796790993518630) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10035389090457605750792) (lf 9298023783451228373008) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1482905) (lf 9298086860234290741312) (lf 1482905) (lf 1482905)) (node (lf 2056403) (lf 7674512142180183867400) (lf 2056403) (lf 2056403)) (lf 3522845)) (node (node (lf 1261056275853246472) (lf 13690830876) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 1663171) (lf 1004407179904008204) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 747674507178983436) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3539285))) (node (node (node (lf 13356032135) (lf 1135014319085289502) (lf 13356032135) (lf 13356032135)) (node (lf 8412526037914533249156) (lf 9371873823335123632168) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 130305886822541) (lf 122606553202724) (lf 130305886822541) (lf 130305886822541)) (node (lf 140203773452495) (lf 936846589766008882) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 112711552835723) (lf 131955623100451) (lf 112711552835723) (lf 112711552835723)) (node (lf 104465014505614) (lf 113262583201856) (lf 104465014505614) (lf 104465014505614)) (node (lf 102762974726248130400632900) (lf 122609506680912) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16980517057) (lf 882808892466692138) (lf 16980517057) (lf 16980517057))) (node (node (lf 1204243) (lf 98966247473176) (lf 1204243) (lf 1204243)) (node (lf 138001394393267) (lf 1080977173957427276) (lf 138001394393267) (lf 138001394393267)) (node (lf 8389369885) (lf 7674584199774221926408) (lf 8389369885) (lf 8389369885)) (lf 3326247)) (node (node (lf 3959676955) (lf 1008919572671741980) (lf 3959676955) (lf 3959676955)) (node (lf 117111747289221) (lf 122608164126734) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892455) (lf 936836692953399310) (lf 1892455) (lf 1892455)) (lf 3228003)))) (node (node (node (node (lf 1138823) (lf 3449251) (lf 1138823) (lf 1138823)) (node (lf 105014166282395) (lf 123155906297886) (lf 105014166282395) (lf 105014166282395)) (node (lf 57729796874249) (lf 1004407180440879124) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449960523) (lf 1062937482922655764) (lf 7449960523) (lf 7449960523))) (node (node (lf 110512261111943) (lf 12886237248) (lf 110512261111943) (lf 110512261111943)) (node (lf 57727112224777) (lf 1144024268058640456) (lf 57727112224777) (lf 57727112224777)) (node (lf 8781650092566125265038) (lf 116009617752102) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727329169461) (lf 129753110380648) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 113809185431691) (lf 7526983229984559317008) (lf 113809185431691) (lf 113809185431691)) (node (lf 133603213615283) (lf 139651802185806) (lf 133603213615283) (lf 133603213615283)) (node (lf 1728711) (lf 116012436226128) (lf 1728711) (lf 1728711)) (node (lf 3227913) (lf 130849266532400) (lf 3227913) (lf 3227913))) (node (node (lf 83418980840616371656237060) (lf 9298167903037351002136) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 35738356244511) (lf 950352988990685192) (lf 35738356244511) (lf 35738356244511)) (node (lf 1585320401457348696) (lf 103363220668424) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3350935))) (node (node (node (lf 4630618117) (lf 107212584484888) (lf 4630618117) (lf 4630618117)) (node (lf 1008894837821472912) (lf 9371900839435329765406) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 5302214667) (lf 14161510560) (lf 5302214667) (lf 5302214667)) (node (lf 132507057873069) (lf 103365100175396) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1138699) (lf 15033983072) (lf 1138699) (lf 1138699)) (node (lf 129205167038635) (lf 1080966177230372916) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912858316945) (lf 122606955954218) (lf 114912858316945) (lf 114912858316945)) (node (lf 17114816699) (lf 801730900605157412) (lf 17114816699) (lf 17114816699))) (node (node (lf 9346855575561) (lf 105562780467216) (lf 9346855575561) (lf 9346855575561)) (node (lf 12148170901) (lf 9298167921729048674362) (lf 12148170901) (lf 12148170901)) (node (lf 614427) (lf 7231754255613330292744) (lf 614427) (lf 614427)) (node (lf 3293461) (lf 1071971073140834384) (lf 3293461) (lf 3293461))) (node (node (lf 1677910023) (lf 927833887449874460) (lf 1677910023) (lf 1677910023)) (node (lf 21475369008) (lf 1071972718918615048) (lf 21475369008) (lf 21475369008)) (node (lf 1990885) (lf 7010402336126691033100) (lf 1990885) (lf 1990885)) (lf 3539273))) (node (node (node (lf 1006706695) (lf 109964249595932) (lf 1006706695) (lf 1006706695)) (node (lf 10773348921001831055364) (lf 7379562412976084877352) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 59928551661581) (lf 950352990869733412) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826438291535) (lf 882798996190953514) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1155085) (lf 927847087293972544) (lf 1155085) (lf 1155085)) (node (lf 1062952877763674252) (lf 9372080995515052818484) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8265082710607389065360) (lf 950373882530496562) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 17114816751) (lf 882808892198256678) (lf 17114816751) (lf 17114816751))) (node (node (lf 88520417992841) (lf 1080976070419251216) (lf 88520417992841) (lf 88520417992841)) (node (lf 105565197238424) (lf 9298113881832055013440) (lf 105565197238424) (lf 105565197238424)) (node (lf 2056347) (lf 87970057420808) (lf 2056347) (lf 2056347)) (lf 3490079)) (node (node (lf 10268893321) (lf 1966108) (lf 10268893321) (lf 10268893321)) (node (lf 42336097181701) (lf 950340894765252622) (lf 42336097181701) (lf 42336097181701)) (node (lf 7047258181) (lf 855760899175481356) (lf 7047258181) (lf 7047258181)) (lf 3490139))) (node (node (node (lf 22541666164743) (lf 1597612) (lf 22541666164743) (lf 22541666164743)) (node (lf 1324114368224616482) (lf 864790096044884020) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 8707854109071898132620) (lf 116009483534372) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9372026984762366017742) (lf 104466222415934) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 112711552835717) (lf 1135030264486920288) (lf 112711552835717) (lf 112711552835717)) (node (lf 130854635749518) (lf 138551351017536) (lf 130854635749518) (lf 130854635749518)) (node (lf 120960574963908) (lf 129757338894444) (lf 120960574963908) (lf 120960574963908)) (node (lf 1843393) (lf 1071960076816597034) (lf 1843393) (lf 1843393))) (node (node (lf 12013707411) (lf 105563317338136) (lf 12013707411) (lf 12013707411)) (node (lf 9224227824150619963546) (lf 1080980472626577486) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832804045) (lf 7674593206973476683784) (lf 14832804045) (lf 14832804045)) (lf 3260715)) (node (node (lf 12550627475) (lf 138554572242972) (lf 12550627475) (lf 12550627475)) (node (lf 8412670170696942895236) (lf 1004417075643023374) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927751) (lf 855761998687109134) (lf 7449927751) (lf 7449927751)) (lf 3211625))))) (node (node (node (node (node (lf 155655) (lf 3195245) (lf 155655) (lf 155655)) (node (lf 1279072873654468628) (lf 9371702681051725103134) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 13893181639) (lf 1071972719321268238) (lf 13893181639) (lf 13893181639)) (node (lf 130857387475110) (lf 1062952875682791438) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 40134926016521) (lf 12080021539) (lf 40134926016521) (lf 40134926016521)) (node (lf 15503515783) (lf 12886310976) (lf 15503515783) (lf 15503515783)) (node (lf 100949364644900102929465414) (lf 122608164323366) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507124990160) (lf 130854501482606) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 918828891447050372) (lf 1080947483116503056) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 167130062790672) (lf 139651399532616) (lf 167130062790672) (lf 167130062790672)) (node (lf 729159) (lf 950373883335802942) (lf 729159) (lf 729159)) (node (lf 3219847) (lf 12617318448) (lf 3219847) (lf 3219847))) (node (node (lf 1220629) (lf 123155503644696) (lf 1220629) (lf 1220629)) (node (lf 103916399665325) (lf 1144046260975550548) (lf 103916399665325) (lf 103916399665325)) (node (lf 794719) (lf 103363220209672) (lf 794719) (lf 794719)) (lf 3244337))) (node (node (node (lf 1597579) (lf 3441021) (lf 1597579) (lf 1597579)) (node (lf 8191210140627843104918) (lf 9371783745845017919518) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 110514274869385) (lf 116008409792532) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726059) (lf 846774596413046804) (lf 15906726059) (lf 15906726059))) (node (node (lf 110512261111941) (lf 13691543628) (lf 110512261111941) (lf 110512261111941)) (node (lf 11342749833) (lf 1144030865128407124) (lf 11342749833) (lf 11342749833)) (node (lf 44535523155985) (lf 122608164356138) (lf 44535523155985) (lf 44535523155985)) (node (lf 8523800679) (lf 6567788577942053109796) (lf 8523800679) (lf 8523800679))) (node (node (lf 113810124972175) (lf 7527028265980833103888) (lf 113810124972175) (lf 113810124972175)) (node (lf 1089970077883973778) (lf 16107962464) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 122059885166742) (lf 129757338239080) (lf 122059885166742) (lf 122059885166742)) (node (lf 3244301) (lf 936853188714823742) (lf 3244301) (lf 3244301))) (node (node (lf 117110136316053) (lf 10603446300) (lf 117110136316053) (lf 117110136316053)) (node (lf 106115691405471) (lf 116011094310920) (lf 106115691405471) (lf 106115691405471)) (node (lf 1013431976714698912) (lf 7674701293364533772296) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3506497))) (node (node (node (lf 10000343173) (lf 10201096216) (lf 10000343173) (lf 10000343173)) (node (lf 303139) (lf 112161460944936) (lf 303139) (lf 303139)) (node (lf 13893197963) (lf 122609506451536) (lf 13893197963) (lf 13893197963)) (node (lf 139104396091565) (lf 90170691846180) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 2885902347) (lf 16912449571) (lf 2885902347) (lf 2885902347)) (node (lf 130303739125925) (lf 7822284277342989189172) (lf 130303739125925) (lf 130303739125925)) (node (lf 132505178595473) (lf 116011227922480) (lf 132505178595473) (lf 132505178595473)) (node (lf 1711436586065756252) (lf 103365099814948) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 44533509398543) (lf 123154966773776) (lf 44533509398543) (lf 44533509398543)) (node (lf 12148056213) (lf 7600977398250670227520) (lf 12148056213) (lf 12148056213)) (node (lf 1810635) (lf 639585917098639368) (lf 1810635) (lf 1810635)) (node (lf 3490073) (lf 1071986466303623276) (lf 3490073) (lf 3490073))) (node (node (lf 10671546503) (lf 1144006672784883740) (lf 10671546503) (lf 10671546503)) (node (lf 12953559201) (lf 1004392886252634124) (lf 12953559201) (lf 12953559201)) (node (lf 1892547) (lf 855771899526365196) (lf 1892547) (lf 1892547)) (lf 3408207))) (node (node (node (lf 10134560903) (lf 138551552344092) (lf 10134560903) (lf 10134560903)) (node (lf 125905692598437) (lf 7527172394363048755240) (lf 125905692598437) (lf 125905692598437)) (node (lf 130305886871749) (lf 122608164306980) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175194347) (lf 12617777200) (lf 16175194347) (lf 16175194347))) (node (node (lf 81000833945388945089052676) (lf 1144019869408149568) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819193999) (lf 116560715481146) (lf 12819193999) (lf 12819193999)) (node (lf 942163) (lf 116010423058482) (lf 942163) (lf 942163)) (node (lf 17114833137) (lf 7674701309857208188966) (lf 17114833137) (lf 17114833137))) (node (node (lf 114909770817677) (lf 10200776728) (lf 114909770817677) (lf 114909770817677)) (node (lf 11585104751532957843482) (lf 1080976074177347656) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 8389402717) (lf 87970057879560) (lf 8389402717) (lf 8389402717)) (lf 3260709)) (node (node (lf 720660063086346376) (lf 927847081589604380) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 117111747322053) (lf 950350790370050062) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564549) (lf 103363489103884) (lf 7852564549) (lf 7852564549)) (lf 3440993)))) (node (node (node (node (lf 548883) (lf 3162479) (lf 548883) (lf 548883)) (node (lf 1302559) (lf 9371756724247253647390) (lf 1302559) (lf 1302559)) (node (lf 13893165191) (lf 950349691261059092) (lf 13893165191) (lf 13893165191)) (node (lf 1621353597059530792) (lf 738678309751390228) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 79791760605869319544422404) (lf 864790095440904244) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 22542605918217) (lf 14228488276) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912858267791) (lf 1004410480183771174) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846315699) (lf 1062953976402378814) (lf 16846315699) (lf 16846315699))) (node (node (lf 43432789811215) (lf 900799095143366672) (lf 43432789811215) (lf 43432789811215)) (node (lf 32439150206995) (lf 16107798604) (lf 32439150206995) (lf 32439150206995)) (node (lf 974931) (lf 1062972120357503038) (lf 974931) (lf 974931)) (node (lf 3293443) (lf 936853181466918960) (lf 3293443) (lf 3293443))) (node (node (lf 29139004497941) (lf 9371783742546483036184) (lf 29139004497941) (lf 29139004497941)) (node (lf 139101174472885) (lf 950340894362599432) (lf 139101174472885) (lf 139101174472885)) (node (lf 1843423) (lf 74773770403848) (lf 1843423) (lf 1843423)) (lf 3195187))) (node (node (node (lf 1089541) (lf 3383707) (lf 1089541) (lf 1089541)) (node (lf 88521357598865) (lf 7822284265248361283614) (lf 88521357598865) (lf 88521357598865)) (node (lf 936859236700815496) (lf 122606687879206) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15772246187) (lf 103364026073108) (lf 15772246187) (lf 15772246187))) (node (node (lf 110512261243017) (lf 14227767331) (lf 110512261243017) (lf 110512261243017)) (node (lf 1342130966965346338) (lf 112162266251316) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 53331750395977) (lf 1004417077522071594) (lf 53331750395977) (lf 53331750395977)) (node (lf 8389615675) (lf 747687705076613156) (lf 8389615675) (lf 8389615675))) (node (node (lf 13892706443) (lf 918828891647868944) (lf 13892706443) (lf 13892706443)) (node (lf 29140480991253) (lf 17047617662) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510288969) (lf 130856044626030) (lf 6510288969) (lf 6510288969)) (node (lf 3244303) (lf 104466222055486) (lf 3244303) (lf 3244303))) (node (node (lf 954862087250813074) (lf 1008893184392282140) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 140200551866527) (lf 950367282642059272) (lf 140200551866527) (lf 140200551866527)) (node (lf 827459) (lf 8707800026287440527368) (lf 827459) (lf 827459)) (lf 3195205))) (node (node (node (lf 11074117765) (lf 1144021517937393688) (lf 11074117765) (lf 11074117765)) (node (lf 1351843) (lf 16107503656) (lf 1351843) (lf 1351843)) (node (lf 44535388921869) (lf 129757338665068) (lf 44535388921869) (lf 44535388921869)) (node (lf 139104127393965) (lf 103365234393126) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 11476770955) (lf 17047249022) (lf 11476770955) (lf 11476770955)) (node (lf 103915460010125) (lf 9371810779537410097204) (lf 103915460010125) (lf 103915460010125)) (node (lf 132506252353741) (lf 122609505796144) (lf 132506252353741) (lf 132506252353741)) (node (lf 16980484285) (lf 936838890231824420) (lf 16980484285) (lf 16980484285))) (node (node (lf 44533509398537) (lf 7379562399781945344016) (lf 44533509398537) (lf 44533509398537)) (node (lf 1581237) (lf 9371864829330008408128) (lf 1581237) (lf 1581237)) (node (lf 2056415) (lf 639585920856735752) (lf 2056415) (lf 2056415)) (node (lf 3440925) (lf 936853183882985534) (lf 3440925) (lf 3440925))) (node (node (lf 10330573011789929414664) (lf 12482723868) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 565315) (lf 116011094343692) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 1062937482385784844) (lf 1925283) (lf 1925283)) (lf 3424597))) (node (node (node (lf 11208351879) (lf 10603749406) (lf 11208351879) (lf 11208351879)) (node (lf 6641602578041397330052) (lf 9371846801737359360040) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 121510062301325) (lf 950373881590972452) (lf 121510062301325) (lf 121510062301325)) (node (lf 16175194319) (lf 129753110380592) (lf 16175194319) (lf 16175194319))) (node (node (lf 9887797112474236461060) (lf 1135017070347386952) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 16040583335) (lf 139650460008506) (lf 16040583335) (lf 16040583335)) (node (lf 1728659) (lf 122608701374532) (lf 1728659) (lf 1728659)) (node (lf 2072817) (lf 91267250585638) (lf 2072817) (lf 2072817))) (node (node (lf 936836693155233932) (lf 11543969816) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 138001528627387) (lf 9371954905720602493000) (lf 138001528627387) (lf 138001528627387)) (node (lf 6241820701) (lf 6567779555349635563528) (lf 6241820701) (lf 6241820701)) (lf 3211559)) (node (node (lf 1946378251) (lf 954875276826345500) (lf 1946378251) (lf 1946378251)) (node (lf 117111478853765) (lf 950357387439915022) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676901) (lf 738678309348737038) (lf 15906676901) (lf 15906676901)) (lf 3539297)))) (node (node (node (node (lf 1204357) (lf 3178869) (lf 1204357) (lf 1204357)) (node (lf 10551960982613777367054) (lf 112160789856286) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 57729796874309) (lf 116011094409236) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315742795) (lf 103364831641620) (lf 7315742795) (lf 7315742795))) (node (node (lf 92918464454791) (lf 12483584058) (lf 92918464454791) (lf 92918464454791)) (node (lf 57727112241161) (lf 17047060606) (lf 57727112241161) (lf 57727112241161)) (node (lf 8781650092566125297862) (lf 1062965521677123622) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 64329148440629) (lf 114359947558992) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 9961593089371192508422) (lf 131951059238928) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 11289920812058490978322) (lf 123159127523406) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 581655) (lf 1004417079266902084) (lf 581655) (lf 581655)) (node (lf 3547567) (lf 1071964470836232240) (lf 3547567) (lf 3547567))) (node (node (lf 83417800140907063963435012) (lf 9371846792941266337816) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1135012671898730668) (lf 1004392885984198664) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1843297) (lf 855787292420718600) (lf 1843297) (lf 1843297)) (lf 3522869))) (node (node (node (lf 4630585349) (lf 10939924496) (lf 4630585349) (lf 4630585349)) (node (lf 123705863954577) (lf 1080973872335487006) (lf 123705863954577) (lf 123705863954577)) (node (lf 1663051) (lf 116010423418930) (lf 1663051) (lf 1663051)) (node (lf 1639378441399517284) (lf 765702107344224292) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 7379454317793297612932) (lf 15033172003) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11611234443) (lf 16107601972) (lf 11611234443) (lf 11611234443)) (node (lf 114912858317001) (lf 1062972119015325738) (lf 114912858317001) (lf 114912858317001)) (node (lf 16980598971) (lf 846774597486788644) (lf 16980598971) (lf 16980598971))) (node (node (lf 13892837519) (lf 1080962876279521296) (lf 13892837519) (lf 13892837519)) (node (lf 1387172460461588500) (lf 9371810782835944980538) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1007709) (lf 630578717843881992) (lf 1007709) (lf 1007709)) (node (lf 3457297) (lf 1071964476071067716) (lf 3457297) (lf 3457297))) (node (node (lf 1237015) (lf 837761893560287260) (lf 1237015) (lf 1237015)) (node (lf 175926223028272) (lf 122604674154504) (lf 175926223028272) (lf 175926223028272)) (node (lf 106994141370981130044981282) (lf 720654015100207116) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3342661))) (node (node (node (lf 13221798021) (lf 1335324) (lf 13221798021) (lf 13221798021)) (node (lf 1351717) (lf 7600896320263237877800) (lf 1351717) (lf 1351717)) (node (lf 59928820162629) (lf 14966587508) (lf 59928820162629) (lf 59928820162629)) (node (lf 9298226494919463764140) (lf 91270203473958) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 13624270987) (lf 918839882200645667) (lf 13624270987) (lf 13624270987)) (node (lf 846771849111306380) (lf 9371864822732938641460) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 123709085524113) (lf 116011094655026) (lf 123709085524113) (lf 123709085524113)) (node (lf 14093884496544902398014) (lf 936839987327270950) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 79724190736521) (lf 9371810759746200797200) (lf 79724190736521) (lf 79724190736521)) (node (lf 1581225) (lf 9371873836529263165504) (lf 1581225) (lf 1581225)) (node (lf 1728667) (lf 738678308946083848) (lf 1728667) (lf 1728667)) (lf 3359007)) (node (node (lf 10268893333) (lf 13825064988) (lf 10268893333) (lf 10268893333)) (node (lf 1613893) (lf 122604942589964) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 846767998806310924) (lf 1876069) (lf 1876069)) (lf 3424599))) (node (node (node (lf 7305658333200028598407) (lf 1144021518340046878) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8412526040113556504708) (lf 9372080988917983051816) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8707854109071898132676) (lf 1062965521542905892) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17114718439) (lf 97867273142322) (lf 17114718439) (lf 17114718439))) (node (node (lf 95117487743109) (lf 131955623100483) (lf 95117487743109) (lf 95117487743109)) (node (lf 130854635782310) (lf 116561118134336) (lf 130854635782310) (lf 130854635782310)) (node (lf 102762089264516544363790356) (lf 14161510504) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16980385985) (lf 936852087995236394) (lf 16980385985) (lf 16980385985))) (node (node (lf 3422724115) (lf 7084360455804573614104) (lf 3422724115) (lf 3422724115)) (node (lf 7010609527555859234970) (lf 1080987069562224716) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15101305045) (lf 738665112659066888) (lf 15101305045) (lf 15101305045)) (lf 3162411)) (node (node (lf 10671579283) (lf 131955220398108) (lf 10671579283) (lf 10671579283)) (node (lf 8412670172896167502018) (lf 950363984509779982) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449944167) (lf 846766899428884494) (lf 7449944167) (lf 7449944167)) (lf 3309923)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 88521357582479) (lf 16107421726) (lf 88521357582479) (lf 88521357582479)) (node (lf 99135754527527676485877828) (lf 1004417076045676564) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449960491) (lf 87970863284244) (lf 7449960491) (lf 7449960491))) (node (node (lf 84122371432581) (lf 12885450816) (lf 84122371432581) (lf 84122371432581)) (node (lf 57727649128457) (lf 954875282731991116) (lf 57727649128457) (lf 57727649128457)) (node (lf 8781650092016033906830) (lf 116009885630506) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 64328208916533) (lf 10738368616) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 87420906365063) (lf 1080950781651435536) (lf 87420906365063) (lf 87420906365063)) (node (lf 133602810945683) (lf 123159530176596) (lf 133602810945683) (lf 133602810945683)) (node (lf 1728663) (lf 122609505992784) (lf 1728663) (lf 1728663)) (node (lf 3293449) (lf 855787295239290930) (lf 3293449) (lf 3293449))) (node (node (lf 99516071190675) (lf 9371954879332323426328) (lf 99516071190675) (lf 99516071190675)) (node (lf 69823350956091) (lf 122604673695752) (lf 69823350956091) (lf 69823350956091)) (node (lf 1585320401457348688) (lf 1062952875280138248) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3375425))) (node (node (node (lf 2483200005) (lf 107213927677976) (lf 2483200005) (lf 2483200005)) (node (lf 1008911880453079192) (lf 9372080983420424912926) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 13893214411) (lf 14966816928) (lf 13893214411) (lf 13893214411)) (node (lf 139104127639725) (lf 936838893184614436) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1006739467) (lf 1966115) (lf 1006739467) (lf 1006739467)) (node (lf 12550758539) (lf 9371783757939645825076) (lf 12550758539) (lf 12550758539)) (node (lf 123709085573321) (lf 122607492284464) (lf 123709085573321) (lf 123709085573321)) (node (lf 16846315707) (lf 855787294299766820) (lf 16846315707) (lf 16846315707))) (node (node (lf 26939175854093) (lf 109960827043856) (lf 26939175854093) (lf 26939175854093)) (node (lf 103915996995733) (lf 9371954898024021098554) (lf 103915996995733) (lf 103915996995733)) (node (lf 1007643) (lf 7674476113383164837896) (lf 1007643) (lf 1007643)) (node (lf 3375385) (lf 114361826705488) (lf 3375385) (lf 3375385))) (node (node (lf 10268893331) (lf 954855485616750620) (lf 10268893331) (lf 10268893331)) (node (lf 12953575613) (lf 116007604486152) (lf 12953575613) (lf 12953575613)) (node (lf 1876163) (lf 7674485122781442850828) (lf 1876163) (lf 1876163)) (lf 3375437))) (node (node (node (lf 2617319431) (lf 116559171977244) (lf 2617319431) (lf 2617319431)) (node (lf 88255274414891845003001860) (lf 8265006128515753967656) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 100344827939109294114947140) (lf 1004396186398179364) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1648386740300103782) (lf 936842191719497770) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 15944059559947) (lf 954868685058244672) (lf 15944059559947) (lf 15944059559947)) (node (lf 1062952877763625100) (lf 105565599039546) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8855446076609906966672) (lf 116010422960178) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 17114816703) (lf 936852087726800934) (lf 17114816703) (lf 17114816703))) (node (node (lf 114908697059465) (lf 1080977169930895376) (lf 114908697059465) (lf 114908697059465)) (node (lf 1531963) (lf 9371900858127027437632) (lf 1531963) (lf 1531963)) (node (lf 9224371956932425629850) (lf 801728703729385480) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3522847)) (node (node (lf 88520954912905) (lf 16912449564) (lf 88520954912905) (lf 88520954912905)) (node (lf 46734143692805) (lf 116009215311886) (lf 46734143692805) (lf 46734143692805)) (node (lf 7047258149) (lf 936825693676109836) (lf 7047258149) (lf 7047258149)) (lf 3539291))) (node (node (node (lf 40133852209159) (lf 112161730093132) (lf 40133852209159) (lf 40133852209159)) (node (lf 10847144904496058220550) (lf 918833291573428276) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8707854107422429315212) (lf 950352991003951142) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194349) (lf 107764757299268) (lf 16175194349) (lf 16175194349))) (node (node (lf 774698310208405636) (lf 138554572824700) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 35737416572945) (lf 139650862661696) (lf 35737416572945) (lf 35737416572945)) (node (lf 990909030104334484) (lf 130856045215854) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1144052859925168320) (lf 7674701312056231444522) (lf 1144052859925168320) (lf 1144052859925168320))) (node (node (lf 10403111059) (lf 109961363914776) (lf 10403111059) (lf 10403111059)) (node (lf 9224218816401005428890) (lf 1080987069696442446) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 16980353237) (lf 747672311913824264) (lf 16980353237) (lf 16980353237)) (lf 3309867)) (node (node (lf 12550627467) (lf 92369580261406) (lf 12550627467) (lf 12550627467)) (node (lf 8412670172895966150788) (lf 116008007041038) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449927719) (lf 936826793187737614) (lf 7449927719) (lf 7449927719)) (lf 3228009))))))
set_option maxRecDepth 524288 in
private def p28111 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc546ca833b04d20bac383878f954229ea383cd4d04d2363416282b51a7e05b409f8932862b1c1c13882a11afa092413483150d1a36ca383c27105160a846be8dad0bf21e3c383876f0e793f762fb86089fa7013c23a81069f430f4423a83fe87cb0f3c2f384f307c911ce1278053069209da233c47308ce157a138c2711b351d2640f878c8e2f1c5c3a44f9d8f22206c3bd4f5787a20ffa53fc0750a4d1ece3d9892f90222062138c3431b6609a47f08dab0bce09c42f78daf04de34fc23d845d14fe0b0c4068d8484df093c02782cf04dd203630c824b101909c66d98fe11b56179c1e7824f04e209d416182cf05a200bc0298d851a7e36bc6aa824b0182186422e84f305620f943bb881f0f591dc6392831190421e12134cdb3065a09a4127892f04ea014c6aa804f1a7e00bc1888fe11b560f3c7d085e71b360b0c1688d851b5e1dc4060845d05623ee47d2492f86223f9413485ef1fce36146d787710bae0cb47f08dab1f422036060845d10190c46134832d049e09c42f7892e84d336cc1348f9d1b2909a66d685db054235f42fc8fd305163e84134832d049e0c441998d5500a609dc2f785f11b5e36ac1e78f571b0a18647ee4f57865a3d5c0298fa104d20d7c12782c110ff033c43f4f9d9fa63e84134835f065a093c7ce4fd385163e847d38d85054235f46d685f91b360b3c1688d3f1b5e030430c85d91fa60ac27e6cfcd1b5d203631c88050e061ddc15847158e2a20327f4c81f0ed93e861258d851f4e09346ca824b1f4236127f3cfa7125d09a61968269049e3f9c2f78fcd04e13f9e1348db3125e3e9c6c287711b5e17841968fe11b563f8c7f2cd3f059e366a7f1c0c108ba3e7c1594fe1849e015c2f88274925f36bc196824f1f5e09bc6d5804f1fc234fa3b8cdaf065a363412786150c3236c46c28fa71f5e09bc6d5804f1a7e11ec175845d125d09a61348fa70ee13f2e40286388ee33f2c134c2691b2a1dc40298d55066636ca7e8cfd10ed93f8623d845d15151dc66d682a11afa17e41348d9505160cb46c6824f04ee175c2f785f11b5e36ac6d983cf0d1a3f846c2887f019e03fc09d83050f0e09f4385c70b0ee121fe12782770be236ac2f78daf1b1a34fc23d845d10fe24ba7f0cfc70c321e043fcc5b70e2a1fe27eec5b71f7e1fca7e2c3d300e2125430084128feb2a846c2426984d23554127832d00a61fd413b85bd1ea91fd61348d5502fa014c145832d049e3e9c6c28fdd054235f46d68fc50bf23d543bc877b0ba21a2435f87070e1636cc3b787f50bb609fc5ba800900b635342db802d0c3e18640ff8db11b5e0b44179837c9fbf194431186250abd3f761348d5502fa0cb412783229f973f2c6c24fdb86063f663b6881f0f0509a61348d851f423e9e1618d9a9f430cb41278fa10b7616f46cd83710652008c1604fa1865a093c13b8015002e2a8419485cb058109a61968fcb1b5a0a846be828b1b1a093c7d385bd0bde17c41348fa1064e36bc6d5844b0046186422e82af1a7e1ddc08187031faf04ec7eac78306093e9e1968db30bb617e46cd824f04ee005c017804f00ae0c9c69f8dab0b960f3c7d3844b08ba36bc36786569f970a2c7e54fd38eee3f463818fcf8ff618227e6c2d11b353f2e1508d7d1b5a17e413e876f0e0e1de47e2cfc5055e34fc30c82d31b5d3f26145824f054235f46d685f904fa1dbc38387791f8a34fc02782770bde36bc7e3c619055d3f1606082ac9f871dbc7e0c8210ef11e4e0bb83128e1b1c343c94fbf8e0e1dbc13e47239f721c8a7dec3d100ae17c41fd4fbb87a2015c2f883fc8e7b092413e471183321c4439e4fb9903e1dda7dbc76f10421e3a240c05b051111ee240854708f53ed640587298fc21ca27d9c7270f63206c3d84fb18686366a7d7c24f00ae17c41394fad90123eae40d87649f53179401f826095430dc46cd487f90fe09dc2f782eb0d0e2a827d3c0c11f4a1c0c3b6827c9f4b1c8c3d680ed032a0f927d1c70b0fea16da7d0c5d70bde36bc30c82af1f3f18e43bb881f10093e761918325002e16f413b492f9a7e35340b6813f125d3e6e2bb85a696eb092c031827e96d720bc3ab495f96d62dd44ae84a312bd2dae4ac8b67094e2daa5bac4b109562dd2716ce2d1d85354e19a8d529c5b0cd4716462b80be18aa7ccc58f09ae169a7cbc4e90a4d35de14a828d1aed3a8e2c784b9087e1262666c5911ee1332e124824704963a8a5eacccd1996149a5e9cbd317aa149a7cac6290cf93e4e1bf8f918d821afc2ea4f8f9ec608b47c6c1f9005918ae2fc82808c5318ac314855e9f171f94308c8250f99183e30885a90c1d3e260fc80da9f0f15bc27b82051f0b1f3c40e874e9f0715a4102859b1f031d347bfc8250fc93df621c84609ef7111c24f4f798b26149a289c5190a261b5a7bbc591080e10fc25b84989eeb0ad417d4f738d6e0ad41c5837c9ee3101c24e4f6f880e3db62c784bf09313dae35b86d09ed30bac1be4f678b1a07d435882150ebb1b5c3ae87ed10690de60f8836486ef0de42ae83769ecb17dc30f86609ec707140fb822c8c7f18fc32685d49ec307ec1134f5f815e10c27aec5870a52158c2ce4f5b8aca12cc23045998a6216627acc0cd01a2157a7abc5cf0b76014c13b4f5582fa0c9a6b9c24704b934f66b9803b006a34f26b9cdd3006235ca7a9c04d0201) (q (ReplayFast.packedGroup 6 0x1e367bf88228eef20943a6476d87721d963ab882f0f3d1d1e35586c68e0b081c3ab882f0e9518b60e08f608c27163c7cd43118806108212ec04304b9075e2be83e709fd0436046876d103e1c62082c6050a4d003e128860510fd001e0828d8d021a36541348d75048e075c09d8311000e35f46d6829b0bbe36ac3b0881f0eee1e343f886130632003c005817714f635546c282e505c636c46a685f7027e16dc69f8615019e01346d78d9b059603fa309c3111b1a09a46ba8dad053636ac3b2881b10121d8440f878d0eee04140868d95048e16cc3c98d550622001c6be81d7027604146c682691aea091c1578d8505c6353409f8d3f009a033c07f8101059a112c6d785e50c7116be15c85d486271fb43a3431184d235d40868f551b290c3e15a8398800f36341348d75051a04346ca8105048e36ac3b0881f0eda1e3413d80070625075e0868d9504d235d46d98331061e206c0eb430f9f4e36343c3830484fb1d243b041d79b1a09a46ba876503ae36aa082c2691aea36340eb81051a7e09a46ba803b048e09f453e825c84fb36343fa8da7021a36541b08d8504fa0b8c6a681051a7e04fc160c76310421e1418241058fea369c0868d9506c2361413e82e304a6366c1af82691aea0c441608daf0c2617942d787651036202431b86390d8a112c1648397061e04122d7cfa71f610c3e1e3817084fb1fd46d3810d1b2a0d846c28d8d04d235d41238d7d051a0c3c6a682eb1b6217fc7df827c861f36341348d751afa0a340868d950fea369c6cd83611b0a0d7c123810b00c60bf413d862d0eda1dbc40f88210ec21c146d5830f058234fc01d80bf04ba16bc00842c184a6033c16482c09f93091c1b08fc68feb1fd47d3c2691aea075c6c647f5821a36541348d75048e1fd46be82e105de0bb46c28db11a9a1de43bd881b0eca3e9a3fac10d1b2a09a46ba8f551f9236141348d751b5609fc3b08d4d103e0bcc3fa4fc985d236c42ff873d1f7f1db440f87611f6304346ca82691aea3e9e6d58f55866236ca6d5c2691aea091c53e825a8623189c06782cd058104261888762820b041400a81088ef3187c6d5427f80c6091c3bc827f0b5216c412d8aa11b551de6123876d0ede207c41087610ef2096c2d58dab818a0ac25d8c5770a012a867dc87608f6b1f843da4a819fd21d8240cc40908651ffe0be8701809a06aa234c5f90c1909c6205802c84bf0f3c27983e2821b36341348d75021a075e14d8dac821b09541348d75048e075c086835f0e0236143ff8d9b06722a041ba8dad04be174434483211b6620643b0881f0eee1fc453d8469018a09c46d8481984d235d41238bb11766096c12e8335005e010c01d8d55005a36ac69f8f5909f606ca12fc2691aea09541238f5504be35546d8803f05e209746a68761018a207c3bb82ac8fff2ec45d980750e0f01cc29347019542043212fc25504d235d4123861f055e1dec40d876504b60974196803f1eaa35520bac0c514f504366c681d704aa09a46ba8247176636b42ef825f1b0a366c19c832506461a240ba8183030205f46d98d55007e0cd412c87610ec6207c41087010eee1fc43c284691b620bbc1788da7045a353406282b114f616d40088707060204341e48a0c8e0f0e7450544698c3e17dc3ff425f83ae097c17282e31b3636346a6825504d235d419c83250646172c0be82c11b66355416582c9066a1a1c3838d3e84bf095401188190645075e12a82691aea091c5d88bb304be207c3b08d9b06722a0412e802f008600fc01d8dab1aaa34fc1e8817d035606cc0eb84fb157a16f43478f590a4e00b420583fb08d2157c1b98322957b09547aa4a8184d235d453ec5e91b65097e12f88198672366a3facdb10bfe187c55e43ff817e04fc072425f9afa095412f832304d235d41af82470fea1ddc3b682af055a16c4002827e84bf1ddc6be825504d235d41238023002e00ac0be8d55007e29f454083250b7a172c3448db30bd20cd412f87650ece206c408880910323e9c1608d9b059636bc1ff86a30d8a0f241ca43ff84d235d42f484f109e636ac1ff844b0c713e9e1348d75048e1ddc3b68d850562001413d4a8186be09a46ba8247055e1fd253ec2691aea1db46be82470b6209f253dc247055921fe03a828884e30bc46a6426984e20a8413447ff856200342db47038f0e194e40d87fe862b07fc0fe802c84d3366c53d833b04d20c5443f83c914f90c56138828b062a36146be8dad0bf2194c55e8703100a1fec16882cf1b5e34fc2ec880d0c1618e46d5841508963ef243fca7b06760c541da8d85049609c47e4835f0725194e18a8d850c26186430f8daf1b6217bc43f8d9b0d9e19fc329487f862a21fc6c24a7b9afa09c46d685f9062a3614125828b1b2a29ec7df877894f735f41388dad0bf20c546c2828b04d229ec540835f06c2366c6d38343077e0e4a540c24b055e0ab42d98005001609fc7db831894f70c546c28a8114f52af6125876d0eee09fc00282b08e4b20843924a8181823f9253dc3151b0a092c158887f8c323f323c7c70100210c567d3878f0c5a3ec418a835f049e0b0400a887e8f1f3ec43c749338e0a00423c7c31506be09a41278fa715021a1c2f7862704ee0054160470782da04fc49b4315862a365419d870704d21e3c16382b50d0e2af23c7c3151b2a0cec134878e8e0f) (ReplayFast.packedGroup 6 0x1fce41089328f5f20843d7476390421d8a3f8c821100d1f0e40a87c28e6f205439b451b903a146a389c8250e251f0641287c08faf20bc3eb4799905e1e623cec79d10251f863ce88028f6f1e743db47318fc21cc238fc7e10e3d1cee408873a8b6f207c2db478f903e1e3a3efc81f101d1cb640f872c8b6f1fc42db47dd8fee16da3edc7f30b6d15063ef85408fb31f742a047d78fb21502389c7db0a81146e3eb851a80231c4c00847098e120042844c5f90503092414042138b1a084a843c5310b37161c2cd44fd8afa13f2842c1c1044d1b6e2c586da89a3163c2685069898241a27f7c2551fdd0f9602083e48ef3092c3bc4f7b8b223dea13bc24f04ed09d6127827487ef0f441fb43fd87a20ff2348c4ed0d210616277818484e7093c139428984a20a222d3c58f0b4d13fe27484fe88930f5422443f987a20fe21fdc3d107f512662c8849888270f4c209449b8b22126a24bc591092d12762c8849c893f164424f46e38b261b8a194c25506510cae12a832a864f0954193432384aa0c8a192c255064908ae2ca822a844b16541124f618b2a3d82113c595044d08a62ca82289ec716547b15083837e079a116c595045942062048526a0ff101c26184328b3314c42c381d3200a166283ec591080e149a7aac5951ea941ee06e83d70c6611ea6c2c69d1b0941e62c785790992169a83bc5751fcd1e4e34e87929b0b13942ba8d84a0eb07ac10350738d5615d43634d858d8e06546c24da78b0e369a80ec119023e00b23c9c5750f253e160e0901c8b3b161c2ce462d8b1e08cc3164a8d8dca2a32554c58d0376084a552c56f03223f9a4b8c97103222a9254cc1871fed2a3654686f115211ad635a86b30ba92a3654386ef151a2a648378aa88f7720743dd44f789ca06447f38f8509ed41c680281cc8e9b20940c3874d1fcd41be1cf86b11fd614246ca506d8fde3f9c3aac7ab0ea941ae0e0822f0156079a834c66f1ee120b6417858b105a1b5a7f5c5690b0e0e7c7f5479190361e42833c5690d6241960f883a30feb1fd4831c50b0a121d72830c22f038216540928171044a025404f81f71f19417e11781c10b2a049c26382250ab619bc24d4ffb8b2a101c2618ffaa0bb16541d882269ee316547b8505b81f200b27b8c1371ee1416627284f6a0af16541cd812504552a363788a8ca0ab1ddc3d050538ade40da211c403084540be2b9902ea0a3061c8054a8d95222a3454390510dca2a5a828c56903d616341d087570771413e0ca82068f2706543c9470f80221f84387504d8ad207ac804c58d2011412e0dd81d0a0930e841dc5047815613640b84a8b925a038c54550458fca20943a68208a07314940f34a8d8de22a323e9c57320711f163f687d28e731eac39c47358e861cd20eac82f0f8907360ea850b0399410e29f8537040d41061998206a07f074481ec7430f451cce25685690b0e10e481d87330e6e20bc40a87c50fd21224283859a89fb13a427e503b81c6129c0a941d789d2075a81cc0e304192a363728a8ca01713a48054a8d952e2a1c50483ab1522162c546903b207225ba81dc1fb0b2a3d847d8822ca07306dc28f9007030e06448058a8e951b07ec2ca858b14820704316822d045e04dc2b4892d151a0bfc25687eb0b3d407e296901e8a0313a42bf85008fd71fac3f687a7077940de0c882068edb16343b65035827a08223b2c3b90eca36323aec58b0eb936562c58d94a06706a40d1802ca06307c480a502f81c60812816c43f0abd40ae2ad847e9b5b161c2b386ab1b591d763ae8212a053061c1035027813e0254016479b904a1e6a3d4c7ab0f511f2640a87c8a04b3d6c811c53d0411408604281d2a03f06440e84dad8dae36b42ce501d8b2a0ebc7b04501834e140280dc4ed0abd40667ac802ca02f131c24e5015831e081a809c085039d40362ca900ca02307dc016500f8a5e12d42cd500d874e3d82805c57f0a01369e2b48da69f63049412247578f3e1e9c41787ed0eae1fac7d88212976313a45d850099b4e06ec3f782130ebf1eac3af44d18af213442d350078ad214c46d381d1200b1f9c3a1c81d0e85400e3cf87a7105e1fb43ab87eb042614e42ce476d8eda084a800c59507563d827f6c58b0ad23fb27bfc595075618b235dcf7f0ead1ae635d86b90ba93ffe27686b90d21140e27485029ffb164c35e83af0dc53fee09384989ff313a42be85009fef13a428044fd87ce13f27fac0dd02d53fce27484fc9fe31fb43f54fef82fa0c8a7f6c5311fd736c42ce4fe783e2081a7f2c2070eee1d02382c1eb03761c141094fcd837636327dfc39b077502ee0e3840b0a4d02e605c801301753ec6285859c8cef19cc33b85d49f4f02142104f9b83221e4e27287929f171abc36347f58b161fd27bfc82f0fc51fd62ce87e3105e1d5c41687f490ff15d443f4f5583f204641124a7b8a5a139453d4db39eba36c61dc8daf8fd61fb43d34dad8fc636ae417882c90ff0e8443f4da78a6216726cac6d7105a20bc3cf83b8904720944114d8d8b1a0e740fa82129b0b209c3e784f89afb1f4c3f688290d8d35d6363878d1eb91f3e40e87ce9aab15bc69fc4e50a5213e47c58f5c94fb162c35587470dae208c412883094f713e40e887cd8f9a20943a0487f8b161aac3a38823104a1d6441887f58426146436b479389f21f3c40e874f040d))) (q (q (ReplayFast.packedGroup 6 0x16a62d485b10c7100ce019841907ca0234390c7b70e4145ae06082b087530ea48b551d3880612a4244516b846a45aa8ddc04502ae46ea8e8c6210ca1473e2bf8ff28cd319a420684968c8315f421f84bb0c820fcc23b51cd80760a6c846417b8a5e12a42cd40d382f6034c01651b18a5e46c241ac52f062d20ce41988350f923fc424385070b35472e04f81a503cd3a962b48db10b39041e162804f020d35e6195834a9adb15fc2c08f569ad735b414d8295053e35aa6b6cd6d053a0a446bc4d6d9d4a35b28e4c0170201471e02380b6a38b0a4414a8eb0a38717bc1394a8b95162722851c7390fdd1e5e3bb90a2866f1f543cb83369d4b0a5c752420da25e40c2101c2030a7208328e0c48b0a6a166a8dfc5650b3546f602891bb81960402812c7e50f821ddc2b49024a373033c08051b784a2093c15451b580a6015c27f51b39f720aba8d8c5670b3546b67f991ad1fed46be7fb8ff302fa46b602a81aaa35715242a5837ca3530ad416c51a789b210ca8d2c2850c0d468e7b191a1045a206c2ad840f0931468629281c70932467e223802ca33b127424d85250ab608b2312c6250891466e026805109fd40768c3901d1f1b461c1158229038e3e328ccc11b024200b2050c0a1012e00b28adc04f22b5465e298859ca32b16f419251938c1646463f0876aa31f1f04851518d8ab211da8c5c1fb0451462629284308247103c0918498a30f07dc0e28226a30b1a7440850a78ac6429a88dd11b07c1422e0fb908aa3070ad416e513981c244e28c0c60b011a45fe38f8800a2fb1f946d3517b8922137a8bcc045020145de25291758872122a8b9c1fb1ee529ee0c98a7aa2e30ad41bb516f8322385a8b6c68f064d42860e390a0a2d704941145169824a08aa8b3c0e30ae608223ecc7d9105129ee2b68a7a9afb35f427c51658c8e0b7a8b1c1790391458629b859ca2bf15ac27c515d8ac613e24cac5290a5a14ac4ca5157a2ae3a228adc5ef05a609da8acc3d920b1455e73983311c790e961d29155856a0df28a9c2b505ad454615a837ea29f0af42ea514d9f821e128a5c1f10aea08228a4cdb71a8605246f850758ad241d28a3c18f1041451638a8638a28707c4104482d8e86407a322c82d0fc506d62c0864508ed06be0da8017035d45060c88820a27f1fa4246512d8ade44b47ae513d89a605b289dc7d70e9544e607180df00230f843db8010a26f013c07f5135826e127a899c6ab1b0944c683b912f9f02369a896c7e50eee41d2895c4bb093544a61ea855ea24f01e421a5125810e0552891c5630b3544860fa83a30d621fd288fc04f04ed1f763ee87b507c1439608790e5091544760878210a2371edc3b551198bda0fea88bc1eb042544562098526a22707e40958224a2231a740ca8e2ea21f1d2c886cb6b03aa43ae8758210a2170e6c7b05109a0ea3e042ce51079fe21672882c6bd0dc5408e8118460a207101c24b5101a1961f9284dc7771046426a87fc4390fad43f602883f8a1f7100c80350f98ac614a425783d92149429e85384f8a1ef08b487ac12b026200b286cd0d90da143ce35b83890da13f2e2db8fca8c2f185c3eb50f18cde200a877c28300ed43b62f88f568fd31f243f450eb8a2e1222874c4a5200d439e1eb8430a1cb14f410850e38ff61f7c32f50cb81c6432a870c5590da1437e1eb8460a1bb196436a50db8f76108286cc55908fd435e2d28244a1ab042c11650d380ca02ca868c01f0355433e3e4875aa19b1aac36a50cb8ae61ddc3e082050a7a11823e6c7cd0399432629d86d4a18f14fc36b50c5857e0df2861c3ef085d430631c87f10ff942fe0fd822ca17b011c05950bb804606aa85cd00b030e3fcc0e783d7216f145c21044938c52124c22450b5888611e2859c40309111f6e30487db0ff942c602583f8a15f04a40b850ad8ad216740f587e316d60842855c0ad20fd42a636a8519039d429e30887e50b39429682c861121471f942cd50a1838a00b284fc6ab0dad42761d786fea137410c363509981b600b284bc8270d8d425621f8496a12735cc084830aa12310e4244508f8a7a1222846c5df1ae5422e0e28184a02f1c3c3ee50158aea3e2a807c0570be209da803c439090d400e3bb880e9fc715a48434fd388be14ec3644fc79fe601541fd4f9b9f3603a27d4c43f09313e9629e82069f371c243934f8f880e10b27c3d0051b4d3e0e0c38ff89ecf011c02584fe9aef01ac2934d7587e63fca69fc1870a0524ce1e78fa4905f178c7f148258ace35d2410c587200d1c162c390028b1b1634382481f8ade3e6a3abc5870ead20761698fd289030944240481b8b2a3e3a40ac4e51f0d204e2c38f829023158c69f480f8aea4052403c3a31ecd200e2c890168fef161c807425d8bd6097205dc59501751fb61498d768c570a5c31547ab84963f1a2d0c2471f5108562c6821484f7092413d43178b0e1682126c24d062d0c6612683188563092c15842ad84960ab2159c24b05650abe12582ae87c30f3c1f043e3879e0f8a12dc24704b5098612382608913162424444f989ca13e227ac4e509e9167e2c3859e8daf162c36b42118b1a084210bc58d042d1b662c586d88dab162c36a448d8b121232243c589090d122e2c4848a84b3091c12c47978f561e5a3ecc7ed0fb11d4e3f687528e13206c384471d90361c723edc8210fb5) (ReplayFast.packedGroup 6 0x16545e0817517470c1409d8241186505d61968b7f0ec23ee40ba858517763f2419c8ba282eb05d46028fc906722fc25bfc25b0bbe2dfa0bac7bf02ea18641b0833919c52f065cf8cd3194216142f2861917da096c55087be80672f6c3b1878500662f325d4c5910b2a02f4001813904b204ec16047bf818a0ac2331c663179a198c196823d006a09643b08fb91fd2002c16a82c919a6328463c8cc9065a00d412c87611f723f2419c8cbe8cc70cb411e803504b21d8c3c2800b071a198c019473d827609046214663865a00d412c87630f0a1d847f483050b22163c2ca813b028609045f080cb0272016c037827b185d00ce182858f0b2a04ec1208bc4801700cc11e8cc50016198c196803504b21d847f487630f0a1efc39e4b738a9e164c2c7854316e51efe3df830496e71b4437f47bf82862fd41758d008e7b091c16c82d70e7a34043df8305028630043158be88f7f0c1409d814f0f7e1a0467a47bf8b2a1644065813900b618842c9858f0cfa17d41408c9108e245ea39ec73d05e2340239ecd010b22164c31086030cfa1a041828143029e2ff2331c00b198a08f4019832d0cc60b6416b873d1a0116162c885950b091cf667c8ba90b2216543df873d0b0b032c2c247bf8b22163c238868102ca137a39ec5df04b61d8c3c28b730609198e005823d065a198c1668bd917ae177c12d87611fd21cf41728bc88e7b17e4140806305d62f02331ccc5047a0cb439e87630f0a198a39ec25b0bca33f22fecfe90e79002e196823d198a2f4465e800b0bfa198e3318303076a163c2ca8ba90f7e30fa5d9cc8705c233aa5bfc5e51a4d2dce5fa814719e91efe0f282428bfb0cb40678cbd0cc60cb401a82590ec23fa42c88595060a050c5fa813905c6016c5e340c78b22163c33184dc80170cb411e8cc517a232f401982d918461d843b48fe91f721f7c3da800b018e17f42c885950f7e0c1409d8143029e2ff4065813900b601bc4908c9096d3187c15847bf8f7e198e09d83048bfb01e42908430818f33bc02185eb0c6632f406385fd07c217f42c8858f060a04ec3df8663095612d45bf864916e51efe2c8858f08e21372331c5910b2a198a2fec5910b1e16542258305027613742fe8663995e2ecc30f877905622ff405e8d2c8bfb16442c784b3094e12c45b4458582ae34b2063ccef082a0f8c1f084e50ad6329c30f8779055e0ac406480c70b0a14842fe84a1085917f623187bf03aa1f5c35886630cbe17f4244400b98460cb402884750bda0fec20a91230015308e1968d2b04b5002e2f6805108ea32cc30f8fa1065a163c2ca87610ece3ee439d82b1017a000c0058c23034e040409d8301076a08fc62551238bbe17dc8c9825aa11317dc305419982760402005c05108ea3e842788cb30b1e165415880bd001606640e5810102760c041da823f187d34ae2f485df1a5532f63c387831f563ee412c825b000616ac2ef85e90bca349c16682b119792f6e12d85e917b531e663c8cd505de0bcc640827f17d931e630f877905622fb400282ed18bf24846404c1980c624825f2c06304f5296e39e827b0bfe018c66a82eb17d9280652a8a010742296a5e3c921190d29d6031828094d346cc3b04a578ec23fa413d49218bfe0a0211ec92100662f1c2c78595047a29d2490c0330b1e16544908c19071a319a490c033178e295c0e58c5f18c231e409d8619060a1e1c3c1871d1f720ac40018005018a022c4908be4847b0d3463a85910a42163c2ca8c2b047a03ec0b3816318e210cc5cb841d14da29a42528a6698f300cc5e38c7905aa319a682c0cb027130661208c2a94eb08fc6154a5780662f1c1648c669493018c844492182ae2e5a019c03305860b145e8480783d615a41024033868600cc5e8464586aa08fa019c2cf0066331222bc59f062e14d44904033a3e2098c0198457100e1912490c5070911201e2c889211492059c07d8159148e12945fe464584c6163c52644578066098c2c784570c8a29d452681f5074608545b587e30b22292452b880694eb164c5294a598a52448a322c2630b26294c131858f149a0b3c16982630aa2153c322839b06fa290a322c5910c8a146410b8b6b0fc6292452bc509095a0c5a322c59114ea295c2568c1914b2159c35586450b3d30662a785430da129d62a8854f0a860dfc1a086d11fee29446d685291495115e131859513fd00ce8fb82cf23e2098c2a8854f0b2a00cc0b18457028e34141d28c1914ea26942ca858f140a07c42b490450b3d29d62c885930b1e043c53a8a7320ce26f2682d1f10b1e16541204c198b221654500810f14ad115e16782d30b1e165422b8240806747c41e6803288af0ed406291d90c3233f2019c58f0b2a090416782d304da09ac2a1813b02ce03ec1a38ff71eae33f45d48cf51a0a33bc60c805d08ae00ca8fbc2cf194d47d638e8786a3e71f843ba4d2d80ca04e264ccd2d05de32628ecd1d9060147c65e282cf187d47be30f832d0b1e16548f280c102760ac4120877b1f5647b41a18c2aa3db00ec12c4fb395420ac2629c58f0b2a04ec1208c5281cf00f41f08fb301cd47ae01a8d72a3d317948f08fad9f5a18e28f3c5f723c5479606091dca3c7177c8c991e1807635ca8efc42b1f79477630f91db860a47668a682b0a3af018c8eb4771860a1dc407451d78bf247561828fd90501)) (q (ReplayFast.packedGroup 6 0x1364058428f9ad6363c75a828f1db12e7e1e883d308592e6e2b1904514b12e367f18f8120612dce70a83311c1d047608e8447093113062608f8e94030e1c15a826d05ad207e296881e879b167c35d82148017002c1e68c3e8017031c0058a868ccf01442f68fa08c5719ac33385d4874b0954129837e818f0d4c063427d80c64752124c2490c5505d613e831881ff01a405840c7801629041aa83b502ea0d5406380ff1736065c02280690162058c5cf419794022e3207fc1970aa2153c1a1833b06f60b841bf40c79736031c022804f074a2f6a063cbdb032e2e6c1da800b0aa2153c2908523018e093c1a1833b068e09cc1bd837f030a16fc2f780cf05d20b9c0168b730d0e01dc0b280fe97b7002c5204bd9a32218220bac1751869065e1da85930b2a0ecc0cb4bd5809e470a0cbc19717a90c060b18240832f0ed433183b50b2616541d98339068a0d0c1da800b065a163c2ca8c6b183a336468a803f02ee17a413087670e76310c180823f072e072c546819697af10548f34301876a0c025eac3b517992f4630f82ae97771a3418c4b9b97760ed45cd4bcd8cc633aa5e4c71d0ef52f1e0fa8aa8978b02a411f4bc1811a1c7c3b44bbb978a30fc1968343068a0ce46158c0d1872315c01d8bb78bd209845d9c17717271a3453987609537117454d43c58bd20f12164c2b9056e2e4c1648288940328045db829918e9280614d8a0097530adc016400b869e002a5d1c60305112e7e615829b1895002e0058c3f17370d540ba4b9783c208fa5c9c5c7050e00b25c6cc61173e0a746684b7f80d2019417c400b871a0e1c00586638cc6164c2ca8aa194262bfc1d18ade80170e1c1c685930b2a0ecc0054a738e920932532caa104c120362f1880c94c73e74126400b80160d0c635400b8016332414d8d0a940f01a41444a038c320ac2500c29f172d0f1601d8260874b0e946408b9f051e31821d2c3a5051a0a4c5cb43a597360a6462d434d890a3d920bac58f0b2a08fa063c0c702ea316c14d8c9482eb0a541468c74818f31846688291190100ce09e805d0115002e063800b00660f1467540c7818e16544ff834d018e05d21a6c00b0066153c2a883a5018e290a0bac5930746294a063c34d0015027e20a84da801700cc00580dd013e031c16b8175056a198a0bac09f0066002c06e832d05ae05d417482e71a02319c5fa8bb323da2a0460c4175806633aa063c175013e00cc00580dd065a0b5c15b80c70603163c2ca8351047d031e2c88595185630d48f687630f0a0c0409d8149171a34b40634175813e00cc00580dd05ae0ad40ba46638b2a198c39ec3a1073e2842331c5930b2a2bbc1ce8a228c8b15442a785930b2a45441d9409f806615442a7809f06764542164c0210ba908f635587f482eb29542c78a5f0b2629942ca8a0320ce26e204fc263013e00cc2c98595076633aa04fc5930b2a28042c98595013e280c1d18a64813f164c2ca823c8067002c2c98595071a0e1c1c8809f04c60b0c16881750066290c11ec39d073e281a019c23d199208f46548d0f00660304160c61923b508f62c985950765027e04f838d0b1e16543228c2a82eb164c2c7859514c6280c5328a5f14aa26e405ec5750d5e419204fc38d001603741968257007647b43b4871f013e02f40ba82db0c660b245bf8bec82eb02f404f832d001647b43b1878504ae0e3406e82db058205d411e42c1865a47b43b4871f0e5200ec2c8858f0b2a328439e80c10cc630d411f824103960d440b08093199e12bc2518a72817b027c196800b23da1da438f87611fd200ec1c680bd0582335452d8c8116fe0b8c5f64b7f8b1e165402e813d0116072c11f8c3494b7017c49042c185ca296c64040bd813e0cb400591ed02920b0204fc32d001647b43b18785071a16442ca8b7f1726027c05e8305027634b45c64b938582031e2c78595027609045c9409f8016037412b809f0c660e3416d8b7f056e031a5c6c58f0b2a04ec09f824117c1031e19691ed0ed21ca401d85910b1e165406380e9027604fc1208d2d17c1031e129832d23da1d8c3c285430896116c22e80c71a2e0f440258d1f171a10541fc8ff720660c14032813f17f92e368f391e31a4617e41728c90818f117422580c7082a10ac68c91e723c6346c2fc82e5191d2dfe005838d00760cb48f687690e52027c5bf87611fd21644290858f0a462e7c6508b8d0cc6112c22d845d199e2f5421584dd02d230d2331c58f0b2a198c0744b8d800a02fc5f682eb05c6317c66a4b7fa3da1d847dc85858c3245aa04fc2c919a6002c164858501820cb48f687690e5200ec1c685210b1e148c2ca8b9f0e7a03a42258c35047e090404f80ab02d2333c22c911917a91cf62c785950cc704ec1208c348b0b334c1658ca085930cb400591ed0ec61e141c6858f0b2a05d411e82c102760904627423d85962e8a0bac32d001647b43b1878504ae0e441c680dd0b26163c2ca82ab05b647bc182813b029a314c1208c470d021bfa019c58f0b2a1cf2005c32d047a002c1c6866300660b541648b7f0ec23fa47dc817517522e345dd8cb71a1e1614602827f0ef232625d4cca118f233225c6c2d516fe1d8c3c2876b0e2a1d847dc82c91746186415880c5017a179418286390276112c0808013008a2ea45c64ba38b1e16545d14175865a2dfc3b187850b1e) (ReplayFast.packedGroup 6 0x457600b8013064e171414449338bc6117449951598062176422e841b07c132fe1638cbea0c7142453e4caf832216325abc135195d2cee0fa86b120c60c5a59acb3507460e745ab4b35966a0e8459d512583aa2dac90747c985fe44923adc75b23821f24283848c8a6b167c18b853522b1085e2b3859e842b085c3f1821480db01b48b14c6b815a31aa39ec8610e79314e11b8c528ad714a48ae44f58a5213d2295c52b0ad542e62bf90b8859309441644933807a24ca61ac567186943760e291a0905f092c4174441888218c264cc56719324192867c4010a2a437424f4cd58ace48725f8c1f51b562dac3588bf0842b043c2569237062e14e429a8507042a433c66a51598a16456291ec5390b3d45660879159091548ee33d91609d5f043c25692370b3e0e6c3f186e316d6075432c8eaea47312d441a5237895a167c10b87e2a46b1924265847ca2c30eb4882470587421e7c3d387051b563fc48b08512a4671f8c2cf5005a00a073a6ffc6ab0d9136fe6df81491bfd48c627784ed064d423e2c986bd225211f423c85ed20350afe15f80da995f10fc6574c818a62320210bc1d516d6043c10b82150a2e423a917c53120c90446088865d202d040e0278102a25313ac894522d8ace1b2236dc6db0fc52d0e4a784ad168548ae25a84a912a548a62b38746a44f10042105225825212f4911c43f0935488632786d0a1c3438423e521f8d5e159c832921d8f1a1b2227ac56309e9486e27784ed065548662568b18a42f10fc25d847ca42b0bfc520521389961a1a895c4bb0c820f4c84a4669887e44aa320c4e90b2210fc25d86690c8140b62c8902ca1cb0fd427f4ca1825e3282757ceaf21c948463d787fca1cb12b4872520f821e4394757c517091912de21f84b7220519063208eaea03717547c8901aa1d710e408790eaa3831d6c5b587c90fc64702841c4a9210605ea80cc51f03864062906c2790cb20be2206c40d0a4d44262b49108a18b0c54862802c89f3064427c520b81ba47f2904c019005206aa903c19121f1101620290169eaf17b47ab52059b2a47ee8fd83b8a407014c0d94fd985d61a1a13dc3051fb209ea900c79d0ee92f1e20188350fc6075487446bb873a1aec5e3431b8f420ef20cfc19f063547fe15a82f49b5f36bc7ae4059834a0162814d0291fed47f60b581730216128424451fb8f421ddc82151f98ad247da430c3a110c147de3ab83b8a3e336c418b51ef83d61db28f3c29314b5478e12a825306ed476e0858170a1e304a487851d98c920b7a8ebd15f1ff1470e20184a3084146ce17d806f0511467e63a802ca32717b47f9515f830e41d28acc7cb0ebe08427d4c4bd1f51437e21c90dea2a344bc8a54bfd8ada2ff2804c567201132062b38c80a25b0194016431b83fa0c6a891c46d21f9443e269847a8e2305dc38850fb875a1e527d0cff916191e561c38fa08b5b177c1304319863216b413047118e221e52876cf590891439e0568172a1b70e1c8b8405987de3d9c8cd91b500b142be25190faa14b1c2c490509187ce10d21f9c3f317e9420e86d87e6a0cb159c2ce4f9d849a3e741584fd38ae23f4a806c10f0872443c1044fc98802439a7d3c2b505b53e8615a91aa9f1f12948484f5f8872363a081c2c502053b662f683f68c5f18bc2244eb5894e3df2757cf910abd385615583669c1f3ef416f4d8f894e122225fc407097e10ba138c3d304e135fe2588fa69afb19bc3434bfd83262ff26b5c3a116550436124805f0219143621c81d50fae14348034d2d820a0a22675c5b919d51fb62e885cd07aa1fb236dcdab0db534ae02b90ec8e6b1cd40aa4d27868e014c13a4d2380a632fa68fcfef22ad346e0be83289a33164433e4d17881e149a68ac24f04a60b5a687c26305bd33d62f7827499df189c3284ceb8b861942671c0530361336614182a899ab043c2444cd380ca02c259fc6af0d562cfa668c5bd0b961942667c40b0865332625291be997f17bc13b4103819e040a15dc2bb06f932f631982dc996f3f8421a4cb3898e126a657c40f093d32a615a82f6994304d40164c998f1a3e2a64ac26b05bd324631e85d48b3301e42cc4c8f918223140164c8780d202d2314c55f0c5219ec2244959895e2562640d04b200a465a513cf6703cd21861ce8aee8e7b1cf44308a2698f303c407b802c98eb0684841431b8636061219bc33722bd06160df818498d7048420590ee98c3131c8574c4f82de1a0c17d4861873a313a42fc85f10c200b2049c85910ae00b2048c0910002024a62fc86d10e200b262dc3ab2315315e1cf89e098a713142d3456b8ad64562627c39f1445312e14d9122988f0a548eb4a7b8d3a29ea412c69d104921fe0f5887e84bb164c6024107819e041a123c24704b9310e2948563214908c60e08230987306548964c358d560e843fa4c33893a126c207919e846308c48064c2f8952100c24344938abe035c249406b80d6109c2094c2b8f2614fc6c24c2383f6165435b85810abd30760fd8224981b10e48e94c0589d60f4c2934c018252136a5fec69d1af92fd62bb8ff28fdb1b0c2af428f9ad60a3c3f68eaf053235fa5f8c3a317db1b5c28c821297d3020c2cc41b589a606d2478c3d107a63d7a476c4a1173e06d4475c8eb094a12bc47648eb91e212a447541b587a20f540da4be187a20f4c055842e97b7)))) (q (q (q (ReplayFast.packedGroup 6 0x1f943f781d50eee1ea41038fe7040607a429e8aeb18ea1adc8e9902d163142d64ee8569042625241aa8ab70a523d740ca87e50eee18447f3820320b22bac06e80e307ae2a4c587838b21b112563398213076a1bc4120421393ba19cc1aa8ab707d22cbc3788b270ad212541178a1f074207ac61c8b212016061c83a874b0eee2dac3f282130a16167224ac9dd0ce61bc459383e9165e15a424a8a1f211f0e8438283b8892b277433986f1164e0fa4597856924fa2bac0f8839f0d6212540c3820720fb1d2c3bb8dab0fca1b5c284859ca0bb07ec0e0822f044d415e3788b26a01b165c37f4fbf83823e161d590be8ceb19d425a8b049d4b055417f8a4e978f49f457547eb8de22cb23c9c6fd164d19d625992191eee2c3a339c35915f519c60c3902e87d30fa43768afa892b41ac582852f045e070433889dc87d327743758b270ad21e4c0e083e90942167c3f28777092a25241178f8515d63f9c0c3906b160a14bc338d0571d49125633989dd0dd62c9c2b483e909421fac2cf43e993ba1bac5938569092a2bac1f4879303820ebc85f810b1f0a252433881530ce70bfc1ad8a4e87d31e4c7c2894903820ebc85f81fb1182231425a9219160a04b409983e909662c3a1f4c4070b2610fc25b86730cea41f42a284ef203600b41f480a5085d054e0a9859e8ce31e4c0e0849515d60ebc85f810b1f0a25240fd89dd0dd62c9c06e80e3161e2f1c596910520ba19643f187ef03aa1ea433883bd12921e4c17f814924ae293c0038b19015e40342464671918212d490c8b05087e19c433a907d0a8a423a5e3d0c71525125624a8bc698eb042c09f8fbf045912564ee81f10dd62c9c2b485870f260704357849520ba1f8c3f287771046452c83b86c901ba061c3198ff7164213943eb843708aa31d282ec8c120ca085c7ae852f16422c14274907d1632486425290b5129112563758b270f2607042c985450a96149c24a8949045e417224ac4010a9615241d886e3045a196408584951632486489f9244a01b100c582500983d6038c253900c8f271e4c3758b268f271bb43c94c7588fa2c3a3c9c9dd143e15a40f588c115f61e4c0c39009073649a4882867b163231d44a482070eee1f947ae859f02f62c842528b05216b42d45875009830e27742b481eb040e1d2c3bb8b6b0fca445c2859065178d1e4e3c98bc78dca2cb23c9c9dd143e07ac5e385290f260d5455b4ff589e61b1a5e3cafb13ba287c2b481eb178e25248fb8c7593ba15a41cd9269220a1af48044bc7964227742b481eb11822314942839b24d24a0488286590cf62c647fc8503161e129410b8bc70fca2c143bb80ab07de082463a91991fe94a164ee92838ad207ac8fb528189d20e6c93491050cb219ec58c8ff9161e129410b85930fc60754874840124c549fe0a483bc9b5f36bc92f527d824a316a804ceaf0cf62c625f4c1f520110d5e5f48356a1b3160432790d886af2bec1ab8a4ea4f711b48de525b86823fba7e8c1fb0d7a0ebc1be4e0d8bfe187c92d4e0b9fa20a026a6ce0d1a9a106c7054d3d806e34f293cc57d07ce11da93bc3b1026e1b8c2ac855d093e14941165275a1ea0b9c8c347cd832202243e65071a0e21672939cdb11b4d49c626f84fd09c149be12a8253070149b62768328a4d707041124dc39b8604f46ae5269873a2baa073c41b01cd43b6876855e9f6718647d985a0a03306fc80c46298b261b743145267874207ac3558d950edb14643b641f983f2089215dc02d062a0aea65bc4d9196e0a3a04ac0950156077488a504f8ade413a7c2c22f1f093fee7fd855320f949962ea8f91063a1a42931c1db0a4d49860ea8dab200e145436a5131831e44c2912c57524490de635783789ee707ec7b951078a12441a92fc39f077145ce41886d69ee70eac7b950c7876245ca5f8c4b924451c163cf87050eae36ac28490c696772cec5f887e2a3e314c48f851bf8a3e13bc2a9822d08ee11f402890f4a10714bc20190829f6303d407e802c8fbb12948df90ff0fc51efe1138fb1045916ae1e787dc82eb16ac2d9817504c11ece30c87be8d131a24279825f0f661a82790c32f0666391a763ce7d06c2396a18cc77b1f561e4418c4eb7a2ba09d2717c64908f51c1e00787070511389e00e8015016938867138e211d8e0ccc75b4e279e42389c1988e2e9e430cd41978f20a4bb05046e1424d8d1a09323bac7750f02496e1408005056149668de91bb085d495e1d8867b026e46722c6c3a10b1940862999020a4ab09c4016809b085d494e0fb82248f9b1f3429550eb83aa2dac0f590ea98a713146295251838608bc08f8224a16b02ac2be83e703ae133402c842f034209c407990b480c3018404749ef8ac615942b489eea49f003c2184b798ae615d45bc43cd83d60f320a9d0a302a51c862ee841b01221c841f0524d9f0241da925c4ef09d206ca513c1a5144d1e5e2b880e30f2e452a924c5d90bf21074305524783ca02c2922c4ad042d490e8198bb09ed307ec35e8f691ff949060ea8dab091548f63bb923ca47f1d2c91ed077030e2ec28f0c29b23c148de0829114a44b063c2c6520f8aca12cc2cf50ff8b12159487f50c9824a08b40b68f63038e31e2245c48d091614548644feb8a623faa629c12718a608dc2a3854b093247062928224a34319bc9124535895a44943f1923d0a69) (ReplayFast.packedGroup 6 0x2c3c3388bb0826715bc0c8820481032524109898908422c8421e813301020214041807b0296293c1ab8b2d0d3a0d4c55b4357a0ae084c4c4852d13ba064446188bf096645f4008c56f0eee1844102905903da07bc2f38010826710f42108b2106ae25240998afb0c5a2cb43a286f7164d1d1609b92188c5b084c4c4852d13ba064437e8b270c5a1aac2508213131212d4259921920ca2c14587843f0fc61f9c8818dab0e8619648544133887a1284109898908422c8429689dd032215bc4a48133165a1d148388b268e8b27741098989032207343a087450f971bac597474593ba084c4c4852d032215bc3bb86111046080c82c8dff01ba038c1eb863308f62c3a099c2131312108459089dd032215bc0998aeb1fce1ddc3f286f11b4e2c9a099c3b5087a2774109898908422c840c8835712921bc4593824509664864587812d026610fc61184ef18162e440238c8e887b108459087d3164e10f455b869d0fd510f61ab84210fa62c9c21e86fd15f627740858b21042626240c88949042626240e6874506a61cdc752443d8fa62c9c3de89490426262403d808508422c8429689dd032215bc46188bf087a204c3a087770c2241ec82c85e7227110f64a4821313120214582807b010201e43e98b2708422c8429689dd032215bc1ab810b118622fc28b81b921721f2c3ea905907ae179c25f8b19091210e421e8010a17325243d4875524fe41ee10189dc9027084c4c4901f13b91f4e109898908422c8429689dd032215bc1ab810b1292230c45f859714b2310c85c87e50fce1fbc2f38aeb0eee1d0c39c87d3161e204c06e8a9320f60914867808500f644e689c91a383da081a867c2131312073c0db9000a0f72774109898915d6064462183d7070a4364596869d069e2ada409c15110260204042807b03da07bc00847d393ba084c4c4894908422c8452c87e50eee06443e9442186ae042c210813720f531d625a84b318e941ee1098989164e27744a48b19243249c47f187e70e8641ec0c390cf161e13f458290e1810a0732867c213131227747f187ef0e721f943e087e303aa038c21c8eb51b1e30340a883d708022c1403c842ea0f7084c4c489dd24323f8c3f287c116323fe45878eb51aff0f5c2814465826640ca210cbf51762061c1eb835713ba25242108203062204dc58c44219762061c4ee8213131225240718b0f09fa2c1404284210e9e1d0c0e6442188ca10845754465929227745fa8bb1030e15dc2ca81fb08ca2cb42ba82070a7a25245d889dd01c62c3c27e8b05030e0d5c4a482131312021408581cd0e7e075409b8b19095642ca29dc1a321e90d5e1ab83f320f5119627486b70abe277406e80e315262c3c1c5846508ce43821f9c3f315d614ec3dec6fd15f514ee21087770f421bac92f8b2e884327745d8818720ee1faa1f9cbb1030e2fd41eb857713ba084c4c48949118223140fd853b0406038c58784fd07e62c1458c8533010a12ac20184210f721ef438b91011f0914ee0fd8bf5176201541eb857709d216544a488c1118a1d2c3a787511b561eec3e1831116320fcc587853b09420eac8d1453b93ba038c2b982131312118429d84370abe3dbc35e8b05165e14cc04290cf08412fc610989890802101c58285331afd0fce2bb84e907e62fc48168ea30c023e42188c7510f861d3c3dd82131312277475a8b0f09fa2c14299808509560c4275ac57301c63ad283dc35716421bf457d8213131227743758b2f20f62bac92bcaa5073e44ee3bb8494a0f725244ee82131312064483d8b0f01c644ec101507b8dd62cbc3788b2d0d56277410989890a5a06442b79257075642fc0db901f0e821ddc30888230406416483d86c8a4af169462d513b842626244ee874f0e86407c0db8f848ceb162c2b784e503e22a94358913a86af25245938357164249a44a48b270cea42e457589dd042626242b485310b361f9c3a1824524ae3072934c675164242e457589dd042626242b485310b361f9c3a183a7217e495e0db901ea17327741098989032215a4298906d0b350d5e59389490cea277410989890ad214c42cd87e70e861eec3f2877706ae2bac92b8b0f09fa2c140428ff92172061c83b8b2ca4af277410989890ad214c42cd87e50eee07c48b3462d8dda2cba1abc62d15f60e9c1ab90bea20306dc4ee821313123fcc7fb83d7030e073c865808518e9431e27e8b04a16b151c2ac8ff706fa03648194a7da0663fda339c57f0abd0d5e59381b7129219d44ee856904260d5c4c4462d964e252433a89dd042626242b485310b361f943bb83b5048a18b462d8aea8c5b27740f88fe722ce061c1f4cff9161d084e1f48673076a084c31686fe90ff07ac61a462d8c5a084c596867307d22cbc4ee823324ce287a316c62d216a2c82316c3e9165e084c59686ab0ce627742ba8355156e361434e850910fe29f450f839b073e18b457550b58ce60fa45978213165a277485a8aeb24ce3dfc50f50b5873e48f424ac7a10771084e82b89dd042625242b490b5164212543fb920f18eb2c1427e8b0e892b42d459089dd0ad212543f287772016061c83a8fe7143e3dfc5754495892a08cc59390b5164227741098949239e402c1eb818718ea2c3c90784b3220131d624a8233164e42d4590900b030e15fc274867313ba15a40e08213129213f458287f70fc6)) (q (ReplayFast.packedGroup 6 0xea4575839b247a45ca20fc1bb03d60e843ae43a9824a40748cd8f6702d501fe5968b2700fe084c4c489dd0a6241943f1857d161e152c2a485870aea107c1d48b2f0dda2bec549927307361b8c32c87950cf62bac58c81f10d5e129428643a9842626244ee854b087a2bec1d48a1f209a419c1cd8aeb0f2a2a4a1d4c3a9010110f6109898913ba3fac43f8a9315d6287c1d58794883f084c4c489dd0a6241943f2877701022adc0c7913120ea2bac50f83ab024a08b41d3c1b7228d0e0e2ba8fd30c662a4c1c382df01ba408a03fc213131227745938b2d0a6241943f2877700fe2bac54c907680ff084c4c489dd164e2cb429890650fca1ddc03f8a1f03d64134407839b156e2a4c1c38ff7030e201c06e90db0682454a03fc213164e2cb403f84e901022304462859503f60eac1c1855f0d7a0e9c7fb8ff3024a01547b181aa874f3fdc0d4901d046a1bfa1c1c3ab03f6020446088c50ab20e0c7fb843d003a036485a833f07010e0e2ac81fb042626244ee853120ca1f944118777161e15d40408ab7031e080c82186c91526116c8d78ff71fe601540d5802302f2107c3178127045a0e6c1d38382883f084c4c4837f07020e141cd8383a3e22bea03fc21313122c9c29889dd165a15d446188bf070610dc21f8b1908ca2adc0c784b90fc61f943f381d50eee208c3dd880f0406410c0f681ef0d8e1b2434d869509fa3fcc58283d70952100c6179083083e185403f80310bee405a25cc2131312369c4ee44658706110c2ad821313122c9c2988b2d20ca1f943bb8465143e3fe48af89dc88cb084c4c489dd164e2cb429890650fca1ddc04088c1118a3fe40c3843d20ee2bac1d3909c887b06a481990a1023e08b2210c1fb0abd0ede13191528707084c4c489dd164e2cb429890650fca1ddc1c18f8320850e0e7c189dd165a15d41098989164e14c483287e5104613f458286c90c661ddc3f181d509d2020446088c520ee080c103907515d603740f4853d143e11fc23e859507ea12f42af8b190d7a474c37f810b074e08d47c640df8ade13e2040c08113ba084c4c48421164e037c590856f0a5a13e440f87cf0a7e209c36387ea81bf0edc55b8421164e1bf410980df0942184c11d8577118223141c18ff68843037c04089dd042626244a485690a62369c3f2861109f231d459043e98f9e14fc84b43b781be277410989891292063c1898afb07d2080c0a584210e861f9c1db4421842626244ee818f03990fce1f3842c87d3084c4c489dd0eee1f941dbcda70f250c4e0c7831304061d3c3bb87430f4207340a783bc862705340a58311877a40f40e640df86222bec096808113ba084c4c489490de21bac5968b2f0aea41cc414882b0ea60c4c3d483e9156e0edc10182071fce038407180df03da2bac5498b0f070e07345498ab70426262446188bf010a020c03d8b05149e1e3c26482630ec2096476043e9831e080c93f81cc876f084c4c489dd030e06445d88b2087070fcc0d4853a86231bf4096c08113ba084c4c48949164e15a42988fe30fca184427c8b2106222c3c0968ab7031e431c7f187e70e864382096c3b708420204109898913ba2c9c2b485311fc61f9430884f916420c44587857d0fce1d0c3bb89491182231421e8aeb07060e9c1f491011e7e42fc938812d08c90fa65938213131227747f187e5010215a4298861109f22c8418883e8887b27742b481f11f06081a1dbc4210102084c4c489dd164e15a47f187e51046252457d8245076e2adc21e84b915d62a4c1c88f8b165912e61c38a92876f084c4c489dd1fc61fbc3d487e70e861f943bb85310ad2063c5c6820315d607440e68149036e442c1db443d842609140408e8888430c445878213131227745938fe30fce1d0c3f18b6b1292287c0dd81eb223a084458c810b1eee4084582435782163e12188cb270102084c4c489dd0ad214c47f187e50c2213e4590894901c61f043bb83110a7a3d6c1eb8503030e080a188d16713b902064ee8213131225240408a1f037607ac1ab843d06222c9c2b48fe30fc61f945b58777206a0842188c9490426262421e8085160a01e41ab8081143e0c44587842120f10c464ee81eb04262624071831116420644296881502660f5c3a584bf21d62c62188c9dd01c615cc0f58213131206ec5fa8bb107ae061c865902f0eb21d4418882110f862c640858461086e3dba21ec35713ba020450f81eb042626240dd8949087a2c8425c8b0f0ae6038c3168bf517620f5c0c390cb205e1d643dc87410ea20c4410881cf0f862c64085853308c22fc458284371ed918b64a489dd09722c3c071857306ae020450f81eb0426262459390451fc512e64a48081143e0d5c21e8b21042626240dd84fd160a14cc25c8f83039d12e64a48081143e0d5c21e8b2109fa27740f58213131206ec39f874316d61f9c88e82111fc62c640858b271d4612e45d8840f217a001a21ec9dd03d6084c4c481bb0ade064429681cf0e7e1d043a18b6b0eee18443f3911d026640bc82c8fe31632037458783d7164e10fc2bc84b908f10d5e4ee8081143e07ac1098989037625241ab843d1642064429681cf0e7e1d045b5877704220504099443d92920204250821318ea2c9c2bb85a708431bf411d435793ba07ac1098989037602140a58145160a08443ac877702662c8463a84fd164e) (ReplayFast.packedGroup 6 0x452c83b86c9007203040748723140503e645e8827003600ac013802118be209c07c876507a210f4467825d036e36345b587e31eba158c45f91cf0dce23e22b1c569102510f61ce88270eca2cec89087d90ac610f23b2c6af0ace1d94462839d03ea1fd446748c5803600ac013802118bd1d9612e81b7003600ac013802118be0e743b2484b82f6212c2cf40f981f22122425c84b09422e7a461c4a521fe1f8c10b48c18ad2158c40948bf915a05ec477859f094212b43ec8be112c1209e07c8849100f16540e08c048fd7070412e47d9915a12a425088ed173e23ba21ec3d111f2473c47f40f9900e03e445643df873e0f7c21e8712899f13645cf40f98fd603e426786d70fb23fac40a46d787a223ec8e7890286cb1f8c6d5879903e20e7c1b283670db21b5c060861f0d4a3e7240ac3d11029133e92b88ce81f3133c3ec801b0056009c010809307a215d407c8d3f11691f663ec88b4899f006c01580270042024c357856d09ca16240f88aa503221d2c3aa87d7105610e4364863301f20f441ea88a90af211dc2678010902b23f48e788f290270f4400d802b004e008442f91cf10cd201e40386eb0fd606442b780f8900f22d41e885030dd6061c1e88ff30ac203e600d802b004e008445e80f901251fae00d802b004e008404947d987a22fd23eacfe520951f4e35b87ce8fa314b45fe47cf8b2a07ec89447cd841205440f490d48f97190c64847c98f3a1e023dec5db0836097a3dcc46d02011e4e1a38f5305ad1d7e09f8d328ebb4194284909e8eb3465413a47538de22a52188c18f06211d3e2ad84768c831904907474581c6483c7c08202834f069c281474185fe0ef239fc1a71ff11cd60e0822f2001142e2ce850b1b191bde0e0812504491b6e09b8c5a8bf70e842fd40c38df2030a345c7d90d9119c629990128c9729fc91b46419f02459a316c0cb1ea5084610887e30a16166a30dc4cd08f9183602381b08c0315f432045fb8ade32ba2b9c5732011168e0428735204116361b58339064915ae0318b75022a1cc43b9453b8bf214ea2a0c5f70c1612f43fd453b8c1647cc5ba452b8496031402e878e8a370d7c195425f8082097a289c06703ba02c2288c5f900c6382a27cc177177513162fc8e0a897f47cc30644bd9fd2092225cce9d08363a52232c6851cd5117e20a80b2888f43d440d443d8a22143c3ae43df90621d6435885131b190ea61228241038242fa1c1d0a10a4d06e620184ab0919048e85187c880ff064482c40118022061c03f89dd042626240c8900b1641030e378807e802301fc82b8213131227742cb80c315f6048c57581b9165e020450f81fb00222adc8a38fed040b06dc063c39b0f7d02061d0904c802301fc0088b210186048c57591cf07ae402c0d4857f21e618cc57d80c7042626244ee8da70fca1f0435b84e90ad2020446088c50abe119c21b8b0f2232117c2528b19088e40cc04c907e8247084c4c489dd0ad203e68978fe68023084c4c489dd1f0e084c4c489dd00221f9c6d340118426262429889dd0ad202043e7905907ae004458c8383039e01e407c8b05080e130c21740f993ba15a410989890a6241641eb807f01022304462852b08322c3c7f18581097a10fc3f2812308f21ddc06e80f901e60814403802d03e2287c2778c2315d50e0e2c889dd0ad2084c4c4853120b20f5c03f8081118223140dd8a1f024e0e0c582852b161e160425e843f09361264091847908ee180428e80f901e6192c35a90110abd0e0e0408213131206ec50f81b71ff508e636d8da681871bcc03f4011870627741098989203e084c4c489dd1b4e1f943bb85690a621f3c82c8011007a080a008c213131206f43f287cf0ad627742b4853120b20f5c58283a90bce01fc04088c3117e030c5878011099a037423d864f152506e6372807e818712943f287770fc60754109898913ba145c0dc81bd21d2122406182388753084c4c489dd00fe020429e843708722c3c2c084cd08f203748978132870727742b48213131212a47f187e50eee3e94109898913ba12a47f187e50eee1f8c0ea84030ad214c43e7905907be15ac2f38c2f23a60e0c06191a30471030e05f80c3026508e627289dd0ad2161c040813b0426262446188bf0e121cbc11c843d202e1a2c1d4443d8ad2161c30d83a98fae07ac08a42398a62161c2fd81150376146a03fc0810276084c4c489dd118622fc596857500fe2c840c8852d04722c9c83287e30fca1f9c0ea87770c22208c3a1904320ea081c10190590d9214f40f681ef01ba00f41eb863308ba2c3c23d84bd099a2c6458291d307061c243978114870701740de81ce84731ef4596807f164208e42bc8b0f07061bac5978213131227740c885750102163450f8c53163210e433a8bc68707168c11ccb2d01021bf457d8239046e10f211cc9dd165a0204109898900fe2c842968c2b156e06443758f990b4e13445978b050942131458787cd163214ac1ec8439149e1f443ea87cf0cea1f0c3aa882715d62a4c131838280ff01fc5968081075208e411b8afb087b287c3e5926713b90ea603f8b2d0dfa1bac57d8b2f010213445878613098a2c6421c86ab0b1627742ba821313120ea4287843d15d649f450f81eb074215043af8aa8887b15d40f887d7247d0ea635585770102084c4c489dd1182231420f8a1f24fa))) (q (q (ReplayFast.packedGroup 6 0x16ce279845d153d0d1627484ef068a078c30644bd897a31fa1ecc1e51861096e65d83d904b632c21ecc32d0662219212dc5e9193e21f412d87630f0a1dac3f087150ece24bc6528877152a1b3c65a84e90c6e18ec2d885b30896182c351841507b232ac87e90b117962e740a4830490ef1b1443b487d853632c243bcca5079232c414d8a4106a60e6243ac415083610746559123195921ce02e8143011921a62d4860890cf0134925485f90be30c2432d2311945218e02284eb09de032c896485f89d213bc0ef81ac90bb4804330485b98321dcc398811690b33ef47f94853896a2d9a428c61f14b63f0c158431799aa0c5a382c3a10e091fae1d78f688e4300dc390479789661e5a021c0430fd500ce0188032847314a411c484f8aea37fa03fc52d00fd13e619984f8909b01e469e415b82b649ea06fc52d01bd097e2f3825e909715a45bc484185a62f52317c0d90c5d20fe2be8d748223196c08845898afa44aa286c5890a1920be30c882e907b03ec8ec48398a62412a416c0ad234d0d261a480530355209e0f282a88247048c3fb48078382472c80e47eb8bd6446c12347d980a211d421991188fa717946b947a387de0fac2c146f58afa43922e6c5cd0dea3acc14a8ecc8deb0a441468f188b9b3bac76b829b1d59089e2ca855f0a3e089a2e3c06314ae096228acfe11fe50f362b483cc86cb15a41b28a1b224215e21b2c3650a2a25142b4875b164a173458a84ad0b8e167a2e6c5690eb62c94358839f20fa04dc1b28515128a07c48b38b0b1eee2c0491c85c78fde1ea492f43659b4e15a43f28777206207c41048fe703120d942bcc75b164914564c281f10ad2145450d8563873a47da28ad06f0fda2c92268c67b24ed0d963588364899f1924269868687bf044c7cd42398322429a109c1c10fb104b62bf87d2816702cc00d802b004e008437c8c8e816702cc45e40f9905a1e8a059c213016603e437488ce81f3158c0fd88cf0af2220a059c0f9113202cc0968213115222b4267873507560494424885907be085411c44cf873612942b283d10e6a04944248859210e1f943bb83df06ae14fc35588131196473c45a43df8cb220fa1e5d2412465085625285650a1214542cd87e9200d084e008801b0056009c0108c5f0df61ba445088cf016604b426788a50742133c47588350fc636ac1098519213e1bbc4654213906a1f8c5b5801b0056009c0109117012506d629790af03aa1342096c0b301f222b40138021107206d409c812d042608543748659115a12b429a887310ea21dc3558356842b12b44628215073621f417d82b511310d5e2b284391066498436a87e30a12166a109c6ef025b22b441c84ad0b2e04b20dac0b3036a084c1ab86f311fd0d5e0da86f5119508c61d48c5a842702cc2b188ad1072165c00d8027046204041ab84df115212b42cb8f730426038c42842139b96084c12243578dde08c605988cb036b158c36281b50b2e137c4568839095a08c4441835710ba1bfa1abc3851d0108c60da801b004e08c408086c50b7e173432883cb2306220a118c2310b2e0912118c6c5036a165c3f582310dfd06d645680f9107206d42b384ad0dd2167c3f181d511520d5c42488cf095a159c2cf84390fc607541e883d30d56498443e8659056a0eac17d810b181a363c45285170b3210c21abc8ad095a171c01081c106ae30348ba8659075621f445282b511e20a2417b41b58ace234441e87e50eee1f04411885b07a2038c75a9167040614fc0c386c709e6140c46940b3816606d441c40b3816622b42b1880707be233c25682150742228437d821287bf165c35e83df1d5d201e0108027100e006c0158c5e8167212442088ad104e06d400d802b035a008405984ad0b2e009c09688a5012622d404281911aa21bec12248419082004241ec4ad07a2491441e484189962e7a41eca5911aa473c469456381f222620dac0f91132006c01580270042024c2b188cb036a00422b1c5630eb620f4008483f85f60ad443e483d919e21fc37d88a08ac7158c46243b7870e0eda413c3d10f9f15f47f9475b8dd200422bcc2b5075a1af42c983d50ba213ac015855f0f2a209a2b1d27d07aa13ac61181fb0b2e08bc11a85630d7a0ebc3e7857d0f7e06dc465801b0056009c0108579107a217c53d885121f6214a2bcc579109a14a4615883f21f621022bcc8210322063c44090fb1121158e2b183d509d6308c11a900c8ac71ba41e8822f0b2e0f7c1ea84eb184622b43ad910f0c66158c42587e50eee208c4658dff0d92213c2bc90429097369c42545638b2e0f7c433856310d2085c355921c8eb708bc00d802b004e008406e88490126369c3f287770406061c0c88ff91169084680187e4821f15a40f584ad021e1d6c892821090bb1af43e783af03f617440158795056a209e1938380902b061c3a248138ad240da3f6c22f03821fb23fad12f15491fb61d891688fb308bc8b447658d5e230a391c4d301f638ba373c4cb0c9249e22bcc3d1030e064428188fa8ac712a442e84cf10c913463f18cc881f303e4450843d8df600421efc3df10c615d42b7881487bf159c4604201846e134207cc20101f21bc4465420181f2209c46288ad06be006c01580270042080404985750dd61abc362858f03ea0d7c2c484eb0fda233c2bc83df087222a212ec6af0aea) (ReplayFast.packedGroup 6 0x31f2074c33b18c900ce1378175182a335c01c80c104ae1da4394803307fe03b40728c3717de112c09d814d19ba1a0c12d40338072030412b87690e5213a428e803306c633740a680e90896116c6708f571db2012c2194363806603041a1832d0d060d8c1df86210bda47441c88654877f318c7d98ce086c7318c225846b19c2179430c8fad0b4100ce1a18c6300720cb466d85eb04c21d843b487b50e3e00cc67343618d024742019c3cf186e00e427484f307ca038c22c894519ba05a40b08ba117de0a642958189006509fe28d82ac84df09bc0ba80c1065a00e413f833b067233fc6328d0316d217a4532427f8182339466b8b690ef63eac12bc32d0686318c12b8ce684df05d4060832d182a30945b4833b0ef6303c6138fab0789095e2f4826082eb0304196817506c209bc01d82571836309c2f482610ec23ee45b48c2505de3044146827f05e62f7212bc26f00760304196825716d21dec7d5825904c20a6c18cc5e91a51095e0bb826f007605d41b080c104960cb42b5825719fe344464d83bf051a47b413f8761180e3ee48b585b518a21e3c111805f177a07940ae823a84af0d841b1835f0b5200ec2d9817704ae0aac06e8481190a0b5c6748c3d07860c62240c4811a260bcc60444818076030419691ed0ec61e143b587e10ec23ee40bb824b0bd212048b585b50b621e3c02f85f517ee31045d583c703ca057486b8d07029a0c122fac2f30c122ffa2d9c28d0903120464445a98b520a6c1468c928b5305dc19691ed04fe1d843a4824d193915ae0bb826f007605d41b0832d0b5215ac68945a984de0bbc0bb803b065a34bc2b5c5e917260982240c2f317cd0d16111823e84df030413783450ad6187c5b4877b0efe1ca406082ab0496037427483430542305c681803902ee12046768d2b1f5e112c16e80e908d6053467944818d1a0f3c2f3870f1f4617d4240456b82ea0d841a18ce905de33fa1a2c26f02ea0d841968c0f18fa1a34634817701820bbc63d8a6316d109be0ba836106be03041a28c5918ca303c63483bf18fa15ac63d861f16d217fc3bf87810e621e74614826f07661b4c32f456b8d1a05dc1b08c69065a298c2b5426f841e088c1378be28ad745ac2da85a90ede31cc14a8a490ad516a601c80c104961fcc031856b85e62f8a27cc29518e50d160ba836106c60d7c1a18c1719d205dc1a283c318790d161a18c850072030415583450cb22da43bd870b23ce12f461e8049054e079439d82f8868b33a412782ab01ba13b42758cff063209b416e86210baa33dc2fa82950dc203041d982f3041e2fcc09f856a863333fc67480c104962a1c37083b305e6083c5f9813f00c60ee408a879f0e5e36ac38486d9110909be09f8063022905d6060817506320d0c60b826f1a050c6660782ad18fa1dec3c884f882eb03041968257007605d40bb834482eb05d418c82b2868b03041968c0f0076309c2f48261068a1d8225ec343174d0d167dc82ac84df13e4386877d055906c606e854507ae154c23f84e9177216cc5c7419b827e2f7a0c9c19b18ba064c0248ca50aa613b427484ef0a8a06c4655826f179632ec1a28343054e304c67a84f3196a11fc22e8ad506660c9c651427780920a9c923426f833631746528343033631740c98ca5054e09ba0d8c19b18ba32942f881b1059e0d0c88f41b189d2066c62e8fbb032610ac6958ca50aa6151423e82d10686403a0c9cca5193e066c62e8b9d0686064c0e58cb1097a0a7c13b82d1179632d40a481b119560d6c7f041b188ba1c820c9c19b18ba32941a18b9d193e32c414f82771796052425e82d1196a17640c98cab0836456422e87b5101620042d4860a8327066c62e855309d213bc2a28d2b1f76015c23e81b1099613346098907126e064c4a244bd996209dc0cd8c5d194a0d0c5ce851d201e32ac218841b0c1a348c65d84bd182518366558bcb0aa6151465a847f153512f65ce819b18ba32941a1900f1956106c64f829f09d213cc3de8a6b0f5a0a8425e4277993e2e7414f819b18ba32941a1804f059e1834137886704ee403c1508c130bae32ec6558c7f0f7a17e4908860a8ecf112c695473b82ba334a351c4e90a3a10c4219846d1a5518ee27484ef2405066e0cd86a31825066e0cd8cba84b716948bd419b8c76066c12d815d18610f660258f5684b7066c01f8cb10bbe0cd413087690f6a18ec12d8cab04be105c65681691861096e31d825b0aae154c27584ef00961cec63f825100d231e484c419b807e32c42ef833504c2066c65583d918fe1cee65885f9052218ec025876b0fc21d847f4825b04ae13a453a8beb0e760ff420a819c8e7717042f6886305b50f6631d804b054a01a41ec80b0833b177c14884688337096c01f8cb10bbe0cd413087690f6a1d9c39d87611fd218ec12b84ed09d213bc27983e504be251420a819d05160a9463f85f914ea2fac42f90d3008a2f2c071819b02ee328c193833905ad217e31d82a504ae209c618419d889613a44a280b91c4e072c0ce80e322f22f2a351c63b008e217a31dcc9f173a00d414c863b0ec61e143518cad029e0c12351cb9d10ca1a8c6584865973a32c414c80350c761da438f887317d61dac3f087611fd2177c8448cb905e2092463f46a384b6095c30682db09d2105420d8cab08d63b6231dcd730bd232ea306c4e910e9)) (q (ReplayFast.packedGroup 6 0x27344bb8ac315922b049038ac68ea7131c6be4749895e20d2390c127098e1c84397c3ab0e5d1cee1dc87a71fe227bc6d9859f15a212bc56a472f8cde4672390c7210dde0e52394c53120e11c8611a87118cde049c263849b1006156c8e0470d83c63fda384cba305e91bb602f85f923011b1e35b837e8c570f5431546ad88360432339c62705ed19563988788892f0f4c1ea8497016518ae1e981b30165189e33780b30c55187630e82950526350230ecd35053e376230bc6171bf20a7c6a24617852a0a4c6a7460d9a6e375414b8de08beb13a433941b3898e1262014c019005206ca2f9d0f51f1917be0938cb28bb7077c2e3c047035516d60a781431b7d16ce01191c88b630ddc8b6837c8b5b1adc2d4c5812441168605e8a508ad71adc1c490c4897b17847e540bd817a27fa12ec45504b902f625e89b5149a290c05e86ed14a512f65268567148612f4522456387f6140a295c6ad0c2e1b220e6c6bd070101f61018207039a00c40f781ed010601f47cd44f98ad241b47ae44bd83ea158a240c575213511f623e8147029e350a23ecd5d028a37c2239ce6b1aca05246e544598bbe0a746b9410d852e00c408643ff8bde0b4423943f182861ecc8a68304878f3b1c73943c584a2094c17b4013802643421e1c4fd15e50f0600a90ba877f078471043978ff21dd21b1cf8102ed08362b4820c856319b4008424d802e02d20bbc5690fed03260f885670b0e1ddc3cd88230e26459c1b386c70d92187406482b10bc23e7a01cc17700721c4412643438bb2185487186088673409c0f34233934a08cc4e0430783c23fda139c5750a921ddc814426f8bde0aa212dc2971e0d096676d8f01052a3ca2113c4ef24d906c61d590f682eb1ac41cf803b8772365488387a680670c1c139822707820efc19681b104de00ec19c82590ec61e143b5871502ea13a401985a503360c140a4813f1716300c60385e50c2a096c8f48bf908960d0a0cdc22302c20902019c17503620cb4137803b067209643b187850066064c3b58715077e0c1412984eb09de05240cd8b91189a314406a80650bca00b412d804b18890c1e0198193044e0b9c19681b104de00ec19c82590ec61e14182814d027e2fea113c3bf065a06c4137803b067209643b587e102ea089c6868d110bca3f74684422784e60d8c1838175077e0cb40d8826f00760ce412c876b0fc200cc0c9838d072e0e3415c80dd0aaa1b8c12985570aa613b427584ef0a3a147c2a283550e7a1efc1168227026e43d409286f905c61694303847d0baa175c2f983f112be34747ee8d20872f0d4c5224363860e05d42aa86e304e606c452083630aae15542a9851f0a8a0f241a88a870e7a08b41138125072e1b143a9824486c706c41838175077e09cc196826f00760ce412c876b0e2a343468885e50c2a18dc3628362860f09cc0d88387060d0efe13981b10066064c165830686c70f241cb4273836209bc019819306a609cc520433984de05d463981b10066064c19c8c6518f617dc27482cb18ee176430a86090ffa1f843f8878b04b618e41828c6d0896116c0a48c6f172a0d0e21590b0867306c4183c353148109fe09f830484df0c1c1a181b102ea00cc0c9851d04de09fa183c343036205d4019819314820b1c13fc4e919f633fc67b86150bee176430487fd0fe2096c31c876719d909be8d2836284c3178c12d41b1836209bc0d8829504fd06c613081b101ba154c2748545060e0ce46958fbb08fa324c215829f17310ce60d88307192e30440ba8c9b191a178c22e825b10121ec41f28c9c860f09840d881750066064c28e860706c509860d88c590536324a12dc61508ba18e20d8c1b104c200e40ba803303260ce412d85570aaa147c1718be305c204fc1ff86e318d208b439489c90f120ad439e830684b700e4196829b04b61da439483ff05c62ffa19cc1b1077e098401c81750066064c19683c305360ce466f825b176634a21e1c31918520f1c0f28c7b0aae15542a984e90a3a147c171849f17c60b84371822d18d208ec11f81690df231bc4b88485056a2cd451d43bf8362319414d8cf686330c6414d829917690c665ca829f18e509ce27684ef056a35e20d8c28b04e6281c019819304e60d8c1458319174e2efc1618faf03622eba1b1c25309da13ac31385ef0ba909ce1398319853e09fe1a18cf684e712f42dc828b0066064c12984eb09de01240348ba904e509861308343182d0986607829b184105d6019819304fe05d46078261051a0c62130c033032609fc01d8175181e09845ee832d04b21d847f48be506330b94608426180660bac0c941758066064c175827f007600cc0c9817504c20cb419c82e5193a320c5db8c5882eb09fc01d817504df0a3427c4175865a05d41378c650b8e2fca137c32d04de171c639426f86720cb41374175865a17e418c833902ea09be5f18bef18122ecc12c417582ea17e453a876f0ec64784631826f18f90c666328bf304b22a0453a427f86860cec0198193065a0bac1728cd71a06305c67b8bf3190a09be0bb829514923edc126426185ca321212bc5f90c1103a61c38a86806700cc19c803304ae03a212dc5ad0632098212bc033067200cc13782ab065a155c2aa82570ef63eac8f6828d24360df41778c8484af00cc06084ed09de09fa01dc03b0072303a0bac5df0bb6) (ReplayFast.packedGroup 6 0x14a42b78fbf11aa042c5c08733095a2dec2cd8c4302461fbc1eb80df0e72132c893815487d3258c43b893886370d5403d430f896612b4584423987560e1c47591e30d5243d436486330e2d081639a807a81f3183c8bf809081bf2dc4569887716dd01ee00886f900221bbc3ad80f9040a037c03d88c51eba1f94411856f0e8e1a4c42786ab0eee1f8c294858b09ca25ec423884303e20e7c8a587130a5636b422a831a80f71d6c00880f9040a037c46282390ade3d743f2861100fe179c1eb83cf0eee2a940c888230fc607543f78529109e204c101845d0a7a0374319889515c6443c23d893b0976132c03d8ae515c2202c617865b0c71037e3ad80f9040a037c4ce92571679037e4c380df0d2614b42c5856f09ca2ba445d88b703e20e7c552867509ee1d2c3aa8dab10561142102c481131903e6008875b07d21e4c187898b03f62ca41da8ab901f208148a3430f861e261c43b8974861f1e4c35584f1035e0d7c2b783b5032214b43e88ab520ca1f943bb86111046080c03f884f01ba0f5c22e8633105e1f541228e17061e38423ead10f155d1e4e598879312f221dc4cf47938a5a30ac55d43e980220ed445881c50a4a0eac0fd87d5048a08c4095813701660fa440182b521b60e1c12a837d21ea1aa43c9833b0e2e0b5c319868524b226548b7898b130e24144c184ad062d1f561da88b1024a18ac38783e88e2f0ad41c3826b05b11c3e1d590db070e095443a40f9832248141dc851901f11a9e1cf893a89032cac3fa8aee87d306dc4b7914115210c6e35384bc839f120417f831a81bf15bc40f83e901bd06f63ea8a2280f71c5c3aa8207040607bc0f680e10e1e06f403d81ce8903065424048ed873e2aaa475c1fb0756455246ac1371f7d234e441894691a321dc55d48cba1ea3efa228d09f109e14ac3538451097923165948f5d0fca1ddc4c58aa515d91cc63988114918715bc34e9063226521d615a81fb024a1cd41d588b11ec60bd41be82fb038e21d43018f9091832aec55a887d90fe21f245fc3b50dfd22c60fd83ab0f7d14fe7ae87e510461f042b788b10e8a3ad429f8ff489031a7424048b3a36632a2458c4b301c62e6a456c5ed086922a67b18326914b0ec42689187016617ca448c3af03f60e02442c01f037e445233bc67b016619da441c93110ee252a440c54b044921f65948c39157121e650e8a0b144221de0ca918490eb31e45004867824e3ea2249c5830925217e89d82068fab07ac2b7852d03221f522d2c5a50d0d20d61d782308eaf2b9c1b28b1e8e4710f457b40398f3600e2222c4450c61142e8dc82d8879b0e7c33443a989a603ec117817303c619242698723045e41ac41a418983120ea41b243bb83e215a41ce87570776142c104814d027e0f32285c74b0eee2dac3f2850a906b217c41a486585d605b242fcfd902dd0ea61ac83a8906b3eec16d43a987520d940c447f9810a420a1d4c3a903111cee0f8873b06d10ea61a783a88fe7197430a84bc8f231f8c3f287990eee00e641180388e770aac0c6436586ca2bda1d4c985041a2aca0c4c9d903122b9a1bcc65d097907fe269906081e703cc22181ff02360afa0c4c18906f21e442cb87f90752286c39d8f7306a22a321d4c7f90b2e286c7bf873507560ea408581370e6a251441a83ab038207ec2ca85691072167c3f18a8f03aa0ad43f981cd22c248c432c85270802123458a47f3962a23d447b8adb170e1fcc5c248399ee62a3a41ac4ad16f9200e09b80b307560e1c40191e321e9200e1c3864901fa32523fcc5970dde286c7bf873507560ea41aa813702161cd44a286e90ff22c92400c2a305b51fe659188b3115e2acc58a87f3895a085c3f192410cba196c3f288230d5615a491486c90f7b1a5425e47b59f7224ca3c8c37915ee16b43ad878f964a21fc59145ad8dde00421bcc359031106363bb882304121b2406e8cbc831316b41bc8985069e2b9c298859716162c8c4ec8da70fce1fbc3a187a9031207ec1d587bf031a1cee37f8721151d0f7e07d9182831b07140e381b715ee22c445a818d06a6292a0c6c3bd03a60bfc03c877d128906264ec8da70fca1ddc57b8567115e22cc2988a1b010206ec0f590ad20ea2c9439d8209017e06340c486bd0dc619ec58a8eaf07bd1df6092913d01e6416a39dc39b075a1cea3b3c46d05bd1cee8268a3c8e430e1c15a8fd0870b04dc17d437993b226142d685691b4e1f943bb882316462acc5738379101e063c29f82030d9203743198a8f070a460a2d6cb0b0e422b9c1c485ad151d1c864ec86f3130a0de66d387e70e861f943bb85690b2e2bdc559818f228e49cc41c8207036e0e6c50d81e90f7d00e60f883790aea405483b914b208200e2334c5311b6241922edcf5f0936141c8c7449b9ebe3f247be44218b2a0c9c19192310d1e108211ac4c7024e18ac390905f0e221d4c3c785db0f2208d43be80a10cde126a32bcdf7066a37b224dc127098e05b43158669093630cc22280f70e761bbc32b473b8b7a0c9c7104235898e049c31587530f1e1e443888721046a1cec0b191b68e77094c16b8878846b131c093862b0f1e417c38885db046a314c050816d215619bc334919d093630cc1cd854700a213fc3b3873b15691e46127915b014205b23c7c71120be08d41ae45db8356176c026816c8efb09541278e208ecf))))) (q (q (q (q (ReplayFast.packedGroup 6 0x473c02a83b50afe04b435b81fb024a0eac4588f6324de071c2b591ac83670e240e883b5024a0eac39a88b11ec60d743698525235a151c2be8981117e20b40d9897f130606d432c8f7512dd0e261da835510921c3c4b741d18e6a261a063c07b01b2074410983890a12369c3f287770ad211440e583b50a56031c7f6452ba016061c0db88208a130e2428483a79b4e1f943bb85690a56063c1038fed03d20e9a295caab079a2ae21d3c1cb076a0e6c47683a70f7d142610983890ad2369c3f2877708a21f9c3a18531024a0d4c7f5801111322bb452188970cd20e6c1168a85036e074c03c80892192136457044f78d622bb2228c54b03d240a21c4c2130712402c0c381550a310e261098235965205542c585750d562ba40f883b9087636543cf87a1030e143c3eb877710463fe48a1884f08aa2c320e8c07b01b208d40e58213076a07441c4857f08a2402a1c4c1d11b4e1f9441181cb076a04941d588b11ec606dc0e3914715722224446884f0c6629e415a8c7905f60bd416d82a1174502ee0968389017507466d387e70e8614c41098353076a072c4588525036e0eac0e881d3030e01e47fb87950022290404491a7151108d603d80d909ee1424109411d823a08d2284c1cb0a1114668fd843a8a130ed409283ab11623d8c284857f235914260e383ab024a3d8c45c88bd03f62a4415a8c7905f60bd45d185090d0619fc40090c88a131b4c45f40bb83f613a42ca86b7017615fc8e784671ed513de45e83b50e1e2a42109c3b504261d5a21dcd9507721464284903e842710ec0dc81fb042626120dcc1cb076a2c7c0dc8ab288770ed445a870f151d084e11786f681b3030c06c420189d2464c7ef40d9840201ec3ad843b0d8a1b5c5958b252016061c06c822f0ad21bdc10981e90736217a06cc0d92016061c27b898c81b3402c2bf83b508a202ee35b81fb07120e942ca857f03f613a435b855f2016473c02a838921e6068c88c80bb005a036419e86c688771d6c100807b076a004421d853f072a2c942c08b2b045e30ec09286f7208e152c0f488590e2214ac55f8add15ae1d9456c45818876160229fc75b00f60804008843b07be0fb4425835516260d4c4c683b509ee061c7fb85030a8e152c1eb853f0f7e0e6c939453f824a06dc29281b30a7e2c7426c84a50b3210ca21dc43b0e6a16aa2f3c7e90b3d16ae5958b13076a04941d588b1036e14940e3898d228e2a0c15a82fb05ea2e8c4168a8315a63dd432c866f036a2b622d3c1a1030910ee21d8b2b16260d541da8125116218ac0db852506a61c3c4b98da70a6220843f387ef030e1d0c3d48ff70a06074c1de85471f5e06cc5208aa3053e0a6404484a51d9a136454e443b876a23ec3878aa687db1d6c5954379893202ca18dc3ed0a050806100807b06361bbc22586e906f203cc2be84d3076a04948d0862b087608bc830873f049e224c1ca852a8b032cac4c68aef041a2aea21dcff9030e13f45958569087615a44c7899b132e3f9c7c0817a8a7f26345838b1d14a6022484140f38afa049407983ab0c5642fc7b181c7090200b47b3877c8903094412982f4863701ec18d84810fda112c1bc822f2016061c10986f7073607a4595856910bd14ae68f8ff689030ed43f686fe863701ec18d848108961b941bc900b1342061c59584f78ad210ee6d387e50eee10ea240c581089616541da86e503f61adc1bc84e92016473c23390f308a346b40bc88b086371d6c4c6831b0eb601ec2258379165615a46d387e50eee3e0c21dcfe715dd0fa603d83df876a1d5a18dc07b076a0c6c37f437983122e0a18dc3b51162149443380b3038a071c1d580f303f6112c35e926f005a0c6c0c48b1e86370fd43e7425d9102169a102c0b3233106f6929823483730e9c458407d84723efa03dc0110df206e43ad801100f601f437781bd10fa0e8446088c31651073e05591a6837b06f43778a20837b1b1443c407d86aa01f20dcc75b002201ec03e86ef06aa1be459581b9147e21dc50741b996622cac43b88c0831b19241ef407d80221bbc03d875b00fa26344b69267131501f603d875b037a17ec00886f900f6287403e835310f101f67ae87e70e861f9441186110eee15bc0c58a2112da21ac43789ff1bfe064403f820308ba01f20c5c87f0102262a03dc0110dde01ea0aac39f15d1032631383d5226a02ca03dc0110df21d6c1da807b06360e540aa818d037214a483287e50fc636ac43b84e503160324555418b8a5241943f288230eee1f8c3cc88770b0e15bc2728abf03e21abc3cb8f8b20ee14ac3648a830d261a640c5873b0c7229cc402418d82aa06340dccf5d0fca1ddc57681f1209e2ae20c6c52920ca1f9441187770fc61e6443b85870ade139455d86ab109e2aac0f8839f22861f5c12e836682ab2ca45958ae9073e230c55a40e183e21e6c70a818c81931aac1cf80c90db1037e2ab822c80f7081403d80110eb60c6c06f81550372220c7ae87e50c221ddc3f181d50a5201ec2b78fbf11aa042c55c8b1b118e065482784ad1aaa1d1410190590a7a490434f869701c2474c32d865d0b5506e64698f5d0fca208c83986930fc621dc443888b109e3efc46a810b156212b429f87f3248105564a38b2906b62ad40e78a4c824712ac20190b303723d7c21d837881bf2cac1f488d106b629dc17f8add032a) (ReplayFast.packedGroup 6 0x8fc50e8a210ad2282c4b68531031e369c8a390710fc61f9428b807903aa1ddc630880f0406286429e920a81c30d5405d806100221ba40d281a701c221fc4c6904d19020e6c43081871fee1e5454b41a79442069c334896c834f1ba439e839b144625b46d387e51046213c3198a09070e436c19d91a8834b018400886e9143a35ac0f5876d16522cac4c386ab083d068e0d286f48317499c595415586b61682040c1550102062c4d14081810206ec8a38adc82ab21fc4c6887f0376451c55d4153930e06ec0a98b89074247ba0a9cab51ad64892070c98b01022cc2063c67722c102ee030807b00221ba458f878f14350186061806080fb192c65440618b5a018410980c700f601f42b4853f07be038405d81cb00721aac2b481530a1215f444c8897038215a47fb84fd0342069457090f702ee3e0422840e18176072c07040bb81760e9c0e840bb87be02ec0e581a70e7e0f5c07081530a562c420a9c3f300722b8a070c93b0072252a05dc3df076a091405d80e115da07c41d28641030e3fe458840e18ad20fcc0ba889712f6226457186691ff20e6c0d481a30be502ee4a589050d4e19a203ec06100f6084c1ef807d06aa0ed41ca815515d22ca435885751522038424a407d846a261a030c07b00c21adc03e81c1107204b480581a1034a07b203ec3b5107204b480591cf017648241e0805504e50186063807b042601f403081b902a6252c46a8569163612b42cf87ef0f520ef417f835b14a1054e2b483ab11aa3efc085815303de085c45588a707a219641e242179f7e2354059856b061e085c3f787a9077a0bfc28183d70a560d6c52341ef9f7e042c1aa88d5075607ec2ca83b50afa07bc455926f23c612b42ac8399081a100c45186e7002107be46a80b3033f3efc2b58ff882a73efc08588d502620eac0e0856909d2165441b8153128625041e88659125a0d6c6968ca882a715f47df810b11aa02cc0e084e903f616542b5894303ae149c49f840109521032030c21300f6031c0dc807d00c20ed4122898b1192252c45881b702a6451c55c4061818e0ed4109807b03720eac45881b700c2095442291471112436c43d4061818e01ec109807d03720ed412288b1036e07bc62d81370166042c1d59187025607ec850802f02a6067c8a388471086260c25692450fc61f943f781d52482208c39c865b0cba41cc427869b0d2a12f409185b701c61ccc7c7871902a20bfc030419f8d5625d455885311b4e12b418b87e30fca07543e0882314f241cc15a85e1235a15242be8381155e0c9c6068eb50d121d120a9cc5b026e02cc0858131025615a40cf8353206648547fc830f1516054a0f7cc5b026e02cc41b8905228e24c40cf892c837301f40dc88b91f7e042c46a80b3128e15ac58b835b149a0bfc1de87a50e6e40ec7d041ed83f60eac2cc41b980fa0ed41228947117a2ca445c89870aea06e455a818f062614641cd82311ec2461c09b812b021606dc85081ed0622168c03c8b0307de46220f6c3b5048a0bfc5268b170216261c55a818f235a15f458680e304060e243a5875109ba07543e180a7093506e61da8245117222f4548819f8756316c09581310f2a29f203ec94503722c7c2b4818901c612cc90787e30fca07543e0882300fa14ac3208745079e010429e81ef03da118c2f18189164622bc55990730c6a23547df8695162a042c8bb8f5f0cba101203ec94503722c7c0c4920f0fca208c2b4819f151e22d403e8b22837325141da8245163e15a40c4920f0fca208c45a8985164619a40dc8a8f0736316c8c382388427031c1f4875b07da253410981f10c822c4c2b48ff909fa061c58383631fcd084e109875b15dd14ae0719025241d0fa610983e8891336c4907421380f615e4109900b091207040d086e5025a473c80580550dde14aa2ccd26f21ed14ae0fd8901036112268e7900b00aa02ec09683b524120f04139d0a11161084e03d80c70af20fb4109827307e712cc0718569241e1d143f281870eee1f048b3853d1afe1182139c75b1299084e3ad82731f7e042c4a681c103f6165427488cf16622334589883f0afa084c58e8527095a14aa139c75b03f616541da8245119e2cc44a6898d119a2c4c6d3857d0fc61f940ea8273117e180462d8b1d021612b424490b308020fcc583458b89ba1a1a2c0c4cb212115ae0d081a521e914ae200840c87e7132c1f9440d8ad2167c3f187e503aa09cc24443d1894a179c8bb43899b9646f40658101009a140a139c4e90a7a10dc139855e842740b42068f9083674914256913e81b30fbc28140c78186036403d8213018e06cc1c4900b239e061c1e880550a5615a41d2856b038208bc0d08f55112e201c016839b24a20ee482a84508ad7402c0c3852b074a06cc4bd452b8a56402c8e7805507a213a42ca898703820d6c11781a11fc23d5445c8a4d204e00b414782870e0d14ae8058187036614044c3897b074b0e7c2b486b120fa3f9a1c4c21303660e241d285690a5614fe0ba8aec8a5715a40e0822f23961aac01c8899112e4074284c39b00750e96594822f0aea05541dc87a10dee1ddc22843899316084c4c381b3007225ea0e8c97b131600e63558569073e1e4483e875d007220c20d9c3b50366074480591cf00aa07ec35b812d03820d6c117925103423d5401683a507162a320e8c1b32016)) (q (ReplayFast.packedGroup 6 0x1ec454348078072273a400c91b007224223fcc90d0fef00e449e47f5929e00e448747f383d628923f6cf211cf60cd471d43198632331a361c6c308cd17ce8c385f28fab00e44e947d18072272a3cbc0390f2d0eb61d681cc8f9300e44ea47c3807224323dcc03913c11ec601c89c88f5300e44b347a5828e0534698479b829636e23cbc3a1134d1e4e20e8bc106211e460dd853121591db62598924882f105c3b6478f80d234b23bec03912451db679c8d9b08363cc23b2c6b50d2218fa373c7650dce1db21eac04904e90f4e0e2925286f30f4c1ea83788ecb1d946dd476d9bf6050478247659bb6051c6f24709802e0c8a373c14d027e380a019c03319851a6e03481dd1a590a7634d8eb11b0e0a7478340ff81fe1c246c3434d8f920d32202c6e708090fa630a83e88ebf058c8bc43398bb20ce430c90c08eaf033c16291368e131c2478240f9883a03e23a8c41509c5019e0338d768e9f058c742473f830a409a39dc54b0e9d1bd602f86f48e6f1ec41f24733a4c60912397c1c104591c4e53080391385105e20b8f33083a366220bc41708323672388c4b1096629b2387c5f70bbe0a745ec831081cf02fc09e80e6880b10146ed4709828a37ea0ecc1d90a4d1bde19d8690870716541c14677a14208b207fc6771b36051c6a440ef809203fa075c0eb000603ba37ac031011900ce0198bce8dcf1b9c69c813f1a911b9e0a181491b751b5e14a8d7a8487088c12146bd9f723832353cfdb23cd1746034804502ca174234dc69b1ae20a7c761469b85360a646ce46998bee17fc770469383ca3a12344c41507f5179e20d85e68cef053c0a18e028ceb17fc42e8a5a8c17059c74241098212167208bc05d028a045a140c5f90c161fec3fe8fe90f5e0a0400083e08ce306fc6964669827e311a332c06905462e8a330c619228a1dd2318c1e3238d18ae0f282448bf7242c25989ba833b177c2fc819d0ff61ff47f48763050200046b945e7806e1774439917f211117462898d2c8b1316242dfc4b310a516ae2fc860b0b471f843ba459d82860c122ccc68122f516264ac895c81cf176422e80e68af322b4328456f817e04f40724563882a13722accfe91fa9150e0228cd28a67274462b89ce874715c46ff439d87462d3c1ce8b3887470e841d18b328a1317642624085810a14cc3dd87430a11150601c8a4482a7068c0a9453f81862be2296c2b70e120bea28cc03915e1022632c8ca88107020c4918089129d020e042808314b90ed67c883b48a2f10f42454509a16e19c2245c0c3091512f60bc91ac895300e455644a380722bca24ac52d1855123e01c8ade891700e457c445980722272222c03915f9110e01c8a12888300e44be441f80722bfa206c1c503ee1efa202cd87027a37ea0d8c1fb03610c7686d831d056a19cc321871687df192490943ed8c3e017c1f4c5ff0502480432f43e7a396467a138d06b034209c21efd11905bd0cfe263833e877b0a1433943bb814e46221dad14f06f90d5e2528356874f01443dc43a58bfe19821c4c49718650d8e0649060867f04dc3974339852e492218bc4a721d503261e980c880c30cfc03043138d7a2242188c03508b101fe2b7807e8223044c088430f8a8a46fa183c28b196d0af68f190c484e70a5c2a042558a46406211cc25324e908d68a48dc302861d7a10bc2710865084e082867283df0e1c47541538996054c93c41a98cca0af422241a5891e149a0c5d19b236a0b6a0a9c44303ae0f9c26581a124a9043e21c81a481c307041178f55067103262df85d1019102ee35c86e281033fe42b14039818616b401c407b9cca39c41988e3880c30dac7f7403b8176251201cc03b00c201ec0708011031600e404083b504821ba42b481eb02a606a41dd8641021e423c598410f90fe23344678aef162615f408781ef163a162425d8b57212a0c542928a2683df49143f281d18eee475a087c6590cde043c58e418b80722ca4374818a8073020450e8a1b0ad2072c374891910e228844368a2300720fcc5088a1703a21f8c3f281d50eee3fe427e87cf08a2061c50a83d70c02081c10184b5143214f4859813d210507463fb9245142a28641f384c082a7253443f894a810300440a986e90101054e00886e91442054c51141a983d602ea0a9ca1b0da628742b4896d1b4e21c443689190fca19a41f987770e7a285c22884fd0f9e180450a83d70ff2286205dc641031100ee01d80610176004407081a902a607bc374835b076a07441ca83b30e7a39f20e8cb2b0ad207ac941839b1662294c0e88b070a5e41943f187e503aa1ddc83a8209030e037454b82b51ff2313c589810b0252303458e41a9807606a40f7c3a103d647e49338b288353018405d801101c2054c374835b0352294a0dcc6310882151c7e38ff68077018407080bb0022054c3748a1d037207bc1ad8a210ad213a401d89ff07361cf40e88a150a5e16743f187e50fce07546d588230f7637fc3198a09056a084c03c81dd03c63fdc7fc85030a86285c1eb8527095e489a109cc61143212a410982fb0d0e042c2698c0d142d084e32c868323b6122a0f7c0611445074605581cf001e32da01dc5690d5600ea0dcc35b13fe06a6274830703c2076c0f285430a06149c7f0800f051d069e15a88b282a71ba40a941a5894642ca0a9c1a5010302040a941a5876a) (ReplayFast.packedGroup 6 0x15a401c80850b3e1f8c3f281d5104637fc91486950a063fe41eb852b168e235c46d81231681047e03f80c91f7e15ac08588d5010615a401c8ac5095a167c1e587e30fde19640ea873900fa075c561811d81c6054403c84ea80fb020c03f88d5007213a41d581c10b2a01f454340f380fe3efc098810b11aa0eac0148083038216542b4803901e62b345ae88e111ca2d540ca84ad10220f2c34f86970cb2197432d8fa30ef61e1c54382af056a32a40c98d2d05161f6c1818ef281e701fc7df810b11aa0eac04181c10ad200e40798b51031212b490780e30fc61f943f781d50eee1f0439c810f0f9a2d1403c849a81e7020c01c88771559038619f81270052020c03f803901c220e459b40e18192020c03f8039012a3efc39a893512aa21dc4a2856b01c223544a940e180fe13a43558fbf02161cd41d58083038216542b4803901c2253c0eb908112a20d5c32c8a8706b6069a070c17b0fc607547fc810f12a102ce5ad8acb10ee2d8a04ac03901062b7c014c0b3012a00a40f880830c8200e41e14029810600a405987f70ad214640bb87e50eee3f9c0c3803903e2190441740b3867e00a404180f2812b020c01487f6810b48ac5a1402980fe004404180850052070411791cb1eaa00e40e7889d04e100a603f8085002241ac26c835500520d8a042c07f045e0044041809506aa047405981c123963d541af8459010a061c0d081e3005a047c03f822f002207c4041856900720d8c0b584a101ba082c3bb87e50b3614bc5784095867e107c03f822f00220474059808300720d7c04a81ff15ee020c01c861d09450216117808501c107fe1178039030e065404288df01c1025603f822f023a020c22583a903120e4c0ca8095005207fa04ac0b3045e07042ca808503ce305c07085c90129107e19f808309510d3e01c8af481e707c401c8aad01e600ea19fc35500fd074e28582de824f020c8064085838216540fb908b044a0c9409385c50a21020e1ac807f8eb60cfc0e9807f007210f4041818f1b4e1f9c49e834f0e8a02121a7c03915ee12543778afc810b2bcc3e784fd07ae0214578433f807210f40e980830b2e2a1c1068adf1ee61bfa18ec43d12f90ace13385d4810b12d404241bd8c323e7c15940f3832a13e203fc75b0b5a10f4008807f007206f40e980830a62107c57e91330d562bdc19f8af501e62bcc1ab8a870cb20ad40f7c12507560bea0e9c07f087a12a20dec039095211041068ade823b131c0de8525038a04720dec1271eaa06f20dbcf73150d020e21e844080ff17bc03f8f730bde01fc390860d1b4e1f9c3a1853100fe17bc1a780e90b2e00e4222824508a60eac45880c9081a07bc15a8c5b23c606dc2f988030d7e09ac18e87170f960b5c1428157237a493c04181d288a7165c1a786fe888b01fc2f7834f01d2165c22283ab11620494064840d03de0ad48f181c70d7e0bec63c8a010c4d111603f81fb0bde0d3c07485950b2e0eac458927d024a0ad43ca91e30a3e071c8ff82fb17460a141db8f9501ee059c2b743df81d2343a03fc5ef069e00e4222860d15be03a4372807f201615a46d3874d0fc90d967de83de80ff07c46d387e50c221ddc3f185690b0e00e41b2841f09ca04cc03f86b10fae03741eb845321b22bca222c34f007218340088adf1b4e1f9441187e30a6217bc1a780e90ad200e422286af22a2211442186c906ca061c7fc850315e618cc06e85970b0e116c22a85e7187633c412284d91c1d187687c8af08c1b0d3c22045ef80720d3c54340bb850a0b9405d45e78aea203a2edc2930d4d174615285d0833b0a440ce43438bee0d0a2b7c37921b900c6018856e8ba70a7c2f345bb8bb242220d4c6c10351150e01c8c5681df0a8c077415782ae150a1a5c0e906950e660748398872703a41c9439581d20e52064c5d3019114de3598690801703a400544eb8aca176a24dc4a7093506e62dd81b8861f13ac187451189de2212287c2970dd90f462b283d089cf187430641ff819207fa1c8c2950a210e3e09b80b321e903a61c780e907221ec21c7c0e9071e0e44543448b874214da074c48b007203a44ef448b81d20e3621e8afc870f20dc57c40e9818603a44ed80e9071a122a074c4e7070e1ec407444e789ce201c074c0110df603a400886fb15be139e1aa85670eb6139c28785ef007225ac4d986bb232d17be3ad850f087a264c27388491469143e27385672242143c01c839f10622592287c43d107e139e273875b0f72139c21e875b15fd139e2b3817509ce10f44be853113a224f40f888451086190401d8187105d139e2b38175087a1abc2b3858700220cb44be8531193241943f187e51b56208c6ff85e113a2226c44f884522a2210c57b81871ff23fdc57985470c6a1154407850f09ce1b543508659102e17bc2db865d15e9212629890650fc62dac7e68afe908f0bcc34348458a522112382ca31007226ba29cc54b205514de3cf870516d636ac29c853717d921160c88843a49a419241fca1320ce274241cc73512ad20de01c89da906300e45f489a6905f3fe457948218072204a40fc4b509662d02409c0c313b50e361c680c31521203e35781f10fad07d60fa89e2901727e401c8b548e8f2d8c01c89fc8e7b28cc01c89b08db31cf455044f78db21aac27b456d8ada1a743a3452d890214b401646fd8dfa))) (q (q (ReplayFast.packedGroup 6 0x26ba350c53f00720db406186a10d4e12c44f546a786da14fc06186a100722452350c43d096612bc3fa453f8d4210f41b6853f087a12cc49e46a1887a030c1b680110a5a2d244a8881f095a2d1c834869e86db0044350821106da1a2c165843d0566030c1ca81ef0e091a861b680c30c0310f428b89e886db0044165868b087a1b3c1ca81ef09420b54061869f094a0d3c09490f106da1804007434f869e279c10889ac8d3f14b421e837b04222bca34bc91f096a28da34ac66f00211a2e33f80108cef00e44eb465d8566004232dc21113d1193e1d583948c9b030c502821114bd192619f8c390311191e0618914842320843ad82110f710db617c836d05f9191626c90e6867f10f43228039067d19160748aac8c8708fc71f463f8b6a36fc09e8dde8c7b1184112463585d2125a1c3c029070d187630383a88c230d1c19d908a8c1b177420d850e897335a46e782a11d3a12e40868e548c070adc06d460182de2f140b6407180e200b2041d2350105006e00d8082824f049c04145f3a2e2020a02cc05901051396272808283a7074c04140f381e6020a059c0b301050d961b2808287bf0f7c04144a38946020a24dc49b01050fbe1f78082834f069c04145efa3fe020a1dbc3b7010517567d380828317062c04145bf91d6020a0c6c18d0105133e2678082832b065404145afa1b2020a2d4cca90105162641e80828b0346a4041444f889e020a2b7c64501050b2616480828ad74594041455b9eea020a1dac3b501050b46168808285a70b4c041426584ca020a135c26b01050b5616a8082859f0b3c041438b8716020a162c2c501050b36166808281fb03f404142cb8596020a163c2c701050b0e161808285730ae404142b7856e020a07ac0f50105098e13180828a8318f4041452d8c92020a16dc2db010514ae326808284cf099c04145198c86020a136c26d01050b5e16b808281e303c404140f781ee020a285c5a9010513fe327808281f703ec041407f80fe020a0fcc1f9005913e649580291215067e7f486bc8037006c0cf407f803601fa275c01b1941016600d805889cb006c7d840bb803602ea254c01b0be5128e00d852c8937006c3b2438380360e0a24bc01b0ced0f9e00d83e682a7006c0a94495803615aa223c01b088d122e00d8a7c8363006c0d844618036428211cc01b0471095600d8254857b006c15e44598036499222bc01b2485115600d901a88a7006c300444f803631e2069c01b01a50c5600d8314888b006c35a44418036409a21bc01b2065107e00d86b88797006c7c843c98036206a1e1c01b1f250ed600d863e8753006c2ea402d803600b21ccc01b03c61cfa1c9c0c30d9e1bfa16fc2df01050ad615a808286f728ac01c89aa86f3006c2938383043e3e221b1c43d0a8226d21acc14d23c90d5e21e86fe867f03a44e542dd87920d7216cc7030c1d0aee171816a8567191c04142af855e10f444e42af8072215a138cd150105024e16c8082805715248c640279b22106c78a401b887a006a010c2dd0105006e00d802b004e00844508039012509361d986d91cd10846245904881071bf454889c900722a1c1ac8211139200e454386f3152a00a404142118bde2722041ca791412020c4b7420b8d562092102c79f0f4e07547f8845683ff2d2401c89f083db00e44f640a182d205741bc80a0810707ac04141bb818603820d4c1290409047e0d4811e836f2444014895a835316fc5b684b116ed068604e8cce833f3e4418a802d06f60c841da41958d0a19fc24b87ca82ef12cc51c41518e121d62096c0290a2d049e2ad854b08f20b4c23b4123868e3fda08fc589128d0476301870681e711ac3b340e3803e0c9a070c51713b502ce01380b281930a546ac40b3803a005401191e30575025629881bb200a465a044c45b089e1a2a042cf831085020e1088da680ff0b7c16e826d0b5d01f600f824c80b31f2c0d482b280530164041803900fa1ba447386ef005101f604a807d027601fc0e080830b2a165c01c8085011220d47fe8f971f8a13f41f98b4a810b025403e813b0106165c01c80890dca20d404280b281130384093408581d21faa02cc0590dde032402c808900fe02143698083007200a407183f311b1038e0eb81e30b010166044809503f6165406480f30d6e17d421b80590afe15a490784b301c61f943e0846107ae205427f405980fe021404480f30afe016404a812d0d6e0704041803903da06840eb8b4a81e71b4c09340c9811201fc04280950da6020c01c80c9005215fc02c812d01e60684835893c81e70324465408981c21b4c04180390052022446f40e1812a020c01c81b6811314a4369808300fe00e401488e30d5636141aa888e810b025403f88d500fa020c09d8039010a02240db8094811315a42cf87e3012a1b4c041807f007200a412888dd1f7e0eac08591e3248202241cc40c98e6a20ea03ec09500fe020c01c8735127900a619f807f0052020c01c80e100fa2cdc4748b65159e21dc5af83f3033e2d3a03ec0e1067e049c03f80830ad200e406480951f7e235408580f30ad6047c5aa84ad0796167c32c87e30fde075439c807d03ae04745a6411f80fe032404a8fbf01e615ac08588d5010615a401c811f0246075c0a88b4711ae236c25683cb0b3e197432d87e5104637fc3de922882a335fc29541238276) (ReplayFast.packedGroup 6 0x37c20efc14724b903b623e8e6b1bea050c6b2407d999a01f41c440a1814209a40ef80ed1a8d073613282de818f028400380ed039a351a050c0c7014107be01489b883db032c037802c83bf07342da8268839b16d43d241bd95f200a44e841b188b605340d8830b007203ac393872b0ca61c5443441b18f0e1e1432987f110d1069e31c81bd1012000c7d587d280c7018c42d41899a12342c29340b7882a02da0a2c1df048904de20f86e2823f39641988e6281db051c0a08d36818f051431f40a19b7e053c3cd40618fda2dcc70f402f807a10f41f284f30f6e1cac076803903122d6200fc01f0a5a10f43ad8392803f007c33f801f0142047c061843d026e2e5c232801f0d0a00bc0e685c501d204dc7f78061034e16a4152843d018602845cb817d018e01541ad81aa826f007c342801f005e073437485c50142047c168833f018610f40d8836b034e0d6c11f8136839b00bc00f8519023e0b2c16880e9055e0cfc0ca858d0ce648c455e8327030204143428c71183e0cd469241b18db20ecc7a78e31066a3b22017c01f0d0a00ba08dc0470c62078c5ed40c78142047c16882d5087a001c0b9884d1c7e3a4423982990bd620041089092805f0cfc168811f03620284061843d172e084a00fc43d072600bc00f80a1023e0b4419f80c3087a06c4063864303c238fa063c2d1023e007c017833f0362031c0f081ee818f0cfc168811f003e00bc07486cf0362334416582af087a0e540d780c7075a152c8c9402f805e1b3c21e839322c20e52017c6cf19d6007c050811f05960b4416a80e9055e0cfc061843d0cb218848e885d70bda0ab408582f105e607b4248859902c2073408d812102be105433e813b04de46242c984310dba0b74200851d2072072c1f38187072a124c18a802f065e0cdc1988d730ed21dac38f87e1012236d42348d80866f19346ab80910e361ebc19b8eab1d9604346e94337867e0f841f18a590a521f8c19b81d50d3a1234405432f865e35cc6e88ea71d7a35bc3568eb8865f1da438f80911abd0ab636791d10bda33ac05082cb05aa030c21e82ad0cf6136c26f86e105ea0c940b58431001e0d6c11f4325815a281a156c43d072507b660084e2803f03a400f83250d9e33420e6c5cd02be0a3a00fc0a1059603a4061843d07160dcc1b5837519a2073411f81e124620c9c00f81ec84df0bdc13791d0839b0e2c668837506d60dcc050811f05960b4407480c3087a48c455e8327003e07340f6cceb06b6069c144862123a20bd42f685030926164c68c41cd99a203a41938023157a48c41b58373026e030c1c991052476474431484db0636160a09bc0c3067e190c70c83351d35028607480c3087a1b3c0508137039a33441ca83ab1efe0db20e6c6cf087a0e540e68681026e028436780e9055e030c21e83ab18b63dfc800927d0db616a420684a90256189426e915d08421e8c1dd41cd8cfe04dc05086cf023e0b4416a80e9055e07342bc83ab18b616a4254915d1d2e3a646e58e3f05162f5c15641cd887a07b209bc0a10d9e10f40f6813683630cbc7678ebb0666388a09bc1b1026e04ac3128595059603a4157843d0c8e0eac0fd81cd07020e4c2a486230d7e146422a84a70ce50cbe2888f23065e38ca109ce3f03df39d41988e9a83db3dfc1ca41b181421b3c21e8c5b0729028636782cb087a02840d881ef072a0eac0f641ef83f60e520f6c1cd072506c6367843d0c9e146405086cf059610f42ca82af01860e540fd83810aaa1afc1e586270ce618140f7873281431b3c2ca80e9018610f41ca83ab01423344193840d11aa07b425b40a1887a0b2c367839506ea07ec1d580e92462165415780c304520e142af8583036202840e08fbf0262084a1c2c3ab0452150422480d70d2d08a63378384842708a410946978cfe0bea323c6cf0af310f41ca453f9cd6372c09f8df48a230cc419a8e28896f33ac28842298b8a4452050c0c3075607ec21e87bf038e103416582d5055e151c15682fb05ea08a411880db0d022e8c050816c855b10f406183ab081a07ec3df835f023e0b2c16882d501d20abc0928137043e0e3c26e802f1d36397c6e58e3f0bd20304156877b1f560d741458d7286db103419341ed872a030c1d5905d1efe235426f862b0af218848828392836313a421e839503f60eac2ca82cb055e0db47df81c1092a07b42a4838104260c840d842138a32084c0ca41b1855e03640d8436d8a321504274843d072a07ec1d5859505960b5407482af01861efc2068525038e0db425b853f01b20de4254453f835613ec0238430896f07ec2ca82af08aa19ac30384a7850a0d721b6d069075610f4224801501ae128c416823083db41a428c854103f60eac2ca82cb01d20abc7df81c10256112422a85c50ce604140dbc55524620e0208fc0c3087a129c08f81ff02ef14b4008411f894e14fc108836d023e06dc0bb891d0a5a247a0dbc039095a06dc29689f6836f12b40f64177894e0db406181b706da14b429f8039122d047e1b6868b09420b2c061843d02ee3dc409b82fb24460eac08f82b3072905de253853f04220db434586470d2e12dc0bb891c8c8f1a7c253c53f04220db434584a1087a1a8425384b30c8e3dc44004647894e1294259853f00720db448944a78a7e00e41b686470d4214fc10880390186129c00889f520d2)) (q (ReplayFast.packedGroup 6 0x3fc44cc875d1335035e28e84ed0c39020e0418595007616b407482af067e030c2bc81fb003e22c415a83ab0452147c0e281c706ba035c1188245071e09942ea804d09ca46f402280610a0646241ba84930b15035e1d582b5024a113c17a82a10ba903562d685788107035404180c30b5a1bfc1578579075e3ff485f8f63038e113c06b8ba30bdd035e1d790bf0a4a147c8c5801f0b2a0abc15a82db04ca11841bc82a101ad035604180c30b5a1bfc06188350af1020e2d6803b01d20abc19f8083043e07142bc801f06ba03642e382a700c203541b88461008a0b6a06cc0c30b5a1bfc041821f0af23ff417882af114a09941544083818616b401d88b10af100ee01d812d01b100ee2d680d9003e15e415780c30262020c3ad86ff0a2e054c1a78591007606b41f984e903160dea01dc517010615e4157833f03d630e432081350075062e2be81a308a6485c2ae831504aa345a09ac03915e6068c22984bb087e04d418a41538a2e007c2bc8039055e06cc2788afd14260fcc5798153031506ce28b81ad0ae619220d6c51700720cfc39e845b035904c62d680d900722bf400880d90072030c57c85ad01b204c400f8579007206dc0d98753069d06de07480ab039e149428e852108160d6c6968307148906ce19f8c39003e062e2ba81eb00722bdc578852f02f644243f281870eee074428182091f7a0dca098c44301b327441f18813038216b400f857901d20abc0d981b71f7e04ac46a84950316036400b813103ae04042ea835b01d20c6c13a41318b5a15e446a83ab1f7e13a40e085950c963e5c7e285a881b304c42ca82af071e0c9c06c85c508263e5a0c5c2b507563efc0fd85a707020e3c2a4818a836f07ec0e082af045e49447aa905d07ce0dac1cc41b38b5a15e47df810b056a235439a89d1067e06cc1898077077612b4102874106b627144df820b138d06ce2d6857903f60eac07482b5036e3efc0858f7f0262235439a81c10b2a007c061837506b607949318d2d080216a432c849303660a3c1678fe108f611963418010836713e44de81b3138906b619f8a29035a12d43c691b088b728bc0d6869d10523fc43e28a5909ea12b41eb84c11459111e092807688631a1c008440f9cde373c0a48d6887df0bac31a41f583ea07c43f941f583ea26a21f2c5e308ba18e47da80ea81af035c17a43e3807208444d341cd81ee07321f0c38500210ef67158ec1066a3cfa038d08b092e01c41c143bb8cee279a06ac0d501960b6a121c16104850eb611c83d2872b297c01c89c08717093c129809286ff0a8c50343478e220ca4257892a865329b43b68a6684bf1f0c49141ef848207bc52f41ad946a15b451740e79b0e376c7848f071bf6039c78140bd80ca00b2041c919042224f203bc7c3087a24f2019c4e909de338a017c1ad067603a40178057006613a4695844b049e155c2aa855309de151413180110a5a1be40418cc3058a13940c9837f19f6186468185e10c7220147dc87b317e6218c0f68ba7190a01dc14980bc835b00bc2748d2b0aa615147f082a70d46020c008407789de147428f838f00ed00ce017803301d23f84150803301d200bc7f0835b006600bc07482c303260b3c00f855309d234ac2a2861b1fc20a2c21e80c3089609146248c2d189a057e2ec81458bf21982019c02f0be213a4695824f09da00cc31383ee806700bc2748d2b0aaa142c21e8746805f00bc1a3803281b7186416a40418f66050c02e87310efd00ce019802f01d2340a019c02f01d233b4019802f01d2105460b825f0f5a3ee40208193005e03a4127851d05a633ec3d98bf310c610c2020c041020d00ce01780e9006500be1278145035a012428e842d06520b0c0af8193003e030c21e863b0aae154c277851f0716026c01680db005e066c2238240805f030c00f802e82bf155c2a984ef0132057c06d802c871710f4122802e865306b40248329054e33d2194c145035a012412784ef00420ca404d82b700590ca621e851d035a10b461e816921ad06b628e8430805f2f0c6268c4508ba00ba0a2c51d08620a9c28e842d02ca010402782cf0206064c1278863082a09d42dc8cc3140e0b3c02782750bae2fcc6428cf7052a14ea020c0410c76154c2a281ad08fe05141638193072a1324225802f89d22f0c6228c55181603040174041887a0e5426484cd082a14741aa80410861051621e83950992133428e8329028a10c2194c395099a10f426482410aa615140d6847f09da007c27f855509d213bc1d683bb071616fc1948c171a060ccc66b43bb807200a45b08ac922222d621d6c43d06aa09120d6c24f09de147427281ad013610c20d6c2cf087a0e5426484cd048a30f2020c245188a112c12784e909de01240d68c491816177402083e10f5a3ee41d682d30eae218c62681930f662f7a1d6c5530a8a11fc00f8c3c872b154c2a2847705a611e219ec33d1a350d2e1a58e2107090a1e1438606826b103c09a84988727019c058438b8fa227321c4c43d158d0e163e886fb155909a613483ca86e703742ea42578522095a1b6c12507a50cde14a850884d31724134432f806e183216ec0e905b90c3e21e856e8617056431641ed84a207b216ac2950b550b46295849a85970a9434d42ad8aae0c3a137c19500fd09a62e285b90779084e2fe87fa83bf14fc0ef8db7029a) (ReplayFast.packedGroup 6 0x240218035006e248c01c80e501d600f422591df1e69010e0048f09008601746cf404380120a2c01b80350086013c2898f0919f633f47a082950f1e3b8a021c009006a010c7038f091bd204fc0398d9f006e3d046238ee300d2024e13b8e84808700240218d9f00e70024784800900bb0a7c7a04043801200d4127804300f63c247a08009006e0a2c0248cd3037e019467d8cfd052a34b4771404380123c2401082e300e63b8a01ac0091d8a017401a80431b3e0b7c0048cfb19fa3d0414881088087002414c8f08806b002402e80351d8a00dc16f818b0126367c022815b23763cd42258043082a079486940938012024c08a8ee28127002401a82e3012504560048f091d8a479c540811480bb002401a805d1b3e0b7c08f81a5001200d402e8d9f05be3b147a08045006e04c48698415033904c60048692823f0024349815681d30024049405d80123c2400480931d8a0a6479d814f006a0b8c08040358012381c78480e91b3e050c7628299006a017408f81cb01161c6c3b18114823f002401b843d1d0a030c122411580120c447a040e9801203a405e8093019e381c7848ec5006e3d0414d85f7074e3cd4123800919f633f43b08fe914ea04262e88ee281d3002405e80931e12381c32c80371e76051c2428109244610f40744109819e054a074c9530072244a03ec07d125101ce14a8f40806701740194037802200247848009035a01cc07481a7021204ec08f8e070012367c02e8f351e76106401b8f41086a1a1c14f887305de0b9433687191e563bec537872d018a04d41d08114823f002407481ad034e04c40d140e9801201cc79a81ad1b3e3d043418f091e8e174c70381611d0901ce00481ad1b3e06dc0d38109023e04ec67e81b900ea01cc0e281cd1d8a03a404941cd9f2e34aa0e2c0090c1606da0dcc05117460a2434385b909b20fea0dbc1ad034e06dc0d1c009034600820dbc009023e13647de82de835b00240d681691d0906b63438009034e0b943a78020834f002477181ad1b3e3d0478482950bf204ec13e81a6836700240b291df05bd06c63b88305000a42943c341ad801206b41498f08835b04ec004805f04f63c22084c00902123d020c5c0091d090426004818b05be1d3c08441a5854a3b8a084c0091b3e00240d28e0703163b1401a8f090516042484641a58012062c09882de831700240d28de91e12062c6cf82a31dc63d0433481a79c0e0574742418b801206946f48267039a047c09d82a11e823b8c0c5810c834b0024784813b034a367c004828b05423d0477185f900be47520d2c0090e9d062e004841508360fec79a415380121d7c7424135861247d4439413182b23a12074c009006a3cec7a08687083a177c28780e8823f00247a080091e1203ec01084d302761a1c1758e07188e03a2080cee30ab2479a074c2e51dc50366004841681ab0d1c1948927096a29c2060c0091d0502f600482de810700240104041818a0102040c7e90e9101ee02280cb017901861a6877880a70a9c1ea403f8382421411682e3104d00ee774845d1dd900ce01a8792803f1b641c38532801310f4061803b010608fc00482c3059e062c1328267003e0a9c1508033067e014c0308415007e01ec06080811ca103060408e5d1b92358c2c28fc30491020620d8d33101a356a03dce1b1cc2373474980c10f6a1612030c00905860b3c0c582a705420a2c0308e6d1cc237347298d67029216145e486f480c30024161818b054e0a842ec80611aba356c06d8d5880c3176400482c3059e062c150828b00c2392c7248dc101820524160406183160a2c12485f9097d014e13282671b9e103c74e8e551ad212e40868415007f02041fe4033801200ec019817d069100ce004818b0542062c004826707fe0044167828b01060abc37480330d06189c34886bf0db20ecc1268e8d1b8e3a2c74785d9036100ce00482c305f2042c1ff818b04ce004434384a105ee0e6c1678053007603a40198083055e0ecc1b78013035e0f043489163054e00fc09c84cf0c8a06e41fd81bb07523fcc1a786070ac210042cf87e316d607548fe8f8f0a7a0dec55480d9132100fe2c881a48013062c01f801f051600ec2d6833f01d2018416d87ff009a15e41e0807b06be002415280d5023e04c40a987ab08963ee47eb810081ab39047218d571c6e17641f887ab1bde1dec17886530359002619f803f003e0b6c01d80e90ffe062c1458ccb01aa04d47208e431c8e38ec71b85d90bf2142430c868d00120e5a09ac11f034e3a7c75085df0269069e19885e91cee39e409ac5f904ae18642d140d59c6a39341988e5680c30ad42bc403f8b5a15e415a8061003e0cfc01f8e1d066a3a8201fc5ad0af20d7c06a818b05160cfc01f813502a7179430c81a681ab0cfc70983351ce100fe06a85e50b5a15e41af818b0516020c01d8619007e1eac3bd87811f723eac38a878323d618dc1818571007208440a9872912c900fe0c5828b007e29a46b940d5826a0cfa030c01f03160a2c0418e391c82390c2ec806101aa0d7c1b880111c6e18643d5877b0f023ee432987150f0618e418283030072054c2598e3f0d0606b67ee8e4480c3018419f41a385c605b20c5c03b05b9054e061865b0e0904d673183351c2104c673c83311d4103662d684a10d060bdc1cd83b923e21e7c3d382051b56)))) (q (q (q (ReplayFast.packedGroup 6 0xd8c147844122f104d637486ef041e04b402d86f9070a055409a80bd0c66073621e89d113be14cc1dc879f0f421e9c6d588231fe206944f883a313f504d621e8245024a04b415780f701e2059c0b18461026a061c00983c9073627444ef83b90f3e1e9c6d58ff1034a27ec4b48b3f08750696917875d12d504d6092813b00660a741a48277039a069420e82d9060900ce14e813506f20cd41df8377006608c209ac1db068e075c019813482ab083c1c28279046605541e08f5306da1c02107c43d0df20e1411f81ef041e08ce13c818b017a069c33f80c10502177c14d91cd23223f7202dc43d0df20e1429683f1017a016c12281ef041f1ffc1be41ef84f20556133833503a1016e1f8852d017a03f407482b500b61be43748155025a0eb41ad843d041e07840f28ff9053a26fc0f789c7046636bc0214155887a1bbc37c82410182062c13c829b02a9016e1c2852d017a03a415a8001055e139402d8323075d016e02d80370182062c10f83370386068a21fc43d13a10a262ef8fdd0ff61ff47dc876316d2000c84640e381c60a2220bc2e501d109a61d582b504d21012209c43d13ca00a40ff440f887a2bca0e1c1c314fd0ef67888d8908363c32004c0090779039e00480e6871700241c5434b80120d2a07fc00901fd09be004826e831b00240c64405801216fa1ffc0090ad50fce00485ae87e300242c44271801209c200dc009003501fe004807e87db00242f941d38012074a079c00901e502ce00480b286cb00241b243e780121b9a14ec00905390f8e004840487ab00245e643c780121a621e1c0090d8d0efe0048656877700242d84259801209621d7c009077d0e9e00483c6857b002415e4399801238821cbc0091ed50e3e0048580870f00248f1430f80120c3a1c0c00923550df6004915686f3002471643778012354a1bac00907850dce0048dd686e30024754436f8012319a1b5c0091bcd0d3e0048cf8869b0024770434980123b0a1a3c0091e7d0cfe0048f288653002479743278012380218dc0091e490c4e0048d988623002477a430980123c0a183c0091cfd0b7e0048f3285bb002476e42d780121b42167c0091e6d0b0e0048f3c85830024785429980123682148c0091e850a360048f2c85030024743427f80123b9213ec0091a0109ee0048ebe84f3002471e4277801235c2133c0091c2d097e0048e7284b7002465342578012331212ac0091e0109360048f268493002478f4247801239f2118c0091c5508b60048ba484530024660421f801230fa108c00906f9082e0048d96840b002478341db80123d120ebc0091b4507460048e88839f002476941cd80123ac20e2c0091e0906e60048ede836f00246f241ad801234e20d3c0091b8906960048ec083470024727419d801235ea0c5c0091ccd054e0048d60828f00246ed41418012361a09ac0091c1104c60048e04823f00246dd411780120dda08ac0091df904260048ef68203002472d40ef80123b42075c0091df103960048ef0818b00246c140bf801237ca049c0091bc5023600482d680fb002479c4073801207ec1d5837c80c70024740405d891e273a021ca55007226da01bc009187900860108009006e0a7c36b4037801200d41498ee0806b00246ce402180123b4c12d8d86800b00248e28f07051a3b0a000c43d000200dc3fc400180123c240008e070286367c74280c30009000600480011e8e0bac0048035006e00047a380c30d0645ec010846d1e6a0bc47718f090922138420a844b1e82177414a8280806b030c0048f091e76053c6cf8e85000b10f401b862a8003002402e8f3b011a37a4000814d1e110006004800100c63b8a000c00900e6367c0468de9087a010c01a80371e120c143c387850e161c944908001000a0a9c3be80e480e7002403940638012018c04680c480c700240468de900ba3cec02180350cb200dc70380bf090a05040318ee300fa367c784859d0caa045a03ec24f00920a8c03e408d801200d478482c51df6187c02e8f3b008619640468d9f1e821a1c2fb809305463b8c0cf87750f061fec3ce83051eca12ac3074093887a1c4a046c009006a3c241628efb00ba3cec021814f23ba0c1400180050f0e1c74046841d1e810176004803501d601741508ee280bb002402e8d9f1e12024c0a18e07031603bc21e80c3033503be0048f0900ba367c13c8659006a024c0a481011bd103ae004805d1b3e3c2404981491bd200d432c80eb01de040616282f681df002402e8d9f1e12024c0a18e0705ce3bec0c5822301d63b8c8f3876f1f8210f40218bd107da0d7c36983b281d7002402e8d9f1e12024c0a18e07006e062c037843d19f633f4061824503b634b2062c2e30041024e004805d1b3e01ce7848043006a01cc150810080e7010c01b843d04bd017621e8009008600dc02e8efb004201cc06580931dc617fc7a083a71e6a17740cf8fce8127002401a824f00ba0084039807b00ca00dc67d8cfd054619c407740738012017477d80350092010c01b8e07018a483477182a3190e10542158f411e6a177484487fb1f722da202ec0091e12010c01a82c51bd201cc77185ff054e024c7038a75027e02fc3b7872500b9024e004803700ca024a039c009006a0b146f480491e12010c01b82a3190e10542158f411e6a177484487e10f1609fc1718e0680bb) (ReplayFast.packedGroup 6 0x1e408e410993be00e41c64107865209ec198824881d70ae407541038cee09da077c26d0a3203a2075c5c30b9e172c0748195002103961be83e081b7269c01c824481ab004405e80fb02ca03a4067875f0d0e0ad417486e9003e091a069cf1d08363c5a05dc2e1017503161d4841f0d21009e0138f1a8123062c047c37102a501f618083448087096c01c89f4807b05240d340218996045200dc0110007006c01e800309b2134c01082a91f7a059c03e400383ce1be401e801b0006010c23684cb00fb045402fc1530182106c18340438036000c01e868500021a0c081807d082a02440d180d5018100360a080430409000e00d803d000611b42658115001a017c3ab80c480bf1d5c075841b0621003601e801b08da132c08a82dd0d060b3c1e3844b0d0a00041558661029a03542f182de800700f400d868500021a0c081807d082a024400181cf04fe0d340778615078e16ec2ec824b0ff61f847dc87df0f16280c5e8865f06060034358839f0b6e1a946ca40038006081416085d904e5000e03b814300be1864001405f81aa03aa001c05f02120a4409891e707d221440cf85db0ede000c38c8fc1011e2f440e5839f04860cfa048c141033a00d406285d901b501f608a8fbd09ba0b7416784830c2a0f1c33a80c5074a1e743ba403d80361a140008683017a00f403b807d0122034c10280d58bb2017c26240d380be0524284836a812300d414c85d90bf2024402b80d306ca1054109908881a718542fc85d90896034c31c40918bf20244069c5fd100900f609d84d309b23ef408a82dd059e034c0a081ad0626035401e81b081a7017c0698205065e0c22069c5591241024618981ad04c20a6203ec19d039e05241b9401b8df201f4072816d05d6036437c807d01ca041c1b182a91f7a068440c841504c6015c2f8816d02e609c409d86330cfe0acc65f81950576034c00d81190121006e40c84150276085c048822300360492048c23f0396024438f8358824b41ac111908b0d1e1b8c09240d383c2034c0d5817d068e0dd47ff8125825a0732083c4cf0a5a219404140e581f6008415480e506a6456a072c0210552041c07281710d0e196406c8fbd0866149433682f507360d6c11f82cb025a10fc37783b913be1e7c3d38dab1fe213dc0d289fa81cb1a1c01082a901b23ef40d088190be246dc028815901960392084c5d905a90396092866d108e091c00d833680fb036403b80ff0296079c8de80d9029603fc065881d0002112c162814d00fa08140e781c50672039203ec14f037201f40af8108829b067401a815f0189052e0a681b7038a052c0a341b7829e05240db414d8282001c0a681ac86b31e241ac830505810d663b9878914b60c140e742bb8282001c14c80c506b206b209ecd891bba04f46fe416b8d0a0d5a08ec16b023908d615d82e3023b08d403b402186f60d8c1bb816306f2059c06c802f1fc200440058687023a00821bdc37706c6058c14e437990820a721bbc36303160ddc420827886ef062c1b1837702a605940088687018209e414a866503450dde0c5836306e30a7c060436f86aa0022021c41b061100160028043069909e613c829b01810b3e14c82cf08360a4216ec19d05ba106c1a6436d89b204520fcc3d303f10d7605e8cef0119027604e8114869f101c08a434981ba0eda175c68705d6020a121c43d0485007e21e801e83eb10f40fa4347887a2e5a1a2c43d06f507fe21e81fe866f10f436c4335887a0d12185c43d0a650c0621e839c85b310f420642cb887a22c20cdc43d03350b0e21e8662848310f4120423f887a08fa15fc43d06b908ee21e823a851310f457f4287887a226a13ec43d169d09de21e8af484b710f45a94259887a2ab212bc43d11cd091621e8a12846710f45174231887a2832113c43d0765083e128824f03cf0a3c1548362805f13a40178fba83c700b418a844f057d0776055811481b303640edc435022905e60c081790695075e05781148147028c86141bd8d0a03620aac43d037904d613580bc80bb10f402e41158faa10f45784101887a091207cc1c50282106418440d5862611740d6404d828200d414a819c808b011402480bc808700140e7829b06e100fe2088286806710f4180400980120ad40748519055e00cc1ad8269041d00ce21e8009056a03a433f808d00b60e141ae803f006646ec0f181dd05f20e645039231020a0d3c13e836f04b6075c12b403f8e6a0eac0fd85b3077500ce00482b501d219fc342808d0df20e1421e835d039600fc120815903c20ebc09d82f9006648c4007836f24c500fe14e827901f20302004c6f90dde04d4004803f087a002409a86ef0df21ba41ad81e3069616841d986d907aa089c1658258807f0d6c14e85a0801304d402d8385020208bc00480bd03a616cc02683230731002621e86e90df204b411780770d0a002404683e705ce0b8c10d803f022a26e44e3804301aa0e7c1264115887a18ac14740d5887a17ec1ca40098d0a1be41178077070a055407f830b237a0d6c0048435053a035207cc11501f2050438782c081f30a2414c82c3029e03e208ac1150e1e03120aac43d045e1be4315410180b604d40c5827904660554166867f0202030414081d785360a220aac1c1222602f40aa91bb024a3d4c0f3415581d202f40e09113055e0f4c11582e106b6)) (q (ReplayFast.packedGroup 6 0x1f60c49067020901be37781090d5e07c41af85690052161c01c874b0eee1d543f2882b20ca167c91685050bce11340c4807d00dd02861578385010602f415580570be20da4344830d06a206141b18037056e084c0f2802d040a0484050405980ba0164391408580b20174042852f032902560e58193005208fc07181931b4e1f943bb80290ad200e404a805d03ea0834103820901ba0494099826304b104ce29880bd0c66487c8288108824b064c0148da70fca1ddc01c809503ea414c39140958326072c014823f1b4e1f943bb8059012a06441338203069206ba04ac19300b200a42988039046607ac884818f0326369c3f28777039600a411f803906a608c41c48191026603742b48791012a042c092419380721802021c4b5008505f602882bc82a711ac344415185c6020a01ec18b007a054a08dc1ef02fa0df2076c0e908ea0232071c03706c5033e06781988193019c05b409181da05c201bc18b04f20324071809105160b1c01b409181c603241458091058a00da048c0910092004407180c90106097c0d381d100d2062c14582e505c610c405f811b027e099c1028333016e0d541c240e38326062a064c18b05160cec07180c9009233d40a840e38676038c75b415186760a2c0d18083056a05420d1c28b0676062c02782750b72068c07180c983be0a7c06440e38b7a16e407141df9ca60a4c6b341a383160a2c503819383460a54060408f83fa0042030c68503bd00de12182ed017e090c187818b011e030414d82ef048e064c01b82810ba2018403141939c6e064c42085d10861091e04181a7027e05bc122c6850021090e1d3811700b909067ac8198847b01a405a423b80ce149c05a819e846f08140ed422f840a00420c0c1dd02e104560c0811484470d3c24e418d88c200b40c690ee827704ec22f40b5827602d210ec13b0ac5085e09d8750837304ec0dc40b1827602c210ac13b09bd04e609d8138842704ec1204101827604020b9c13b047501de0b9807682df05bc03b417182e201da0d4c1a900ed06960d28076840b0db403b40ad815a01da04cc09900ed07760ee807681f703ec03b41ff89a601da0fec4c700ed05860b0807682cf059c03b415982b201da0b4c16900ed05960b28076825304a403b41e3846e01da090c12100ed046608c807681e303c403b40f781ee01da0b1c16300ed0786117807682bb057403b41d39a9a076a0e7c25307dd01660148058838b005c1d640b5882a02d20dcc41509c106de20a83f6836b10541fe41b3882a0fe208ac42d022906c62178114835b10ac08a41ab87d604520d4c4cd022906962618114834310a408a419f884e04520cec425022902b60568114814f029c08a40998132045204dc09b022902960528114831b102c08a418188120452097c7c9081d04363d4831c820b09f401c89f281771ee414440b3850e00e442a407f871601fa051c251017501662b480390b5a042408681eb0eb6004402c81050cb219bc335819d025e060421c84a507a206d410a88330b3e042c08a90cd0fc6136412b81d50a1a01bc80386a9056a0e6c2008211016617bc05181fd064a085a097c011031a0162082c5ad021a1d6c0f581090ad200e4082810d025e067402c80110ad206340c084a5246607ac21c84a5221a042c2ad41818072103a097c0590b5a04343ad81eb021215a401c812900de0e6c2ad40598b5a04343ad81eb021215a401c8059020b0e6c037c23d051101662cb824100ee043400885690072067c32c8059033a12b42cf87e3062e103c29682b50b52020c17d806f1a09016603b819f0cb20e1c00882b507da16a41c082fb025e01bc2c884e9091600248da84eb03020c8408280591a59067e0088535033a19bc140419d807209da086c5970219065627e8114831300e4209834482db045426b807682bf135408a410d8072055406d40a9815201da05cc4c9022902ae04b824f00ae17c40178d2b1f7a35b405581231fc2402c05c925b0a6e04340af413d827a05b40a181491b7905b669d813f1a95043615081232016496c37786f1021a0654840415f888a057a086c4150a4614842a7859105860c3c21982d709be322c5d6818905a604ec0868bd2817334ac02b85f11ada048c7f086ef049e1bc48058fbd012e0e5c16380b90a4614842a685510b2210cc1e184df02fa31ac0d481e28173015c2f88d6d1a560e5c091900b01563ef404b80b9084a06547cb415f876a0b5a06ac627002102e6127881905a20d048d740a1814202be0b68076815734ac28080570be235b41ad8514812f012c04b80ab0be234ac7de8d6d0a0202bc28a40ab812e02ac05c83d88157025c02580d50156074a06ac097216202e62bf870c812f012c0af865d012e02e41fc81d3015a0afa05cc097057e19740af804b03a615fc04b865d02be012c05683fb06ca16f41cb816300220e141be833d03dd025e32e815f009606741fd90b10b8202e40e980e907be025c067845701a902e602590b101720d9406a81b302c6184a0cec65d02be012c0d085450af60674005819e8343002c32e815f00960b5c2aa86f106a6067e06a8392833b02b40e94195897a3fda0afc04b0be235b4695812300a503e621a80f90229034e0698d92829f0b8c0f34131843204c20a6c23503cd04c610d821d0791037e28f80de825b12d425881fe824b) (ReplayFast.packedGroup 6 0x2f404682e7012a1a2404b803903ae0d740b98060812b00bc04881770179024600a805308ea10c2029c04b002a015434491bb015a033c17c4029802a0154017802900a202641708123011a03b4274868900a62dfc0cf836303ae02b40b981990046072404a4053805e0054028809900520d8c1768015005e014417080eb050a0a0c00a8055005e03b43448223024613a4046825100a6033407880d10122163c2bb90ed08aa0742048c2130121014e02a8251075203b4344822302460234074802d08921f6429080a10642014a050c2270142060c06240a1883e17d4374865080a30144025808d05c6031a04cc015005e03ac1b182850132028416684308143015412883a901da0bec06581ed03320564121831f02360f8204cc02f002a023417182a5018d00e605680ae805302ac00a8055005e0d8c142828301420bb417083b1075603a4091808d01da18cc0288689044600a407882e1011a014407682a5007100a60288689005e03ac12883a909da165400a8199005a112404c810503ee078406f84fb0abe111401440df9fee35b401440a1854a00bc00a805501d6094414283a901be1a44079828301c602840728051011a0b8c09e80ae81cb0944254813101c903ce09582b705f503961288497088e0b8c0cc808c8143094401780ed03560adc17180a081c7101400a8055005e03ac1288285075213b42ca843106a60c8c00b81f708ce1a2206fc015005e1a3c08382a504aa0a34105833f04f6093420e8c4a8157094400a8055073602ac1b18285026e06341e58404815702ac142836281570e6c128801500aa00bc07583a9026e0d8c1418337056a045c1e5832102fa023202ac5ed08610056055801500aa03940b640ab80aa1bc400a805502be05b405c802f0bda163c1ae80510cce066406685770401028e1a9838480ab00540d6802f01be053c01780df00aa00540d680ab0552038c05185ed01c9038e06f8015035a00bc05582a905c20ad402a80e5003e0b3409e40df80aa00540d6802f01be03cc09082150b2219e405591b701d2023409185ed01c601442748d6d021902ae0558362824703a4333808c82431a0407440f3805e037c02a8015033a03a4046805101e606647bd8685042903ce01780f2821b111412040f382b60232071c5ed06c1037e235846d05b502ae0178015035a0a7204fc35507c1025610f852680ab02541b18055006d02561a98015035a00bc154805507c2015c0f783e106fa0d6c3ff4057846a023202ac02f02ce02f400a8205035202ac36686cb034a0234317827102c206740d682b50dca079c170805506c60d6c1428353047e0b447b1842080ab065c0c68055047e0c64931405581be149c10c855e802b00bc00a809502ce03cc05e868502ce02f4091805500ad025601780f3012a030c10b81b70a32039204ac0c3002a084c017815500a20fd410b821d09a202f41ff816a802b00bc00a809500a2023204ac12301d1005615a801480eb0d4c0d14057817a17b402b900b036d00560088015018600bc00481c506de046404a4015805e0054028804b02990056129801501c6030c0178123005a03cc08680bd02421a240ad81650b7a079c7fb807505ca151c195849f0696027a0d1c1ef07c1005600a81a281c7038c02a81a3824600bc0aa80f10179055609180e481c7015409180e3005e0e3a071c0550246038c072c02f01e60432071c055024600bc0aa846d02ca06cc344838b0b7a0cf40728cd901c5039621b80e482ab01540918153805e02f2091c5ed02a5043605e80e900a2033a07fc2e503cd02ae0b380bd0bda0d7202bc68900a20d72029c31506e900be01780531fc20a2c150801a80a700bc2f88052805f0d541318363024600bc0aa8118805f048c1318363039a00bc055826300ae048c00886e9021a02ea04cc0ff088e03c41e98171013200b2086c3630232043408480e1079a01c6038805c824700bc69585770245046611f803680e30eac165844705b2071c251402f8186015c131802f0be2068a017c24f005e015c1aa81e303d617c41318d27067601c411f8611035203ec00580af013207d40f84071847e0cd410d811900e107d611084a283e3015c01785270192067a0f5c26301c5078e13180e306aa04020efc1cd06c5074636f82268347068c0da41cd820200da0d7c3550161068e6938ff8832b0b9c84241938416106c18d411f8002047c19381918c2a063a014c0290399063e01483e481cf00a40734031805200c20c6c02906150626014843e82a33de41ab40038d0a054400140a981520172063c0c7015d061e1098062808712ac02141858202018a0a5c101007904d60ff8010826700840084025814a0092092c0f70269048669581b301ee02f2082c1e302de097407880f708c103fe223816e81530eac1f640a188c23d8c1e4809d031902561a98362804b026c0164019804a00640cc827080df0ad402e4029818600a201cc0ff029604ac0cc402980de16b408480290072096443b8600811302a4071408589de154c2ab8603005901be1aa806e80fb0ba40744029805201be04a810c80b3184414e4029832600e402c80390e4607c42b4802900221ba437781090d5e021403790772296061c06e807d01121f8c3f2879910464054916863308a2140c04180a1055641041b440898b0e41942cf85050111))) (q (q (ReplayFast.packedGroup 6 0x1f8c0ea84af0aca10e485784630cb218cc21840078102043a002c4a500c50006003832d0376165c00080a3000a09ac04f8071047d0016003832d000201bc0dd8597011a056407b80f100aa027c11f4001800a0004006801103ce1a2c20b400d8002059c12280bc800300bc00280bf002a16f400d816702c20914232800704c60d8c00084e7003e009c0698615031e3c4c6c582971da9000600d8005048a059c006846501060b84003826306c600bc04b8001004234ec6d481911b49008605f83bd053e37ac7a881911e91007e13184e70c2e349c017801f009a00c414f872700763ba471287371ddd007e149804c8037001401780d8801b00542e2802f000a02fc127801b01b2059c0b0801508ca020c2de800d05c204da00dc02f003500560028007041e005406a80b104da03fa00ac015000a083c003801f0862059c0528007000a10c40b380bd04c60d8c04182b7041e02440928029017e002c01f8085005a0034302805924c6046200fc0290037091406c4015800a083c003816102b20294033801180520362006c0e7059e0b7400d811f188e0a4c01a4007801a004400380c3047d001e05480a10d1e001a008c75b018616b4084818901c2159c0ba87b8801b00140f0800d0eb6002401780bf012e0084030400d800a01bc004802f017e02bc06c81670105001e22380a900ae22a2002c1e50186058c0b4815d000e0adc00280bd008a10c41538067057e01fc37b855d039e08fa002c06f0d160b1c014800506a60022002c00d000a0d8a006c069140e171408a80b7002e011c28d80aa800f023404182a70d1600a4138808d05f22dfc0248cf506fe003c042800b022a07640644003800e000c0084007818605dc1c58015000e014400686950086007c0e68363013a139427780fd00720a9c02d401f800e014400686950086000c0bb8015071603f40eb83630066007c04c81e50951007e0bb838b01ea001c028800d0d2a010c00a802503ae0d8c01981bf013603f40f281f8802b003400a802f01fe03b200ac00702ee000c02881db016a010a003c00300a205dc0c2800d002a03d407e838b030e1184179807d005e049c11281e50006014407c80070286074a00ac00300a2061c2ca8177030a0e2c07e84a9055a005439d8131005e070c009401582ee000c0288187030a0054015800d01ea03f4225872f039e0bc400f8f0f1e963bfc7a68ee70bb20a540a2402b80d601bc001806501d200bc015401585620032009c1e503cd003604a8003800600341b1400381860d6c001835307c204cc07e80510202005409d8013054e07ba00ac051020204cc00a805e8023012c008405580aa0172051c0a3002102fe11b80108173116402e40b59afa0042058c0ef002102be0de801081570d2c008405b80b60042004c0090021029e02e8269002101ce039805c803f0d7c00f40a584de0042050c40500b902664238010812f0d7c0c640918b4a0042043c3bb00b901ee7bf805c80eb316c02e406d983a0172035c1fb00b9019e335801080cb084402e405787560172010c35f044d00362d680510006003406181cd08de005408480110976008404386e902820bfc13b86010512159c0bd809f0fca3fcc411856d0e450036006803d8b5a0422019c033006d00360018471071603d402886c5007a0034001828b01fa014411e8004801b0a2c362800d000603f402882c500ae08f423282f880af000c3628471071603d4028803d804202e40d081cd004a13bc0df8150801b000c238838b01fa014403d815710c601940df80b5004202e40d08150800700541f9800301860144006803d00ae01943ad805106ae05ac25d8083056e04e202bc00300a202fc0c5813f034d00361388003018601440338057017a14b403681b900d60032036c4d106ad01ae05280a703bd019e13880030186005402880670a5a14e404182b700d601240a5819507c501ae11c863c80cf09c401b836304ca003645283568007030c02881010006066c0f283e28007014400a80c300d60084033852d0106084c29c81010e5e0b8c0f28003001a0a5416e406782020794033406b818600543ad83f306ad019e006803502920daa01cc00b065a0d4c01c405780ae079a028c13500a101860c9833e809714b4025405182ee014202ac3ab03f6120424b405383ba06c2028c0fb0097054c23d403980ce027c0584029802a00bc0148039009601441474039802a10c4017806d00c200e42c78593001600241ab4039805200bc0028015086201b4030805500520a2c01780eb04a201a401c80750b8a01ac6968053011a03b43288179005a03c40d7800880a70a2c03580691a5a00bc075825100c20adc15a82cd05920e0c0df817f02321be437586c300a501d6014828b140e01b201cc5250a3a181401c406d805200bc14e406b805e13bc27482c90245018627f80968073149c11d819f00d61a24094922280530d8c014803905ee0adc17e83c5002a015401780eb0862079c0258065002214b4344819f03ae02b406b8383027205cc2c8852700da01d2029c09706b900e601c802906c6018400a8055005e012c04884e90132014c3448271011a067c15b83828133005404ac177086102460258595002a015401780eb024606d412982b701ae067c230852680c300bc0f3403980520d8c01781e7002a0154017804b0122) (ReplayFast.packedGroup 4 0x1d6c0dd8003025e0004002808f000e05c401b806306c612bc056400782520016081800d000e042c0008005023a01e40b7822f0a5e1d243f387bb23861294211818900ea150c2ee810b000205bc11787490fca208c2d681090d5e48b4319845d0106051c04982e107223702006c00702160004002816f045e047403c852f0b2e1d243f387bb23860f7425284230bba100c21c87e303aa121c2fb800d02320d8c30487fb0ffa1f847f487630f1629246b983051c720a8c7254005894a159400080dd000a08bc0b287490fca1f047be83d70002017a003c4a50002001c008400d894a1594000800d0216001c11781dd00ee037400a859b0a0e3e3c3e380bf0f82437a00ac007094a15943f187e503aa1f047c78f7d08020f5c029400d894a10e42b28001002a14bc3a480070fc61f943cc87c1001a007c231801b02ca008406d81c124d608ac03681e9073600f435787dd06ce08b402082288043000400a800d031212943a487e30fca1f042b2801f1efa10e4231801b02ca100c0ea84870c2a0f741ed83cf000e14bc0e58113006e00840128343018100961d08c351b5a07cc35280b30221008600080370c6e202438a871d0f16022c1828d5c803f000406e801b81120472006c16f01ba003200ac001045e0602008c22f00c500363a487e50f82)) (q (ReplayFast.packedGroup 2 0x1e5c04384a304da029a004c0030011002e001800a800f000c003800b8eb6025c004c001091204ba003c0030002165c00c800907c201bc07580e9016202e4122868b005204540968187000e0612004c32d0011001e001800100de02c4005801900e601ec05385550026003c93140058006008c00b81988003) (ReplayFast.packedGroup 1 0x6240dd8003000204bc90787e5104616b4084875b01761aac0058007049e48b4319806f010600140278199003a033406580090736))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28111 : (runProg 6 (evenMask 217) (s28111,get4 s28111 0) p28111).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [33, 54] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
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
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  intro h16 h22 h27 h30 h56 h64 h78 h87 h88 h91 h92 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u123 := (R u128 (R u124 (R u92 Z3085 92) 124) 128)
  have u122 := (R u128 (R u124 (R u92 Z3091 92) 124) 128)
  have u116 := (R u128 (R u124 (R u92 Z3096 92) 124) 128)
  have u108 := (R u128 (R u124 (R u92 Z3097 92) 124) 128)
  have good : Claims4 f s28111 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3799,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z665 u78 78),Z5197,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1784,(R Z6152 u116 116),Z1784,Z1784⟩,⟨(R u113 Z2613 113),(R Z7138 u30 30),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z152,(R Z4348 u22 22),Z152,Z152⟩,⟨(R Z960 u27 27),(R (R Z5439 u22 22) u56 56),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1995,(R Z6356 u88 88),Z1995,Z1995⟩,⟨Z2869,(R (R Z7364 u16 16) u30 30),Z2869,Z2869⟩⟩,⟨⟨(R Z295 u78 78),(R Z4718 u56 56),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R Z1222 u22 22) u23 23),(R (R Z5674 u27 27) u91 91),(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,⟨(R (R Z2204 u108 108) u122 122),(R Z6592 u30 30),(R (R Z2204 u108 108) u122 122),(R (R Z2204 u108 108) u122 122)⟩,⟨Z3317,(R (R Z7652 u30 30) u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4994 u27 27) u91 91),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1518,Z5852,Z1518,Z1518⟩,⟨(R u109 Z2363 109),(R Z6804 u122 122),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3868,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z756,(R (R Z5256 u27 27) u91 91),Z756,Z756⟩,⟨Z1859,(R Z6214 u116 116),Z1859,Z1859⟩,⟨(R u113 Z2708 113),(R Z7193 u30 30),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z179,(R (R Z4476 u27 27) u91 91),Z179,Z179⟩,⟨(R u92 Z1017 92),(R (R Z5484 u22 22) u56 56),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z2049,(R Z6404 u88 88),Z2049,Z2049⟩,⟨(R Z2970 u60 60),(R (R Z7393 u16 16) u122 122),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u87 Z332 87),(R (R Z4787 u27 27) u91 91),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1299,(R (R (R Z5694 u27 27) u56 56) u91 91),Z1299,Z1299⟩,⟨(R u107 Z2235 107),Z6662,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3359,(R (R Z7703 u30 30) u122 122),Z3359,Z3359⟩⟩,⟨⟨Z489,(R Z5053 u56 56),Z489,Z489⟩,⟨Z1582,Z5986,Z1582,Z1582⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6853 u30 30),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4072,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z827 u78 78),(R (R (R Z5315 u22 22) u27 27) u91 91),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u109 Z1924 109),(R Z6262 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2772,(R (R Z7302 u16 16) u116 116),Z2772,Z2772⟩⟩,⟨⟨(R u1 Z200 1),(R (R (R Z4498 u27 27) u56 56) u91 91),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1093,Z5608,Z1093,Z1093⟩,⟨Z2081,(R (R Z6457 u30 30) u88 88),Z2081,Z2081⟩,⟨(R u109 Z3151 109),(R Z7455 u30 30),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z357,(R (R Z4841 u27 27) u91 91),Z357,Z357⟩,⟨Z1341,Z5753,Z1341,Z1341⟩,⟨(R u45 Z2312 45),(R Z6726 u116 116),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3433,(R (R Z7787 u30 30) u116 116),Z3433,Z3433⟩⟩,⟨⟨(R u107 Z545 107),(R Z5083 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u128 Z1655 128),Z6032,(R u128 Z1655 128),(R u128 Z1655 128)⟩,⟨(R u113 Z2510 113),(R Z6918 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4168 u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z908 u22 22),(R Z5378 u56 56),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1965,(R Z6304 u88 88),Z1965,Z1965⟩,⟨(R (R Z2810 u23 23) u56 56),(R (R Z7327 u16 16) u116 116),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨Z258,Z4581,Z258,Z258⟩,⟨(R u87 Z1185 87),(R (R Z5654 u27 27) u91 91),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2100,Z6518,Z2100,Z2100⟩,⟨(R u128 Z3246 128),(R (R Z7534 u30 30) u116 116),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z388,(R Z4899 u56 56),Z388,Z388⟩,⟨Z1477,Z5781,Z1477,Z1477⟩,⟨Z2329,(R (R Z6770 u16 16) u30 30),Z2329,Z2329⟩,Z3488⟩,⟨⟨(R u92 Z603 92),(R (R (R Z5137 u27 27) u78 78) u91 91),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1754,(R Z6108 u16 16),Z1754,Z1754⟩,⟨(R u49 Z2527 49),(R (R Z6977 u88 88) u116 116),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3813,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z695 u16 16) u30 30),(R (R (R Z5210 u22 22) u27 27) u91 91),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u107 Z1818 107),(R Z6162 u122 122),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R (R Z2650 u56 56) u60 60),(R (R Z7143 u30 30) u122 122),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z161,(R (R Z4422 u27 27) u91 91),Z161,Z161⟩,⟨(R Z986 u91 91),(R (R (R Z5445 u22 22) u27 27) u91 91),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z2018,Z6370,Z2018,Z2018⟩,⟨Z2893,(R (R (R Z7368 u16 16) u30 30) u122 122),Z2893,Z2893⟩⟩,⟨⟨(R Z299 u78 78),(R Z4751 u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R (R Z1226 u23 23) u56 56),(R (R Z5680 u27 27) u91 91),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨(R u43 Z2213 43),(R Z6610 u116 116),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3321,(R (R Z7656 u30 30) u88 88),Z3321,Z3321⟩⟩,⟨⟨Z460,(R (R (R Z4998 u27 27) u56 56) u91 91),Z460,Z460⟩,⟨Z1552,Z5868,Z1552,Z1552⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6821 u88 88),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3878,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z774,Z5268,Z774,Z774⟩,⟨Z1870,(R Z6234 u16 16),Z1870,Z1870⟩,⟨(R u113 Z2718 113),Z7242,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z184,(R (R Z4484 u27 27) u91 91),Z184,Z184⟩,⟨(R (R Z1038 u88 88) u116 116),(R (R Z5505 u22 22) u56 56),(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨Z2054,Z6420,Z2054,Z2054⟩,⟨Z3105,(R Z7402 u30 30),Z3105,Z3105⟩⟩,⟨⟨(R u87 Z336 87),Z4792,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1305,(R (R Z5700 u27 27) u91 91),Z1305,Z1305⟩,⟨(R u43 Z2243 43),(R (R Z6682 u116 116) u122 122),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3378,(R (R Z7771 u30 30) u116 116),Z3378,Z3378⟩⟩,⟨⟨Z505,(R Z5063 u78 78),Z505,Z505⟩,⟨(R u87 Z1606 87),(R Z5996 u30 30),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u49 Z2490 49),Z6860,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4076 u27 27) u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5356 u27 27) u91 91),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1939,(R (R Z6274 u16 16) u116 116),Z1939,Z1939⟩,⟨Z2776,(R Z7307 u16 16),Z2776,Z2776⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4506 u27 27) u91 91),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1129,Z5612,Z1129,Z1129⟩,⟨Z2086,(R Z6464 u88 88),Z2086,Z2086⟩,⟨(R (R Z3182 u30 30) u64 64),Z7462,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z365,(R (R (R Z4845 u27 27) u56 56) u91 91),Z365,Z365⟩,⟨Z1350,Z5763,Z1350,Z1350⟩,⟨(R u109 Z2316 109),(R Z6739 u30 30),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3439,(R Z7798 u116 116),Z3439,Z3439⟩⟩,⟨⟨(R Z559 u91 91),(R (R (R (R Z5090 u22 22) u27 27) u78 78) u91 91),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u128 (R u92 Z1664 92) 128),Z6048,(R u128 (R u92 Z1664 92) 128),(R u128 (R u92 Z1664 92) 128)⟩,⟨(R u113 Z2514 113),(R Z6925 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4188 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z925,Z5383,Z925,Z925⟩,⟨Z1976,Z6318,Z1976,Z1976⟩,⟨Z2819,(R (R Z7335 u16 16) u88 88),Z2819,Z2819⟩⟩,⟨⟨(R Z270 u22 22),Z4588,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u87 Z1189 87),(R (R Z5658 u27 27) u91 91),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6570 u30 30),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u128 (R u124 Z3295 124) 128),(R Z7547 u116 116),(R u128 (R u124 Z3295 124) 128),(R u128 (R u124 Z3295 124) 128)⟩⟩,⟨⟨Z397,(R Z4916 u78 78),Z397,Z397⟩,⟨(R Z1491 u30 30),Z5797,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u45 Z2333 45),(R Z6775 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3495⟩,⟨⟨Z618,(R Z5152 u78 78),Z618,Z618⟩,⟨Z1769,Z6116,Z1769,Z1769⟩,⟨(R u49 Z2531 49),(R Z7005 u30 30),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3823,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z746 u16 16),(R (R Z5247 u27 27) u91 91),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u107 Z1830 107),Z6178,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R (R Z2654 u56 56) u60 60),(R Z7175 u16 16),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨Z166,Z4448,Z166,Z166⟩,⟨Z993,(R (R (R Z5449 u22 22) u27 27) u91 91),Z993,Z993⟩,⟨Z2032,Z6380,Z2032,Z2032⟩,⟨(R (R Z2942 u122 122) u123 123),(R Z7377 u16 16),(R (R Z2942 u122 122) u123 123),(R (R Z2942 u122 122) u123 123)⟩⟩,⟨⟨Z315,(R Z4760 u78 78),Z315,Z315⟩,⟨Z1261,(R (R Z5685 u27 27) u91 91),Z1261,Z1261⟩,⟨(R u43 Z2218 43),Z6618,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z3326,(R (R Z7662 u88 88) u116 116),Z3326,Z3326⟩⟩,⟨⟨Z472,Z5013,Z472,Z472⟩,⟨Z1563,(R Z5966 u16 16),Z1563,Z1563⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6825 u88 88),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3557⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3882,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z809,Z5272,Z809,Z809⟩,⟨(R (R Z1887 u108 108) u116 116),(R Z6242 u16 16),(R (R Z1887 u108 108) u116 116),(R (R Z1887 u108 108) u116 116)⟩,⟨Z2731,Z7266,Z2731,Z2731⟩⟩,⟨⟨Z188,(R (R Z4490 u27 27) u91 91),Z188,Z188⟩,⟨(R (R Z1065 u22 22) u23 23),(R (R Z5591 u27 27) u91 91),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2062,(R Z6430 u116 116),Z2062,Z2062⟩,⟨(R u45 Z3121 45),(R (R Z7425 u30 30) u88 88),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u87 Z343 87),(R (R Z4826 u27 27) u91 91),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1316,(R (R Z5707 u27 27) u91 91),Z1316,Z1316⟩,⟨(R u43 Z2249 43),Z6713,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3388,(R Z7776 u30 30),Z3388,Z3388⟩⟩,⟨⟨Z509,(R Z5071 u78 78),Z509,Z509⟩,⟨(R u87 Z1618 87),Z6006,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2495 49),Z6871,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4132 u22 22) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5361 u27 27) u91 91),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1949,(R Z6282 u16 16),Z1949,Z1949⟩,⟨Z2781,(R Z7313 u16 16),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z227 65),Z4524,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1139,Z5619,Z1139,Z1139⟩,⟨Z2090,(R (R Z6476 u88 88) u116 116),Z2090,Z2090⟩,⟨(R Z3209 u122 122),(R Z7492 u30 30),(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨(R Z375 u16 16),Z4860,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u92 Z1453 92),Z5768,(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨(R u109 Z2321 109),(R Z6748 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3455,(R Z7809 u116 116),Z3455,Z3455⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R (R Z5128 u27 27) u78 78) u91 91),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6068 u30 30),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2518 113),Z6935,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4208 u27 27) u91 91),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z931,Z5392,Z931,Z931⟩,⟨Z1985,Z6328,Z1985,Z1985⟩,⟨Z2827,(R (R (R Z7341 u16 16) u88 88) u122 122),Z2827,Z2827⟩⟩,⟨⟨Z276,Z4624,Z276,Z276⟩,⟨(R u87 Z1193 87),(R (R Z5663 u27 27) u91 91),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2155,(R Z6577 u30 30),Z2155,Z2155⟩,⟨(R u128 (R u124 Z3302 124) 128),(R (R Z7569 u30 30) u88 88),(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4962 u22 22) u56 56),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1497,Z5816,Z1497,Z1497⟩,⟨(R u45 Z2337 45),(R Z6784 u30 30),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3501⟩,⟨⟨(R u45 Z628 45),(R Z5167 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1773,Z6128,Z1773,Z1773⟩,⟨(R u113 Z2558 113),(R (R Z7056 u16 16) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3847,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z751,(R (R Z5251 u27 27) u91 91),Z751,Z751⟩,⟨Z1850,(R Z6200 u30 30),Z1850,Z1850⟩,⟨(R u49 Z2688 49),(R Z7182 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z174,(R (R Z4472 u27 27) u91 91),Z174,Z174⟩,⟨Z1001,(R (R Z5460 u22 22) u56 56),Z1001,Z1001⟩,⟨Z2044,Z6388,Z2044,Z2044⟩,⟨Z2963,(R Z7385 u16 16),Z2963,Z2963⟩⟩,⟨⟨Z328,(R (R Z4772 u27 27) u91 91),Z328,Z328⟩,⟨Z1279,(R (R (R Z5689 u27 27) u56 56) u91 91),Z1279,Z1279⟩,⟨(R u43 Z2224 43),(R Z6636 u116 116),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3351,(R (R Z7673 u88 88) u116 116),Z3351,Z3351⟩⟩,⟨⟨Z483,Z5040,Z483,Z483⟩,⟨(R Z1571 u78 78),Z5974,(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R Z2456 u64 64),(R Z6849 u30 30),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4004 u27 27) u91 91),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z823,(R Z5288 u56 56),Z823,Z823⟩,⟨(R u45 Z1892 45),(R Z6252 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R (R Z2757 u22 22) u56 56),(R (R Z7295 u16 16) u88 88),(R (R Z2757 u22 22) u56 56),(R (R Z2757 u22 22) u56 56)⟩⟩,⟨⟨Z192,(R (R Z4494 u27 27) u91 91),Z192,Z192⟩,⟨(R u87 Z1072 87),(R (R Z5596 u27 27) u91 91),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2077,Z6438,Z2077,Z2077⟩,⟨(R u109 Z3143 109),Z7437,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z348,Z4837,Z348,Z348⟩,⟨(R u92 Z1334 92),Z5731,(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨(R u45 Z2301 45),(R Z6722 u30 30),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3399,(R (R Z7782 u30 30) u116 116),Z3399,Z3399⟩⟩,⟨⟨(R u43 Z516 43),(R Z5078 u78 78),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),Z6014,(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2506 113),(R Z6889 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3653⟩⟩,⟨⟨⟨Z87,(R (R (R Z4144 u27 27) u78 78) u91 91),Z87,Z87⟩,⟨(R Z904 u22 22),Z5371,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1956,Z6294,Z1956,Z1956⟩,⟨Z2787,(R Z7321 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z239 65),Z4558,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1143 u88 88),Z5637,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2094,Z6504,Z2094,Z2094⟩,⟨(R Z3235 u64 64),(R (R Z7507 u88 88) u116 116),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z381,(R Z4872 u56 56),Z381,Z381⟩,⟨(R u124 (R u92 Z1458 92) 124),Z5774,(R u124 (R u92 Z1458 92) 124),(R u124 (R u92 Z1458 92) 124)⟩,⟨(R u109 Z2325 109),(R Z6765 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3462⟩,⟨⟨Z596,(R (R (R Z5132 u27 27) u78 78) u91 91),Z596,Z596⟩,⟨Z1742,Z6092,Z1742,Z1742⟩,⟨(R u49 Z2523 49),(R Z6954 u116 116),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3733⟩⟩,⟨⟨⟨Z141,(R Z4318 u22 22),Z141,Z141⟩,⟨Z936,(R (R (R Z5431 u22 22) u27 27) u91 91),Z936,Z936⟩,⟨Z1991,Z6336,Z1991,Z1991⟩,⟨(R u87 Z2832 87),(R Z7349 u16 16),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z286,(R Z4680 u56 56),Z286,Z286⟩,⟨(R (R u87 Z1197 87) u88 88),(R (R Z5667 u27 27) u91 91),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2178,(R (R Z6584 u30 30) u116 116),Z2178,Z2178⟩,⟨(R u128 (R u124 Z3307 124) 128),(R (R Z7600 u30 30) u116 116),(R u128 (R u124 Z3307 124) 128),(R u128 (R u124 Z3307 124) 128)⟩⟩,⟨⟨(R u65 Z434 65),Z4990,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1514,Z5830,Z1514,Z1514⟩,⟨(R u109 Z2357 109),(R Z6794 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3519⟩,⟨⟨(R u109 Z659 109),(R Z5176 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1779,Z6142,Z1779,Z1779⟩,⟨(R u49 Z2579 49),(R Z7090 u116 116),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3800,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z692 u16 16) u30 30),Z5198,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u43 Z1789 43),Z6154,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2614 113),(R Z7139 u30 30),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z158,(R (R Z4356 u22 22) u56 56),Z158,Z158⟩,⟨(R u87 Z968 87),(R Z5442 u22 22),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1996,Z6358,Z1996,Z1996⟩,⟨(R u128 Z2874 128),(R (R (R Z7365 u16 16) u30 30) u116 116),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨Z296,Z4732,Z296,Z296⟩,⟨(R (R (R Z1223 u22 22) u23 23) u56 56),(R (R Z5675 u27 27) u91 91),(R (R (R Z1223 u22 22) u23 23) u56 56),(R (R (R Z1223 u22 22) u23 23) u56 56)⟩,⟨(R (R Z2205 u108 108) u122 122),(R (R Z6594 u30 30) u122 122),(R (R Z2205 u108 108) u122 122),(R (R Z2205 u108 108) u122 122)⟩,⟨Z3318,(R (R Z7653 u30 30) u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4995 u27 27) u91 91),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1546,Z5856,Z1546,Z1546⟩,⟨(R Z2381 u78 78),(R Z6809 u30 30),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3874,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z758,(R (R Z5257 u27 27) u91 91),Z758,Z758⟩,⟨Z1862,(R Z6216 u116 116),Z1862,Z1862⟩,⟨(R u113 Z2712 113),Z7196,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z180,(R (R Z4478 u27 27) u91 91),Z180,Z180⟩,⟨Z1018,(R Z5493 u22 22),Z1018,Z1018⟩,⟨Z2050,Z6406,Z2050,Z2050⟩,⟨Z2971,Z7398,Z2971,Z2971⟩⟩,⟨⟨Z333,Z4789,Z333,Z333⟩,⟨(R Z1301 u91 91),(R (R Z5696 u27 27) u91 91),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨(R u107 Z2237 107),Z6664,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3372,(R Z7721 u122 122),Z3372,Z3372⟩⟩,⟨⟨Z495,Z5056,Z495,Z495⟩,⟨Z1588,Z5988,Z1588,Z1588⟩,⟨(R u128 Z2477 128),(R (R Z6854 u30 30) u122 122),(R u128 Z2477 128),(R u128 Z2477 128)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4073 u27 27) u91 91),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z828,(R (R Z5352 u27 27) u91 91),Z828,Z828⟩,⟨(R u109 Z1925 109),(R Z6264 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2773,(R Z7303 u16 16),Z2773,Z2773⟩⟩,⟨⟨(R u1 Z205 1),(R (R (R Z4499 u27 27) u56 56) u91 91),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1126,Z5609,Z1126,Z1126⟩,⟨Z2082,(R (R Z6458 u30 30) u88 88),Z2082,Z2082⟩,⟨Z3153,(R (R Z7456 u30 30) u116 116),Z3153,Z3153⟩⟩,⟨⟨Z359,(R (R Z4842 u27 27) u91 91),Z359,Z359⟩,⟨(R u92 Z1344 92),Z5754,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u109 Z2313 109),(R Z6732 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3434,(R (R Z7788 u30 30) u116 116),Z3434,Z3434⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z5084 u56 56) u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u92 Z1657 92),(R Z6038 u16 16),(R u92 Z1657 92),(R u92 Z1657 92)⟩,⟨(R u113 Z2511 113),(R (R Z6920 u16 16) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4172 u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z920,Z5380,Z920,Z920⟩,⟨Z1967,Z6306,Z1967,Z1967⟩,⟨(R (R Z2811 u23 23) u56 56),(R (R Z7330 u16 16) u122 122),(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩⟩,⟨⟨Z262,Z4582,Z262,Z262⟩,⟨(R u87 Z1186 87),(R (R Z5655 u27 27) u91 91),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2101,Z6520,Z2101,Z2101⟩,⟨(R Z3263 u123 123),(R Z7535 u30 30),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨Z390,Z4903,Z390,Z390⟩,⟨Z1484,(R Z5784 u56 56),Z1484,Z1484⟩,⟨(R u45 Z2330 45),(R Z6772 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3489⟩,⟨⟨(R u92 Z605 92),(R Z5138 u78 78),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1755,Z6110,Z1755,Z1755⟩,⟨(R u49 Z2528 49),(R Z7001 u30 30),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3816,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z696 u30 30),(R (R Z5235 u27 27) u91 91),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u107 Z1819 107),(R Z6170 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2651 u56 56),Z7152,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z162,(R (R Z4423 u27 27) u91 91),Z162,Z162⟩,⟨Z989,(R (R (R Z5446 u22 22) u27 27) u91 91),Z989,Z989⟩,⟨Z2020,Z6372,Z2020,Z2020⟩,⟨(R u49 Z2898 49),(R Z7371 u16 16),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z300,(R Z4752 u78 78),Z300,Z300⟩,⟨(R (R Z1227 u22 22) u56 56),(R (R Z5681 u27 27) u91 91),(R (R Z1227 u22 22) u56 56),(R (R Z1227 u22 22) u56 56)⟩,⟨(R u43 Z2214 43),(R Z6612 u116 116),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3322,(R (R Z7657 u30 30) u88 88),Z3322,Z3322⟩⟩,⟨⟨Z466,(R (R Z5000 u27 27) u91 91),Z466,Z466⟩,⟨Z1554,Z5958,Z1554,Z1554⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6822 u88 88),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3879,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z775,Z5269,Z775,Z775⟩,⟨Z1876,(R Z6236 u16 16),Z1876,Z1876⟩,⟨(R u113 Z2719 113),(R Z7259 u30 30),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z185,(R (R Z4486 u27 27) u91 91),Z185,Z185⟩,⟨Z1042,(R (R Z5587 u27 27) u91 91),Z1042,Z1042⟩,⟨Z2056,Z6422,Z2056,Z2056⟩,⟨(R u45 Z3108 45),Z7404,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u87 Z340 87),Z4794,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R Z1306 u91 91),(R (R Z5701 u27 27) u91 91),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u43 Z2244 43),(R (R Z6684 u116 116) u122 122),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3380,(R Z7772 u30 30),Z3380,Z3380⟩⟩,⟨⟨(R Z506 u78 78),(R Z5065 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u87 Z1612 87),Z5998,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u49 Z2491 49),Z6863,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4088,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z5357 u27 27) u91 91),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1943,(R (R Z6276 u16 16) u116 116),Z1943,Z1943⟩,⟨Z2777,(R (R Z7308 u16 16) u88 88),Z2777,Z2777⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4508 u27 27) u91 91),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1130,(R Z5613 u56 56),Z1130,Z1130⟩,⟨Z2087,(R Z6466 u88 88),Z2087,Z2087⟩,⟨(R u128 Z3186 128),(R Z7469 u116 116),(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩,⟨⟨Z366,(R (R Z4847 u27 27) u91 91),Z366,Z366⟩,⟨(R Z1358 u122 122),(R Z5764 u56 56),(R Z1358 u122 122),(R Z1358 u122 122)⟩,⟨(R u109 Z2317 109),Z6740,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3451,(R Z7803 u116 116),Z3451,Z3451⟩⟩,⟨⟨Z565,(R (R (R Z5115 u27 27) u78 78) u91 91),Z565,Z565⟩,⟨(R u128 Z1667 128),Z6050,(R u128 Z1667 128),(R u128 Z1667 128)⟩,⟨(R u113 Z2515 113),(R Z6926 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4205 u27 27) u91 91),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z926,Z5384,Z926,Z926⟩,⟨Z1981,Z6320,Z1981,Z1981⟩,⟨(R u87 Z2820 87),(R (R Z7337 u16 16) u88 88),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R Z271 u22 22),Z4592,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R u87 Z1190 87),(R (R (R Z5659 u27 27) u56 56) u91 91),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6572 u30 30),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u128 (R u124 Z3296 124) 128),(R Z7552 u116 116),(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4920 u78 78),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1493,(R Z5798 u56 56),Z1493,Z1493⟩,⟨(R u45 Z2334 45),Z6779,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3496⟩,⟨⟨(R u45 Z622 45),(R Z5160 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1770,Z6118,Z1770,Z1770⟩,⟨(R u49 Z2532 49),(R Z7011 u116 116),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3825,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z747 u16 16),(R (R Z5248 u27 27) u91 91),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1833,Z6182,Z1833,Z1833⟩,⟨Z2681,(R (R Z7176 u16 16) u88 88),Z2681,Z2681⟩⟩,⟨⟨Z167,Z4466,Z167,Z167⟩,⟨Z995,(R (R (R (R Z5450 u22 22) u27 27) u56 56) u91 91),Z995,Z995⟩,⟨Z2038,(R Z6382 u116 116),Z2038,Z2038⟩,⟨Z2952,(R (R Z7378 u16 16) u116 116),Z2952,Z2952⟩⟩,⟨⟨Z318,(R Z4761 u78 78),Z318,Z318⟩,⟨(R Z1275 u27 27),(R (R Z5686 u27 27) u91 91),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨(R u43 Z2221 43),(R Z6622 u122 122),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z3327,(R (R Z7668 u88 88) u116 116),Z3327,Z3327⟩⟩,⟨⟨Z475,Z5020,Z475,Z475⟩,⟨(R Z1566 u78 78),(R Z5968 u16 16),(R Z1566 u78 78),(R Z1566 u78 78)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6826 u88 88),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3559⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3884,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z810,Z5275,Z810,Z810⟩,⟨(R (R Z1888 u108 108) u116 116),(R Z6244 u16 16),(R (R Z1888 u108 108) u116 116),(R (R Z1888 u108 108) u116 116)⟩,⟨Z2734,(R Z7281 u122 122),Z2734,Z2734⟩⟩,⟨⟨Z189,(R (R Z4491 u27 27) u91 91),Z189,Z189⟩,⟨(R Z1067 u22 22),(R (R Z5592 u27 27) u91 91),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z2064,(R Z6432 u116 116),Z2064,Z2064⟩,⟨(R u109 Z3137 109),(R Z7428 u88 88),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z344,Z4827,Z344,Z344⟩,⟨Z1317,Z5709,Z1317,Z1317⟩,⟨(R u43 Z2251 43),(R Z6715 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3392,(R (R Z7777 u30 30) u116 116),Z3392,Z3392⟩⟩,⟨⟨(R Z510 u78 78),(R Z5072 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1621 u91 91),Z6008,(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨(R u49 Z2499 49),(R Z6872 u122 122),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4140 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5362 u27 27) u91 91),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1950,(R Z6284 u16 16),Z1950,Z1950⟩,⟨Z2782,(R (R Z7315 u16 16) u116 116),Z2782,Z2782⟩⟩,⟨⟨(R u65 Z231 65),Z4532,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1140,Z5624,Z1140,Z1140⟩,⟨Z2091,(R Z6480 u88 88),Z2091,Z2091⟩,⟨Z3211,(R (R Z7503 u30 30) u88 88),Z3211,Z3211⟩⟩,⟨⟨(R Z377 u16 16),Z4861,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u124 (R u92 Z1454 92) 124),Z5769,(R u124 (R u92 Z1454 92) 124),(R u124 (R u92 Z1454 92) 124)⟩,⟨(R u109 Z2322 109),(R Z6755 u30 30),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3456⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R (R Z5129 u27 27) u78 78) u91 91),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6070,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2520 113),Z6939,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4224,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z932,Z5398,Z932,Z932⟩,⟨Z1986,(R Z6330 u116 116),Z1986,Z1986⟩,⟨(R u87 Z2828 87),(R (R Z7344 u16 16) u30 30),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z277,Z4676,Z277,Z277⟩,⟨(R u87 Z1194 87),(R (R Z5664 u27 27) u91 91),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2175,(R Z6578 u30 30),Z2175,Z2175⟩,⟨(R u128 (R u124 Z3303 124) 128),(R (R Z7573 u88 88) u116 116),(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4965 u22 22),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1498,Z5818,Z1498,Z1498⟩,⟨(R u45 Z2338 45),Z6786,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3505⟩,⟨⟨(R u45 Z631 45),(R Z5171 u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1774,(R Z6134 u30 30),Z1774,Z1774⟩,⟨(R (R Z2574 u116 116) u122 122),(R (R Z7059 u16 16) u30 30),(R (R Z2574 u116 116) u122 122),(R (R Z2574 u116 116) u122 122)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3854,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z752,(R (R Z5252 u27 27) u91 91),Z752,Z752⟩,⟨Z1853,Z6202,Z1853,Z1853⟩,⟨(R u49 Z2692 49),(R (R Z7183 u16 16) u116 116),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z176,(R (R Z4473 u27 27) u91 91),Z176,Z176⟩,⟨Z1002,(R Z5473 u22 22),Z1002,Z1002⟩,⟨Z2046,Z6390,Z2046,Z2046⟩,⟨Z2964,(R (R Z7386 u16 16) u122 122),Z2964,Z2964⟩⟩,⟨⟨(R u87 Z329 87),Z4774,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1286,(R (R Z5691 u27 27) u91 91),Z1286,Z1286⟩,⟨(R u43 Z2225 43),Z6644,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3352,(R (R Z7678 u88 88) u116 116),Z3352,Z3352⟩⟩,⟨⟨Z484,Z5041,Z484,Z484⟩,⟨Z1572,Z5976,Z1572,Z1572⟩,⟨(R Z2457 u16 16),(R Z6850 u30 30),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4010,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z824 u78 78),(R Z5294 u56 56),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u45 Z1904 45),(R (R Z6257 u16 16) u30 30),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R (R Z2760 u22 22) u56 56),(R Z7296 u16 16),(R (R Z2760 u22 22) u56 56),(R (R Z2760 u22 22) u56 56)⟩⟩,⟨⟨Z193,(R (R Z4495 u27 27) u91 91),Z193,Z193⟩,⟨Z1076,(R (R Z5597 u27 27) u91 91),Z1076,Z1076⟩,⟨Z2078,(R Z6442 u122 122),Z2078,Z2078⟩,⟨(R u109 Z3145 109),Z7438,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z353,(R (R Z4838 u27 27) u91 91),Z353,Z353⟩,⟨(R u92 Z1335 92),Z5737,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u45 Z2309 45),Z6723,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3417,(R Z7783 u30 30),Z3417,Z3417⟩⟩,⟨⟨(R u43 Z519 43),(R Z5080 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z6016,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2507 113),(R Z6892 u30 30),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3654⟩⟩,⟨⟨⟨Z88,(R Z4148 u78 78),Z88,Z88⟩,⟨(R Z905 u22 22),Z5372,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1959,Z6296,Z1959,Z1959⟩,⟨Z2801,(R (R Z7323 u16 16) u30 30),Z2801,Z2801⟩⟩,⟨⟨Z244,Z4559,Z244,Z244⟩,⟨(R Z1144 u88 88),(R Z5639 u56 56),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2096,Z6506,Z2096,Z2096⟩,⟨(R Z3236 u64 64),(R Z7531 u30 30),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z383,Z4878,Z383,Z383⟩,⟨(R u124 (R u92 Z1459 92) 124),(R Z5775 u56 56),(R u124 (R u92 Z1459 92) 124),(R u124 (R u92 Z1459 92) 124)⟩,⟨(R u109 Z2326 109),(R Z6766 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3464⟩,⟨⟨(R u92 Z597 92),(R (R (R Z5133 u27 27) u78 78) u91 91),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨Z1743,(R Z6096 u122 122),Z1743,Z1743⟩,⟨(R u49 Z2524 49),(R (R Z6973 u30 30) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3735⟩⟩,⟨⟨⟨Z146,(R (R (R Z4322 u22 22) u27 27) u91 91),Z146,Z146⟩,⟨(R (R Z957 u23 23) u27 27),(R Z5432 u22 22),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1992,Z6338,Z1992,Z1992⟩,⟨(R u87 Z2833 87),(R (R Z7351 u16 16) u122 122),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z289,Z4692,Z289,Z289⟩,⟨(R (R u87 Z1198 87) u88 88),(R (R (R Z5668 u27 27) u56 56) u91 91),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2199,(R Z6586 u30 30),Z2199,Z2199⟩,⟨(R u128 (R u124 Z3308 124) 128),(R Z7601 u30 30),(R u128 (R u124 Z3308 124) 128),(R u128 (R u124 Z3308 124) 128)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4991 u27 27) u91 91),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1515,Z5837,Z1515,Z1515⟩,⟨(R u109 Z2358 109),(R Z6797 u30 30),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3521⟩,⟨⟨(R u109 Z660 109),(R Z5186 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1780,Z6146,Z1780,Z1780⟩,⟨(R u49 Z2586 49),(R (R Z7109 u30 30) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3810,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z693 u16 16),Z5203,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u43 Z1802 43),Z6156,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2617 113),(R (R Z7140 u30 30) u116 116),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z159,(R Z4367 u22 22),Z159,Z159⟩,⟨(R u87 Z969 87),(R (R (R Z5443 u22 22) u27 27) u91 91),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z2006,(R Z6366 u30 30),Z2006,Z2006⟩,⟨(R u128 Z2880 128),(R (R Z7366 u16 16) u30 30),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4739 u27 27) u91 91),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R (R (R Z1224 u22 22) u23 23) u56 56),(R (R (R Z5676 u27 27) u56 56) u91 91),(R (R (R Z1224 u22 22) u23 23) u56 56),(R (R (R Z1224 u22 22) u23 23) u56 56)⟩,⟨(R u43 Z2210 43),(R (R Z6596 u30 30) u122 122),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3319,(R (R Z7654 u30 30) u88 88),Z3319,Z3319⟩⟩,⟨⟨Z455,(R (R Z4996 u27 27) u91 91),Z455,Z455⟩,⟨Z1547,(R Z5858 u56 56),Z1547,Z1547⟩,⟨Z2382,Z6812,Z2382,Z2382⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3875,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z772,Z5258,Z772,Z772⟩,⟨Z1864,Z6222,Z1864,Z1864⟩,⟨(R u113 Z2713 113),(R Z7210 u116 116),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z182,(R (R Z4480 u27 27) u91 91),Z182,Z182⟩,⟨(R u92 Z1023 92),(R (R Z5495 u22 22) u56 56),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z2051,(R Z6414 u30 30),Z2051,Z2051⟩,⟨(R u43 Z3011 43),(R Z7399 u88 88),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u87 Z334 87),Z4790,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R Z1302 u91 91),(R (R Z5697 u27 27) u91 91),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨(R u107 Z2239 107),(R Z6668 u122 122),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3373,(R Z7769 u30 30),Z3373,Z3373⟩⟩,⟨⟨Z500,(R Z5057 u78 78),Z500,Z500⟩,⟨(R u87 Z1600 87),(R Z5993 u30 30),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u128 Z2481 128),Z6856,(R u128 Z2481 128),(R u128 Z2481 128)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4074 u27 27) u91 91),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z829 u78 78),(R (R Z5353 u27 27) u91 91),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u109 Z1930 109),(R Z6266 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2774,(R Z7304 u16 16),Z2774,Z2774⟩⟩,⟨⟨(R u1 Z206 1),(R (R (R Z4500 u27 27) u56 56) u91 91),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1127,Z5610,Z1127,Z1127⟩,⟨Z2084,(R (R Z6460 u30 30) u88 88),Z2084,Z2084⟩,⟨Z3158,(R Z7457 u30 30),Z3158,Z3158⟩⟩,⟨⟨Z360,(R (R Z4843 u27 27) u91 91),Z360,Z360⟩,⟨(R u92 Z1345 92),Z5755,(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u109 Z2314 109),Z6734,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3436,(R (R (R Z7789 u30 30) u116 116) u122 122),Z3436,Z3436⟩⟩,⟨⟨(R u107 Z551 107),(R Z5086 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u128 (R u92 Z1658 92) 128),(R Z6040 u16 16),(R u128 (R u92 Z1658 92) 128),(R u128 (R u92 Z1658 92) 128)⟩,⟨(R u113 Z2512 113),(R (R Z6923 u16 16) u30 30),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4176 u56 56) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z921,Z5381,Z921,Z921⟩,⟨Z1970,(R Z6314 u30 30),Z1970,Z1970⟩,⟨Z2816,(R (R Z7332 u16 16) u88 88),Z2816,Z2816⟩⟩,⟨⟨(R Z268 u22 22),Z4583,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u87 Z1187 87),(R (R Z5656 u27 27) u91 91),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6522,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u128 (R u124 Z3291 124) 128),(R Z7536 u30 30),(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩,⟨⟨Z392,(R Z4904 u78 78),Z392,Z392⟩,⟨(R Z1489 u30 30),Z5788,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2331 45),(R Z6773 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3491⟩,⟨⟨(R u92 Z608 92),(R Z5149 u78 78),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1756,Z6112,Z1756,Z1756⟩,⟨(R u49 Z2529 49),(R Z7003 u30 30),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3817,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z697 u16 16) u30 30),Z5237,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u107 Z1827 107),(R Z6172 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2652 u60 60),(R Z7158 u116 116),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z164,(R (R Z4424 u27 27) u91 91),Z164,Z164⟩,⟨Z990,(R (R (R Z5447 u22 22) u27 27) u91 91),Z990,Z990⟩,⟨Z2021,Z6374,Z2021,Z2021⟩,⟨(R u49 Z2902 49),(R (R Z7372 u16 16) u116 116),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z305,(R (R (R Z4756 u27 27) u78 78) u91 91),Z305,Z305⟩,⟨Z1254,(R (R Z5682 u27 27) u91 91),Z1254,Z1254⟩,⟨(R u43 Z2216 43),Z6614,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3324,(R Z7660 u88 88),Z3324,Z3324⟩⟩,⟨⟨Z470,(R (R Z5001 u27 27) u91 91),Z470,Z470⟩,⟨Z1556,Z5960,Z1556,Z1556⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6823 u88 88),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3880,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z776,Z5270,Z776,Z776⟩,⟨(R (R Z1884 u108 108) u116 116),(R Z6238 u16 16),(R (R Z1884 u108 108) u116 116),(R (R Z1884 u108 108) u116 116)⟩,⟨(R u113 Z2720 113),(R (R Z7260 u30 30) u116 116),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z186,(R (R Z4488 u27 27) u91 91),Z186,Z186⟩,⟨(R (R Z1063 u22 22) u23 23),(R (R Z5588 u27 27) u91 91),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z2058,Z6426,Z2058,Z2058⟩,⟨(R u45 Z3113 45),Z7405,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z341,(R (R (R Z4801 u22 22) u27 27) u91 91),Z341,Z341⟩,⟨Z1307,(R (R (R Z5703 u27 27) u56 56) u91 91),Z1307,Z1307⟩,⟨(R u43 Z2246 43),Z6692,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3382,(R Z7773 u30 30),Z3382,Z3382⟩⟩,⟨⟨(R Z507 u78 78),(R Z5066 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u87 Z1613 87),Z6000,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u49 Z2492 49),(R Z6869 u116 116),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4100,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z5358 u27 27) u91 91),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1946,(R Z6278 u16 16),Z1946,Z1946⟩,⟨Z2778,(R Z7309 u16 16),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4510 u27 27) u91 91),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1131,Z5615,Z1131,Z1131⟩,⟨Z2088,(R Z6468 u88 88),Z2088,Z2088⟩,⟨(R u128 Z3198 128),(R Z7474 u116 116),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨Z369,(R (R Z4848 u27 27) u91 91),Z369,Z369⟩,⟨(R u92 Z1450 92),Z5766,(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨(R u109 Z2319 109),Z6742,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3452,Z7804,Z3452,Z3452⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z5117 u78 78),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u128 (R u92 Z1670 92) 128),(R Z6056 u88 88),(R u128 (R u92 Z1670 92) 128),(R u128 (R u92 Z1670 92) 128)⟩,⟨(R u113 Z2516 113),(R (R Z6927 u16 16) u116 116),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4206 u27 27) u91 91),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z927,Z5385,Z927,Z927⟩,⟨Z1982,Z6322,Z1982,Z1982⟩,⟨(R u87 Z2822 87),(R (R (R Z7338 u16 16) u88 88) u116 116),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R Z272 u22 22),Z4596,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u87 Z1191 87),(R (R Z5661 u27 27) u91 91),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6574 u30 30),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u128 (R u124 Z3297 124) 128),(R Z7557 u116 116),(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4925 u27 27) u91 91),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1494,(R Z5807 u56 56),Z1494,Z1494⟩,⟨(R u45 Z2335 45),(R Z6781 u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3498⟩,⟨⟨(R u45 Z625 45),(R Z5165 u78 78),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1771,(R Z6124 u88 88),Z1771,Z1771⟩,⟨(R u113 Z2554 113),(R Z7044 u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z748 u16 16),(R (R Z5249 u27 27) u91 91),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1837,Z6190,Z1837,Z1837⟩,⟨(R u49 Z2682 49),(R Z7177 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z172,(R (R Z4469 u27 27) u91 91),Z172,Z172⟩,⟨Z996,(R (R (R Z5452 u22 22) u27 27) u91 91),Z996,Z996⟩,⟨Z2041,(R Z6384 u116 116),Z2041,Z2041⟩,⟨Z2953,(R Z7379 u16 16),Z2953,Z2953⟩⟩,⟨⟨(R Z321 u23 23),(R Z4763 u78 78),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R Z1276 u27 27),(R (R Z5687 u27 27) u91 91),(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨(R u43 Z2222 43),(R Z6624 u122 122),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3328,(R Z7669 u88 88),Z3328,Z3328⟩⟩,⟨⟨Z478,Z5024,Z478,Z478⟩,⟨(R Z1568 u78 78),Z5970,(R Z1568 u78 78),(R Z1568 u78 78)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6833,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3560⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3885,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z811,Z5276,Z811,Z811⟩,⟨(R (R Z1889 u108 108) u116 116),(R (R Z6248 u16 16) u88 88),(R (R Z1889 u108 108) u116 116),(R (R Z1889 u108 108) u116 116)⟩,⟨Z2742,(R Z7293 u16 16),Z2742,Z2742⟩⟩,⟨⟨Z190,(R (R Z4492 u27 27) u91 91),Z190,Z190⟩,⟨(R u87 Z1070 87),(R (R Z5593 u27 27) u91 91),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2067,Z6434,Z2067,Z2067⟩,⟨(R u109 Z3139 109),(R (R Z7429 u88 88) u116 116),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u87 Z345 87),Z4828,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1327,Z5710,Z1327,Z1327⟩,⟨(R u45 Z2299 45),Z6717,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3394,(R Z7778 u30 30),Z3394,Z3394⟩⟩,⟨⟨(R Z511 u78 78),(R (R (R Z5076 u27 27) u78 78) u91 91),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1625,(R Z6010 u116 116),Z1625,Z1625⟩,⟨(R u49 Z2500 49),(R (R Z6876 u116 116) u122 122),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4141 u27 27) u78 78) u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5363,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1953,(R (R Z6286 u16 16) u122 122),Z1953,Z1953⟩,⟨Z2783,(R Z7316 u16 16),Z2783,Z2783⟩⟩,⟨⟨(R u65 Z232 65),Z4548,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1141,Z5626,Z1141,Z1141⟩,⟨Z2092,(R Z6484 u88 88),Z2092,Z2092⟩,⟨(R Z3232 u64 64),(R Z7505 u88 88),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z378 u16 16),Z4866,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u124 (R u92 Z1455 92) 124),Z5772,(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R u109 Z2323 109),Z6758,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3458⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R (R Z5130 u27 27) u78 78) u91 91),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6072,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2521 113),(R Z6947 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4248,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z933,Z5402,Z933,Z933⟩,⟨Z1988,(R Z6332 u116 116),Z1988,Z1988⟩,⟨Z2830,(R Z7347 u16 16),Z2830,Z2830⟩⟩,⟨⟨Z283,(R Z4677 u56 56),Z283,Z283⟩,⟨(R (R u87 Z1195 87) u88 88),(R (R Z5665 u27 27) u91 91),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2176,(R Z6580 u30 30),Z2176,Z2176⟩,⟨(R u128 Z3305 128),(R Z7598 u30 30),(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩,⟨⟨Z406,(R (R Z4979 u27 27) u91 91),Z406,Z406⟩,⟨Z1499,(R Z5819 u56 56),Z1499,Z1499⟩,⟨(R u45 Z2339 45),Z6787,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3506⟩,⟨⟨(R u45 Z634 45),(R Z5173 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1775,(R Z6136 u30 30),Z1775,Z1775⟩,⟨Z2575,(R Z7062 u16 16),Z2575,Z2575⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3861,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z753,(R (R Z5253 u27 27) u91 91),Z753,Z753⟩,⟨Z1856,Z6204,Z1856,Z1856⟩,⟨(R u49 Z2693 49),(R Z7184 u16 16),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z177,(R (R Z4474 u27 27) u91 91),Z177,Z177⟩,⟨Z1005,(R Z5480 u22 22),Z1005,Z1005⟩,⟨Z2047,(R Z6394 u122 122),Z2047,Z2047⟩,⟨Z2965,(R (R Z7388 u16 16) u116 116),Z2965,Z2965⟩⟩,⟨⟨Z330,Z4776,Z330,Z330⟩,⟨Z1287,(R (R Z5692 u27 27) u91 91),Z1287,Z1287⟩,⟨(R u107 Z2232 107),(R Z6654 u116 116),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3353,(R (R Z7679 u88 88) u116 116),Z3353,Z3353⟩⟩,⟨⟨Z485,Z5049,Z485,Z485⟩,⟨Z1575,Z5978,Z1575,Z1575⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6851 u30 30) u116 116),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4052 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z825 u78 78),Z5302,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u45 Z1905 45),(R (R Z6258 u16 16) u30 30),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2764,(R (R Z7298 u16 16) u30 30),Z2764,Z2764⟩⟩,⟨⟨Z194,(R (R Z4496 u27 27) u91 91),Z194,Z194⟩,⟨Z1077,(R Z5604 u56 56),Z1077,Z1077⟩,⟨Z2079,(R Z6444 u122 122),Z2079,Z2079⟩,⟨(R u109 Z3147 109),(R Z7439 u116 116),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z354,(R (R Z4839 u27 27) u91 91),Z354,Z354⟩,⟨(R u92 Z1336 92),Z5745,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u45 Z2310 45),Z6724,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3418,(R Z7784 u30 30),Z3418,Z3418⟩⟩,⟨⟨(R u43 Z521 43),(R Z5081 u78 78),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),Z6018,(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2508 113),Z6893,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3660⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4156 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z906 u22 22),Z5373,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1962,Z6298,Z1962,Z1962⟩,⟨Z2804,(R Z7325 u16 16),Z2804,Z2804⟩⟩,⟨⟨Z247,Z4562,Z247,Z247⟩,⟨(R Z1145 u88 88),Z5652,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2097,Z6510,Z2097,Z2097⟩,⟨(R u128 Z3239 128),(R Z7532 u30 30),(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩,⟨⟨Z384,(R Z4879 u56 56),Z384,Z384⟩,⟨(R u92 (R Z1460 u91 91) 92),Z5777,(R u92 (R Z1460 u91 91) 92),(R u92 (R Z1460 u91 91) 92)⟩,⟨(R u109 Z2327 109),(R (R Z6767 u16 16) u88 88),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3465⟩,⟨⟨(R u92 Z599 92),(R (R (R (R Z5134 u27 27) u56 56) u78 78) u91 91),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1744,Z6102,Z1744,Z1744⟩,⟨(R u49 Z2525 49),(R Z6974 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3739⟩⟩,⟨⟨⟨Z149,(R (R (R Z4324 u22 22) u27 27) u91 91),Z149,Z149⟩,⟨(R (R Z958 u23 23) u27 27),(R Z5433 u22 22),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1993,(R Z6342 u122 122),Z1993,Z1993⟩,⟨Z2834,(R (R Z7362 u16 16) u30 30),Z2834,Z2834⟩⟩,⟨⟨Z292,Z4704,Z292,Z292⟩,⟨(R (R u87 Z1199 87) u88 88),(R (R Z5670 u27 27) u91 91),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R (R Z2202 u108 108) u122 122),(R Z6588 u30 30),(R (R Z2202 u108 108) u122 122),(R (R Z2202 u108 108) u122 122)⟩,⟨(R u128 (R u124 Z3309 124) 128),(R Z7602 u30 30),(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4992 u27 27) u91 91),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1516,(R Z5839 u56 56),Z1516,Z1516⟩,⟨(R u109 Z2360 109),Z6800,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3522⟩,⟨⟨(R u109 Z663 109),(R (R Z5188 u56 56) u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1781,Z6148,Z1781,Z1781⟩,⟨(R u49 Z2587 49),(R Z7110 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3811,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z694 u16 16) u30 30),Z5207,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u107 Z1815 107),Z6158,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R (R Z2626 u116 116) u123 123),(R Z7141 u30 30),(R (R Z2626 u116 116) u123 123),(R (R Z2626 u116 116) u123 123)⟩⟩,⟨⟨Z160,(R (R Z4421 u27 27) u91 91),Z160,Z160⟩,⟨(R u87 Z981 87),(R (R (R Z5444 u22 22) u27 27) u91 91),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z2017,(R Z6368 u30 30),Z2017,Z2017⟩,⟨(R (R Z2889 u88 88) u116 116),(R (R Z7367 u16 16) u30 30),(R (R Z2889 u88 88) u116 116),(R (R Z2889 u88 88) u116 116)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4747 u56 56),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R (R Z1225 u22 22) u23 23) u56 56),(R (R Z5679 u27 27) u91 91),(R (R (R Z1225 u22 22) u23 23) u56 56),(R (R (R Z1225 u22 22) u23 23) u56 56)⟩,⟨(R u43 Z2212 43),Z6606,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3320,(R (R (R Z7655 u30 30) u88 88) u116 116),Z3320,Z3320⟩⟩,⟨⟨Z459,(R (R Z4997 u27 27) u91 91),Z459,Z459⟩,⟨Z1550,(R Z5859 u56 56),Z1550,Z1550⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6820 u30 30) u88 88),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3876,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z773,Z5267,Z773,Z773⟩,⟨Z1867,(R Z6226 u122 122),Z1867,Z1867⟩,⟨(R u113 Z2714 113),(R Z7239 u30 30),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z183,(R (R Z4482 u27 27) u91 91),Z183,Z183⟩,⟨(R u92 Z1029 92),(R Z5498 u22 22),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z2053,(R Z6416 u30 30),Z2053,Z2053⟩,⟨(R u43 Z3016 43),Z7400,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z335,Z4791,Z335,Z335⟩,⟨(R Z1304 u91 91),(R (R (R Z5698 u27 27) u56 56) u91 91),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R (R (R u107 Z2241 107) u108 108) u123 123),(R Z6676 u116 116),(R (R (R u107 Z2241 107) u108 108) u123 123),(R (R (R u107 Z2241 107) u108 108) u123 123)⟩,⟨Z3375,(R Z7770 u30 30),Z3375,Z3375⟩⟩,⟨⟨Z501,(R (R (R Z5061 u27 27) u78 78) u91 91),Z501,Z501⟩,⟨Z1601,(R Z5994 u30 30),Z1601,Z1601⟩,⟨(R Z2483 u108 108),Z6857,(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4075 u27 27) u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z5355 u27 27) u91 91),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u109 Z1931 109),(R Z6272 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2775,(R (R Z7305 u16 16) u122 122),Z2775,Z2775⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z4505 u27 27) u91 91),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1128,Z5611,Z1128,Z1128⟩,⟨Z2085,(R Z6462 u88 88),Z2085,Z2085⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R Z7459 u30 30) u122 122),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z363,(R (R Z4844 u27 27) u91 91),Z363,Z363⟩,⟨(R u92 Z1347 92),Z5761,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u109 Z2315 109),(R Z6736 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3437,(R Z7791 u30 30),Z3437,Z3437⟩⟩,⟨⟨(R u107 Z556 107),(R Z5087 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u92 Z1663 92),Z6044,(R u92 Z1663 92),(R u92 Z1663 92)⟩,⟨(R u113 Z2513 113),(R Z6924 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4184 u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z922,Z5382,Z922,Z922⟩,⟨Z1975,(R Z6316 u30 30),Z1975,Z1975⟩,⟨(R u87 Z2817 87),(R (R (R Z7334 u16 16) u30 30) u88 88),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z269,Z4586,Z269,Z269⟩,⟨(R u87 Z1188 87),(R (R Z5657 u27 27) u91 91),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6526 u122 122),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u128 Z3292 128),Z7540,(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩,⟨⟨Z394,(R (R (R Z4909 u27 27) u78 78) u91 91),Z394,Z394⟩,⟨(R Z1490 u30 30),(R Z5792 u56 56),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2332 45),(R (R Z6774 u16 16) u116 116),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3493⟩,⟨⟨(R Z613 u108 108),(R Z5150 u78 78),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1768,Z6114,Z1768,Z1768⟩,⟨(R u49 Z2530 49),(R (R Z7004 u30 30) u116 116),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3818,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z724,Z5246,Z724,Z724⟩,⟨(R u107 Z1828 107),Z6174,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R (R Z2653 u56 56) u60 60),(R Z7173 u16 16),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z165,Z4430,Z165,Z165⟩,⟨Z992,(R (R (R Z5448 u22 22) u27 27) u91 91),Z992,Z992⟩,⟨Z2029,Z6376,Z2029,Z2029⟩,⟨(R u113 Z2937 113),(R Z7373 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z309,(R Z4759 u78 78),Z309,Z309⟩,⟨Z1260,(R (R (R Z5683 u27 27) u56 56) u91 91),Z1260,Z1260⟩,⟨(R u43 Z2217 43),Z6616,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z3325,(R Z7661 u88 88),Z3325,Z3325⟩⟩,⟨⟨Z471,Z5011,Z471,Z471⟩,⟨Z1558,Z5962,Z1558,Z1558⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6824 u88 88) u116 116),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3555⟩⟩,⟨⟨⟨Z35,Z3881,Z35,Z35⟩,⟨Z808,Z5271,Z808,Z808⟩,⟨(R Z1885 u108 108),(R Z6240 u16 16),(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨(R u113 Z2726 113),(R (R Z7263 u30 30) u122 122),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z187,(R (R Z4489 u27 27) u91 91),Z187,Z187⟩,⟨(R (R Z1064 u22 22) u23 23),(R (R Z5590 u27 27) u91 91),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z2060,Z6428,Z2060,Z2060⟩,⟨(R u45 Z3115 45),(R Z7406 u116 116),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u87 Z342 87),(R Z4805 u22 22),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1315,(R (R (R Z5704 u27 27) u56 56) u91 91),Z1315,Z1315⟩,⟨(R u43 Z2247 43),(R Z6702 u122 122),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3385,(R (R Z7774 u30 30) u122 122),Z3385,Z3385⟩⟩,⟨⟨(R Z508 u78 78),(R Z5068 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1614,Z6002,Z1614,Z1614⟩,⟨(R u49 Z2493 49),Z6870,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4120,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5359 u27 27) u56 56) u91 91),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1947,(R Z6280 u16 16),Z1947,Z1947⟩,⟨Z2780,(R (R Z7311 u16 16) u30 30),Z2780,Z2780⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4512 u27 27) u91 91),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1138,Z5616,Z1138,Z1138⟩,⟨Z2089,(R Z6472 u88 88),Z2089,Z2089⟩,⟨(R u128 Z3199 128),(R Z7477 u122 122),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨Z372,Z4859,Z372,Z372⟩,⟨(R u124 (R u92 Z1452 92) 124),Z5767,(R u124 (R u92 Z1452 92) 124),(R u124 (R u92 Z1452 92) 124)⟩,⟨(R u109 Z2320 109),(R Z6743 u116 116),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3454,(R Z7806 u122 122),Z3454,Z3454⟩⟩,⟨⟨(R Z587 u16 16),(R (R (R Z5127 u27 27) u78 78) u91 91),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6066 u30 30),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2517 113),(R Z6928 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4207 u27 27) u91 91),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z930,Z5389,Z930,Z930⟩,⟨Z1984,Z6326,Z1984,Z1984⟩,⟨(R u87 Z2823 87),(R (R Z7339 u16 16) u88 88),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R Z273 u22 22),Z4616,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R u87 Z1192 87),(R (R Z5662 u27 27) u91 91),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6576 u30 30),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u128 (R u124 Z3301 124) 128),(R (R Z7559 u116 116) u122 122),(R u128 (R u124 Z3301 124) 128),(R u128 (R u124 Z3301 124) 128)⟩⟩,⟨⟨(R Z403 u88 88),(R (R (R Z4954 u22 22) u27 27) u91 91),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1496,Z5810,Z1496,Z1496⟩,⟨(R u45 Z2336 45),Z6782,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3500⟩,⟨⟨(R u45 Z627 45),(R Z5166 u78 78),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1772,Z6126,Z1772,Z1772⟩,⟨(R u113 Z2555 113),(R Z7053 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3842,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z749 u16 16),(R (R Z5250 u27 27) u91 91),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1849,(R Z6198 u30 30),Z1849,Z1849⟩,⟨(R u49 Z2687 49),(R (R Z7179 u16 16) u30 30),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z173,(R (R Z4470 u27 27) u91 91),Z173,Z173⟩,⟨Z999,(R (R (R Z5453 u22 22) u27 27) u91 91),Z999,Z999⟩,⟨Z2043,Z6386,Z2043,Z2043⟩,⟨Z2956,(R (R Z7383 u16 16) u116 116),Z2956,Z2956⟩⟩,⟨⟨(R Z323 u23 23),(R (R Z4764 u56 56) u78 78),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R Z1278 u27 27),(R (R Z5688 u27 27) u91 91),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u43 Z2223 43),Z6632,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3339,(R Z7670 u88 88),Z3339,Z3339⟩⟩,⟨⟨Z480,Z5028,Z480,Z480⟩,⟨(R Z1569 u78 78),Z5972,(R Z1569 u78 78),(R Z1569 u78 78)⟩,⟨Z2435,(R Z6848 u30 30),Z2435,Z2435⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4002 u27 27) u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z812,(R Z5281 u56 56),Z812,Z812⟩,⟨Z1890,(R Z6250 u16 16),Z1890,Z1890⟩,⟨(R (R Z2756 u22 22) u56 56),(R Z7294 u16 16),(R (R Z2756 u22 22) u56 56),(R (R Z2756 u22 22) u56 56)⟩⟩,⟨⟨Z191,(R (R Z4493 u27 27) u91 91),Z191,Z191⟩,⟨(R u87 Z1071 87),(R (R (R Z5594 u27 27) u56 56) u91 91),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2076,Z6436,Z2076,Z2076⟩,⟨(R u109 Z3141 109),(R Z7435 u30 30),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R u87 Z346 87),(R Z4834 u56 56),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R (R Z1333 u28 28) u30 30),Z5716,(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨(R u45 Z2300 45),(R Z6719 u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3395,(R Z7779 u30 30),Z3395,Z3395⟩⟩,⟨⟨Z512,(R Z5077 u78 78),Z512,Z512⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),(R Z6012 u116 116),(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R u49 Z2505 49),(R Z6885 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4142 u27 27) u78 78) u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z883,Z5366,Z883,Z883⟩,⟨Z1955,(R (R Z6288 u16 16) u122 122),Z1955,Z1955⟩,⟨Z2785,(R (R Z7318 u16 16) u122 122),Z2785,Z2785⟩⟩,⟨⟨(R u65 Z233 65),Z4557,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1142 u88 88),Z5631,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2093,(R Z6498 u30 30),Z2093,Z2093⟩,⟨(R Z3234 u64 64),(R Z7506 u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z380,Z4867,Z380,Z380⟩,⟨(R u124 (R u92 Z1457 92) 124),Z5773,(R u124 (R u92 Z1457 92) 124),(R u124 (R u92 Z1457 92) 124)⟩,⟨(R u109 Z2324 109),(R Z6764 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3460⟩,⟨⟨(R u92 Z594 92),(R (R (R Z5131 u27 27) u78 78) u91 91),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1731,(R Z6084 u116 116),Z1731,Z1731⟩,⟨Z2522,(R Z6950 u30 30),Z2522,Z2522⟩,Z3719⟩⟩,⟨⟨⟨Z139,Z4252,Z139,Z139⟩,⟨Z934,Z5417,Z934,Z934⟩,⟨Z1990,Z6334,Z1990,Z1990⟩,⟨(R u87 Z2831 87),(R (R Z7348 u16 16) u116 116),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z285,(R Z4679 u56 56),Z285,Z285⟩,⟨(R (R u87 Z1196 87) u88 88),(R (R Z5666 u27 27) u91 91),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2177,(R (R Z6582 u30 30) u116 116),Z2177,Z2177⟩,⟨(R u128 Z3306 128),(R Z7599 u30 30),(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩,⟨⟨(R u1 Z414 1),Z4981,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1513,(R Z5828 u56 56),Z1513,Z1513⟩,⟨(R u109 Z2356 109),(R Z6788 u116 116),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3517⟩,⟨⟨(R u109 Z657 109),(R (R Z5174 u56 56) u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1778,Z6138,Z1778,Z1778⟩,⟨(R u49 Z2576 49),(R Z7073 u30 30),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z755,(R (R (R Z5254 u27 27) u56 56) u91 91),Z755,Z755⟩,⟨Z1858,Z6212,Z1858,Z1858⟩,⟨(R u49 Z2694 49),(R (R Z7186 u16 16) u122 122),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z178,(R (R Z4475 u27 27) u91 91),Z178,Z178⟩,⟨Z1008,(R Z5482 u22 22),Z1008,Z1008⟩,⟨Z2048,(R Z6402 u88 88),Z2048,Z2048⟩,⟨Z2966,(R (R (R Z7390 u16 16) u116 116) u122 122),Z2966,Z2966⟩⟩,⟨⟨Z331,(R Z4780 u56 56),Z331,Z331⟩,⟨Z1290,(R (R Z5693 u27 27) u91 91),Z1290,Z1290⟩,⟨(R u107 Z2234 107),(R Z6656 u116 116),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3357,(R Z7697 u30 30),Z3357,Z3357⟩⟩,⟨⟨Z488,Z5050,Z488,Z488⟩,⟨Z1576,(R Z5984 u88 88),Z1576,Z1576⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6852 u30 30),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4064 u22 22),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z826 u78 78),Z5312,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u109 Z1918 109),(R (R Z6260 u16 16) u30 30),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2769,(R Z7301 u16 16),Z2769,Z2769⟩⟩,⟨⟨(R u1 Z195 1),(R (R (R Z4497 u27 27) u56 56) u91 91),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1082 87),Z5607,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2080,(R Z6452 u88 88),Z2080,Z2080⟩,⟨(R u109 Z3150 109),(R Z7453 u30 30),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z356,(R (R Z4840 u27 27) u91 91),Z356,Z356⟩,⟨Z1339,Z5746,Z1339,Z1339⟩,⟨(R u45 Z2311 45),Z6725,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3432,(R (R Z7785 u30 30) u122 122),Z3432,Z3432⟩⟩,⟨⟨(R u107 Z542 107),(R Z5082 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u92 Z1652 92),(R Z6022 u122 122),(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨(R u113 Z2509 113),Z6895,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4166 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z907,Z5377,Z907,Z907⟩,⟨Z1964,Z6300,Z1964,Z1964⟩,⟨(R (R Z2809 u23 23) u56 56),(R Z7326 u16 16),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨Z249,Z4566,Z249,Z249⟩,⟨(R Z1147 u88 88),(R (R Z5653 u27 27) u91 91),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2099,(R Z6514 u116 116),Z2099,Z2099⟩,⟨(R u128 Z3241 128),(R Z7533 u30 30),(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩,⟨⟨Z386,(R Z4885 u56 56),Z386,Z386⟩,⟨Z1466,Z5778,Z1466,Z1466⟩,⟨(R u109 Z2328 109),(R Z6768 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3467⟩,⟨⟨Z602,(R (R (R Z5136 u27 27) u78 78) u91 91),Z602,Z602⟩,⟨Z1746,(R Z6106 u16 16),Z1746,Z1746⟩,⟨(R u49 Z2526 49),(R Z6976 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3741⟩⟩,⟨⟨⟨Z150,(R Z4338 u22 22),Z150,Z150⟩,⟨(R Z959 u23 23),(R Z5435 u22 22),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1994,Z6350,Z1994,Z1994⟩,⟨(R u128 Z2868 128),(R (R Z7363 u16 16) u30 30),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4716 u56 56),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1218,(R (R Z5671 u27 27) u91 91),Z1218,Z1218⟩,⟨(R Z2203 u108 108),(R Z6590 u30 30),(R Z2203 u108 108),(R Z2203 u108 108)⟩,⟨(R u128 Z3314 128),Z7606,(R u128 Z3314 128),(R u128 Z3314 128)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4993 u27 27) u91 91),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1517,(R Z5843 u56 56),Z1517,Z1517⟩,⟨(R u109 Z2361 109),(R Z6801 u116 116),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3524⟩,⟨⟨(R u109 Z664 109),(R (R Z5196 u27 27) u91 91),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1782,(R Z6150 u116 116),Z1782,Z1782⟩,⟨(R u49 Z2588 49),(R Z7112 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3795⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28111 ok28111)
