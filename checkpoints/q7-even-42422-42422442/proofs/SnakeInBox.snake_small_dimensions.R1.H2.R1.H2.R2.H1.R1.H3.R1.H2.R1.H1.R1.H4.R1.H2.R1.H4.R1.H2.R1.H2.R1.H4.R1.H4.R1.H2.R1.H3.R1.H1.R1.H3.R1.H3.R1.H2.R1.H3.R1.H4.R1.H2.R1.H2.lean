import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def s36214 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359067) (lf 90117) (lf 90117)) (node (lf 10671579283) (lf 7527136356769936703512) (lf 10671579283) (lf 10671579283)) (node (lf 175926223028272) (lf 1098994318696153126) (lf 175926223028272) (lf 175926223028272)) (node (lf 7852564549) (lf 1153019371074240532) (lf 7852564549) (lf 7852564549))) (node (node (lf 110510650499207) (lf 837759151089598488) (lf 110510650499207) (lf 110510650499207)) (node (lf 10994520700901422022666) (lf 6862999530218191224862) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 128106595147913) (lf 6493893499862860808200) (lf 128106595147913) (lf 128106595147913)) (node (lf 8523735119) (lf 129754721419372) (lf 8523735119) (lf 8523735119))) (node (node (lf 113810124972175) (lf 878307492936286266) (lf 113810124972175) (lf 113810124972175)) (node (lf 12819161231) (lf 7527172400960118521908) (lf 12819161231) (lf 12819161231)) (node (lf 936862535504150670) (lf 140753058725896) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 17181917428) (lf 1153035864822644772) (lf 17181917428) (lf 17181917428))) (node (node (lf 46732801122323) (lf 6862999522521609830416) (lf 46732801122323) (lf 46732801122323)) (node (lf 170428463464486) (lf 116010825908236) (lf 170428463464486) (lf 170428463464486)) (node (lf 5973286937) (lf 127555697999884) (lf 5973286937) (lf 5973286937)) (node (lf 3490079) (lf 8707746005082144538672) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1335435) (lf 3285391) (lf 1335435) (lf 1335435)) (node (lf 88521357582479) (lf 900806791724777500) (lf 88521357582479) (lf 88521357582479)) (node (lf 1614019) (lf 950373882396278832) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 855774099891798052) (lf 6912794663) (lf 6912794663))) (node (node (lf 10403029131) (lf 102258473984028) (lf 10403029131) (lf 10403029131)) (node (lf 59926672416811) (lf 7822284265248361283614) (lf 59926672416811) (lf 59926672416811)) (node (lf 8560262142083443753096) (lf 936836692550746120) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1990771) (lf 1098992669026058320) (lf 1990771) (lf 1990771))) (node (node (lf 44533509398543) (lf 954868679756480547) (lf 44533509398543) (lf 44533509398543)) (node (lf 4362477585) (lf 9371864826031473524794) (lf 4362477585) (lf 4362477585)) (node (lf 14027448525) (lf 738678309214519308) (lf 14027448525) (lf 14027448525)) (node (lf 1148555360443678910) (lf 140749837746214) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 117110136283269) (lf 7527172381168909221904) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015911276699) (lf 127557509955598) (lf 105015911276699) (lf 105015911276699)) (node (lf 1007643) (lf 1153051256375050252) (lf 1007643) (lf 1007643)) (node (lf 3309875) (lf 1153025970157371442) (lf 3309875) (lf 3309875)))) (node (node (node (lf 9463472261) (lf 3449251) (lf 9463472261) (lf 9463472261)) (node (lf 10805780625) (lf 918833285130780700) (lf 10805780625) (lf 10805780625)) (node (lf 117111747289221) (lf 15570985144) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638233288) (lf 1071947981517602854) (lf 15638233288) (lf 15638233288))) (node (node (lf 80999653353768227677749252) (lf 774706000279396382) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7315234829) (lf 7822230229749414133804) (lf 7315234829) (lf 7315234829)) (node (lf 59928551661581) (lf 7674611221371986198536) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443547861) (lf 1044928583044513828) (lf 16443547861) (lf 16443547861))) (node (node (lf 114908697059465) (lf 6346364587667236257808) (lf 114908697059465) (lf 114908697059465)) (node (lf 133603213615283) (lf 9371900862525073948744) (lf 133603213615283) (lf 133603213615283)) (node (lf 48933972254741) (lf 6567779557548658819084) (lf 48933972254741) (lf 48933972254741)) (node (lf 3178765) (lf 1044932981493743658) (lf 3178765) (lf 3178765))) (node (node (lf 711652314142883974) (lf 954846689523630104) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3959791645) (lf 140751649538068) (lf 3959791645) (lf 3959791645)) (node (lf 17248755873) (lf 1153018271159943182) (lf 17248755873) (lf 17248755873)) (node (lf 3178821) (lf 1044949475913236548) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10134560903) (lf 107212047613968) (lf 10134560903) (lf 10134560903)) (node (lf 99517413499013) (lf 954873077803057180) (lf 99517413499013) (lf 99517413499013)) (node (lf 15503777927) (lf 134155989573748) (lf 15503777927) (lf 15503777927)) (node (lf 1941613) (lf 936845490254381104) (lf 1941613) (lf 1941613))) (node (node (lf 918828891648401546) (lf 837764099630121004) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11879669927) (lf 7600977387255553949740) (lf 11879669927) (lf 11879669927)) (node (lf 936861435992506508) (lf 127555697967112) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8523833451) (lf 1153019372147982372) (lf 8523833451) (lf 8523833451))) (node (node (lf 7674638247921714299016) (lf 954842291477118992) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 101716973740197) (lf 950367282642059272) (lf 101716973740197) (lf 101716973740197)) (node (lf 1777875) (lf 8707628891700623392780) (lf 1777875) (lf 1777875)) (node (lf 3326229) (lf 1153052357899960362) (lf 3326229) (lf 3326229))) (node (node (lf 101715094446217) (lf 7600833261072361553944) (lf 101715094446217) (lf 101715094446217)) (node (lf 8523341883) (lf 950363985986175012) (lf 8523341883) (lf 8523341883)) (node (lf 1876131) (lf 140748226986004) (lf 1876131) (lf 1876131)) (lf 3359055)))) (node (node (node (node (lf 155659) (lf 3539291) (lf 155659) (lf 155659)) (node (lf 12550627467) (lf 7600959361861928157208) (lf 12550627467) (lf 12550627467)) (node (lf 106115691323553) (lf 116010826154026) (lf 106115691323553) (lf 106115691323553)) (node (lf 16443580645) (lf 1044939577087213588) (lf 16443580645) (lf 16443580645))) (node (node (lf 110511187370117) (lf 900827138058944536) (lf 110511187370117) (lf 110511187370117)) (node (lf 10994736881380117200906) (lf 7600869293167915466782) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 128107668906181) (lf 720657313366704136) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911055) (lf 936853186835775550) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892706443) (lf 927848738104918074) (lf 13892706443) (lf 13892706443)) (node (lf 855780697633505422) (lf 9371864822732938641460) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1712209) (lf 6493893502061884063756) (lf 1712209) (lf 1712209)) (node (lf 2089087) (lf 1153051257985663012) (lf 2089087) (lf 2089087))) (node (node (lf 46731190509573) (lf 7600869285471334072336) (lf 46731190509573) (lf 46731190509573)) (node (lf 12886417588) (lf 1062965519932293132) (lf 12886417588) (lf 12886417588)) (node (lf 14564368537) (lf 1044939576550342668) (lf 14564368537) (lf 14564368537)) (node (lf 3260709) (lf 9002947953457562779696) (lf 3260709) (lf 3260709)))) (node (node (node (lf 7158066364012550996100) (lf 3457393) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 720663361889681550) (lf 1144001175226662940) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 46734412161093) (lf 140751649767472) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257831) (lf 1071946882005975076) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476787339) (lf 105564055535644) (lf 11476787339) (lf 11476787339)) (node (lf 3020251149) (lf 9371846796239801221150) (lf 3020251149) (lf 3020251149)) (node (lf 15772262603) (lf 140748226887688) (lf 15772262603) (lf 15772262603)) (node (lf 16846332147) (lf 17181769888) (lf 16846332147) (lf 16846332147))) (node (node (lf 44533509398537) (lf 1144019869408149568) (lf 44533509398537) (lf 44533509398537)) (node (lf 12953460909) (lf 7527172407557188288576) (lf 12953460909) (lf 12953460909)) (node (lf 14027448465) (lf 801728703997820940) (lf 14027448465) (lf 14027448465)) (node (lf 2105537) (lf 1062977066549215270) (lf 2105537) (lf 2105537))) (node (node (lf 7822230218758660702340) (lf 7600977371862391160848) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 138001260109995) (lf 950350790772703252) (lf 138001260109995) (lf 138001260109995)) (node (lf 1728667) (lf 792721504877281294) (lf 1728667) (lf 1728667)) (node (lf 3178813) (lf 127557308973136) (lf 3178813) (lf 3178813)))) (node (node (node (lf 10000375941) (lf 3187075) (lf 10000375941) (lf 10000375941)) (node (lf 303139) (lf 900822184887795740) (lf 303139) (lf 303139)) (node (lf 8412670170696942895236) (lf 950373883335802942) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449960491) (lf 101166479573034) (lf 7449960491) (lf 7449960491))) (node (node (lf 81000834017453136196747268) (lf 837759151492251678) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 95119232770189) (lf 7600896322462261133356) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114947084) (lf 7010555456314998652936) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1103514964915290292) (lf 828759099465662500) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 88520417976457) (lf 7379382255796850196496) (lf 88520417976457) (lf 88520417976457)) (node (lf 8929061900174174208146) (lf 950336496316022792) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 102762089264516544363790356) (lf 1044925282898968588) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 3326221) (lf 1062950678538584106) (lf 3326221) (lf 3326221))) (node (node (lf 1261056275853262868) (lf 6862900447727854010392) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 3557138461) (lf 116010423418930) (lf 3557138461) (lf 3557138461)) (node (lf 17181638816) (lf 8781587005880947834894) (lf 17181638816) (lf 17181638816)) (node (lf 3342661) (lf 1153051260133146692) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11208351879) (lf 878304191582781456) (lf 11208351879) (lf 11208351879)) (node (lf 1026915284114751620) (lf 1144026463994478620) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120453641) (lf 1099008065611399276) (lf 44535120453641) (lf 44535120453641)) (node (lf 13429720636300764741676) (lf 1098975076840013872) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 17043571204107) (lf 954857689941966892) (lf 17043571204107) (lf 17043571204107)) (node (lf 12819243175) (lf 9371873825534146887724) (lf 12819243175) (lf 12819243175)) (node (lf 1695823) (lf 140749837500424) (lf 1695823) (lf 1695823)) (node (lf 2056427) (lf 1071957877390688292) (lf 2056427) (lf 2056427))) (node (node (lf 1204243) (lf 6862900443329807499280) (lf 1204243) (lf 1204243)) (node (lf 134702322573477) (lf 127552476307464) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728711) (lf 828759097855049740) (lf 1728711) (lf 1728711)) (node (lf 3473689) (lf 1153019372953288752) (lf 3473689) (lf 3473689))) (node (node (lf 119309428072601) (lf 7084360455804573614104) (lf 119309428072601) (lf 119309428072601)) (node (lf 106115691405471) (lf 1062965521542905892) (lf 106115691405471) (lf 106115691405471)) (node (lf 1892515) (lf 7674584206371291693076) (lf 1892515) (lf 1892515)) (lf 3539279)))) (node (node (node (node (lf 1204357) (lf 3228003) (lf 1204357) (lf 1204357)) (node (lf 1302559) (lf 9371864807339775852568) (lf 1302559) (lf 1302559)) (node (lf 141300197695649) (lf 127557510185002) (lf 141300197695649) (lf 141300197695649)) (node (lf 15906676933) (lf 8781587009179482718228) (lf 15906676933) (lf 15906676933))) (node (node (lf 900799099506311300) (lf 954870333587488792) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 102815948431499) (lf 7379535385880762466334) (lf 102815948431499) (lf 102815948431499)) (node (lf 119311039013001) (lf 1153002877594271752) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449976881) (lf 140750240350270) (lf 7449976881) (lf 7449976881))) (node (node (lf 13892837519) (lf 900825489529700416) (lf 13892837519) (lf 13892837519)) (node (lf 1071961176731336846) (lf 7527136375461634375738) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 5436465225) (lf 8781289767206029213708) (lf 5436465225) (lf 5436465225)) (node (lf 14093884496544365527102) (lf 1044928583178731558) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 83418980840616371454885892) (lf 7527109330774125920272) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 105565532881048) (lf 140751649472524) (lf 105565532881048) (lf 105565532881048)) (node (lf 761931) (lf 1044949472155140108) (lf 761931) (lf 761931)) (node (lf 3162411) (lf 9003074054247129382960) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483101701) (lf 3178869) (lf 2483101701) (lf 2483101701)) (node (lf 855771350710796430) (lf 900814488306286620) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 97926681115943859833552900) (lf 950373882530496562) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577781927) (lf 792724804620124198) (lf 16577781927) (lf 16577781927))) (node (node (lf 7453250302387237781643) (lf 112161125400604) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941055082509) (lf 7822347315643144585246) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679437) (lf 1044925282630533128) (lf 1679437) (lf 1679437)) (node (lf 9224480056519836713138) (lf 6272640672762163413028) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10035389090457605750792) (lf 954873085252239432) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 105564995944592) (lf 7600977398250670227520) (lf 105564995944592) (lf 105564995944592)) (node (lf 14027399313) (lf 936836692819181580) (lf 14027399313) (lf 14027399313)) (node (lf 3252619) (lf 7010555475006696325162) (lf 3252619) (lf 3252619))) (node (node (lf 2080579607) (lf 711652306021744664) (lf 2080579607) (lf 2080579607)) (node (lf 1126004372998013082) (lf 116010825973780) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 137453047988378) (lf 127554087403534) (lf 137453047988378) (lf 137453047988378)) (node (lf 3350935) (lf 130857454469230) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221666949) (lf 3408255) (lf 13221666949) (lf 13221666949)) (node (lf 1351843) (lf 1144016568389681180) (lf 1351843) (lf 1351843)) (node (lf 6912811079) (lf 950373883738456132) (lf 6912811079) (lf 6912811079)) (node (lf 15906726091) (lf 127554758639658) (lf 15906726091) (lf 15906726091))) (node (node (lf 112711552835723) (lf 900827138461597726) (lf 112711552835723) (lf 112711552835723)) (node (lf 130304007577765) (lf 7527136367765052981292) (lf 130304007577765) (lf 130304007577765)) (node (lf 130305886871749) (lf 8781442887394336833544) (lf 130305886871749) (lf 130305886871749)) (node (lf 25233883224) (lf 1044931881579446308) (lf 25233883224) (lf 25233883224))) (node (node (lf 114909770817677) (lf 9371630615761105649680) (lf 114909770817677) (lf 114909770817677)) (node (lf 3557187605) (lf 950350789967396872) (lf 3557187605) (lf 3557187605)) (node (lf 972894631594852500) (lf 1044926382410612748) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3440913) (lf 1153025969620500522) (lf 3440913) (lf 3440913))) (node (node (lf 88520954929301) (lf 7600770210677578252312) (lf 88520954929301) (lf 88520954929301)) (node (lf 1564735) (lf 15570985120) (lf 1564735) (lf 1564735)) (node (lf 942181) (lf 747685509006147604) (lf 942181) (lf 942181)) (node (lf 3457353) (lf 140753059315792) (lf 3457353) (lf 3457353)))) (node (node (node (lf 7305658333200028598407) (lf 918841536031588368) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15503515783) (lf 6641602572536254922782) (lf 15503515783) (lf 15503515783)) (node (lf 12101424440460528091144) (lf 6272523563778688778248) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 15906676941) (lf 936846589766008882) (lf 15906676941) (lf 15906676941))) (node (node (lf 9961376916589078724614) (lf 864790088797028387) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 16040583345) (lf 7527109350565335220276) (lf 16040583345) (lf 16040583345)) (node (lf 100949364644900102929465358) (lf 1044942874816839688) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17114816699) (lf 8707718976887310499876) (lf 17114816699) (lf 17114816699))) (node (node (lf 10134659219) (lf 6641602564839673528336) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025301) (lf 140751649439752) (lf 134702591025301) (lf 134702591025301)) (node (lf 1630359) (lf 1044931879968833548) (lf 1630359) (lf 1630359)) (node (lf 3391773) (lf 1062950678941237296) (lf 3391773) (lf 3391773))) (node (node (lf 7969822190145161576596) (lf 9371756720948718764056) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 140200686117023) (lf 950357389050527782) (lf 140200686117023) (lf 140200686117023)) (node (lf 1990851) (lf 6494019607249497178132) (lf 1990851) (lf 1990851)) (lf 3473749)))) (node (node (node (node (lf 1204359) (lf 3178861) (lf 1204359) (lf 1204359)) (node (lf 10551960982613777367054) (lf 774706000279355420) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1153027620231119008) (lf 140751649718314) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15369543845) (lf 765702107344224292) (lf 15369543845) (lf 15369543845))) (node (node (lf 1006739467) (lf 94568939094044) (lf 1006739467) (lf 1006739467)) (node (lf 1417261) (lf 9371783745845017919518) (lf 1417261) (lf 1417261)) (node (lf 7969930299079227113608) (lf 792721504474628104) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1657385143260282928) (lf 140750643003460) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 26939175854093) (lf 927847081589604387) (lf 26939175854093) (lf 26939175854093)) (node (lf 401453) (lf 7822320309438543102010) (lf 401453) (lf 401453)) (node (lf 44535388905489) (lf 6493920523659648335884) (lf 44535388905489) (lf 44535388905489)) (node (lf 1153061709118619886) (lf 1044932981225308198) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 117110136283283) (lf 7527136352371890192400) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959840811) (lf 950350790370050062) (lf 3959840811) (lf 3959840811)) (node (lf 1007699) (lf 1062977064804384780) (lf 1007699) (lf 1007699)) (node (lf 3326251) (lf 1071957878330212402) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630618117) (lf 3252619) (lf 4630618117) (lf 4630618117)) (node (lf 106113677910161) (lf 1144008871808172060) (lf 106113677910161) (lf 106113677910161)) (node (lf 125908377215173) (lf 1098994319501459506) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638249700) (lf 882796797167697958) (lf 15638249700) (lf 15638249700))) (node (node (lf 24740957921293) (lf 116559171977244) (lf 24740957921293) (lf 24740957921293)) (node (lf 59926672416781) (lf 7084360466799689891884) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535388872717) (lf 1044926382142177288) (lf 44535388872717) (lf 44535388872717)) (node (lf 7852433461) (lf 6567806592340562624548) (lf 7852433461) (lf 7852433461))) (node (node (lf 97316511015053) (lf 1144027568137027662) (lf 97316511015053) (lf 97316511015053)) (node (lf 3959840787) (lf 9371873836529263165504) (lf 3959840787) (lf 3959840787)) (node (lf 1728707) (lf 1098966279404814348) (lf 1728707) (lf 1728707)) (node (lf 3350935) (lf 8707655929791062081578) (lf 3350935) (lf 3350935))) (node (node (lf 10671562903) (lf 864774695634042904) (lf 10671562903) (lf 10671562903)) (node (lf 4362559533) (lf 127557510004756) (lf 4362559533) (lf 4362559533)) (node (lf 778319) (lf 828759097989267470) (lf 778319) (lf 778319)) (node (lf 3473729) (lf 1044949475510583358) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2617319431) (lf 3539327) (lf 2617319431) (lf 2617319431)) (node (lf 1351717) (lf 954868679756480540) (lf 1351717) (lf 1351717)) (node (lf 15503794375) (lf 1062965524495695952) (lf 15503794375) (lf 15503794375)) (node (lf 16040943787) (lf 801737501433020464) (lf 16040943787) (lf 16040943787))) (node (node (lf 112711552835717) (lf 954870333990141982) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062946280693907620) (lf 7527172396562072010796) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 114912724033677) (lf 1044932979212042248) (lf 114912724033677) (lf 114912724033677)) (node (lf 3080280) (lf 828760198977306660) (lf 3080280) (lf 3080280))) (node (node (lf 114910844559497) (lf 837748699420655632) (lf 114910844559497) (lf 114910844559497)) (node (lf 3557072917) (lf 101164197240840) (lf 3557072917) (lf 3557072917)) (node (lf 729111) (lf 7010528436916257636364) (lf 729111) (lf 729111)) (node (lf 3178773) (lf 1153035865225297962) (lf 3178773) (lf 3178773))) (node (node (lf 101715631349911) (lf 6862963498122637312024) (lf 101715631349911) (lf 101715631349911)) (node (lf 4362592287) (lf 950352990869733412) (lf 4362592287) (lf 4362592287)) (node (lf 1892581) (lf 101165808386068) (lf 1892581) (lf 1892581)) (node (lf 3440973) (lf 1153052362329145452) (lf 3440973) (lf 3440973)))) (node (node (node (lf 4899086345) (lf 89620398440472) (lf 4899086345) (lf 4899086345)) (node (lf 3288653833) (lf 7527046288075924013086) (lf 3288653833) (lf 3288653833)) (node (lf 114912455614661) (lf 1044912088490803208) (lf 114912455614661) (lf 114912455614661)) (node (lf 1067481769849749676) (lf 1098976176351641650) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 87420906365063) (lf 927848737702264884) (lf 87420906365063) (lf 87420906365063)) (node (lf 16040419495) (lf 7527136372163099492404) (lf 16040419495) (lf 16040419495)) (node (lf 131405532717255) (lf 9002947931467330224136) (lf 131405532717255) (lf 131405532717255)) (node (lf 17249034477) (lf 8707745998485074772004) (lf 17249034477) (lf 17249034477))) (node (node (lf 12013756563) (lf 7527046280379342618640) (lf 12013756563) (lf 12013756563)) (node (lf 1098979476296319124) (lf 950350790235832332) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 5973385289) (lf 1153018271025725452) (lf 5973385289) (lf 5973385289)) (node (lf 3359007) (lf 1044939578966261808) (lf 3359007) (lf 3359007))) (node (node (lf 1269787) (lf 7600896311467144855576) (lf 1269787) (lf 1269787)) (node (lf 17114325151) (lf 950373881725190182) (lf 17114325151) (lf 17114325151)) (node (lf 1876069) (lf 8707655917696434176020) (lf 1876069) (lf 1876069)) (lf 3408215))))) (node (node (node (node (node (lf 155653) (lf 3391835) (lf 155653) (lf 155653)) (node (lf 10671579275) (lf 7600923333064909127704) (lf 10671579275) (lf 10671579275)) (node (lf 106115691389105) (lf 140751649685542) (lf 106115691389105) (lf 106115691389105)) (node (lf 7852564517) (lf 127555698065428) (lf 7852564517) (lf 7852564517))) (node (node (lf 110511187370119) (lf 878304192119652376) (lf 110511187370119) (lf 110511187370119)) (node (lf 10994736881380184383522) (lf 7084360459103108497438) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 119311039013061) (lf 828740405888663560) (lf 119311039013061) (lf 119311039013061)) (node (lf 17114718443) (lf 130854233047150) (lf 17114718443) (lf 17114718443))) (node (node (lf 13892722831) (lf 900827140340645946) (lf 13892722831) (lf 13892722831)) (node (lf 16040583335) (lf 7600959377255090946100) (lf 16040583335) (lf 16040583335)) (node (lf 1071971074416656526) (lf 1153051256106614792) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 17181917420) (lf 1062977066414997540) (lf 17181917420) (lf 17181917420))) (node (node (lf 29139004497941) (lf 7084360451406527102992) (lf 29139004497941) (lf 29139004497941)) (node (lf 170428463464470) (lf 950367282910494732) (lf 170428463464470) (lf 170428463464470)) (node (lf 729113) (lf 1062950676525318156) (lf 729113) (lf 729113)) (node (lf 3522847) (lf 1044949474571059248) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1597579) (lf 3375473) (lf 1597579) (lf 1597579)) (node (lf 105014166282391) (lf 918821190502694940) (lf 105014166282391) (lf 105014166282391)) (node (lf 1630403) (lf 1062965522348212272) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 936838893184614436) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476770955) (lf 102265520603164) (lf 11476770955) (lf 11476770955)) (node (lf 3020251173) (lf 9371810767442782191646) (lf 3020251173) (lf 3020251173)) (node (lf 1663051) (lf 127554087354376) (lf 1663051) (lf 1663051)) (node (lf 8255348851) (lf 129757942644844) (lf 8255348851) (lf 8255348851))) (node (node (lf 26939175837705) (lf 954868685058244672) (lf 26939175837705) (lf 26939175837705)) (node (lf 532529) (lf 7822347331036307374138) (lf 532529) (lf 532529)) (node (lf 114912858316945) (lf 747685508469276684) (lf 114912858316945) (lf 114912858316945)) (node (lf 2105599) (lf 1044939578295173158) (lf 2105599) (lf 2105599))) (node (node (lf 810731505810817156) (lf 7600959357463881646096) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015911211163) (lf 1071972719321268238) (lf 105015911211163) (lf 105015911211163)) (node (lf 104576584825608356753915930) (lf 1153052355886694412) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3359031) (lf 1153055656971763762) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10000343173) (lf 3473785) (lf 10000343173) (lf 10000343173)) (node (lf 12953329817) (lf 927840484519739420) (lf 12953329817) (lf 12953329817)) (node (lf 8412670172896167502018) (lf 129756533555308) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925227) (lf 1098969579281874982) (lf 1925227) (lf 1925227))) (node (node (lf 81000833945388945089052676) (lf 774706001822973982) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390292645) (lf 7084387488397454164012) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827939109294114947140) (lf 1044928581165465608) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16443547829) (lf 8707628904894762926116) (lf 16443547829) (lf 16443547829))) (node (node (lf 97317584773263) (lf 6641512492847125954576) (lf 97317584773263) (lf 97317584773263)) (node (lf 837768498751226002) (lf 7822347340931912024140) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 51132995510293) (lf 828752500785184780) (lf 51132995510293) (lf 51132995510293)) (node (lf 3244301) (lf 1153019372550635562) (lf 3244301) (lf 3244301))) (node (node (lf 1253401) (lf 1143997876691763224) (lf 1253401) (lf 1253401)) (node (lf 4362510381) (lf 116009483894820) (lf 4362510381) (lf 4362510381)) (node (lf 17248690337) (lf 936849887092932622) (lf 17248690337) (lf 17248690337)) (node (lf 3227973) (lf 8707800059272789360708) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11208302727) (lf 878288798419763216) (lf 11208302727) (lf 11208302727)) (node (lf 125906229502117) (lf 1144024264971190300) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486430125394151096454) (lf 17181769811) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742797) (lf 127555161292848) (lf 7315742797) (lf 7315742797))) (node (node (lf 918828891447050372) (lf 878304193461829676) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12819243179) (lf 7822338316140471222316) (lf 12819243179) (lf 12819243179)) (node (lf 1062963875027697804) (lf 1062950676256882696) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 8523833403) (lf 936849888569327652) (lf 8523833403) (lf 8523833403))) (node (node (lf 7674638256168252850316) (lf 1143993478645252112) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 101716973740181) (lf 936823494854443016) (lf 101716973740181) (lf 101716973740181)) (node (lf 1777863) (lf 8781415867995595816972) (lf 1777863) (lf 1777863)) (node (lf 3375385) (lf 7674647272159237783600) (lf 3375385) (lf 3375385))) (node (node (lf 119309428007061) (lf 7822194189957278826520) (lf 119309428007061) (lf 119309428007061)) (node (lf 69823216705567) (lf 950367284521107492) (lf 69823216705567) (lf 69823216705567)) (node (lf 1925351) (lf 6493992585651732906004) (lf 1925351) (lf 1925351)) (lf 3440975)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 837756402512576650) (lf 7822320290746845429784) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 141300197744817) (lf 950363986388828202) (lf 141300197744817) (lf 141300197744817)) (node (lf 15638241477) (lf 1153025968144105492) (lf 15638241477) (lf 15638241477))) (node (node (lf 110511187435657) (lf 918823944382414872) (lf 110511187435657) (lf 110511187435657)) (node (lf 12550774955) (lf 7822230222052832739358) (lf 12550774955) (lf 12550774955)) (node (lf 119310502109321) (lf 828743704423596040) (lf 119310502109321) (lf 119310502109321)) (node (lf 17114718415) (lf 127556100816958) (lf 17114718415) (lf 17114718415))) (node (node (lf 10671480967) (lf 954870335869190202) (lf 10671480967) (lf 10671480967)) (node (lf 1071961176731369638) (lf 9371873829932193398836) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 44535523156041) (lf 828740406157099020) (lf 44535523156041) (lf 44535523156041)) (node (lf 1720444884832075870) (lf 1153052357497307172) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 46732801187861) (lf 7822230214356251344912) (lf 46732801187861) (lf 46732801187861)) (node (lf 105565532881048) (lf 1071933684510777356) (lf 105565532881048) (lf 105565532881048)) (node (lf 1777865) (lf 8707718963693170966540) (lf 1777865) (lf 1777865)) (node (lf 3309861) (lf 1062977067220303920) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1089541) (lf 3482023) (lf 1089541) (lf 1089541)) (node (lf 855771900802187414) (lf 810742494416699420) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 55530505183301) (lf 116010826219570) (lf 55530505183301) (lf 55530505183301)) (node (lf 16577847527) (lf 1098968479770247204) (lf 16577847527) (lf 16577847527))) (node (node (lf 13624270987) (lf 107215269134364) (lf 13624270987) (lf 13624270987)) (node (lf 7315234859) (lf 7600977379558972555294) (lf 7315234859) (lf 7315234859)) (node (lf 13758980235) (lf 6493992579054663139336) (lf 13758980235) (lf 13758980235)) (node (lf 16443662515) (lf 1071986464424575084) (lf 16443662515) (lf 16443662515))) (node (node (lf 10035389073414974177288) (lf 1144021520621748288) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 11879686289) (lf 7600959383852160712768) (lf 11879686289) (lf 11879686289)) (node (lf 14027432137) (lf 101165808320524) (lf 14027432137) (lf 14027432137)) (node (lf 3162371) (lf 1071984265803972646) (lf 3162371) (lf 3162371))) (node (node (lf 954862087049461892) (lf 9371864802941729341456) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 855786745484361882) (lf 950352989795991572) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 2056395) (lf 801728704132038670) (lf 2056395) (lf 2056395)) (node (lf 3244349) (lf 1062963873617641552) (lf 3244349) (lf 3244349)))) (node (node (node (lf 11074117765) (lf 3416479) (lf 11074117765) (lf 11074117765)) (node (lf 319523) (lf 918836583665713180) (lf 319523) (lf 319523)) (node (lf 8412670172895966150788) (lf 127557510348862) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7181262891) (lf 855777398426681386) (lf 7181262891) (lf 7181262891))) (node (node (lf 81000834017453136398098436) (lf 878304192522305566) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 130303739125925) (lf 7822257251347178405932) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939109294114897932) (lf 7674638242969750470664) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 17114783987) (lf 7010555471708161441828) (lf 17114783987) (lf 17114783987))) (node (node (lf 97316510998665) (lf 7526956208386795044880) (lf 97316510998665) (lf 97316510998665)) (node (lf 1089973376418857106) (lf 950340894362599432) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 102762974726248130400632852) (lf 8707601870102859120652) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3293455) (lf 1071957877793341482) (lf 3293455) (lf 3293455))) (node (node (lf 10330573011789929414664) (lf 7084261376612771282968) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11658630516849915559964) (lf 14161477792) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 17181573280) (lf 140753058775054) (lf 17181573280) (lf 17181573280)) (node (lf 3375433) (lf 1062977069367787600) (lf 3375433) (lf 3375433)))) (node (node (node (lf 13355835527) (lf 864780748316999696) (lf 13355835527) (lf 13355835527)) (node (lf 1026919682161262724) (lf 954876376337989660) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 44535120437257) (lf 1099009165123027054) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726093) (lf 140749300826160) (lf 15906726093) (lf 15906726093))) (node (node (lf 43431850270731) (lf 954870334929666092) (lf 43431850270731) (lf 43431850270731)) (node (lf 11879637135) (lf 9371900847131911159852) (lf 11879637135) (lf 11879637135)) (node (lf 61028331806735) (lf 7674701293364533772296) (lf 61028331806735) (lf 61028331806735)) (node (lf 2056379) (lf 1098979475154960420) (lf 2056379) (lf 2056379))) (node (node (lf 1543675923) (lf 7084261372214724771856) (lf 1543675923) (lf 1543675923)) (node (lf 134702322573461) (lf 127557509906440) (lf 134702322573461) (lf 134702322573461)) (node (lf 2023635) (lf 7010555458514021908492) (lf 2023635) (lf 2023635)) (node (lf 3490073) (lf 855785096081817648) (lf 3490073) (lf 3490073))) (node (node (lf 119309428007049) (lf 7379508360984463310872) (lf 119309428007049) (lf 119309428007049)) (node (lf 140200686117051) (lf 1071972720797663268) (lf 140200686117051) (lf 140200686117051)) (node (lf 1990891) (lf 9002749779680795328532) (lf 1990891) (lf 1990891)) (lf 3375445)))) (node (node (node (node (lf 1335429) (lf 3260771) (lf 1335429) (lf 1335429)) (node (lf 10551960965571011592206) (lf 7822347312344609701912) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 141300197630113) (lf 1062965521945559082) (lf 141300197630113) (lf 141300197630113)) (node (lf 15906676901) (lf 140753058824212) (lf 15906676901) (lf 15906676901))) (node (node (lf 900803497552822404) (lf 1144021517937393688) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12550758539) (lf 7527109338470707314718) (lf 12550758539) (lf 12550758539)) (node (lf 128107132035209) (lf 738678308946083848) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449747505) (lf 936856485370658884) (lf 7449747505) (lf 7449747505))) (node (node (lf 7600770206283894702214) (lf 900827140743299136) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1071961176328683662) (lf 7600923351756606799930) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 44535523123217) (lf 1152999579327774732) (lf 44535523123217) (lf 44535523123217)) (node (lf 141304358985967) (lf 7674638259462424887334) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 83418980840616371656237060) (lf 7822257235954015617040) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1531963) (lf 950340894765252622) (lf 1531963) (lf 1531963)) (node (lf 1007709) (lf 8707800028486463782924) (lf 1007709) (lf 1007709)) (node (lf 3244331) (lf 1153051258790969392) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630585349) (lf 3228021) (lf 4630585349) (lf 4630585349)) (node (lf 88521357598865) (lf 918828887084204060) (lf 88521357598865) (lf 88521357598865)) (node (lf 117111747322053) (lf 127557510250546) (lf 117111747322053) (lf 117111747322053)) (node (lf 15503777959) (lf 801732003874881574) (lf 15503777959) (lf 15503777959))) (node (node (lf 1155085) (lf 112163272884252) (lf 1155085) (lf 1155085)) (node (lf 59926672416805) (lf 9371873817837565493278) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928551710789) (lf 8707601867903835865096) (lf 59928551710789) (lf 59928551710789)) (node (lf 2007157) (lf 1044926384021225508) (lf 2007157) (lf 2007157))) (node (node (lf 10035389090457605734408) (lf 1144024269602144328) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1466419) (lf 7822338327135587500096) (lf 1466419) (lf 1466419)) (node (lf 941365585509941392) (lf 127554087387148) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3285391) (lf 7231916403891613597738) (lf 3285391) (lf 3285391))) (node (node (lf 204823) (lf 774702701744455704) (lf 204823) (lf 204823)) (node (lf 1126002723126591642) (lf 950363984912433172) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6241820749) (lf 1071944681774759950) (lf 6241820749) (lf 6241820749)) (node (lf 3375425) (lf 17181769912) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221798021) (lf 3441023) (lf 13221798021) (lf 13221798021)) (node (lf 1368227) (lf 900825483422728220) (lf 1368227) (lf 1368227)) (node (lf 6912860231) (lf 127557510398020) (lf 6912860231) (lf 6912860231)) (node (lf 15906726059) (lf 1062942981286101034) (lf 15906726059) (lf 15906726059))) (node (node (lf 95117487743109) (lf 918841536971112478) (lf 95117487743109) (lf 95117487743109)) (node (lf 130304007577741) (lf 7600923344060025405484) (lf 130304007577741) (lf 130304007577741)) (node (lf 112713566560397) (lf 1153018270757289992) (lf 112713566560397) (lf 112713566560397)) (node (lf 3080308) (lf 8707655926492527198244) (lf 3080308) (lf 3080308))) (node (node (lf 114910844559501) (lf 711647907975233552) (lf 114910844559501) (lf 114910844559501)) (node (lf 7852171315) (lf 950352988990685192) (lf 7852171315) (lf 7852171315)) (node (lf 1098997070630109332) (lf 6494019602851450667020) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3457297) (lf 1153029268155433002) (lf 3457297) (lf 3457297))) (node (node (lf 84122774184073) (lf 7822131139562495524888) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362592315) (lf 129756533358700) (lf 4362592315) (lf 4362592315)) (node (lf 827459) (lf 765699907515662356) (lf 827459) (lf 827459)) (node (lf 3539273) (lf 1071986469256413292) (lf 3539273) (lf 3539273)))) (node (node (node (lf 1122313) (lf 954852740864573456) (lf 1122313) (lf 1122313)) (node (lf 126455045701766) (lf 6862963501421172195358) (lf 126455045701766) (lf 126455045701766)) (node (lf 12101460469257547055112) (lf 6493884492663606050824) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15906676909) (lf 127555295510578) (lf 15906676909) (lf 15906676909))) (node (node (lf 9961593097067773902854) (lf 864790095440904244) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 16040468623) (lf 7600896326860307644468) (lf 16040468623) (lf 16040468623)) (node (lf 100949364644900102929432590) (lf 1044949471886704648) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846315707) (lf 1153025969217847332) (lf 16846315707) (lf 16846315707))) (node (node (lf 10403094675) (lf 6862963493724590800912) (lf 10403094675) (lf 10403094675)) (node (lf 134702322458773) (lf 950340894631034892) (lf 134702322458773) (lf 134702322458773)) (node (lf 2023575) (lf 8707655913298387664908) (lf 2023575) (lf 2023575)) (node (lf 3440925) (lf 1071957878195994672) (lf 3440925) (lf 3440925))) (node (node (lf 7969822186296669536392) (lf 7084387477402337886232) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12819325087) (lf 116010826121254) (lf 12819325087) (lf 12819325087)) (node (lf 1990819) (lf 1044928581970771988) (lf 1990819) (lf 1990819)) (lf 3490133)))) (node (node (node (node (lf 1335431) (lf 3244397) (lf 1335431) (lf 1335431)) (node (lf 86441664369572064459407374) (lf 810734797835190300) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1153027620231053472) (lf 950357389721616432) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 9003074085041038983332) (lf 792723705108496420) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 2885787659) (lf 107213926793244) (lf 2885787659) (lf 2885787659)) (node (lf 26941055131685) (lf 7379562407478526738462) (lf 26941055131685) (lf 26941055131685)) (node (lf 8560226109437932765320) (lf 801728703729385480) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1657385143260282928) (lf 127557308776528) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 44531361898509) (lf 927847087293972544) (lf 44531361898509) (lf 44531361898509)) (node (lf 35737416605713) (lf 9371846811632964010042) (lf 35737416605713) (lf 35737416605713)) (node (lf 5436448785) (lf 7674512144379207122956) (lf 5436448785) (lf 5436448785)) (node (lf 1153061709118619838) (lf 936849888703545382) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 99516071190661) (lf 7600923328666862616592) (lf 99516071190661) (lf 99516071190661)) (node (lf 3959775259) (lf 950352989393338382) (lf 3959775259) (lf 3959775259)) (node (lf 679963) (lf 1071984264059142156) (lf 679963) (lf 679963)) (node (lf 3162419) (lf 1098979476094484530) (lf 3162419) (lf 3162419)))) (node (node (node (lf 2483200005) (lf 3375481) (lf 2483200005) (lf 2483200005)) (node (lf 10805829777) (lf 837768490630152220) (lf 10805829777) (lf 10805829777)) (node (lf 117111478853765) (lf 116011228921918) (lf 117111478853765) (lf 117111478853765)) (node (lf 128108541542600) (lf 936839992696242214) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 42333143965709) (lf 116561319460892) (lf 42333143965709) (lf 42333143965709)) (node (lf 3020201997) (lf 7379508371979579588652) (lf 3020201997) (lf 3020201997)) (node (lf 59928820162573) (lf 1153012773199069192) (lf 59928820162573) (lf 59928820162573)) (node (lf 13724904574675183108148) (lf 828755800930730020) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 114908697059469) (lf 1144030866671910996) (lf 114908697059469) (lf 114908697059469)) (node (lf 7718002739) (lf 9371900858127027437632) (lf 7718002739) (lf 7718002739)) (node (lf 1990867) (lf 140748226920460) (lf 1990867) (lf 1990867)) (node (lf 3514795) (lf 8781442906086034505770) (lf 3514795) (lf 3514795))) (node (node (lf 10268893319) (lf 900803493189877784) (lf 10268893319) (lf 10268893319)) (node (lf 4362559517) (lf 1062965520469164052) (lf 4362559517) (lf 4362559517)) (node (lf 1040479) (lf 7231916388498450808846) (lf 1040479) (lf 1040479)) (node (lf 3506497) (lf 1062977068159828030) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2617368583) (lf 878285499884830736) (lf 2617368583) (lf 2617368583)) (node (lf 6778429477) (lf 1144019866924613660) (lf 6778429477) (lf 6778429477)) (node (lf 13490512007) (lf 1071972723750453328) (lf 13490512007) (lf 13490512007)) (node (lf 16846250155) (lf 101166882226224) (lf 16846250155) (lf 16846250155))) (node (node (lf 774698310208405636) (lf 1144003926154002462) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1062946280693907596) (lf 7600959372857044434988) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 130306155323533) (lf 855785093397463048) (lf 130306155323533) (lf 130306155323533)) (node (lf 25233883224) (lf 7674647265562168016932) (lf 25233883224) (lf 25233883224))) (node (node (lf 114910844690577) (lf 864770297587531792) (lf 114910844690577) (lf 114910844690577)) (node (lf 7852171301) (lf 116010825875464) (lf 7852171301) (lf 7852171301)) (node (lf 680007) (lf 7231889365801174908940) (lf 680007) (lf 680007)) (node (lf 3227925) (lf 1062977066817650730) (lf 3227925) (lf 3227925))) (node (node (lf 101715094462601) (lf 7084324427007554584600) (lf 101715094462601) (lf 101715094462601)) (node (lf 8523358271) (lf 950356289404665892) (lf 8523358271) (lf 8523358271)) (node (lf 1925349) (lf 936836693356052500) (lf 1925349) (lf 1925349)) (lf 3457357))) (node (node (node (lf 4899151881) (lf 107212584484888) (lf 4899151881) (lf 4899151881)) (node (lf 3288637449) (lf 7600833264370896437278) (lf 3288637449) (lf 3288637449)) (node (lf 128106595147973) (lf 8707493781512778776584) (lf 128106595147973) (lf 128106595147973)) (node (lf 1957999) (lf 107764488863812) (lf 1957999) (lf 1957999))) (node (node (lf 9731956871) (lf 864793387331960867) (lf 9731956871) (lf 9731956871)) (node (lf 12819193999) (lf 7600923348458071916596) (lf 12819193999) (lf 12819193999)) (node (lf 113813078204559) (lf 1153035862943596552) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846332141) (lf 1153029267752779812) (lf 16846332141) (lf 16846332141))) (node (node (lf 7748434236364146507923) (lf 7600833256674315042832) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098977826827436180) (lf 950352989259120652) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 729173) (lf 1044932979480477708) (lf 729173) (lf 729173)) (node (lf 3408159) (lf 1153025970023153712) (lf 3408159) (lf 3408159))) (node (node (lf 2080612379) (lf 7822257240352062128152) (lf 2080612379) (lf 2080612379)) (node (lf 1144019871287689374) (lf 127557510152230) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 7852630117) (lf 828760197903564820) (lf 7852630117) (lf 7852630117)) (lf 3424599))))) (node (node (node (node (node (lf 548869) (lf 3473755) (lf 548869) (lf 548869)) (node (lf 12550660251) (lf 7822284261949826400280) (lf 12550660251) (lf 12550660251)) (node (lf 106115691389089) (lf 950356289807319082) (lf 106115691389089) (lf 106115691389089)) (node (lf 6778560549) (lf 1098979474081218580) (lf 6778560549) (lf 6778560549))) (node (node (lf 84122371432581) (lf 864780748853870616) (lf 84122371432581) (lf 84122371432581)) (node (lf 10994736873683535806474) (lf 7379508364282998194206) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 128107132035269) (lf 7674485120582419595272) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040943823) (lf 134152767930484) (lf 16040943823) (lf 16040943823))) (node (node (lf 10671480971) (lf 918836589504331834) (lf 10671480971) (lf 10671480971)) (node (lf 16040386703) (lf 7822320306140008218676) (lf 16040386703) (lf 16040386703)) (node (lf 1071971074416623758) (lf 720654015100207116) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16779215084) (lf 1071984265669754916) (lf 16779215084) (lf 16779215084))) (node (node (lf 46731190542357) (lf 7379508356586416799760) (lf 46731190542357) (lf 46731190542357)) (node (lf 170428463366166) (lf 950373879980359692) (lf 170428463366166) (lf 170428463366166)) (node (lf 1777877) (lf 140749837533196) (lf 1777877) (lf 1777877)) (node (lf 3178789) (lf 8707800048277673082928) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1335443) (lf 3408241) (lf 1335443) (lf 1335443)) (node (lf 105014166282383) (lf 927828389891653660) (lf 105014166282383) (lf 105014166282383)) (node (lf 1663171) (lf 1071972721602969648) (lf 1663171) (lf 1663171)) (node (lf 16577798375) (lf 127554355986468) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624254603) (lf 102259078152220) (lf 13624254603) (lf 13624254603)) (node (lf 24741897609229) (lf 7527172388865490616350) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302231115) (lf 1062937482117349384) (lf 5302231115) (lf 5302231115)) (node (lf 7852679219) (lf 130857454272622) (lf 7852679219) (lf 7852679219))) (node (node (lf 44531361882121) (lf 954868679756505152) (lf 44531361882121) (lf 44531361882121)) (node (lf 401425) (lf 9371873833230728282170) (lf 401425) (lf 401425)) (node (lf 14027448521) (lf 765699906978791436) (lf 14027448521) (lf 14027448521)) (node (lf 17249067201) (lf 1044942876830105638) (lf 17249067201) (lf 17249067201))) (node (node (lf 954846693886673028) (lf 7822320286348798918672) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 138001528610987) (lf 116009215361044) (lf 138001528610987) (lf 138001528610987)) (node (lf 1728715) (lf 6493920524759159963662) (lf 1728715) (lf 1728715)) (node (lf 3424567) (lf 936853188446388286) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074084997) (lf 3506553) (lf 11074084997) (lf 11074084997)) (node (lf 12953329809) (lf 1144013269854748700) (lf 12953329809) (lf 12953329809)) (node (lf 7822338331541218279556) (lf 130856045183086) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449976939) (lf 792727003643379754) (lf 7449976939) (lf 7449976939))) (node (node (lf 81000834017446539126980612) (lf 810737553727979550) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390292621) (lf 7379535393577343860780) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344237589254090412032012) (lf 6567833598545164107784) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16443416757) (lf 8781415881189735350308) (lf 16443416757) (lf 16443416757))) (node (node (lf 114909770817679) (lf 6862873421732043227152) (lf 114909770817679) (lf 114909770817679)) (node (lf 1089973376486105250) (lf 9371900864724097204300) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 64327135043605) (lf 7010501415318493364236) (lf 64327135043605) (lf 64327135043605)) (node (lf 3260685) (lf 855785095679164458) (lf 3260685) (lf 3260685))) (node (node (lf 1261021641035644936) (lf 6346391613663047041048) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 4362510365) (lf 116009886548010) (lf 4362510365) (lf 4362510365)) (node (lf 17181638864) (lf 140749837549582) (lf 17181638864) (lf 17181638864)) (node (lf 3260741) (lf 1062977068562481220) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13355786375) (lf 810737552788455440) (lf 13355786375) (lf 13355786375)) (node (lf 810742502000967812) (lf 927853678659469340) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1646665) (lf 17181769939) (lf 1646665) (lf 1646665)) (node (lf 7315693645) (lf 1062946279820984368) (lf 7315693645) (lf 7315693645))) (node (node (lf 918828891648401540) (lf 900814494413422636) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879669903) (lf 9371864818334892130348) (lf 11879669903) (lf 11879669903)) (node (lf 1062962225558880396) (lf 1071957875511640072) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2089211) (lf 127555698196516) (lf 2089211) (lf 2089211))) (node (node (lf 7674638256168252850312) (lf 6346391609265000529936) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 134702591025331) (lf 950373879711924232) (lf 134702591025331) (lf 134702591025331)) (node (lf 2023641) (lf 9002776796880513089548) (lf 2023641) (lf 2023641)) (node (lf 3408153) (lf 1044932981896396848) (lf 3408153) (lf 3408153))) (node (node (lf 101715631349897) (lf 9371720692151699734552) (lf 101715631349897) (lf 101715631349897)) (node (lf 8523341855) (lf 950373881590972452) (lf 8523341855) (lf 8523341855)) (node (lf 1990887) (lf 6567779561946705330196) (lf 1990887) (lf 1990887)) (lf 3457359)))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 1106053) (lf 1106053)) (node (lf 1946329101) (lf 9371846792941266337816) (lf 1946329101) (lf 1946329101)) (node (lf 106115288670369) (lf 950367284923760682) (lf 106115288670369) (lf 106115288670369)) (node (lf 15638241445) (lf 7674728321559367811092) (lf 15638241445) (lf 15638241445))) (node (node (lf 684626317392527492) (lf 918841536568459288) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11611234443) (lf 9371756724247253647390) (lf 11611234443) (lf 11611234443)) (node (lf 128106595131529) (lf 7674512142180183867400) (lf 128106595131529) (lf 128106595131529)) (node (lf 1144045712696983758) (lf 1062953976402378814) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 113810124955783) (lf 1144016570873266234) (lf 113810124955783) (lf 113810124955783)) (node (lf 1071953479747289230) (lf 9371900851529957670964) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 5436465229) (lf 7674485122781442850828) (lf 5436465229) (lf 5436465229)) (node (lf 1720444884831944766) (lf 1153055656032239652) (lf 1720444884831944766) (lf 1720444884831944766))) (node (node (lf 83417800140907063963435012) (lf 9371756716550672252944) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12416614552) (lf 1071972719187050508) (lf 12416614552) (lf 12416614552)) (node (lf 1777817) (lf 1044942875085275148) (lf 1777817) (lf 1777817)) (node (lf 3326245) (lf 1071984266475061296) (lf 3326245) (lf 3326245)))) (node (node (node (lf 872488965) (lf 3506545) (lf 872488965) (lf 872488965)) (node (lf 855771900802187406) (lf 837764092583575580) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 97926681079912863791333380) (lf 950363986925699122) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911047) (lf 140748495519780) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476885643) (lf 109962102112284) (lf 11476885643) (lf 11476885643)) (node (lf 59926403964941) (lf 7822338308443889827870) (lf 59926403964941) (lf 59926403964941)) (node (lf 13893197963) (lf 828752500516749320) (lf 13893197963) (lf 13893197963)) (node (lf 16577880243) (lf 140753327358060) (lf 16577880243) (lf 16577880243))) (node (node (lf 82209907429028706310520840) (lf 918844288233209928) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 12953460881) (lf 7822320312737077985344) (lf 12953460881) (lf 12953460881)) (node (lf 114912724066449) (lf 855771899526365196) (lf 114912724066449) (lf 114912724066449)) (node (lf 3187075) (lf 140753058971686) (lf 3187075) (lf 3187075))) (node (node (lf 954862087250813060) (lf 9371873810140984098832) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1126004372998078634) (lf 950356288330924052) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1663131) (lf 855771899660582926) (lf 1663131) (lf 1663131)) (node (lf 3277117) (lf 1071971072872398928) (lf 3277117) (lf 3277117)))) (node (node (node (lf 13221601413) (lf 3359103) (lf 13221601413) (lf 13221601413)) (node (lf 352291) (lf 927843783054671900) (lf 352291) (lf 352291)) (node (lf 1630279) (lf 1062965523287736382) (lf 1630279) (lf 1630279)) (node (lf 16040960235) (lf 882798996190953514) (lf 16040960235) (lf 16040960235))) (node (node (lf 95117487743115) (lf 864780749256523806) (lf 95117487743115) (lf 95117487743115)) (node (lf 130303739125901) (lf 9371783753541599313964) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306155323595) (lf 1044931879700398088) (lf 130306155323595) (lf 130306155323595)) (node (lf 17114783975) (lf 7231916400593078714404) (lf 17114783975) (lf 17114783975))) (node (node (lf 114908697043081) (lf 7600743184681767469072) (lf 114908697043081) (lf 114908697043081)) (node (lf 1482805) (lf 116009215262728) (lf 1482805) (lf 1482805)) (node (lf 134704470204565) (lf 8781388846397831544844) (lf 134704470204565) (lf 134704470204565)) (node (lf 3375377) (lf 140749837778986) (lf 3375377) (lf 3375377))) (node (node (lf 1261056275853262856) (lf 7379409281792660979736) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1423172670513905708) (lf 116011631378500) (lf 1423172670513905708) (lf 1423172670513905708)) (node (lf 140751985574048) (lf 1153051256509267982) (lf 140751985574048) (lf 140751985574048)) (node (lf 3408201) (lf 1071984268622544976) (lf 3408201) (lf 3408201)))) (node (node (node (lf 11208417415) (lf 878307490117713936) (lf 11208417415) (lf 11208417415)) (node (lf 8412526040113556504708) (lf 1144027563506122780) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12101460473106039095364) (lf 5239505895649074839560) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 15906726061) (lf 101167016443954) (lf 15906726061) (lf 15906726061))) (node (node (lf 17043571204103) (lf 837768497676632116) (lf 17043571204103) (lf 17043571204103)) (node (lf 16040468647) (lf 7084387492795500675124) (lf 16040468647) (lf 16040468647)) (node (lf 100949364644900102929465414) (lf 1044939576281907208) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17114816755) (lf 140749837729828) (lf 17114816755) (lf 17114816755))) (node (node (lf 1812111379) (lf 7822131135164449013776) (lf 1812111379) (lf 1812111379)) (node (lf 101716973625493) (lf 1062965519663857672) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728663) (lf 7231916387398939181068) (lf 1728663) (lf 1728663)) (node (lf 3522841) (lf 936849889374634032) (lf 3522841) (lf 3522841))) (node (node (lf 6789122479188201341064) (lf 7600869289869380583448) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12953575583) (lf 140751649669156) (lf 12953575583) (lf 12953575583)) (node (lf 1925315) (lf 1153011674492731412) (lf 1925315) (lf 1925315)) (lf 3391829)))) (node (node (node (node (lf 1597573) (lf 3309923) (lf 1597573) (lf 1597573)) (node (lf 10551960982613777399830) (lf 9371873814539030609944) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 869299194036617376) (lf 1071972721200316458) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16443547845) (lf 1153052356423565332) (lf 16443547845) (lf 16443547845))) (node (node (lf 900803498022609030) (lf 89620801110044) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 15772115115) (lf 7600896314765679738910) (lf 15772115115) (lf 15772115115)) (node (lf 128107668906121) (lf 747685508200841224) (lf 128107668906121) (lf 128107668906121)) (node (lf 7315529777) (lf 127556503470148) (lf 7315529777) (lf 7315529777))) (node (node (lf 1187857) (lf 918839888039215168) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 7822284280641524072506) (lf 1450033) (lf 1450033)) (node (lf 5436465169) (lf 720657313635139596) (lf 5436465169) (lf 5436465169)) (node (lf 141304358985919) (lf 1044931881713664038) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 99516071190675) (lf 9371783738148436525072) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228341811) (lf 116009215311886) (lf 4228341811) (lf 4228341811)) (node (lf 761883) (lf 8781587004781436207116) (lf 761883) (lf 761883)) (node (lf 3260715) (lf 855785096216035378) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1409392645) (lf 3277173) (lf 1409392645) (lf 1409392645)) (node (lf 106113677910169) (lf 927836086473162780) (lf 106113677910169) (lf 106113677910169)) (node (lf 125907840344261) (lf 1062965522482430002) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870068535266164902) (lf 101166211137574) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 15944059559947) (lf 113260637044764) (lf 15944059559947) (lf 15944059559947)) (node (lf 3288702989) (lf 9371900839435329765406) (lf 3288702989) (lf 3288702989)) (node (lf 42336231399437) (lf 1153011673687425032) (lf 42336231399437) (lf 42336231399437)) (node (lf 7852679253) (lf 1153012775078117412) (lf 7852679253) (lf 7852679253))) (node (node (lf 79724190736521) (lf 1144026468625399884) (lf 79724190736521) (lf 79724190736521)) (node (lf 3959857203) (lf 9371864829330008408128) (lf 3959857203) (lf 3959857203)) (node (lf 696403) (lf 1062937482385784844) (lf 696403) (lf 696403)) (node (lf 3293443) (lf 7674638261661448142890) (lf 3293443) (lf 3293443))) (node (node (lf 253975) (lf 810731499300290584) (lf 253975) (lf 253975)) (node (lf 9224227823600260169882) (lf 950367283447365652) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6241820701) (lf 1153011674090078222) (lf 6241820701) (lf 6241820701)) (node (lf 3408193) (lf 1071986466035187820) (lf 3408193) (lf 3408193)))) (node (node (node (lf 7231862348606289805445) (lf 3473791) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1400995) (lf 918839882200645660) (lf 1400995) (lf 1400995)) (node (lf 5302181895) (lf 1062965523690389572) (lf 5302181895) (lf 5302181895)) (node (lf 16846282987) (lf 1098971778305130538) (lf 16846282987) (lf 16846282987))) (node (node (lf 112709673787525) (lf 927848736225869854) (lf 112709673787525) (lf 112709673787525)) (node (lf 130303739076749) (lf 7822284272944942678060) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871693) (lf 828760197098258440) (lf 130305886871693) (lf 130305886871693)) (node (lf 25233883224) (lf 9002803831672416895012) (lf 25233883224) (lf 25233883224))) (node (node (lf 97317584773257) (lf 774698303697944592) (lf 97317584773257) (lf 97317584773257)) (node (lf 64324987412517) (lf 950356287525617672) (lf 64324987412517) (lf 64324987412517)) (node (lf 1098995421161226388) (lf 6567806579146423091212) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3490065) (lf 1044949474168406058) (lf 3490065) (lf 3490065))) (node (node (lf 101715094462613) (lf 9371657641756916432920) (lf 101715094462613) (lf 101715094462613)) (node (lf 35738356244511) (lf 130856044986478) (lf 35738356244511) (lf 35738356244511)) (node (lf 942187) (lf 792721505279934484) (lf 942187) (lf 942187)) (node (lf 3375437) (lf 140753327947884) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1677860873) (lf 954870333050617872) (lf 1677860873) (lf 1677860873)) (node (lf 3288653861) (lf 7084324430306089467934) (lf 3288653861) (lf 3288653861)) (node (lf 12101460473106039095304) (lf 828739306377019400) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 130307497500845) (lf 1062947379332612146) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 87420906365067) (lf 864790088998453300) (lf 87420906365067) (lf 87420906365067)) (node (lf 12819194023) (lf 9371783757939645825076) (lf 12819194023) (lf 12819194023)) (node (lf 100949364644899552838074382) (lf 8707800026287440527368) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16846250171) (lf 7674728330355460833316) (lf 16846250171) (lf 16846250171))) (node (node (lf 12013707411) (lf 7084324422609508073488) (lf 12013707411) (lf 12013707411)) (node (lf 828761849185206420) (lf 116009215295500) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1108004269683425430) (lf 8781442889593360089100) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3473693) (lf 140749837828144) (lf 3473693) (lf 3473693))) (node (node (lf 7969822190145161576584) (lf 7379535382582227583000) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 17114325179) (lf 950363986120392742) (lf 17114325179) (lf 17114325179)) (node (lf 1597603) (lf 1153014973027663892) (lf 1597603) (lf 1597603)) (lf 3539285)))) (node (node (node (node (lf 1597575) (lf 3309933) (lf 1597575) (lf 1597575)) (node (lf 88521357615247) (lf 837756396002066460) (lf 88521357615247) (lf 88521357615247)) (node (lf 1153027619828400288) (lf 116010826203184) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1892455) (lf 801730904363253796) (lf 1892455) (lf 1892455))) (node (node (lf 2885804043) (lf 98966985670684) (lf 2885804043) (lf 2885804043)) (node (lf 3288703019) (lf 7527136360068471586846) (lf 3288703019) (lf 3288703019)) (node (lf 8560262138234951729288) (lf 101165808287752) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 202317522141232) (lf 1062963872007028816) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 26939175854089) (lf 927847081589628992) (lf 26939175854089) (lf 26939175854089)) (node (lf 4362477613) (lf 7600977394952135344186) (lf 4362477613) (lf 4362477613)) (node (lf 5436416017) (lf 1044916486805815308) (lf 5436416017) (lf 5436416017)) (node (lf 1153061709118554302) (lf 127555698212902) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 117108257235077) (lf 7822284257551779889168) (lf 117108257235077) (lf 117108257235077)) (node (lf 8254873643) (lf 950357387439915022) (lf 8254873643) (lf 8254873643)) (node (lf 1007691) (lf 1099005861823414284) (lf 1007691) (lf 1007691)) (node (lf 3227955) (lf 140749837844530) (lf 3227955) (lf 3227955)))) (node (node (node (lf 4630683653) (lf 3408249) (lf 4630683653) (lf 4630683653)) (node (lf 12953329823) (lf 864790088797028380) (lf 12953329823) (lf 12953329823)) (node (lf 125907571875973) (lf 116011631575108) (lf 125907571875973) (lf 125907571875973)) (node (lf 128108541542600) (lf 127554490204198) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 42334217707533) (lf 139648916504604) (lf 42334217707533) (lf 42334217707533)) (node (lf 7315234853) (lf 7527082324569524437036) (lf 7315234853) (lf 7315234853)) (node (lf 59929625468997) (lf 6494019600652427411464) (lf 59929625468997) (lf 59929625468997)) (node (lf 16443662549) (lf 7010528450110397169700) (lf 16443662549) (lf 16443662549))) (node (node (lf 88520417992841) (lf 684626310076760080) (lf 88520417992841) (lf 88520417992841)) (node (lf 92487031319405306755432466) (lf 7600977402648716738632) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1728659) (lf 6272631652368769122316) (lf 1728659) (lf 1728659)) (node (lf 3547567) (lf 9002803834970951778346) (lf 3547567) (lf 3547567))) (node (node (lf 10671546515) (lf 918817891967795224) (lf 10671546515) (lf 10671546515)) (node (lf 3959857197) (lf 1071972719723921428) (lf 3959857197) (lf 3959857197)) (node (lf 778271) (lf 7674638246268285353998) (lf 778271) (lf 778271)) (node (lf 3522881) (lf 1153051259730493502) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4765048839) (lf 89619861569552) (lf 4765048839) (lf 4765048839)) (node (lf 6778298373) (lf 918844280247222300) (lf 6778298373) (lf 6778298373)) (node (lf 15503843527) (lf 1098994321514725456) (lf 15503843527) (lf 15503843527)) (node (lf 15772246187) (lf 855780696961564720) (lf 15772246187) (lf 15772246187))) (node (node (lf 918813498284261508) (lf 1144021518340046878) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1062944631225090188) (lf 7822320301741961707564) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130305886822541) (lf 882806691161735176) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056315) (lf 1044932981091090468) (lf 2056315) (lf 2056315))) (node (node (lf 6493974569610265067656) (lf 900799095143366672) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 7852171285) (lf 101164197339144) (lf 7852171285) (lf 7852171285)) (node (lf 581655) (lf 7674611223571009454092) (lf 581655) (lf 581655)) (node (lf 3277077) (lf 140753059004458) (lf 3277077) (lf 3277077))) (node (node (lf 88520954912905) (lf 7379472332187444281368) (lf 88520954912905) (lf 88520954912905)) (node (lf 69823350956063) (lf 950357388916310052) (lf 69823350956063) (lf 69823350956063)) (node (lf 1990885) (lf 127554087452692) (lf 1990885) (lf 1990885)) (lf 3490125))) (node (node (node (lf 79791760533807327459983364) (lf 734173610880778264) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 162730942431240) (lf 7822194193255813709854) (lf 162730942431240) (lf 162730942431240)) (node (lf 110514274869385) (lf 1152998479547695112) (lf 110514274869385) (lf 110514274869385)) (node (lf 8523735147) (lf 114361558630480) (lf 8523735147) (lf 8523735147))) (node (node (lf 113809185431687) (lf 864793393975787578) (lf 113809185431687) (lf 113809185431687)) (node (lf 16040583339) (lf 7822284277342989189172) (lf 16040583339) (lf 16040583339)) (node (lf 131405532717199) (lf 1062977064535949320) (lf 131405532717199) (lf 131405532717199)) (node (lf 17248985325) (lf 1044949473765752868) (lf 17248985325) (lf 17248985325))) (node (node (lf 1220629) (lf 7822194185559232315408) (lf 1220629) (lf 1220629)) (node (lf 1098979476296204436) (lf 950356287794053132) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 5973385241) (lf 1153019370537369612) (lf 5973385241) (lf 5973385241)) (node (lf 3440927) (lf 7674728336952530599984) (lf 3440927) (lf 3440927))) (node (node (lf 3959660571) (lf 9371783742546483036184) (lf 3959660571) (lf 3959660571)) (node (lf 1581121) (lf 1062965521677123622) (lf 1581121) (lf 1581121)) (node (lf 7315693637) (lf 7674647256766074994708) (lf 7315693637) (lf 7315693637)) (lf 3473751))))) (node (node (node (node (node (lf 155655) (lf 3490139) (lf 155655) (lf 155655)) (node (lf 12550627475) (lf 9371810764144247308312) (lf 12550627475) (lf 12550627475)) (node (lf 141300197744825) (lf 950357389318963242) (lf 141300197744825) (lf 141300197744825)) (node (lf 15906709733) (lf 140749837598740) (lf 15906709733) (lf 15906709733))) (node (node (lf 110510650499205) (lf 878307490654584856) (lf 110510650499205) (lf 110510650499205)) (node (lf 90068884532266470469812234) (lf 7527082316872943042590) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 114912455598217) (lf 1152999579059339272) (lf 114912455598217) (lf 114912455598217)) (node (lf 17114718439) (lf 17181376672) (lf 17114718439) (lf 17114718439))) (node (node (lf 113810124955787) (lf 918841538850160698) (lf 113810124955787) (lf 113810124955787)) (node (lf 16040583311) (lf 9371846808334429126708) (lf 16040583311) (lf 16040583311)) (node (lf 1071970524325265550) (lf 6272532573176966791180) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 17181868268) (lf 140753058955300) (lf 17181868268) (lf 17181868268))) (node (node (lf 46732801155093) (lf 7527082309176361648144) (lf 46732801155093) (lf 46732801155093)) (node (lf 106115288703129) (lf 127557509939212) (lf 106115288703129) (lf 106115288703129)) (node (lf 14564368585) (lf 7674701295563557027852) (lf 14564368585) (lf 14564368585)) (node (lf 3227941) (lf 8781587024572645507120) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597587) (lf 3441009) (lf 1597587) (lf 1597587)) (node (lf 87421577519247) (lf 954849988058529820) (lf 87421577519247) (lf 87421577519247)) (node (lf 1613893) (lf 1098994319367241776) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 1062939682751217700) (lf 15638257863) (lf 15638257863))) (node (node (lf 10403045515) (lf 107214866432028) (lf 10403045515) (lf 10403045515)) (node (lf 59926403964965) (lf 7822320294045380313118) (lf 59926403964965) (lf 59926403964965)) (node (lf 13893214411) (lf 1071944681372106760) (lf 13893214411) (lf 13893214411)) (node (lf 16577896691) (lf 134155989155956) (lf 16577896691) (lf 16577896691))) (node (node (lf 44533509398541) (lf 954870336271843392) (lf 44533509398541) (lf 44533509398541)) (node (lf 4362477585) (lf 9371900854828492554298) (lf 4362477585) (lf 4362477585)) (node (lf 114912858284177) (lf 792721504743063564) (lf 114912858284177) (lf 114912858284177)) (node (lf 17249067201) (lf 1044949473899970598) (lf 17249067201) (lf 17249067201))) (node (node (lf 954862087250813074) (lf 9371846788543219826704) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 102816351084699) (lf 950349691261059092) (lf 102816351084699) (lf 102816351084699)) (node (lf 2056403) (lf 765699907113009166) (lf 2056403) (lf 2056403)) (node (lf 3506487) (lf 127556101013566) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13221568645) (lf 3539321) (lf 13221568645) (lf 13221568645)) (node (lf 864779649745617040) (lf 864793387331960860) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 8412634141899923931268) (lf 134154580066420) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315742763) (lf 801734202898137130) (lf 7315742763) (lf 7315742763))) (node (node (lf 81000834017453136398098442) (lf 878300893987373086) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 130304007577771) (lf 7527109346167288709164) (lf 130304007577771) (lf 130304007577771)) (node (lf 100344827885064449117683724) (lf 828759097586614280) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 134705544077493) (lf 1153014974101405732) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 114910844559503) (lf 7084234350616960499728) (lf 114910844559503) (lf 114910844559503)) (node (lf 1089970077883973778) (lf 9371900865823608832078) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 102762974726248130400632900) (lf 7674584201973245181964) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3293453) (lf 127555698245674) (lf 3293453) (lf 3293453))) (node (node (lf 10330573011789929414664) (lf 6641539518842936737816) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362444829) (lf 116010289201200) (lf 4362444829) (lf 4362444829)) (node (lf 14497218720) (lf 1044949472289357838) (lf 14497218720) (lf 14497218720)) (node (lf 3293509) (lf 140753059217476) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10134610055) (lf 878300893047848976) (lf 10134610055) (lf 10134610055)) (node (lf 1026919682631049378) (lf 954875276826345500) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 40136939708425) (lf 17181769823) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315497005) (lf 1071953479075741744) (lf 7315497005) (lf 7315497005))) (node (node (lf 1171471) (lf 900827139401121836) (lf 1171471) (lf 1171471)) (node (lf 16040468651) (lf 7822347323339725979692) (lf 16040468651) (lf 16040468651)) (node (lf 1062963875027648652) (lf 1098979473275912200) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2056435) (lf 1062950678135930916) (lf 2056435) (lf 2056435))) (node (node (lf 7674638256168252833928) (lf 6641539514444890226704) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 99517816152213) (lf 936823495659749384) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777815) (lf 1153014972490792972) (lf 1777815) (lf 1777815)) (node (lf 3424537) (lf 8781451916583824146480) (lf 3424537) (lf 3424537))) (node (node (lf 119307817394313) (lf 6862999526919656341528) (lf 119307817394313) (lf 119307817394313)) (node (lf 12953575611) (lf 127557510135844) (lf 12953575611) (lf 12953575611)) (node (lf 1892547) (lf 828752501322055700) (lf 1892547) (lf 1892547)) (lf 3490127)))) (node (node (node (node (lf 1138821) (lf 3162467) (lf 1138821) (lf 1138821)) (node (lf 10478164980977407000588) (lf 7822338305145354944536) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 141300197695665) (lf 950373881993625642) (lf 141300197695665) (lf 141300197695665)) (node (lf 16443613413) (lf 1044949472692011028) (lf 16443613413) (lf 16443613413))) (node (node (lf 7379382255801213173892) (lf 927848735823216664) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15772000427) (lf 7084387480700872769566) (lf 15772000427) (lf 15772000427)) (node (lf 128107668971721) (lf 1044916486537379848) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449976913) (lf 1071961175657136190) (lf 7449976913) (lf 7449976913))) (node (node (lf 13892706439) (lf 1144021520219095098) (lf 13892706439) (lf 13892706439)) (node (lf 1071961176731369614) (lf 7379562422871689527354) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 44535523155985) (lf 1044913188270882828) (lf 44535523155985) (lf 44535523155985)) (node (lf 1720444884026638398) (lf 7010528451209908797478) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 83418980840614172431630340) (lf 7084387473004291375120) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12886417560) (lf 1098994316951322636) (lf 12886417560) (lf 12886417560)) (node (lf 14564270233) (lf 8707745985290935238668) (lf 14564270233) (lf 14564270233)) (node (lf 3522857) (lf 140753059053616) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1409359877) (lf 3539313) (lf 1409359877) (lf 1409359877)) (node (lf 855771900802154638) (lf 864785690750451740) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 97926681115941660810297348) (lf 950367285460631602) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911015) (lf 765703206855852070) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624500363) (lf 109964249595932) (lf 13624500363) (lf 13624500363)) (node (lf 3288703013) (lf 9371864810638310735902) (lf 3288703013) (lf 3288703013)) (node (lf 8634004080183119200394) (lf 7674584199774221926408) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846315699) (lf 140753461575790) (lf 16846315699) (lf 16846315699))) (node (node (lf 10035389090457605750796) (lf 927851487487967304) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 106114751766673) (lf 9371846814931498893376) (lf 106114751766673) (lf 106114751766673)) (node (lf 14027432081) (lf 882793497290637324) (lf 14027432081) (lf 14027432081)) (node (lf 3227907) (lf 828759099868315690) (lf 3227907) (lf 3227907))) (node (node (lf 1237015) (lf 9371900831738748370960) (lf 1237015) (lf 1237015)) (node (lf 1126004372998078618) (lf 950357387842568212) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 2056347) (lf 936836692953399310) (lf 2056347) (lf 2056347)) (node (lf 3309885) (lf 129757942841452) (lf 3309885) (lf 3309885)))) (node (node (node (lf 11074183301) (lf 3383707) (lf 11074183301) (lf 11074183301)) (node (lf 417827) (lf 954865381221548060) (lf 417827) (lf 417827)) (node (lf 5302198343) (lf 1071972722542493758) (lf 5302198343) (lf 5302198343)) (node (lf 16846266603) (lf 936842191719497770) (lf 16846266603) (lf 16846266603))) (node (node (lf 112709673787531) (lf 878307491057238046) (lf 112709673787531) (lf 112709673787531)) (node (lf 97318390243469) (lf 7379562415175108132908) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082829) (lf 8707655911099364409352) (lf 114912724082829) (lf 114912724082829)) (node (lf 139654554599654) (lf 7674638258362913259556) (lf 139654554599654) (lf 139654554599654))) (node (node (lf 97317584773261) (lf 7822104113566684741648) (lf 97317584773261) (lf 97317584773261)) (node (lf 3557187621) (lf 950349690455752712) (lf 3557187621) (lf 3557187621)) (node (lf 1098997070630109380) (lf 1153011673955860492) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3408145) (lf 1044939578563608618) (lf 3408145) (lf 3408145))) (node (node (lf 1261056275853246472) (lf 7526983234382605828120) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 1423169371576303644) (lf 116012436684880) (lf 1423169371576303644) (lf 1423169371576303644)) (node (lf 876645) (lf 738678309751390228) (lf 876645) (lf 876645)) (node (lf 3424585) (lf 1099005866386817104) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13356032135) (lf 900827137522073616) (lf 13356032135) (lf 13356032135)) (node (lf 1368103) (lf 1144030862041055260) (lf 1368103) (lf 1368103)) (node (lf 99135164195684672269221896) (lf 720652915320127496) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 130307900154029) (lf 855781796473192498) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 43432789811215) (lf 878304193998700596) (lf 43432789811215) (lf 43432789811215)) (node (lf 12819243151) (lf 7379535397975390371892) (lf 12819243151) (lf 12819243151)) (node (lf 100948774286038799349235726) (lf 7674728314962298044424) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 17114816747) (lf 1044939578160955428) (lf 17114816747) (lf 17114816747))) (node (node (lf 3422724115) (lf 9371657637358869921808) (lf 3422724115) (lf 3422724115)) (node (lf 134702591025317) (lf 1098994316682887176) (lf 134702591025317) (lf 134702591025317)) (node (lf 2023623) (lf 7674638245168773726220) (lf 2023623) (lf 2023623)) (node (lf 3375389) (lf 127555698294832) (lf 3375389) (lf 3375389))) (node (node (lf 7969714099905612644488) (lf 7822230218754297856024) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 17114341567) (lf 950352991003951142) (lf 17114341567) (lf 17114341567)) (node (lf 1925283) (lf 1153012774004375572) (lf 1925283) (lf 1925283)) (lf 3424597)))) (node (node (node (node (lf 1138823) (lf 3342691) (lf 1138823) (lf 1138823)) (node (lf 10551960982613777399822) (lf 9371900836136794882072) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1153027620231119024) (lf 1098994318964588586) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16443547813) (lf 747687708834709540) (lf 16443547813) (lf 16443547813))) (node (node (lf 900803498022609028) (lf 107212987154460) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 8633913990596238000266) (lf 7822257243650597011486) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8560262142083443769540) (lf 765699906710355976) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 202317522370640) (lf 1071964474192019524) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 9346855575561) (lf 918841539252813888) (lf 9346855575561) (lf 9346855575561)) (node (lf 3288702993) (lf 9371810782835944980538) (lf 3288702993) (lf 3288702993)) (node (lf 5436448841) (lf 6272559594774731063308) (lf 5436448841) (lf 5436448841)) (node (lf 141304358887615) (lf 1153018272770555942) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 117108257235091) (lf 7379562399781945344016) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228341803) (lf 950349690858405902) (lf 4228341803) (lf 4228341803)) (node (lf 680011) (lf 1153035863212032012) (lf 680011) (lf 680011)) (node (lf 3309867) (lf 127555698311218) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483134469) (lf 3309941) (lf 2483134469) (lf 2483134469)) (node (lf 10805829785) (lf 954857684640038940) (lf 10805829785) (lf 10805829785)) (node (lf 112713432342661) (lf 1071972721737187378) (lf 112713432342661) (lf 112713432342661)) (node (lf 128108541542600) (lf 855775199403425830) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 15944059559941) (lf 113262784528412) (lf 15944059559941) (lf 15944059559941)) (node (lf 7315267629) (lf 6862999537914772619308) (lf 7315267629) (lf 7315267629)) (node (lf 59928820162629) (lf 7674593206973476683784) (lf 59928820162629) (lf 59928820162629)) (node (lf 7852564565) (lf 6494019616045590200356) (lf 7852564565) (lf 7852564565))) (node (node (lf 88520417992845) (lf 954876383787122766) (lf 88520417992845) (lf 88520417992845)) (node (lf 7717953587) (lf 7822347334334842257472) (lf 7717953587) (lf 7717953587)) (node (lf 1745107) (lf 1071944681640542220) (lf 1745107) (lf 1745107)) (node (lf 3318163) (lf 1044931881982099498) (lf 3318163) (lf 3318163))) (node (node (lf 10268893331) (lf 837753097467166744) (lf 10268893331) (lf 10268893331)) (node (lf 4362559541) (lf 950373880517230612) (lf 4362559541) (lf 4362559541)) (node (lf 6241755165) (lf 7674611224670521081870) (lf 6241755165) (lf 6241755165)) (node (lf 3440961) (lf 1044942878440718398) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1006706695) (lf 3506559) (lf 1006706695) (lf 1006706695)) (node (lf 1466531) (lf 927847081589604380) (lf 1466531) (lf 1466531)) (node (lf 13893181639) (lf 127557510496336) (lf 13893181639) (lf 13893181639)) (node (lf 16040943819) (lf 140748898172970) (lf 16040943819) (lf 16040943819))) (node (node (lf 112711552868493) (lf 954852741804097566) (lf 112711552868493) (lf 112711552868493)) (node (lf 792728653582860428) (lf 9371810775139363586092) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 130306155323589) (lf 7674647250169005228040) (lf 130306155323589) (lf 130306155323589)) (node (lf 25233883224) (lf 1153018272636338212) (lf 25233883224) (lf 25233883224))) (node (node (lf 114909770817673) (lf 810727101253779472) (lf 114909770817673) (lf 114909770817673)) (node (lf 64324987412501) (lf 950357387037261832) (lf 64324987412501) (lf 64324987412501)) (node (lf 729159) (lf 828755799320117260) (lf 729159) (lf 729159)) (node (lf 3522833) (lf 8707800044979138199594) (lf 3522833) (lf 3522833))) (node (node (lf 88520954929289) (lf 6641602569237720039448) (lf 88520954929289) (lf 88520954929289)) (node (lf 69823350956091) (lf 950350791846445092) (lf 69823350956091) (lf 69823350956091)) (node (lf 106994141370981130044981282) (lf 801728704534691860) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391821) (lf 140753462165614) (lf 3391821) (lf 3391821)))) (node (node (node (lf 40133852274697) (lf 1144021517400522768) (lf 40133852274697) (lf 40133852274697)) (node (lf 2617548809) (lf 7379472335485979164702) (lf 2617548809) (lf 2617548809)) (node (lf 12101460473106039078920) (lf 7674476113383164837896) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 15906480301) (lf 1071954578587369522) (lf 15906480301) (lf 15906480301))) (node (node (lf 9731956875) (lf 878307492533633076) (lf 9731956875) (lf 9731956875)) (node (lf 11476983951) (lf 7379562419573154644020) (lf 11476983951) (lf 11476983951)) (node (lf 131405666967695) (lf 8781587002582412951560) (lf 131405666967695) (lf 131405666967695)) (node (lf 17249034485) (lf 1044942876695887908) (lf 17249034485) (lf 17249034485))) (node (node (lf 12013723795) (lf 7379472327789397770256) (lf 12013723795) (lf 12013723795)) (node (lf 1098979476296319140) (lf 950349690724188172) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1777753) (lf 9002803818478277361676) (lf 1777753) (lf 1777753)) (node (lf 3522845) (lf 7674701315354766327856) (lf 3522845) (lf 3522845))) (node (node (lf 7969822190145161560200) (lf 7527109335172172431384) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 140200551866527) (lf 950367284655325222) (lf 140200551866527) (lf 140200551866527)) (node (lf 8929278100447367282850) (lf 7674638249566820237332) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359063)))) (node (node (node (node (lf 1204363) (lf 3342701) (lf 1204363) (lf 1204363)) (node (lf 105014166282395) (lf 864777994168942620) (lf 105014166282395) (lf 105014166282395)) (node (lf 565315) (lf 950367285326413872) (lf 565315) (lf 565315)) (node (lf 7449927719) (lf 101166076919844) (lf 7449927719) (lf 7449927719))) (node (node (lf 9597722763) (lf 107214463729692) (lf 9597722763) (lf 9597722763)) (node (lf 26941055131661) (lf 7600923336363444011038) (lf 26941055131661) (lf 26941055131661)) (node (lf 8560262142083443769480) (lf 855771899257929736) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 202317387923504) (lf 1071971071261786192) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 44531361898505) (lf 927848738507571264) (lf 44531361898505) (lf 44531361898505)) (node (lf 3288702993) (lf 7822338323837052616762) (lf 3288702993) (lf 3288702993)) (node (lf 114912858317001) (lf 8781316788803793485836) (lf 114912858317001) (lf 114912858317001)) (node (lf 1153061708850118846) (lf 1062950678270148646) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 117110136316053) (lf 9371810759746200797200) (lf 117110136316053) (lf 117110136316053)) (node (lf 105015911276715) (lf 116010825924622) (lf 105015911276715) (lf 105015911276715)) (node (lf 614427) (lf 140753058758668) (lf 614427) (lf 614427)) (node (lf 3277107) (lf 1044939579100479538) (lf 3277107) (lf 3277107)))) (node (node (node (lf 4630814725) (lf 3424633) (lf 4630814725) (lf 4630814725)) (node (lf 106113677861009) (lf 900818886352863260) (lf 106113677861009) (lf 106113677861009)) (node (lf 125908377247941) (lf 116012436881488) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638249672) (lf 1062940782262845478) (lf 15638249672) (lf 15638249672))) (node (node (lf 42334217805837) (lf 139651063988252) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926403915789) (lf 7600869300864496861228) (lf 59926403915789) (lf 59926403915789)) (node (lf 51132458639373) (lf 828755799051681800) (lf 51132458639373) (lf 51132458639373)) (node (lf 16443662517) (lf 7674611236765148987428) (lf 16443662517) (lf 16443662517))) (node (node (lf 97316511015049) (lf 5829855753602429288464) (lf 97316511015049) (lf 97316511015049)) (node (lf 102816485367955) (lf 7822338331533634011208) (lf 102816485367955) (lf 102816485367955)) (node (lf 1744981) (lf 6493992581253686394892) (lf 1744981) (lf 1744981)) (node (lf 3227913) (lf 1153018273038991402) (lf 3227913) (lf 3227913))) (node (node (lf 10671546503) (lf 927825091356753944) (lf 10671546503) (lf 10671546503)) (node (lf 3959857181) (lf 1098994317488193556) (lf 3959857181) (lf 3959857181)) (node (lf 17248755921) (lf 9002803819577788989454) (lf 17248755921) (lf 17248755921)) (node (lf 3547567) (lf 1153052359242137662) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9597689991) (lf 79169333723152) (lf 9597689991) (lf 9597689991)) (node (lf 88255274414894044026257412) (lf 927851479636181020) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13893165191) (lf 129757943062636) (lf 13893165191) (lf 13893165191)) (node (lf 9224444023324234301610) (lf 882802294725836848) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7527046280383705464964) (lf 810742501865848876) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1062946280693858444) (lf 9371846803936382615596) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1062963875027697860) (lf 936849886690279432) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8523833459) (lf 9002812838871671652388) (lf 8523833459) (lf 8523833459))) (node (node (lf 7674566190327676371080) (lf 918813493921284112) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 64324987297813) (lf 950363984107126792) (lf 64324987297813) (lf 64324987297813)) (node (lf 12617996333166321254422) (lf 1044928581433901068) (lf 12617996333166321254422) (lf 12617996333166321254422)) (node (lf 3293461) (lf 1153051258388316202) (lf 3293461) (lf 3293461))) (node (node (lf 101715631349909) (lf 7527046284777389129752) (lf 101715631349909) (lf 101715631349909)) (node (lf 4228341791) (lf 116010826104868) (lf 4228341791) (lf 4228341791)) (node (lf 1876163) (lf 1071944682177413140) (lf 1876163) (lf 1876163)) (lf 3539277))) (node (node (node (lf 84122371432583) (lf 878288798956634136) (lf 84122371432583) (lf 84122371432583)) (node (lf 1400875) (lf 9371720695450234617886) (lf 1400875) (lf 1400875)) (node (lf 114912455614601) (lf 720654014831771656) (lf 114912455614601) (lf 114912455614601)) (node (lf 8523735143) (lf 15570763936) (lf 8523735143) (lf 8523735143))) (node (node (lf 10671497359) (lf 864793387533336634) (lf 10671497359) (lf 10671497359)) (node (lf 16040419471) (lf 9371810779537410097204) (lf 16040419471) (lf 16040419471)) (node (lf 1071971074416656582) (lf 1071984263790706696) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 140754267570412) (lf 8707800041680603316260) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 46731190509587) (lf 9371720687753653223440) (lf 46731190509587) (lf 46731190509587)) (node (lf 4228276263) (lf 950357387305697292) (lf 4228276263) (lf 4228276263)) (node (lf 729161) (lf 936849886958714892) (lf 729161) (lf 729161)) (node (lf 3473695) (lf 1044942877501194288) (lf 3473695) (lf 3473695))) (node (node (lf 3959676955) (lf 7379562404179991855128) (lf 3959676955) (lf 3959676955)) (node (lf 4362592305) (lf 1071972720931880998) (lf 4362592305) (lf 4362592305)) (node (lf 7315693605) (lf 9002812830075578630164) (lf 7315693605) (lf 7315693605)) (lf 3490135))))))
set_option maxRecDepth 524288 in
private def p36214 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x207c67c8cdf04a21cb435288308e5b337c128872d1063335c1b090b08e5b41b413290b3191a05bc12788310e5a1e6c19e83991982207c67c909919ea17ec1288269059231dc1068035106e14fc2a28cef0842112c85ac70520b316ac27148378d76064439bc737106d20c640f8cf9213233d42fd90b3191a099441886bb0a8a33bc30c9058a13342cc6468cdf103e33e413282510c2609a413582cb06c2330466b824d07321a940b7833d21321e7441c8792a167337c128836d216341b413550af86023212856c1c3048d42ae0358574a14f108422550a580de15d2851c41f08621aec3e288211069428684a83cca11f18a431c5059a0b6428282ac4b101b9207e40f861720b6415416590a0a0ab185c1289054903f185c128881f20ab4154133481f8c2e416c8508cc10c2e094440f83930732335c1b49069002209aa40fc81f20ab0dbc66f481f9982185c128826b05aa31dc0278c8d041a00ac04d824d04ca416c6659099212e1e44190872d0e820302132c251069a41641328393214e41541358011103e33e485190690596335c1cc8cc0903f0d34128905504d6013c40f5055a0b20994128861320aa33041cc8cd707260d341a283430d5605d467c881f86ba323239cc739103d41661268cc1069a094482a86130596099a82ad0a3214e429467c4265869a416c665825120aa0a6413382650c26012c67a82b918ed41561a6825120aa184c135804f191a0d748475055869a42a4677841f04a233d48518cf90bf6415485390a5198241b4135802b0096013c63b8c8d0136130482c9075050d42a612880530c3209aa853c34d04a241b41335055a14633e467a834d20b6332c12886450c8e33dc66090a520ca0994677804b18ee139c17f84c120a942961a6825106a60d7466b8c8d009e05d413585dd05160d22851d05b0c2e42867f18cf3213f188c31c48178bae1ce440b509d80960ad463b509b8c8e0a0a327c64f0ca216c284cc29920b6332c833828318ee191c16a8cf4a0cf026c14f8280a0b7416c8338cde8f3f1e6c42488308e671ccc3cf509184a2424284bc20d01360aa41e58281212b41d43d4509384a209a2848c04b04d1423e67c86fd19f5423683a8740a11710840298619088d1d7e21080530c32112239bc7370ebd422633c90878bc618e283ac8490f2141be1288264a0b7094416882cf058633d463b8cc120de416c677861920ea09aa842c4ab09c5420e2c7849ea0f708941235075a0b633bc30c82d119ea0b3c63b82c3198241bc3238299069a41d4646907719ae0da467c85fb191a00d4106809b0c8e0a645b2907b210319a4064907f903a41f64058746a0f710842588447089641e62c38552a0ef00d41068421013609341cc816f050e1e4439687410eb203240c884b10a7e112a83ac36d19bd416e1678c770586330404d82d119ea191c12682990bfa130482d907519ae0e6414387910e5a206433450758072107c1b38369191a33e41068545019210c4839c74320e320e43e1505b859e31dc01c82d119ea13042fe841f05863304837809b0c8e093414c825104d6177430b8cf90cd2206440d872d0e621e443e1828708620e4c1cc854519ae416c646506f8136191c126829904a20044015805304c2013c6778c8d083e17f4260820d01921d043a1872d0e621e443e1828708620e4c1cc854519ae33e4834c6ab0691419e128906519de41a4015804b009e31dc646906d04ce0d341b0836f19ae33e4127816f0d4a1514106819120ce1d62836c60d19e541ae10680c8a0d34194677825104ca09a41a6836d06c20dbc2fc8c8d19ae33e40b78545049e1a9435d883120cf1cb43cd833d07320e5466082e319d5419612880530c3209a2831c81b20c320e43c3505f8bfe00ec12f505d8cba02bc14b505b82ea0d2282cc7410f8203240c58430a0af1cc440885d6a0ab31dc18a8c8502c204644bc50538b0a171a828c74d209f213c3bc504d8c4618da825c60b0c6d412630886fea08f157c3be88410ff52cf635583690d9126a61b2838a934732bc1ac8c8c9343268c28e85171341268e4d489a10a1a268a4d4c51b0a2a2cf24d0c9a90a222682822c0af0b61410e36c8401208320fc42087b6a07f210c81ec82b0fa119062c585310b8d18fe32085d90c7d40ee29b85850ae940e613a8cb0a06f148425385009d63092c124824d1d6140d605182c501b540ce244847b0ae940c67b786951f5d40be814868c8deb1bd437985f6a05b3ff411884a1840600a224dc4a10ac6126a815c4210a9a185422550298cae19542d850278b1e07ca812c58f03e9408e42587eca043080c058501f8b6a152480ec20f0fdf1fbc80dc8410ee5406625284c48fcf1a0442b84ed0e771cec3f350178486287a80ac457094e147c28050138dd6404614583b0a01f1494806c4570a09402e22b85250a014026378871ca00f14ac2e250058dd61c12801c1cd20031de442787629fff16f40ff86e3042e0eb638681f78f02203442b41ed83ee159c0f643ab875a16bc1d54ffd837a08041184ffb8c1218da7fcc66b1fef19c42fb4ff5864e146c05d812e9fe716f40fd8fe89fe319b433985f69fdf08141154fed866a0e0a7f5c5830da93fa61ec8fe49fcf0e240f84fe5836a08527f1ccf719ea1a446654fe1814202942d84fdf849a0e5c1414fdd82ea0d1a7edc04901b9) (ReplayFast.packedGroup 6 0x142eb403b8076337a4d1c65301460b3414b47c3815a16c2072c2f1103e05ac657824905de1f0a070c0e1001e039241ac2570d5a431413947c386be3212218c25708611eb667b8c850f2319241af464380ce15d2225c8210f5910c60ba836b20d10d7e04e828480df189c24c403b82d632bc2188cf5057a05ac657803b18ee00dc32190d119f2180c1af839304ae09243e1825f0f0e1e2441c88210f5620d41e7820d217e323429f83631fba1a8435d403b886233d40b58caf0c86434467c860306be0e4c037824913460b1466087c3089610c467a806f13460b1466086470c861f0c0b58caf06be0e4c124800100760a1c646879106c621243d483cd07fa0e224d1c4310c86434412b816b195e268c01d8c8d06c63f7482ac6af0e093f7e2d88fe11fbd268e32187c313453f7e26980e2934705ac657864321a233e4301835f072601bc124825f0f0e20e43d583cd07fa32840a783308897191c4d1825e886305ac657864321a233e4301835f072601bc1249055086208241d383a1198233ac3e182a321b2097c3c288490f223f7c2258280a1b305ac657802b007e00dc6778c7709ba0b4c07150d184ae0d943558346a0ab1bac1af44318c8601bc0b58caf16ca415425882650eda33bc63b8605007e434486d90d921b605ac657803f0c0a107c32182490f8642fc12f853f0f1610c43e3c80b0f8d436e0b582bb195d43660b58caf049203243a188390f0e1f0c12f50d18136026466082e5190942fe1068c8d19420d8c0ef81a6a0ab0d7c1c9806f217e0a6416382d30762330463b905521a11f0e12b816b195e0d341ad87c3068d41560b58caf006e09243c988390f0e33cc86c834d06ca415286cc64304ae42f41a350d182d632bc12482f1103e0a0a85fccf32113181c844505599f2180c12f49a38f0a21243c882828c87007c00881790c860a641af816b195e2d9415d82a3057a31dc6608cf507521e6e071876d89aa16c2321c16b195e05d4646803b06be0cfc0bc8169004e004400f839300de09245b289a30c8633d43b6879b19f2183c37583cf0f5620e43c3875b04be0644302853f217d1e6e0b58caf00760924301825f0f0e1e2441c88210f561d743cd503588b2127a3b6c20d194231dc0a782d301b5190e0ba816b13463234008801f06be0e4c0378caf049217fc82f87871072206c3d583cf041a328463b814f206a037466084b11061112e04e8cf705e632121afc06f21a201bc0b58caf0c86095c1a286ab19f20d0c0ba8c8d06be1db412486030076097c3c488210eba05e40b49055071608340e18c770896063a86bc17521ab01240d150d1881e33ea82ac76d0c86095c0b58caf04920d141a186ab02d205d467c8c8d0c0600ec1af825f0f1220843ae818d03860e2a3b6c16b195e095c3b6806e8c8701bc12b816b195e190c3b6c2bb05460af463b8cc119ea028c32990d28c870d9467c8363191a01bc12b90d10c860d2c0b58caf0492180c1a6803b04be1e1c41c881b003e0044650814f206a036c06e8cc105a64352225c011003e05ac65782490c0600ec12f87871072206c5b2854519de1db4660844b0c2233d46508647029e4154334476d858a434c82e865b0b61112e2a28cef0a7e009c008816b195e180c225876d21ab12c467a88318c8e19a2321d0d102d632bc124836519f2180c1a68363191a00ec12f878910421d743c388390e86206c12b8b6518ee0834679834b0022009c0b48177032214fc2a28cef0c86182c22490330c4a17da321c5db0c8612c422546438c8605ac65786030192026c66086531061434e1628296a1a342f467950cf88b600a2865c09b019142f62f285dd0c7101be12b816b195e09245b28ccb04ea32dc679862904e6005c00c806d00de0d0c1a5834d06c60d942ee85eb0d5a323467c90bd0076180c12f878b0c7a202c23290330f8e33bc860c41f0a8a10ba037cccb02d632bc13a8cb704ae33cc314827300d23214036806f003a00641248b650726432c1a3834d06c60d946468cf90076180c86682af1982097c14a87850f0e17dc42488390c0e1e443d590c119e94336124829b013a0a043c988390f0e097a865c5dd0d5a0d042ba838d0b1e18f2864ccf3218f181c84750bb813a42ea862c01906953f7e3248fde8e5b183c0b58caf005600fc01d803719de323463b84210a9a1cb2861c09902320302860c39302d632bc124909b19820e7c67583ff079942fe6778265089542f60b58caf05320a6c14b8cc0a177092414d8280a173161c2ba50b78c0e18e2859c0510a9a06aa858d0330c7542760378272a1330144815506d869a094c0b58caf13460d3c1ad8cd719f21aac7ee505b8412081c0144b6787ce0eaa5b1c24d072e0ffc84b48338d0a17da418c66919e9207e3248cf68e571cac0054809840e0eba3e1c6ab19f11e6e0c683cb03860ff41c5476d8a7e1514677873188421cb626e844a8d47107c30085450861099626885b082d7416c665825102d60a64836909d04d105ae40f8cf90e5a0044015804b00a6013c63b8cef02d632320b6c8490f3505ae2a28601041a337c132825116ce2d8c0b583cf072605b441b816f19ae0d841a1416d84a21a843528cd706c20d1a0b5c5450c02107c3d587310eb61f0c4198191032610bc21886bb02d605b42c084bf096a1a8c2d18809039a1cf639e876c8e5b)) (q (ReplayFast.packedGroup 6 0x1bac8a4517d8da21acc3824269809e09a255cc1b1157145be1c481ec95d340f43b447f395d229d43f9872314fe0c8c8b789c522f7160c8bbc3db208545d6081900aa2df2ba43f98a7506461c8c53f858d22de259419891750b8645da8bcc51d1f0545de53a832307b6100482187b70afe15ec4208a7714fa20fc36986b3220a436c1c48a790a363db28bac9650b8e398c31f852b14f2038405d8d26a2df163412086410b8e29dc28485290afe29ec8aec6d90d02457442147f395d229d48b789c50fe6091c4b285c9064201d42c58095066232623f9cae922de27142c18a750dd645cc191917507221c0435986c50db629f442285350b6a06143f951759eea3ecc0ad91170c7d45ce32091718c7e3aa28b7ca750b1a1724120896506420cc47c7863f200e29e48b4c0e1017635e23abc7bf0ead1f8642787e095d345a410286eb22ce0fcc8b7823b15d13dae311868c95d30e3c8b8832122e6170c3918331183a3dac7b685b107b6145428d8ae9094e2b928b9d171071e0cc41908f74a2e30e3c19883231eea3dac39183db12fd45be102822d071e03fc19883231cb545b604a8cc722d701d403c89dc839f010406d41c5839e15640e25169a2ce276c2c186d9108a20343b581b31571459e11b90e0a2cb43ac3db51638a6a15ec0c586b90b6a152a86dc53721b5458605d850f025d207e29b881ea2bf15fc03c844f0a2611d28aec69d105320ac414515b8872153a8acc6c30e092ae60e481cd02fa060c0c2807b15722b5456790798a6e1b1483c47a38f46455e42791558f661002886c57d2219454e427883b0db145462ac9042a29f044456951058a6e44128a6c6e322970f8c1d6c5bb075944e62c19138a03716dc05d87678ece406c107512fa25e1b528a4c6b30e01451e0d081990051451605d820ea28721343f0868101de1c2c2ce84f0a283129c2d8513f8b5a139289ec6610e0944ee3bc884d042a1684386513983921cb436a51378b6a06140d887ec875b0eb410a51358e4a4442899c215191b3234200513181164092897d023107944b6042807f005144ae42787a2a2531a0c8925127a05620ea3fbc84f0fee157a892c6cb22471b342fb51218e021c0c326860f0cf1447e1998382a23b168467b511b8b12154a88cc6b30da9445e2c585c4a22b0d3c70f47bd8f7e1ef2889c8550fcb20ac3f251118dca1c6a887c6c50e0144360c281c8a2170fac20d51098e521722883c7230b9144160cf8552a20715fc36c51018a7616c287fc6290c7543f603b8004a1f73f8401450f98dce1c0287bc077038d43d6306826687d30fa47f750f38b5e1c123c1c7bf0f0543c629785c6a1df0d6c77050ed87061e9642087a4a1d721043b350e98dd61c02873c55f0ec6213c3fb50e586660eba3f3c44f094a1f9a642cc851099438e1f98feea1c30fcc63b43f187e208ac2d7871aa1bf1bbc37685f6a1bb14dc2a950db8866153a86cc5370a9d4346326825ca19305d41a150c58ee21d9285fd0010391025e0d88cee812b02540068096a1770fe438d50b18c0e18ea857c67b0d39427634186870bed41b6426870c8fe720343f9854a99af080c07a82288fdb15f429a8cd68b2b14d42be81b1030e07243b18765109e212c3bc87ed042a16542a5502b909e21327f1c117041d33e62dd83db0e1933de2dd83e50e1933d622b849e99df16f41ea81ff042933ae23b87cd8fda212c3e64cd78a960724665c7ed10961d92660c3f50e3532de3f6884b0ef532be31187188f0320343c0477190961dc2646c779190b213c3d94c7783723fba40fc4330aa1204631986310ae91eb686886ab004e17da12dc2530c664272002c16b195e096c66582af00091e1e02480e28e8f0a3c2fb472d908a174e406876a86ab028c06d40e582da1e12002c25b199605ac6578005190a09d465b83050ba5001612d8ccb02d632bc0728005107241b41aa4005800a096c665816b195e1e4c85d8cc105f2174e67990c71fc50d56002803b19ae05ac65782490f0e1e7467986290ba233e430186a504be000c19e4005800a33ac01d839519ad0a2630590b084bb181c33c425b800a33ac01d8cd7072a00ec66b825d19f21a940b58caf0c060d54124825b19821cb465b82eb0ba6321404e82890f2620e43c3879d067a000c12f82a7219233d2396c03b19ae00141bf8cea8ba70b84176881f19811746304863884b700ec66b800519d60b8412d425d99e618240028ceb0076335c31c862904b70dfc65b400582d632bc12d8cc10546001212dc16b195e0b8c17a8ccb01cb09d465b400582d632bc124800510721e4c0728ccb04ea32dc18183010f59001601d8cd702d632bc12487871022096c12e82e905e232dc67b86490c3e337c201800519f217441c48cf5069a1cb412f400584920d54352800504bd17460b58caf0492174212ec25b0f3a1e1c0b58caf199609d465b830304ba3f8a2e8c389069a0dc482f8c8c84bb00ec66b816b195e092412e8cf906aa1a9412f80030ba509760b58caf04921cb4836825e84b71e74397803b19ae05ac65782490ba2096c12e8c8d02de174e1cc833c84bb05ac657860319f217fc67a860519de09742e985cf049201442a6902b0962137463b809b050a1e5c4058747018a42bc66582e905de32dc642805b19be002c1b88169035542be0b58caf04ea04648578cb6800b) (q (ReplayFast.packedGroup 6 0x8dc80b42178b7a085a19ec24f06790a161268284850309341404287849a0a1a141c24d050510b620f842c885f107c217425f8492097a277c5b909dd152e29a854a8a8f14d42a3470d8b761c3210dc5bd0435084e2de8212843316f410c470b8b761c2a388c5bb0e2113d62dc84f489e716e427944ed8b7213b2278c5b909e11e3e3df878e9003203440047f9901a1fe23aac80d0ea9002e41c800a8eb720e43ad473f90721cfa3edc82b0fb51d4e41587528ff721043fd47ff908220fa3fec84b0ff91f5e42587d68f93213c3ff47b18f621f223a5c80b0e951d76410875c900b2124402472b90921caa2ebc8130bad201640785d6900720542eb45a3900a168a400c8070b451ffe40085a28ffb200c2d1455f8ffa157a3fdc7fb0abd1fe63ff855e8e5f1fe42af400b8e5e002a8a5c6e303fe452a8f2c1b5042b16f410a417786ca1aac0bb8346a1b7161c86d51e3837208aa387c5bb0e1d3fa62de8fe8a193095c86448358c6220d2351c03d0d451e461268790967b185c59e506984ae41a2136c25104d909ae128826a88871084221444988421122358c53b0d6105ee29e817a84cf0944133427384a609ca2aac5370aa9154629b8550895f10942574445884211128f0c0a11fb5111e210844688c7108c231429784aa0a5a1a4c25706910d2e12b834a868f095c1a3434384ae0d0a1a2c25706893f7612b8fdca37f162c8df49a384aa268a82ec25520b9401e2c59006a29f14648a751df820640da8eec04709c1476e109859f09dd476622b8527093d475e25384e2a3ab449c36a51d3808202328e8c1570129473e37e84e6a39b14b424c515b8a6e1b048ad4caf8d9a32ba8dec1872379472e0f881f5032e44b28e4c545184d46fe29585c6a35f0c9434e47dd901a1f72660c6f119811f363e6846c88e701ec23947d181ea03e4014476b8936126430486270c7111ce29b8583234e1b642ae8843108a20ac40687d10ed611cc0e2842702fa15428d3c58300f646860e691698e5a1b62891c23703e131de2538ad78a42137a3a7c23718ed154e8b48ad70e9e154c1dd9122a31f16f40d88214a247276419185830e46469c47188e10dca10041e283d10e021c0c55b871b0e3a1afc361864d224545a62c69168a1eb094487a51698e9e0eec2a9874f15ae0c8c883872304820cc44b991af200e45a45634ad78e9e154c56b918e990b3214200518f8776463a8cbc17d21b9463e56689d922db0c8c8bd4ad78b1a1d3c1dd874f0aa62b341918ad7231e2b2c2bd9176a0db1ba437385f695af0f1455b4ad38f6e1f3e42087ce8eef1efc3bb4ad1877625ca561c6d910762ae642785bb20d929d61dd8ac48f3b20e43ce49db8ec62136427884d0fcf1b8c2dd87e692eb0804250474f8aa62b0c3a789db0b062b3c56b86e50e462ae453a838f15a225d419891a1064a162c8b64ad1847617242b290ba959f16ec37186d91076213c42687e787c21c323a7c553158607f43f38a750b7a1d3c3918ad70dc60f8c386884d109e20ec1d685590db11d3e3f38a750aa62b0c2c685c90b8a09042848975064a465c56b86e523922b4c07791ad159e401c56885b722c21d3c42587d7237d46b603c91aca39325d419283310a4a148431f8ad101c202ec6b8519787c6465c7ff47e78fce2b5c8e3c723238546fe05d84a509921984381514f80f210a423b4ad58b12463a3f3c1b90aa62b0c2c682370b8e14243f38975064a453c426884f10461a743408ad30a4a2b3c2bf807915a9453e37185bb0e1a1c2c1e88681229e08ba3f3c2370b1a171c28486e30b7646648df85290a5e2b3c3868ad30fce2b428e2c0d50051152629a8548a387163411b85c8a37f06e411991bea383129426451bf87a2153e07f822e8873153c86d84390cf146f635c87eca37716d43f9c1850fd9154e3f98553237307ec19191b7a36a15641ec91338b7a44ca8dac32307b2410a8d3c7b722af210441f86d8a27716f41ee8323234e15648ab913aa367208c34e51b18c9a44923bcc779109e46563d99194a35f0c8c31f8f8ea35b457c8d5c13123531f3c4208750a34f0f748d2c3232085468e2148fc68aa71fcc2a98ab993b6160c55c876b101a21144ed91538b061b628a1c07b1fcb113c23a4ad58f961d3423a81310266113422780e701762b4c81b8ad08d331f843a645538b1a1a642bf857b159e2b548cc855315ae1c8c8d0918f0711154e3f986990afe2b3c8cc89750af62b540fd8331064a3f948cc89750b1a07ec86d855315a203843b780bb0a36213c8a18d6e9fcb1acc369883b109e1de48c146998b1a1fcc0fd85bd0dd6454c56b8723220e1714120850912ea0c9438087030d66198436b883b107e213c4208779104e3f9434c83d10cf640228d0c975064a0cc47b7863f200e2b4407080bb1ad1454e3f981fb22a5154e2c685370aa605f486d919915a225d48a2c5b72289467e34f919d907e210441351438b7a1424292914315a5466e28e83251f0546661208640a32f16342e485c5048225d40778ad30a4a18fc19883251f1d454e8c191530ef146561918400a32709441bb426986ee09a41bc519187ba16f40d8858322a644ea39ac00b10161cd28c7c6c52209463630385f6a31706c40e4518984ea396a88dc5372235461e10484ab0b61461603a81cca30716f41f28fe4a3031bac8a486d0a2ff) (ReplayFast.packedGroup 6 0x3f8a73cc1b3039138ae7158e78a24310a42a4511d813a0a02715c34f1c553f8e1ad8e1c9f470d3c7d14dc5836644e24edc58b0b91230e4ed92668fdb341463f81231b5106b60d881fb2299069e0d68011034d01763f68a2f00ba230c4f14ae7a00249d2475c6e507d64b6c87448c38e5208f453e81b1048a25f44618aeb2582452c3be8acb11d31ffc8d690e8918723a447586e515ce230c56592750efa1ffc8d6870095cf1b942029121226a1c04381866b0c1e4492461c6f107d61c7420b868b05e62b9c0778dc480bb28bc02e87ec91831b8c1f191d50e191fd60d881fb0afa06142da91db0a961fac3fa904f0eee3f8c109405d847a01744e288c113ca4b043be87ff03f606d4394914d13b243a4359857b0da9230611e805d138a09142bd85b51182275c0c586b924b5230637281fb12821ca438087030d661b0c33088c113ba1474368883b1086413c41491e50d2e0f4433d871c9183401c973867880bb15f40c287290b6a08f4122911d25ee2304461896524b61acc02e92f8a5ef1ca40d881fb0afa06142da92c107ca1dec1d690230dba45242a5511d8e5208f488e8a7f0dca4bda97cd0e914e544760d892f90dd61b94933911d0ec54be639492f78afa06142da914924b51886933900125810cee02580da867302a401440b780ea071205ad16924cd01761f086e303fa16ec0d981850b6a14d40e487630eca44ac81587f70ee2408c1c183850e22083c2a4833906760174310867d016e02d43008802a5eb181c38352f3872a0f32978d23909e54bbe1a085f6a5db1aac36452eba1d6071a974c4250b6147fe03c81308fdb28bc122823d12aa28644d98a370afa1ca43f68a3100ee480c3b185d3209e211493a86d722fe28b23f6c729047a286412289550b16401c2e285090a4a28d407781b10fda28e41f2868123fd48ee0fb870e8fdb28cc25285b30362226c44c86e524761c0435987ed030e28ac3618703224a4b9e32683ef0e394486372840522421c72972c57304614b8e03b9216a3eb188c30485f6a23b40ac827911d159a07fc8fa52e18f4e1e943c092df90a6447296ec04b04d94b6e381860f226a46c438e52d98c1e1b2296bc60f25ab19342fb52d380ea1b6e36d88450ba60732968d073085949c6077927109e104ae077812aa59f03bc109525983fe4962966c00d04e54b2e12f87b10f194b263088446a58f080c0838228a58b15fc961c4a5089e1a0427691570fc54b060fd9182a57f07ec10a52bd88da4aee81f86d0a573118c2ba52b7836a452a95ac7dd10ad44be8978546a56702ec2148d2ea5631f8c4299224820b080c08282288ff31fe44225277a4ee084a957c3591a8d4ab622f810f206d4aae8b092a98d221322953c783108d4a961f28e90a547027c06d52a18de21c8294fc56f093d4a763728704a537115c27f52998b3a132294bc7ff0da14a5625287c8a52715942b981eea52315cc0f8528f8b5a138a946c04d251718542245289889e434a943c4490c22138a942c231021704140858028a507492c382528189e6047434e527f8ac615c40f950af81ce04748578506a4fb1864853527b8ae607d293cc1b903e949de2ae84eea4eb0f7c939c1ff23c949c62cf8212a4df193433c526d8ee2083a935c56f0a0d49a605d922ea4cf06cc886526589be498e2d58704a4c3109c2625255a4aa1c3a92fc7e510aa1c3a675c4290b6633ac2a4525d81de205292dd12f0a9549661f1918ea4af0134223525581ce0f44116525389da444c3855251836203bc0e390eb109d493e22780ef249e213a8edd1db0a95493e3e78474a49b16043598555084e11da925c5ab09c9492688c90dca48f1f6c3ba52458b42083a85dc6e52175490e02f808ea483023c91fc019034548f61fc86f10e3548ee38d871907a219ec10c84f124731f943bf5237a0da16c291ac6810e1548ce023804109cd48c626f804d089148be2db87710fae083c2cf84c4a45b012406d522b895217da914d1630d7244ba913cff90e09489627692238b3a1c2a910c2930761487e827902b223b44748c1521d8abe40f423a521b8b0a171290cc3a90b61485e8b49202a42b081411852138086023a908c01f0345483e02084e0a41b1a2c281484f8efa1f8c427472da4061cb47f5520b8fae209434d5209a24a1c62903c017011d465e371870ca0531acc8cb44fda05213f4257520589561382901c1b3039948060238444a3ff1c3c42b87810431473e86d8433239d47f60d881fb042547ee82782128f9b16cc21487cd0a9120064008856a3f313b434b873b8e7620b28fbc1bd005147d61ef8214a3e7185422351f1894e13fa8f7c59f09dd47b60de817a90071cd4401403b807605ac1bb51eb820614128f4c60b088d479e3ff9152a3b7332c0e351cb8146038a8d6c6b31fd5453e029861904d9442e3728718a1a7129427650a38fc213b284dd0d921ba0684223509780a2111a83bc4cd0b61419e34084eca0bf182c221503980161d0a517c553145d407e02180470aa1405e03285749fff0d4483b484f8b72476a425c589239510e629b84389093144c8d648418c02428a41fc24d212d20e629a901e905715e48a7482186463e3a2cac5bd0b291eb612b87ac902b0f8c7ff48138e4a442a407c25521a50d7e125835e901b09e481c480b849a419a403c24d21350926124905e8f7f)))) (q (q (ReplayFast.packedGroup 6 0x3bba9b4d39326b61c94372871d0c9a000c89a86cd05ce4dec9b4938ea6f73f8c309937ea6b71c94372871d066a443c001834d07fa4df4173935b1fc6184c308937b1e9d4d6e89a87250dca1c7432683330756000c36686cb0cf23fdc85b935a9fef23844718ff6a7271c949c8c6e50e054e3e9c3909326ff3d3c1518eeea6df095432c936f052d4df61fe841b082e0e1c02e537783ba02329b9c01b003a4492765cf3105463b2a979c61326d2424a792c6132125000e19a91350d9a1c9437287030e024dc485b8003058e3c941bf8f7904ea3bba792d1350d961b3439286e50e060cd49bb90b70e024dc433986770d8a1c743269369214e0a641a683fd1e463c94759803f0c0a4dcc9794003a26a1b2c36687250dca1c0c9bb90b700063c441bf8f50800744d436586cd0e4a1b94381833526ee42dc38093710ce619dc362871d0c9a4da48538299069a0ff4001837f26f74dec77740039e4a000c759537b9f6e000e3028399079a000c3d587a920c241d412f8001050d4dde1298273003a3fc2001c5d50b9e0e641e687ab20c21e7412f800306794dce3d5906104bd4dc6168836f082d4dbe0119124a6b70e541cc8f4e9d7b02ec0994335a26a159439286e50e3a4b64381864d066a09549c084210aa20b9c477d1350e4a106c20b81df26e50cd619983ab226a1c94372871d0e0619342b292d920924dbc2b58573066a4e049b98023084a16c4105823508360bcc11743359d7a44d439286e50e3a1c0c326856525b241249b488ef0042094419a88df0cee4d6a19ac33307561c94372870311de0cd433b872525b244d42b286e50e3a1c0c326904926d223bc19983ab066a09440108ebd26b7037419482d6866b0cd44704ebd86660eac89a87250dca1c74381864d0aca4b64824936f11de15ac75e832f0cee106c11f823926e6094c010820b26e20c2275ec32d0e4a1b9438e87030c9a4b6489a841b047e4dcc9bb88de91df0ccc89a856b0aca1c94372871d0532204c96c8703209219349be936926de4d6c477832d0532106c97f82391fc2082c3cd48efa26a1c94372871d11de0a64381937d26fe3af29adc7250dca1c74381864d04aa0a5c01193809d7b0e541cc8ebd055e0aec6b582e71ab13af66a28ebd056a0b9c76548ef85321b94392871d226a0ccc409870326fa23bc9ad938104a60d3c9bd538d8a4217129adc333102623bc1e488a691df4d6c4779380a717090c88453898c2e099a9c3cfe30c714e1669282a31a414e0e025906ea70344d42b287250dca1c7496c8703209246c2409d1350aca1c94372871d0756095432c92d911d64dcc21082e70aa2204c0ef8416a6ff44d42b585650dca1c949ba92d8a6fb1934309936904d94dce2b286e520924dca9bccfe124594126360904921b14dce9b9802326f14dee779837f1d694dce37291250d824dcc37f53798aca4da49b79125003a4d8a9bbc8e1077e22629bacfe10fa2036a9b9c56526964364308936ea6e313f42d853158eda036c98a820aa6df00940139124a6db184c133536b809206aa9b4c013002a44929b3c5850b914d9631286cea6c7068c01484210aa104360288028820f04340838028a6c3027c06e535f814603729aec04f00a61542814c7ff21d640a26e2c6b302fa3712276c59709d94d6e12b8255075623b29acc77f0fca1df42de80ef089e1fec2cb84eea4db1dec05d85b724d94d5e2c181c8a4930f7c92452e38b064b8a814c58320523faa9aac59d09d94d4e3ff9102a05340a40e453518b0a4d2e86c934b21b94d3e7f88702a69b437486c8175269701440d152498b0649d40ff877d217e1ffc0be9248a4770f9491d92c09cd7101473541bf9ffa06fc118902d0b5a117c28041bf8ae206fc2809349895a00a29a3c5050a0615c42d68230903f161c40f53458ca212ba9a1c587093d4d062f186368fa30124026855089434cac3e8822da65608bc11681bf09414cfe892871ea67b03dc07d8028a677437c99cc71b225344a438e53378bba0d1299ac23926294cce72c83991c894cc62d584dea65f08141164dd78ace15c424e40fd88be03f428045eb8bd61b226e7cdd706a2373a6ebcdd706b23872996c7e715694cae10081bd045547b610091ec9fef19347fb53298cee1c0a993c04101b94c1e25284f0a45315ec9144fed9fda4c1c93a532585160eaa991c6eb075d4c862d5871ca63f1a0438752d9a26a1b94365870125b21c0a8fbc1bf23ed419e28b84a5089e419a98ec1850afa4c6e0fd90bea63314a42e553178af615fc50543f18e4e0fc298ac3ed0a9d0fc62e485650ace0fc23fcc7f90db14c4e2c58531093d4c462c585310b9948762dc844f2439496e2bd925a8fe716d40d987f2a61f07ec8c7530d8a5e172a985c58300ee480a7f6c1b51fd94c262f58678a60f1e043d3530587061e9c3c091e49b9f0d3c6e74fed87be3fb2928c44f24a14c0e8308742a603159c2e452ffa5fe0abc15182bb1aa54bfe97f8d3f05523ada97fc29d056a34f297ec17103814bee7f1863725f317943644f3d9aee0aa479e52f7809e4bd630b826ca17f06c485f918ea5cf0144853525180ee494296dc5b30a95476e31386250ae94756346830ca29b453428051ad8a2e33aa8a6c30709fd43be30b86c89fc7182497a4fa385460abc79f4f0d9e1a0d4c8774f0d9f463c32715ce2b06a6) (q (ReplayFast.packedGroup 6 0x5066340850d0d35505e2dd902b0fee166438654158a52171c2b185670a0216b411454138b664482818d0311f5150462c1918491d71c9447551ad8af246b2396c5830e59485e2c1921699d715e467547cd8af21f329f4c65327d14eae12993aaa81f182484f537780864dda901c58324054f8630a93e0a81b188c85b48138146204aa05c04520dd4c5e2c19316846b06e411a54098b0a15429c5c58d27150fc611e83f0a5ef0dcc97b515b8b0e456aa03c6e307ae1c32a02c6eb221d4d5634093550e214d26282850308be4d2211ac23507d142e629b90b889fb16c405584fca807019423e8462a80308149f653ff840a08a29fec233037207d466b912ca7f71ca49b343ef87de000a9fccf57053a3e129fbc5e70bbe18e256bc421084a2b5a9adc58521b13cae21284230a52040c2804f158842108c2f385df0b1614c431c84969d673f2c7c186911f9932e667f8f2b04ee3c12406cf15101a3acc13d8cb8a5e74d6c97953f5865e10729f9c259057a1a0a9f8c3a30b61323e31e809300f6323a9f7c6eb0e054fb637585b0a7d7022c2c78498a7d30b1c33c4f999f320d3c77453e7922e10a449353e5926a24cc214893a901f028c40753e3889e16040c287cca7c3153422453df8516098c16b53dd8c4619542fb53db8b1a441a9ecc583159d4f5e22484dea7ab0f9c4d153d38c1618e2398c04d0c221cc29e8c3df13294f3e1708634a79b095c12a83b2a797197c2fb40e581ca0cf29e4c255052e17b401453c78026038a792c04b1e494f163069090a787192414153c18d4a0cf29dfc03726054ef60ff918ea77718349dcc04521254ede25d8a32a76b178c33c53b3841a151451b539f8c064e7a9cec28f051a4eac9ce8272a763137c06e53af8d7e17da9d6c03701324c0e981825ea757179c1388028a75318a4139539980c6017c1865387a7324e1c55153a78c524e960318272a747191c14253a18f9e3f928d0c1b123414e7e01b825e8f5f41f43d7539b806a08349cd50a1a142202a981d30301814e7600e85f6a73741f4060539987ca0f84547538787be2c5a9bec09d05094dc63248284a6df045406e536380c600a29b0c66f0bed4c5604f8112a5b3017c089513586de1c127d0c58d0b913e7e1bb854d06e9030e01c842d20e6030a7b4c487211537ee7b48dfb06b23b627b4c351069e379a7b2c58d048243c27a1c6ab068d3d06020813526c13556246860b008e1122095c50f025535062a587ef228924c60b980a7005123be2bf929691c71a0492f906691c3011c305848d088d216e3298613059619e2409c2c90096038a001c72500064e4211cc34b06f5000e00188e11aaa44d421085ed0bbe1594392823925b2154440988ee847308e400188e11aaa17b42ef8725070e105c409c3290cf108e637288e11aaa109489a856b0b62009c01185651e8223846aa8015004e008c00e91350aca1b943928239221e4d8a11cc72525b223846aa91350dca000c38080150bda177c00e86cd0cf24dc413993870472105c197808d0f5b3b9467082771e3908e62f685df0f5a4c92001c6e50e4a1c044708d55084a44d42b585b10bbe000c38e867704724dbc1d382e71026105c887836f26fa3da41578ee0847319dc4708d55002a177c84986770dca1c944708d55084a44d42b585b10e0200542f680270046177c366857310b608e420c87ad07564c5211cc0db0472053c10584170f5a0eaa42dc6e50e4a23846aa8425226a15ac2d887010d6610842f680270bbe000c36686cb0aca13844718d4125fe1eb41a3834b062a1064887820502b6401c290938b10b624c43f98897116e218442488ae9263236443a8931109224da42dc87f111e222442d884981de2122471c8e11aaa44d437287250e0217b401385df0d9a1b2c2b283fd11c61eb41a38419221e4e2c02e48e391c2355400187250756238c7a183971f413d06884823d0415238689a86cd0e4a4e1c4704f1988ca18da76ec0130042036a470c00304aa095c1d5825104a63b7478c8f9f1e820a8c1cb88e104ea0ca47b253979f063c9c13a8efc9e2b3c54768827719994e5630886150e0d4e3e9c78ed7057635e29c7c2af056a353a9c0c61706de1b229bfd37f053a0abc760537f9da20a8c79b537ba6f635c41578d48a6f70aec15a8ed0a6e735ec7ee8d1c9e2319c43814eb9994638f413b8e249aab3c449c087250dca4dca6a0cd4105460aec6aa4d419d720aa46a05369a6d23b1c15d8d66a6d30aa41518d4ea6b70aa41518d46a5e7357415d8ebea2530df40ba834a9e2344d439286e522511a0e34182a905763b0a341cd610546352a19ac6130e0d000e89a86cd0e4a1b9438e800326d2193419a92f31e220be41398683001a005c33882ed01c64bfa788cf110e4a1b9438e936905ce44d436690b7066a4d6c18c8f149fef06941bd4f118e4a1b9438e91350d9a4da485b80030c9a4bcc19a935b1d660a8c7884f0f801a00640d243358e4a1b9438e935b066a443c001937d05ce3c3c19986e50e4a1c7400193690c9a0cd4887937d05ce0eac89a86cd0d963fdc33c93738d861c02787c2ed1e1d4da639286e5226a1c7419a935b0e0e1b0c36686830c723cb2787c399072a3c3a341c6cd04e61a0c9b9535b86fe4d6a7aecf5d05463c1a9adc003226a1b3439286e50e3a4e4c326935b26d24bcc85b8f79055e) (ReplayFast.packedGroup 6 0x548c320953b2aa628344dd83dd03f63fa43c188590e1e19ec97081b5236e0e141e3831504de27741458681061a040c504553b8c8254eaa91c6412a46554ca949554aaaf1b14a735555a322298aaa9c3f52a9f441c2b29110aa47160c0d8864107b2548caa781fb077642fc58d817d030a527c58c95518d66539aaa7ca492296298aa91c7232a4555360fd8183217d200e0c48802aa971a4c73e554984c20b5aaa3c3230d39551612b82550755550e9ca90a6aa8354747f4553f8d8a1c12a9ed169221954ee4fa83bb137540fe81f9102aa73083469d553781fa416a237c44f0a1611ba9e9d3d3093154d6187953380d209ca930c6110c1e4362574cae91fc9448602481a48fd31fa43c18212a0070f0451747f98b061fe2370c4a524c1190e22084e08baf06c4801821280d701ac32144518b6615ec29a81b50b7a518c88194a70ff220ec41e8451225640ac81183830e1a448437085d6aa63017c014552f8cf6506aa96c0bb085220e2a18c207286154ae30690fea50f4a1c2705529aa3a3fcaa93c52f20a548869108028825f04bc10b5525852a0eaaa91c38f1d0d54861fa9324aa3f181412f44af9fc212baa8ed1e70ef9546e3e880dc80ab10ec80f87d126ba0152944c50b2511491e92384c4aa33035c27355178a6a1fe2a0dc521283647c2a8ac5210b8d544e2989052aa2316342e3550f887e4d6aa80c1b52a0154362ce84c2aa170c842005509a58a2cda2ebc16f0bad541e252950586461adaa81c4290a8d53ee1ee94faaa03113c3fc45478af616cc2a354ffa9fe156489954ff87aa5112a7ecc3f183a04845cf4dc19af2334c08b8dc0a9f72ae42ac9444a8df0b24a3754f98ffe4b7aa7bc61108854ebe36193aea9eb1b4434f94f38d6653c63309004a9df19848cf505fa0be2812646c1ff07aa323410b54ed8b1614942e2465d8cba12baa75c50f2031511e1ec81b501ce511aa74c7cf08d9417e214905ea88b511420054e78b0a43728b2c40122ca4d5aa72c58b08ae149424c50cf8846433aa71d1e725bd04c63a681308e5b1acc03b872ca9c316cc8909023107a440aa6fc17d2811532683694c8a9bb20ec88154db8f6e1002a4fc58307ba527a828c0e70cf6403a097d051025d417e749905f1d3548e62de9238a9b3156c3fe5239894a03bc28792390426156c3fe877aa9af14a407e4cf599ea2bda36dc58300ee1b6aa6ac52920a5534e1919442a9a31b0c35f909ca99f1b0486e54cd8d8219cc38254cb8b061ecc3db912b0ffe43ac1c18feb06ae0722293c5272019532638187010d7a3fc2a63c69722ae209a8cec6d3233a1a5a0e6c07b039953160259468a9870d64775545d84a25172a60c5d90bba1b3aa5fc81104e552f62f385f10d9e50e28eac25323a952ee2f085e90c6d52e62ef85e70c6d52de8ed8636a96b18fc74d54b385a61c0aa58c5e10bd218e2a57c079129d199e18f8666a4fb014c93e54ad88523a52a55c42913f552a69ca8442a94f1b8c1f18ac2a10f176c84354a586da528e027826aa9434b841f28382a93f1b5441d9441a09e40aca20549d80ea1f72a4dc4930c7d09b6027826ca25344a41bb549982ea0d22a4bceed05463d32a4ac5e10bde19e2a49c63f1cfd524635686cea91f1614a46d0dd23e65022a45c487203e111aa44c6911f594c262ee9308a90f194c14b459184a2095416b44cb8e4a1c0a263c4c70b22132aa42cfeb254e49d2a41c3291f1d520603a9216a24f449c88151e9890a47a2a3fc17506c60d1a7dac175075d3eae7b88fb50d263eaaa3ec61304d551ee0d891a6a7a30f949e8547980be0232a3bc61728eb0b3c84854738c2a51c602690a684db184c1364cf787ca33daa37c0a301bd51b60818162a8d70a441d854698c2e09aa96fc77d25bd519e3ff87a51fd60e0c359833306f1519679f82af1d8d504622f850695cf2b9ca08430b85160c2aa31c5b3085250caa30c10f0051517e1f59008a8bb095416c545b84c20b7aa2cc3e3232d515e30892e6a8ab0ca420b45eb8bb617aaa29c25106e9514638284398b0e10e2a27c6170e09513680f81eea89706c48a5544987b60f4c54c4cf58b16149467a5447991a0862a22d2970f6d45461ee91511571510e1ea9151226548e625280ef042648e4277519fa33e1b6294cc1b1288a413c815944299ef06cc0e490bf0ec616848158cf6a26707fc1ea91328b27164c94c51bd8b6646f2a22c58310761d8c36a835d26ad2ae61ee840122661ecc2d08ab8a8870f74a20c70d0b42463a642c3d7190a501a8d0cf6d0b863dd23eec5832341199e28d80bd0cce132c34f87dd105944be2bf85b308521ae489751118e464442a1fc4a5089e5082a1eced305463ce2a1dc7c9104547562f482550bde4752a1cc4230a7215d2a1bc5370dca3f82a1ac0cd01a600a2a19c57b225d50c619f942e9aef15842b681ee9a3335dc2a28d18a85f06dc0bd4ecd9d9a0af47c052918aca4a42a16c1bb00e150ae30590a6a147017c0208090917314d42d987fc8e7722e445d80288d6f1a048ae869d0aae428c41146b58e761a722ebc6b70d6a0cf439985d68857145c332842b09854c1e340870f22264c1aa14c37d06ea1aac1a5542787e64cbaa12c5c90aca42eaa11d301045d5086371868124a51c6e372871b26721594824541f889e47e2a0ec58b0a4a171aa0dc5630b8d))) (q (ReplayFast.packedGroup 6 0x57ee1ca83991c95096e04d8647050d01b612d827300da15d2afcc3e72649092615e82489dbf0a9c1244dff802e003c0484deb85964eea6f2cde506b20d6c1a78dfe9bcb37941a8835d1dbd37966f283531bd557de08d8d26abeb005c007808c8d071a0c16082ab1a7957ce35386ad06f5123e247863eabe31d2c3cb55ef801e0a34849534787f21a2c0889346abdb5344adc55eb84764c4210cc1b50431445e2989116abd309047d055e78b1e433c0148083093157960a095e3840208a2af0c2431f413c9e3f0904f03f63c9a902c08b0b1e10cc40f852d2ab212640cb90cf019e4812770c1ed2916414a39bc2a71061063e0b785450d4a063c39b86ba831b05bc0c64e0184ee09ec78b4ded9c0237b41a88ee09c030d641a78e009fbb0dac7ee525f8a1a497a983c50d260d577e0b9820aabbb1a04ae455db8dfa1ac2aecc23b0c81575ea3e82db20dd57560fa81f100be010c49855d3808a5746306826aab9f14f429b81aaa89b16240ce944cab9b1aac1a254a386e6528aae5c1e5011956fe8a394e6ab7b56fcade52e589fa4b92882c5590aba11d27cdc589220901562c38054832308340c8465b8cb60a5a775cf9b069e3baaae4c7e1205613c2aa8c17d2aa1571e3939366ab8b00d410680c0ab870dbca3455c1841a28caadfc2af057a0aec6b955bdab7a0adc1608d3eab7b3b4c15a8d4aab77204495c55b98dca1c8c38046998d324582adbc6e50dfd56d60b981a2a4470ff422844f1a44613c2a09c10128254aae955870d10a6215c3fd87810b36086a955c5a10b32411c10d44f58432085c2ae859f0b4213d488987108fd3129428780ef0b6e02ec0fd82130fd21dec3bf87d70ea64aaaad9c1b9046e08baad8c011001a0d1c2f282729c0b0aac4034de79c0a0d6c6f353fd84024ff2ad7c6811ccd56b6ad683e307aa2ce2ad6cb1307ba2c92938c7e1209e49c2a24c32123fd4bf603392fca84b1c8ca12541587b25122a09c23b28294f8e2bc9412a14704d4851539d84a64e72940c515250135062da8d40a6eb14dc9ba52d38b064b4a7ffc2a91ffd4d662899358a4d714349f1471fa4d61c7aad5c4a90cbd56a68159458ab4f0f74ad1c6812b4556960da83ac8fd303bc3f484f0a35746ac23a52a187ea4a82ad1d02b0e1d568616d947d05ad567e03c8d00ab3b0a2c19582da9b7b109421084e49a1b34340918dbca02b4054179851ea3df1f8482780ef0432085c2ae91eeab3718ac3675159809a4562a37c04b28dd56661ec8400a5d314e49745597836244caacac53b0d91514e12b9452ab27020c81355918206148c281c4a70a05563e33b8704ab13139c271854d24c5561e0d89356aa1314f429d834aaa0311042a8546182125182962c56f00e14ac63308696a4e303bc93850afa15e11da938d2710aba13ca93bc31f0d3d455e03c8ccca25f01e423a451f894e147c94d510187ea4ce282fc5f70dea4402793c4a501de49da52eccf31dfa09dc7934919863228ba228d05f1eca417c52e95870afe11442c693db0b8e2cd428485291662113c340915725611146ac3958920be29742c693db0b8e14242948451225e5422228d05f0b1a561c9ed85c70a1214a452e95892a024b1459b8919123a1142a80c57f0b7a2cec59c85352a015426a848b3aab1b05f43e65587ab12417c52e858d27b619042e38b2f165a14a42bd8b2b0d020f94ac350fb8ada06ec87d5589ab12417c56a84650712524aac5c26f0cf60c32ac4ca5d20be4f6c3209053165e2ca4284852907ca2cac92f86810aae561e3879585a2ae214a92fc68124be434aac1d1db0c71560657d83bf162511461f28450aaff1b8c561527b8aca49eaabcc3991ca1488682d9220aadb06dc0ca81eeaabb1a0452b552f8ffe54ea82fd05f14ba55b4abc957f140a14d42bd955d140e19044ff83e5036a16f496092df0ff61e0c2278859140654bc387555daaba417aabfd52720bd55e6ab68a5d20be14bc82986412af1152e0c2854aaaab02ccaaa54c7802600940d1505f94ba1904a638a0113fe145cabf8a072586280c294905320bd4b0e2bf8517258545f633086dd0ffe45f2abfc64113fe145c3728723220e4d9c2e58565140a14a438c9463140619ec35984a5089e1bfc33091f8a98f2974ab68641298e55e6a3d81b12ae32cb4a9ec5832a79531ea63858508e5531e82985290a1255b4abc81b10c822974597957116561a04a63557da0524b7aabdc3c9145d531e2c1863f298e39fc33083910d8a4012abcc1b10c8207ec52e86e50e46441caa793670b9615941e885290e32463c33d877b0efa1dfc81190eb0fca55e48868b32aaf3160cabc9289166e0614a095579a4ce2cb2abbcfe101c512d625a88b8aaeb145c8338681094a113c3f192530b321feaab9d0dd0aaa161c8455571965e452c58740fd894e03f28acd0a722b255be30890a6aadb29744dc81b10c82469c529556b9cae0aac756556982ea559e02781aaaacb14a48f55563995e55868588ffb0dfd4f8602893e0aabf118403845958d721652aaec7232619548e2b18500aa0f3fcc9539102a36b0f541ee8a5094bb29742bf91b4a2e31c8c8b854aba95627da52ed5231eca4f6c320858d0b8e142429491b914c62974a838a5ea8630654a18555b836a0f6410c55598b1e067402a555582ba059c073850909dd54ee2bd86d8aa47) (q (ReplayFast.packedGroup 6 0xc8c69344cb8996162c88444cb93ba28c4265897722121ca42c28add030a3784787921322d632a2265c4cb14ee44248dec5672669132e0d8966915be1c9cae385c9261a2b742b28ad9237a132c55d56698362452c562832d07ce1ca420d555583621fa2237c46f00e65552560cac12cd14bc6227868101de4bc49675359a6b21fec2cd92ceacf307ecb0cd6192289558612383fd00b943de2c090f6995f1b9465789db2ac1493e2c08077249d56ee2e291070d8a56dc56a95570342436412384d70a624b22852d0a52b7559de01380150346523a7eec6ab1fb9445688a8e6ca483010c9205025813e3f6a086c08b226240940f681b702194316862910cab6f1b14adb5439803a009c0e094389c2f09ec70b5669acd228aa8c2c1b3230959d60f181d50ae959ce011802704164ba2b38c07b030a33aa98cd36d27121c1a560c183158129c61fe805d047a29c2938c245263104c607792710261175e03a81ff0bad173612085cc95830614560566fa1d259b635987f2acd715fc9ac5669830e060c51b566789b247a27efc04d1fbd59962d886e5205d01f60e1807cacc7162486c565f8556597a860c03d2181598614c9064acbf597c70c8661053239449e2964cacbf1984b2b565d80c2076c04653c182de4f02b26d64d1a4a0aac69a565b9c320aac713565985e2442ab2bc2bd0546394ab2ac1e10721594e02392c8aca30aa415d8e18ac9f0aa4728564d85820aa4729564bac92592c15a829d1a49592eb248e450552349ab24c29901c1591e2a2803d106f05bc3528357106d590672c88418a8a00f43528357108158fe03b87dc94d329a41fe9641155e58fc50896431356591619390faac870904228563fac822abc0fd85832c7e0f6485f563f830a58faa65c1b32995590653483c707762b948d88b20ac7f2d140be81832aae2c22b1ec1b3205113c63c188590efe1f94077868109e158eeb08867b0e1d58e62c38094ac6358c49f1563787b24c72b1ad1f70ae9555622784a52aaa4062279c44f0a2613cab19c67727dd15260c28548ac631fac3f09288ac5f06c40fd83dd075948661d392188a9716d42a553218d8a4d6a38fd3210e3d58b60c2857d1a8104ae05d8f270e9a04aab15c23d07d30fa42b39620ac530104047801701b9589e29084e0ac4b16d40c2820eac471ca42e55621847a4422a75c5b7017653aa926d24d02fa0712b0fc1b904664ffab0ec3ab0762081c7a155e5837208cc66b95e52259586e1458698ac333c9c3b756178cbe4ebab0ac1b11571536e07f94268f7743aca6d47558eaa1eeab07c32d083557562b78498a50719dc941551783725752a61c60d2b05528e30b94a28d33081437883f7076113be252869909dd51ae21984dea6070fe408887210b5616bc2838571046129ce391871a88cf4bfc16b8a2e839716ec50c89c514e2160c53e85350b6a06140d9925b0d661ca487489db14e629dc3f3885110a6408c87587fb0a92119c0e54a71938a2864394921b26024d9c2848a71048a060c4b28583016e1d9439e88470daa440c3598a7726b6436c213926914f11f0e82e86530f860a5a980c6c50e52486c9ad87070e02184426b86e90cf14b2e28a915ca2230f6c20087b3205643ec38787b90ea61edc3ff9110a54b05f4a7351118cf6440c3408a7714f6403c28f80e7020629e47fa8964a1f707ec8db507381420372555c25704aa0ed2552caa515562ab42bf844f0b72545a819c1b90451086e0da83df0afe03bc0ff93590435246619189189f87349c08b8c989f3b41cc06444af895e16c2061c4c101853bd615f85ff260511fe1568eb680cb11fc03284629db3094c12a830c9bcf06dc87d49af8c4a40cc31f4203840608a24cec0110695264e01f92cb0859262e6f3835d298525f61ad8ed892db0d4c77549618052416ca35494f8a2a49c2474c677200921d611b85cc83d307a40ec857490e721cc77f85fd1de921ce30285ff1f8510660dc823727fd0fae1f5800284db10644be899d2c1e57841c6960f0832262c4c9897d133a1bac87487030c1e1b243558f9d069e0d447768e0707ce4c941364419932625f44ce83e72c1e264c20c887312da0814980822a90e725f44ce960f0832000c95289ae8833264c43a8873083244444d744198832253c4be899d047a25b44b089932c1e4b04474877c883325f44ce960f070e58541218418ac2b25f44ce83e71325583e4be87291339264eb0a897d133a264c42987ff221215dc36c4993ac1e26bc3f38992ac2b583c4d7899312fa267411e824312da512c4a7560f92fa583a265c6e52b72442c26586c324dd584e1e8870cac17025464851b1840a584a4bec9610776264c4be89af10ea21cc1fa9111ab721c8c37587030c1e44448d8900892fb25f489d896cac131accadc497d92c225f4102960a92fb58244be89612c16584e1f99012ac23148428155d5846e1634ad995d5045540960dd80832049583e1f7899cac1b1cd43cb560b8776264ab04c3c712c1581e80f948cac0b034406c8028a0070f9c14b45d58776400a072c2810506000400485cf0baa039412f53cb8a7214ec2d285a7279552be6ec835d1d092696a57807b00ea2692a57d4af14154df6323937cac07121422145cd8b1a1732b00c63f0c1205dc1b286ab0c72476c2c386c8abff0a6433c55fd8ace01b2a38c60b28e1) (ReplayFast.packedGroup 6 0x8eca6d43e98396226c2a988df07d2154c46f90e1145e154c46f88eb099623944bf83db22221a044bd942691cb132c47592e311c923ae1fb954e91bf154c26588df07e24e2cb10857711d606cc8d348eb93b22b3c4f248df8aa628bc2658ad1145e175447591c311bd23ae2bf8723159a0c9c8bb48df93b206cc46f8acb11d61acc362913903062ada475c8df159616140d9921b0a12537486c9357084e1d94383926909ae2b1a46fc7f324ce1acc3b1902b2b721c0456686dd19f1154e11e85529137072c44d87290e4628bc46f823712aa26cc51c88e7864e45ea46fc72311be255451c84cb0e5228bc1ed857f11ce2b0c20c86e31459239e265857f064e4b2c56186e321c2044456448df91be132a472c4cb128227942bf83db064e4b2c56189e10dc60444a1389d891bf237c4aa489b8396084444d8a2f14e2255426591c311bf4b8c4d9489b92aa470c4d9889911360ff4193917b14721b941fc871d0e3657b453c4469a37a58820e5c1cb12ca11a49c583fd00ba16141228abf11be25044b88fed15b225cc1f5897e91bf4e2c1fe805d0b0a091455f872925c2237c44d89b3113228ac56c8fed147223ac51648df8b0a4e2c39488df11ce14949c696771fda23944ec89dd07d64d4c96f89e491cb4b8c56c88e491cf16149c587291fda275c803894f25c62b6447388e591ca2b7c4758ac4929f4e2c4ec894f07d627924ebc1b513ae27843f489de93af07ec0da818320521df43b992cf228a2b8246fc1b513ae4b8c55d90070a4a2af2234c965039628bc2348115048e0c9c46f90fb0b1a1714284832707b23a44acc8a310f6614948f78a3491bf0c9c0da87232c8a2ae451c4469839611a42a989b304822552234c1cb12ca070c12388df14fe28dc234872314f511a629a9117146206c42de94e31472485c3fc9563089e11a451a85291fa129fe0e1824711be28bcb1b8a7f222e541c56e4a7f8e46538c57548df945e06c42c288df14f62b947f94a7ba9c628e246fc5850386091c51787230dca56ec88b921b209214bcb3b88df113228ac1db8a731459237e1e283bb11be440455b4a7387ea29ca53cc1c307162b0253bc723272129c69c58a70938b0c9c1ed95a322a925964b289c5271645aa4b2c9650396070c53890ac92cb072c1208245138a28bc0d9896514ee445c298872314fe16ec1ed91e710a633e438785990cf61a043fc8a7b089a47aa4b2c1cb048227141228a2f1432259453c8a7f0dca11944e291032ac621147d985d30716499c8878a7c94f3271469b8a2e92cb1c8c74741cb899611940e58caf0afe410453c917114fe4c2c3948a2f1a6e440c4e2896510754c2e2dd84cb1f42172c4e28529036655d453d504189964c347b287290e4627145178e8f9a6e29fa657c5bd099615fc2288729271649c498681b5234e27844ef95751d5232bc4f24d378366440c41d902b0fc215fc1ed9111244a505c33d8a7b089a55924b2d02b0fc2132c9ed858d14fe171c912852914f5072e0e593db099634dc4b28e8f12fd34de9c58a2f27b6410450c8d3714fd41069c58a2f09963a461939103208256620e5d59709960fbcae381cb0e524d9c265921f0ec658fc748894124ce09b2748c3e509961ca4748921f0ec64adc98583e713b158fe4d9930b12a9565e2658a2f2afa565cb34963f2a0e26cab34d50712a9571e4bf92e313c9565e53f8a191a6e2592abec723195e3aa2ab1c6e52ac5558624f849b086e433a703c5d515992b0656081a71c0d489622785110d024892a6ec17d030a539c56554d9864e321255fc2472602558255ec971157a1fa455f542181ce3fd2970c5cb243655824a7c729200e14844ee89e10afe03bc3408815129e276441d9180a4270bfc27f516b8aa62862893c5c31eed4446893870ea1cb16b426f4e8fa43e5372572d0290ef92b6e872838295b306c4abe4977836a4b841c244fd8a2a2b6a265c4cb271613f2095c50f025513f627e84cb15ca154c4bb919912aa46fc5198a2f07ba146c27a941d146925de2a9919915b21c244bb4d37864e44424bdc11112f52b96265858d220e154c51c44ef81de0c9c3f4855d09dd2b6e1ee84f495b3438450c49798faa13223a7c6810e9e1c2a4bbca2d145e50744aa858d0b8e142451c8a35280e1a0442a8829235d1d3ea1094d910a113f627e8a310e9e1754562474f95ca2b644bc8adf09fa132c4bb964314ee1d3c20c941307a2039c9838ada92ef2b645178a3112ee03848b54ae592f22b7c27e8a2f1462132c2c68f650b8e25dc284852115b60eec56290e114ee07ec1ee80ef09e2085a4bcd3db099513f69c584ca89eb1a0427880ef09e9132e27e89dd099628bc4bc8977064e2b9453b8d372c2a2b7a69bc4fd13ba2b9453b84cb145e25e44bb83272b2e554c5624ae5a84a132c51784fd12f225dc56f8327190a2b14a1380e702220f6c56d84010a2a1a04ae487b292f313f4265845114ee25e45184a758222509a4bcc4fd099628bca6d8a7489fb132c517858b237e13f44ef89b3220e507432089e513c203844a08681064e02ec6938d3705e20f6c69644fda37e162c265941d0c82441c5179213146625e45708ae5064e1a041dd9615158e29e437590e307e6509c102856d09fa0f6c7475213945e154c51a895514720c9c6429615145a2864a1380e707b64c1a8b5c0bb0662))))) (q (q (q (ReplayFast.packedGroup 6 0x1a0474f8eaf1d063a5c2df83c712ca1b3ca5e89c5287206bc0ea886323322b5445b90f10656234455288d90a8211ba465c1ad1196234c46e86eb111e17b42f3868d0d0229ec562917f0e0619848ce4ac58be214e421185e70b8617047d686cf03d250e248fc897102a247c4674a7b8a2a14444318f1511a1234e0d688cb112e2054467888f0e4629ec43f858d0b8a14244698ad5123d234e8bf88970dd623642bd85b50daa496c381883d0cc21f5c1e3820d12ca58cc8e088d294f71c8c44b81c3156e59bc46c4815902a23e446c481594f614fc44b81ad1196223c00a85ed004e179c9c5872907d60694803868d102929ee4698897111e06b44658ac5158e234478a88630176005401180dd0a7e17b401385e727160fac43f81a50d1a29ea563d631030a4e2c43f4ac58cf62b1434088dc958b1c9ca2f4ac1884a14e49f644f58a2a13d255fc51509e12af6b2f8e648a87150c70a4a7f914e02ec4834a7b830a347a4f0c823283122de46e888f0bda179c34688b6923f0f144634909830a1a0470a489181ae19dcace421787c6085a446c58f0842108c9fb849683931b8c91a41ad911e07240d6938b111a17b42f388910d1a242449d87290d02512c757823d11b124260e488f9a7162ada448c1c9072622e2446cab7112106b655e81c9111e06b447c45438b8638420d6c1fd002a14fc0138abd034a07241c9888f0bda179c39488b90d1a150c40a858b200e588444681ad11a52056a5c8e13030a27844494543872622e400a853f004e06942a184a50a1a1d3c40a8909112522e61f88a7a902b0e4c2c58f152c4259cc40a86dd0dca22e444948f9802a14fc01381a50a860e4c43d872914fe22cc55f858b1e2a5884430891f112e59cc36e88f8957f1084a5c91a3115d29fe43d8015003a401ca5c88af0a223f442978a7f10c1150e21085b30b6a22cc39490072972384c2a18fc6957b4e2c0e448bba3ce214a3a7c5b90dc61d3a40aca7b11b906b645981ad126918f679a82af1d7d072640a8f150391153e11981b90a9d07260e4863d077615ec4308327190a22fcadc86b307a6511244fc823235d18f60e484210c7a22ec9ad83b70d8a227a55dc3b7113d2ae60778dc68a9f0fe42a749e18d023f5a40ac1c9111e20544f094b90b721c8c1dd88af10f6113c63187f983661fe255bc421002a009ca04935b11ab1b140d148158392205446a4a7f811e01dc6804815a80e214c9a9881494f71b94b3949dd84764c3240ac3bb115d18f61dd81c88baf01e467941c98bae18f48e381c88c7b18f44ee886c8baf18f4436888f119e03bc2eb888713c2205449549e1872627822ebc5830bad18f653d8a7f119e18f478a89128c7b590c44380150bce177c00e846500f618f404987231a0129fe391823b084200542f385df003a57a4af5930d26ce221c489863d01264f9c03d8cf094f724ac53d8937111e24ac00a85ed0bce177c00e88871e2a18e434686811226024c03d8cfe94f7233cb21944b110d29c611d9526946b502497b935a94632da490e41c9910e160c21088ab0366454c42285d324ce0724a6f892693c31b9439191c32ce52776447892b0d021b8c38588530f9e21543f2882912e2244c42885ed0bce1a3408a85b9002a008c45581fd13ba245c06e84a5017616dc5c587fc93bb108400a8425004614ac27084df0cee036a4b8c5150afe113c4b8497dabf639ba49cc3991ecd1a0e9f98682925f25f4775491f83fe07f444b48f7877e23da45cc4a503fe16e42d988b911f21dec92c8876921322fc49d926b126523e60d8923891ab0eec45f47118dc61a0438848b78d02377a447c8b7111e28d4484488f911e235451889390de22782447c8f9111e160c497891f116e0f644ee931a946323e44478a710ec628c446a958713ba22da518ca7914622422538c92f123e40ac53888d514f2501c4844a798dd62782538d04f11f2223c497891f03620f7495f88b6946b24bc1dd891e946324bc48f83bb116d23e647c893914622354497913b123d28c647c89378b1a06e4a5e48f98b1a23e411b910691f322dc497891f084228c449b9409033e23e2518c92f123e22dc46a8ff30efa1ffc2bd87230dca4604b3948f9878a23e2516c5890aa1278610292e8925f24bc9c5888e925f24bc4f081c30dd6108400a85f1004e177c39487010346502436449e1925e1bac9c5888f13c224dc51686b325d222dc102913711a928b649789e58e5243a24f0c421264124be49783ef127124be9c5888f0b061ca40138909002a179c2ef801d07c222dc4ee931b11aa08f49b389db034a323c49749dfacae596a4eec42102fa0614a04893693b307ec93692be93af03bc3a69160936706c4927497f82a203824bdc60f0bed25ceb278d3292e34a047f2494f823231ba4a0cc970732326a472c7db09891cbe2dc846f8a16113c29a85b308521cbc3fb855f0fae1f2c3f2846e91371a04757481786de0cd48494269a32609a230fc24b0c3e205a265d33704d5072e0e583e91136237c11d84cb282623949868729145e28d451c868107b64442472c23b1136237c265941329b628d42888a35145a28e4a1f8a3291bf08eca12489b84765094a09823b0aa6237c2b384cb11364cd4517489b8776226c56648dfa21228bc88384cb1c0e226e1ed857f220620ec56187e120561b8c9128ac88aa7) (ReplayFast.packedGroup 6 0x2f641a883531756528c60b4c0f92be2f64607938906de3022647cbef182b4ea46084c0f982e303c4af8bd9009e424c3068c10981f257c5ec8bab181241946068c11278a43d45bd8361180e083456441a9808a14dc29e836d03c206a24afc95f18212686023956e92bf26844af8baa9343352c0218c8e92bf33c46a58c0912be303c2498d1f0129257e68c825912be301416c940d1829257e2848d190532352c29b8d55181a00fc302835904be1e2c3e3907d19e216944d08ddf16f6138410684b912be14742164ddf8b4a0104169809f276126862848c0d053216942b48b9b0a02377c5bd82d31826137c25b842d08ca26826efc11b01325712678ccf1178a096468c8d4b02aa0b5a678ccf11a9536ce23280949b47169c3824d6185e208c260ac6931829352e60c8d611a9533fe3118cfe9ac3170c5e24d4b96a615a42b0827718222fbc31f862927a534de30584989a3334dc68c81cb05762dec1988d3d8ac2054c0a785c695c715142608ae29a6f3464604840d1789347e0f28bc49a3330146088d1904ea2fba68cc27b274e2d4a67fc53b0a72181c96a4cf182922f12647cc8f178932be02085390a7a027ca9849a18a6626846074c8f8a6e14f40ee81a4857314dc29e9120856715842d842a185420acc15b829d1ac10ace15a82a185420b041558d52854335cc1548f3885370a6c15882b9053e3b0a14dc2a11a960a6c6b042a185420acc69e4b8b84c60dda5b4ca6916692bae25d8c5489f715a427d85b095cb169427f496d869a0e244c5492f92da24ba570c6090d912b7e39c8668874b0e949f84add82ea069256bcd191ad9019622c847d00ca137a568c5732bf92b3e3789100959b00dc77a4191806a064243bc29d10ed2b2e2c18e7895931804b2345498afa152239bc5ff0e6d2b1e150937c958b0d5c9e0454b8afa152a124c35904912b0630090c095733cac0d64aa5808a570a53fc2cf2789197616a8f24815f02bc32e4a7b95ae06b24b2c57f0da124ee0d99466926f16ecaba49358af65382499c50d287d247e0da94a0921f1c2c88984f29217191c40ec7c7103a19a2484c04f06da41ba483c04d0e6213749a192c89037206440d907520c24e8c000825e92073c747b7827919c1234e78e8ee504ea3dba45ccce904ee3bb245bc5b10ada08aa44dc255001e008c054822c9127099c83785db001e0a5a447cea51cc61a4475148898b1e02240f74883aa4e46fc9eb48778c920e64141486f8d164c0a434c3e72c1d205694b87e2842b172c2e2858d048d06be340923a835b08540d6888f0bda179c56081f9102a1a3443481af115622fc394889a835f06b40d78211111e008c00e886f271624ac3408451022621b40778db290df00540138ab7034a21bc4958887124e1a040c28dde90df2adc39490e90d66226c4499137127521a60d7888f07b23fa482787830f6621641fe8451263e542c43b4815842a554c0d645438aca442a10ac1ad035e205456081f907b23fa43be904f0ffe1ecc10a950b2206218478a88ae842b06bc0d68815042a0f640da8ac103f23fa43be87a507060ccc1e39521039508562f685e70d1a20542a181ad035e223c10a8681117e21a428485c310de401c78a893509de21da437c1af0422223c2108023003a52e47e3886f022621dc0778dca90df590c2978ab727c921a644781af035a150c40a85ed0bce1a3410a8681117e084400a8027117252e4499851110d2590c55b8893034a24ec0c28e0e90d306bc108888f004600740898ab910ed08561088215117e21a42e188b7117224ca434c2111106401c78a88b9126a21dc28484ee842b0f74ad384fd263e20ec42b878110d21bac56081f9042a1c042ac911890d308442e18ac1116e07e410a918f0aba497c45c888910de3d9449648158a8606b40d78211111e17b42f3881512561a3434088690b8622dc48988b99e2a223412348b788ca1444a5c8fcc90d321a4441d4b91fad21a645580150046401c78a891701ba21b405d8da2902b22ac56081f90b721c8c0da881510da57a478a8ab7110e244c4939317089e14d48739266902b4b3c3f48917200e59ac48945438e5217b42f381ad07d61a3437581af0a864e2c12288bf0e022adc44988770d661fd449d4543835a223c34081af07ce0f947df41ad835a1ca42a141ad8a8606bc10881ad120221a4b218883114e59cc36e962f102921a60d68543035e223c434890109fa2056391890e8a8706b445381ad0a8606bc40a81af035a08444478023003a044c43480ef116e401ca5c8dca916f21a400a802301ba29fc689481592023c54a8389028a8706bc10881ad111e008c00e854302fa22e448194b90afe144445b811310d203bc92888151b6122de12288b6917306b4453854302fa06bc0d6888f03f6401c78a890710d2143cb0c4543835a150c45348b7a9723aa240ac2431105150e0118027035e084410581ad08425024485888f084a14e42f3938b117259944418909121d06be40a81ad116e220c4538ab71216061400a8027034a223c0d788d1121e17b42f3868d0d02377c11d85430a2a21a2468c8a711062adc48588cbac121fca45bca79035d218ea04837126b520560d7858d046e441c49b47e38fc6214c912454183661fda237c6fd06f906be44b8815119e223c2dc84210bda17c42f388d311ba247c465868d14f6)) (q (ReplayFast.packedGroup 6 0x1c5c1c080f1053e026c3ad8c37175e2fc49b88035041a1e5c83e82792b8a430c5ab8bc9022a2e7402f875918551d6e38b8381053e026c13f8315069a14dc1b083690ec209844af8c4517e6311c01a820d26e21e5c83e82792b8a03245ad812709621d6c93e8c3c8ec31c5c1b4836112be311429b829f041a28dc01a809b26e21e5c83e80c9096249f4399474b87260d2a399cc470a8a30f238bc29f01361c5c5d38beb17da4dc43cb907d2b8a2f0c09387328e2f0c54059827f070203c43a582d7053e14dc38b836512be09d413d8c0117f62d441068d55146e15145fb474b97e209d45ee471784ea2fca1c0c0f1053e026c3b083fd07fe257c01a820d070230dc6168c2b17924dc43cb907d2b8a430c0918b9d16ae07943a54381841a00d41ff826f053e09fc18a80b3069a1c5c62787af188a2f541c9836106ca0b5c5f58c6b0c060e0486687a717461e04112955b14311c5e14f809b0e2e4dc24afc0f1053e026c1a68baf177a2ec49b8836106ca1e4c5d38bbf20c24e7a41fc60304bd1ebe29d853d12bd1d86078834d0ec21ebc1c9883e92bf0d2c61b47af841a0d345b18035053e026ca848c37185a4dc43cb907d21860c045ce476181e214ec29e8baf069609fc2d485a707620f9c0788baf04fe0c540598467067b0d845d840f187321d845d88399016609fc3b0829f062a14ec29c853701e22ea41298ba50f5e18bc19e8a2b070e01744af82d6945714ec29c8a2f08ce257e13192d505b50cf63d783990ec203c45d483ff06791ebe1cc876101e21ebc5d4485f88ca18fa3d7cbbd0d222ee48638bba8ec30d343b0479d8f5e0f2a3b0c29f01360a0441f87178f2e0c849cd40f187320a7c04d834d05021e5c83e80f1107e0c84ae240f186fe09bc13f8315176603c413c8b4b0e2e2e940f2830d0e9708943b040f181e21c5e2028ba481e30a7c04d80f1022a048c08c8b4b17262e940f2907a81e30e6414087970e96169c2d4827f06660ecc1838b9300b603c410883fb0e2e2f023b0c13d048d1cfe29d853925ad1cce2e18be48c3b1e4c3ce8ac4867b0c0c5d94287a0ea0a0203ecac50e661e5414040078c1a001c059818d053e0c5416d80b3084e169427285372126013c5d88ae31885001e1288cff031a0a7c14386010072107c04d834d0c1a093429b853d0ec22d6c5d88c450246013c1b3864926e230ac3c983990d4a1e7439f9057067a1874003863b08ca01f40d24761853e026c5ad8c4502464dc484695c4850f063404d834d04a201149dd829910be0b4467f828712be28ac25c875b8a8a00e40c6809b041a1d843d88ac108ca2c74ae287430e821d6c83a819326e2070c62d91d117a92c7608a939901211d8604d87490ec21e64861819326e22f545d181c3173528ae01c809b0d461ec43a4906a92bf00e4106895f1f3a1a8a4afc4b929363082143c85f0c02107c14384b912be4eec14c8a2b06ce526c5db4a2b831a026c9d393710f261e64324824d14561a946154a2ba0ae187c30e8bf9092642c24afc25119fe526c62d428784a2217c67f93bb05a20a6402286010072109c0c6809b016616944af828709c2124c515874120ea4dc46224a2b818a045404a809103ba017c5e381191729257e01c809b177a2eb432482850f261e5c838907d085a031423281150232024402f8b92850f094442f8cff27760a643008039031a026c2d485a706ce0ecc1438399186e192414287930f2e41c483e842d018a119408a809503ba2f22143c2990c0200e404d85a50ad218fc2328493085a13fc3e087b1163a41d43a48287018a192428a8c5a90bf1acc6d14759808a572a0d4c5a722690636604818d1456257c5ec85a706de1974382418d9456257c5ec85a90b4e169429b8b7b031a1d6460481a906c20dbc5d58c070766305c1068b53181a49f442f875e96a714dc2a28a4f072a30642038c0a8eb32d4c4af8bd91456303c602875904c630448478d188eb3303c602895f17b209e46088bef0c1a18a49669092831b303c602895f17b20634006804516a609e4647418d8a6e14f40c681a50eb12e6e09e94788eb330245bd8bab041a28ac4af8bd90b4a14dc1b0836f180e305c5648c0d24fa1d7c3ac885f890e138c33b90648eb314dc4af8bd917562dec1068a2b06c2301c1b78c171592303493e84b10ebe1a940b7824f006a06346078c05056a0d341288b530246032c3a187410f3a0cf41ca8c0b10be1d645e2485f981e30145bd8b5302462e6c02b80990e56217c29681608eb314e429e8225267a091a0c6cc0f180a2dec15a8a2b069a257c5ec81c319e22eac01a820d18120d841b78c07182e05bc0c686a50eb21d740b68745067a430c1ca8b9b1816347c5a983011a3309e45f74cf192be2f64515836d181128ae29e853b0b4e16a45158c15868e0eca515ca2b16f6257c5ec804b2ba23042515cc0f12be2f640598a2b16a60114aeb4a2b816614ec29e8349180e303c4af8bd91a322fbc6788c091456013cad089089457303c60282b501662eac1068a2b2b42003460a4d4b8a6e14f4ab34d19981e09e46024c0f92be2f6429d853d1812303c609c361068d303e604895f17b2303c16885a7226a257c5ec8c0f180e33c42d385a9076630241688c13059e2dec2d290a9181a13942608af11a320e5457c8403181534662d290a909ca0eec5204cf192be) (q (ReplayFast.packedGroup 6 0x2e4c15f847e972734fc1538d528f3700440bc879a96f7007c00880da96f30774021c04303452dc630b92dc96df0c54094811d1a192db61b7938896d71a1c36692a08a87150c2e44b659276214a5b1d36703552d465b18b5116a610c45ab4b5196a22d8e736911506a20d4c6ec94a31d092d862d7932896bf208c34d4b579c3e0d646ec4b539d0a0d6c70f4b5196a252bc834801112f52d4602794990bba09aa4bec97d2bf60e5c7234b4f870e02525a5c23f010a07b258ec1bb2b252bae1a086b095c73dbc13d8ee4959b0d7436a4acb830a406c8864ac78a8a167c10743b58de20ed251cc29b1da63ce41528d72946f4d74837493ba1d624ec0be8aca903b17f440e895e94671a3c3498e64945f15ac9724a2b8ce2139250cd35b212e539a4bdc36928d1257e2fe8039085925564aa8121025231fa4aacc99023e36a244cce611942048c69847afa0a6104490d47a784ee2de23cec2d120c91d862ec93b48eb719dc4d047598c1a18e23a2c1ad26761a3239fc26d25c62a9a363c6c721b91bbe9a581a68ddb1bb4377909d267d1cce4c59499125d1a8e69b863e8a73003491f44638316060c50243cb801e48421c0c92f03be37920c3c18714b10dfe305860921b10cf67ca83991e890ac60088090849f44b40f742398c5a118a115c1b9046e08aa0d4d117048d03c629084a72462475a062c60b2c05015e2439200800f03c4003818d0ad215ac02b80c504f20ad40d4823907960b2c31a93bb16e22d2c10686fd067a2dba11cc0c5070209d413c8b4f01e22faca4d869317c906a615a80c504f209d418a80b30b4a14dc0d48ba707022d3c5f48d5509ca2f8c26082df2b8106a607881a9188a1a4462140c5856a015c0628bfd01e21a445ff40c5818a015c5d48007031a14dc165906517ee300c37e93b31801031602b853717ae0ac413d8bfb16a235545fb80c50972526c5fc40c5869a2f5c5d480350c0a097c3c587c710be10b202bc057018a03c4003818d069a0ad411c85d90c52083412780350b4e15ac17a872117ce15b417b85a905ea08c429d853d1742312c86185390e864e74830804704be1814629424f97ce09ec5b5423980ae0ad42d480b3018a03c4003818d062a169c2b5856d05ee0bd4390823104e6018c1bf8239041a14e211cc53b0a7a0a2c12782388a7328e41f28a1886ff2f8413d8b5e849f095429d8539051e25ec16f4057800e06341bf80c504aa015c351836f0c2e57bc1278b5a8d470f2c6d1424f8a7214f4022936280af0f2c2d38705041a0ad401a80b306d20dbc6158c41049e05bc17b8467173e30f404c80572186107c81c44678b4a14dc93e875f090a138a1e5c2550a7614e432986130bed0dfe0628007031a14dc3148c4106de318415a820d1b460b2c8328a370a8a314a19ec53720ca28dc2a28b60818b03143148bb8818b0d34003818d018a09542d3853b0a722ec45dc836f0c1a17dc3298704818b095429d85390a6e1d645d382b104f62ee45a582f70c5235545c98bb501320464302825f0f1641f4062833d0ca64632078c007031a0dfc0788ba704ea0be45d440f1800e063417f80f0870309d45f340f1800e063415a820d01e20e041bf8759000e06341a680990232430c3a1906107960be45eb8acd17f90f2e12a8cff07961cfc3178bfa87970d343b082f917ad0e0617c8b9881e30dfc003818d04aa196413a8be70b4e33fc078870486ff001c0c682fd08ce0d84003818d04aa19641c0834d05fe0be415a837f17ea2ea45f88b9907fe00d410683950f3a430a1bfcc4b17720f2c1bf8b9c87970ffc1068035056a430c3a2844b07960e546194467800e063412a865918820e0629d85390c4618342fb433d977613045da40f18a7614e48fa400781e2095c1c0827f062a02cc00382d705b60d8467f8c40800f0a7c0788467067a001c1c0834d0a6e1a8c5ef8b63041a0da461d8a37060e1ccc5cf927d0ebe046429689548d470a7c04d834d0a7614f41b083252b8a2d8c3a08be120ea0c1c1a58b970726447219ec33d174d119e0788381053e0d3401b846717620d945df860304be1e1483a875a88cf00dc12b829f01360d34351836508ce33fc19295c50e86418476f825f0c0631a2233c365053e00dc12c834d0ec21e2c83e829f013609fc18a80b318ca2f44ae28411064e119a3b0c25f0c063182351c09b069a2d8c1068c3b060e2e7c08c8acd0d46310a3adc0f1053e026c29d853d0e960a023acc037006a2e9a38bc5370ad215843ac400781e2095c1c080070e2e33fc5dc4759aade53dc023849e8e2f2edc34a8bba800f083414f80b304fe0c5438b82db0b4a138c51980f1069a14dc3ac836106d249f43ad8c5718ba001c628475b89722baa3acc09b0a6e1d6425c84bb17d2315462f8d5504f62db23acc53718ae31645f28acd0982048c6288d5516c91c5e0788381069a2d8c351c25719fe312c3518be704ea0c0c5fd46a386c23102078c38101e20a7c13f831501662ebc10686a30e2e1d6416b82510eb51d6644c875a8e2f30c405985a5186a0b6c27193b68d4703c41a68baf07022d8c616820d053e026c05987592b8a1d0c3a090750d4630d456387168d4741c45d787610f4e14b425884d7185e1a8c61c860f209a30ca3d3c27f062a30cc67f825105ae52523b0c85d0eb733fc619475982321c5e1838b9c8703) (ReplayFast.packedGroup 6 0x1ca452789db14c224cc50b8a6a82631ca42348869149e0fac537805d09e22054136851b144e270403a83250db653b409846db902a09b423489c10e5221a452790e90d66289c0d886db14c121a62348c3708d22a2a40ac72908d20914988927122122984535857710d2293c1f590e914de1acc40a486980ba13c44998c3688d311a4b158a7d10d2274a4bcc0bb0b6e1294793897890d3017427884690e520e4c507886904da0c9428d80bb0dd61c0c33089a529da284c79389e094fb11a453e84690e520174278826d01761bac38186610e021acc1f585b70a362694a768b0d156a2ac42528681064a482c26449a58e5209b4375870300ba269404a8c7d01c20b4c1928cd2961b06c49694a7d8e5221a2419c689106521a612288688e7f1d4c099446988d21cfa50bc23d07da0444a1144698e5208f44ed805d09e211a413680bb1a7658a45a0473f981e1cfc4fd8a9703621ca402e84f1142e2c8c9388a7d04d9285e39487e904da09149889109163215dc7549563126e2c9a39fc73f07de2c3450b473f988a314c394805d168e3144a76873f1876512c553473fa8961cfa5a3c3ef04da1ca45a394ed0782072c192863f2905314e02e84f1188a09b42db8c5507de314a62ac50f0e9f12943a74c53aaaa2ad2628d44b15613116122872922e530ee278826d017601dc69d96291951303e0fd81fd152d29f6a4e8a96941743ac8c249b38b5616b41d747278b561c0202ec72700ba3114b1586eb0e5228e4b118a270e0658cc13684db181e29f2393c05d237e3114108938b0dd61ca451c96230e0658cc13685090a42136c0e58d3b017226ca098ca6b0d0204c202ecc450e52401c122823d04861c9c39f83fd04861ca4b19805d0dd61c0c3309007048a09b461d8a0f1416487c28e882324ed30ee1228c3a988b4e2c39389fb188a46fc58c85830e5228e4b11826d0a12148403b8b231d523f94ab187cf0fc62c9a622c72713f6293c122823d04da2a5c0fd81b10e52401c58c80770a3a0fbc59392f11646148404a8cfa987752741364c39a90209b260cd4f90db1303e05c8d3a93df4e843f14727a7161c9c4f783c103951cfe39f8c388e4f270439391bf14c24f648818a6f10760fc48279275144d243e340890e8e4f2704122823d04da2a2c5378727200e4b8c53049efa71627ba4b8c68112e12d064d28ca893df30644f78a170b061b6442285d3187646fc6078b41180e2d1a61dc245230a09b2582c93b0ef927be4f78b05237e18fc3948ea8960b091411e8b0d160a10448038b4f134a18fc6804b0da56e274a582d44b265a0f845b24a8b9382512c51349b39382289c53089b314d527be4f78729034e0e4c33b87070e06573437390ef1bd927be58689ef0fce0f8442988570ffe1e049de8a8b047a46fc8818b04987308f44e94c3787de29ba61ac5ab09c130ce5508fed15f930c6045863a985f048c72d4c198cee4e4a5a2c0d928b52d0e28381ac967f0364aa44b33878a2a2a337c66f051e0b6a58fc0cf23892ab62b8921494cf136416f49e3878e46c44f14a0f942e0fac4fd45978de230b2278cc2f155a306459987291862283c0d88b1f168a16ec278826d24e2091488b8b430b922cfc3408511089e15dc3f187fb0b32165a278cc2f155a30c450784f128f62cfa278cc31141e30bc5568c1916661ca40d88b1f168a162ca7685c514ce2d0c28481fb09e24b3a617cb1f168a30cc617826c98672c7c5a28c31141e4b8c59f858b2c42239c5994c31963e2d149c58b3318322ab411b83db186209b41938c33283a2cfc2bf9042986709b44e28b4298632c7c5a2938b166630645568c2fa82657645a18b3f18234d4c3f14b1f8e462c7c50791c327162ab460c8b32963f30441f883eb155a2c7cb04948498231b943918b3318322ab46088c2d840a0fdc91e8a2f2011306660c826d07b20ff4b218a0f14ce54749874c1987b206d453392bf209e1ecca854c17864e4542608cb1f0776299a607c5210b8e158c81b91bf1682129c6079413156a28e42284c0f838609b403b851d19423a6c9218d55241d301e288903f180d303660682bd05823522606cd9905763c0a605c0af0749302685288110d9d165e2cb92528e230f8c3884c078b02450a602c24527f5300e2c68237037207ba600c0250026077c0d14b6784aa095c5b34bffa812136490d4463809657420c3c463030e26e25fecde306ba3b525f1c58903c2581a31ec63d05462f8a5fdc6a70d9d2fde1398bf5801a005c0714bf1854632f25f7c2a3055e0d646f846358ac6159431a4be78dd60eca5d1cbe717463cfa5f3c29d056a359a5f1c63d053a3b3a5efcbdf05460abc7224bdf9c360a7470c4bdda8ca3e8c14e8ed697b3108c21284ff03592f5e5eb8bd9053a0adc7614bd99da60aac75b4bd7855e0af4a1e4bd597aa35a415b8d8297ab0b0415a8f7090130cfc4044bc58146268c5e1c65b0e052f060518296977b02a40b14bbb8dd60d0435f95f30d612ee60519002976f52ac4fa4bb5976a3cbc1578eba976b0a8c14e8ec897671b9c35e8700975707ec0d890c52c492ea601093c6974f3cf415a829d1ac92e8e1548d789743007c00880e2973f14dc2d84b9d802600940d54b99821608b251bc589146d0afeb2f8e5285370a6c15f4b93822206b251cc72926191d1627b874488ff05e410542bf9472)))) (q (q (ReplayFast.packedGroup 6 0x30e41dd83c51037271457942a7854e206a4bbc50f2cf1019622b8064902f205c837418f87ca25da01ec03d031d3b565ec93489da7176497c4ad18ada2b42575c50f1e4d04c61c381308a871c8c2a1495f8982257a379c6f315d528e61228a388a9316d42a44a5980ba296268fc5891a3d3b0e0269666929f551491048838a5e220a086c421021913be28684ee831f18040c747ed8fda3f0c08e894e9d7f161416f82d90146546a097c0ef025d3ade7f0951a9d5f1614b1e877d1fe53a462c181fb293e0f7435992a5217d3a3e10484ab20bd321e08c8c869d0b3f842704e5386ca0eaa723c37f296d28d68a78a349c231b14adc4e0787f21bb256fcadf0f19378e391921b0d8a56dc26b935a9bbf1bac29b86c52a7e09949ad4cf1a3ee33c266bc50d094a4c7c95a84c2909707dc38840af815e0ec235ac6810d6a419a321c52f0a6e129c8a094d7040e2c7c321905a8a9f441c391854f048d093e362935b2aae068439195b703524b22119c2330372335c4258589033e3e6c127836523d9093e0dc823319ae093a6b3c423084a2d0a376c6ed267135967f8953e9a7f4ab482d91409a6f0904a6a430b85160c2a68fc19d2a0126561dd89949a33146c9344cfb8a3a43f2556c521094e0fcc0888aad0a0133c610283f315564a12665c0530935323e28081ac98ff159c114483391d231fc36186bf106531fe47486770a3e1b0c0784c69837209042c68c69173a3f9a631d4312c3e081407c93cd18c531ae0d6933c98c709040dc8cd7282606b46314c698b1a06e407f838927fa08a2633c5b92529318e89680290336300a5c5c6c3171531861dd894498bf0eec4fb4c5d87762c6a62dc51b1d793166316902e98730eec61c4c55877627f2629c623061931460dd807f03e930ee1e28a8c98730f1457a4c3784c20df2619c1c7024a5892616c4e709c610d49154c0f8a3615e403c84291d7a46a423b4b5f8a2a1a04ad18b5e969714848f847bb8f76499a5a3c2dd09ca138c295875e968304442814b33841a04ca593c20507e64042591c52f2a312c6655791ad15512c362dd92c1036a411a553caa72b712b6e2bc952c956b19d49b04ab1a9a2585a185d53506151f36227850b0f9927ee39189fa954f1b0ca688a0f0e052a5e359854a951714848eb49fb93f60bcc4f34a7d8b6a44346658548942f0fe4437932b035a2e62437c3f910de04442b9822e94271b943904a0fa21619b489249fb87ee40224f3d23d07ee15cc90a49798a1e25e24f1c4cf0b61278616c846305b5274e00c81b72571270616c94c505b525c634581ad213924961e2896692470eec1e289809243418c39b48d982b2139a46bc3bb078a279a2a7c52f0b8915061dd89c889e715848a043e98a820fa402e854f22ce13cc191892104da235c55a83db138a410ca858ab10afe1ecc3dc8aa720561d4c387867b11b124868b38869156a0f6c821857f23322a9a46cc51f201e508427848d79666235c46c881490d309049ed481587ea1c8c80494d121d11ade28a86812a8d153e1f485410a9e09b4193805d09e60eec54b8237238e2c9c1ed89c508022c8c3db87ff2206507458c454f80ba13cc7b284f107762a5c2a7941306462c9c59184a50a1a1ada279d64310d10fa62a0858d00ba0fa459d84f3154208dc8b385c7162a14240fe87e710a621543ff87cf0fca20a440a826d124213c42db874f22062cdca0e8b2c924346fc2908b2d12e22cda40acf65102a13c2402c3250d0257248d944f380ba0fa459d8925124215040fd964304da4adc58a84f309e216dc28d80bb243e48ec0da83e510761f54411867d0cfe0eb44ec859d0dbe164c26286650d2200f440294f50f8215fc21744f383f616ec8c1923b036a0f943c1867b0d02216459b963b0a42147c07391f1165a11342bf92aa87d3150402e858d27b608dc120826d15421c8c2e286e5124e248c0da84f3162a30cc1f489c109e21fa42ea8b370e061a2c3369208938314ac9c68b2d04362cda279c3f503f6402433d868b166e1fa407792cf09e21dfc80387e509e62cb20d4c1a913b515062a089c12372274c1dd89e313f527062a089c1078e278237fc2050dd60fcc5558a790e4630b456786710dfd2786a9489e122da2ad24f0c05d0e46554c1fa9009048e19ec3459117156213b455349c18a8227044f083bb164e0f6c8bd91e7064e214c136931f28262c8a4f0d425047630e24e0cc0f2a820eec54b43e98d8656e21e3c55323620f1c1f449a591221b6a499d12b15b521a6b22826c8ff31da43a98ebc8a8301745028869162a30e40d985830ff2150459d94e315425764a098b2d126e2cda2a0c5830e46445c59695632206145c6338c6310763f442a08529089e2cda3fcc4f10ff22cec4998aa12bb2504c5968c11166d24ce59d923b0cf61a04ac88b368ff314bc39187f890d301745028c39126621a455095d90476504c40a8b2d166e2cec27687230cf6150a499c4f1126609b49718b2d200e1c8c9ec8b3a926713c44348aa12bb208eca098b2d261a2cdc3918c11167521a6a25927516761df439187ff222e440c5964815a826576459b893316591fe666085650b8913b62dc85112206113c41d87f90fc213b236dc3c7039511a60da92c107ca27643be835121d90fae9af82d88263066c5a5405da71611a409883f114de08f402e84f12c56) (q (ReplayFast.packedGroup 6 0x93e375824f0e460fd45b58cc10e3a1b2c34581ad0db64fbcaa28ff0849f1b6c14d916712de0f14546824f0af61bac0c783270f6a0f449929013076a29a428d859723c241cc8ac80410f760d9437f8e87296646823ddd4ef20091bfe8b3858d0d660d94a3181ed1552170c3b545978516467c3309005167a0b721dad0130b5a4c948b3828b2862236c46e86eb11d219dc41986b306ca3f745a38ab30daa0364421894f207a2c748af8aa885371bac0c783fd0f761c8c1fa8b6b2aa6330438e82470aca15ac3658a790dfe08144fd859713ce46c42e285b105fe2aac1da8ff90396133c59e829a8f771b6c12785b50dd646c44ea896f030a0c9c92d86b30f7606ccac783d114d2404c0fc8aca8f6b16d42bd86eb288a100435987b5200a563c3b887d70cc229a405d851b09922b1c263481b8a8a131a05ac57b01691b8625592868a9f170c24c424f87d2063e1fe818f15aa093c370854f2c86248a2a7c6e111160f14127818f15aa206c44881fd0a9e46644b38987046e16dc829941d0a121d3c4c4454f9116063c56a824f078a1b8440d8891280e214c3ff854f118a504c8818984918b063c56a86e111160f142a7823720a61424127881b1122501c42987ff03fa23142db874f22062c0a462d103160122464c08af1233234dc57792c315e5206e56a8f651302259ca03823710a646fc9a989848dc3222c89d811511160f14127818f15aa16141dd8a81046e414c4488af101761b84a0e881a8dc308dc0dc85850a6e1b84963951b1c8e34ca448c237064e14aca8a8aef15e615fc965488b849e063c56a83fd1116590c491964511170f14127818f15aa0eec433ca81238e2bd2432c72304291b8611b853320a5153e4b38a851eca34dc2a78a868a83161421081ad14f6436437e938c89df170c6bf43c78d021a7441187e120564892127c24f22760ff40c7824f2c862b541e383c5131a21944338a72878f5914127c3c7031e2b5412784ef0a820f145438967233234dc542854fa5862a222a0c4ef078e063c56a83c512ce21a454644ef849e063c56a83c709de30ec1e28a8707b62714a858a890f661edc3dc902b26a61d4c3878a8520a23fd2277c3c7031e2b541e288c5118e29ca127c18f15aa0f1c7b28925031e347c56a83c70dd614dc12784ef078a231446389c51a7e2a22127c6eb049d13be1e3818f15aa30ea250c6e12811093e3918eec837f4b8c58d418f89de555c0c7858302fa45a473c418f849e063c0df913b0a8106fe0df818f049e13bcaab81a10d8a2adc2c2854f2826576411d909b0bc212841e883bb0ab327dc4fc88e313e9153e0df818f049e161427786c521b2109caab817d0a9e54fc3308c5f18c20c9c28d9269104a1a7a2a7c42702fa1b7462f8c610a3649a44288cf8837f13bcaab86db0cee06fc29780d72b1106fe2c284ef0d8a43641fe81bf048e414c26b8509049e063c86d84272a7e1b742a081fb07ba0eb438685590aba214c3e783bb08da27d20dfc4ef0d8a436c0c7824f2aae06640d08ab714e20eec76f8aad110215fc19390432596042c1e889f90a4206fa0c7c4ef2aae068436290050b0a436444892c90a9e1844127842703322adc33086eb07b61b6c33688d7031e16dc66b888b03f648ec87d921f2b4a1a4c3ea950c911721f44e8933d051645d480785ad0d124bbc1d9418f9116273c91d818f267a0a2c195958a91af0f6c1fe8247283a235c2db8cd7129a59144e848d7939e59144a5424f89de0ff446b824f2372275246bc4ef1c2231542a7c4ef0873161436290d92aae068429b82050dd640142a7864f25922c9c21c489189de1b1447486da849f378c127454f840a377a277c891078a25244d284ef0a9e3a442c283db2c7a214c98f870f151219ec081900e8a9f26941fe8891129206a439183c51d5e2a32277c9a50b060ff4448894903521c8c1e2854f048e235c829941d064e14242778e9122ba2a22277ca8d161213bc58549a5878a0ff4448894903521c8c4f8913b138d25261e288912bb23bac1e3894918720eec47389809293153c44883c5078e57642c283fd0e460e2c4a489a501763614a1b951a934b0eec4c0494987762bc2448c949078a22442c289a50e1211cc78a49a5878a22441fe8f250b0a11cc5834949878a22441e3894907763bd4971910313021ffca0987e315e525261e383fd1e4a30e2448ceeb078a271ca8389ea8c871f94869454f956e161429b854f200e14ac8ad881f21b610cc8e783cb0a72531c35e86fd09be1f4401484a902e23c722a7c3fd0b0a25242a789ed156e22441e28f1511ae26941dd8e911502231437591e70c861f8c54449a58776269457a48d792ce3a444c6489193da0f144a186db1122235a4a4c3fd1e4a27b453889490a6e0f144c2898d0776479c4c087e3040a1bac8a0898892930ff44a48aad12a23c96391956307163eca556d10310761ffc81587e3280e2534556894493db2adc2c2853707fa04544f691bf200e14ac8ad881f21b610cc12391cf0796531c35e86fd09be1f4425491f71e3b17dc22c91db092d3c565428e91160d3bd61dd8aee9dd70f1c46b4edf877627d24f6c1150b0a0ff41c58eeb048e153ca8a89ed1dbe1b6c82988e90d6606cc89c817d041a502426c8d2a93db0f144e389ed09fa27c2776d3290db53bae1e388d707760f149718aee9dbf) (ReplayFast.packedGroup 6 0xf9ca2a4f95864a47fa619c1850ef61df43b890eb186526362ef898c92cf0efc4b34f2f86d60d9458e49759e5e117c4ba4f279e4e260a401c17f10053e461df89829ee31acc92d4f6784ae464a1f5c3eb05bd3d1631f858f29853cf6a9c8de09e732f745e2938e9e5f14dc8a04f2b89461382793d1b12af53c961c783789dc302dc48b914510d93a3e2c48ee0972702845c94a73804629ca4e3d48b00ad0d5e4e3908a854f17fc153403d86ae00f26dbc2371b6d289e02e8a26946f2b5451b494989ba25226dec0211d1d30b66de8c2c8f37007c3cd46b58a1a1ad2607c325181d274e29e89d292170ab4485481d898220725a8c34d16a1042e08881ad02153c7697f94872b793c562078e62839b160c0e64ef5945202dc5514eed816e29426fcd275155d321e6fc8f810a8a3e423c7c78f108d259628e80770ffe1f3c875924d12c91c7e1fc868b02221c7a472d22314a51fc69c589bc8b3f1fc42cf88e496ab01d403c89ba8fef2d240038b548a171294227850b0fee1f542614c7d990e31f2553c53f016e06145534eeb8b065532770c1dd2c0d3b7e63387d529d53b760ff8a46909f113c2bf85bd036a4d644274eb7a82a4e1a75ac76324053abe29784e693df14444f74e918b0a58f20e3c57d030a071a3aac75502651fe63fc8aa29d0f1b8c3f948b1922a02dc4584a27954202dc5134e79816e2872723c98f016e25626f1c96b016e254a510ca9b016e28824aec997016e2572363c58d033e1b1c4634ddf8fce27ca6e4c1fb151d36de2c692789b2b2afc9604d3998422d540928b7c9a5f1b8c1e34d158bb64d02617cc9d185e34aa688c3e113e534262bf8ac29a0f01e46514b99a6562e62425c84b24b133e634089be99af26c495b89b6999311745a54cc18a2a47ba647c5152bb931b607f815e98d335ac0928cc898c704840938c6c98c304946844c5f87d2296262ec11b1905315662a8d11024a372262ac11f022e365261dcc3b1aba047c6834c3b822e04946db498589b6261261cc19920f12e4e5bd820a96d741b43588ff09687011413541bd837a578a592c423084a323a58dc01106852c2e1d2831081c33b747fc80e0941f19cc5074b09892654aa581c00d002e036a580c57325892bd60a4932695e7028c164833a95e31b949944aef80c2405a563c04528d12ace14c80da956350bc8964aada4961c0a555d0a90d8a49f2553c18713d12a263148758931b17c4212897113192a1e894834495031594aea4a73802a2ae406e4a6980b658341af494b8982252a0f3c1e703ae15d2517c60d213d27ee8fb823093db18ac2ba49eb8752032e357834a818f012c02984e48003031c00080ca93cf044c4d290aa938f49f4242921a934b019c089449180c601040a68490932b1194299498d88462d0a4c3c465088d0a9615289869313026c15680c8930f00dc865498582a60b4c07040c38bfa030a4c0c48521151246b2e8091092252fa4a7c61305a24ee24a6c039024e12e496880ca929700e47ce842c9293184492b49258e8241d4405472f8af21cba491d55d14b5243e48783d307b62942198c2990661243e52383e114b524364a3807913fd24168da8a4707c6296a46ec8dd166a0f5459048dd87ba0f8c58848db9a2a34bc2a28d3891af4d6c26b90529137226ca4348d1894a1a0446848c58b1a2312468c5bb0ffa2326428870a918f50242c28ee0918b06e48914891836254f2445c299200a1c1432d8bd69103068cada8fb490ff0a6480287050cb61a0a43ec041240e036a433c2791d6920e6a05906f009e07b2291c523094e54dc8a048338a3a2bda40ac1fd0dc102fe05b80b9017e26623fcca9f18222a6a3f9c3e52b491eee29b8eb68f6b02cc21388388e9f53a43f1471d80ea01ec4cb46ff8b6e1b86286874e8db713bc69546cb8d0213b22cbc171269513e63f3963d10a511b627c8574878f15fc28e890f0fc6113c1e387cf023a11d21f6c3ed047a106a1e2c3e115d90eee02684de849f2dac375828b1fe2093a1dac3652a4a4eba127cab1200906fe00786e0831f16d42db84f0816f46e405b818f07d215ec1ed91a4835314441e340b7831e02dc1f4857b035216348cc8f650482171c9ed85090a5229a40df8aa9156610a4227846d207a210c36c41bf84824f6c8cc83c5037e2c1c1278c5c837f063c7b283e904824f6c5348ab90b1a171c0df824f077614a4284890d164a5794227958d1805093e3758c62837f0ff463441a9877606a40df818f07d20f14465887f1392271c43e8814837f06a44ea818f016a0fa20d4c3bb016e08eca1280b70476504caec818f07d206a44fe8b1b164a49ac2888b210a5e52d20d4c553016f0eec05b86e5049e1c8c0d491c32ce60f1443388c9154e1b6a0d4c3bb0352063c1f488cb128906a61dd872307fa06fc4e481a925c62a420dfc18f07d21b9439183f92176234438e86cd0d961b6c77695b90e0628bc3598ff103f22204b168904816f093c4ca80b7049e0eec0df429bab662e4ca8b41bf831e0fa42bd858d153208dc2e38509037e2c6c8df8a690db2210c42387530f7a3fd4a8580e707a256ca0dfd1031086211c3a987bd2a160f44ad980e7289102de12789950db6093c1dd818f07d227f419381850fe61acc0df829b14d2146c03a87f9016d0a6e33b958f0b5614ac26f8427036629f20dfc1bf13f9))) (q (ReplayFast.packedGroup 6 0x1b4a437c51d225d1c7e9a3886f0b861c7a149c29319e1269e18a89a694230a7415b8f5e941b11f424585749417282c78482ab1d8d282e15182bd1ebd28261c08e2a887f02dc532437f8d820dfc21f861a93fb321445e49f992521a0448d49f791e602dc44e49f595ee2bfc6088afa939346644e449f1a9a63bd24eaccb914ba27463478f031e5209dc67e49cf9e5a3c1c13b8d00939b0f241de83c3148d272637e8677088e598a4d6c0cf210926ae7c18f8b0d1e3e324d3ceb30d261a547e9498d931a04640908d7e931b370c0938d0a92df25bc15e82bb1a6925be69082c11c4d25a614e8d170a8a356a4b3c2b5055237c42a28f3292b34174051820b0cb62e7a15fcabd053a0afa4a9c953055e0af473249539c360adc713494b95c6338249dc2c11f25206e1548f308fe3349c1578d2086ab56f41aa8bd6852359449c2426f85ce0b946b342459e0e0aec6cf40f181e209bc122872927e90826104829117cd12d681187712c4a12d42a447cf820631aa285c50b261d1ebe2fa898c8f4b1e942ac83e08f4b19dca2e83e08e5b06d498246ff8bfa252a2bbcfe321fd1566010801301ba16421f0d06d269d0ca62e8875906f9086e2c490a926ba51a4b31418b8b6a458c0c5901c81e30ca41378729082e0f443d2823d271615641f780f10436160c7ba83e10aee282c39492e31522401ca768a93152a4c1cad1811d1d6915de4a989690aee259a1f0c7a5036608f4394826f12de28a454c81fd077e2a3449d877307c22abc33b90070e0e1cb4554421b936227544e487e710a61ffc10d910313990eb687c9128843707f480394ed139e1bfc4e840f1a7160fbc194855904de1ca420b83d101e2160c10d83ad25be4adc67b87ff12762b3451d43ad8422294493a8b051fad086e0da92bf263a1df4748805c81e31fc439481b5042203c466b92b7243e07ec3ea83ad0dba4ca438189f70cc21eba078c729036a27f44e18fed24ea27c43be87cf01e228444ec87e902fa2854aab94ed00ba20ac50640f19fda27c433b90070e0e283436286c3043603c450a47f1928a4adc4a845598e5215623d7c0bb0a36164a3d2c26f06521ca420e47699b8231f408e81231a2515de37185768e5f060c2c18ed68e1b24bc864898a8daf0df40ba83768aef2d94386455984de3e72285c1b10efa43ac0e344cb8a3a3e521f8c6d5254e47921f6c6f120b60ec2197c07b19d509be1378c0500ba0fc47d684cb070e0914602832f0e523c5451c91092c460fbc320927129520f44247850b030a4c749ec82450e52190451c832f07da2c62285c57b03fa16d428594ad141a1b84504450baafe2842265cfad070e0fc41378c0500ba14d4122857b0e5228e488496230c8249c4a548509091e132c1f781b30a1601ec90e93d914d9142e9ec8a6289971fc48d189ba87e309bc602805d065e32ec7d6838709960e1c1228c05065e32ec3948f1514724424b11864124e20f4424783f10a16061498e855906e237722acc729048a0cbc78a83d10c8228e438086dd07da15ec5618b188a1715644fe43f18af616d41c3853507e256e49c983710cc237740c289c913ee2edc4fa89f90b7a06d428544cb980a017412289b703661ca451c864124e2292c524872f14990f7e58d84ca870b08348c5426f9f5a09bc1c2948107bd0f868a28acb15cd0f7e1ef86e307c21ca41928ac30aee17242068e6a87bf1ca41c38cbb064a0f7c4e4823d2c42588c4ed848f169e567c4fa43df87ca0ca4735438599763eb41c3895904de0e1439483df28963f0c7e843df99763eb41c3895904de0e142c183ef0e523dec7e18968870b251437183e10fce2b0c42b85770f0258849608fd084df32ec7d6872912b20fbc4d3826f070a01d41ef823d13b62d3c65443df80ea480c3b1904f0e7a211c3b48753064a3fac35987070cee316c6fc438580ea0c9490187690e7a1d4c4238feb0d661c1c33b8c5b164109be65d8fad12b2269c1f78729070e09bc4ea823d2c42588c4ed848f169e341c506426f870e32ec4fe8729036a0f7c95f877d06521e941c2826f0dae01742c287af2aae218c1b681a1272a299c4e391e910191b5e95f877d0ffe1dec3eb857b0dae1acc38386610cee284428d80bb103627624d3c3ef0e520e1c4a881b30b063dec4b7823d2c42588c9fd89db0a12123c02e8b4f134e01ec5189671135a14844d54f7ba7a24c6c98e8ae782fa555c02e48678c52219a4acc7291f5a0e1c65d83ef15ce25647bd8fbf1f9a3f0e19483ec9ef726dc1f086e3158615dcb108f7a92b325649ec893c95cf3eb41f78729070e32ec4b18a5113863f0c03a8ae7145208f4b10962313b6123c5a7832919993f5e5228fed1451282e50587e69fa34f6449f4f7b9ef628a44a98fbf13613dee95b8ae792c6270c0da8ae69cd739ac7bd4fcd936e2564a4e8a1c9f870c944b14fbf8fce160c505ca0b10a53ed62d684e105aa137a78ac729048a106a570d0bd15c1380678a8e2499773eb43948cbb21d1334e1b6957299770d94afc48679976334c70088669f5b4e2c1c64ed7a31640048fe4b19955201ec58c4cbb99a632d413a8cba99a7334c7008ed694cf135c533484f81de213a7d1c6ad28fd3c56731827b19453aa67548411081a3e3a754cf151d512586aa28960931b06b4081898c8e8f0b7c16d82630e8d0ac600c82b09f3b) (q (ReplayFast.packedGroup 6 0x72a3d7c34d131624bc0ba81a30e771cec4c547a5953a02dc511473b83a22d4a31bc0150aea58d411090208beb307c8e48bac844f4cbc45b82271fdd17ce16790648be322e479045ef81e217840e545e79d8a0aec6b145df8bbe353c1608f088bbf0af42ef45e19c5a0a8c72b45df857636822eaceff0576364a2c8c2f702b915065f285b088173cdc15a8d5e8807597c74e431b816e228a06ec25504ae150200ec013004a03740d1825104ae00742ea89f681bb03743918591016e0374372801d13ee100c11b88950bbe094412b838110d2217418d840a8bbf095412b81f903fe0ecc451440ba36e164218dc3150636102c0e5459181ba007447988a90b220efc47e459187ea551206fcb610395037600e80dd11e6095412b88a901be23341df88fd0a8308145f34403a6ce100a06fc01d01ba22a42a088f303f609442f485e1071218e4396834f1dc903762c8854101be007405b80dd13ee22542ef929910f1177e05b8895003a27dc18a825104ae53ec3598a0881bb00744fb801d04a20094009825701ba08dc0d185d5871637ea06ec0b70baa0c5412a8251002600842f084030a6e161482993670bbe22d4292951501ba286437e82dc8bbf02dc42e825504a2004c0108b5f0cc20b7406e83b7099e500445145d5803a08eca0988b50806544c53888ad11c622c2201c251004a004c12b81ab080637922c8c01d0b21150600e85410b2324a42acc0b71179150612a825707a20eac00e854111e623f41df88a88a83095412b83d1075602dc1eb88a281bf037c00e85f304aa09442f0825713ee0b642ac8de50dfa17543648407002600845ff85408ab3101c128825505b217bc01280130bc230045b18b9d298e414c26d86791392156206fc40704a2095416c825701be24bc37e86fb0b222e74a6385852bd2102c9ba459184a2095c6fd4541a436038c0a8855888170054128825505b217cc2f485e10dfa57a43d2440784aa09442c892ff03950b6616c8bd70395100e2f985e10d91037e4fb801d803a150412a8251080e102c20180de8bab17cc2f093670d91101e07881cb04aa09445eb8bdd04a2095c20385d4803b095412b83ab0a8203c40e5801d0792228a00ec01d0a81175637e892e8a832d9c47680f103960f0444e452391d2072a19cc01504aa0ce2212c4511505108e9b6906f00960a82210c4db02c90ef600a85890a6e095405187d11116038c35e86f70d8248146f383bd1812108414a85f7084644b499e955f0051108e2c48537032e081c7ef85508843028c2c4829712b2178c5fd89d2877b005412a85232b221a1414b42db88624154a4c426f85763b020d6d38b0b1a09049ed8f650b8e466429489f5016e291451f8a432586290206fc0f1292e072a013d12904d22674849401d81e20ef40e54015803a0054210802701be02dc4678a791202502455b819f11ed037e16d8015004e225c53c88a711562b5455d40278422005406f826f004e2adc00a8d370359009e21280150dca2e7c0fc82db004e4f6a16dcab7002909be06f88ab04de2a5421280150dca2e7c0fc91b684df1ebc06fc0df04de44ec455426f842207ec55c82db004e02dc00a81ad0bce177c2a08a73283a245c31b80bb1a65009e05b8015035a1084013824715aa598ca04854116f21acc0be94e51dc2244c477877281bf24ac05b88be8047136c148401d91f200560d68421002a009c01185e70bbe007413785210a4a18dc06f873b116622bc214842281bf17540d6826f0a422ae416d80df10e1175605b81ad04de149429085d5122624b406fc72901bd175605b85df0bce06b413785250c6e1484539842108464f9c07881cb0e5202e46cf44239d2a170c7e3426f957217545928bd905fe0bcc43d826f119e02dc44b426f84de2ae45928bd905e606b42128423229a17d405b85f1117d17d655c8bd90baa2c9417f82f310f6005401389270bea15ec0d2886090f7005401180f103961ca406d8ba290c32c9407388ab05b6091c43091fd03f606140d88c331bb517d655c8b2517b20bcc21085e70bbe4e2c44682db0c6e244c28e8f831f822aa49f381cb0cee29ea2f8c3fd016e0f7416d8a952c2a3ddc43d851d111a22ba2f6ca0b17ae104c4ef45d58baa03c40e581ad002a17b401380230bbe0074394823d2c56172c9e485210cf255aa2eac26f035a504c53c82db0baa22fc45594d9114d17562fa81ad28260b6c53c80b7124e24042f885d510c117d60d68015084a009c2fa886d8216402a2eac18503fa02dc4898adb122e29ec33b85d48be302dc0d6941305b6108400a80230b1a08dca8a941d01ba245c959891284df177c0d6872329da56e4359826f002a17c401385f50846008c00e873b115e518c4598971169509be1f780b7035a0054211886d122e29ec5578521206e1c8c33b826f254521b639180b7124e06b4a7684210bce177c31b91a3122509be43685ca81bf06b425880150bda008c2ef80f124e219e406f826e86570cac0e5486d82a204dc5924861910e02dc43d42db90c202dc436426fa126072c16e826f2b790a8615082db03952abe0d68421084a589a554c31f063a21b2508ca111e7e0aac7c94a9987f63adc72e4a9591560c9c4304a93859a472a548c4db0b890b7616e868303952a3693e947306f928e63448b4a946351043b19586942b487c48f883b06a6) (ReplayFast.packedGroup 6 0x3afc0e54b47968e072a480c90103952d7e61b81ca96a72e2c0e54b27964e072a47cc8f9039527864f081ca938327040e54b4fac36072a59fd32903952c9614c95768cdf19bc0e54b2185322ea258fc29917e92c6e59f81ca96330a645e2476185321d82582c29926f12b9e14c8b7086770a6419d4ae385322dea3cdc2990f351d6e3ad81ca8f870a643e149198532246256bc299290d242614c890892ff0a644bf425d85320972567c29924dd2b3614c93b895970a648a74abb85324c0255cd28303952adeb1981ca956b0a6487a4ab185324b7232dc2990cb52abe14c92f4955356740e54a958532514253dd325039529e614c9494917322e40e54a7385324222520d3df0395288e14c93ba94330a649e24a0fa73a072a504c29926d927ee14c92f684d30a64134478785321e1a4fbc29920b9279680981ca90c321840e5466d8cda072a16ac2d503950b4616881ca84c309840e542c98592072a167c2cf03950b4e16981ca859b0b340e540d981b2072a165c2cb03950b0e16181ca858f0b1c0e542c5858a072a147c28f03950a3614681ca81a303440e542678532099a4b4c2992125038e14c80e2852f0a6414b42df85be072a33ac675039519ce33981ca84c7098c0e542d785ae072a066c0cd0395034e06981ca92cf563c0e546778cee072a25ac4b510a1236e0fd914487c30f840e54893a72a1b049ad40d781ae072a3a3c7470395105e8748365082d1e8e8d881ca87071e8c1ed838281b72c0c06d88af01460ec2101c203005122360c6829d05462f6a445c88b01460b622aac14b039d104e5bd852d1741103e15a82b71b31009e07881cb081e009c30b90910aaa1bf42098bd48daf349c15b8d348827009c2aa86fd01e2185c848840f0396104c69582c11d010e7e1cf82b5053a31c22aac55501e2009c30b9091081e072c6c282a91e99155607880270c2e424c007840f0aaa4fbc2088fb28aab521c5e1439f873e31ca208c63f200e42221cfc2a91979009e20780f120ca072c20886d70c2619748498269001e013c2aa80270e52105c02e8969073e521a013c41113ca103c07886d70c2622343738026911b1b5c30980f113ca072c832865d2126013c00794870aaa01744fd84130e01205e446829d056e3d6a1f3c3e71f951b5e3948706882303c40e5931926da4e0c20888932c9a104c150441181e21b5a207c0f120ca24245b6840f26da4e0c4fb440f81e22db440b840f2126184c802440f81e224248328b6d0aaa205c02e83610396012c4fb896721d2103c208885b11b612c415a8e691cbe59046ea4967902e03c45b6896721d1205e078890920ca2db42aa81cb102e003c02589f7290e01744b4840d13f7236c1548e4d1ba6151472a496992d22e9a4b3c0f1121241945b685550396103c2088ba700ba259c46d49f78aaa03c40e58707081e10444fb481781e224248328b6d0aaa072c84988170bb6184c2078411057e2f044fbc05d11b60ad464382c115ad19e6803867892d3259c4b48ad6852719642fb4015802a0a4a4fac01529910f8600a83e08e8f00543a349d3802a51824bac01512e9272600a9604933b00549134107802a041a4b0c01512c125c600a8b9892b300545b540e1802a0382498c0152c6924b600a89fa876b00541da424f802a093a495c0151c0d249e00a8dbc922f00546b24233802a08ca489c0151a7d240600a8ab491f3005450748f7802a2c7a479c01525091bb600a86ec91db00549d748e9802a47da471c0151bcd236600a8ace919f0054af348bf802a56fa45ec01529a122e600a94348e37005438d48b7802a4f7245ac015246d22ce00a8930915f005482d422d802a08b2455c01520d9229e00a912c913b00548a34897802a449244ac01521bd1bd600a86f490f700548164871802a3fe2430c0151fe117de00a85f680530054014410d865a043241cc2c11dcd175615e8ce3083709dc78f44159a860af46c143ed8ac215b40fa43e7858236421dec01507d90e1e2ea82bd0582351a11fc4e502a6137a11ac14b11b104c63059330821b08fc07884150c7e022c0868131211214b40b3410d81e20f9c0868387082a43d40e595bd0146421c14b8235047e218420d83ef077a2b84445441587ce04341c380f1082a4e2444986d7a6da401220ac0f103961b5c20a870d8e1a0abc15e8f8a8e1b3c0c15b8ed08daf03c49bd81ca882b00541f3810d070e007411f80f11346028c20a807f010a44b482d853d10f60ea43cd441581e2203417b816509b61d845fb43e781e2072c086838708464bfc16c937f026342dc844863f08b2137426d93ea821b08fc07881cb082a043441c81312126176c309860d07ce1b5c386886110e222367c582ab1e6d21c615b8fae90c303c45dc470d81e221c415046d7920603c40e5814d17a918ee7c582c11ae1108615582b71e690f9e08680f1047e20e409890930bb209cc2c68c50821b08fc20a80f103960f9c16c95bd0146400c2ed85e30146095417a88d30c7630c4898810d03da21843c343e7847e105420e86fd07ce108438681ac884308fc20a83e7083a1bf437c80f1039604c436b83771ece44a43e795090bca4c2485e87c311a64bfc9d28420910f03c49c781ca90f700540f08ab090e32ef4801486984e6234a430c5710ace473239dc34d13161ebc028873b0ace43640d3428b8516)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14dc29e8349030e26d457e83cf030a0e645d74187816e14dc0c38bb09ad30c8c52c4bcd8b4e2e962e187028dff11945ba8bd3179a2e9404d820d0dfd03ceaf880f29ab32ad424e4d4d831a350e154829d16f933e629585a50ad2158426f84e10932125c51182d499e314dcaca49b587fa27a2434c9b5055233c2205c2a908150cb6078832d19f221a240dcd591035286e50d8d5e9a2f35646b54bed97da16c25bbcb7d055e2dda67cc65301e257fc303885b065a1ca41224b1f963e0aec15a8ec8963f35a41578d4293870aec76748698e52009c9b445e78bce0aa41518d4c865b197419645ef99f2270a196c0f10ec2345cb248b1f0bde194c19695ff0c0e21a22f7c72901e22f7439480f12c92053c2f74d179b7a345c32e80f1080a4f545ef4dbd9a2e03c478a96489b73063414e8c209b1706341518bec9b073ddc15a8d869ab30ad414e8d589aff067c5164d138c9e344caff4d7987421db2116d32b020e08b26b8cef10576362a6b3c46b1b19359622f810f0a01226e172932f1135358e72782a31c45356e71282bb1a65355e577808c9a93196c2d84c618ada15a429e8c609a7f46fcb244d219b260aa47ab4d17865a59240784d138df21db2686cab30df23f82685c4d70ec1341e309804f12d134166828d5f05823d6a682c2ab055236625eccf4705520a8c6c0865d1dc909be13782a917b133c675d82bb1aad32ee3078ace97b30a8c6a44b1997b203c251ec2b30b89286e14e8d70936b355c1518d4292af0ff451e4933926618fa49dc05d15f924ce320858b22120cc2137c26f1abd082610482d89073028c0e745d5927635e220ac4150baa20e23bcc0f127de2c6416f44ed9d5a0af471643fd816e32ec50d84ed12ae0ff4193877928860f3a3bcc0b709da255c1938cd707ea02dc65d8a1b19ae1b941ec81b52b3246dc3d981f9126513b666b80b70ef21c8c0d69117136a28fc33d868b09da290a677c44d0a091de605b8cbb14360f641fe8cf1079e06d43bc8cee99e3335c1fa87232011335e05b8a45197644ec50d4cbb816e335c521941312ae0c9c65d89b522f61c7c5224cd7816e335c4ab89c5148a1b9400e87232b721c0c675c60f1255335e67580b71976335c4da4ceb847602dc33d86810a86291266bd5d909da28fa65dc0b707fa459c1e783d3238e29143718cbb148608dc2c685c70a4a342451f4cbb816e32ec0d6895699770ff48b383cf016e471c52287e710aa20a435b4599836a166245ac5db1169005612a80148e670d34399484f8a26213a659d5d705ad0dfe338837e821b0434b214cab803a22aa64ac1372049321e01f951e980b094c602429384aa0a4a55dcabb01e10b5e97f82d699033d9c00e4c7da8a60072638c2570d5617da4acc5b71dbd1fee33989588f3714f43cd459b91561c0a2ccc7fb0b3616643f947fb8b761fec96f42dfab7a0b7a595d1db2069297e59580b714bd2fc65f88caa98db0634635c29d0556308a5aac3e9149d1c7608a871d016e2d52631c57f25793186038802886773f8419d490d931624bc0d3817526a11a0e27189f70d051c7638e890c97d32fa475d82bd1e912fa615182ab1dcd26364c68bdb056e2fa24c6c2af057a308a08dc98d1ad236e408d8f6c97ab017c19c412197aa048468281271b51048609095f692ab25547308daf023a32825ecd6490bbd2f0650f8a2724522a0a5b7cbc102d62dbc5ec8c8098a3398473284b71cbd2fee5e0800517b22fec6404bd798a23e125e0cbc117ad316e62d82b7057a32aa62dcccf055e32ca628c2bd1d9d30de1578ef68fe330dc15a87f0986f1fc415d8e1a9867325464c8275192530c66c982b71add302633b84e6980b027c0348028980322bc1d94b6f97f62dbc0b54b49969216c25fdcb6f18c50a4e3118292939b27341e783c1077228f25fbc609296d2fd669882bb1c45024e232809283c707540f188108247048c0604bd98242046c6394bc1823e2f025ebcd0d025231823a2c3070e892f567308d31023236ba5e2c89725412f0e05b893c95db065c0144a3b816e270a1e7ca3b016e2bb21e6c3cf016e0f325e0cb6f1a1a045c6b746598cb20a5a5ded07f0cd120c62fe8830977308147a18be6964708141f9932281f303e40258045047614bc63649ab94c61a0452f40f9abb226ac07c4a7191d208a207cca7101f22b9e309896881f329c411d852f0b8e159c12884e709be4cc438285ad15ce27ec1b4822923da03e447b4a718cee2c8a4d5ca710ebd269e4d389aa916b178c25488b4976f0bf44964ba9acc225a4998944e974f51dc3824ba184a200a447b805309c12e761b6836123d902c614680b089e713cca8a4861915621843824b999fba2f9a5c9c31106261f0c16342998fa20b7206dc29901b5155614c855488270a642094679853219e2208c2990821108e14c8bc084130a6421141cb8412072a5c5d4cd03952dee14c8f1c93eb27d40e5435585320d52591cb2303952de67da81ca939327240e54b45968a072a1f5c3eb0395299e53381ca92c325840e540f181e2072a5b8c2991fbd2db614c8f3890fb0a6443e41cf8532073a4acc95903952c0e14c8b0281c30a640704b6b853242425b3c29917252bc657881ca96cb0a648684a37853228da5b1c2992459226e14c889a946b0a6451a424f849e072a185c30b0395245e48b81ca96c3) (ReplayFast.packedGroup 6 0x427c5b082dd05ca403a116c957020e2a0c0fd889f15f234dc4c1817d228a1dcc3ff853303ba08b435990990da253942bf8af6845b34dc4c18957113e2be40838a8303f605f48a295b9045a2bfa44fc01d0a66041c54185850a6e148468f938d113e1c8c57b8aff0afe4ab448994e72a1e065c014893d0d0a1a244558927139a259a489c01d0d661bdc4608913079d227e40f843303ba5392299cd371306255c2c2951515f250749b38107150607ec3918aff045a45140be960722dd08b690f876e820f34dc00e8585046e06e4a0e9515289a4b1ca46822d1fb6065c08380292066117c2d6850705fa086c17882d68833255c0d6898326ce1c8c57f84b120a6142457d85330d02456c49f817d12ee2a0c44f902b191e07240738419079d24fe2528957017616dc25885090b0a502421389c7098a300c3ea8aeb150502fe0228cca817b02fc05e471d8e3a064c03d895c927b274c76a490b8e06196e375865a90ef2cc40778a9c90d30e3c43440bd92b602f452a48019e020aec6cb47f78846282a3e2c1b904520bbc8f1429584aa0a545e24719912e1c623e0c5a903d11186230942c8f630aec69d479da6460b8c5f3475d98ea0aa465f474b9e4609dc676474985c60b9449646ff80f205aa2facd7105820af46a2456d85762e4225bc04b1751127626d938e88cf19c4196428396ee0ad415d8bda84d30bf416c4193832609a41f7895084d324f4134828307822512141c93d016e251c14182690792250c55d826d0af61ca449f90e9050f1acc90f883b0da10a0e1418945127a02dcb158946850709a41e0893c84d303c40c9cbc3128d064602f8028830f07fc371880128b1017602e80090c7e31020b6d095079904ee32385fd007213045de898880bb017432e85a7174d017602e813b0a7614dc877413b80ba368c50482d080bb14dc004875f0b52169c1b6836106de368c168816d031a0ecc09d8bb1016e14dc15483c117062dcc2a2805d162905b630982d112d2003c2d485a715ae0b8c1d7413b8b5214dc004875f0b4e09fc1d9853705522e0c5b98b8f16fe15141cc8a4e801304ec141816d0012121429b8d5504d249f430c8251030e19dc0c9940f279618a45ad819118390a0e09d8c4104d314dc29d9380832714dc93e85a50f3a0b3c271418785920b2c233416dacc2002209dc0092cc214dc93e85a712cd002609d818700120d9c1b9836d069a169c38282cb05aa06346158b810732026c1e682870f5104ee0c3800906ce0dcc1b685690ac204ec0c9849d129e05b20c9c60d04d105b60c3800906e6368a09dc13b0012341c0b68b89056e2df20b6c2b50582308a09dccf90ad2158409d816d18da51bc141814d143212720b6ccf90ad2158453f849d092e0534b24413b9a0e0026004861703262dac0c9813b19f205b45be8d430582063442d8c2282db064c004816d0ac215a424c861719f2009c198815b16ea0b046a58bd28327061c004836f0276064c0c3800906de04ec25b818700120dbc0b685610ad2126409d85a7031a30741688ba50dfd05b609d818700120dbc0b6894f183905b60048617159a04ec0c3800906de05b40c684b7858630720b6c187001204ec1b7816d032751dc60e416d88ca2e0461e8c430bfa1304485895e8277061c004836f04a214f418a813b032606342b68caf0bea31ac0b68c410926061c0c6836f06d212dc1cc8c2a896f061c18a85a70b520da41d9836f19f230f461f94fd188612dc4c845f5853a0b522b6c18700120dbc6ac41938276061c00380090c2e064c2b68b89159a0b2a2b6c53b0ad215842b6849705261a445c6456d89262e1a09dc187000e00241b7813b03262e0209dc18700120dbc0038b81030e063414e826100120dbc29e813b180a2d6c0c8c27917e504ee0c380090ac215a424e849906d2063414e82d502762f340c6829d01e2169c2d483b3172a2d345e4811d0732391a09dc2510a7a15a42b688b902762a2403840098322002467c85690ac229fc167849d029659220c8c0090326064432e8c6c8507094429e85690ac2126424b8a2302d9064e67c88128323169c16a870482db020445c4009830e33e423282510a7614f42b48561183612742fa8c150fee309c0048b7317062df46d18ac119fe216c3e08b8d031a41d432488771a860a0c3a58b7e8013309c1a68537000e00b45d68c1f158208343e287b114b205b43ae8749149e06440c983b9001201d4ae24c27971e001c6134c158ac215a460d849d19f2368c53982d08beb15842b48c1b093a18340c38cf91ad6305467c81870ac215a460d849d0c1a311c6b485f49ad7311c2fa8b8f1ad3368c6a5d3e905a20aa40c64c47862a311a60dc18708ca368c4a78d4b183617d4623cc47000e2e3a60dc94f0a6e29646b58a4f07720b2c0c683991ad2306a6b5c5a9129e184c02285a702da001c5c0836112d20b2c1d9416d8726309c5d68c1f15821f040b68ac51837306c1b08c1c9ab3001c5c04d4b830e368c4a78bb1188e14dc1f44c478bea001c60acb730a8a2e0a0c3c53b0a6e43bc0c34bbf851a0a820c3c187008a51f46d14bb1977e08345c74187976203c40c34bb18ac215a46ac41878ac215a424e860d0a7614dc3648d4b0712061c4ab8c4706ba2ec20c3c3890b4e1c146a5856d204e0b2c0c68187175f16a42d3853b0a7a30520c3c0b70a76)) (q (ReplayFast.packedGroup 6 0x3cf219ac72907961c1a133c7292bc20e3413381c10e524d9c19a81a7121a4bb46fd426781e20cd413343cb83821ca49b38335003a1b242f2859a84871ca419684db0b9508f60e08729083a57841c641c181e2127451a872910fa4e3c0788779093a00743948411081a0cb42c285c50a6e0f2c37d907709ae15440b98243066a2e442f18679188a490429c8a35047a0704a5f87ac8ef3007424e8b910bc61ca443e80f1146a16141218c450ef24fbc16e840d052e0b84afa841490fb12741218c4501e22b8c46b96488ef30d543e882de87971ca424e80f1188a090c9a88ae329ce0f2c9ad8a35003a486c5c88d0b10fd127619a80f104ce127439480f10e0e0cb480387790c7e09123bcc729093a1c1c196900701e243a44d1863f1eb9127624e840d08121ca4121823d066a31140788b952c92401c43e8ba70df6261426a8a3d0d924bec5b386ab0ef20eaa5d3cb950e5203c43fbc70327de1ba43fb4b958e5203c45ca9007065a177a5cac49d081a1ca41218c4501e24bec04a826f0ef30b843d6449d8ef20cb43949007093a03c497d83191f1d1de6394877905b1127639487070e5203c4196849d065a401c0788bdd065a03c487489a3037e2b5a19ac7290669119e2c681f4866b119c30b833488cf119c39480f10bbe176c07893ef0fed2e463948bb3112622ac38188710659257e1fe81068bab257c2ea42ab9a420b041558d5c971f383c1068d90971b07648ed4b8994b60f9450f4b87916a3f6a55fcabf1ddd2e0e7dc8fb708d633b25c0c9f71a912dfe1d28d4896fb1af436085f696ef26cc4fb4b73856a31ea5b5c2b7058231ca5b0c2ab1e69286e79a82a91add102e2058a1a96b70dec00e4b4d8096343259fc5db16d50a7614e82b50552391236bc6d71cca0ad469a46d785821b5a58ad27d237e1d7a576cdbf1b7615146d2429d9a4a0a74693481b9036345a1d4c9a307521db256dc6f90b610e9e2d785a9074e1f0a55fcf2304ea3de255dcfb10d1e3ea22c8c2e10b212a5617f8bb694f7476c2e84a5994b207f46e44a599dba287a527c19d15d9270e7d19292933f291c7f68a1e933706e41fd446d8d1a11b42d84999807217f4260908093231ca41c4496b8e520e424afc2b5056e3682287c50f1bfa0d6476d450f86a20d3c6f44015840a0fcc40480150761084e287821292a33c6c13b8ee2928f2bec28a898291e723a447949458d1a269a4a1d4a305b901de1fe8076927f00a4493c0ad2089244e30786fd0dda225cb2c48ef803214f40b894be8b3f02ec2db8adb27c610a42cf48eb967e19dc92548db84ae004c0128ff691af43545ff48cba00e31dc290921b25191fbe2a587ef2c49227e18f831d07ed21b6191832507ed1186128825505b1078e0f184608e971d2c777484f94aa143452b477d9406143450043bb85be0d541dd96488ec72f5c15b82af1dfd1c6e4e18d6e849f0fd4aa286f1051629ec1d883410b5a093a333c515144914ce8db8de28833106413680b512d63fb44c7895b07ee1b9443585331dd6064c2c4866720922362333c72307ed14ce43583f707a2199a20cd22912b50fde1fb841904d912864e994110051106620c8ad51306267c05a8a1512d5106605a819312d61284136858515b2267a1fbc0b512d6267c116d4f92a7502d6116826d07ee267c05a898f017b1f9ca978852816b08b4136895b017a08dc05a8192817b459c1fb899f017a064a1fbc22d12b61c8c8e18418845b08b41fb899e845b256c299898f045a3c9a365c3c90f4514ce4ad822d1f210fde29983f710d6199e391871a8a67256c4c795b90d8a3e42250c89112b5106613688cb032508b6362895b045a260c7c883c90f46391a116c95b045a128429b84191c8e0814375864f152a1e8a20cc41929cd13ce2c284f88943436c4cc85b710d6539c9ad8051200a1c144c785ab03fa3e44370819910da266a116d4e712b608b4802898f1f2210660cf93d9032508b6a73935b00a2161429b92c909a2235ca008237131e13e40c940bd92b606cc116826d24ce46ec3b186b320561f9c72394f1017908b64ad858509f2391c3d186eb017a0f24330953f130502f647582050dd6267c05e8999237e13cc4cb86cb133502f60d988eb133e08144ad8583096216dc3d180bd045a265c49b8a75133508b62c5941d0b8e266c28484a50d0213243ea902b24aa57220d6c2970655065e37e82de80ef414c08389e90b0a06b457d85252a2a14a40cb8af715f2260c80f87d100ee31bc05d8956835b041c4f4872315fe11444c180ef157e47f44ab4197820e27a40d890530b0a1494a8a852915ee523c57c898302fa43dc3b2877111b6255a083c957020e2bec0d69199130614540cb8af904262a0c11b8418832f55642c28537003a46fc295881f0866436c0cb81dd03a2126c4678b2b0c1212ac6558e84842716dc05d897715d605f43ea84a0835b084c0838afb15ee113c28881ad0e46260c57f857f0fc61a041e387ff0b3a1b8c36891f929e60f3a109caf7020e2bec8e195e91506213c4c1410792ae34dc4c18107150607ec44f8af90a3616dc05d822d2812446c21386b30a662bdc2bf88ef18c61b443be87d9104e11342ae8843098a084c81e84a3215d14ce44f8af9045a50242138d371306255c2db866722361614a6780bb0a361494a7686fd0dee1eec6c88d370436) (q (ReplayFast.packedGroup 6 0x3a60128523025e0d945f3820503f20eac362834d0726006c33b82dd01b20b6453b91bf25160bc4872850901da0b648df863f174e37741e8834d07260c5416e80d701660bbc1748db11d6203a2076ce971c520dfc64340e981e246fc07480b7080214cc4d587b900f21cfa074d1bf01e20fdc3fc8923079a03bc07680e907d206240bf87a9123a1caa097c01b0cee12c46ec8e811c3e392406ec9210491009655b899101ba006c33b82dd004a081c375853d0b62134c51689e305b20ec400e80d90032300429186ab0d920bc4304812e81bb1bac012820707620f4400e867705ba036400c8c010a4614f48a0801b01ae0b6407889a901ba07d63d18246825f2aec7d740dd862a02cc5d48b5700ef255c1fe898315062bec4a381fb025d009629186b3003619dc16e80d701e22ee40128077048e03745ab8957136a0ff44c18a830fea2bf206ec0f1072101de01285230cee0b7400e89c9003603c47a18be700ee0e2458e4077956e148c06c867701e24a2c87281bb0b1a170c7f340258a462ee433b82dd156e006c06b80f11e8600941c48dfb12bd00961238dcf048e0ff403b8a828037006c33b81f505ba009406c95cf21aa06ac078895f046e5444267940105b62d4200dc1f5004a19dc16e82d901e2006c06e837121e6186c1c740dd81b2037446a85230861037611b91bf2925006e33b81f5004a0b7406c80d705b2006c06e8c8111aa08dc6db91bf0121037606e80f10cee0dc487983ed0b36448430dc2370f89166e56a88630b0a10cc442847312210fb633b8a77062a02dc4fe88a286ff1e241b5c44b079907d6012867705ba03640fa852311aa16341bf84d921664f84a88837106d607440ee8be70b522cac1f682530ba21eb21f6c0d10ba255821bfc67703ea148c55b837f0b8643945cc437f8cee0b7406c802503ea148c46a91bf06fe4dac1b8836b17ce0fb44e4825329761eb433b82dd01b2035c04843ed8b52148c36191bf0b1a06eca5b8e7e86ff19dc16e8025237e03640fa852311aa1634375853715aa0dfc00e88e3296e0fb40f08e7e87db19dc16e80d9004a07d429188d50dd62b5400e88e308ce2b5416dc0f1071107d6012867705ba036416d841b09b207d446a935b034907d633b82dd004a0b6c20d84d9237e036406b81f50122078400d83ed0b3610c630d837687db19dc16d8a7701e212c42188bb083eb0b6c7d0858d0cee0b74012841b099e0344aef80d903ea0fb41b886f7173e06aa1f6c67705ba009406895df05b6106c267858d1f4207d426c8a7701e20364258859b06c62ec20fac1f507da06ec2d889c90dee320216dc67705ba03c406b824703be0b6c12b84310c37107454342db804a19dc16e80d12bbe035c078824705b64dac0ee81df16a60ddc35f861b0c7e19dc16e80d901a20b647d987ad0dee094c17693ab2b5617da30dc58d14ee14ac803876b0dee134c2d885692106503c1fd8eb706690b6e2c681dd03be0744078867701a2035c29b8ad512be007416d892f13922e1c5be82710baf476c3d6441ba0a654448904335989e31243478c4c804b19dc16e80d705b229dc012852118ee2e9c0b8817301e240549f08335168204446b043358c7e00649bb8175048e06541c083fd13061fdc19a85d6811f0f3c4ab83fd1306276c541925d15fd00960478173004a14f445a867714ee05d45f3801905ba035c07884b126ee186c11b838f083632fc66a8cad175a338a20dc677011e03c416e80d702e605d45f38a77004a14f445a861b046e00649bb8811071e05c4258871d0b162cac477902f12a22ecc20d8ee697671a3c7cc8ee9054e3d2a408c0f10b8614ac38e881093db0014672868f19c52046078838f19d1186e0b881730a7a0064123931507f6163447783130d1a31644f6408f811e19dc16e853d02e6278c26c80d70cee03c48df8171004a0ac431f861b0dee3e8438e8ca88c371c1c30d85bf1156204475c408f8cee0b7406b91bf01e2006406c84b120a6544404781a7069a1c7464b8ca519260a9e153873697630fec75b8e4b1c423a347378bad8e6e0d3c1534ba9837a0bbc99548d591aa06925d3c521094e506ca8a82f32a450ea6a1888a6874f0e9c1d44b958b1258e25c8ca1905912c1e3048c70950b2c0c98a4a3fa61a1c0465d8a7691b3204c4a946f18de21c8c3808a770c1e23621fac3f52a8a23624fdc23727b602dc4b191671c8e0f5c37183b715860ff42bd8ad504d901264fd80490dfa4e3a38dc71b147b0abc15a8d46809327ec30780490df628fc3b08a3d164928fe37d89fb147e290c5b14a45911a2c12521c0a3014222343b64a3f8df61bf451f853d02e61db251fd5e921aa443c8904a3d8a76223412a86530bed28d678082a31eb11fde5838af722762a1218cc0f106321fdc2088ea91f651fde07880270fed276e05b958091af06ec57781f290ff0cc416c487d8b121f44471423f895208fa3bccce319ba130463a412388ca47ca016c09b005a048a33cc8e927fd166e0d196630355127631594908323010404f819085fb0bfc17e822e883b17942ee88ab12cd0fbe294852512b90f2e7898f170b8638c21c6c565253d0cd608a851d19ea251a133c6eb139908f6a0082468383099c0e0872907de588c4ed8335065a148411e8315071a290c52281a9147d0e360e0833504861ca49b3938b034e) (ReplayFast.packedGroup 6 0x5e437586e714164da437d8f0d15c60d22001c1790382000c00d80ed0dfa1be4099817f113e2fbc5fe417f948a0b5a076c01b01da0b62011c5c3004505ee16b84db05b105e60e08003003605e466b8aff139a1bac0bd817f03ea16b425383b115f60bc434085e683eb3d940c88a83175e50020c8d4e3136905fe00e80d50272053c0678679084905ee00d81c102f2000c4ab89cd19ae3d944da80e905ae0b6444680b309aa137437e940126b62a0c5d58afc82f3006c07481c1000604cc16b82d9111a136c26e86f91fc218f466b81cf07ee251ca7288328267006c076c1c1066103a60e0801b01d2099c38040e981d207044e6801a81d3070400d86eb0e063c44678936917ba136c26a85cb2802053c10a40df823e2bb2047c5ed003501964ef801a80070194001808f00361c9420485e0811f0194392807797ba006a032c01b00ca0b5c16c84db00ee1c8c2e6838b176901de03b806505b20b5c26d886480ef006c34c89cc80cb007453b95b90cd6244a012c6e50e4628fc2a1401b81be1c8c0748025003619dc16e80d901ae02cc16c80f100ca04bc047897100ee0e24032801b06f603c433b82d905ba02cc06b8025011e0364074812f12e201dc4b386e7237e03b4158834a81db0dec1a5838f036e16340f74077862a0df44c58cd7079e2a0c57f83e3174e01da047c01b00ca19dc16c89670dce169c87980df01d2009416e80d101ae03c407685c3266204cc0bc898b19ae0f3c0478a8315fe40541f1863f1f4d05e6078867705ba035c068801b004a03a406f806521e6259c2d386e705b203b42e19331071204ce123858d06fa0dec0ec81e506963adc00c94bf02660c4c24e81e918b218b422b904b0e9504ce75b82d90226405431f874a825f095c5ad40ed8cee43cca73822b0b8603b446d801c81db08ac06c80d101ae03c449682f317360e3c1be890d19ae260c4da807513d9037656a838880cb04bc078838f01d2006c33b82dd00ca300cad98237237e428a032c0f1004a19dc16c806507da233449488fd14b23a1a032c0ed004a03c475b80df0b1a1afc361867705ba035c37b80e901b2034447180dd0b5216b41058019297e04cca07959b0aea18b44768685047201943a54133ab560c4c2fb8cc92629037633b82dd01b2037c37b88e3025e03b41b286bf05b203a4012801b01a205ec06e82ed275656ac47640dd81e20b7406b82d901b2238c0bd89c9255a3adc06884b101ba04cc179817903ca2ec20bccc6118b201c2099c58d062606444f381ef0b860cd206ec4b126ca0372097c0df01da1b0c33b82dd01ae1bdc07480250036034463e8375025e15942b9856b106a04cc14d81f308fe450445a92d918e218ac1894133804a006c0768375025e1afc33b82dd01ae20d41a593650032474c3d6412f803603b41ba8c7d01e2037c35f86c30cee0b7406b82d901d2009406c80d1025e23a44b888c50b82170c1a595091aae08047fe88b505e631c44f68b2b0e3904be00d80ed06ea037c33b82dd004a04bc63e86bf0d861bdc06c80d701e2170412388e303e60d2ca848179056215d445a845918e103b607680e9004a006c07883892b9a37ec19e83ce81bb3bbc7a78fbb01ba3822076c0f1004a006c48783892b9a02dc6fd83c515fd037e33b870705ba232c2588677003603a40fa87030b4e1c1c06f8af1004a0b7406c80d101ae0b640788bff200e4a34111813302fe08c492182f301da1c746488d0301ba32d20bfc0f111d2243c2f480b7205e27e40bf80ec826703c41238e2d02660d646f0422381e22bc42588677003603a40fa802523863ada0face0b1de63d4406e8fbc81d3009400d867705b20b7407884b101d22bc438187070b4e2ffc803928d05e207d42c6899b17ee03b4709817f044603747ea41f58cee03a416e8707200e006c5ff928d01ae12c416c82f101da05fc11181f51c2615dc6f782772c15088e77d8f091062206483a879105de36d20fac35901ba3f24643878520ea1e441778dcc82ff3c2c7ec80dd1c2903b60768f6082673a6472b8ead190e418c41840ed9d8e37d47a98f5f049217f43228ade81d303b4099823702fe03b433b82d905ba035c00d802501d204cc11b85c1044631f41ba837d0dee0bc417494292a1256ac00c88ed23a6175a099c01b01d219dc16c82dd01ae009407680b3175250a41e8831501e20bbc0bf90331806544487980730a121acc09989fb0eaa1002099c0b502661d440c4c7ff0da505fe078838e81db03c4012872307f503a601280e90cee03c453b83fa81d30f44012801b0cee0b7406b80b301e21c8c0bf80ed0cee0b6400d80e9004a2ea41a18dce82ff0e2446240e98e4619dc16e83d1004a006c06b80b301e208dc076839101d103b64ab83fd13060f3c4da81fd15fe465c42888530ee258941f4881f12ca2bda074c237121a57346fd40258cee0b7401280e901da148c36286eb156e036406b867701e220241d58961076216a42d6823d0b863cbc94590e481db03a433b82dd01ae03c40fa8523004a1b1433b82dd01b203b419f825713923cbc94586eb11c60d94074834d156e0e4c16c85c30b82137c17885a514f60f343d490751f623ebc403868f1ea903b60748523004a1b1400d8ab70cee0b7406b82d901e20dd45f385a90b5a08f42e1858d03b2079426f82f1251a0ba459585d113a9)))) (q (q (ReplayFast.packedGroup 6 0x272a1fdc02707f5105e0138afe881b009c58b4409804e5294008826b2b860d84a178f24880b0d0460043ed88c2137420343e386820eaa1e2c38f04c90f0e31a90348783177c132856d17d90e4616c80a30cb50e3e29b80090ebd05de0f781771b9d0e2e04580bc87071aa4357837886ff009c19882c286e3126c05e4217804e293405b8b1283ff07fc10b4365a37e02f21a1d30f0a161dec23590230a910cf6adc8a770e46183c37643358b863402196d1271cb90c6657589d6861f009c2284309876e0ff214dc3c307f90a464bf8952817b009c05e829b12ba0c9c1848291017a02dc53188ad2b721bc435994ff14910c260138a21052202f405b8a63115a0ae6adc872319d629da14dc0bd052202dc53188ad05361bc4524429b804e02f414d94d314410aceadc872314ee22f447c429b817a0a4405b88df14c50a4605e80b70522292437183d705360ae4530429b804e1c2405e80b705360acc4728a21282626ac1488a49280e215441490530a12551a15cc57b15850a6e0138291017a02dc52494d912b90a4601380bd016e0a6c4dd829129c62882148c29b0aa60a4214dc2b321c20a6a159c29b04760aca14dc027053602f2159c23705210a6e89d8a208523009c05e80b71376239c4ae425786660a42119c72315e108b610d8002817b009c52982b9045a2bdc1e483bf161e0a2c3758233132e02f4510829b165e24441f28469245213d4594891f165a095c95683331a3e3002116c027017a288414d82b9165e2b541168b2c817b009c15c8b2f06120acc8b38ad5161e02f45964309804e294c57b86cb061d0ae639183088567009c52989ff05660ae4587843921d259b459642b9804e0acc1848b2f05721f9a119c02714a60cb454d823b0aa6504ca128b0f04ae2cbc0fe8233056627749b383348467009c529832d1536154c58781fd04765094597941304ae0c644888f6504660cd6594818f0dc10cb6086829a8633009c57b8a530aa60c3e1df8b0e8613009c52989110de256e49c88b0f0c1e24ac5108fed15ee0b6e45e83c111f10ae601388bb13fd0ace013829b153627fc159823b2902265a159c02705362a6c4ff82b30aa62c3c013872327b22cba159c02705362a6c4ff8723165e0acc58784f3004e2cbc52989ff11862cb2159c02707e60814a138a750dd61e8c1d88257113e0bfc17295ae8537009c14d8b0f13fe06c45299571004e27fc48886f1165e0ac62c28ad88537009c4ff8a5328962cbc39180270dca56e435983bf226e2bdc8878b2c85230f6c0d9838284cf0f745184257804e297a124c7230b89090e020804505bd08e610287c28463009c1c7421f804e145452b41c185be108c16c417f85f20b620bdc45d147105e60db819503e505ce10f92788273367c15a8f8e8047009c1288255004503c617c89a6804f31143948319004e05cc2068138804f009c07884ed1c5a090c3d8417382f205cc0138b1882f30cb40b9d0070c7e3eca09cc027110d03a624a8d5681c3269c94d863e81bf197415f40db96d6333a05ac0b5058230c205acf85056a364a047cb3f084501de0518554809322ac02486bf0e01012645588710e05006e01180490e52178400d40498046006c024872926d1012601180030e5201dc8748049080a394a024c0230006023c394807721d21bac00d8049016a22346bc8416816b023c01180030e5201dc874801b0092095c3758409029e2c0c06d80410be24ea47d9404986ea0eac204804880ef006c0018023011e02d45718077081a50a41d686fb1b162c1205ac01b029e2f72047c08f004501967aa82a31df9008e01180e100ca137426a84db016a1be437e86710006006c7b2935b01d2053c4468d1301be05ca074c5c70566037c20d80e881c3006c1378065216e17a431f91bf0036000c0328023016a05e431f80e1048221a2070c52d218e19c406a80cf029604e40708c611a2505e603280b50df2008c001801b05ae22340bd8a430eda18fc070c6fd01aa52c437c80df09ba436c0708173a24203a61c7846e81bf05cc06f40e1919e065406fc79b06f502d600d8bdd0046006c986814f26d1008e011801b06622f72011c0650036008c00d81790e46006c03286f901c2227c37e84d509ba2b8c9ad80e903821db47f09401039e0cc431e8bf117be08740bf80b707d2037c05a417f843e243c76540e9960a106c11b82b881c30194338801b02fe03840e08d1281c301940bf80e901c21be437e8003003616a4582837b16ce0e84581931506620c3a074c01b01d205e2111c0b704030f6c1ec8a2883eb170c14840e981c2006c54280e903830cc444640e98036000c03284d50df22b8c391866b0d1a18bc37e85b11fc22c141bd820b07420cc418440e181d2019437c86fd0ce219ac001801b0d1205fc57180e1206e0bcc084888d148a450409785f71776082a070c6f915c61c8c37e866b0ac615c42b7856908da3f84582837b04160d04070417f803605e619882d681d3019437c86710006006cb08851f28362d2c2e085710ad2117427d94b7021209bc5718b0504162eec070406585b20b74032814f10fe006a001c0e9000605e400d8f6502fe2fa437e890c82ff000c7b2813383820e42076c1710ddd000e00180ed1e221c0438181790382006c678936909b613545488b050b962b8c2c68ded047a41a2076c01b0006) (q (ReplayFast.packedGroup 6 0xb644fb82df0092592416c82df0146242c1dd86408093070430f85e30bb60b644fb846100920eec8df461f9a2a1c321ddc5c304760eea2fcc76318b611ac3b580bc8b2305244a9454f9d9a0adc76682af1df115062a082bd0d1e3c122a0ccfd08d63f12293cb85057615021b8d661159a2e0c1b844fb8c2624244b48889046101be31f87590a62162c037449d8ff21e9222bc4d3110510660ad896e83eb07d497943f798c22c2a1dcc8ab0e090dfe0b3837f0eb20b5a1bfc62704050dae1f4850d14d50d7e303852d2bfd0d2632d8704866f0dbc669412182c604840c9424d85f60b5a0aec15d04990c162c882f7049b1fb40c942038b82153a074c6250c4e079c07440df81be2f7a0dfc2b71d0106060de820282d31194293814304ad04fe1ad883e809f414c58a400b80160cc4b30803302a6052c0a7849b017a013c09f846b1d2904fe00583310066054c0a78e9a809f002c19880330296053c65140338066357c0058331027e36641738d9b0d1e013a09fc0331abe002cb308d8d1412341c68e885b096236041b783611b3a21046bd40338016598413f8d05129e31e40198d9109360fda019c00b00660cc2005c32b0015013e6c8803382b634ca005c2c3059e357c09f8d0f013a0b446cc837f215236342fe841f0c8e09340c983051aa20dac02d835f0f2641c40df8c7902d200cc027800b1a3a060403c842e837f0b3c1828d5106d60dfc5638d9d06ba36043cd8d1c827f0dfc85482cf05a236641618d5f027e0c146a883b9066e06fc63c433788320b3c1bf90a9027e0bcc6cd82c31abe0b446cc8647060a35446c6841f0bfa0ee43cc861f0d420dac0b4801106920cdc6bd4419859e0dfc854813f05e6366c1618d5f05a2366432383051aa2363420f85fd07721e6430f86a105de0eac0df8c7902d200441a3413f828e04fc6c8849b18f20fde6b380bc86ff0b3c1bf8d5106560c121bfc34d06d70b3c1b582c31abe0b446cc83f707710dae16782d11b320b0c6af83b90f2a0dac16182cf1abe0e4c1cc83df1af50c1619882cf06fe0b441748305083235ec1a684571b3a0d746c08d1d294a17749b94457869a56c44bd43059b32357c6c4839706660c141d583cf06a60d446ce94a31a390c161cc834d02da4f0c9be8d9b060a343a20cc331059e0dfc6af82e91b120e5c1e687a920ea4f0c1768d9a87ef0fdc1cc8d7b06c236020b4c331059e42a46c68033083e09ac2ee837f1abe09341688d990c8e064c20c8393072e0e646c48d7b05de0ba41a48d0f1aa205a404e8a68883342a46c6803328d2367413585f91abe38143c9879520e2112c1e6835d06a634746bd8079085e14fcab441bf8f2641c419882cf06fe357c022805f28f2024423281bf07ee2b1c8548d9d1b1a2b0468e81e11b010fde3ca844b069a0f320dfc397037d0ee6323880706be0e5c68781bf85de36220d4c6f90c820c3c05e83b9003614bc87881bf0ac6159c56b90e323be21fc4788511147a06a21dcc641017a0c3c3b094f7216209bc9bd831507ee536c1dc43f78f4a289c43f851708521ad47e0852911e10ee63e182e31136218c625431d9b5a045c69642db8516250a0c6c18d072e3122159c6dd227909b616884e6840b115c05e419383260fdc39286f10326106424e83f709f61c9431e95b914ee1c8c16d4193840a20c405b82b312c6501c42987ff04da207c46d9153032509b61028831076e0ff405b82b312c6501c42b8781012e064c56a826d0af6529a159c205106202dc42e83b9076e0acc1fe4257a83a02f2102c0b7063a258c47e88db03260fcc1028b2304ae279247ec0b7063a258c1ed881f243e465218ec0b710ba1bc212bc31d04ad23ee2c580bc831356e4359840103121eda47ac2ff05e60b5a478c5df016e2892477c9bd016e166a016c9250059239e53680b70bcd239616c814b05b9237e601956d033600a246ed43324b610a42cd81850a15037611b9510804f009c06e4191804e064246dc02713f5233e01389da847b009c11e48cd804e267a465c02712bd0fbe01383ee918b009c52c48bb804e2e22436c02710d922d60138946909f009c427477d804e1df2458c027136921de01388768833009c20c43f7804e0fda083c027020d22b601389569153009c5e04215804e08523d2c0270f490f3e01383ce9147009c48c489f804e2a62443c02713e122160138f2490ff009c77a486b804e248a434c027154d21960138d1090c7009c75b4833804e377a418c0271c8d207e0138de29033009c4584811804e243a3fcc02711b91fde01389048feb009c4b647b1804e2da23cdc0272ca91d5601395ac8ea3009c8b7474b804e23d239fc02711e10e2601383888e57009c48d4729804e22a2392c02710d51c7601388cc8663009c1984247804e091a377c02711091bb60138b348d97009c59846a9804e2be234cc027153919e601389148c7b009c4c74635804e295a2f8c027166d17b60138afa8bcf009c59c45e1804e280a2efc027153d175e0138b3a8b9b009c502459b804e28022bbc027140d15b60138a468ad7009c47f4565804e23ea2a9c0271621150e01389f28a67009c47e450b804e295227dc02712b513b601389b8899f009c52d449d804e260a236c02713d11176013892888a3009c50f4439804e2a82218c027151d10960138aa28847009c541441b804e) (ReplayFast.packedGroup 6 0x3e0a037c00b17bd009600586d70cc201bc00580ad0c82009405e830f10fe02fca93852f162a51b427088f109461444340941e817f184c42d95ff1a2a102a056c06f0c26002c07f8077959a0572037c00b0fe10176182880c80970c7464f403389ae55ba005c3310096002c019805d08060aaa02ec04b0016054c0ad964c8097002c025801b129e0cc41b5805d00960cc4296800b003619c4032c0bf12d1017631f805d0016012c00d865d12e50176005833102b6053c31f80330351012e032805d14f21d8430988ab0096002c019833100de42c411a406f80ca01bc1988053129e002c03b815b015a29cc6eb84fa815b29cc5ec407780ca253c037805314e6126a037cae700c9012e0258b2480cb01dc3b0800b00660194b2481f480cb42dc037853100c901de005803326d2261451a406fa16205a4137400b866208fc03782e1006601dc005814f1265002e086803305c201bc11f8077001642dc31f84590ca6097418a86610d3e20b42e982e505c60b9c12a815f10021be48e78f650406134421b814b002e02b429380fc82971bf437c82e505c60b8412a8ad718c2069490c829b12d624bc62f88b124ce22b2086c03300de08fc0a5815517e901de086807714b908fe005815b02b201bc32982e1047e097475c423f8a5a056c0a9806f0c7e356a037c00b10b614bc0059661141219744a7885b05c600cc2708b7706c201bc7d4400b847e002c579881302a612da005c331047e5984005803307ce288c037400b847e056c4998643001508fe019823f070e1064198423f8662028c2aa82e10066053c0a9893314b908d600581a90552056c72841a99b220aa47aa4169930a1974032414386d22aba086cefd0576364207ec5b1115e2e4a019c169017a00cc28e8192806700cc0b480bd0a2e144407c94130f4a0434a3d88ee81f310fc365403382d2142401989ad01f2050c1a482e701fa303405e814f029603542a0861508ad03f62848033135a050c1a4816901fa185c273823f21ca2ac440783690f39050e07c85090066006c25b8d0481f305a431f403382d218fc28480f90df200cc0a785ca806703e437c86e50a12171498685630286055481b803281f305a428481a90dfa03e42d6930d2436053c94384e100a6091207ec75f0d8a2b2a07cc1a90046142407c914101fa129c29e805d11ee0f0427040f983521bf43358023261a03e40aa891300673d9401941a98e0208d40d48f652b7203e401983c300ba450207ccd3d0ed900ce0b480bd0a22239c3388509078603e447883711a0e00cc89d82a90c6a08346f9437185c60f941b843c380360b8411887ac8353052c0aa894f004a549c0d442358ce205a428485ad046a052c0aa84e1008e414c2244235846a006c17087ad1eca08c211ac67128ea16b42848191acc213820b4c1690662142411a801b03220b9c170853b217a1b9c31e849b071a32e44e884dd09a21f0c12292192bb508d6b3083c3129e08d21e1c5092cc201bc24d4191866205a4011850900360b9c170819110e226b46168349029617444e88cb883230cc422c8191078610560aa8640878714242c58498832314240b483310c82445c0a78191035b1be482c4191866205a4011901500360b8417182e50a120f0c21b84331aaa19040a7833d2bb2466488b85e305ce06b40d28ae10536220409988a91316064420b41ad8a121a0c0d689f70f8602b427582bb082a2d22275cb9717d62f842758546882b0aec3d341a590120694118846f08290f0e17082e7078618f60a581551ab518ee17393ce8793087c1e488b487831bec37e83c08beb0b94173900c82d305a419843758a2a146c1ba80b70d9505a6320814f02aa05a42fa8a730a12126c30893e904dd17d63b0864102aa14243ac9661093505a6320814f02aa18ec0b4836bacc201ba0b4c641222e053c0aa85090e46050c0b495d90b160dac2fa876b0e0917d616e86eb05c618f42fa436b8a1219040a7814302aa05a416e91170e4657648cc8315084e0b8c17085f5082a25ac1b586eb0c7b127428685478eaa23c21b5c7052a7e1acc369883d204618f42a3836a8c7b1ec447787a509e258542a5884e8c77142424d9661181905a62c5816923b20b9c5b282930eb20b72207c40f0c750b06160846b01b7036c5b58b72858318f415a82c11f01190e1608ea28807053c20144218ec6204c210463d9ada0adc6c7461f96c24fe2210c42127f117e633d8cee885719fc33e83cd0b3a1b7c3d5842b20ad16e695d8fe48abf16e4321855e8bb7402c05e45258a4a02f22c8c2410325163e4e48a8a8827447c44243b5851e0ed2202c58f01790eee2fb86f508090ed61da937f0cda0b621dac5e3216e0b621d2c5850f750dd628d851514c90d5616c8049051d0a4e31386230a090a4605b89b084173a7474f86911cc1012616f82d90092316c0518591039d03c616c80f11019012616c82df0146196ca9f8049017a082c2a7846b0ec6242c2e1895284174a34382404980920b6416f80a30cb601cc4c6820b009a038c21a84d316e20e9490c820708c20b6416f80a3219e196c38286bf06aa19048cc9313026e23541498375062218a41da420b80e6082c0e0829105bd082e29581c185b20b7c051865b0e0a153c2c585f880930b6416f80a30cb207044c6861f170201241058413210e269a024c1c10c3e))) (q (ReplayFast.packedGroup 6 0xb64051805d15660a6c0268c7700de14ac1e4876280df0024012800b11160154024800f05b2028c559804d0dee263458294091da63fec386405d80ca009202ac0250012002c02a83910e050156004800b16da0094007964909b6135454885cb042a21d42b0823c804b002c00482df05ae194c01295ff0c0e184405680550b860172012c00b0012009402a85c30fe10156004800b271d0096005800905be009426880ad001e064c338871b1146147407e938f017a080c22c8638804b002c00482df0ce20b5c007819317f602a45bd82ff052a0bec38d828328020c7c09c400980120094007819300160c7c03782a1073e1be405a8055017e2dbc07e8a1b0172089428a81250762206c10b83971aa502fe0128009001601bc05f4055816a0094004800b00de0a8437c80551a9a003c0c9831f2282148405ccb6f043a03f205ac06f0016002401282a10df2015400780b5017214842538190817302fc1508193063e2dbc07e82470b82341c15086131a9a02e41fd918701b502e66a6881b10c6461c1d883ab134a279c10386ad182607ca037c055001200940078193001601bc06a8705019e2dbc27184e705f627dc4d98369159501be0378025001e064c05a831f00aa002400586130df204345b78d3901520bfc3e182fb01fa091c2e08a37027235bc6c18f87017203c43af8f8309c252dc25389a481e3147c10080f08273064c28e8515017a147c47388f107ca31a2086c6130a42170c0ae80a901b7044c006896880df015400480250016036c37c806f099a170c0ae80a915ae0bec113406f804a036c37c8055001e064c18f8009001634e411c83c500de03f664c8899024a349a037c193063e01bc5b78d3904421704a6140db804a0154004800f0326002c06a8705019e1b5c5b784e3251e139c11289f700a6050c1d740d580aa0024012800b20b2196c2e180a902b902d6391802480ab0154004800b10b602d401280bf8b860a7205ac0550012002c42d8d4d0c2657fc3278651159e0094007819316de029cb25821d048e170451b80bf24fa2a0494d89e680ab0024007819300160a8406d805505fe035405a8125025235cc3478d7481ab00240058025019f170c36b405580120094007819300162dbc2e187ec8013003cb248025001e064c0058055019e136c5a680091b72147405e40cf80aa0094007800b18da033c37b833a819f003c0c9831f0e0a033c05e96610a564cc2067c0550016003c0c980cf09b2147430f40cf8e0a015400580252662170c55e4055801e2bca012c00f019e2bcc067800f0326002c012885b0e06015432d4025a00e02f400781930016598455684110049033e0058ba30cba002c5084065801e592202ac0a90ed1009618b9156801f002c067800f17460b5cb3080651446015431f908706be0dfa007c0cf00aa002c0078283004a1f0c37c938e804b035402a80cf0016003c14180650c0e194caff80250dd618e431386250c52188c18883a320ee05840f380e384622c7a06ac0cf0016003c01280d5048204cc58f40d58152196c012805501f604f403286070ca657fc31c80d50c4e019402a80250c7e104421b8202801f015403286070ca657fc00580cf004a288c4b49661156a003400780110c72189c071814505f62e845bb83690e4e080c31f40e382c214b431f40d58ca602a419c82fb10120a5a067c025029204dc02a80650016038c2f486290c461974539801b019e135406a83f71345038e02a90b700cb0154012806502a20524071894909ba013430889070e2e116459088ab164901be24d806f0179038e02a802500ca05240a8800b0cba02b624d80bd015a038c2358ccd055e32c2071cc371efd0196005937b00aa03f400580650a5a038a032c05501fa184c03240fd81fa002c09c40fd817a598402a800b004a170c3098acd01fa0ad4037cf8300de333207ecd911ace31e2078c29510d5038e42d840a80df11ac7bf40558016015420780e30016015403785d505be009451185310b8259843b5406f80160154071806f004a103c00580bd05be422c51182c1016a2e9400586f70ba9038e005805505421c1432d800f05be038c306896881c7002c02a840e80df015400582df2cc23aba02ac0250016054402a806f096e0b62037c05500de00940a884b680df00940a48151001603c4012800b00aa033c1a4815100de134c31f804928d62b82037c0250292002c62d81510ec6153c23581c101790156012814902a2002c210806f0146196c40980e30f0e1c140248c5b009a153c23580bd00aa00940a8814915c2126a037c00b05b2286440b4025801601bc15f806f004a03f400588d881fb01bc012800b019e03f4024810d06920dbc0df8e5a821b01bc00582be81fb009400580d500de033c08680fd06910436037800b041103f6557895280df009407e8169019e01bc56b865b0cba06a40a580cf021a23dc453808100c604cc005863f11a506a6012810d01fa05a403780cf0cb6197456b84d500160ea40d488f70102018c31f823111a506a629e820716fe20220d2c65d003505a601280fd0082038c549865d001622347f086f917b903f6012806f02d2204c329800b2bfe181c07e4169804a043403780a30cb62b5c00584db01aa05943e7814b8a7a081c3b6410d80462c82037c0250cba01ba07ece25055e398a056cefd055e) (q (ReplayFast.packedGroup 6 0xee21bfd54507790dde00489f486e300245af436b801223e2156c2bf2b11023e04782c884b70ab412d4369801210721afc9c324f50d5e00488ea86930024604434780122ae219dc2bf09c50ce6004875a866f00244f2431f8c1a529218ec0090a450c6e00487a2862f002455b430f8012259a0e5c00903950bee0048b8a825f094409742c1801219b215fc0090ced0aee00486728123119404842af88ca110a155c46508910aa62328444817b127c05e429b892e02f214bc49901790a5621d80bc8523121405e4283890e02f2137c4330179097621b80bc848b14b405e4241891202f2043c087017908fe23e80bc847b11ec05e423988f202f211ac435017908ce21e80bc844f120405e4225892a02f210ec48d0179086e24980bc842b120c05e4081810202f2041c0830179022604480bc8413161c05e420788b602f2101c45901790806148841a83eb154c05b8a4a83a7150c05b89b6839f39e421841c58bc202dc4df41c1947615da0dfceed081906ae2b280b7114106a637780b710f1069618d85328323156422e41698ad602dc4524161910e133a0a5c4610e8d050e00483e0827322f4095c00911f24e42092c28b076502be2d585ad015d046e0048916821b02f4aec819281e3152421381fd2c4a02cc55c40e9a046152421387710b7616d429a81fd0dc658943fe80b31e55038e05b8417077e103206dc0090cd1035605e85310325033e227857f0fc6494c8be91f8817f002411940b9ac12518a05ac1b3016e56e435991bb18bd02b6004867725390296305909e812b14ac05e40679552064a032c5730ae218ea024c00910c1003e007927d066e42a201dc0b714a2527c50e400f955642a493e80532ae601244c0805d2116161c1c7800b001200ec38282d5012a0944a618067001e227201dc0650092260402e861904a2002c37388ab0df222dc314804f1f5600ec037c6950d1e3dca01dc03b1e3609e48d0406586ae01267d98aab04a21864845805d001601241c680650e0a22ac318890280cb002416a85310b8630bc0c94049a4fa014c30c957304a2422c02e80490016002403282d50df2029423c90b902e2170c037815c814b00242c38251206a1fec1b3934c812b2dbc045c161032501be033800f0051019612885870e0a1b9445590350a62170c4368e6280bb002416182cf05a2012493e908b0b0e014c30c838f04a2002c55587070e0a16ac455845900ba2604312804f0c6e0cac123405da06a170c73f40578d9a15d2007c8b301562e7a005c00b001e012693e8ad50435003e0058047001e426430a91f3214e121c02b80490dfa486a02bc6f72435015629b887d036e24fc16e404995aa022c0049511074a232c0f282dd1bf6005614595cc801f002c0078ad51342368c005800f002a011c56a90a70bba176422289a1141a29dc367401583b6074c1be400f8016003c4d096532236121c024400f8016238402380730012015400a80570116064c1f5932705ba43cc2fa8375001e3bf41ad8fce80af015400592010b123a3c2e340558016011c2438057088e2f8c2ee90050e66232a00ac00900aa37fc023801f001600540d5804983ba414a00ac47d0012011c1f5800b2236429c2ee8193003e43cc0398009051a0b747a080a50a020dd400783470a1d003e45683fd0d5217b4095861b0845002e47080470012002c00a8025001e429c22280570c2a122c02495f500ab0a3447240498092015457a815505bd012600e800907d64c9c16e90f30b8e1d24123400f804a23840078049029201560998e7e8093002c00a800f00120cac16f400f804a005400588e1008e00240c995f507d602545ca951b090e0b7409985f5001d00f6118803c804b002c0238025214e08c4361803d86ee2b741be4025802a002ca9f86c50dd61b9c1189128802b08c44d09653004a121c023800b1f3e00243628c81187241e429b803d0df2005404088b9113a249c20a82d6802b00f437c8c3900920d2c00a90528093161c29b86ad1aad00f6362940507590096b2989a10016238421380250dfa04cc7d940258266161c0398025032643740be934d125e22b445883fd038a1aa468c8764804b161c29b8081004a52fc20a88d2804b165c86e400b8012002c16582d505a249f402388e1155632ccab9834d066e0d9c6c08f471ede3e5c19183992141002e845927d0c3209440238009004a002c01e808104d630e445c403d804a002c7b4804f2bea2bd2012d08b08fa49f402386191ed22384555826b0e0a0cdc2d58415032651e4280800f86ea3ea2005d08b24fa011c30c825100120a840058081155609acab9828d1139002e02386191ed249f45a18193066e51e408d4009804a002c007800905be288c207400f807a028c004800f039d00f6004802500160b645118816804b00943098acd0011005600a8246804b0094005937b007a526c004403d804a002c0048a2305ae194c30395ff0e36003c0c9851d017a46fc01e808901c500f6012800b0012288c141800f01d242da012c009001e20e40d2806480130094007964900aa012437e86f9004a0024007800b0036290c02e80bd09ba136c0c98b631146147467d8f8918423df46fb83a7007a3d8a02ec049004a137426d80090036008c02a86fd0df2003c69f8203150215a422c83a70d622672024c0250012003c0c9800b0092) (ReplayFast.packedGroup 6 0x3a541a9832506461a5474d814d1a660d1c26086a8835b39fc731821700fa09ec5528ea706da098c6ee8ea31ce606b41648e510732187470241ad9d4617ec0228d33006a08343838ac9106e3a5429f800f05561c1414181ac80fb09ec5528ea70cba184ca528acd1bba0b2c6998e511ce6026c1cc807c842f085c73f427b9c7a09e4651426786c20f7a10bc361071107ae0f58230823b0a0408e83010076094c16a815d00c601143758c00823b0e4c140830104ce00ec08e83991b4d0476133803b26660bf44a0811d04f60e647288e19042e392217ec03b274e55e2133c2810602099c3148e72850325f41d5803a842f18a430694a515a2085a133cdab1cb239b456893a51936047413d8e731c3a1834a52821784623c641de408f85ee39cc04782f91cee18a46d58e59042e34a408c816304362c2416f822b8c0e3c6210bce5913461a4473a408f9cb2326c0ae827b011e38720e9c85f0662328a0e7c6db1b0906fe14d800b0179016e2538114807700ec90b805a8257002406b8348807700ec0df81ce807700ec5aa805b025622442b641bf80e6074c095856d00b600ec5aa8185065d04ae0e9812b037e016c8c8807b021a073a0fac23b0b8d062e47d83ac807701cc004805b031607d403a832b073e035c90d83e1011619dc0e7803b01ce06b4a9f856d0e5e0f3a0c5c12b037e016c2c1818b0ada074c01d823b20a6035414f81b3042d00ee09581bf00b6073c01d955104cd062e02d8585031650246e290d8843308ec1d94217926e085a0c5c12b037e161402d81d30316085c14f905304762b640e7418b83a6109c2db812b037e016c2c1850d07d60354829823b039e454c0c588450fb2174c1c2901883a701d402d41ab9fc24dba0c5c5830ffe43ac36a9551231505a6391889306ed04ae09581690b0a016c391921b08e603520b4c18b02d1069622682968317069409cc723027256e20b4c05b16aa04ac0d283cf067a0f440b48595039d05a611d94248257520402d40eb80c6024202dc05b037e0694075821701df1c8c345812a81d7074c07781cf01d607d4140805b037e06941e18723067a29dc09583d10cc219ec6608979104615b4193869a81df074c02d91c7037d03ae02d80bf037d016e0e983c30e12016c075809501ba073c43184f5042e08145a590370cf6039c38781f7043103ae02d81d3078607d414080ef0a4a085c07589c50ad903ae0e981f500b60a040778525042e0bf40e78237037206942c683c30176041407583d112e208ac006944d011207e446f8b5503160f3a075c1d303ea16dc1e180bb00b60a040778525042e0bf40e78237037212940b481ab24be4c1cad1855b08aa114c07380eb0ede1f5411494eb099207e421385fd0cc623448a286df02fa200ca048b5485fb074c1e181b50fd213f42b6428183a6146c1e140ef83a607d438483c301de073c43181b50502305c2b689d908d205f4aab83ce8503074c0fa80ef0e12218c1fd81cf0786163402d84f5042e081490f874d16aa16cc14082fd182e15b217ecebd017601cc14b83a7009a361a140c1d3039e0f0c193856d118a4b0405d87f30ef648ec2ce87d7255103be06e81d280b7074c02d80dd03a60f0c0e780ef03ea305c17e40ef80b61c241fd886303a60f0c07782170a3a073c2bf8599089a2d2c81b867b05e648ec7bb83270ad903be0e981cf0e12218c1e1844f0a2603bc10c877f0f061f9442c935480b7016c608821680b714240e981a5078613a429081f5050215b417e81b9046e041408881bd045216b41928c0f00b62d54a2684a085fb074c2b685b702d206ac1e181cf118a487c91d87f30faa0024234842a8503074c1e183db0502305c0e7428183a60f0c19384e90a1206940dc8237020a04440de82290b5a016c2508507289a11345aa85792a162b4c43740f3808e0144601405b83a656cc11b81b904220bf417883031c8a0f2c6d4809d0012016c0798280866b01e428e833500090fde5778575012208fa1f7c20507de14121f5c44f0a2215fc3a740f781ee03ec44e43e7873e47a21f0c23b01fe05721e4c23b01fe034c0ae432f80120cac1e181d3047603fc0ae816501ae142406a832f03e90f0e2c883c301aa54421e2c591073e54421e1c5910b1a441c0df85c718220a7c10b40858012035c19d407f80fe02140dc80ff03010f061038574877b10141c581ee8773081414b43b381fe08ba1d7c2050a090eb606a85c6875308241378550874f02f4a158296874b43640078e2a822b08142804091822a02421d1c1151329023608a808c822704540894331822a36ca123c115048d064e08a833082cf059c0c9415f82be064a0b1c163032505960b28192848b09140c94087810e064a040c08103250e2e1c5819281af035c0c9432b8656064a1cfc52f03250a7e2948192828b05140c9415182a2064a0adc15b0325053e0a78192826f04dc0c94147828e064a0a9c153032505560aa8192828305040c9415782ae064a0acc159032505360a681928207040c0c940ff81fe064a11dc23b032504d609a819281f703ec0c941018202064a07ac0f503250336066819281a7034c0c941498292064a03fc07f03250216042819281ef03dc0c9413d827a064a0f1c1e103c5061e2de8186805b0a7c016439184aa2a521c6c5190b3d0a76170830481bf037c14e4387857e))))) (q (q (q (ReplayFast.packedGroup 6 0x8dc082858d01fa017c038800d0112237a038cba9037204144b8802902160ba4041820700e10476041802881fb08dc2bf80070f8a16b406e83a3022256cc1788507089a40fc43740218042004c9b7840681cb0a2c01d40df90be0cd2064c2e505b902c62e3802d0a3a23ea054c53d0b4a16a4058802880bf06e4082840500be55b40f7819b26de042c0ae405f83720414202808901064dbc4b88181005209345ce805e81470a3c32f408d8656001a03ec6fd128501de0dd83c080c30c6c01d405980120afc06b806680870efc01d403f8e46442a019c203017900c620b86810bd900be498806b022500b673e80610f161f1c3c4844b00b200cc71180311d2600bc6b18e9b10be00fc750835b15820f346ed8043005900fe0198e2300623a4c01f80610f161f1c302885f085e14fc3c29075005e358c7278bcf2c022b840168e71069a0392030c0590066388c0188e93005e358c643834d06b2376c3cd8e7c80b3001c0198e2300623a4c01f802f1ac6328474d82771c7618a485b85d11d3a3a8402c813e808b50ec34b404185b2137416b4031805e00cc00d8e9b005e00cc6b18e2311c20114650803100820b6474e85ff04be01663c29075005e00cc6b18e4f2746201c04e83971b5e0bbc74440419d362384650802f0066358c711800705a634c40208daf05d609dc71d40458066388c1ad83591d4242646ed4033801239f400382d11d3a0b3c698802f1c9e00cc7498e9b063e376c106813a8067001c0178e4f05a23a7432382cf1a62014c30c90a9294a0d846ed8fff1ce100be019802f1a622fd400382e5058e0b9c1958daf1d3a3a7c08b864519423a6c42f821d103a3a4a020c0e7022e057a019c0090586001a017c00700120b12016ce4f073239c2003c07d008201cc0308007005a09e471d812902ce1974022402d800e01dc0208061011a01cc05480a30cba118c019803a800f01dc0208061011a001c06f802d014600ec01789e100670dbc802402f805a028c020807700c2023418f8dd5005e01f471880590496001c72280df0cba123c693809b041a032472c835102de22b4130836f1cd2437456280330f42397c20f8734819301dc0208061011a0c7c6ea8bc706c25804456835d1cd1028e003808d008201841c98267266500b603b804100c2023418f8073000e037c03e82791c5e37440518e3f0cba0574691832501360834ae2802d0e820e5c83a8e3726e20c1c72040a380fa01dc0208061011a0c7c6e880071c5e037c33089e105420d341b783611d86390c7198e390bf615141cc86a50d761e7c562408d808201f472d82791c690106003804105b2028c03b8a2f2936082c5198e670d2a3aaa020c07710be032402080a300ee0c940a6940d01fa0502020c0c90146010403b8607178e396ca4d8e61023a089431c862523b603f457781db0119047606480770c0e028c003807d0a3a3c6409a8c52819301dc051811d10be001c7228d27013601dc16b80df043a086c72f8e61097203249b8940d1ccd032601c80071c8a026c06f87930f2e41c483e842d019218041068e692946375208ec077064a0474a06832502420506aa58e828243028c003807d02820c3208ec0770146217c07ec38b0461028e00380df00fa01dc64b80a319320c9464e831f191203f432e815d18de026c01a820d01821d0483a880b26e20e5c6538307193d03f664c807d00ee028c3068ca50d22427c653400780fa01dc00380a31722057407e8c9918de0ad41658ca505fe1a4465340fd800e01dc03e80a31722057407e8e311a460ad41658e3f05fe1a4472040fd84f20024003807700fa028c5c8815d01520bfc7338d2705963994322885f0522207472f40a981fa059a051cc3300c3018413b82791c35018603e8e171c61001e003800900ee0184051949b0152386c730811d10be087472f803f0c0a321c3c587c7085a314425c82cd1a4d04761a68359026607846ea40a980ee001c030949b04ea388c34986951c52503471340a3a312387a047c0a326dd018603e807700c2526c71d406180ee01f47188061281a1a4c720406180fa38c4022c6951c7d001e003806117960112030c07710be0892022c07717220114ae980070c1a02a4030805f17aa526c090406180ee024c030808e815301dc5c88045043604845ea80a902e2530a054c077000e2e446f58077043608745118e5b1d0239ec6ec8d2b1cfa17f4106894c80bf06540db81f0800f01dcae980451722183418f800703d60474113821b0242017c5ea80a9173a08c4204838b0b5a484c089411d808a04740ed806101250476306808fa3b63c62003cbc7000e2dd203ec077151201f403b862915a2047417b800905ea3974117808f05f209cc1858019106a227c4f58720823b047403b407d80ee01f408ed0c705b101f6192807705ee18a49d2807d10be035203ec95502c901de7318077023a38f403e80771c0239fc731811d1c7a0b5c5e884911d364e9431786931d49047613a8e24808705d40f08363008501f600482f500fa3a2c047c28b00760e54047407d80ee38049d282f50bca18c43178e8b05160d2c9958a1310c501de10b807d035a1974309811d01be0bdc03b411d859604720d6c07d042e223c18182f9050101f610b8e631cfe01f413d81ad056e3a8a13dce7f1cc6085c03e827b154a3a9c8548ea31ce6) (ReplayFast.packedGroup 6 0xcac0fd86c52aae4d6c0be80f7084e009404580b3248e083a040c0930106164401e80b70152020420d81af038102060a580d50126033428680a907d2020401e80b70236109434085350af623ec0d98a7d0abe109c0d2411b91220fa2066c0a9010616441f480b5007a02dc34c88ef0c421bb2054c14b010f035408d4081810605540a4808105420024039828b0296035405a80930106164401e8a77029a03c2040c14b0102021c041814902aa04f4039800901aa23ec05a809309d2164401e8249029a101c05480cc829b13a405b850d0efa1f7434c40cd858203347b590c706220c3460580f080f701ec2c08ae90399052e04980830b22144442f82311f52170c7d940f18462218c1fd8fa4819b08c47d440b5817e024c066844f0a22002406b839f016a00ec195828b14822c6c0a580f10555052e06b828b0542198416b8b1b0cde101c61a84e116f2061425184ab024a47e419f867b00524eac07d830c81e3002405cc0d7073e02e205ac00901ae0e7c05a80b9855a555a05ac00901ae0cac07880cd01720e7c05a82ab008e022a078c5d90bba19d40a540b9873e04aa05ac03d01061644049839f01ce02e405a40cd8012035c1cf80930106164401e80cd029a016401d832b0116039c05a840701e202e605c8427025503c607b83a881d32a5c07840b5816e106c0e080b503ee07fa05cc0b701721094513868101d21b8c46440b9909647f465b80b8829b0e7c08dc8fb0491033600480d7073e020c0aa80870102101c15f84e709c608d410e84ab00520b7c9478409206102e605b85770a92175a05ac0b708361c440e040938106164405b80930bc202d42e680b9038214d4081829f007a106c2bd8b0d0bf248ea05cc0b702060a7c906868b094e0fbc05c859a816b020c2c880b701261784004829f0dde0332049c083007a02dc05a8093029a0a7c004815f0e3a03360b18165029203342c287d10d8a555c9ad88bf0332117c6b2893d0b56498c344811b217a241a0b2c32b02060a7c04586c500164d6a0b1c29f01ae19dc8eb415f853e161404185910d8a555c9ad819903420ac40c88103127a1a14344815f249200ea0afc6c500121bac18e828b05f6046c01283bb0de60f8c1818b00829b02d401e80b70bbe538c4734093816a00f405b80930bbe17c431088e6812702d401e80b7053e040c04980090656022c05980d701a6050403d80050a2e1a645d584f08127040c14f808302aa052404988fb010e016c1d782050d12053414d927d2ade0b7a0a6d0b70eb20b7a049c08302aa0524203807302060a7c2c8803d02c600240b2809300323c3c6b28ed50b5616b432b867b0d1206140a6815f0cc20b7c1318f19171d06162038a41024a0d042fb415f816e00ec0a6815f0d2e06c4411882d2b52174c0c2416580121604039803d016e098412182d7051600ec0a6815f03620594282844d08ea1f2c3e995a90e7a06160e385d682cb1a2417c822b272d058e95684a723ba024a0afc0b7144e1a640c291ac829b02dc28b869909e212741a1414191f608141d34121849e00ea05ac7230dca443c05a40cf8d02033a07ac0b727b6057a041c009011900f6041803d028203d4004812101a608ec19580ff08c206f40b2802900fe020442f823120610486041823b02820024195812081eb002411d80f5019a0cac0b14141807a020c004832b028203345df4141810600f4004823b073e035414f832b08c2050450b80ff016e29c40cd85af010600f407f85b72a7e06b20a0c32b01a6090c1f0403d810600f41cf8009028205340c781ad87d208ec06a839f016e06b42b3858d0b7e08a42d7914911b906b611d94270076002419580d5053e0e7c05b910723aa06b40f581f10bce49ac2bb41f183fa02dc2dd86e10dc6059c25a85e083d702dc47793d90dd906b614f80d5073e08ec05b807f180605f449a819b8d96057e60886ec829b16149309321065603541cf8987138e0f220a0c08301fd00f604180090476414c2e580dd0dfa03fc195816301a60b5401e412181fe058a041c0090242020c0a088fb029a066c0af88ef09e21ec418d84f90075057e0a6815f02fa555c1f4415f8282066c28d815f084e4c840a683e882bf02ec91788510b6e02dc18d803b03fa45143ba87db29d613140af81668337053470883e8829b0484041853f029a23bc05a80830242053447787b103030c6c461803a829b053405d8181169e00ec0fe96090fdd06060a680bb0a3616d429a8141016e0c6c01d81fd2c4a1fbc3b787750d6640ac3ed882902de059c0888525040a1414280867b2562498a0b7c4a518ce0acc26441678fce179a0a6c141010605340e0831b0b7602dc2da8535007620cc0fe86e310a223443fe81c502bf128c08885da829b02dc04186ef05710506041833100f2037c0e9413b84de4d6a090c31b0106048409483e90af6025405f80b7007604ec0e09585106504ee0fe85b5057e160c0c281351ee2498a09ac4df0f6a138a094c26f2641048605f8083016e0c6c09092e30aed048605b808302424b8c4324121807603f63718d088107020c11b8006810708dc04187c50b5a064c07e80f301b20afc27240fd846e1f1401185ad12e20b8c33b8ad500360b3c5a34083837208dc08280b70106004c12882550cf200849b782dd0a360c543308ad507d215ec8cf40838372)) (q (ReplayFast.packedGroup 6 0x367a00fc01f1e86072a077c03d0b0a14dc3e881aa819300f4a73819d03be0efc01d86eb0e0203242774055815200f42c2853720a60e8c1df803b00aa539c9ad800b001e08e4073857506be0e92073c1d50e750156375803d26ce1614010801d0dfa039ca04800b001e0a540f781bb00a9039e01e93670dfa1bac004819d05b6032601e8537035502a601e8021001200942c8818b077e00ec19586eb05160bec05286fd13810296a73935b033a261a041c03d0b0a00849a581a302465022040d35d053100f60c78021016e00f449d86a90106146c054886908da0e342be80c90bda029404084170302091a064c0bb0a6a008405b897708460c6c01d81fd1a824514359876f0eea1f6c0b740a9807a020c05b80210d52063c06485ed01ce108c06e80a90a49039e010803d016e063c3548083019217b4052851b017607ec01080b7082e1cfc3a580092476487c95b87f30cfa19fc3ea83cd0dbe164c3d5866520ad032601080b70192108c1928318819300848e191670e4600ec40a80e2815300f404180b700421aa4607893a814b008400e80ee810702dc01080830b1a164488385c70316105c14f8c110bd9020e05b802112761aa40d3886908da020c052818b0476224421140a58a2e10a47078e0d0c160aba041c021016e035414f87cd0bd901de07a86ca807b48a41f440258b223e82010c009004a00f4054808300420d9412382bf168a032401182bf017e025447d9087217a0c949b280a51ed6037c03b80e7036e2724842802881cf0afc8ed82890ba24992052c2051696029463b40df9842308c3478c24819300840128083015200f41b28247064a02547c1851502520fa42bd80bf11f61b647b7883b03ca413c05e820501910336044811c816b15c40eb80bc8043020c00380210a12009419280b52341008605480df040a033404180070042075c0ee80b511f6039c194862315ca476a073c0a911f6037c10281be81bf033404180070042075c0ee8025064a02d405488fb06ea30847c191db065100860128325016a020c01083751ed9008605488fb040a02f414b860b0c7202a447d8205052e02f405a80cd02f2009404180070042189431184ff0b4a12b42e291db00ee0744014955706e22a341308196819b020c012803d019902d60418025007a02d4066c247000d02d605488fb15aa0fa40668723016a14941029511037e079435190bd26ca427c57281e8819b02a40128325010623ec2e481d91f1e30a47f19582816b00941ba857b064a1c8c36c883b209e03248ae80b50f61032601e80b70bbe4b042f340b5804a0c9457580de810702d404180c9019a063c213831507d2039c09c87230026550a073c57b0a6a00941ba803d016e50cc36c919f0d6620ec330902b0e0a401436e803b118a218c0b389592b461bb2066c083019a17cc162801a819b02a404a8083084e02d41f485b528661acc33b90b4819302a407b8083016a49f405482050a4a23ec0648141017a01341198051019a427c1d740cd804a00f417982e509fe0b742d285c70b8a091c31c8b8d08dd032693e89a1019a3d0406440cd840a149447d8501075e12b417385c715ea0b72041c0a911f6020c05b80cd01ce14941028297053603dc4778679011204f4149951103ba048209ec9d30a7a06dc0ca91db2a2204860f2832881ef0814292805b05e62d2a073c0cd0152009401e80b7024204e407386cb10ee0dd440286ec81cf02541a480d9858a0b3c00d40cd816a0c5401e80b701b210e406685df01bf00f405b871d004a04e4212857b25950336012851b062a033405488fb0a4a081414b829b00e6039ca8840d9862a033405488fb004a037c06c8525040a0a5c14d851b00e6039e0eb8ebd0eae20bc012851b040a149425883150d3e1a74330867b075e13fc7a082e50b4a3d1416e40d9862a009418c80b5016e036206fc315004a0c6405a80a9016e020406cc5f10e5615ec09c8c190bcd03360548083004a00f405b824708360c6404081c4816b4c840548083004a00f405b826f15aa091c20d88ef20a6084c29281c481530094054803d019a067c05a40cdaaae02a6012851d016e00f405484390af21c7403c8139084a27bc2ef80df0d320afc2908a8b255a001406c8090815303dc05480250a3a0afc2c6857f03f601e442f813d01ce0334290903718ee33cc62b92330ae215bc1fb40cd804a0c9442480790a3a02fc2bf81fb016e179c06682bf200a1acc1f283f0827b0c9403c851d099646ac3a6855d23f502a609e80f7004a02a406fcc0f07d102a601280a903f602dc09081390dda052406f81dd06f20f94199872c829302dc09081390dda15fc143413d8152217c73f40cd819a00ea090c0230cf103de012803d016903368a595a90f964412054c025007a02a405ac24700f2074a054c57f004a01e40549511000e142418a885f0db2328c42181e10ea62ccc6ee40a983ca037c0124093a55a163a041d48100490206292851b0059009600480b7016a0094041859111de00f434c814b010223ec56c924902421ec2012c5b70102002405a80930152009434086c52aae4d6c0be8427001e033405980f70cc2046e19582de81ef143425284c30fae209434b40cd8a1a12942db922f098a21443ef92350eee4912012c0930a1a12942db80810012052c06a80b50106164401e887f0322) (q (ReplayFast.packedGroup 6 0x331c3118cdf0d2a42dc6714107807202a207bcc83197e1e44672401980324efa07ac019275903be00c821e81db006446640e980322662073c0191175038e00c884e81c300642f740d98032199a064c0191159031e00c81608187006443540c18032030a05fc019131102ee00c82a4816f006440840ad80321fda054c0192185029600c87be81270064394408380320302000c0190001020600c863480ef0064535406f803229ba02dc0190a15016600c84ec80ab0064267404980321142013cbfb011500760e880ec802b23ec2c282aa8007000c15f801d00420d2419d9263004e006415f8003003a00844568009069242a400d828b0076475c00a83b7043e0e247d440218012036200ec02100060afc1879331063a00741b48019115a42a41c487328043006400a88ad00060afc00489c1064a0a2c01d804900aa1824570909f004200c202ac0191f060edc10f4049894e038434482ff0ba245e402d40319f5601bc018403d80322d2c10f4031a9123db200ac003057e002406b812b06560052013cae110be09ba010c0270265000e0108009007a012416490a906ae2b1ca51800300620252024c019115a00f4359802100120124290828b0076006428486d3108620a48d780bf076e21aa024c2bf0012035c08d4043880a1624155403d80320c3c36e831d007602b41cf80950a4222b41db8019099e0f1c31a4021857e006c01e9263018e0c3c374831d007602b4001800904d642a451580d70a42008201ec0950036000ca5194c5158e42a41ab8031803222b42e1875110be04cc70183511f2d008600c88ad057e006c063800904d642a419285d914561a3416783b710d624e479d401f851641a200ad0a905bd000e00e800306d20c741a24003ab9a00542c28009003e0a2c001401fa6ba51a200acb3d0006002400a4019807a012402180190042012415f8031003e002402a86ab0bd63b4c59e86c9160e000c30a8349058a31dc4a24055804200f400c8049006200741b48344806300f401d81fd003e006401080b701c60efc2dd86e3127614d42da805508da016442880770fd61f2425180810a4200c43854081816e008400f893b08da15f44348019057e00f401d81fd026901de05b8021003e00f401d8019077e24ec15f854b0a921acc21392630086137a02cc0b70042007c01e803b00320efc49d80090ee2408c074405580320f1405b8021003e00f401d83bf127616d429a82bf01c607f4004801d0af6010c06e842324ba061c46088cf09461acc049813521e605f4a17403d803e0064010831d0dd60afc01e80090516049400185ad298a2d1a024c0bf003100f600c801f00120084145831d167a000a00fc585003202fc00f85c5062e010a00fc01f0d82006401080bf057e161400486f7007a010c1458003010209aa021c0190a4202541cf80210076038c69788ce807b007c00c8021017e0afc00480b7007a31dca0484df025643940be84a3008600ec07188cf077e1b8c0e485150d02041c236925310a6160c03a855d25d5010e7ee8124807b414c01e80210032002402c831b051608b4123403d8042007400c826f0afe1104213801f0d6602fc05b803b01c60efc46083eb084617b4253811112ea140200fc021003202fc00e80b706d20c749ad813b2a1e012401d80e3084e0fac0bd83bf0bd900660048021016e00f400c86a9003e1ec402183bf00761bac18d828b01de1a6402a807d26b601dc0079053048e0e04199891e80ef01542e18019016e008435483bf007600f437582fb0b0a539c9ad83a50016003c028934d06be039c4c38239207501560218019016e008435483bf00760c6c34c801f007a1ec42c285c51b2a4b7c36593530a49010e05b801900421aa40218019007a02dc02a88ef0b22414c0c5829f00ed015600c80b706361a6400f80210f621aa40c1858319ed006601e8021016e0064083846d003e105c02a803b0636538c21140558042006400f80b7082e00f408384f308d9007e01e8021003a029200cc01f00aa006404140a58e4605a453b868706d5020e1df803b0dd600f42c2800900420074195828b05ae4d7400794090a72068c0ba8c008033015400f85b7007a16140048021003a1f441df803b0dd60bec052818b0106261c00c94090516435c60040a5807a161405283bf007602cc05b823b02a204dc05481c10836487c0d7923b1076071433d9103075d02a60c18583015221fc8f3877310a6083c0fc85a12c260cda054c1fb0ece462a052c24902a2441a02ac05501de1bac02140558a3602ec00f80210266073a00fc03d003e015414f859120a5015600f803d0b0a14dc05d851b00aa0efc01d86eb05f603bc05280a90b863644064854d03a207748ed8f1907710326a048d1b001e4aba054c6fd077e00ec375803d05f616140549409118e002c007817681531bac077800905b5029601e80c9014a149482940558a3602ec00f803d004200742c285370b92171444980c90a4a0ddc359857f077e1b4401d883d0dd64fbc3eb80ef0cc2131c6cf842723b60744a04401f807a002405483750176015406483bf00761bac14580ef003e01f637e807d05ba003ca04401f804200f435e86c1077e00ec37580ef00120a2c2c28537003a4fbc0a1961d003e4d142d883a11afa0d3c07a935d1a9d03d62c285370042007445781bb23b6) (ReplayFast.packedGroup 6 0x4118861900a6005400c803b007a025401b8039057e092404280c724c61acc369883b205656a4a038048806f00f41b2861900a60054000838f04a200dc16780d1048e0c9447494c31edd00de04a8249057e0d94128825906762a2c25484ab24c623b41018247126200dc312862b01c23ec201bc075064a160c01b403d90be186402982ab0d8a186402982ab0002006401d94e706ce00f4192833100f2336466683990586330a01ec61900a602e41554039873e08ec027403784fa1e3c36c403588e2155c23b40018c32014c01a83c500021864029804300320e3c128828306ca08fc10e80dd016a07940f381dd007200dc1c189010bee416432a82cf134d00e6192803b00ae18ac05b83fb018e2d2c7dc8c8501dd00de128803706f21ab448085f7095216c427180d108fd00de35382490d9d000630c805300860f1401c803d0002025405e8037008a49fa000c61900a6010c000403d90be014c1c78251012a3d140dd88e3036e00a4255833a80730f1430c8053008600641c7825100720b5416482cf09b2171406e805d0106186401d83c5064a019c02e803d1e6a0e5c196871507f500f61e2811f0079020e2d78033017a269c44a820518b100f61e283250c32094411e90bd116e00f45a58c8d01b1019e128816b199e32f43478399199a334466286af116d017628e86fe80730f1430c805300860174000c2ab00f200e4000405d8b56025419d4045a9460c3a01bd5c3061d006600c94310dd60e3c8c3825100a61864022801928621bac1c7918704a2014c01481bb0c32010c01b82ab040e3d1404a80bc808b033401acad50555006601a805d00321bac022832500f2217c66640358dd6014c30c82d1006a1bac022801880bb006419886eb008b2c9c015c24706c9006600c839f005500e6ae194a521b900de0298619008606ec7cd819f06de07ca015c0d7065600ac04540198032051c0a28006806b54fc155402b8032055c0ac80068033006406b838f0dd6099403340198b5a0212000c0190056339c022800105a20b0c1678ce3197e31d4323809b01d2337401c8cd5006e00d46458367215100e61a98399079a425412d4037808a006400082cf18ea0b4467182c3197e191c0158ce7013603a466e85fb0c8e017425880db20fe02fa000c02b19ce32b41ad8603008a00640418ce300723394322868f19c2337c0008cbf058a31d401b825f0f1a1ce433484b10ef203148f4805129cd00060418ce3007233943478cdf19c200ac6738cad06b6011400c831500022d645ae827f05ba02cc7618cdd190e1e143c480bb20ea112c25e84b30f220f34096839d07361d4c2d14039803200e40158ce70106338c656835b008a006417382f3197e320c1cb816d26f9020e0158ce7195a0d6c301804500320b1c1698cbf18ea00dc12f878520ea020c64180f705e244741cb8cda8107011400c82c7197e32b40158ce706b6180c1698c75006e097c3c290750136011400c82f3050a192467240458032064c000402b8056338201cc2f119b500ae67480450002337c28e88fb0b8a1bf4671868f281e339200cccc7064a00060008cbf0012020c01c8ce30596252c00c8c75000232fc004803919c60b2c6568083198e00ac672869319be33a437e8ce70c060d6c07a8c83028a327201cc0830072331a041c08319be056c64e4083800232fc00482c719c61a3c672809919c100e6348803919c900660048001197e0b3467182c5198e0b244a580990d223392000c0090002006401cc02b19c100660008ce1281e338401c8ce3000209fc00c82dd029e327200cc6230c8e29fc3068c751e32026c0748cdd0522006201cc00105a60b4463a8cad013600dc041874320c204fc673940f19c10006672800119be00e43478ce305a203ea01cc00119be0304672400199ca0274054827f18ea0b5c04d93710f2e41f40418001007212c4083409d84fe051c0a98c8301ee31d404e879720fa020c0008037007212c4656810799ba260467040fb995a0a8c19580c18d26331a05dc2a30f161e3483e8739017631d4169873719c50266173802b823600ac04c80a982a2327204cc325198d01162e18c9c8057331c63a802b19c60a8416f80450d2a337a022c60d0c460bfc6418119013201144c08cdd1e320302022c119008900ae01580a9190500ae07d8607198e31d431181190056011678c82448057331c63a82b500560464000874120ea1d0c8389061013203ec3038623008a32fc16b8981050a33742e780391e3210b2022c2b5020d00ae07d8661198e31d415a867b096202a4641802b0e864184022810790b632b401b813f19ce1bf46744045998e31d4258802b0e8241d404c8509056a2d645ae8cbf05ae202c4c0828507360e7466e864b097e0112054c60701f61934203862309ee3dac391874480570ad408380a919ba00ac8f440fb998e31d415a8cdf024e022c674830719b60ffc326830719b6337c17f88f501f6040c65f8f6b072e1c4c01d80e306fe0ec40298b788033337c08e8ce719be006467185fb024232b453f82e718ea1d7465f84bb0c8e2ef4000412199be339c00c8ce3057a0caa08ecce7024232b41ad811c824329fc63a82f318b9047628d8ce70032338c65682e7054e32fa00cc2e7001232fc16982d118ea32b404d80370c060d6c09f80190f16146c83e80ba8237)))) (q (q (ReplayFast.packedGroup 6 0xd3415f8009000e12c44398ecf13263df2018d5c30061007600084de800f00740108006807b0e4c01e403b8de200ea020c3f5007500fe1c980ec80730e4c05b4037a2ce00ea01ad0e1007500ce802803a8057551401d40278dd600ea003c015012a217c00383250b863e3a00ec095002a01e400e885f2b3e170c651401d857e009c01585c3012a1634004800d09ca169489f80730a4214241a393db0d6600743e2857f0da216e441d88f1243e239a00ec347002a0b7c121801d2b86024494888d6805700240068356804f02541988014803b000c1b98346802b0e7c00a400f801e09b200bc0090655005615f800901ae0cac005c4e7001e0b7a002c00b002a0014172800f0035002e00a800505ca009c006800f0016261c15486110c2a414c16e8c9529cd002e00a800505ca005c013832b001a003c00e8375001623ec305942b0a6e414c90d86390c4a26bc03582210226027c05580a715b60b7200ec8fb002a00141728027065600340078109021e044410285c50b8e4dbc12382dd2ade1bf40df94b1149e539a005c00b14b9001600e800d001e001477e8be50c1618e44d7802d1dc607641184005803a005c006802b0c1618e442f823d0c4a0874002827717f23c6c11881e9005900ae0078017001a007452e8fa9046216340f285c6803b005c00a832b001a14741d7802b00660c4c00e851507e60fe4077803b29b2239a019c00d002a0cac28e83af004e095414682c705c60b140198ffd11e64a3c1ba4033802a00ac195851d001a0ebc00e402b801a0054195851d075e003c07780dd01b200ac14594d30075005e00a832b001a003c17582e1002e14741d7802b80360dd200ec51d00560dd200bc01505c20ba412980270656003400e806301d6087401a80170075007600a82e105d2003400e803b006a182c3148f19001a005417482e1003a00ec01a82eb004e00cc31c40359f720e5c7aa403384a609c431880330ace101443d8a1301e1007600a801d00420054175800d003a001401a83af05c20ba41698253004e0cac0578037214e14dc10480330dea197c0334037802a00741698615200900d600a80790655007600a800d001e0b8416e8035001e0054170801d05b900d617580350655009e00a832b001a003c0268047004e0bac17082dd006a147412e83af06e900d600290c71b8e045c6c84027801a009c00a885f0482092412e832b006a146c3d88375075e044402d913b0f4900d60068027002a217c12085c50b8e182c31c8625047a0144026832b001e00d417782e505ba1bf437c804f006e00ec0c691db03d20884123403784621f041d84035802a0cac0068047000a01d4013885f048209242e2860b0c7201440268315001e0a4c62a80e1018603cc017803b05160b7461d86fd27861fd40b6402f990a031a013c01506560034007804714ba147412e8375040a23ec05e4015801a003c0088015008e00dc4064015801a00444d38035001e00542f2802f0c6618c401c80271296241c11881e900a5009e0068011004d00e6007853d0a6e283c02b402f801a003c4068027934e007615f800a802b003400889a7006a003c1da8015101a234c00e82310086076c01385370671009e2ba83f7047e500c4c381030a05007601a838904620784af985f7080e3b641f68f40802b003400889a7002a15bca9993a5120e009a00ac00f001a00d41da82530bee14ec00a806c8023003c006804b007e00d402e86290c4e1894008804102f60a3442f824104ba19dc16f80d7064a037c498802f00710046007800d007e017403288e10c4a189c314804b076a217c12085c700220a5481d801d0476164401c8137032e4bf4a73403986220c3414583fa803b14dc01c86fd0df2539c0b8801d033e24f412380670216009a008c00d001e00d402e806500ae429ca3892e70516004416f86fd009e01a41bd838880d317941a5406591c2219a02ec00d006a18e2025c5e9216e118201fd4b1001a00d400783b5112e00fa017c04d01ae005401740338c5200ca01bc04d008e0b5c17b8026806b184430589a6803f0bc4134401385da05fa006c0130b86003400f8291046239fa00bc8af066d004e006801f052208c47d9400d803e035404a829104720a0c10a800f001a005c9ed85c9006a07bc3a895570096185437e86bf28e6429c01b82dd00260a3c03285f680970034007801f042a0a0c1488095002e4f6c11c803503de1d44aab8c0301aa0c94284812f06f60174034829d00a60b7417482eb0cc2012c8cf80e707b215ec5134069801e007c1418291001a3ae202ec1b7009a1cc44719005019500d601a967521320e247cd94c125cd00d63d6846703da49ec03685d900b9005e29b85a71aee4264a2b8704801b007c14885c318ca170c00f80d5012a0a441418215001e273c7d981d9297e003400b806926de00d2033c04d26de0284257405d80a2074484c92e70d8e1ebc465405785b21cc416b4053860a0b5a027c98b06fa0322022d353104d00de0078a67007100d66cf8dcb022e340200fc00f006a299c005801f00720b7c16c80d307ce054401b403d815a012200fc00f006a299c3088987055e0044026805105ae539caab81970192007c6f640358a12109c1958079207e00d201cc2df05b201340474037901a0be4447400f801e42a200cc1b900be0ef2007c00f0003) (q (ReplayFast.packedGroup 5 0x46426800b8022004c0058015001200b40069663004e28b40ce853701ca003c9b3801d00450056008801318be15ec01a8c190091004e00380588023001c02c80a525be1ffc00880c915aa54ec62f4011800e016450a80a4801f001c02c858d0b22062c2e38c11053e0202005c0030a2e095c00d4007800e538c0244005820200142d6829f2a4607d2003d3d900c1001614f810118fe07d2001c00f000a001c000818b2afa002c881883b2056000a003c005003208ea002c007000200440098005008244ec00540118b2254440c593db053e002c6088010800b025c3c1885907aa00547f69197019204e400540018056006400080050642542c3db87b90ffe20a4369869f0d661984adc802f006500767f080208003010c002858d0012084411b8037284a03740188191001a00e403780010af61ae435980c90db2210c81e88291056007200fc8fb0a4a007a021c0430642454c42387bd00561002020d5b914ee1c8c30780408087010c0d4803b0382010c190806122a20802021c321190a00aca8587b70ffe479c369960903810076190869f0cc2007487987c480031634369883d076e408c06485c90e46064443f800b00de15eca8192db02fa0004601808900e100e66bf830880630024a0386e30b8e214c42a8d09158600343ff88290a4a15ec36986b70d664d6c03b402b87a20f4c0158061067a088a00fc205003d00661908019002a0cf41e8818880330064190800b000e32140304019864200648a8800a803306d41908a770e460aec89980408003000400c4023800201f2010c00126dd007e00081be803b000402f401b8002038a00ac0011031004e00088ee8023000407c400f8002016a005c0010f61001e00087a4800b00040028375000e091c38f80010a36001c477805b064e45ec3d840078002146c00282370f4a001c3d880012276016a003c0010a3a146c02d832706ea1424000805b0d16511c1d740058a1202c2001d40700c1000615f8007000200841a48009001e0b74173800480030afc0018009000e00540058b4501a200444d3801d0e0a43cc99880010036004c1c888d3101a007c1b281e5048d007e15f801d002a00240038705000600449988001134e004c28e9396803b007415f80070022269c0118003002a23b4316801f233623ec14d401f857e001c00889a70046000c00e88ed0c5e22f436280090002015c00f80e500722afa00ec2bf0006002400384a9003a0d52008c023000600443118031210e23b2018c2bf0046001c3828131070d00460048007057e000c5a280150022137c93184a70062006c072885f064a010c28a80ef14ee321447340438006) (ReplayFast.packedGroup 4 0x5c01c40038002002c2c880350316544414f80270006239c006c061002a03f2001c0090372002c2c89511001a00940c5858d0046304433d8191065603fc082807f043240cc0de815d02e607bc2d485ad0b5e034c0be80290006078c037935b16fa1bf4051402780161644a88829f031621fc60888f0803f007c0174001801600042c680330075000601b800b00020a7c01d85910012002c0464023802e009c3f08823004500ee01b8017006a00ea000c017006a002c00085c70b2200ee0e08039838a007c0674037806a002c0c585910056070201ac00b010e002c3918025035229dc16086e505761c6433d8661002e011434b4033853e0002003d165000d000e3e6800280635114003402faa0a001a015d13b000d009e94480028047551c00340219042001a00fc4a500050076191800680370f6400340198a1a000a00bc517000500561eb800680270f7400340118802001a000c0070002004400b800e8023040c08a83ef003e0a4ca0685d124c5003e42f8003000e145c1918f8280170004003c00b000e015404982b88017001c02a8093007604e401f80c8800f002c384800700b2003c11b803d014a49cc005800f000e0164052878310b25162007c003001e146c38480111046004c06191ae8027004441d800700b216342e391030a49))) (q (ReplayFast.packedGroup 2 0x260058032800f002c00480070656003c42f85c30041001e002800b0002005cabe887f036200b414f807b11cd00160058001021a08ec002957d000e301c47340078016003408640038002000c0d98011000e00c43d994cb02fa1acc89584130191000e0e1800180060004100800b006a08ec0c581c1000a) (q (ReplayFast.packedGroup 1 0x260028009005623c400c801e8003160c0004007800e00341244007800e002c06a400d91f6001e00480050002001c8a9883b0ffe1f8c47880132881) (ReplayFast.packedGroup 0 0x1d000a0004001400580360024003800510fd)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36214 : (runProg 6 (evenMask 217) (s36214,get4 s36214 0) p36214).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 51] [40] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 54] [40] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6687 := (m.poolC false [51, 63] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h20 h27 h30 h56 h60 h64 h78 h84 h87 h91 h112 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u28 := (R u60 (R u27 (R u20 Z1422 20) 27) 60)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u112 (R u109 Z2358 109) 112) 126)
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u60 (R u56 (R u20 Z2646 20) 56) 60)
  have u59 := (R u60 (R u43 (R u27 Z3009 27) 43) 60)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s36214 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3733,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u109 Z657 109),Z5013,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z6394,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2530 49),(R Z7247 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z174,Z4078,Z174,Z174⟩,⟨(R Z1063 u23 23),Z5236,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1873,Z6736,Z1873,Z1873⟩,⟨(R u56 Z2795 56),(R (R Z7358 u16 16) u28 28),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z335,Z4516,Z335,Z335⟩,⟨(R u87 Z1191 87),Z5617,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R Z2044 u111 111),(R (R Z6877 u52 52) u64 64),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u126 (R (R Z3207 u94 94) u110 110) 126),(R Z7478 u64 64),(R u126 (R (R Z3207 u94 94) u110 110) 126),(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩⟩,⟨⟨Z469,Z4827,Z469,Z469⟩,⟨(R (R (R u27 Z1382 27) u28 28) u59 59),(R Z6062 u28 28),(R (R (R u27 Z1382 27) u28 28) u59 59),(R (R (R u27 Z1382 27) u28 28) u59 59)⟩,⟨(R u43 Z2251 43),(R (R Z6996 u28 28) u52 52),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3465,Z7669,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3823,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z755,(R Z5064 u78 78),Z755,Z755⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6470,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2591 49),(R Z7299 u16 16),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4145 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1099,Z5271,Z1099,Z1099⟩,⟨Z1889,(R Z6773 u16 16),Z1889,Z1889⟩,⟨Z2893,(R Z7386 u16 16),Z2893,Z2893⟩⟩,⟨⟨Z363,Z4565,Z363,Z363⟩,⟨(R u20 Z1218 20),Z5731,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u112 Z2077 112),(R Z6917 u16 16),(R u112 Z2077 112),(R u112 Z2077 112)⟩,⟨(R Z3263 u111 111),(R (R Z7530 u28 28) u64 64),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z505,Z4868,Z505,Z505⟩,⟨Z1504,(R Z6150 u52 52),Z1504,Z1504⟩,⟨(R u45 Z2311 45),(R Z7033 u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3560,(R Z7711 u64 64),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3861,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u112 Z821 112),(R Z5119 u78 78),(R u112 Z821 112),(R u112 Z821 112)⟩,⟨Z1775,(R (R Z6550 u28 28) u52 52),Z1775,Z1775⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),(R Z7317 u16 16),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z268,Z4193,Z268,Z268⟩,⟨(R u30 Z1115 30),Z5437,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z1962,Z6812,Z1962,Z1962⟩,⟨(R u126 Z2989 126),(R Z7418 u52 52),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z386,Z4736,Z386,Z386⟩,⟨Z1287,Z5806,Z1287,Z1287⟩,⟨Z2170,Z6935,Z2170,Z2170⟩,⟨Z3372,(R Z7583 u52 52),Z3372,Z3372⟩⟩,⟨⟨(R Z559 u91 91),(R Z4915 u78 78),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u30 Z1527 30),(R Z6230 u64 64),(R u30 Z1527 30),(R u30 Z1527 30)⟩,⟨(R u112 Z2480 112),(R Z7117 u64 64),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3632,(R Z7818 u52 52),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3980 u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z926,(R Z5159 u78 78),Z926,Z926⟩,⟨(R u107 Z1830 107),(R Z6682 u52 52),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2734,(R Z7337 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R Z297 u78 78),Z4326,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u87 Z1175 87),Z5481,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R Z1991 u110 110),(R (R Z6843 u28 28) u52 52),(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨(R u45 Z3119 45),(R Z7443 u64 64),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z402,(R Z4762 u78 78),Z402,Z402⟩,⟨Z1335,Z6002,Z1335,Z1335⟩,⟨(R u107 Z2226 107),Z6967,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3420,(R Z7631 u64 64),Z3420,Z3420⟩⟩,⟨⟨Z605,Z4959,Z605,Z605⟩,⟨(R u27 Z1585 27),Z6318,(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R u113 Z2510 113),(R (R Z7187 u16 16) u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3741,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u109 Z664 109),Z5022,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1659,(R Z6410 u28 28),Z1659,Z1659⟩,⟨(R u113 Z2550 113),(R Z7267 u52 52),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z182,Z4088,Z182,Z182⟩,⟨(R Z1068 u23 23),Z5240,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1877,(R Z6748 u16 16),Z1877,Z1877⟩,⟨(R u87 Z2832 87),(R Z7371 u16 16),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u87 Z342 87),Z4528,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u87 Z1195 87),Z5631,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2049,Z6889,Z2049,Z2049⟩,⟨Z3211,(R Z7485 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z477,Z4831,Z477,Z477⟩,⟨(R (R (R Z1461 u84 84) u91 91) u124 124),Z6086,(R (R (R Z1461 u84 84) u91 91) u124 124),(R (R (R Z1461 u84 84) u91 91) u124 124)⟩,⟨(R u107 Z2272 107),(R Z7011 u52 52),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3493,Z7676,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3829,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z772 u111 111),(R Z5072 u78 78),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1742,(R Z6490 u64 64),Z1742,Z1742⟩,⟨(R u113 Z2605 113),(R Z7304 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4150 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u30 Z1103 30),Z5284,(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨(R u109 Z1924 109),(R (R Z6778 u16 16) u64 64),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2924 113),(R (R (R Z7391 u16 16) u52 52) u64 64),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z372,Z4586,Z372,Z372⟩,⟨(R u87 Z1229 87),Z5753,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u112 Z2084 112),(R Z6921 u16 16),(R u112 Z2084 112),(R u112 Z2084 112)⟩,⟨(R u126 (R u112 Z3306 112) 126),(R Z7557 u52 52),(R u126 (R u112 Z3306 112) 126),(R u126 (R u112 Z3306 112) 126)⟩⟩,⟨⟨Z509,Z4876,Z509,Z509⟩,⟨Z1510,Z6178,Z1510,Z1510⟩,⟨(R u109 Z2324 109),(R Z7056 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3598,(R (R Z7754 u28 28) u52 52),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3866,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5139 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1781,Z6606,Z1781,Z1781⟩,⟨(R u49 Z2694 49),(R (R Z7322 u16 16) u28 28),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z272,Z4210,Z272,Z272⟩,⟨Z1127,Z5457,Z1127,Z1127⟩,⟨Z1967,Z6821,Z1967,Z1967⟩,⟨(R Z2996 u124 124),(R Z7424 u28 28),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z390,Z4742,Z390,Z390⟩,⟨Z1305,Z5954,Z1305,Z1305⟩,⟨Z2177,(R Z6941 u52 52),Z2177,Z2177⟩,⟨Z3380,(R Z7593 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4926,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u30 Z1536 30),(R Z6250 u16 16),(R u30 Z1536 30),(R u30 Z1536 30)⟩,⟨(R u112 (R (R Z2484 u110 110) u111 111) 112),Z7160,(R u112 (R (R Z2484 u110 110) u111 111) 112),(R u112 (R (R Z2484 u110 110) u111 111) 112)⟩,⟨Z3641,(R Z7829 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4008,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z932 u84 84),(R Z5171 u78 78),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1844,Z6694,Z1844,Z1844⟩,⟨(R Z2759 u62 62),(R Z7341 u16 16),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z302,Z4346,Z302,Z302⟩,⟨(R u87 Z1179 87),Z5493,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1996,(R (R Z6847 u28 28) u64 64),Z1996,Z1996⟩,⟨(R u126 (R u109 Z3139 109) 126),(R Z7450 u28 28),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨Z406,Z4773,Z406,Z406⟩,⟨Z1342,(R Z6009 u52 52),Z1342,Z1342⟩,⟨(R u107 Z2232 107),(R Z6972 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3436,(R Z7642 u64 64),Z3436,Z3436⟩⟩,⟨⟨Z610,Z4981,Z610,Z610⟩,⟨Z1601,Z6334,Z1601,Z1601⟩,⟨(R u113 Z2514 113),Z7196,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3769,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z724,Z5035,Z724,Z724⟩,⟨Z1670,(R Z6430 u52 52),Z1670,Z1670⟩,⟨(R u113 Z2554 113),Z7280,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z190 u84 84),Z4100,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1076,Z5259,Z1076,Z1076⟩,⟨Z1881,(R Z6763 u64 64),Z1881,Z1881⟩,⟨(R u56 Z2844 56),(R (R Z7376 u16 16) u64 64),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u87 Z346 87),Z4554,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1199 87),Z5709,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u56 Z2055 56),Z6898,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R Z3237 u59 59),(R Z7496 u52 52),(R Z3237 u59 59),(R Z3237 u59 59)⟩⟩,⟨⟨Z484,Z4851,Z484,Z484⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z6098 u64 64),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u45 Z2299 45),(R Z7022 u52 52),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3517,Z7683,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3842,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z776 u111 111),(R Z5093 u78 78),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1756,Z6510,Z1756,Z1756⟩,⟨(R u113 Z2616 113),(R Z7308 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z244,(R Z4158 u78 78),Z244,Z244⟩,⟨Z1107,Z5292,Z1107,Z1107⟩,⟨Z1943,(R Z6788 u52 52),Z1943,Z1943⟩,⟨Z2942,Z7398,Z2942,Z2942⟩⟩,⟨⟨(R Z378 u16 16),Z4600,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R (R Z1253 u84 84) u120 120),Z5761,(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R u112 Z2093 112),(R Z6926 u16 16),(R u112 Z2093 112),(R u112 Z2093 112)⟩,⟨Z3322,Z7570,Z3322,Z3322⟩⟩,⟨⟨(R u43 Z519 43),(R Z4904 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1516 u94 94),(R Z6194 u28 28),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R Z7063 u16 16) u52 52),(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,⟨Z3613,(R (R Z7760 u28 28) u52 52),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3882,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5147 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u43 Z1792 43),Z6630,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2713 113),(R (R Z7327 u16 16) u52 52),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z283,Z4220,Z283,Z283⟩,⟨Z1134,Z5465,Z1134,Z1134⟩,⟨Z1975,Z6826,Z1975,Z1975⟩,⟨(R (R u60 (R (R Z3073 u52 52) u59 59) 60) u64 64),(R Z7429 u52 52),(R (R u60 (R (R Z3073 u52 52) u59 59) 60) u64 64),(R (R u60 (R (R Z3073 u52 52) u59 59) 60) u64 64)⟩⟩,⟨⟨Z394,Z4750,Z394,Z394⟩,⟨(R u30 Z1313 30),Z5974,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R Z2203 u110 110),(R Z6954 u52 52),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z3394,(R Z7611 u64 64),Z3394,Z3394⟩⟩,⟨⟨Z592,Z4930,Z592,Z592⟩,⟨Z1572,(R (R Z6274 u16 16) u52 52),Z1572,Z1572⟩,⟨(R u49 Z2492 49),(R Z7174 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3656,(R (R Z7836 u52 52) u64 64),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z139,Z4020,Z139,Z139⟩,⟨(R u87 Z981 87),Z5209,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R Z1860 u52 52),Z6718,(R Z1860 u52 52),(R Z1860 u52 52)⟩,⟨(R u126 Z2777 126),(R Z7347 u16 16),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R Z321 u23 23),Z4429,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u87 Z1183 87),Z5600,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2020,(R Z6864 u52 52),Z2020,Z2020⟩,⟨(R u109 Z3147 109),Z7464,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u65 Z434 65),Z4800,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1349,(R Z6026 u64 64),Z1349,Z1349⟩,⟨(R u107 Z2239 107),(R Z6977 u52 52),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3452,(R Z7648 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z614,Z4990,Z614,Z614⟩,⟨Z1608,Z6358,Z1608,Z1608⟩,⟨(R u113 Z2518 113),Z7215,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3810,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z749 u16 16),(R Z5058 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1674 u94 94),(R Z6446 u64 64),(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R u113 Z2558 113),(R Z7294 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4130 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1095,Z5267,Z1095,Z1095⟩,⟨Z1885,(R Z6767 u16 16),Z1885,Z1885⟩,⟨(R u56 (R Z2863 u52 52) 56),(R (R Z7382 u16 16) u64 64),(R u56 (R Z2863 u52 52) 56),(R u56 (R Z2863 u52 52) 56)⟩⟩,⟨⟨Z356,Z4561,Z356,Z356⟩,⟨(R u56 (R u20 Z1214 20) 56),Z5719,(R u56 (R u20 Z1214 20) 56),(R u56 (R u20 Z1214 20) 56)⟩,⟨Z2062,Z6905,Z2062,Z2062⟩,⟨(R Z3258 u111 111),(R Z7517 u52 52),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z495,Z4860,Z495,Z495⟩,⟨(R u30 Z1471 30),Z6114,(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u45 Z2307 45),(R Z7027 u52 52),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3525,(R Z7694 u28 28),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3854,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z811,(R Z5101 u78 78),Z811,Z811⟩,⟨Z1771,Z6526,Z1771,Z1771⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R Z7313 u16 16),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z261,(R Z4166 u78 78),Z261,Z261⟩,⟨Z1111,Z5433,Z1111,Z1111⟩,⟨Z1956,(R Z6801 u52 52),Z1956,Z1956⟩,⟨(R u60 Z2962 60),Z7412,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z382,Z4672,Z382,Z382⟩,⟨(R u27 Z1266 27),Z5773,(R u27 Z1266 27),(R u27 Z1266 27)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6930 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3328,Z7574,Z3328,Z3328⟩⟩,⟨⟨(R u107 Z545 107),(R Z4911 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u30 Z1521 30),(R Z6214 u52 52),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7108 u28 28),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3617,(R Z7803 u52 52),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3886,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z883,(R Z5151 u78 78),Z883,Z883⟩,⟨(R u107 Z1818 107),Z6658,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2720 113),(R Z7332 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z292,Z4232,Z292,Z292⟩,⟨(R Z1143 u94 94),Z5473,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1982,(R Z6834 u52 52),Z1982,Z1982⟩,⟨(R (R u60 (R (R (R Z3077 u28 28) u52 52) u59 59) 60) u64 64),(R Z7434 u28 28),(R (R u60 (R (R (R Z3077 u28 28) u52 52) u59 59) 60) u64 64),(R (R u60 (R (R (R Z3077 u28 28) u52 52) u59 59) 60) u64 64)⟩⟩,⟨⟨Z398,(R Z4757 u78 78),Z398,Z398⟩,⟨(R u30 Z1324 30),(R Z5989 u28 28),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u43 Z2214 43),Z6963,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3412,(R Z7622 u64 64),Z3412,Z3412⟩⟩,⟨⟨Z597,Z4955,Z597,Z597⟩,⟨(R u27 Z1578 27),Z6298,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u113 Z2506 113),(R (R Z7178 u16 16) u28 28),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3674,(R Z7850 u64 64),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4050 u78 78),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u20 Z995 20),Z5214,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1864,(R Z6726 u52 52),Z1864,Z1864⟩,⟨(R Z2783 u120 120),(R Z7351 u16 16),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z331,Z4444,Z331,Z331⟩,⟨(R u87 Z1187 87),Z5609,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2034,Z6872,Z2034,Z2034⟩,⟨(R u126 Z3186 126),Z7470,(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨(R u65 Z449 65),Z4805,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1356 u94 94),Z6046,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u43 Z2244 43),(R Z6981 u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3460,(R Z7662 u52 52),Z3460,Z3460⟩⟩,⟨⟨Z618,Z5005,Z618,Z618⟩,⟨(R u87 Z1618 87),Z6378,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨Z2522,Z7234,Z2522,Z2522⟩,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3735,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u109 Z659 109),Z5014,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1656,(R Z6398 u64 64),Z1656,Z1656⟩,⟨(R u49 Z2531 49),(R (R Z7252 u28 28) u52 52),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z176,Z4080,Z176,Z176⟩,⟨(R Z1064 u23 23),Z5237,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1874,(R Z6738 u28 28),Z1874,Z1874⟩,⟨(R u87 Z2828 87),(R (R Z7359 u16 16) u28 28),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u87 Z336 87),Z4520,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1192 87),Z5618,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R Z2046 u111 111),(R Z6880 u64 64),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u126 (R (R Z3208 u94 94) u110 110) 126),(R Z7479 u52 52),(R u126 (R (R Z3208 u94 94) u110 110) 126),(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩⟩,⟨⟨Z471,Z4828,Z471,Z471⟩,⟨(R (R (R u27 Z1383 27) u28 28) u59 59),Z6074,(R (R (R u27 Z1383 27) u28 28) u59 59),(R (R (R u27 Z1383 27) u28 28) u59 59)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R Z6997 u28 28),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨Z3467,(R Z7673 u52 52),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3826,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z756,(R Z5065 u78 78),Z756,Z756⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6478,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2602 113),(R Z7301 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4146 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u30 Z1100 30),Z5276,(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z1890,(R (R Z6774 u16 16) u52 52),Z1890,Z1890⟩,⟨(R u49 Z2898 49),(R (R Z7388 u16 16) u52 52),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z365,Z4566,Z365,Z365⟩,⟨(R u56 (R u20 Z1219 20) 56),Z5732,(R u56 (R u20 Z1219 20) 56),(R u56 (R u20 Z1219 20) 56)⟩,⟨Z2079,(R Z6918 u16 16),Z2079,Z2079⟩,⟨(R u126 (R u112 Z3293 112) 126),(R Z7541 u52 52),(R u126 (R u112 Z3293 112) 126),(R u126 (R u112 Z3293 112) 126)⟩⟩,⟨⟨(R Z506 u78 78),Z4869,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1506,Z6158,Z1506,Z1506⟩,⟨(R u45 Z2312 45),(R Z7035 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3572,(R Z7732 u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3862,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u112 Z822 112),(R Z5120 u78 78),(R u112 Z822 112),(R u112 Z822 112)⟩,⟨Z1778,(R Z6554 u28 28),Z1778,Z1778⟩,⟨Z2681,(R Z7318 u16 16),Z2681,Z2681⟩⟩,⟨⟨Z269,Z4195,Z269,Z269⟩,⟨Z1122,Z5454,Z1122,Z1122⟩,⟨Z1964,(R Z6813 u52 52),Z1964,Z1964⟩,⟨(R u126 Z2990 126),Z7419,(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z387,Z4738,Z387,Z387⟩,⟨(R Z1301 u91 91),Z5817,(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨Z2173,(R Z6936 u28 28),Z2173,Z2173⟩,⟨Z3375,(R Z7587 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z565,(R Z4920 u78 78),Z565,Z565⟩,⟨(R u30 Z1530 30),(R Z6234 u16 16),(R u30 Z1530 30),(R u30 Z1530 30)⟩,⟨(R u112 Z2481 112),(R Z7131 u28 28),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3635,Z7819,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3984,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z927,(R Z5164 u78 78),Z927,Z927⟩,⟨Z1833,(R (R Z6685 u52 52) u64 64),Z1833,Z1833⟩,⟨(R u56 Z2737 56),(R (R Z7338 u16 16) u52 52),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R Z298 u78 78),Z4328,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u87 Z1176 87),Z5482,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R Z1993 u110 110),(R Z6844 u28 28),(R Z1993 u110 110),(R Z1993 u110 110)⟩,⟨(R u45 Z3121 45),(R Z7447 u28 28),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z403,(R Z4767 u78 78),Z403,Z403⟩,⟨Z1336,Z6005,Z1336,Z1336⟩,⟨(R u107 Z2228 107),Z6968,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3432,Z7637,Z3432,Z3432⟩⟩,⟨⟨Z607,Z4960,Z607,Z607⟩,⟨Z1588,Z6322,Z1588,Z1588⟩,⟨(R u113 Z2511 113),Z7190,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3756,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z665 u78 78),Z5023,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1660,Z6418,Z1660,Z1660⟩,⟨(R u113 Z2551 113),(R Z7271 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z185,Z4090,Z185,Z185⟩,⟨(R u87 Z1070 87),Z5241,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1878,(R Z6754 u28 28),Z1878,Z1878⟩,⟨(R u87 Z2833 87),(R (R Z7372 u16 16) u52 52),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u87 Z343 87),Z4532,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1196 87),Z5637,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2050,(R Z6891 u28 28),Z2050,Z2050⟩,⟨(R (R Z3232 u59 59) u64 64),(R Z7487 u64 64),(R (R Z3232 u59 59) u64 64),(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨Z478,Z4832,Z478,Z478⟩,⟨(R (R Z1462 u91 91) u124 124),Z6089,(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u112 (R u107 Z2273 107) 112),Z7012,(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩,⟨Z3495,(R Z7678 u52 52),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z35,Z3830,Z35,Z35⟩,⟨(R Z773 u111 111),(R Z5089 u78 78),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1743,(R Z6494 u28 28),Z1743,Z1743⟩,⟨(R u113 Z2612 113),(R Z7305 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4152 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u30 Z1104 30),Z5285,(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨(R u109 Z1925 109),Z6781,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2928 113),(R Z7392 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z375 u16 16),Z4588,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u87 Z1230 87),Z5754,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R u112 Z2086 112),(R (R Z6922 u16 16) u28 28),(R u112 Z2086 112),(R u112 Z2086 112)⟩,⟨Z3317,(R Z7558 u52 52),Z3317,Z3317⟩⟩,⟨⟨(R Z510 u78 78),Z4882,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1513 u94 94),Z6182,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2325 109),(R Z7057 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3601,(R Z7755 u28 28),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5140 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1782,(R Z6610 u52 52),Z1782,Z1782⟩,⟨(R u49 Z2700 49),(R Z7324 u16 16),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z273,Z4212,Z273,Z273⟩,⟨Z1128,Z5458,Z1128,Z1128⟩,⟨Z1969,Z6823,Z1969,Z1969⟩,⟨(R u107 Z3037 107),Z7426,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z391,Z4743,Z391,Z391⟩,⟨(R Z1306 u91 91),Z5962,(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨Z2178,Z6942,Z2178,Z2178⟩,⟨Z3388,(R Z7594 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R Z589 u28 28),Z4927,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u30 Z1540 30),(R (R Z6254 u16 16) u28 28),(R u30 Z1540 30),(R u30 Z1540 30)⟩,⟨(R u112 (R (R Z2485 u110 110) u111 111) 112),(R (R Z7166 u52 52) u64 64),(R u112 (R (R Z2485 u110 110) u111 111) 112),(R u112 (R (R Z2485 u110 110) u111 111) 112)⟩,⟨Z3652,(R Z7833 u52 52),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4010,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z933 u84 84),(R Z5172 u78 78),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1850,Z6702,Z1850,Z1850⟩,⟨(R u126 Z2768 126),(R (R Z7342 u16 16) u64 64),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z304,Z4348,Z304,Z304⟩,⟨(R u87 Z1180 87),Z5498,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2006,Z6857,Z2006,Z2006⟩,⟨(R u126 (R u109 Z3141 109) 126),(R Z7451 u28 28),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨(R u1 Z408 1),Z4774,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1343,(R Z6010 u52 52),Z1343,Z1343⟩,⟨(R u107 Z2233 107),Z6974,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3437,(R Z7644 u28 28),Z3437,Z3437⟩⟩,⟨⟨Z611,Z4982,Z611,Z611⟩,⟨Z1602,Z6338,Z1602,Z1602⟩,⟨(R u113 Z2515 113),Z7200,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3771,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z746 u16 16),Z5036,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1671,Z6434,Z1671,Z1671⟩,⟨(R u113 Z2555 113),(R (R Z7286 u52 52) u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z191 u84 84),Z4120,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u87 Z1082 87),Z5260,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1882,(R Z6764 u16 16),Z1882,Z1882⟩,⟨(R u56 Z2850 56),(R Z7377 u16 16),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z348,Z4556,Z348,Z348⟩,⟨(R u87 Z1200 87),Z5710,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2056,(R Z6900 u64 64),Z2056,Z2056⟩,⟨Z3239,Z7506,Z3239,Z3239⟩⟩,⟨⟨Z485,Z4853,Z485,Z485⟩,⟨Z1466,Z6102,Z1466,Z1466⟩,⟨(R u45 Z2300 45),Z7023,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3521,(R Z7684 u64 64),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3845,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z808,(R Z5094 u78 78),Z808,Z808⟩,⟨Z1768,(R Z6514 u52 52),Z1768,Z1768⟩,⟨(R u113 Z2617 113),(R Z7309 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z247,(R Z4160 u78 78),Z247,Z247⟩,⟨Z1108,Z5297,Z1108,Z1108⟩,⟨Z1949,Z6789,Z1949,Z1949⟩,⟨Z2946,(R Z7406 u52 52),Z2946,Z2946⟩⟩,⟨⟨(R Z379 u16 16),Z4620,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1254,Z5762,Z1254,Z1254⟩,⟨(R Z2098 u120 120),(R (R Z6927 u16 16) u52 52),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z3324,Z7571,Z3324,Z3324⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R Z4906 u78 78),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R Z1517 u94 94),Z6202,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2334 45),(R Z7065 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3614,(R (R (R Z7762 u28 28) u52 52) u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3883,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5148 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u43 Z1801 43),(R Z6634 u52 52),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2714 113),(R Z7328 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z285,Z4224,Z285,Z285⟩,⟨Z1137,Z5466,Z1137,Z1137⟩,⟨Z1976,(R Z6828 u64 64),Z1976,Z1976⟩,⟨(R (R u60 (R (R (R Z3074 u28 28) u52 52) u59 59) 60) u64 64),Z7430,(R (R u60 (R (R (R Z3074 u28 28) u52 52) u59 59) 60) u64 64),(R (R u60 (R (R (R Z3074 u28 28) u52 52) u59 59) 60) u64 64)⟩⟩,⟨⟨Z395,(R Z4751 u78 78),Z395,Z395⟩,⟨(R u30 Z1314 30),Z5978,(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R Z2204 u110 110),Z6959,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z3395,(R Z7617 u64 64),Z3395,Z3395⟩⟩,⟨⟨Z593,Z4931,Z593,Z593⟩,⟨(R u27 Z1573 27),(R Z6278 u16 16),(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u49 Z2493 49),(R Z7175 u16 16),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3660,(R Z7843 u52 52),Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z141,Z4026,Z141,Z141⟩,⟨(R (R Z986 u84 84) u91 91),Z5211,(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨(R Z1861 u52 52),Z6719,(R Z1861 u52 52),(R Z1861 u52 52)⟩,⟨(R u126 Z2778 126),(R (R Z7348 u16 16) u52 52),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R Z326 u23 23),Z4430,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R u87 Z1184 87),Z5601,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2021,(R Z6869 u52 52),Z2021,Z2021⟩,⟨(R u109 Z3150 109),(R Z7467 u64 64),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u65 Z437 65),Z4802,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1353,Z6034,Z1353,Z1353⟩,⟨(R u107 Z2240 107),Z6978,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3454,(R Z7649 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z615,Z5002,Z615,Z615⟩,⟨(R u87 Z1612 87),(R Z6362 u28 28),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2519 113),(R Z7222 u52 52),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3813,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z750,(R Z5060 u78 78),Z750,Z750⟩,⟨(R Z1675 u94 94),Z6450,(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨Z2574,(R Z7295 u16 16),Z2574,Z2574⟩⟩,⟨⟨(R u1 Z200 1),(R Z4132 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1096,Z5268,Z1096,Z1096⟩,⟨Z1886,(R Z6768 u16 16),Z1886,Z1886⟩,⟨(R (R u56 Z2864 56) u64 64),(R (R Z7383 u16 16) u52 52),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z357,Z4562,Z357,Z357⟩,⟨Z1215,Z5724,Z1215,Z1215⟩,⟨(R u56 Z2065 56),Z6911,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R Z3260 u111 111),(R Z7525 u28 28),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z499,Z4861,Z499,Z499⟩,⟨(R u30 Z1474 30),Z6118,(R u30 Z1474 30),(R u30 Z1474 30)⟩,⟨(R u45 Z2308 45),(R Z7028 u52 52),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3553,(R Z7695 u28 28),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3858,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u112 Z812 112),(R Z5116 u78 78),(R u112 Z812 112),(R u112 Z812 112)⟩,⟨Z1772,(R Z6538 u28 28),Z1772,Z1772⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z7314 u16 16),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z262,(R Z4168 u78 78),Z262,Z262⟩,⟨(R u30 Z1112 30),Z5434,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z1959,(R Z6805 u64 64),Z1959,Z1959⟩,⟨(R Z2971 u62 62),(R Z7413 u28 28),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z383,Z4692,Z383,Z383⟩,⟨(R u27 Z1267 27),Z5778,(R u27 Z1267 27),(R u27 Z1267 27)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6931 u16 16) u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3337,Z7575,Z3337,Z3337⟩⟩,⟨⟨(R u107 Z547 107),(R Z4912 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u30 Z1522 30),Z6218,(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7111,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3618,(R Z7808 u52 52),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3976,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u20 Z898 20),(R Z5156 u78 78),(R u20 Z898 20),(R u20 Z898 20)⟩,⟨(R u107 Z1819 107),Z6662,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2725 113),(R (R Z7333 u16 16) u28 28),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z294 u78 78),Z4250,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1145 u94 94),Z5474,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1985,(R Z6840 u28 28),Z1985,Z1985⟩,⟨(R (R u60 (R (R Z3078 u28 28) u52 52) 60) u64 64),Z7438,(R (R u60 (R (R Z3078 u28 28) u52 52) 60) u64 64),(R (R u60 (R (R Z3078 u28 28) u52 52) 60) u64 64)⟩⟩,⟨⟨Z399,(R Z4758 u78 78),Z399,Z399⟩,⟨(R u30 Z1325 30),(R Z5990 u28 28),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u43 Z2216 43),Z6964,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3415,(R Z7623 u52 52),Z3415,Z3415⟩⟩,⟨⟨Z599,Z4956,Z599,Z599⟩,⟨(R u27 Z1579 27),Z6302,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u113 Z2507 113),(R Z7182 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4052 u78 78),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u20 Z1001 20),Z5215,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1866,Z6727,Z1866,Z1866⟩,⟨Z2787,(R (R Z7355 u16 16) u28 28),Z2787,Z2787⟩⟩,⟨⟨(R u87 Z332 87),Z4513,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1188 87),Z5610,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2035,(R Z6873 u64 64),Z2035,Z2035⟩,⟨(R u126 Z3189 126),(R Z7473 u64 64),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨Z455,Z4806,Z455,Z455⟩,⟨(R Z1358 u94 94),Z6050,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z6987 u52 52),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨Z3462,(R Z7666 u64 64),Z3462,Z3462⟩⟩,⟨⟨(R u45 Z622 45),Z5006,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1621 u91 91),(R Z6382 u52 52),(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨(R u49 Z2527 49),(R Z7238 u28 28),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3738,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u109 Z660 109),Z5015,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1657,Z6402,Z1657,Z1657⟩,⟨(R u49 Z2532 49),(R Z7255 u28 28),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z178,Z4082,Z178,Z178⟩,⟨(R Z1065 u23 23),Z5238,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1875,Z6742,Z1875,Z1875⟩,⟨(R u87 Z2829 87),(R (R Z7360 u16 16) u28 28),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u87 Z340 87),Z4522,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1193 87),Z5619,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R Z2047 u111 111),(R Z6885 u16 16),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),(R Z7480 u52 52),(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩,⟨⟨Z472,Z4829,Z472,Z472⟩,⟨(R (R (R u27 Z1385 27) u28 28) u59 59),Z6078,(R (R (R u27 Z1385 27) u28 28) u59 59),(R (R (R u27 Z1385 27) u28 28) u59 59)⟩,⟨(R u112 (R u107 Z2269 107) 112),(R (R Z7000 u28 28) u64 64),(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩,⟨Z3488,Z7674,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3827,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z758,(R Z5066 u78 78),Z758,Z758⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6482,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2603 113),(R (R Z7302 u16 16) u52 52),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4147 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1101,Z5277,Z1101,Z1101⟩,⟨(R u45 Z1892 45),(R Z6775 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2902 49),(R (R Z7389 u16 16) u52 52),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z366,Z4567,Z366,Z366⟩,⟨(R u56 (R u20 Z1220 20) 56),Z5737,(R u56 (R u20 Z1220 20) 56),(R u56 (R u20 Z1220 20) 56)⟩,⟨(R u112 Z2080 112),(R Z6919 u16 16),(R u112 Z2080 112),(R u112 Z2080 112)⟩,⟨(R u126 Z3294 126),(R Z7547 u52 52),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R Z507 u78 78),Z4870,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1507,(R Z6170 u16 16),Z1507,Z1507⟩,⟨(R u109 Z2322 109),Z7041,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3575,(R Z7742 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3863,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u112 Z823 112),(R Z5126 u78 78),(R u112 Z823 112),(R u112 Z823 112)⟩,⟨Z1779,(R Z6558 u28 28),Z1779,Z1779⟩,⟨(R u49 Z2682 49),(R Z7320 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z270,Z4202,Z270,Z270⟩,⟨Z1124,Z5455,Z1124,Z1124⟩,⟨Z1965,Z6818,Z1965,Z1965⟩,⟨(R u126 Z2991 126),Z7420,(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨Z388,Z4740,Z388,Z388⟩,⟨(R Z1302 u91 91),Z5827,(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨Z2175,Z6938,Z2175,Z2175⟩,⟨Z3376,(R Z7589 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4922,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u30 Z1531 30),(R Z6242 u16 16),(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u112 (R (R Z2482 u110 110) u111 111) 112),(R (R Z7136 u28 28) u64 64),(R u112 (R (R Z2482 u110 110) u111 111) 112),(R u112 (R (R Z2482 u110 110) u111 111) 112)⟩,⟨Z3637,(R Z7823 u52 52),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3998,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z930 u84 84),(R Z5165 u78 78),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1837,(R (R Z6686 u52 52) u64 64),Z1837,Z1837⟩,⟨(R u56 Z2746 56),(R Z7339 u16 16),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨(R Z299 u78 78),Z4334,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u87 Z1177 87),Z5487,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R Z1994 u110 110),(R Z6845 u28 28),(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨(R u126 (R u109 Z3134 109) 126),(R (R Z7448 u28 28) u52 52),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨Z404,Z4769,Z404,Z404⟩,⟨Z1337,Z6006,Z1337,Z1337⟩,⟨(R u107 Z2229 107),Z6969,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3433,(R Z7638 u52 52),Z3433,Z3433⟩⟩,⟨⟨Z608,Z4965,Z608,Z608⟩,⟨(R u27 Z1591 27),Z6326,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u113 Z2512 113),Z7191,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3763,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u30 Z688 30),Z5028,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1668,Z6422,Z1668,Z1668⟩,⟨(R u113 Z2552 113),Z7272,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z188 u84 84),Z4092,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u87 Z1071 87),Z5246,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1879,Z6758,Z1879,Z1879⟩,⟨(R Z2834 u120 120),(R Z7373 u16 16),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z344,Z4550,Z344,Z344⟩,⟨(R u87 Z1197 87),Z5642,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u56 Z2052 56),Z6895,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R (R Z3234 u59 59) u64 64),(R Z7488 u64 64),(R (R Z3234 u59 59) u64 64),(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨Z480,Z4837,Z480,Z480⟩,⟨(R (R (R Z1463 u84 84) u91 91) u124 124),Z6090,(R (R (R Z1463 u84 84) u91 91) u124 124),(R (R (R Z1463 u84 84) u91 91) u124 124)⟩,⟨(R u112 (R u107 Z2275 107) 112),(R Z7017 u52 52),(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩,⟨Z3496,(R Z7679 u52 52),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3831,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z774 u111 111),(R Z5091 u78 78),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1754,Z6502,Z1754,Z1754⟩,⟨(R u113 Z2613 113),(R (R Z7306 u16 16) u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4154 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1105,Z5286,Z1105,Z1105⟩,⟨(R u109 Z1931 109),(R Z6783 u28 28),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2934 113),(R (R Z7394 u16 16) u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z376,Z4592,Z376,Z376⟩,⟨(R u87 Z1235 87),Z5755,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2088,(R Z6924 u16 16),Z2088,Z2088⟩,⟨Z3318,(R (R Z7560 u52 52) u64 64),Z3318,Z3318⟩⟩,⟨⟨(R Z511 u78 78),Z4888,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1514 u94 94),Z6186,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2326 109),(R Z7060 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3602,(R Z7756 u28 28),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3880,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z5141 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1784,Z6614,Z1784,Z1784⟩,⟨(R u113 Z2708 113),(R Z7325 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z276,Z4214,Z276,Z276⟩,⟨Z1131,Z5463,Z1131,Z1131⟩,⟨Z1972,(R Z6824 u52 52),Z1972,Z1972⟩,⟨(R u107 Z3042 107),Z7427,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z392,Z4744,Z392,Z392⟩,⟨Z1307,(R Z5966 u16 16),Z1307,Z1307⟩,⟨Z2201,Z6943,Z2201,Z2201⟩,⟨Z3392,(R (R Z7596 u28 28) u64 64),Z3392,Z3392⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4928,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R (R u30 Z1541 30) u62 62),(R Z6266 u16 16),(R (R u30 Z1541 30) u62 62),(R (R u30 Z1541 30) u62 62)⟩,⟨(R u112 (R Z2486 u111 111) 112),(R Z7169 u64 64),(R u112 (R Z2486 u111 111) 112),(R u112 (R Z2486 u111 111) 112)⟩,⟨Z3653,(R Z7834 u52 52),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4012,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z934,(R Z5177 u78 78),Z934,Z934⟩,⟨(R Z1858 u52 52),Z6713,(R Z1858 u52 52),(R Z1858 u52 52)⟩,⟨(R u126 Z2769 126),(R (R Z7343 u16 16) u28 28),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z305,Z4426,Z305,Z305⟩,⟨(R u87 Z1181 87),Z5598,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2017,(R Z6858 u52 52),Z2017,Z2017⟩,⟨(R u109 Z3143 109),(R (R Z7452 u28 28) u64 64),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u1 Z411 1),Z4778,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1347,Z6014,Z1347,Z1347⟩,⟨(R u107 Z2234 107),Z6975,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3439,(R Z7646 u28 28),Z3439,Z3439⟩⟩,⟨⟨Z612,Z4984,Z612,Z612⟩,⟨(R u87 Z1606 87),(R Z6346 u64 64),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2516 113),(R Z7201 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3773,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z747 u16 16),Z5041,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1672 u94 94),Z6438,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u113 Z2556 113),(R Z7291 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z192 u84 84),(R Z4122 u78 78),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u87 Z1083 87),Z5261,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1883,(R Z6765 u16 16),Z1883,Z1883⟩,⟨(R u56 Z2856 56),(R (R Z7378 u16 16) u52 52),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z353,Z4558,Z353,Z353⟩,⟨Z1201,Z5711,Z1201,Z1201⟩,⟨(R u56 Z2059 56),(R Z6901 u16 16),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨Z3241,(R Z7507 u52 52),Z3241,Z3241⟩⟩,⟨⟨Z488,Z4858,Z488,Z488⟩,⟨(R u30 Z1467 30),(R Z6106 u16 16),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u45 Z2301 45),Z7024,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3522,(R Z7689 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3847,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z809,(R Z5095 u78 78),Z809,Z809⟩,⟨Z1769,Z6518,Z1769,Z1769⟩,⟨Z2626,(R (R Z7310 u16 16) u28 28),Z2626,Z2626⟩⟩,⟨⟨Z249,(R Z4162 u78 78),Z249,Z249⟩,⟨(R u30 Z1109 30),Z5302,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z1950,(R Z6792 u64 64),Z1950,Z1950⟩,⟨(R u60 Z2949 60),(R Z7410 u64 64),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z380,Z4648,Z380,Z380⟩,⟨(R u27 Z1255 27),Z5767,(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6928 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3325,Z7572,Z3325,Z3325⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R Z4908 u78 78),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨Z1518,Z6206,Z1518,Z1518⟩,⟨(R u45 Z2336 45),(R Z7081 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3615,(R Z7763 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z87,Z3884,Z87,Z87⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5149 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u43 Z1802 43),Z6638,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2718 113),(R Z7330 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z286,Z4228,Z286,Z286⟩,⟨Z1140,Z5467,Z1140,Z1140⟩,⟨Z1979,(R Z6829 u28 28),Z1979,Z1979⟩,⟨(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64),Z7432,(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64)⟩⟩,⟨⟨Z396,(R Z4753 u78 78),Z396,Z396⟩,⟨Z1316,Z5982,Z1316,Z1316⟩,⟨(R Z2206 u110 110),Z6960,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z3397,(R Z7618 u52 52),Z3397,Z3397⟩⟩,⟨⟨Z594,Z4936,Z594,Z594⟩,⟨Z1575,(R Z6282 u16 16),Z1575,Z1575⟩,⟨(R u49 Z2499 49),(R Z7176 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3671,(R (R Z7845 u52 52) u64 64),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4028,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u20 Z990 20),Z5212,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z1862 u52 52),(R Z6721 u28 28),(R Z1862 u52 52),(R Z1862 u52 52)⟩,⟨Z2779,(R Z7349 u16 16),Z2779,Z2779⟩⟩,⟨⟨Z328,Z4431,Z328,Z328⟩,⟨(R u87 Z1185 87),Z5607,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2022,Z6870,Z2022,Z2022⟩,⟨(R u109 Z3151 109),Z7468,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u65 Z440 65),Z4803,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1354 u94 94),(R Z6038 u16 16),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R (R u107 Z2241 107) u111 111),Z6979,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z3455,(R (R Z7651 u28 28) u64 64),Z3455,Z3455⟩⟩,⟨⟨Z616,Z5003,Z616,Z616⟩,⟨(R u87 Z1613 87),Z6370,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u113 Z2520 113),(R Z7226 u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3816,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z752,(R Z5062 u78 78),Z752,Z752⟩,⟨(R Z1677 u94 94),(R Z6454 u28 28),(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨Z2575,(R Z7296 u16 16),Z2575,Z2575⟩⟩,⟨⟨(R u1 Z206 1),(R Z4138 u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u30 Z1097 30),Z5269,(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z1887,(R (R Z6769 u16 16) u28 28),Z1887,Z1887⟩,⟨(R (R u56 (R Z2865 u52 52) 56) u64 64),(R Z7384 u16 16),(R (R u56 (R Z2865 u52 52) 56) u64 64),(R (R u56 (R Z2865 u52 52) 56) u64 64)⟩⟩,⟨⟨Z359,Z4563,Z359,Z359⟩,⟨(R u56 Z1216 56),Z5725,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u56 Z2068 56),(R Z6912 u52 52),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R Z3261 u111 111),(R (R Z7526 u28 28) u52 52),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z500,Z4862,Z500,Z500⟩,⟨(R u30 Z1475 30),Z6126,(R u30 Z1475 30),(R u30 Z1475 30)⟩,⟨(R u45 Z2309 45),(R Z7029 u52 52),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3557,(R (R Z7696 u28 28) u64 64),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3859,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u112 Z813 112),(R Z5117 u78 78),(R u112 Z813 112),(R u112 Z813 112)⟩,⟨Z1773,(R Z6542 u28 28),Z1773,Z1773⟩,⟨(R (R Z2678 u84 84) u124 124),(R (R Z7315 u16 16) u52 52),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z263,(R Z4186 u78 78),Z263,Z263⟩,⟨(R u30 Z1113 30),Z5435,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z1960,Z6806,Z1960,Z1960⟩,⟨(R u126 Z2978 126),Z7415,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z384,(R Z4733 u78 78),Z384,Z384⟩,⟨Z1279,Z5789,Z1279,Z1279⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6933,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3339,Z7576,Z3339,Z3339⟩⟩,⟨⟨(R u107 Z551 107),(R Z4913 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u30 Z1524 30),Z6222,(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7112,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3619,(R Z7814 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3978 u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u20 Z899 20),(R Z5157 u78 78),(R u20 Z899 20),(R u20 Z899 20)⟩,⟨(R u107 Z1827 107),Z6666,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2726 113),(R Z7335 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z295 u78 78),Z4252,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1146 u94 94),Z5475,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1988,(R Z6841 u28 28),Z1988,Z1988⟩,⟨Z3105,(R Z7439 u52 52),Z3105,Z3105⟩⟩,⟨⟨Z400,(R Z4759 u78 78),Z400,Z400⟩,⟨(R u30 Z1326 30),(R Z5991 u28 28),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u43 Z2223 43),Z6965,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3417,(R (R Z7626 u52 52) u64 64),Z3417,Z3417⟩⟩,⟨⟨Z602,Z4957,Z602,Z602⟩,⟨Z1582,Z6306,Z1582,Z1582⟩,⟨(R u113 Z2508 113),(R (R Z7183 u16 16) u52 52),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3677⟩⟩,⟨⟨⟨Z163,Z4054,Z163,Z163⟩,⟨(R (R (R u20 Z1015 20) u28 28) u52 52),Z5216,(R (R (R u20 Z1015 20) u28 28) u52 52),(R (R (R u20 Z1015 20) u28 28) u52 52)⟩,⟨Z1867,(R Z6730 u64 64),Z1867,Z1867⟩,⟨(R u56 Z2789 56),(R (R Z7356 u16 16) u28 28),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z333,Z4514,Z333,Z333⟩,⟨(R u87 Z1189 87),Z5611,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2038,(R Z6874 u52 52),Z2038,Z2038⟩,⟨(R u126 Z3195 126),(R Z7474 u52 52),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z459,Z4807,Z459,Z459⟩,⟨(R Z1359 u94 94),Z6054,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u43 Z2246 43),(R Z6991 u64 64),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3463,Z7667,Z3463,Z3463⟩⟩,⟨⟨(R u45 Z628 45),Z5011,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1625,Z6386,Z1625,Z1625⟩,⟨(R u49 Z2528 49),Z7242,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3739,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u109 Z663 109),Z5020,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1658,Z6406,Z1658,Z1658⟩,⟨(R u113 Z2549 113),(R (R Z7256 u28 28) u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z180,Z4084,Z180,Z180⟩,⟨Z1067,Z5239,Z1067,Z1067⟩,⟨Z1876,(R Z6747 u64 64),Z1876,Z1876⟩,⟨(R u87 Z2831 87),(R (R (R Z7361 u16 16) u28 28) u64 64),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z341,Z4524,Z341,Z341⟩,⟨(R u87 Z1194 87),Z5624,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R Z2048 u111 111),Z6888,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R (R Z7482 u52 52) u64 64),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨Z475,Z4830,Z475,Z475⟩,⟨Z1451,(R Z6082 u52 52),Z1451,Z1451⟩,⟨(R u107 Z2270 107),Z7010,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3491,Z7675,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3828,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z761,(R Z5067 u78 78),Z761,Z761⟩,⟨Z1731,Z6486,Z1731,Z1731⟩,⟨(R u113 Z2604 113),(R Z7303 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4148 u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1102,Z5279,Z1102,Z1102⟩,⟨(R u109 Z1918 109),(R Z6776 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2921 113),(R (R Z7390 u16 16) u52 52),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z369,Z4568,Z369,Z369⟩,⟨(R u56 Z1221 56),Z5742,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2082,(R Z6920 u16 16),Z2082,Z2082⟩,⟨(R u112 Z3300 112),(R Z7552 u52 52),(R u112 Z3300 112),(R u112 Z3300 112)⟩⟩,⟨⟨(R Z508 u78 78),Z4875,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1509,Z6174,Z1509,Z1509⟩,⟨(R u109 Z2323 109),(R Z7055 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3578,(R (R Z7743 u28 28) u52 52),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3864,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z824 u78 78),(R Z5138 u78 78),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1780,(R Z6562 u28 28),Z1780,Z1780⟩,⟨(R u49 Z2688 49),(R Z7321 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z271,Z4204,Z271,Z271⟩,⟨Z1125,Z5456,Z1125,Z1125⟩,⟨Z1966,(R Z6819 u28 28),Z1966,Z1966⟩,⟨Z2992,(R Z7422 u64 64),Z2992,Z2992⟩⟩,⟨⟨Z389,Z4741,Z389,Z389⟩,⟨(R Z1304 u91 91),Z5842,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2176,Z6940,Z2176,Z2176⟩,⟨Z3378,(R (R Z7592 u28 28) u52 52),Z3378,Z3378⟩⟩,⟨⟨(R Z587 u16 16),Z4924,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u30 Z1533 30),(R Z6246 u16 16),(R u30 Z1533 30),(R u30 Z1533 30)⟩,⟨(R u112 (R (R Z2483 u110 110) u111 111) 112),(R Z7158 u52 52),(R u112 (R (R Z2483 u110 110) u111 111) 112),(R u112 (R (R Z2483 u110 110) u111 111) 112)⟩,⟨Z3639,(R (R Z7826 u52 52) u64 64),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4000,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z931 u84 84),(R Z5166 u78 78),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1841,(R (R Z6687 u52 52) u64 64),Z1841,Z1841⟩,⟨(R u56 Z2750 56),(R Z7340 u16 16),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z300,Z4336,Z300,Z300⟩,⟨(R u87 Z1178 87),Z5488,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R Z1995 u110 110),(R Z6846 u28 28),(R Z1995 u110 110),(R Z1995 u110 110)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z7449 u28 28),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨Z405,Z4771,Z405,Z405⟩,⟨Z1341,Z6007,Z1341,Z1341⟩,⟨(R u107 Z2230 107),(R Z6970 u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3434,Z7640,Z3434,Z3434⟩⟩,⟨⟨Z609,Z4980,Z609,Z609⟩,⟨(R u87 Z1600 87),(R Z6330 u52 52),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u113 Z2513 113),(R Z7192 u28 28),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3765,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z693 u16 16),Z5030,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1669,Z6426,Z1669,Z1669⟩,⟨(R u113 Z2553 113),(R Z7278 u52 52),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z189,Z4096,Z189,Z189⟩,⟨(R u87 Z1072 87),Z5258,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1880,(R Z6759 u52 52),Z1880,Z1880⟩,⟨(R u56 Z2843 56),(R Z7374 u16 16),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u87 Z345 87),Z4552,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u87 Z1198 87),Z5708,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2053,(R Z6896 u52 52),Z2053,Z2053⟩,⟨(R (R Z3236 u59 59) u64 64),Z7493,(R (R Z3236 u59 59) u64 64),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨Z483,Z4849,Z483,Z483⟩,⟨(R (R (R Z1464 u84 84) u91 91) u124 124),Z6094,(R (R (R Z1464 u84 84) u91 91) u124 124),(R (R (R Z1464 u84 84) u91 91) u124 124)⟩,⟨(R u107 Z2277 107),Z7018,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3515,(R (R Z7681 u52 52) u64 64),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3832,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z775 u111 111),(R Z5092 u78 78),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1755,Z6506,Z1755,Z1755⟩,⟨(R u113 Z2614 113),(R Z7307 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4156 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u30 Z1106 30),Z5291,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z1939,Z6787,Z1939,Z1939⟩,⟨(R u113 Z2937 113),(R (R Z7396 u16 16) u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z377 u16 16),Z4596,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1241,Z5760,Z1241,Z1241⟩,⟨(R u112 Z2090 112),(R Z6925 u16 16),(R u112 Z2090 112),(R u112 Z2090 112)⟩,⟨Z3321,(R Z7568 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z512,Z4893,Z512,Z512⟩,⟨(R Z1515 u94 94),Z6190,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2327 109),(R Z7062 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3603,(R (R Z7759 u28 28) u52 52),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3881,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z5142 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u43 Z1789 43),Z6618,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2712 113),(R Z7326 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z277,Z4216,Z277,Z277⟩,⟨Z1133,Z5464,Z1133,Z1133⟩,⟨Z1973,Z6825,Z1973,Z1973⟩,⟨(R (R Z3047 u91 91) u124 124),Z7428,(R (R Z3047 u91 91) u124 124),(R (R Z3047 u91 91) u124 124)⟩⟩,⟨⟨Z393,Z4745,Z393,Z393⟩,⟨(R u30 Z1312 30),Z5970,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R Z2202 u110 110),(R Z6945 u64 64),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z3393,(R Z7607 u52 52),Z3393,Z3393⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4929,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R (R u30 Z1544 30) u62 62),(R Z6270 u16 16),(R (R u30 Z1544 30) u62 62),(R (R u30 Z1544 30) u62 62)⟩,⟨(R u49 Z2491 49),(R Z7173 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3654,(R Z7835 u52 52),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4016,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z936,(R Z5182 u78 78),Z936,Z936⟩,⟨Z1859,(R Z6715 u16 16),Z1859,Z1859⟩,⟨Z2770,(R Z7345 u16 16),Z2770,Z2770⟩⟩,⟨⟨Z309,Z4428,Z309,Z309⟩,⟨(R u87 Z1182 87),Z5599,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2018,Z6863,Z2018,Z2018⟩,⟨(R u109 Z3145 109),(R Z7463 u52 52),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u1 Z414 1),Z4783,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1348,Z6022,Z1348,Z1348⟩,⟨(R u107 Z2238 107),Z6976,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3451,(R (R Z7647 u28 28) u52 52),Z3451,Z3451⟩⟩,⟨⟨Z613,Z4985,Z613,Z613⟩,⟨(R u87 Z1607 87),Z6350,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u113 Z2517 113),(R Z7214 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3774,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z748 u16 16),Z5046,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1673 u94 94),Z6442,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2557 113),(R Z7293 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z193 u84 84),(R Z4124 u78 78),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1093,Z5262,Z1093,Z1093⟩,⟨Z1884,(R Z6766 u16 16),Z1884,Z1884⟩,⟨(R (R u56 (R Z2861 u52 52) 56) u64 64),(R Z7380 u16 16),(R (R u56 (R Z2861 u52 52) 56) u64 64),(R (R u56 (R Z2861 u52 52) 56) u64 64)⟩⟩,⟨⟨Z354,Z4560,Z354,Z354⟩,⟨(R u20 Z1213 20),Z5716,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u56 Z2061 56),Z6904,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨Z3246,(R Z7511 u64 64),Z3246,Z3246⟩⟩,⟨⟨Z489,Z4859,Z489,Z489⟩,⟨(R u30 Z1468 30),Z6110,(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u45 Z2306 45),(R Z7026 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3524,(R (R Z7692 u28 28) u52 52),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3848,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u112 Z810 112),(R Z5096 u78 78),(R u112 Z810 112),(R u112 Z810 112)⟩,⟨Z1770,Z6522,Z1770,Z1770⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7312 u16 16),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z258,(R Z4164 u78 78),Z258,Z258⟩,⟨(R u30 Z1110 30),Z5432,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z1955,Z6800,Z1955,Z1955⟩,⟨(R u60 Z2960 60),Z7411,(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨Z381,Z4652,Z381,Z381⟩,⟨(R u27 Z1258 27),Z5768,(R u27 Z1258 27),(R u27 Z1258 27)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6929 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z3326,(R Z7573 u52 52),Z3326,Z3326⟩⟩,⟨⟨(R u107 Z542 107),(R Z4910 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u30 Z1520 30),Z6210,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u45 Z2338 45),Z7101,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3616,(R Z7798 u52 52),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3885,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5150 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1815 107),(R Z6654 u52 52),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2719 113),(R (R Z7331 u16 16) u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z289,Z4230,Z289,Z289⟩,⟨(R Z1142 u94 94),Z5472,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1981,Z6833,Z1981,Z1981⟩,⟨(R u60 (R (R (R Z3076 u28 28) u52 52) u59 59) 60),(R Z7433 u64 64),(R u60 (R (R (R Z3076 u28 28) u52 52) u59 59) 60),(R u60 (R (R (R Z3076 u28 28) u52 52) u59 59) 60)⟩⟩,⟨⟨Z397,(R Z4755 u78 78),Z397,Z397⟩,⟨Z1317,Z5986,Z1317,Z1317⟩,⟨(R u43 Z2212 43),(R Z6961 u28 28),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3399,Z7619,Z3399,Z3399⟩⟩,⟨⟨Z596,Z4953,Z596,Z596⟩,⟨Z1576,Z6294,Z1576,Z1576⟩,⟨(R u49 Z2505 49),(R Z7177 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3672,(R (R Z7847 u52 52) u64 64),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z159,Z4048,Z159,Z159⟩,⟨(R u20 Z992 20),Z5213,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1863 u52 52),Z6725,(R Z1863 u52 52),(R Z1863 u52 52)⟩,⟨(R u126 Z2780 126),(R Z7350 u16 16),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R u87 Z329 87),Z4432,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1186 87),Z5608,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2032,Z6871,Z2032,Z2032⟩,⟨(R u126 Z3185 126),(R Z7469 u52 52),(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨(R u65 Z446 65),Z4804,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1355 u94 94),Z6042,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2242,Z6980,Z2242,Z2242⟩,⟨Z3458,Z7661,Z3458,Z3458⟩⟩,⟨⟨Z617,Z5004,Z617,Z617⟩,⟨Z1614,Z6374,Z1614,Z1614⟩,⟨(R u113 Z2521 113),Z7232,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3817,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z753,(R Z5063 u78 78),Z753,Z753⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6466,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2588 49),(R (R Z7297 u16 16) u28 28),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4140 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1098,Z5270,Z1098,Z1098⟩,⟨Z1888,(R Z6771 u16 16),Z1888,Z1888⟩,⟨(R (R u56 (R Z2866 u52 52) 56) u64 64),(R Z7385 u16 16),(R (R u56 (R Z2866 u52 52) 56) u64 64),(R (R u56 (R Z2866 u52 52) 56) u64 64)⟩⟩,⟨⟨Z360,Z4564,Z360,Z360⟩,⟨(R u56 Z1217 56),Z5726,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2076,Z6914,Z2076,Z2076⟩,⟨(R Z3262 u111 111),(R Z7527 u28 28),(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩,⟨⟨Z501,Z4867,Z501,Z501⟩,⟨Z1503,(R Z6130 u28 28),Z1503,Z1503⟩,⟨(R u45 Z2310 45),(R (R Z7030 u52 52) u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3559,(R Z7707 u52 52),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3860,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z820,(R Z5118 u78 78),Z820,Z820⟩,⟨Z1774,(R Z6546 u28 28),Z1774,Z1774⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R Z7316 u16 16),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z267,(R Z4188 u78 78),Z267,Z267⟩,⟨Z1114,Z5436,Z1114,Z1114⟩,⟨Z1961,(R Z6808 u28 28),Z1961,Z1961⟩,⟨(R u126 Z2979 126),Z7417,(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z385,Z4734,Z385,Z385⟩,⟨Z1286,Z5790,Z1286,Z1286⟩,⟨Z2155,Z6934,Z2155,Z2155⟩,⟨Z3353,(R Z7577 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R u107 Z556 107),(R Z4914 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u30 Z1525 30),Z6226,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u112 Z2478 112),Z7116,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3620,(R Z7816 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3979 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z908,(R Z5158 u78 78),Z908,Z908⟩,⟨(R u107 Z1828 107),(R Z6674 u52 52),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2731,(R Z7336 u16 16),Z2731,Z2731⟩⟩,⟨⟨Z296,Z4318,Z296,Z296⟩,⟨(R Z1147 u94 94),Z5480,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R Z1990 u110 110),(R Z6842 u28 28),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R u45 Z3117 45),Z7442,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z401,(R Z4760 u78 78),Z401,Z401⟩,⟨Z1327,Z5998,Z1327,Z1327⟩,⟨(R (R u43 Z2225 43) u59 59),(R Z6966 u52 52),(R (R u43 Z2225 43) u59 59),(R (R u43 Z2225 43) u59 59)⟩,⟨Z3418,(R Z7629 u64 64),Z3418,Z3418⟩⟩,⟨⟨Z603,Z4958,Z603,Z603⟩,⟨(R u27 Z1584 27),(R Z6310 u28 28),(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R u113 Z2509 113),(R Z7185 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3679⟩⟩,⟨⟨⟨Z172,Z4056,Z172,Z172⟩,⟨Z1042,Z5221,Z1042,Z1042⟩,⟨Z1870,(R Z6732 u16 16),Z1870,Z1870⟩,⟨(R u56 Z2792 56),(R (R (R Z7357 u16 16) u28 28) u52 52),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R u87 Z334 87),Z4515,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1190 87),Z5616,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R Z2043 u111 111),(R Z6875 u52 52),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u126 (R Z3205 u110 110) 126),Z7475,(R u126 (R Z3205 u110 110) 126),(R u126 (R Z3205 u110 110) 126)⟩⟩,⟨⟨Z466,Z4812,Z466,Z466⟩,⟨(R u27 Z1371 27),Z6058,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z6995 u28 28),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨Z3464,(R Z7668 u52 52),Z3464,Z3464⟩⟩,⟨⟨(R u45 Z634 45),Z5012,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u30 Z1627 30),Z6390,(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u49 Z2529 49),Z7246,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3722⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36214 ok36214)
