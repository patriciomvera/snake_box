import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def s38954 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260675) (lf 57349) (lf 57349)) (node (lf 15100813471) (lf 116561118134339) (lf 15100813471) (lf 15100813471)) (node (lf 128106595147973) (lf 927853686309896268) (lf 128106595147973) (lf 128106595147973)) (node (lf 876611) (lf 1153029266142167052) (lf 876611) (lf 876611))) (node (node (lf 1188989884648439812) (lf 3547567) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 15772115115) (lf 9371783738148436525072) (lf 15772115115) (lf 15772115115)) (node (lf 100949364644900102929465358) (lf 1004392886386851854) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175145191) (lf 114359947362352) (lf 16175145191) (lf 16175145191))) (node (node (lf 10671497359) (lf 3359091) (lf 10671497359) (lf 10671497359)) (node (lf 134702591025301) (lf 1144026463994478620) (lf 134702591025301) (lf 134702591025301)) (node (lf 679955) (lf 122609505796144) (lf 679955) (lf 679955)) (node (lf 16175194319) (lf 855785088431358000) (lf 16175194319) (lf 16175194319))) (node (node (lf 954862087049461892) (lf 837756396002107422) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 141300197744801) (lf 1144016571477246010) (lf 141300197744801) (lf 141300197744801)) (node (lf 679963) (lf 1098966279136378888) (lf 679963) (lf 679963)) (node (lf 206715971502136) (lf 1153049061915164752) (lf 206715971502136) (lf 206715971502136)))) (node (node (node (lf 1204363) (lf 3391763) (lf 1204363) (lf 1204363)) (node (lf 1351717) (lf 1080973874818842696) (lf 1351717) (lf 1351717)) (node (lf 8560262142083443753096) (lf 9371900862525073948744) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1597603) (lf 140747018207246) (lf 1597603) (lf 1597603))) (node (node (lf 1006739467) (lf 3440975) (lf 1006739467) (lf 1006739467)) (node (lf 16040419471) (lf 810734797835190300) (lf 16040419471) (lf 16040419471)) (node (lf 44535523156041) (lf 1044957719029415956) (lf 44535523156041) (lf 44535523156041)) (node (lf 15906726091) (lf 936853186835775550) (lf 15906726091) (lf 15906726091))) (node (node (lf 44531361898505) (lf 3416479) (lf 44531361898505) (lf 44531361898505)) (node (lf 1396149973103722518) (lf 1008900885134966814) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 121510330671253) (lf 1044957721847988286) (lf 121510330671253) (lf 121510330671253)) (node (lf 62129722499121) (lf 1044949469739221040) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12416458901) (lf 1144021518340046878) (lf 12416458901) (lf 12416458901)) (node (lf 46734143692805) (lf 1080987067414872160) (lf 46734143692805) (lf 46734143692805)) (node (lf 2056395) (lf 8560145008904202862600) (lf 2056395) (lf 2056395)) (lf 17114816747))) (node (node (node (lf 4630814725) (lf 3195173) (lf 4630814725) (lf 4630814725)) (node (lf 1368199) (lf 711647907975233552) (lf 1368199) (lf 1368199)) (node (lf 51132458639373) (lf 1004392885984198664) (lf 51132458639373) (lf 51132458639373)) (node (lf 15638241445) (lf 140747420860436) (lf 15638241445) (lf 15638241445))) (node (node (lf 42333143932939) (lf 3490139) (lf 42333143932939) (lf 42333143932939)) (node (lf 92487031319405306755432466) (lf 131952938975260) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 62128917192777) (lf 1004393987374891044) (lf 62128917192777) (lf 62128917192777)) (node (lf 15906726061) (lf 140753058922600) (lf 15906726061) (lf 15906726061))) (node (node (lf 114908697043081) (lf 105564056190992) (lf 114908697043081) (lf 114908697043081)) (node (lf 105015911276715) (lf 7822257243650597011486) (lf 105015911276715) (lf 105015911276715)) (node (lf 1777863) (lf 1071986467847127148) (lf 1777863) (lf 1777863)) (node (lf 1153054011731837136) (lf 9002839868166017318962) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1946378259) (lf 1008905283517022260) (lf 1946378259) (lf 1946378259)) (node (lf 8412634141899923931268) (lf 8265096207105371308084) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1810637) (lf 7674512144379207122956) (lf 1810637) (lf 1810637)) (lf 140753864851676))) (node (node (node (lf 2617368583) (lf 3309873) (lf 2617368583) (lf 2617368583)) (node (lf 1044936279761125512) (lf 810742500590780432) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 121510062301325) (lf 122606285062156) (lf 121510062301325) (lf 121510062301325)) (node (lf 15638257863) (lf 936838893184614436) (lf 15638257863) (lf 15638257863))) (node (node (lf 918828891447050372) (lf 3342697) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3825639445) (lf 1144016568389681180) (lf 3825639445) (lf 3825639445)) (node (lf 114912724066449) (lf 1062972118746890278) (lf 114912724066449) (lf 114912724066449)) (node (lf 69826572574823) (lf 1153025969217847332) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 12013756563) (lf 12885450780) (lf 12013756563) (lf 12013756563)) (node (lf 4228341791) (lf 8855364983772758523934) (lf 4228341791) (lf 4228341791)) (node (lf 729173) (lf 1152999579059339272) (lf 729173) (lf 729173)) (node (lf 7852564533) (lf 8560172060188781084734) (lf 7852564533) (lf 7852564533))) (node (node (lf 10551960982613777399830) (lf 1008908582051905594) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8486430125394151096454) (lf 9371864826031473524794) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 141302345474257) (lf 1153011673955860492) (lf 141302345474257) (lf 141302345474257)) (lf 9445881518900173848766)))) (node (node (node (node (lf 548871) (lf 3449251) (lf 548871) (lf 548871)) (node (lf 15100813457) (lf 123158187999299) (lf 15100813457) (lf 15100813457)) (node (lf 119311039013061) (lf 1144026468424073292) (lf 119311039013061) (lf 119311039013061)) (node (lf 1990885) (lf 1153035863212032012) (lf 1990885) (lf 1990885))) (node (node (lf 9731907719) (lf 3342661) (lf 9731907719) (lf 9731907719)) (node (lf 130303739125901) (lf 954868683783176208) (lf 130303739125901) (lf 130303739125901)) (node (lf 131405666967751) (lf 1004417075643023374) (lf 131405666967751) (lf 131405666967751)) (node (lf 15638241481) (lf 134151156957232) (lf 15638241481) (lf 15638241481))) (node (node (lf 113810124955787) (lf 3252619) (lf 113810124955787) (lf 113810124955787)) (node (lf 1098979476296319124) (lf 1080980466318344220) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1728659) (lf 129757338239024) (lf 1728659) (lf 1728659)) (node (lf 16040911055) (lf 1062950674377408560) (lf 16040911055) (lf 16040911055))) (node (node (lf 188423) (lf 107215269904414) (lf 188423) (lf 188423)) (node (lf 1153027620231119008) (lf 116561118855252) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 104576584825608356753915930) (lf 7674611221371986198536) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2056315) (lf 1153052360450097232) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1597587) (lf 3375389) (lf 1597587) (lf 1597587)) (node (lf 10773348927598900822020) (lf 954876383787122766) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5167996939) (lf 9371900864724097204300) (lf 5167996939) (lf 5167996939)) (node (lf 7852597349) (lf 801728704534691860) (lf 7852597349) (lf 7852597349))) (node (node (lf 5033517067) (lf 3375445) (lf 5033517067) (lf 5033517067)) (node (lf 16040583311) (lf 918821190502694940) (lf 16040583311) (lf 16040583311)) (node (lf 53331750412361) (lf 122606687879206) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040943787) (lf 1044942876427747396) (lf 16040943787) (lf 16040943787))) (node (node (lf 44533509398541) (lf 3441023) (lf 44533509398541) (lf 44533509398541)) (node (lf 12953526453) (lf 864790095105261598) (lf 12953526453) (lf 12953526453)) (node (lf 8117540287063797563540) (lf 140752455188542) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13577312604388730732592) (lf 140751447654448) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14564139157) (lf 13087801516) (lf 14564139157) (lf 14564139157)) (node (lf 97926681115941660810297348) (lf 7822257255745224917044) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1810525) (lf 7674728314962298044424) (lf 1810525) (lf 1810525)) (lf 17249034485))) (node (node (node (lf 13221568645) (lf 3326245) (lf 13221568645) (lf 13221568645)) (node (lf 11208532105) (lf 954842291477118992) (lf 11208532105) (lf 11208532105)) (node (lf 100344827885064449117683724) (lf 1004407179635572744) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16443547845) (lf 9002812830075578630164) (lf 16443547845) (lf 16443547845))) (node (node (lf 9887797105876965343236) (lf 3440993) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 133603213598867) (lf 900818886352863260) (lf 133603213598867) (lf 133603213598867)) (node (lf 114912858317001) (lf 1004403882979688484) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507057823917) (lf 140753864228980) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7674566190327676371080) (lf 954852740864573456) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 855786745484361882) (lf 900825489194156062) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 2023635) (lf 140753462091886) (lf 2023635) (lf 2023635)) (node (lf 13651140117478999998514) (lf 1153049059901898802) (lf 13651140117478999998514) (lf 13651140117478999998514))) (node (node (lf 3959644179) (lf 1144013272338382900) (lf 3959644179) (lf 3959644179)) (node (lf 5302198343) (lf 9372026952319524274228) (lf 5302198343) (lf 5302198343)) (node (lf 1040479) (lf 765699906978791436) (lf 1040479) (lf 1040479)) (lf 1720444884026638398))) (node (node (node (lf 10134560903) (lf 3227955) (lf 10134560903) (lf 10134560903)) (node (lf 58827831861259) (lf 927836090902626320) (lf 58827831861259) (lf 58827831861259)) (node (lf 130305886822541) (lf 882782498349154316) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040911015) (lf 882796797167697958) (lf 16040911015) (lf 16040911015))) (node (node (lf 43431850270731) (lf 3309933) (lf 43431850270731) (lf 43431850270731)) (node (lf 3557072917) (lf 116561118134300) (lf 3557072917) (lf 3557072917)) (node (lf 132506252353737) (lf 1004407181917274154) (lf 132506252353737) (lf 132506252353737)) (node (lf 69826438291535) (lf 8781587017975575740452) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 46731190509573) (lf 113262784528412) (lf 46731190509573) (lf 46731190509573)) (node (lf 12953575611) (lf 9371900839435329765406) (lf 12953575611) (lf 12953575611)) (node (lf 15101272277) (lf 738678308946083848) (lf 15101272277) (lf 15101272277)) (node (lf 16443662517) (lf 8707908142365311565886) (lf 16443662517) (lf 16443662517))) (node (node (lf 88521357615255) (lf 1144016568389754938) (lf 88521357615255) (lf 88521357615255)) (node (lf 57729796874311) (lf 8265096210403906191418) (lf 57729796874311) (lf 57729796874311)) (node (lf 141302345375905) (lf 936825693676109836) (lf 141302345375905) (lf 141302345375905)) (lf 17249067201)))) (node (node (node (node (lf 1138821) (lf 3227913) (lf 1138821) (lf 1138821)) (node (lf 303139) (lf 131954281152579) (lf 303139) (lf 303139)) (node (lf 128106595131529) (lf 1144027567935701070) (lf 128106595131529) (lf 128106595131529)) (node (lf 1990887) (lf 87970460073998) (lf 1990887) (lf 1990887))) (node (node (lf 9731907717) (lf 3457353) (lf 9731907717) (lf 9731907717)) (node (lf 129753983303820) (lf 7822320286348798918672) (lf 129753983303820) (lf 129753983303820)) (node (lf 131405532717199) (lf 140752454795278) (lf 131405532717199) (lf 131405532717199)) (node (lf 7449976939) (lf 1044932980823097394) (lf 7449976939) (lf 7449976939))) (node (node (lf 13892706439) (lf 3449251) (lf 13892706439) (lf 13892706439)) (node (lf 3825623079) (lf 1144046255204073500) (lf 3825623079) (lf 3825623079)) (node (lf 102762974726248130400632900) (lf 17181696048) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856946281) (lf 936853181466918960) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10671546515) (lf 927848736225869854) (lf 10671546515) (lf 10671546515)) (node (lf 1614019) (lf 927851485944463432) (lf 1614019) (lf 1614019)) (node (lf 2056413) (lf 140746615554056) (lf 2056413) (lf 2056413)) (node (lf 8255332411) (lf 1153055660595642472) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 1409359877) (lf 3522845) (lf 1409359877) (lf 1409359877)) (node (lf 15369347237) (lf 1008922875703066708) (lf 15369347237) (lf 15369347237)) (node (lf 13893214411) (lf 9372026966613175435342) (lf 13893214411) (lf 13893214411)) (node (lf 7315693637) (lf 6567779561946705330196) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624254603) (lf 3539285) (lf 13624254603) (lf 13624254603)) (node (lf 130854635782286) (lf 1144001175226662940) (lf 130854635782286) (lf 130854635782286)) (node (lf 53331750412305) (lf 116011228725310) (lf 53331750412305) (lf 53331750412305)) (node (lf 1941613) (lf 1044949473497514064) (lf 1941613) (lf 1941613))) (node (node (lf 10035389090457605734408) (lf 13087801379) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1531963) (lf 7822230222052832739358) (lf 1531963) (lf 1531963)) (node (lf 729159) (lf 1062972121565462608) (lf 729159) (lf 729159)) (node (lf 141303419363561) (lf 140753058463792) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 828750302433935496) (lf 131952938975299) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 125908377215173) (lf 900825490670551092) (lf 125908377215173) (lf 125908377215173)) (node (lf 6241820749) (lf 8781587002582412951560) (lf 6241820749) (lf 6241820749)) (lf 17248985309))) (node (node (node (lf 11074183301) (lf 3326247) (lf 11074183301) (lf 11074183301)) (node (lf 15637733513) (lf 6641539514444890226704) (lf 15637733513) (lf 15637733513)) (node (lf 114912724082885) (lf 1004417075240370184) (lf 114912724082885) (lf 114912724082885)) (node (lf 1892455) (lf 1153022669609173012) (lf 1892455) (lf 1892455))) (node (node (lf 95117487743109) (lf 3539297) (lf 95117487743109) (lf 95117487743109)) (node (lf 8929061900174174208146) (lf 1080962874132037660) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 123709085573321) (lf 1044957720103157796) (lf 123709085573321) (lf 123709085573321)) (node (lf 15906676941) (lf 7010564478907416199204) (lf 15906676941) (lf 15906676941))) (node (node (lf 936836693155217544) (lf 1144021517400522768) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1126002723126591642) (lf 1008911880251244574) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1826967) (lf 6789032397843495747592) (lf 1826967) (lf 1826967)) (node (lf 16846348531) (lf 8781532985775163473976) (lf 16846348531) (lf 16846348531))) (node (node (lf 12550627475) (lf 105565599850554) (lf 12550627475) (lf 12550627475)) (node (lf 5302181895) (lf 954868686601748538) (lf 5302181895) (lf 5302181895)) (node (lf 2089183) (lf 882793497290637324) (lf 2089183) (lf 2089183)) (lf 141304358985919))) (node (node (node (lf 13355835527) (lf 3506487) (lf 13355835527) (lf 13355835527)) (node (lf 10994736881380117200906) (lf 864790094165737488) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8707854107422429315212) (lf 1044957718492545036) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1908841) (lf 801734202898137130) (lf 1908841) (lf 1908841))) (node (node (lf 43432789794827) (lf 3244399) (lf 43432789794827) (lf 43432789794827)) (node (lf 101716973740197) (lf 918844280247222300) (lf 101716973740197) (lf 101716973740197)) (node (lf 8855446076609906966728) (lf 1071979318270083114) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 13503584176538450182222) (lf 140748628820006) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 83418980840616371454885892) (lf 131954482479132) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 17114341567) (lf 105565197271092) (lf 17114341567) (lf 17114341567)) (node (lf 1843417) (lf 801728703729385480) (lf 1843417) (lf 1843417)) (node (lf 16443416757) (lf 1153052359242137662) (lf 16443416757) (lf 16443416757))) (node (node (lf 105014032031887) (lf 109964048269379) (lf 105014032031887) (lf 105014032031887)) (node (lf 44535120437257) (lf 9371954898024021098554) (lf 44535120437257) (lf 44535120437257)) (node (lf 9445746397716005126304) (lf 7231952416195958210572) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 17248821441)))) (node (node (node (node (lf 1138823) (lf 3244301) (lf 1138823) (lf 1138823)) (node (lf 1351843) (lf 139650862661699) (lf 1351843) (lf 1351843)) (node (lf 7969930299079227113608) (lf 1080987068757049440) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1925315) (lf 1098966279539032078) (lf 1925315) (lf 1925315))) (node (node (lf 13490069641) (lf 3440973) (lf 13490069641) (lf 13490069641)) (node (lf 11476983951) (lf 9371900831738748370960) (lf 11476983951) (lf 11476983951)) (node (lf 8781650092566125297806) (lf 122605479002132) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449960491) (lf 936849888300892216) (lf 7449960491) (lf 7449960491))) (node (node (lf 9346855575561) (lf 3187075) (lf 9346855575561) (lf 9346855575561)) (node (lf 3825524759) (lf 900814494077878302) (lf 3825524759) (lf 3825524759)) (node (lf 134704738771141) (lf 1004407182856798264) (lf 134704738771141) (lf 134704738771141)) (node (lf 62129856913457) (lf 1098982770468175920) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12416376981) (lf 1080950779504255006) (lf 12416376981) (lf 12416376981)) (node (lf 46734412161093) (lf 1008919577772163150) (lf 46734412161093) (lf 46734412161093)) (node (lf 1826971) (lf 7674674271766769500168) (lf 1826971) (lf 1826971)) (lf 2056435))) (node (node (node (lf 2483134469) (lf 3473695) (lf 2483134469) (lf 2483134469)) (node (lf 125906229502117) (lf 1144037459110920227) (lf 125906229502117) (lf 125906229502117)) (node (lf 8634004080183119200394) (lf 9372026976508780085344) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 6778560549) (lf 9002749779680795328532) (lf 6778560549) (lf 6778560549))) (node (node (lf 11476885643) (lf 3473751) (lf 11476885643) (lf 11476885643)) (node (lf 167133284016144) (lf 109962706092060) (lf 167133284016144) (lf 167133284016144)) (node (lf 44535388905489) (lf 127558315409512) (lf 44535388905489) (lf 44535388905489)) (node (lf 13429734148749317144652) (lf 140751448309840) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 88520417992841) (lf 94567664214032) (lf 88520417992841) (lf 88520417992841)) (node (lf 3959840811) (lf 864793393640194078) (lf 3959840811) (lf 3959840811)) (node (lf 581655) (lf 1062977070374420584) (lf 581655) (lf 581655)) (node (lf 141303419347153) (lf 140753461166128) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 972878685320429704) (lf 105565196410932) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 117111747289221) (lf 1008911881727639604) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101305037) (lf 639588116121894924) (lf 15101305037) (lf 15101305037)) (lf 140754267570412))) (node (node (node (lf 1105927) (lf 3326251) (lf 1105927) (lf 1105927)) (node (lf 15637880969) (lf 7822131135164449013776) (lf 15637880969) (lf 15637880969)) (node (lf 112713566560397) (lf 1099000913752653832) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449927719) (lf 1153055654958497812) (lf 7449927719) (lf 7449927719))) (node (node (lf 774698310208405636) (lf 3260771) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3557187621) (lf 918836583665713180) (lf 3557187621) (lf 3557187621)) (node (lf 123709085573265) (lf 122606686961702) (lf 123709085573265) (lf 123709085573265)) (node (lf 8855504637150434525356) (lf 7010591500505180471332) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10134659219) (lf 13087637532) (lf 10134659219) (lf 10134659219)) (node (lf 21206876212) (lf 9371846796239801221150) (lf 21206876212) (lf 21206876212)) (node (lf 9076798002143725928598) (lf 720654014831771656) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2007157) (lf 8781587028970692018232) (lf 2007157) (lf 2007157))) (node (node (lf 1946329101) (lf 918841538850160698) (lf 1946329101) (lf 1946329101)) (node (lf 13490512007) (lf 8265042167208377647162) (lf 13490512007) (lf 13490512007)) (node (lf 12986944728738600517712) (lf 1071944681640542220) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 140204578824383))) (node (node (node (lf 40133315338247) (lf 3195197) (lf 40133315338247) (lf 40133315338247)) (node (lf 102815948431499) (lf 9371756716550672252944) (lf 102815948431499) (lf 102815948431499)) (node (lf 43435743043599) (lf 140746884276236) (lf 43435743043599) (lf 43435743043599)) (node (lf 7047258185) (lf 97867272699952) (lf 7047258185) (lf 7047258185))) (node (node (lf 113809185431691) (lf 3441009) (lf 113809185431691) (lf 113809185431691)) (node (lf 134702322573477) (lf 1144024264971190300) (lf 134702322573477) (lf 134702322573477)) (node (lf 8855446076609906933904) (lf 122607894986800) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132507192058063) (lf 1153025969620500522) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12147925125) (lf 107213927727134) (lf 12147925125) (lf 12147925125)) (node (lf 140200551866527) (lf 105565599924282) (lf 140200551866527) (lf 140200551866527)) (node (lf 1007709) (lf 936836692550746120) (lf 1007709) (lf 1007709)) (node (lf 17114783975) (lf 1153049061109858372) (lf 17114783975) (lf 17114783975))) (node (node (lf 8191210140627843072142) (lf 113262583898190) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 99135164195684672269221896) (lf 954873085050912840) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 876647) (lf 1153022669072302092) (lf 876647) (lf 876647)) (lf 3195139))))) (node (node (node (node (node (lf 90117) (lf 3293443) (lf 90117) (lf 90117)) (node (lf 106113677910161) (lf 116561320345684) (lf 106113677910161) (lf 106113677910161)) (node (lf 110514274869385) (lf 954875284074168396) (lf 110514274869385) (lf 110514274869385)) (node (lf 106994141370981130044981282) (lf 8560226075896518934540) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1188989885118226438) (lf 3178821) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 8633913990596238000266) (lf 900825488254631952) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 100949364644900102929432590) (lf 122605076348942) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15638257865) (lf 127554087092272) (lf 15638257865) (lf 15638257865))) (node (node (lf 113810124972175) (lf 3391859) (lf 113810124972175) (lf 113810124972175)) (node (lf 134702322458773) (lf 954876376337989660) (lf 134702322458773) (lf 134702322458773)) (node (lf 1745107) (lf 127557509644336) (lf 1745107) (lf 1745107)) (node (lf 17114718443) (lf 882806686598234160) (lf 17114718443) (lf 17114718443))) (node (node (lf 1237015) (lf 837759151492251678) (lf 1237015) (lf 1237015)) (node (lf 106115624272032) (lf 109964049088584) (lf 106115624272032) (lf 106115624272032)) (node (lf 1007691) (lf 140748226887688) (lf 1007691) (lf 1007691)) (node (lf 206715971371064) (lf 8781713142954398154832) (lf 206715971371064) (lf 206715971371064)))) (node (node (node (lf 1335435) (lf 3424531) (lf 1335435) (lf 1335435)) (node (lf 1315079680977813508) (lf 1144024269602144328) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 1663051) (lf 9371954905720602493000) (lf 1663051) (lf 1663051)) (node (lf 8929278100447367282850) (lf 1153025967741452302) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 2885787659) (lf 3457359) (lf 2885787659) (lf 2885787659)) (node (lf 12819161231) (lf 837756396002066460) (lf 12819161231) (lf 12819161231)) (node (lf 53331750412365) (lf 1062972117538930708) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906726059) (lf 1044939577892864062) (lf 15906726059) (lf 15906726059))) (node (node (lf 44533509398543) (lf 3359103) (lf 44533509398543) (lf 44533509398543)) (node (lf 1396149972701069334) (lf 1080958479173025822) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 134705007206549) (lf 1062972120357503038) (lf 134705007206549) (lf 134705007206549)) (node (lf 62129454063665) (lf 1062963868517138480) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14563942549) (lf 12886310947) (lf 14563942549) (lf 14563942549)) (node (lf 55531042086981) (lf 1144037462198173792) (lf 55531042086981) (lf 55531042086981)) (node (lf 1663131) (lf 8707718961494147710984) (lf 1663131) (lf 1663131)) (lf 17114816699))) (node (node (node (lf 9463472261) (lf 3227941) (lf 9463472261) (lf 9463472261)) (node (lf 1892519) (lf 94567663894544) (lf 1892519) (lf 1892519)) (node (lf 59928551661581) (lf 1004393985495842824) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443613413) (lf 6789203541226405904404) (lf 16443613413) (lf 16443613413))) (node (node (lf 15944059559941) (lf 3318163) (lf 15944059559941) (lf 15944059559941)) (node (lf 102816485367955) (lf 139649520484380) (lf 102816485367955) (lf 102816485367955)) (node (lf 53331750363153) (lf 1004396186398179364) (lf 53331750363153) (lf 53331750363153)) (node (lf 130307900154029) (lf 1071986464424575084) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 114909770817677) (lf 107215269789712) (lf 114909770817677) (lf 114909770817677)) (node (lf 105015911276699) (lf 8264979101420431556638) (lf 105015911276699) (lf 105015911276699)) (node (lf 2023641) (lf 1071986468652433516) (lf 2023641) (lf 2023641)) (node (lf 1153054011597586640) (lf 1153022671622438962) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 1946378251) (lf 1008913530995081268) (lf 1946378251) (lf 1946378251)) (node (lf 8412670170696942895236) (lf 9371900851529957670964) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1826911) (lf 1153002877862707212) (lf 1826911) (lf 1826911)) (lf 2089087))) (node (node (node (lf 2617434119) (lf 3326257) (lf 2617434119) (lf 2617434119)) (node (lf 127555698213000) (lf 105564660170768) (lf 127555698213000) (lf 127555698213000)) (node (lf 130306155323533) (lf 1004392886252634124) (lf 130306155323533) (lf 130306155323533)) (node (lf 15638257831) (lf 1044925284241702948) (lf 15638257831) (lf 15638257831))) (node (node (lf 918828891648401540) (lf 3178861) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7852204085) (lf 109964048269340) (lf 7852204085) (lf 7852204085)) (node (lf 132506252353741) (lf 1071979318001647654) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856897103) (lf 7674728330355460833316) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 7748434236364146507923) (lf 13087801372) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8523341883) (lf 9371873817837565493278) (lf 8523341883) (lf 8523341883)) (node (lf 6510288969) (lf 720657313366704136) (lf 6510288969) (lf 6510288969)) (node (lf 7852433461) (lf 8560226103384309628990) (lf 7852433461) (lf 7852433461))) (node (node (lf 10551960982613777399822) (lf 1008913531397734458) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1646665) (lf 7822347331036307374138) (lf 1646665) (lf 1646665)) (node (lf 123709890896033) (lf 1153012773467504652) (lf 123709890896033) (lf 123709890896033)) (lf 9408965512754617893054)))) (node (node (node (node (lf 155659) (lf 3514795) (lf 155659) (lf 155659)) (node (lf 15101075617) (lf 123158390112352) (lf 15101075617) (lf 15101075617)) (node (lf 128107132035269) (lf 954876383585796174) (lf 128107132035269) (lf 128107132035269)) (node (lf 1876163) (lf 1153049057351761932) (lf 1876163) (lf 1876163))) (node (node (lf 1122439) (lf 3375433) (lf 1122439) (lf 1122439)) (node (lf 130303739076749) (lf 1008911879311720464) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912858267791) (lf 1044957718626762766) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175145161) (lf 17181179952) (lf 16175145161) (lf 16175145161))) (node (node (lf 13892706443) (lf 3375481) (lf 13892706443) (lf 13892706443)) (node (lf 1098977826827436180) (lf 1144030862041055260) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1744981) (lf 130856044576816) (lf 1744981) (lf 1744981)) (node (lf 17114718415) (lf 1071957873766367280) (lf 17114718415) (lf 17114718415))) (node (node (lf 1237139) (lf 900827138461597726) (lf 1237139) (lf 1237139)) (node (lf 140750441873568) (lf 123158188621920) (lf 140750441873568) (lf 140750441873568)) (node (lf 1827037) (lf 828737101985349640) (lf 1827037) (lf 1827037)) (node (lf 8523833459) (lf 8781713156148537688168) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 7158066364012550996100) (lf 3391773) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10773348927598900822020) (lf 1008919579315667022) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7181295691) (lf 9371954907919625748556) (lf 7181295691) (lf 7181295691)) (node (lf 7047258181) (lf 936836693356052500) (lf 7047258181) (lf 7047258181))) (node (node (lf 9597722763) (lf 3391829) (lf 9597722763) (lf 9597722763)) (node (lf 104465014505614) (lf 954849988058529820) (lf 104465014505614) (lf 104465014505614)) (node (lf 62127843434569) (lf 122606956314666) (lf 62127843434569) (lf 62127843434569)) (node (lf 16846250155) (lf 1062957274937262148) (lf 16846250155) (lf 16846250155))) (node (node (lf 44533509398537) (lf 3473791) (lf 44533509398537) (lf 44533509398537)) (node (lf 12953526453) (lf 7379508364282998194206) (lf 12953526453) (lf 12953526453)) (node (lf 9003002018649834406036) (lf 1062972120760156228) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192107241) (lf 1062977062656868400) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12416458889) (lf 112161730093132) (lf 12416458889) (lf 12416458889)) (node (lf 117111747322053) (lf 8264979113515059462196) (lf 117111747322053) (lf 117111747322053)) (node (lf 6510321749) (lf 1153029265873731592) (lf 6510321749) (lf 6510321749)) (lf 17249034477))) (node (node (node (lf 10000375941) (lf 3162407) (lf 10000375941) (lf 10000375941)) (node (lf 15637733541) (lf 1008885487810871312) (lf 15637733541) (lf 15637733541)) (node (lf 100344827939109294114947084) (lf 936823494854443016) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16443547813) (lf 1153019371074240532) (lf 16443547813) (lf 16443547813))) (node (node (lf 95117487743115) (lf 3473761) (lf 95117487743115) (lf 95117487743115)) (node (lf 837768498751226002) (lf 918833285130780700) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 123709085573325) (lf 1004407181514620964) (lf 123709085573325) (lf 123709085573325)) (node (lf 16175177933) (lf 882795691481890852) (lf 16175177933) (lf 16175177933))) (node (node (lf 936828446616682632) (lf 954870333050617872) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1126004372998078634) (lf 918839887703670814) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1728663) (lf 5239505895649074839560) (lf 1728663) (lf 1728663)) (node (lf 16577896691) (lf 9002866893062316474424) (lf 16577896691) (lf 16577896691))) (node (node (lf 10671579283) (lf 1144013269854871604) (lf 10671579283) (lf 10671579283)) (node (lf 6912811079) (lf 900825491073204282) (lf 6912811079) (lf 6912811079)) (node (lf 778271) (lf 87970325856268) (lf 778271) (lf 778271)) (lf 14093884496544365527102))) (node (node (node (lf 13355786375) (lf 3359031) (lf 13355786375) (lf 13355786375)) (node (lf 1342104577679573002) (lf 954857688666898448) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 8707854109071898132676) (lf 1004410478438940684) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16577781927) (lf 936839992696242214) (lf 16577781927) (lf 16577781927))) (node (node (lf 17043571204103) (lf 3342701) (lf 17043571204103) (lf 17043571204103)) (node (lf 7852171301) (lf 123158187999260) (lf 7852171301) (lf 7852171301)) (node (lf 123709085524113) (lf 1004410480452206634) (lf 123709085524113) (lf 123709085524113)) (node (lf 13503584177088541573222) (lf 9002947946860493013028) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 46732801187861) (lf 116559171977244) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115691405471) (lf 9371954882630858309662) (lf 106115691405471) (lf 106115691405471)) (node (lf 14564368585) (lf 747685508200841224) (lf 14564368585) (lf 14564368585)) (node (lf 134706483601589) (lf 8781695118660283990078) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 88521357615247) (lf 1144021520219095098) (lf 88521357615247) (lf 88521357615247)) (node (lf 44535120453641) (lf 8855392020763685584954) (lf 44535120453641) (lf 44535120453641)) (node (lf 9445746397716005191888) (lf 140746883989516) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 141304358904001)))) (node (node (node (node (lf 1204357) (lf 3293449) (lf 1204357) (lf 1204357)) (node (lf 319523) (lf 131954483134576) (lf 319523) (lf 319523)) (node (lf 128107668971721) (lf 1008922877649223764) (lf 128107668971721) (lf 128107668971721)) (node (lf 1892547) (lf 801728704132038670) (lf 1892547) (lf 1892547))) (node (node (lf 1122437) (lf 3244363) (lf 1122437) (lf 1122437)) (node (lf 1062944631225090188) (lf 9371846788543219826704) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 131405532684431) (lf 122606285127700) (lf 131405532684431) (lf 131405532684431)) (node (lf 8255283307) (lf 1098976176351641650) (lf 8255283307) (lf 8255283307))) (node (node (lf 13892837519) (lf 3473785) (lf 13892837519) (lf 13892837519)) (node (lf 3825623063) (lf 810742501530304542) (lf 3825623063) (lf 3825623063)) (node (lf 102762089264516544363790356) (lf 1004407182454145074) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856946257) (lf 1044939574134423600) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10671546503) (lf 954870333990141982) (lf 10671546503) (lf 10671546503)) (node (lf 1630403) (lf 1008916279237279816) (lf 1630403) (lf 1630403)) (node (lf 1810587) (lf 6789203534629336137736) (lf 1810587) (lf 1810587)) (node (lf 8255266875) (lf 1153052362329145452) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 2483101701) (lf 3359007) (lf 2483101701) (lf 2483101701)) (node (lf 12148056197) (lf 1008922871206674499) (lf 12148056197) (lf 12148056197)) (node (lf 15772262603) (lf 8855446078252865290324) (lf 15772262603) (lf 15772262603)) (node (lf 7315693605) (lf 6789140490831622602772) (lf 7315693605) (lf 7315693605))) (node (node (lf 10403045515) (lf 3359063) (lf 10403045515) (lf 10403045515)) (node (lf 130854635749518) (lf 98967589650460) (lf 130854635749518) (lf 130854635749518)) (node (lf 62127843434513) (lf 122608298491966) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129722712141) (lf 1062963872007028816) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 79724190736521) (lf 107212047613968) (lf 79724190736521) (lf 79724190736521)) (node (lf 4228341811) (lf 8264952079822667284510) (lf 4228341811) (lf 4228341811)) (node (lf 729111) (lf 1071979320820219984) (lf 729111) (lf 729111)) (node (lf 141303419363537) (lf 1071986461069115440) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 972865490509791368) (lf 139651064365182) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 117111478853765) (lf 918839889180065844) (lf 117111478853765) (lf 117111478853765)) (node (lf 6241820701) (lf 9002947931467330224136) (lf 6241820701) (lf 6241820701)) (lf 17248919773))) (node (node (node (lf 13221666949) (lf 3162411) (lf 13221666949) (lf 13221666949)) (node (lf 12416491657) (lf 6862900443329807499280) (lf 12416491657) (lf 12416491657)) (node (lf 130306155323595) (lf 1044957718224109576) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449944167) (lf 7674701299961603538964) (lf 7449944167) (lf 7449944167))) (node (node (lf 112709673787525) (lf 3162467) (lf 112709673787525) (lf 112709673787525)) (node (lf 1089973376418857106) (lf 1144013269854748700) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 132505178595529) (lf 1062972118612672548) (lf 132505178595529) (lf 132505178595529)) (node (lf 15906676909) (lf 7674647265562168016932) (lf 15906676909) (lf 15906676909))) (node (node (lf 1204243) (lf 89620801110044) (lf 1204243) (lf 1204243)) (node (lf 9224227823600260169882) (lf 1080969474289303582) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2023623) (lf 7010393326728413020168) (lf 2023623) (lf 2023623)) (node (lf 16577880243) (lf 1153029269094957112) (lf 16577880243) (lf 16577880243))) (node (node (lf 12550627467) (lf 105565599064122) (lf 12550627467) (lf 12550627467)) (node (lf 6912794631) (lf 1008911882130292794) (lf 6912794631) (lf 6912794631)) (node (lf 1826975) (lf 936836692819181580) (lf 1826975) (lf 1826975)) (lf 141304358953199))) (node (node (node (lf 13356032135) (lf 3522871) (lf 13356032135) (lf 13356032135)) (node (lf 12550774955) (lf 7822230214356251344912) (lf 12550774955) (lf 12550774955)) (node (lf 8707854109071898083468) (lf 1071933684510777356) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584161895) (lf 855777398426681386) (lf 7584161895) (lf 7584161895))) (node (node (lf 43432789794823) (lf 3285391) (lf 43432789794823) (lf 43432789794823)) (node (lf 101716973740181) (lf 954873077803057180) (lf 101716973740181) (lf 101716973740181)) (node (lf 8265082710607389065360) (lf 1099000916034355242) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 140203907735787) (lf 1153025969352065062) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12147925139) (lf 139651063988252) (lf 12147925139) (lf 12147925139)) (node (lf 140200686117023) (lf 1008905284121002036) (lf 140200686117023) (lf 140200686117023)) (node (lf 1777865) (lf 828750301493657608) (lf 1777865) (lf 1777865)) (node (lf 134705544077493) (lf 8560226106682844512324) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 8191075032088930599054) (lf 109964250579016) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 57729259970569) (lf 9372026955618059157562) (lf 57729259970569) (lf 57729259970569)) (node (lf 843877) (lf 7674674273965792755724) (lf 843877) (lf 843877)) (lf 1157564758318907584)))) (node (node (node (node (lf 1204359) (lf 3457297) (lf 1204359) (lf 1204359)) (node (lf 1368227) (lf 139651064529022) (lf 1368227) (lf 1368227)) (node (lf 8560226109437932765320) (lf 1144037463540351072) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1925283) (lf 140748226936846) (lf 1925283) (lf 1925283))) (node (node (lf 13490069641) (lf 3457357) (lf 13490069641) (lf 13490069641)) (node (lf 16040419495) (lf 9371954874934276915216) (lf 16040419495) (lf 16040419495)) (node (lf 8781650092566125265038) (lf 950357387842568212) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7181262891) (lf 1062950677867495480) (lf 7181262891) (lf 7181262891))) (node (node (lf 26939175854093) (lf 3219847) (lf 26939175854093) (lf 26939175854093)) (node (lf 4228276263) (lf 918828892587393054) (lf 4228276263) (lf 4228276263)) (node (lf 119311307415701) (lf 1071979319209607224) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129856716849) (lf 140750239547440) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10805764233) (lf 1080971123556745246) (lf 10805764233) (lf 10805764233)) (node (lf 55530505183301) (lf 1144027566593523790) (lf 55530505183301) (lf 55530505183301)) (node (lf 1728715) (lf 9002839845076273135624) (lf 1728715) (lf 1728715)) (lf 2056427))) (node (node (node (lf 4630618117) (lf 3490079) (lf 4630618117) (lf 4630618117)) (node (lf 8412526040113556504708) (lf 1144037459110920259) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1679437) (lf 1004379691844468744) (lf 1679437) (lf 1679437)) (node (lf 15906709733) (lf 1153011674492731412) (lf 15906709733) (lf 15906709733))) (node (node (lf 13624500363) (lf 3490135) (lf 13624500363) (lf 13624500363)) (node (lf 1466419) (lf 112161729380380) (lf 1466419) (lf 1466419)) (node (lf 62128917192781) (lf 130856850292846) (lf 62128917192781) (lf 62128917192781)) (node (lf 1639370194860933196) (lf 1062977066146562152) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 114908697059465) (lf 810727101253836816) (lf 114908697059465) (lf 114908697059465)) (node (lf 3959775259) (lf 7379535385880762466334) (lf 3959775259) (lf 3959775259)) (node (lf 12617996333166321254422) (lf 1071984268823871592) (lf 12617996333166321254422) (lf 12617996333166321254422)) (node (lf 141303419314385) (lf 140753863868464) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 972878685320413320) (lf 107215270084660) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 125907840311429) (lf 1080969475765698612) (lf 125907840311429) (lf 125907840311429)) (node (lf 1843421) (lf 7010402336126691033100) (lf 1843421) (lf 1843421)) (lf 140754267570396))) (node (node (node (lf 1006706695) (lf 3178801) (lf 1006706695) (lf 1006706695)) (node (lf 101166211170440) (lf 8264852992934283558928) (lf 101166211170440) (lf 101166211170440)) (node (lf 130306155323589) (lf 140752454746120) (lf 130306155323589) (lf 130306155323589)) (node (lf 6912794663) (lf 90170691289124) (lf 6912794663) (lf 6912794663))) (node (node (lf 918813498284261508) (lf 3309923) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3557187605) (lf 954865381221548060) (lf 3557187605) (lf 3557187605)) (node (lf 132505178595473) (lf 1004410480183771174) (lf 132505178595473) (lf 132505178595473)) (node (lf 1957999) (lf 9002839860469435924516) (lf 1957999) (lf 1957999))) (node (node (lf 10403094675) (lf 107214866432028) (lf 10403094675) (lf 10403094675)) (node (lf 21206876188) (lf 7822338308443889827870) (lf 21206876188) (lf 21206876188)) (node (lf 1777753) (lf 639585917098639368) (lf 1777753) (lf 1777753)) (node (lf 7852679253) (lf 8707908139066776682552) (lf 7852679253) (lf 7852679253))) (node (node (lf 10478164980977407000588) (lf 927848738104918074) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 15503843527) (lf 9371846811632964010042) (lf 15503843527) (lf 15503843527)) (node (lf 1585320401457348696) (lf 1098966279404814348) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 9445881521099734106334))) (node (node (node (lf 40133315338245) (lf 3244349) (lf 40133315338245) (lf 40133315338245)) (node (lf 129205167038635) (lf 864793392700669968) (lf 129205167038635) (lf 129205167038635)) (node (lf 61028197523471) (lf 140752454778892) (lf 61028197523471) (lf 61028197523471)) (node (lf 7584161865) (lf 101165807632432) (lf 7584161865) (lf 7584161865))) (node (node (lf 87420906365063) (lf 3457393) (lf 87420906365063) (lf 87420906365063)) (node (lf 134702322573461) (lf 954875276826345500) (lf 134702322573461) (lf 134702322573461)) (node (lf 8855446076609772716176) (lf 122608297689136) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16175194343) (lf 828760191729549360) (lf 16175194343) (lf 16175194343))) (node (node (lf 14295408773) (lf 810734797835231262) (lf 14295408773) (lf 14295408773)) (node (lf 17114325151) (lf 927843789363068986) (lf 17114325151) (lf 17114325151)) (node (lf 761883) (lf 1044923083607834632) (lf 761883) (lf 761883)) (node (lf 139654554599654) (lf 8707908152260916215888) (lf 139654554599654) (lf 139654554599654))) (node (node (lf 8191210140077751713934) (lf 113262785462350) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 99135754527527676485877768) (lf 1008916280579457096) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 942183) (lf 7674701295563557027852) (lf 942183) (lf 942183)) (lf 3219847))))) (node (node (node (node (node (lf 155653) (lf 3326211) (lf 155653) (lf 155653)) (node (lf 123705863954577) (lf 123158187999267) (lf 123705863954577) (lf 123705863954577)) (node (lf 128107132035271) (lf 1008918479602712652) (lf 128107132035271) (lf 128107132035271)) (node (lf 1892581) (lf 8781587004781436207116) (lf 1892581) (lf 1892581))) (node (node (lf 1188989885118226436) (lf 3227973) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 95119232770189) (lf 918839886764146704) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644899552838074382) (lf 1004407180038225934) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132506789388489) (lf 129753110380592) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 13892722831) (lf 3178869) (lf 13892722831) (lf 13892722831)) (node (lf 828761849185206420) (lf 1144027563506122780) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1728707) (lf 127558314950704) (lf 1728707) (lf 1728707)) (node (lf 140203773452495) (lf 936849882931986480) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 188435) (lf 878304192522305566) (lf 188435) (lf 188435)) (node (lf 140750441922744) (lf 112163072344140) (lf 140750441922744) (lf 140750441922744)) (node (lf 614427) (lf 7674584199774221926408) (lf 614427) (lf 614427)) (node (lf 206715166064696) (lf 9003074071839315427408) (lf 206715166064696) (lf 206715166064696)))) (node (node (node (lf 1597579) (lf 3178773) (lf 1597579) (lf 1597579)) (node (lf 1315106070263537698) (lf 1008918479804039244) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 5302231115) (lf 8265069198701746569292) (lf 5302231115) (lf 5302231115)) (node (lf 1876069) (lf 7674728318260832927758) (lf 1876069) (lf 1876069))) (node (node (lf 2885804043) (lf 3490127) (lf 2885804043) (lf 2885804043)) (node (lf 16040583335) (lf 105563719712796) (lf 16040583335) (lf 16040583335)) (node (lf 62127843434573) (lf 140752454844436) (lf 62127843434573) (lf 62127843434573)) (node (lf 16846282987) (lf 140750240350270) (lf 16846282987) (lf 16846282987))) (node (node (lf 26939175837705) (lf 3383707) (lf 26939175837705) (lf 26939175837705)) (node (lf 1515577) (lf 1144008873956327454) (lf 1515577) (lf 1515577)) (node (lf 134704470204565) (lf 1071979319612260414) (lf 134704470204565) (lf 134704470204565)) (node (lf 13577312605488510992464) (lf 1071971067906097200) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12416360585) (lf 12886311075) (lf 12416360585) (lf 12416360585)) (node (lf 46734412128261) (lf 1144046258291196016) (lf 46734412128261) (lf 46734412128261)) (node (lf 2056347) (lf 8781505937789120135176) (lf 2056347) (lf 2056347)) (lf 16846315707))) (node (node (node (lf 10000343173) (lf 3260709) (lf 10000343173) (lf 10000343173)) (node (lf 15503515783) (lf 810727101253779472) (lf 15503515783) (lf 15503515783)) (node (lf 100344827939109294114947140) (lf 1004396184519131144) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906676933) (lf 7010564470111323176980) (lf 15906676933) (lf 15906676933))) (node (node (lf 42333143965709) (lf 3375457) (lf 42333143965709) (lf 42333143965709)) (node (lf 133603213615283) (lf 837768490630152220) (lf 133603213615283) (lf 133603213615283)) (node (lf 62127843385361) (lf 122606552743972) (lf 62127843385361) (lf 62127843385361)) (node (lf 16175177957) (lf 140753327358060) (lf 16175177957) (lf 16175177957))) (node (node (lf 114909770817673) (lf 900827137522073616) (lf 114909770817673) (lf 114909770817673)) (node (lf 102816351084699) (lf 8855274911780210950174) (lf 102816351084699) (lf 102816351084699)) (node (lf 1777815) (lf 1099008066416705644) (lf 1777815) (lf 1777815)) (node (lf 1990771) (lf 9002866889763781591090) (lf 1990771) (lf 1990771))) (node (node (lf 3959660571) (lf 1080962874132160564) (lf 3959660571) (lf 3959660571)) (node (lf 8412670172895966150788) (lf 8855446060660679245876) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 794719) (lf 738678309214519308) (lf 794719) (lf 794719)) (lf 1720444884832075870))) (node (node (node (lf 4765048839) (lf 3162419) (lf 4765048839) (lf 4765048839)) (node (lf 127555698196616) (lf 900814493138354192) (lf 127555698196616) (lf 127555698196616)) (node (lf 130306960629957) (lf 1004393985764278284) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577847527) (lf 1098968479770247204) (lf 16577847527) (lf 16577847527))) (node (node (lf 1171471) (lf 3195245) (lf 1171471) (lf 1171471)) (node (lf 31339638464533) (lf 112163071557660) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709085556881) (lf 140752454991910) (lf 123709085556881) (lf 123709085556881)) (node (lf 69826572574799) (lf 8560226089090658467876) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1220629) (lf 109964249595932) (lf 1220629) (lf 1220629)) (node (lf 69823216705567) (lf 8265096195010743402526) (lf 69823216705567) (lf 69823216705567)) (node (lf 794713) (lf 7674512142180183867400) (lf 794713) (lf 794713)) (node (lf 13724904574675183108148) (lf 8707800055974254477374) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10551960982613777367054) (lf 1080971125435793466) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 44535120453701) (lf 8265069188806141919290) (lf 44535120453701) (lf 44535120453701)) (node (lf 141302345441489) (lf 1153014972490792972) (lf 141302345441489) (lf 141302345441489)) (lf 17249067249)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178761) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123708011454609) (lf 131954281152547) (lf 123708011454609) (lf 123708011454609)) (node (lf 114912455598217) (lf 1008919579114340430) (lf 114912455598217) (lf 114912455598217)) (node (lf 1876131) (lf 1153052355886694412) (lf 1876131) (lf 1876131))) (node (node (lf 13490004103) (lf 3408201) (lf 13490004103) (lf 13490004103)) (node (lf 95119165653132) (lf 1080969473349779472) (lf 95119165653132) (lf 95119165653132)) (node (lf 131405666967695) (lf 1062972117136277518) (lf 131405666967695) (lf 131405666967695)) (node (lf 1080992019110461640) (lf 855781796473192498) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10671480967) (lf 3408249) (lf 10671480967) (lf 10671480967)) (node (lf 1098979476296204436) (lf 1080987063388209180) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 64327672045589) (lf 130856849883184) (lf 64327672045589) (lf 64327672045589)) (node (lf 9372026984762366017742) (lf 1098979471933243440) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1302679) (lf 918821190502735902) (lf 1302679) (lf 1302679)) (node (lf 1597507) (lf 131954281644144) (lf 1597507) (lf 1597507)) (node (lf 1810643) (lf 855758700152225800) (lf 1810643) (lf 1810643)) (node (lf 8523833451) (lf 1153051262549065832) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 1089541) (lf 3440925) (lf 1089541) (lf 1089541)) (node (lf 12148121765) (lf 1144027568137027662) (lf 12148121765) (lf 12148121765)) (node (lf 5302214667) (lf 8855446074954330406990) (lf 5302214667) (lf 5302214667)) (node (lf 7047258149) (lf 1044923084413141012) (lf 7047258149) (lf 7047258149))) (node (node (lf 10403029131) (lf 3424597) (lf 10403029131) (lf 10403029131)) (node (lf 130854635782310) (lf 1008893184392282140) (lf 130854635782310) (lf 130854635782310)) (node (lf 44535523123217) (lf 14161281072) (lf 44535523123217) (lf 44535523123217)) (node (lf 15772246187) (lf 1071964474192019524) (lf 15772246187) (lf 15772246187))) (node (node (lf 10035389073414974177288) (lf 3506559) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1515701) (lf 7527082316872943042590) (lf 1515701) (lf 1515701)) (node (lf 9003002017000365523092) (lf 1099000917779185732) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303419363565) (lf 1071984262045827120) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 14563942537) (lf 123156846370912) (lf 14563942537) (lf 14563942537)) (node (lf 125907840344261) (lf 8855274923874838855732) (lf 125907840344261) (lf 125907840344261)) (node (lf 6510321741) (lf 8560226073697495678984) (lf 6510321741) (lf 6510321741)) (lf 16846332141))) (node (node (node (lf 11074117765) (lf 3211559) (lf 11074117765) (lf 11074117765)) (node (lf 12416508041) (lf 1143993478645252112) (lf 12416508041) (lf 12416508041)) (node (lf 100344827939107644646129676) (lf 950373879711924232) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15369543845) (lf 8560117993903508357140) (lf 15369543845) (lf 15369543845))) (node (node (lf 112709673787531) (lf 3490145) (lf 112709673787531) (lf 112709673787531)) (node (lf 1089973376486105250) (lf 927840484519739420) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 132505178595533) (lf 1004417077119418404) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175177901) (lf 936838887815643172) (lf 16175177901) (lf 16175177901))) (node (node (lf 936836693155233932) (lf 1008913528579162128) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1126004372998078618) (lf 927847086958428190) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1827015) (lf 720652915320127496) (lf 1827015) (lf 1827015)) (node (lf 16846332147) (lf 7674728341350577111096) (lf 16846332147) (lf 16846332147))) (node (node (lf 10671579275) (lf 1144021519816441908) (lf 10671579275) (lf 10671579275)) (node (lf 4899528711) (lf 918839889582719034) (lf 4899528711) (lf 4899528711)) (node (lf 1843423) (lf 828750301762093068) (lf 1843423) (lf 1843423)) (lf 141304358985975))) (node (node (node (lf 10134610055) (lf 3408183) (lf 10134610055) (lf 10134610055)) (node (lf 1342130966965346338) (lf 1008900884195442704) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 8117504253868195217548) (lf 950373879980359692) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15503777959) (lf 1044926383753330726) (lf 15503777959) (lf 15503777959))) (node (node (lf 43431850270727) (lf 3162479) (lf 43431850270727) (lf 43431850270727)) (node (lf 7852171285) (lf 131954281152540) (lf 7852171285) (lf 7852171285)) (node (lf 132505178546321) (lf 1004417077522071594) (lf 132505178546321) (lf 132505178546321)) (node (lf 13503521126143666995278) (lf 1153035864822644772) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 10182836931262867980292) (lf 116561319460892) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 140200686117051) (lf 9372026940224896368670) (lf 140200686117051) (lf 140200686117051)) (node (lf 1777877) (lf 765699906710355976) (lf 1777877) (lf 1777877)) (node (lf 16443547861) (lf 1153049060707205182) (lf 16443547861) (lf 16443547861))) (node (node (lf 105014166282395) (lf 109964048269347) (lf 105014166282395) (lf 105014166282395)) (node (lf 57729259986953) (lf 9371900854828492554298) (lf 57729259986953) (lf 57729259986953)) (node (lf 8302034753247350751392) (lf 7674647252368028483596) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 17248952545)))) (node (node (node (node (lf 1335429) (lf 3326217) (lf 1335429) (lf 1335429)) (node (lf 352291) (lf 139650862661667) (lf 352291) (lf 352291)) (node (lf 128107132035209) (lf 1080980471687282772) (lf 128107132035209) (lf 128107132035209)) (node (lf 1892515) (lf 936836692953399310) (lf 1892515) (lf 1892515))) (node (node (lf 13490004101) (lf 3375437) (lf 13490004101) (lf 13490004101)) (node (lf 129753983254668) (lf 7822347307946563190800) (lf 129753983254668) (lf 129753983254668)) (node (lf 8781650092566125297862) (lf 950349691261059092) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7315742763) (lf 140749435043890) (lf 7315742763) (lf 7315742763))) (node (node (lf 7600770206283894702214) (lf 3506553) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 4228325415) (lf 837764099294576670) (lf 4228325415) (lf 4228325415)) (node (lf 102762974726248130400632852) (lf 1004410480989077554) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856946225) (lf 1062953972912341040) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10805764245) (lf 1008913529518686238) (lf 10805764245) (lf 10805764245)) (node (lf 1663171) (lf 1080976072298594380) (lf 1663171) (lf 1663171)) (node (lf 1827019) (lf 7674647250169005228040) (lf 1827019) (lf 1827019)) (lf 13946306040905086091322))) (node (node (node (lf 4630585349) (lf 3408159) (lf 4630585349) (lf 4630585349)) (node (lf 15369412773) (lf 1008922877850550356) (lf 15369412773) (lf 15369412773)) (node (lf 13758980235) (lf 9371954912317672259668) (lf 13758980235) (lf 13758980235)) (node (lf 7852564549) (lf 7010501419716539875348) (lf 7852564549) (lf 7852564549))) (node (node (lf 11476787339) (lf 3408215) (lf 11476787339) (lf 11476787339)) (node (lf 20401496080) (lf 102266124582940) (lf 20401496080) (lf 20401496080)) (node (lf 53331750395977) (lf 116012436684880) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129722662989) (lf 1071971071261786192) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 88520417992845) (lf 734173610343907344) (lf 88520417992845) (lf 88520417992845)) (node (lf 4228341803) (lf 8855247890182446678046) (lf 4228341803) (lf 4228341803)) (node (lf 680007) (lf 140752455336016) (lf 680007) (lf 680007)) (node (lf 141303419347177) (lf 1099008059235991600) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 972878685320429716) (lf 105565196288035) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 125907571875973) (lf 927847088434823220) (lf 125907571875973) (lf 125907571875973)) (node (lf 6241755165) (lf 1153035862943596552) (lf 6241755165) (lf 6241755165)) (lf 16443613405))) (node (node (node (lf 13221798021) (lf 3195179) (lf 13221798021) (lf 13221798021)) (node (lf 15637880997) (lf 864777999537651728) (lf 15637880997) (lf 15637880997)) (node (lf 114912724082829) (lf 1062972116733624328) (lf 114912724082829) (lf 114912724082829)) (node (lf 7047274535) (lf 9002947938064399990804) (lf 7047274535) (lf 7047274535))) (node (node (lf 112711552868493) (lf 3195235) (lf 112711552868493) (lf 112711552868493)) (node (lf 1482805) (lf 105565598990364) (lf 1482805) (lf 1482805)) (node (lf 114912858284177) (lf 1071979317867429924) (lf 114912858284177) (lf 114912858284177)) (node (lf 130307497500845) (lf 9002812838871671652388) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 3422724115) (lf 107212987154460) (lf 3422724115) (lf 3422724115)) (node (lf 3959857181) (lf 1144019869072605214) (lf 3959857181) (lf 3959857181)) (node (lf 1630359) (lf 7674476113383164837896) (lf 1630359) (lf 1630359)) (node (lf 16846315699) (lf 8560226100085774745656) (lf 16846315699) (lf 16846315699))) (node (node (lf 837756402512576650) (lf 107215270133818) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 13893181639) (lf 1080969476168351802) (lf 13893181639) (lf 13893181639)) (node (lf 1843297) (lf 1044923083876270092) (lf 1843297) (lf 1843297)) (lf 141304358953151))) (node (node (node (lf 7305658333200028598407) (lf 3391803) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11611234443) (lf 8264952072126085890064) (lf 11611234443) (lf 11611234443)) (node (lf 1695823) (lf 1071979316256817164) (lf 1695823) (lf 1695823)) (node (lf 7047274569) (lf 936842191719497770) (lf 7047274569) (lf 7047274569))) (node (node (lf 87420906365067) (lf 3342703) (lf 87420906365067) (lf 87420906365067)) (node (lf 134702591025331) (lf 1008916274136809500) (lf 134702591025331) (lf 134702591025331)) (node (lf 8855378520966094717072) (lf 140752455024682) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16175194347) (lf 140748897255466) (lf 16175194347) (lf 16175194347))) (node (node (lf 14295408787) (lf 94568603475998) (lf 14295408787) (lf 14295408787)) (node (lf 12819325087) (lf 1080962878159061044) (lf 12819325087) (lf 12819325087)) (node (lf 761939) (lf 855771899257929736) (lf 761939) (lf 761939)) (node (lf 1103514964915290292) (lf 8707800059272789360708) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 8191210140627843104918) (lf 112163072270412) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729796874249) (lf 918844288031883336) (lf 57729796874249) (lf 57729796874249)) (node (lf 876645) (lf 8781478918390379118604) (lf 876645) (lf 876645)) (lf 3162371)))) (node (node (node (node (lf 1335431) (lf 3522833) (lf 1335431) (lf 1335431)) (node (lf 1400995) (lf 918844288233209928) (lf 1400995) (lf 1400995)) (node (lf 8560262138234951729288) (lf 1144046259633373296) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1990851) (lf 855761998687109134) (lf 1990851) (lf 1990851))) (node (node (lf 1646729) (lf 3359055) (lf 1646729) (lf 1646729)) (node (lf 12819193999) (lf 9372026932528314974224) (lf 12819193999) (lf 12819193999)) (node (lf 8781650092016033906830) (lf 1004410478975811604) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040960235) (lf 1098979474886524984) (lf 16040960235) (lf 16040960235))) (node (node (lf 44531361898509) (lf 3244411) (lf 44531361898509) (lf 44531361898509)) (node (lf 1396149973103820822) (lf 927836091842150430) (lf 1396149973103820822) (lf 1396149973103820822)) (node (lf 134704738771093) (lf 1004410481794383934) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129722695761) (lf 1062957271447273520) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12416458903) (lf 1144003926154002462) (lf 12416458903) (lf 12416458903)) (node (lf 42336097181701) (lf 1008922876307046484) (lf 42336097181701) (lf 42336097181701)) (node (lf 2056403) (lf 7231979435594699227144) (lf 2056403) (lf 2056403)) (lf 2056379))) (node (node (node (lf 2483200005) (lf 3522847) (lf 2483200005) (lf 2483200005)) (node (lf 1368103) (lf 1144037463741677664) (lf 1368103) (lf 1368103)) (node (lf 42336231399437) (lf 1004380791356112904) (lf 42336231399437) (lf 42336231399437)) (node (lf 16443580645) (lf 801722100888240148) (lf 16443580645) (lf 16443580645))) (node (node (lf 1155085) (lf 3359067) (lf 1155085) (lf 1155085)) (node (lf 3959857203) (lf 113261241024540) (lf 3959857203) (lf 3959857203)) (node (lf 53331750395921) (lf 17181179987) (lf 53331750395921) (lf 53331750395921)) (node (lf 16175177963) (lf 1071984265401319528) (lf 16175177963) (lf 16175177963))) (node (node (lf 114909770817679) (lf 878304191582781456) (lf 114909770817679) (lf 114909770817679)) (node (lf 8254873643) (lf 7527109338470707314718) (lf 8254873643) (lf 8254873643)) (node (lf 1777875) (lf 1071984269629177960) (lf 1777875) (lf 1777875)) (node (lf 1153054011731837160) (lf 7674674294856513683506) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1269787) (lf 900827139937992756) (lf 1269787) (lf 1269787)) (node (lf 8412670172896167502018) (lf 1144019870549000244) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 14832804045) (lf 7674485122781442850828) (lf 14832804045) (lf 14832804045)) (lf 140754267504860))) (node (node (node (lf 2617319431) (lf 3211569) (lf 2617319431) (lf 2617319431)) (node (lf 127555698213028) (lf 8855148803294062952464) (lf 127555698213028) (lf 127555698213028)) (node (lf 114912724033677) (lf 1004380791624548364) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040927463) (lf 801730904363253796) (lf 16040927463) (lf 16040927463))) (node (node (lf 7527046280383705464964) (lf 3342691) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7852171315) (lf 1008908577555300380) (lf 7852171315) (lf 7852171315)) (node (lf 123709085556937) (lf 1004417077253636134) (lf 123709085556937) (lf 123709085556937)) (node (lf 69826572574827) (lf 1153022670682914852) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 12013707411) (lf 12885188636) (lf 12013707411) (lf 12013707411)) (node (lf 21206827036) (lf 8855355976573503766558) (lf 21206827036) (lf 21206827036)) (node (lf 6510288981) (lf 7010402333927667777544) (lf 6510288981) (lf 6510288981)) (node (lf 7852679221) (lf 8781713129760258621496) (lf 7852679221) (lf 7852679221))) (node (node (lf 1302559) (lf 954865386523361338) (lf 1302559) (lf 1302559)) (node (lf 13893165191) (lf 7822338323837052616762) (lf 13893165191) (lf 13893165191)) (node (lf 1585320401457348688) (lf 140748226920460) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 9445881521099733975230))) (node (node (node (lf 1188959098322862084) (lf 3277117) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 129204227498123) (lf 7822257235954015617040) (lf 129204227498123) (lf 129204227498123)) (node (lf 100949364644900102929465414) (lf 1004384090293698574) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13282160193960349040712) (lf 104464342564912) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 9731956871) (lf 3482023) (lf 9731956871) (lf 9731956871)) (node (lf 101716973625493) (lf 1008918473160097820) (lf 101716973625493) (lf 101716973625493)) (node (lf 696403) (lf 116011630624816) (lf 696403) (lf 696403)) (node (lf 140203907735759) (lf 855781789896425520) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14295670933) (lf 810734798842003486) (lf 14295670933) (lf 14295670933)) (node (lf 1144019871287689374) (lf 954865387127341114) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 680011) (lf 1062937482117349384) (lf 680011) (lf 680011)) (node (lf 7852597305) (lf 8781695128555888640080) (lf 7852597305) (lf 7852597305))) (node (node (lf 10805829777) (lf 116561118134307) (lf 10805829777) (lf 10805829777)) (node (lf 99135754527527676485861384) (lf 1080973874617516104) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 843843) (lf 1153025967607234572) (lf 843843) (lf 843843)) (lf 3227907))))) (node (node (node (node (node (lf 90119) (lf 3350935) (lf 90119) (lf 90119)) (node (lf 12953329809) (lf 123158188548192) (lf 12953329809) (lf 12953329809)) (node (lf 114912455614601) (lf 1080976073640771660) (lf 114912455614601) (lf 114912455614601)) (node (lf 1925349) (lf 9002947933666353479692) (lf 1925349) (lf 1925349))) (node (node (lf 9731907719) (lf 3293509) (lf 9731907719) (lf 9731907719)) (node (lf 130303739125925) (lf 927847086018904080) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912858300559) (lf 1004410478573158414) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175145189) (lf 130852622024752) (lf 16175145189) (lf 16175145189))) (node (node (lf 10671480971) (lf 3277173) (lf 10671480971) (lf 10671480971)) (node (lf 1098979476296319140) (lf 1008922871206674460) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1990867) (lf 129756532932656) (lf 1990867) (lf 1990867)) (node (lf 17114718439) (lf 1044936275599491120) (lf 17114718439) (lf 17114718439))) (node (node (lf 253975) (lf 105564056305694) (lf 253975) (lf 253975)) (node (lf 140750441922720) (lf 113262583971918) (lf 140750441922720) (lf 140750441922720)) (node (lf 1007643) (lf 7674593206973476683784) (lf 1007643) (lf 1007643)) (node (lf 1693417238545760312) (lf 1153051260938453072) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 1335443) (lf 3277077) (lf 1335443) (lf 1335443)) (node (lf 1315106069256880132) (lf 1080976073842098252) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 7181279307) (lf 8265096220299510841420) (lf 7181279307) (lf 7181279307)) (node (lf 7315726437) (lf 738678309751390228) (lf 7315726437) (lf 7315726437))) (node (node (lf 2885902347) (lf 3539279) (lf 2885902347) (lf 2885902347)) (node (lf 16040386703) (lf 900806791724777500) (lf 16040386703) (lf 16040386703)) (node (lf 44535523155985) (lf 122606553661476) (lf 44535523155985) (lf 44535523155985)) (node (lf 16040943819) (lf 936856485370658884) (lf 16040943819) (lf 16040943819))) (node (node (lf 44531361882121) (lf 3408255) (lf 44531361882121) (lf 44531361882121)) (node (lf 466997) (lf 6862999530218191224862) (lf 466997) (lf 466997)) (node (lf 9003002018649834406084) (lf 1099000917376532542) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13577312605488242360368) (lf 1098992666072973360) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14563844233) (lf 12886310979) (lf 14563844233) (lf 14563844233)) (node (lf 97926681079912863791333380) (lf 864793395116589108) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9224371956932425629850) (lf 1153025967338799112) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 16846250171))) (node (node (node (lf 11074084997) (lf 3309861) (lf 11074084997) (lf 11074084997)) (node (lf 12416508069) (lf 105562780172304) (lf 12416508069) (lf 12416508069)) (node (lf 100344237589254090412032012) (lf 122604673695752) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906676901) (lf 7674647256766074994708) (lf 15906676901) (lf 15906676901))) (node (node (lf 9887580933094851559428) (lf 3408225) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 133602810945683) (lf 105565196288028) (lf 133602810945683) (lf 133602810945683)) (node (lf 62128917192721) (lf 950357388916310052) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507057823949) (lf 140753461575790) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 720655664502898824) (lf 918841536031588368) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 138001260109995) (lf 9371783745845017919518) (lf 138001260109995) (lf 138001260109995)) (node (lf 1728711) (lf 140753327874156) (lf 1728711) (lf 1728711)) (node (lf 7852679219) (lf 1153025970157371442) (lf 7852679219) (lf 7852679219))) (node (node (lf 3959676955) (lf 1144013269854748707) (lf 3959676955) (lf 3959676955)) (node (lf 1630279) (lf 9371954894725486215220) (lf 1630279) (lf 1630279)) (node (lf 778319) (lf 747685508469276684) (lf 778319) (lf 778319)) (lf 1720444884831944766))) (node (node (node (lf 9597689991) (lf 3195187) (lf 9597689991) (lf 9597689991)) (node (lf 1400875) (lf 918828891647868944) (lf 1400875) (lf 1400875)) (node (lf 121509793800333) (lf 122604942131212) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911047) (lf 91270202916902) (lf 16040911047) (lf 16040911047))) (node (node (lf 17043571204107) (lf 3244397) (lf 17043571204107) (lf 17043571204107)) (node (lf 64325255864357) (lf 113262583201820) (lf 64325255864357) (lf 64325255864357)) (node (lf 132505178579089) (lf 122606955397162) (lf 132505178579089) (lf 132505178579089)) (node (lf 69826438324303) (lf 8707800041680603316260) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 46731190509587) (lf 112163272884252) (lf 46731190509587) (lf 46731190509587)) (node (lf 8523341855) (lf 8855392005370522796062) (lf 8523341855) (lf 8523341855)) (node (lf 729161) (lf 1153002877594271752) (lf 729161) (lf 729161)) (node (lf 16443662549) (lf 1153035866567475262) (lf 16443662549) (lf 16443662549))) (node (node (lf 86441664369572064459407374) (lf 1144016568389681187) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 40136939708425) (lf 9371873833230728282170) (lf 40136939708425) (lf 40136939708425)) (node (lf 141302345441441) (lf 855760899175481356) (lf 141302345441441) (lf 141302345441441)) (lf 17249067233)))) (node (node (node (node (lf 1106053) (lf 3211529) (lf 1106053) (lf 1106053)) (node (lf 1008911880453079184) (lf 131954281570416) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 128107668906181) (lf 1080977173152399438) (lf 128107668906181) (lf 128107668906181)) (node (lf 1925351) (lf 1153055654421626892) (lf 1925351) (lf 1925351))) (node (node (lf 13490004103) (lf 3424585) (lf 13490004103) (lf 13490004103)) (node (lf 129753983303844) (lf 1144019868133081104) (lf 129753983303844) (lf 129753983303844)) (node (lf 113813078204559) (lf 1071979316391034894) (lf 113813078204559) (lf 113813078204559)) (node (lf 1925227) (lf 936846589766008882) (lf 1925227) (lf 1925227))) (node (node (lf 113810124955783) (lf 3424633) (lf 113810124955783) (lf 113810124955783)) (node (lf 4228325427) (lf 1144037459110920220) (lf 4228325427) (lf 4228325427)) (node (lf 64327135043605) (lf 134155384815664) (lf 64327135043605) (lf 64327135043605)) (node (lf 1974385) (lf 140749836845104) (lf 1974385) (lf 1974385))) (node (node (lf 1237127) (lf 918841536971112478) (lf 1237127) (lf 1237127)) (node (lf 565315) (lf 139650863038590) (lf 565315) (lf 565315)) (node (lf 1810635) (lf 936823494652854280) (lf 1810635) (lf 1810635)) (node (lf 8523833403) (lf 1153052362060709992) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 872488965) (lf 3473693) (lf 872488965) (lf 872488965)) (node (lf 11611185285) (lf 1008922871206674467) (lf 11611185285) (lf 11611185285)) (node (lf 99740291179273090748661770) (lf 9371954909019137376334) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7852630117) (lf 1098966279941685268) (lf 7852630117) (lf 7852630117))) (node (node (lf 11476770955) (lf 3473749) (lf 11476770955) (lf 11476770955)) (node (lf 130853293572238) (lf 1080950779503951900) (lf 130853293572238) (lf 130853293572238)) (node (lf 62128917192783) (lf 14966587440) (lf 62128917192783) (lf 62128917192783)) (node (lf 9224444023324234301610) (lf 140750643003460) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10035389090457605750796) (lf 3539327) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1581241) (lf 7600869293167915466782) (lf 1581241) (lf 1581241)) (node (lf 729171) (lf 140752455237700) (lf 729171) (lf 729171)) (node (lf 132507192107217) (lf 1099005860212703280) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14564139169) (lf 123158389948512) (lf 14564139169) (lf 14564139169)) (node (lf 112713432342661) (lf 9371783757939645825076) (lf 112713432342661) (lf 112713432342661)) (node (lf 6510321693) (lf 8707800026287440527368) (lf 6510321693) (lf 6510321693)) (lf 17248985325))) (node (node (node (lf 13221601413) (lf 3227943) (lf 13221601413) (lf 13221601413)) (node (lf 15637880999) (lf 774706006990241808) (lf 15637880999) (lf 15637880999)) (node (lf 100344827939109294114897932) (lf 936823495659749384) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9003074085041038983332) (lf 9002839851673342902292) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 112711552835723) (lf 3514795) (lf 112711552835723) (lf 112711552835723)) (node (lf 1089970077883973778) (lf 1008905279020367900) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 114912858316945) (lf 1044951123033391140) (lf 114912858316945) (lf 114912858316945)) (node (lf 132507057627309) (lf 6789203550022498926628) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 936836693155233928) (lf 1080971122617221136) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1126004372998013082) (lf 954868684722700318) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 2023647) (lf 630578717843881992) (lf 2023647) (lf 2023647)) (node (lf 16443662515) (lf 8707746009480191049784) (lf 16443662515) (lf 16443662515))) (node (node (lf 12550660251) (lf 105565598990371) (lf 12550660251) (lf 12550660251)) (node (lf 6912860231) (lf 927847088837476410) (lf 6912860231) (lf 6912860231)) (node (lf 1827023) (lf 855771899526365196) (lf 1827023) (lf 1827023)) (lf 141304358985967))) (node (node (node (lf 11208351879) (lf 3424567) (lf 11208351879) (lf 11208351879)) (node (lf 1342130965958639626) (lf 1144008873016803344) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 8707854109071898132620) (lf 1004417075508805644) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9076870068535266164902) (lf 93469226172458) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 43432789811215) (lf 3211631) (lf 43432789811215) (lf 43432789811215)) (node (lf 64324987297813) (lf 139650862661660) (lf 64324987297813) (lf 64324987297813)) (node (lf 132506252353681) (lf 1044957720505810986) (lf 132506252353681) (lf 132506252353681)) (node (lf 13503584177088541573198) (lf 1153055656032239652) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 10182981059645083369476) (lf 123158389325852) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12953575583) (lf 837768498280611892) (lf 12953575583) (lf 12953575583)) (node (lf 15101272265) (lf 87970057420808) (lf 15101272265) (lf 15101272265)) (node (lf 16443547829) (lf 8781713133058793504830) (lf 16443547829) (lf 16443547829))) (node (node (lf 105014166282383) (lf 109964049014856) (lf 105014166282383) (lf 105014166282383)) (node (lf 57729796874309) (lf 8855446063959214129210) (lf 57729796874309) (lf 57729796874309)) (node (lf 9445746397716005191840) (lf 1153019370537369612) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 17248952513)))) (node (node (node (node (lf 1597573) (lf 3195149) (lf 1597573) (lf 1597573)) (node (lf 417827) (lf 139650862964862) (lf 417827) (lf 417827)) (node (lf 8560262142083443769540) (lf 1144030866470584404) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1990891) (lf 1071944681774759950) (lf 1990891) (lf 1990891))) (node (node (lf 1187977) (lf 3391821) (lf 1187977) (lf 1187977)) (node (lf 12819194023) (lf 8265096187314162008080) (lf 12819194023) (lf 12819194023)) (node (lf 8191291231262545068174) (lf 1004396185324437524) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449960523) (lf 882806692772347960) (lf 7449960523) (lf 7449960523))) (node (node (lf 1187857) (lf 3539321) (lf 1187857) (lf 1187857)) (node (lf 4228325399) (lf 105564660285470) (lf 4228325399) (lf 4228325399)) (node (lf 102762974708232082422267924) (lf 1071979318806954034) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 62129856913489) (lf 1071961172301299760) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10134659209) (lf 1080950779503992862) (lf 10134659209) (lf 10134659209)) (node (lf 1613893) (lf 954876382243618894) (lf 1613893) (lf 1613893)) (node (lf 2056415) (lf 1153019370268934152) (lf 2056415) (lf 2056415)) (lf 2089211))) (node (node (node (lf 1409392645) (lf 3440927) (lf 1409392645) (lf 1409392645)) (node (lf 99517413499013) (lf 1080987068958376032) (lf 99517413499013) (lf 99517413499013)) (node (lf 13893197963) (lf 9372026969911710318676) (lf 13893197963) (lf 13893197963)) (node (lf 7852564517) (lf 7674584206371291693076) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624270987) (lf 3424599) (lf 13624270987) (lf 13624270987)) (node (lf 20402012209) (lf 12886310940) (lf 20402012209) (lf 20402012209)) (node (lf 62127843418185) (lf 122609506451536) (lf 62127843418185) (lf 62127843418185)) (node (lf 1639371844329750628) (lf 1098992669026058320) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 114908697059469) (lf 878288798419763216) (lf 114908697059469) (lf 114908697059469)) (node (lf 8254906427) (lf 9371756724247253647390) (lf 8254906427) (lf 8254906427)) (node (lf 679959) (lf 1062977069569114216) (lf 679959) (lf 679959)) (node (lf 132507057856721) (lf 140753326932016) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 972878684649324680) (lf 105565197197364) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 125908377247941) (lf 954868686199095348) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101305045) (lf 720654015100207116) (lf 15101305045) (lf 15101305045)) (lf 1153058959936815324))) (node (node (node (lf 7231862348606289805445) (lf 3244331) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15637717129) (lf 7600770206279531741200) (lf 15637717129) (lf 15637717129)) (node (lf 130305886871749) (lf 1071979315988381704) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449927751) (lf 1153035863748902932) (lf 7449927751) (lf 7449927751))) (node (node (lf 112711552835717) (lf 3228003) (lf 112711552835717) (lf 112711552835717)) (node (lf 3825639475) (lf 900822184887795740) (lf 3825639475) (lf 3825639475)) (node (lf 132506252353743) (lf 140752454975524) (lf 132506252353743) (lf 132506252353743)) (node (lf 15906480301) (lf 1153019372147982372) (lf 15906480301) (lf 15906480301))) (node (node (lf 82814444134824463330082835) (lf 11544059932) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 173726729928732) (lf 8855337962174994251806) (lf 173726729928732) (lf 173726729928732)) (node (lf 2023575) (lf 1152998479547695112) (lf 2023575) (lf 2023575)) (node (lf 9224480056519836713138) (lf 8707800052675719594040) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1946378261) (lf 900827140340645946) (lf 1946378261) (lf 1946378261)) (node (lf 15503794375) (lf 1144019870951653434) (lf 15503794375) (lf 15503794375)) (node (lf 12986944728738600517712) (lf 1062937482385784844) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 141304358887615))) (node (node (node (lf 1122313) (lf 3178813) (lf 1122313) (lf 1122313)) (node (lf 15772000427) (lf 8855247882485865283600) (lf 15772000427) (lf 15772000427)) (node (lf 61028331806735) (lf 1099000914021089292) (lf 61028331806735) (lf 61028331806735)) (node (lf 7584161893) (lf 1044928582776586282) (lf 7584161893) (lf 7584161893))) (node (node (lf 9731956875) (lf 3375473) (lf 9731956875) (lf 9731956875)) (node (lf 99517816152213) (lf 1080973869248479260) (lf 99517816152213) (lf 99517816152213)) (node (lf 8855446076609906966672) (lf 122607492284464) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 140203907735783) (lf 1153019372550635562) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 117110136283283) (lf 94568603738142) (lf 117110136283283) (lf 117110136283283)) (node (lf 17114325179) (lf 1144013272942362676) (lf 17114325179) (lf 17114325179)) (node (lf 761931) (lf 882793497022201864) (lf 761931) (lf 761931)) (node (lf 17114783987) (lf 1153035866970128452) (lf 17114783987) (lf 17114783987))) (node (node (lf 8191210140627843104910) (lf 112163273834572) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 99135754527527676485877828) (lf 927851487286640712) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 942181) (lf 9002839847275296391180) (lf 942181) (lf 942181)) (lf 3187075)))) (node (node (node (node (lf 1597575) (lf 3358995) (lf 1597575) (lf 1597575)) (node (lf 1466531) (lf 1008916280780783688) (lf 1466531) (lf 1466531)) (node (lf 8560262142083443769480) (lf 8265069196502723313736) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1990819) (lf 936826793187737614) (lf 1990819) (lf 1990819))) (node (node (lf 1138699) (lf 3408207) (lf 1138699) (lf 1138699)) (node (lf 16040583339) (lf 94568603435036) (lf 16040583339) (lf 16040583339)) (node (lf 1712209) (lf 1044951121959649300) (lf 1712209) (lf 1712209)) (node (lf 16846266603) (lf 140749837697080) (lf 16846266603) (lf 16846266603))) (node (node (lf 26939175854089) (lf 3277179) (lf 26939175854089) (lf 26939175854089)) (node (lf 1396146674166186006) (lf 954857689606422558) (lf 1396146674166186006) (lf 1396146674166186006)) (node (lf 134705007206597) (lf 1004417078864248894) (lf 134705007206597) (lf 134705007206597)) (node (lf 62129722695729) (lf 1071964470836232240) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10805747849) (lf 1144001175226966046) (lf 10805747849) (lf 10805747849)) (node (lf 55531042054213) (lf 1144030865128407124) (lf 55531042054213) (lf 55531042054213)) (node (lf 1728667) (lf 7674701293364533772296) (lf 1728667) (lf 1728667)) (lf 17114816755))) (node (node (node (lf 4630683653) (lf 3178789) (lf 4630683653) (lf 4630683653)) (node (lf 1324114368157466630) (lf 1144046259834699888) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 44535388872717) (lf 1004384089891045384) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638241477) (lf 828743699055116308) (lf 15638241477) (lf 15638241477))) (node (node (lf 15944059559947) (lf 3391835) (lf 15944059559947) (lf 15944059559947)) (node (lf 3959840787) (lf 123156845821980) (lf 3959840787) (lf 3959840787)) (node (lf 62127843418129) (lf 17181696160) (lf 62127843418129) (lf 62127843418129)) (node (lf 15906726093) (lf 1099005863165591656) (lf 15906726093) (lf 15906726093))) (node (node (lf 88520417976457) (lf 105562780229648) (lf 88520417976457) (lf 88520417976457)) (node (lf 94905178124557991190806554) (lf 7600896314765679738910) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1827033) (lf 1099005867393450088) (lf 1827033) (lf 1827033)) (node (lf 1085498367919587536) (lf 8560118010396182773810) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 2080612379) (lf 927848737702264884) (lf 2080612379) (lf 2080612379)) (node (lf 7822338331541218279556) (lf 9371864822732938641460) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1810645) (lf 1152999579327774732) (lf 1810645) (lf 1810645)) (lf 137455329968348))) (node (node (node (lf 4764803079) (lf 3244337) (lf 4764803079) (lf 4764803079)) (node (lf 127554490237064) (lf 9371657637358869921808) (lf 127554490237064) (lf 127554490237064)) (node (lf 130306960662733) (lf 1004384090159480844) (lf 130306960662733) (lf 130306960662733)) (node (lf 16577798375) (lf 828752502127525924) (lf 16577798375) (lf 16577798375))) (node (node (lf 918828891648401546) (lf 3211625) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3825639461) (lf 1080966172666970140) (lf 3825639461) (lf 3825639461)) (node (lf 132505178579145) (lf 1044957720237375526) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856929871) (lf 9002866882067200196644) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 12013723795) (lf 12886237212) (lf 12013723795) (lf 12013723795)) (node (lf 1564735) (lf 9371864810638310735902) (lf 1564735) (lf 1564735)) (node (lf 5973385289) (lf 7674485120582419595272) (lf 5973385289) (lf 5973385289)) (node (lf 7852564565) (lf 7674728344649111994430) (lf 7852564565) (lf 7852564565))) (node (node (lf 10551960965571011592206) (lf 954870335869190202) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 15503777927) (lf 8265060181606887161914) (lf 15503777927) (lf 15503777927)) (node (lf 1585320401457315920) (lf 7674584201973245181964) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 9445881521099197104318))) (node (node (node (lf 9740205138888510980100) (lf 3350935) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12550758539) (lf 8264979093723850162192) (lf 12550758539) (lf 12550758539)) (node (lf 100948774286038799349235726) (lf 122606285078542) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132506789404873) (lf 107762877497392) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 113809185431687) (lf 3506545) (lf 113809185431687) (lf 113809185431687)) (node (lf 134702591025317) (lf 1080976068271767580) (lf 134702591025317) (lf 134702591025317)) (node (lf 942163) (lf 122608700391472) (lf 942163) (lf 942163)) (node (lf 17114734831) (lf 140749434142768) (lf 17114734831) (lf 17114734831))) (node (node (lf 117110136283269) (lf 878300893987373086) (lf 117110136283269) (lf 117110136283269)) (node (lf 141300197744825) (lf 1008908582655885370) (lf 141300197744825) (lf 141300197744825)) (node (lf 1007699) (lf 1071944681372106760) (lf 1007699) (lf 1007699)) (node (lf 206715971502168) (lf 9003056057440805912656) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 12953329823) (lf 116561118781524) (lf 12953329823) (lf 12953329823)) (node (lf 114912455614661) (lf 1144024269400817736) (lf 114912455614661) (lf 114912455614661)) (node (lf 942187) (lf 7674728317161321299980) (lf 942187) (lf 942187)) (lf 3252619))))))
set_option maxRecDepth 524288 in
private def p38954 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18408d823f1096246442d82b482ab1d1c354815502da0cc412a8dad04320a0c00880af13551d1e1238d87042609546d68d8f1b621c64433822d05fe0bc46d98d950c521d1c0aa86a31b5e1cfc4d887c082ab05b41788d950666367c17e8d6502aa08b419882551b5a091c6c386550426363c10c828320ce0a7404f80af109a357c0a58d550ff6018408d8939006e27163fc800c90cf09546d68d8f1b621c640b6833106b608644338b750e7e191c351823b00220a0a433c2551b5a363c6d8871902da0d6c14382851b5e1cfc6aa88671b2a0ccc6cf829d1abe052c08d8a7690cf0d6c12a8dad1b1e1c644e286270662091c6c3821304321f043a282cc82db05b46ca82f120d609546d68d8f1b621c641ad8867050e09cc39f8bac90cf09546d68d8f20d636c438c816d1b2a0bc41ad821916ea1cfc323823b009a01444338d54a0d709546d682471b0e1954109835b0542357c030823f109641a63fb887706b105b61238d8704aa36b432a816d0fee212c8335047921221ea412c1ef1af105b64129069048e361c18d8d9f04aa36b41ad8d8f043205b4823804d0476191c6d7829f0e3e1cfc5ba5069848e361c109835b05fe0bf46d98d650e8e055416050479aaa36b41ad89ab00a2219e6b281d9156505b61ad82851aaa05b48234825848e361c12a8dad0caa219c3fd884d20cd05b6412815503b200dc0b65067842608fc18d80611b3e0a746af505d8cb24172832c2971b0d418e285850f1b5241861c8846588d20f1222bc46508ae169a82fc33506ad417614f8db0a0af1d9421d90568f831a4432986b70c06238c48c88d28f731ee42c887c0a0b735541ad905983b20d7282bc50b0a1e0f146d4505587220f12829c0730ab141464798906a09f0a946cf504d8d6e0adc82488e4a097205c824c91b10b94116301884d12362352809c21920252e566d888eb8552357a1adcb9506b6411415e8d94900f201c4755045972a0d6c19882d5043241140ae8d6505da36cc3a782cca08b2e541ad83312089405e48c884a972b0b5410c8213042a085c6c38d891b2a091c6cc8b9505c20b8c6b28db302ba41225cac2131b0e091c6cc82171b2a0b5410c90171aca014411d864b17294126139901a86b70d6c6ca904905ae3662824c35b1b2a0b6c823d04b1ac9410e47186b894cf212c3fb88e30d6d213e3ff884e9357086411d864d1b52191c6d78d8f1aaa11cc22189ab14cd2376301880711b9124e1c980710926199c1f0435b85aa08641ad8d6500a2410c11d86091f31410e1ad8d6502ba014416a82192086362482390491b32091c12a8d871b5a410432a8f9910aa215c30e87450e9e1e943fd87ff1b66213446b8629047e403c00480591abe180c015869903a636c4154834ea09706846bc504986b6359416a82191f321d3c5ca469f8d3e1a842d3504786b635940ae904585aa0864165504386b635940ae82d5043209cc165502d856e3ee6425891910b50d6e6c78fb91b12405c14382851b5e355417081d91b3209546d6871f056e21743fd887906b5405e16a903d202d3ee66c782e11b3209546d6902d1b5e1a54313871f04da214c3fb88e31f7140b6176902ca08340fc1368d550d2a0a2c6d7503f814609aa81ec2190c961d3c11d8013059d40ee42690399236215281bc3151b3140d66cf9033862a361a818c1d901460d5c135902310ed40be1888d94a05b36cc3d78db4a05721543fd884d201d40a61c880550c9a0f02813c7d70fe540961c880550c9a0f0a811c91910a540861888d98a03f213448d886688e71704239501d8ae6107a442c9091109406e3a782d0a0332424421501785da36ca5cac2e31b6526ae33889ab0476191c6d782a10e3e1cfc5ca50158ffe235c301501385960b3400986090475299e6aa8d5f0296046c53350118b6e15a42f6500f842a018411f500d924a20ca805c63f0d19402632287b6a00f14ec41b8911116d40163a782f90ee9400e6c282e91ac9400602e8655047d3ffe131825b0c821a327fec0bb0b4d3fee489889191fa22427fcc5cd0ade13ac2f64ff78b9a140c2b485589feb17342658431092d3d6e2e78fc699ff103c200855899fb33fc67e85589e0f3c1c39187211eb53c1e783871d1e113fce353870c9fe315642d387510c461e843bd4fef86a23fb63d387a50c453fae7db81fb08430734015441b8842150420d4fe98722149432483c48fab1f543f946a78d4e1a942d34fe78ae606da7f2c57303713f8e4638fe1924222aa7efc5b30a263f760ed88ad122220b27edc5af03b617647ecc82b1242231a7ebc425088d3f5621b849c914b086410d82608f9b17442ac87cd0b4d202e40588a49fa7082c5524fd1865a05f40db4fcf8b9e0f5421884c9092d3f3613982b09f971e747e4c273069d3f1e1ea849a9f8b1e8c3ef4fc38b9a13742dc85ea9f831e743df4fbf886211aa7decd731ad60c446b84fbb8b96071c3c781e306971f1c0ddc83b119e24b20d8c1bb0a8a06c21a4c34b0b4a0d227dcc6950d6d3ede0c881cb03f53ed631e868c9f671afc36886229f631b0436986229f5f073c0fa4fad857a0c727d5c5530a863ea604e841c9f4f025c0d94fa58b8a15742d585da9f47061c0f04fa18b5a12f42234f9f9b6236bc38a8d8e9f3b02b405885a69f37085419a826c9f3305741674f978422089a7cac04b01b5) (ReplayFast.packedGroup 6 0xc460aa8d890d3236c434a8daf0c020c646c3803704aa36b432a82150516355405186ed1b3e0aa46af8061201e213481987fb02a605743fc83108ddb08bc01b831905e2361c12a8dad0caa1ffc0aa8d89042a0d6c10c8335208240c442a8d650ff605747cc884d0c3a08fc02c802a8633361c01b82551b5a19540aa8d891b2a0c6442a87fb109a403c18d8d5f1b3e1d1c6ca8d8702aa362410a803704aa36b432a831910aa1fec426831b1b3e403c6af823f00b223bc42987f710b61ffc6c782a91b621c6415c86ed022e11d441281148633361c01b82551b5a19540aa8d8906b60ce418c415f82aa362410c86950d3236bc6d8864702bd1d1e15487f486330854136826b0bfe001c005823f203e0b0201bcd871b3240bc6c38d99006e219a0afc23b055201345304037806e057c3ff81551b0e36241ad8d8f04d208cc17b82f91aca0c646d7869505fa1fdc42d8877056a417c1ae426984d22dc218ccc510432098c32083190cba1a7439580370fb21b642e087470f751f662d087990fb2188c38683930552125a3a3c2630cba1f5c38682a91f9e3ffa18cc03702be1ffc0aa8d871b120d6c6c78db10d320bf43fb885b10ee0ad408b874716e208cc17b8d6501b2416a17ec2151096214c11f800704dd09a61b49012806f057c0aa8d871b12085401b8db10d3209a411f900f000e0164137885310aa1fdc3fd885b11de357c0aa8d891b621a64116822f06be1ffc10a835b1b1e086415b82b51f3e045c1458db51aaa35e40f78381022a2ca44dd847500561bc40ae8fbb20623592134c1551b1236c434c82151b1e212c42687f70ff6216c42a826f014635541458f9f056d00de0aa8d89042a0c64820803704d20bf201bc219045a05546c482150632410419882cb02ba35946c7826f0d2a36bc1458d55006e076440482b52096031a40bc91b102d20266c7811b11d50c660af81551b0e362442a87fb109a403c4754311801a00dc6b242fd82aa362410a906482bf36646c383151b3e0c446ca831905fa08b432c8db10cb617e40aa8d89042a0d6c10c8c4f18960aa46af80a504de35e442987f710ee36d43eb8381177a1f244948809116e14ec49d855b02ba057c0db45fd866a0aa46cf42fd8ca217f42fc85f304c619040aa8d89042a363c17e802d009a01540288d551b52359405188d704de365442987f710b6220c15b870f1ffe0f8c1d4850b0a1e40146d9506991d6367a17ec1551b3217e46c386591b620c546cf8d89042a0bf43fb885320cb09bc05288ea85fb363c10c82630c8208ec6c382fd1aca1ffc42d8877056a41bc82fc11703b203646aa505d82aa362410a835b120b09b483488528fff1ffc83585fb12091ffe82e8d950ffe0084008821905e208ec30482ce920b41746ca87ff0022361c6c7821904c6190411d82f705f235946d9906d10a61fdc42d887711c6241415a811720e241ac2f986591b62417c6af811b1aaa038c21d90650d7636ba832c35b20c941be1ad835ca0bf05546c4835b01560aa46aa8d9f03b2417a835d05d1b2a004410c87ff04c6190411d815520da214c3fb887705ee35948358d8720de3622838c01104321ffc1318641047641b442987f710ee41746ca82f71aca41ac0aa8d871b1217e4837d00f1abe02ac82d506da0d6027c0aa8d871b120854135826f066a17e434c8d9f201e2e52835d05d1b2a1ffc04f801102aa362410a835b0432212c42687f70ff621dc482885504de17d42ff86951b5e191c11d82f705f235946d9905b20cb418c3b2505d813e05546c4821520ba21343fd8855067209aa82ec09f11ae05546c38d89042a363c80783110636357c6cc8d9f04aa0aa46d68db10e321a64137902190a61fdc42d82b691af40846c347ff9b0e1ffc6ca88d7204319546d682552041235e0aa87ff1b2a235c42a87fb109a214c3fb885b1b0e36246c7900f06220c6c6af8d991b3e09541548dad207b36c4815c719056d26c6492890a91af05546c48215067241023ffc09f02aa361c6c4821513621ffc6d782910d2a02ac137902b1abd1ffe4d8822d0462027c0128021002205546c38d89042a08646268c51206608fc80780091abe0b2c16780b701660cc43d2834f0e8a1d3c2d3826b055236cc42b8db10ffe1a6446b86030c6a36a422b85bf078940ce11681551b12085410c884d0ff621548208331059526c60aa8d89042a027c2fc826f10a61fdc43b822d00420d6c10c893b94ee0b2a3fac6991b610bf617b82fd204236523a3c93b1af10d063fa800c82ab40cc6cf90652066367c4d8874702aa36646c78219062236541a082f91b6640f4141829f0d1e1a8c6d78f9f0c5e413281ec1551b32084c6c780af016a35546af811b056a3ee40b6503382aa3664819824b1b5a26c40aa8d99061e365481ac2f913552eb608d82b493631d1c0aa8d99043226c412586411b0e08ec0268a61053a219a5bac35b14ef0cc41ac4a619aaa0d6c6c78d5f0296046c53049b18e8e05546cc8dad04c60a5c6cf830f1b2a40f44d5c77d1b6524ee1c08db4927307441a6474782aa36643a38299053a40d2433c3151b3d1d1e6c781551b320a146aa822d050e0d6c6af814b023624ec15a885b0fee212c0b68d8704960a6c7cf873f14ed05b618a80611b3e417411f41559b1e091c12a8d871b5a084c32a874702aa0a146aa82a11abe)) (q (ReplayFast.packedGroup 6 0xdc6c280e31b5a05c4420891b10ba20fc48c885302da361c17282110bfe09b4188cd89053640f2071c16d1b0e038c1278d98861f09dc31140e381c6367c031830f1b290bf642e82b485df018c1888d9485cb038c6cf8063066636520b6c0631b2a038c18d8d9e81c7018c6ca80371b0a08440b68d87052e0a941518d891b62357c2f988571212210c071416d80c6365401b8d8505b205b46c480371b0a05c4111883f1abe2464154850c82db018c6ca829f1b621964833884b123220fc0318d95006e3614071c2d902e1018e01b8d850422018c6cc80e3107e246442582ef1b0e20246cf82e51b120a740b68d5e85cb20246cf82ef1b0e221c17280e3107e246401b8d8505fa088c5ca480985de361c031903685df0bbc6cf80e3107e246442980371b0a084414b82a5054620246c442ef9b1e221c17280371b0a087c10882ef1b120a6414d8d5f11d635544778daf1f3e18cc15b88d7044923ae4758d8e91df1a8c057828905050bbe071883f1232214c47782a705dd23be1e28db091d7046c07188e7856a235e8248840910f00dc6c280e300c6366419882df0ff1038e0318d99006e361416f817081bf037c00880e290fb411c42148559b3200dc16f8d8485cb018c6cc80371b0a0b941738d651b66209610f8824901336c46af85f38d3220220b8c0371b0a08440b8422380c20844111823f0be617e411287f51011088e108884b109a246448d883f10aa08942fa880882e308940a982230c6636cc0b88dae90db01b42ac486791e621f2412c15d05f6406a404c0a504dd1ffe2db852a8ff718cc7cb47f5a04620fa3e0c21f05ea1d3c167469b9186221a347d017107d18061eb841e8bfb119c2d345fb8e220d5a19dc7110f8108a61ec802a80c7018c1148d8f00c60a6c6d8833b0e32093c6d64465814a1f62177cd5f014a0bba114cd89045220fc48c885305de02946af82a7054636c46cf83c58d323e6a19dc2291082412415b42ef806e3614108826f0fb21a6419a904f1b61018e0318919107e08a601b8d850422054c6d982f5045236bc3198225044e400c016804102ba18046d44229843e1d3c17a80371b0a08440b882231f32400a0b8c643006e36140168041007a00e46d48d651aaa0e44292846482a7084431b82eb0449018e6c383250576087c01b8d850422212c429815305aa0bcc17a8d651b6600f411188431212239c11482ef1b1205c419e83350676367c03183c48a1b36c417ec6590d320bf2031c0371b0a084401e8223108a23cc4838637189e312c2fd826f0bf217fc34d823f0eca018c286831d0b1221b449088be8bf700dc6c286370422001c051823f1aaa17ec32a87651b5a143c31d8da9009e418a1e2c0371b0a18dc1088daf0d2a41941e242ef806e3614108803d0446210c48488e70c6e0bbc35486a307890bbe01b8d850422363c01e82231086242443d88190bfa35540ec82ef1abe02d414187f5052917f601b8d850422363c01e8223108a23cc48388431212239c420891b10ba18dc0578283051236bc1e282a11abe018415a823f022e17e42fd86bb0eca10ec28780db009e36a21e2cdaf1b623e7c1abc6910d6d0bbe050811b018d08a601b8d850422359401e82231086242443d8a7682a7087c0a982cb059e1d3c6d980371b0a18dc198821105d61fe4112417190a6212c136826b0bf2001c11f415390a6361c6c7821f006e36141088021002600a40a9816102ba359401e868f06ae0b3430486170e8a1d543a78db30c6e0bbc1148843108a242447988e7104e241c2fe8283006e3614177863702e236bc82b86ba82e300dc6c282ef007a313462882891aaa07640b8850b0a1e36a422b83c48bfb00dc6c2821110a6362417e826d04de19640528db10bfa357a1abc331006e36146b2803d042209b46c4900304462104421891b1212217443d82b506ae045c0ec8d5504e60362347c0371b0a05746b2803d10a6212c6c382110bea17e411f800700c2357c3478331200608a43fcc84312121fde43d83588fb30844135468f82ba3594010821f059a1d3c6d987d91b5e00dc6c282ef006e361401e82110bea08a4421890910f61a3c3fa8d890d3236c42fe826a8feb0a0c14490591aa91f6634a86911b120a846d847478ad61562376c0530c0314940c0435b8422088a188c03705b236120afc62d1f2d05560298fe8806f363c0aa8d89042a00dc1258dad02be0c446cf83352082214c3fb885b056e0ad438c871f1b6236bc1458d5502360a9c6af43119b1e00dc0af824b1b5a05546c483111aaa0a2c6d7869506331c7c313904c8623363c01b824b1b5a05546c480a30632214c3fb885b056e1c641884319806e05546c48215063209ba0afc1551b12057c34a8daf006e092c6d682471b3236d43d789aa86331a64188c2a51b61057e01b824b1b5a091c6cc815f206a05546c48d9506724172178c1d303a200aa0afc1551b120d6c5b8815f1b2a0ce45b7826986d20d220afc1551b1208541ad815f1b3e0cd4482415f86b609a201bc1551b12361c01b82551b5a19540af82fd0fee216c6c782b5056e1c6438f8db11b5e0bc41458d5502361bb483442f1806e09546d681551b12361c32a815f05fa1fdc43b831905e22dd4809415f806e0c6417881551b120d6c10c86951b5e191c188823b009a01440af8d551aca367c10a83352061) (q (ReplayFast.packedGroup 6 0x10e21dfc391077d44ae0568f9487830e441e044978b9e125a1f0c39307c10a0e10e82828933173c24c44958b9e125224dc5cf093512762e7849c8fc717443f147db8ba21f6a3efc5d10fbd361601b8d849b2b018c6ca42d1843e0b42169c21f05a50b3e10f82ce8597087c16542cd843e0b327ccc21f1f3107e62e981f883e7174c0f941f58ba607d20fbc5d303ed1f762e887dc8fc317443f051178ade445a6d9c7771b6523be10e88ee9f8715bc7e14fb78ba63eda894c18b0365449e008811483f7174c0fd512583be161423f512387aa135420f50cf895e433c0828b86a243109422250a5886211ba837c7af08e520ae281876d214914ae3bc882a85cb140c2e282e50a561d645c2906f0f05447e3b687670ded1af635e9076a23b173c1ea8558a23706d40dc8175210524ee2e9893aa2330e5c20c51178b9a16e426e85eca22b173436d86e5170e0f5426884950b1e17b281ac5cd206921961e48fd707f2219444b51138db61c92832c55f07f60ff41e383c907321f145c38b850db6133483251118ba606340e780e506ea07ea443c88707ed443e07a910d81f600aa2edc5c50bb5442e2768099036644262aa841ea20f10c4882c5b9099611aa881c4a921ad44063cd87990c45223e488888ea1ff1b1487f48818fca1e5c4754831910220c2838c5bb20e1404e2c99012a0bf16ec82f50ff8d7a188a87ec18d03fa02640d94fc78e023f1a87dc7e50f2e2dd287cc79706f642a287bc5cd0b761fb42f750f58f0a242c4d5c9250b9226aa82cc5cd20b12dd62e88b7490d3242443450f38cd61e12491c925124643c63c785c906c61f1a5b7c5af0f1e07141b28b6f0a660d2a85ed0bd14c543be0628dd2a1db07f40c685d30202053c0f98087012243ae0e58420a1d307f40c685d30206136c0f985a30e02126282fc5cd040a417a6c4c72508fa1ac46c450e78aca1e3c1b28b6e9b63174c1ea84d51b61439622590e38d621ef282bc56d20ad438605e844aa1bf22744454fc78ba63f1a86ec0d300553f1e0898fc6a1b70d545b8451389fa144a293c5d30b7615c410085ee8763149c6cc83b10db143661cc8f78a1af0f241fd50918b6a424286ac2091ff1434e1cc83f6a1a317042df8b8507322e22867c4bb098212bc5c28b83219b3f3c5c350cb8eb241ca401c00d1186200a861c79d2185415e3b89056a0e7140c2df9072a193074c863c4350b4d4316276814ea1870ddc8544fa38b960d9c7d150c18eb21efa85fc4fd02ca145285ecb8501be031425e8dd2a177059485cc0bd03b529de1ea8a76a16f15cc04c8151029e02ac070804f0096106485ac555036542ce72081a11e1d2076440881c913b249444e50b18cba1c32838c7ed20e13e6e2e682011f3542a62e890a8972f137c2394a6b94d612c45cb50af89fa15840b587630b6614526ccc5031b3142b606284a7025d42ae28182e4a1531f9437f87de91f723f447d50a78b821b2c3db50a58762149a82bc5030b7e415a851c5c10f79428636585c10f7d427e2819056a13b1e3c84dc365069717241a55099a10a1e0a84bc7590f7505fe0bb83090ed61dcc311417782fe05dc01550958cf60fea849c5bf0f7d424606281daa11f1fbc1c2508d8862169a336c5651f4a1d8c336434b86960782845c56d1b5d42260728d86a10f02647f250859fc22432841c091010e00aa840c7ef071541fe3b1878290eb248443a486b924a21aa83ec70320ed26c63c189b110d541ee482890aa0f30f24459c925116614ea83bc7770ef2188a83ac58711ad41ce2b6852aa0df243c2d6891120dd41c62e684e90ade17aa837c8c90bb541b649588a391fa228a835c77120d316fc3dd5067865606c2832c43109293eb61938faca0c715942d785da94c317143c7836314c1417e27785f0a0bb1fc482c505b8fce41662dd85eea0af05f4295504f8ace412e33d87848baf158c26085d6a093040c7e750478a0e169a820cf9d005540f63cc87baa06f136c24d50358b72138c2f5503387323a9a1b5c5d306d53ebe2b184c30bb10dae1b58faea05f164c2d287be8fff140c3ff483d910220f280fc5b909ca17b2809c5a50f75404618e886f922221ba807c5bb0f3a1eea7f4c5d31fd1400e2618eb89fd30dd47d74f9f8ba63e6e1ba831094ef1bf424a483394ee20ca6dac7a10f3e188a6d9c5070f3e1d5a6d8c103092d36be28185bd0a5536b6281852a9b330eac2934d8f899e10c42364d89884611c26c3c0bd028d35962818526919b233c4664d5f82ba0b2a6aac5d106f61bfc3f04c4f8ba20dec3ee4c4d8b761eea625c6db0e4d2e5638187070c452dd637f87da8def1bcc37b862296df17245304a77924a2312530c5db118a24944d5c9230f8d24ee0e680f503e521ce4408872920f2314482c925124523ae2e086cb0f79212e0b5884a91af17241b387c6915b0f5420f48ab87fa221e455886592422232429c9111159212e2d9884389fa157428a883b9fc63e92415c65d0fb52026467883a8fb32484415466d8f0619ae46688cf12291436419892510510c460c68fae85df173480842278082089a172c5bd075614a20b8c07f10962464406416d8cda19ac2ac40e38c2e186c0b082d080170b946c780631b2a00dc6c2821105de05b46c380e31b5a05c441f88411232246c429886510ba1434160800b0fb20c42286c2ef1b1e) (ReplayFast.packedGroup 6 0x1c1c5c3847924062e147f58143240a0d3c1a481d3058a00ac3118233076a015a902c29b04fe096c119802a9fd710640a583971fd5480e270841902960ebc066802aa3f315548fc5201831a2c5c8ffc36123fb071c89651fb83e62c5a8fcc41d23ef19c43bf51f5830e24728f9c6e50906120429c91f18b0a077a8f7c3c707aa2e1c3728482a3db0f5427b51eb872e144a8f4c6db0fc50c4637290f10f922de41af836706222c5a8f3c3970eb235928f2c7d903b5478e2a9849ca3c3031463651df8d96137c23591dd8b421efa8edc397088d4766451892b0f9122ae1cc85b11156144a8ebd0990a29475602783c0a3a711f483687c4a3a3155c0fa51cf89a646628e6c88f07f1472e3ac851090c316842384131825a04c407680e9056e200c4304c4f8f2e313a8e4cd6508b61ee28e3c8a31071471688085a6a12f19c434486830efe440484b51c38f121e5c8e08b8ea17f1d6485f51c18dca1f128dfc0e5025938162d0846f08d6013c1e14c6d8b6a1f6444b91be8d4f31b42da8b8f171a0f1c1ea83d7170e1094372847d1c0a227c38687d90d4e06f40ed51bf83b6161422351bd8d1241528ddd0ab1b320eac3d7846b08e610d48dcc04b01b146de7d9843308d546d67d987bea36711f48d8c5830f8946be13f834ea35b40344829075a0ea3e8a866c0e501de4332492c569124946ae08480d891bf236446f4347868e169a8d4c4fd083e106c1e383971042469e7f08510a34345fc07291a0a34b073c0fd51a3906e228448e51a18b96235c8bf892901de224c5c383c71fe945fe1b3917f11ad467e83b87daa33b143c3bf519b8f1e1f1a248c6a7092210e28cbc0e5232d46661ea8496a32f461c0fd51958ba615541e3854707aa169c5c3842308fa11fc37280e5230a2e3a8c6c3c707aa46328c9c43508d946461e4847ea31f00dc132518da2aa2e1a8c5c049077d462633d877ea30f0dec1ba8b8f21e22de28c2c37b03f5460e21985a6a303026c3458151029e106c02780ab01c145fe496880903c945f60828498a0df36641d5906ea2f704140a751798e0212628bbcfe30a2145d62d785db037e45ce462900d03bd14360ed850d03bd45c62898fe1118e176a89fd13f056945be836847ca2db0e64289844522d7226c45751698b561d8c8a851678a2645967f088ff918e1762443c5b10732221c28945898b1224b2405c47d0e4a202c47f5163832200aa8b0c5a30939457e072814687cf3f8444983e70a25457632483c0a2b7421428851598db6455e2188494a2ab109423f51538b0a11fa8a8c5d91fc614528a7c19102c5453635887b8a2971e5c3ef5149900622ea031c063006e0c1a8a3d00d1f45451641a88371fc2224c28983c72231450e31f83c0a28319ec1fe513f91ba218a89ec0550c9a08ea89dc7970fb944e633582c0a26f19ec3c3513591920b02899d00d118a0b02898c8d5209544be23e8b86a24b1e5c3ed511ba23e1f6a885c42508f9418e3388264a07f3e8c5c7503780a60f02818c4231fd702f42234fdf847609927edc431092d3f4e358846e9fa3114c2d34fbb8c7e0ef27d7c235046641526c4c8db101d29de02280490a5127160358558924b16dc2f54921888a11f444e8894923f171c6c4491d8b8e449248dc56d22350ec628183b09233085481849118ba63faa487c4fd1fbd24262e28fda920715cc88548438b56210a480c56514c123f61b28fba91eb134c53b48f38b9e40da476c5c51f5d089e31c822691cb171483145fb8c4e17ea470c215207d233e2b68fd08bbf08047e941e38b96078a160c5c50bbd085e10b82c0847f084c11f426f842a09ba135c21504d509c610a827084db085413643a7871e0e9a1d4c38f0751145e27e8516844b0844112422b842208aa23fc5c708fd145627e85148a2313f428845dd8b8a17723e3c5c90f8d079e2e581e683bf172c0ef41e58b9607923e2c5c90f891f2e2e487ca890b171c24244838b8e120a23ec5c708f912062e384808b13233c2c44823919e208a3fec9090ff9204648488109173246c45c48db9236271243cc91b10f1210648d884091b3246c472489b91fa226a40dc8fd1035224e488889282af24440ab48d59222243a45fc921117d22d649088b4900b248440248979242225a3a4c9250e9122de49288b6903f249440f487f90fe23d2461c87f11c1222643f88889027230c409479591e61e52413c8f3104d22f648c88bc868324641a048d3923223b23cac91f0f29230648e87948e9324043a448bf92061d22301c8d90c0522f646986029177236c30148b991aa180a2c4c8c10b1122de45e8588916b22fc2c4453b917214ea449c8b70a75208e45d853a904322d429d442f912610ba0abc82302ad207e40f8156900b20840ab400d900a0032400c80100191ff63fe800ca1371e3c0e3909a8baf17142eb512d830e07862e581e08bb317142ec4d998ad616f46cc47c98b921f22415c5bf105514ae2e8852aa03f173480f505f8fda417a87ec57321f93f1e2698fc6a1531e5c8544d5f843e357a188c5d30621416e2e8905aa0bb173482e45f3842a17ca802c64b2009406e10f901a9f8b17447e24fd58b9e3f5211dc21904750ef61c883bc87870e441e147578a0e1d5a0b1c50902c517c62e685f08bdf17342f745ed8b9a17b22f5c5cd0bd514b6281852c8a53140c2944439872a)))) (q (q (ReplayFast.packedGroup 6 0xd043924f658bae232c47d88c9111e231c3ec88c5113a403426081bf2302076c5c380bd086211c43588729024a046c1fd853922e938b65c58b89001a2e0c5c6881f0b56175c464888f11aa19ec03e84c10aba06c403b83fd0efe1d64287876316e238b412b830c81932e2c5c4800d17062e3440f807d098215744d289a91eca05948b48ab716e205cc0bc809701922c5c0c6893b037200ac2a080fb21b7090403a40c98aba16ac2eb88c71fc2144c1cc8b8521a20e5c08b87d9037e076c06490da9ecb2e2c5c4800d17062e3440f807d0a91207e2d585d7119223542ae9164902f20cc2ec4549812e06c20f7c097037101f65c5800d17062e342608b890b5615742ec88c5118e232c4828fe111f62adc03e8165032a144c28a83990eb22e1433d90d12226083c7b2843103de2e3c3f98e570f8a1c943c486b10f6d07be3858797102e127440f81ef0a921f8a40bc5d30aa6151c40b4f6597162e240068b83171a2adc03e81652226083c53185ab098215742ec88c71fc214543ad867b0a260e641cf819f119623ec4628905113a232427e84f9170e002c1e4880f0dca2e3c8e183c9170a235426085c5134e26944d189a90db61b8c36f88bd230e238c3f186bb2096224c3bc8777062e3ecc7b251138aba13042d585d9118e3f8428990d107322e141cb811703fa2c5c0df80c91212436e5c380bd1b1d3f4e26083f30e4e04944849187022606f40fd4e57934a26a436d9187022612740fd83dd039e24445bc817921b5203e241811f0e4d01f65c5800d17062e342608b890aba16ac2ec88c9111e231448289a5135201f403b819b012e024c045820f0cf60fec1e4918c80fb2adc5c5800d17062e342608b8900fa045c33d880f170a13ec06f8399018a380c7dd8dfe901f2e2c5c4800d17062e3455b807d022e083c0c6855d098216ac2ec88c911aa45940db853d018219ec46588fb118a24142e0880f0862207c5c787f30efe1d6472b87890b4a1f1c1af811303f5395e2e985a70f6e07ac35891130939207e2e987970b4e07ac89f480f97162e240068b83171a2adc03e8117041e06342ae84c10b56176446488d522ca06dc2a1853d0cf6223c462890509f22e1c00583c923860fdc40787f3233a395a407c5d3118a2274407848308fe1b6c21188178fc607b42d3480f919623ec4628905023e1c9c1a0d18723d101f6260855d0b561764464888f11aa231c7f08897134e268c8b2807d170a203c060c5410aaa06da03ec67b07320ff4289851107ee00c40b3875f0eb60f341e5807d101a0d0445e80c108521acc225480f8cf6298c0fe8b17098215742d585d9119623ec21d85c101922e1c2678431092a125c36d81351fa61c92064c67b037e13042ae85ab0bb2232444788c5113a40344d389a307920fdc1fd881f0742016c078807d101a203c1a0881702ce0324484518d970e044c8c38910a3030f2407791f49897039408f8c4b09394596192904aa27f1c2c24e5097886212727f5c18303bd207e1e491f4801b2e2c5c485ab0aba003455b868b103e3fac0b29097170a42f424f84ed0bb2298c06f88c7018a37547f08515215e1df45b8832d1b9942f655b918121793fae345809d0ae616ac2ae81b103660cb42aa8b71083e42bc24f9164903f003455b868b013a15cc5c58b890b5615744d389a31fd6207c0b281a1212e2e1489f8a63018a12f448485d90382070c0e288c5118e22747f08c6d215e0e5c1d283590836107443d84d3231a1ff40768b86a27f1a2c276841b04ca014c867c64d20a9425e345809d0b56157426f841b072e45c240fc09d103e3f9a7f5c5730aaa063420f84ed041d207e192832d0cda2dc23cac55703711c0e45188ca8c072c5c229c18d037110f629c847e876b128c885400d8ae62e2c5c485ab0aba26944d48ab7013a176c46288c7201a3f848578b71065a00340dc81b10306063c0c6818b02f200ac58b81bf03c23e8c1af8361171e2de43cb806384fe074c1a7400d97162e342ae85ab0bb6231c7f090af16e20cb444b88c5013a13f42e289a71346003408b84c7041e06347f381650a2a144c3af875b00c62e1406283a5121216140e081c3038a112c1ac86b310f640543fe83d3031222ca031cb8b0aba2e342d585db118e3f8404e90af16e20cb40068117041e06347f381650a260e5c28a875902f205cc2e984c7119223544628905113a15cc4d289a90b82018c2648b8723860ed420e86890d06114c21e859f039a156406c8471212e1afc30144538b82166c21984530ab21edc301d0770fe510f62e085a70a0e46d21dac9a513520f64210919480c702742b989a51352106420d83d907ae1a240159101039a4652006cb8d14c6433c53181fd162e06fc2ae85ab0bb6231c7f090af16e20cb446588fb118a227404e857309fa17144d389a3076a059428a851312121d643af875b072e02f401d8063170a030421e8443116e1c0c26a8b87001a107433887290e4a1b8c36f913e801b22744d389a3078e463423e80f30dca1b8c36f88dd0c0600343ca82bf030a207a381c57308324634072814a80c70f8c21d84e1074e018c444881501090ed60fe8b17037e15742d585db118e3f848578b71065a225c462900d013a15cc27e85c5134a26a47f381830aaa155c0c7818b22ea0784072835f06ce22cc1b08b8f16f21e5c3f1870b0e06) (q (ReplayFast.packedGroup 6 0x3489885651fbe0b942ed88c702ca16fc2b68d991aca2e1485e8397093e13b48f08a62922f20f448b4fd99fb2176a8c3c81f122a23342ed50b981de38527efc00d20ae46ac0bd90b90eda08ec3ac8ab7171616bc7ef8b830ac6176c46481a1033e461a85ccb8b156e16bc7ef8b830ac6176c46387d9001a46ac0bd81650b7e44c42b68d6523d247d424f84c3095212d45318b87170a07f42188b1708de06fc85c51f5801a15b42df8d651fbe46ac0d0819f02f647d41e09029240318fc13251f5a26200348d5817b1fbe15b42df8d6523d20e5c4d489a5156e2e2c2d78b830ac6176c464888f0342067c82b83b7047647d490086710d020fdc88083c90f6e2e1c398873b22ad48060069057235605ec2b685bf1aca0edc11d81a123f3067c13251f597162e0c2b183c720c60fda1a0c3f7078e0d028f4c6cb0d8a0f027efd1ab0342067c006817b20ae44c42b6882b0d163f7a8d5cb8b156e16bc006905716e216fc2b68dad0eb2159489f85daa33b2e0c1cb800d0b7e44c45c58077012e024c53183c109861b2c1fc83c707922e1c266843108de125c8c7c0ab01b10b96006905716e20c9c5c5800d0aca16fc2b682e4a26b1e8c3f151319716003489a8ab70b5e415c5b88b8d0aca176c46488d522621d64292918f232a2e0c89bc327226d465e03b81b8a32b207c2b6809d23f23f928c7cb8b226a06840cf800d02f6415c898876d04761d6455b85af0aca176c464918791aa47dc1325131971600342df905716e244d40b2817b156e16bc2b285db118e15b46b29131230d46363cb87bea30f2e345c284bb072e225c2d791e114c60d545bc879d0f7e1ac4322844507821b6421184250d3a2e1c26a917987aa1252898c00d156e2e2c5c685af0aca176c464905716e236645c1867b22620b8c82151659f822de289ac00d0b7e2e342b68b8b1b5a1d642b291651706130433d90432269459e045818f036545965c58b8d001a15942df856d1b5a1d6482b8b7121562e1425d85ad0bb244fe46488d5225f0c9c3c151139b5e43463ac877ea0cb160c225504391aa1dfa7e9c8cd0bb91af636286bc9f7f150c2ab81b29ecb013c1df4f538aae06d274dc04f1d2f19241e143a18792442a064c5ab0aba12d41cc916680fb0f0c322846e801b03240b2807d001a2e0c5c58b890b5615747d288c70fb23f84289851507322e1486886cb1ea504c60fd810d820e043401540c9801a2e0c5c58b890b5615740648131170a12d41cc85d9118e23247f0888f0a221d8c5b8832d036201dc1fe877d01260efc74b4131819201f40068b8317161b2c2e08131093e130c2548a63170e10c47a6846f009e0f0c31f864d012e097c39f82a7029d04c62e0807d0d960324387800d17062e2c5c485ab0aba269c4d185d9118a231c46488d1113a24147f088d5103a3a6c2888515072e0e847a68b870792207c0d88077012e298c55b8167026202f423884231eca11fc0778b169d372e2c5c4855d0b561764464888f118a241480685c100fa1b2c064800d170617144d389a30eb21d7c3b1875b16e23f045bc832d036201dc90081b50a7e22045c7878f0f8a419419d877d1d3537d6266843122f1032603e800d17062e2c5c485ab0aba3e9446288c71192234444e89050fb23f8440e80c914c6130c6fa839921a22e143658f530a2a083c46a839721a20e645c286cb1e9a2e1c1e483a10e1e269c4d18ab702ce3d9423880bd02623e861f9877e9ecb063421185a3232e11fa7a9c397171616ac3ac850f1f822de455b81c503b602f47a7c8610f7d37d65c48b8b0aba16ac0068b8300fa3e944638fe11192223c0648a630986225c4d389a30a2614443af875b1bea0ff41fb807b00f20f1c1e483cb170e3d3c5c28ab702ce03147d08f518852109c8a44f4f80fa1b2c2e084cd08623d34107849708de013c8d54df597122e2c2ae85ab001a2e0c03e8fa5118e3f840648a63098614443b18b710eb61d7c44b89a713461df41968f4f170a2adc06f80c5089e37e46f9833b0e6637d27a7cb89171615742d5807d1f4a231c7f085110eb21b2c2e08fc116f222044808b8e9e9b13347df4f03917a410a72bc1b70306224a40fc3250f0503265c48fa5118e3f845c181fd156e2c5c04b90af16e20cb406080c9093e12a425a8b87170a10c436585c108de04d424b40c997123e944638fe1215e2dc40df88c9111e23148068b830b561574064881f170a0e641fb85390792077c5c380e51c5b1c04479481f837e3e94464888f11aa2314806855d0d96139c1a083f7072e11cc05e919d12110d0629c83c903be2e1c0728fda81930cb404b88c71fc2231444e870f17062e24338867904ca08cc11a83c301922e141cc85110efa3d4c7a68f030fca136c39c8733171e2e1c7a78f510dce4132064c671012e1b2c27385c108d61cfc8c7842308621b6c1f6912e80fb00345c18b8b171216ac2ae89a513522e34260807d0cf6175c46388c91fc2223c0648a631c5a05948b48513156e2dc41cb839921a205cc0bc8b851eca2c5c0c6834100ee022c1fd802b079207345c3811303e50d065c58b890aba16ac0068b83171a19ec0648a631c5a05942608ab70bae231c7f08513072e43441cc8b851eca2c5c0c685150eb2207c46588fb118a241403e81b90a860d043f98eb91b0613e47e984311cad0d063cb87bf0d62) (ReplayFast.packedGroup 6 0xb9482b8b710b76080458b81bf0ae22e3435381650342076c6fc882d11aa0b9c3ac856723110b9e6b28e0f20520b9c6f046a78da200341048a63156e0f9c5c280c501be0b941a0905716e216ec2b885291b8640a435346d1801a08245318ab707ce2e1406285b501be0b941a08925093e415c5b885bb04022c5c0df8571105613445c380ef084a1b440b281db1052403444e843d887a077a368c5291b860ecc11d86a785d237821f3c2e5001a0d04492849f20ae2dc42dd85711f86138c2658b83171a2e1c368890b23921d642b3913686830b9482b8b71001a16ec55b8201162e06fc1048a630ae217a43f68b8d06822e1406f85b5018a12fc3538b830ace19ec70183e702ca05ec0d081db105a23543bf88310c8208ea1f3c5291b8240a41f346a7801a082453187ed171a12fc55b80c50fce17a482b8b710b7615c42e6882b013a20bc0b2817b03421a9c11d841910621494703482f905614a46e083b304760f9e1748dde868300342f482e50a0616ec10485710b9a0d040bd83e71aca1ea43d784731f3a03621f3c00d0bd21fb45c6820914c616ec2b882e523762e0c2628341033e002c0bd81750cf6159c3f38b8f0a06080458b85cd134a26a41cb83b707ce23f45bc879d105e2e1c21885a703a600ac4d1c3dd02223fd2418cdf305ce377a417c00d0412298c26283c90da2222c1fb43e7971a2e0c33d84c5001a16ec2e689a5135203940778119170e3fd41ee83db00561a348808f9d1c050d0600687ed171a17a42dd82090ae20b948dd8b830cf6159c53184c5156e080458b81bf0a5236b41cb87590efe410c489883711220d02172c00d0b762adc1008b170412298c2b88b8905ca41c43f68b83206a17ac5c280df09ae03141cc8b871c0203bc1df8dbf001e449a172c00d156e2e242d985bb04022c5c0df820914c615c45c682e50bd6127c1f3816510622e1406281db105220bc44e881b113615844878399170613445c380ef084a120448bd0ad11631c542254831801a16ec2b885eb093e2adc2d98201162e08245318fc309962e0c5c3855f01de1b4445485150eb21eec3ce879716f223f45c743e785ca2e345c484fd001a2adc1048a6310622e1406f80c51b8605ac0b4816716e20cb42b083e717060e6433d8e011f76382a1f3c00d0b7615c42f5849f04022c5c1048a63134e268c1f1809d1fce13446ab818f170e03bc1f38dbf00be0454040809f1b1120c600685bb0ae217ac24f84fd156e3f0c2658b83170e157c1e4867b0da2222c45483fb215e01dc5b8832d07cd1b460068201162e0824531900d113a46021f3c00d04022c5c1048a6301de172c2b881b71cae060c8d142e5971a2e2400685bb156e080458b81bf0412298c2b885cd0bd21f9c5c7856105ca2e1406f80c5097e0f9c0b2819f121e0e5c1cc8b830d4e10621f3c00d0412298c55b8b85018a037c5c485611b8205ac5b8832d07ce1d643b786d117060ef41cc8dfe8da3003455b8201162e06fc2b8809d0182107c3388fa3122e1dfa1f3c00d0412037c5318ab7170a03145c48dc102d62dc41968e070a1e37fc7d7830c85cb00343f38b8f171215842f48b8d156e16cc2dd8201162e06fc1048a630ae20b943ac87af07ce05940cf8515115222c47f0889d106224340ed877f017a19c433d846f170610c4866841f170e12cc8f743e78eb200345c485610bd22adc2d98201162e06fc1048a630da22dc48578fe1121a1dfc40f867b07ce2e0a368c7af0eb200343f38b8f171215842f48ab70b6613f42dd8201162e06fc1048a63065a1dbc1f38b830da2024c1e1846b08e610d406c43e7801a15c404e90cd036e03040c1841903be0e5c8d3883485cb2e245c682e5033e059400687e7171e15842f48ab70b66080458b81bf0412298c72a8b83098a0f9c0054fdf8b6606fc289890f1152046480681e287cf13f42e581871f4620d41f388369cab00343f38b8f0ac217a455b85b309fa080458b81bf0b9615c40c391451f450b9600685e9156e082453182e51706131433d8fdf16e205ac3b18e549fbf0b945c1800d0fce2e3c2b08ab704022c5c0df82d51f4620dc46a877f001a158427e87e7171e080458b85cb030e2adc0df8fa3106e224c1e5820914c646843c6909d134e268c3ad875f17170d6480a887a8da3003455b8201162e06fc2e58571036e03040c18fa306ce20dc4048893125a0f243e49159170d0b9600687e7171e15842f48ab70b76080458b820914c615c44d289a9219a23f45bc82e50d7f2dc48578763064e4262172c09d065a3f0406083090d7e1b4420f82c50d06188a006d131001a15b45c589a513523f7c2df856505ca2e0c55b85af235605940ba817b217a40fc0dc8077012e022c531802b0986176c468881d230e4674484812d037a06fc07291faa33b02f40628b850d96465621a8470a30f2e2c55b85af001a15947ef856d217a40fc0dc809714c6176c464888f118e0b945c184c3235605941cb91e1170a0edc8ce503fa17a2e2c55b85af001a44c42b2905716e23f7c0c68b17064e06fc2ed8e9f118a1f94806903ea17b2e2c55b85af0aca42f48b2c759230d42f60069131235605ec1728b8b0aca16fc2b68d6523d22adc2d785db118a24148c68b8f21e24592172cb8b001a15947ef8ab70b5e0b942ed88c911aa42f43ac8525232942f65c58ab70b5e))) (q (ReplayFast.packedGroup 6 0x38a41748e5c90e743c443991a6a4b7072c0c881f4a4b313b40a8514f8396453a438c361030e3eb40e388711012079a92bc273052110fe2ae85af106a40343ec8fe1118a076c289843f0bb149562e092538dae1ef2928c55d0b6612f406285d91212231c2c288971fc2112c8a28514a49f123427b524d8086036a925c4a32493109424052478d9a1ef2913cfad244e47fa922c2730691490e2d087dea4830744167523f8eaa0b3a8b1c19322c548f60b585b30ec615848eb523b89b217c283cc18720f1391616c8e44a4730dbc91bc10103f10b9e1738784a46b15bc275841ea4670dbc0fc52318b8e41e2917c6ff0e7948b636687b8a45716ec2f85229822607da84cd0990a213eb60c38faca44f2024438522585b2389a7d6c3611f59386608f8e189033406440c52238d1613b420d52218d9a0a5290fc7990ee948763088774a437014411dc64b04754866366828ea42f014c82a52158f92241c2ec4405882610142ac52138cc2197c2ac52118e1a0aba906d20d092d483e2d58514a41b0aa424a51ef8f721e643258774a24f225c225487d8c7a449a1aec22510fa0d72749d1ef1d2526ae4d585d8a3df0b748f751f18b56475a749d1f11d25482e2b092098ec616c48eb52078732144a901c78323f719ac2ec51f5814a09aa8f8c2d91cc947be1758e5ca39315ec2bc834aa3870da47e451bd84e60a328ddc27306a146ae13d862290e721cc49751a786c63eb281cd03910b946866db8d59024a38428cec3d509a6107a8cbc4c70bb946262b28908a30f1dbc3dc46b9900e1ae2702d0710b76138c3658e0511d5460606283991c013d363658f4ca2df15bc274868b082d26ae4d588c49fc73f8c857516d8b8245ae365846aa2b312f40628908a29b044c7e751458eb2453289bc55f22d944c605a802a885f1b8436e9015085d449e31d87b8a22b044c24e50e38dfe1f7a866c58f0bd542f61948384a15b46b4462509d899a126284dc3950b4d421613f802aa0eb1bfc3f0503f970e176a7fdc6ff1f893f7e1b483849f7716ac2ec4faf8dfa125272bc8331f492e3e0dd87c8971b205c8ff4b899f4a2e1e1b08b85838e2e0e462900d22592de6438886f10122dc64949074962f1a0c3448622956f090412d4a638c861a7431149a991761a6c1d349a78d120eb420b49a581de47c424048ab8b0a112a353c0ef03bd14de6d68d650f6e05ec286c64507810c4601582e5839a04240f9400d8a6e2e1435388ab156e003417282ef0ae2127c82d8b8f0b6e17bc3f68b8d0a1a2e0c40f8b8709b2298c06280df062205f45b883271b99207e33d85670b9210941e486e508fa228445186d1125615fc3e2431185ca00342b886a70b6e17bc3f68b8d0a1a2e0c33d856720b62e3c4558ab702fa2dc417785030b9a0c940cc878512164034482835506222de45c3879d0c062c5c0e785a7090e07ca301c1bf1f451436172800d0ae21a9c2db85ef0fda2e3482d8b8f0a6e2e14177849f09a244545c384250a1a207c298916f0621143635388ab156e027429b8b850b6a059400685b705ca15c42868602903f14dc5c286a7156e00342db90d514c6031417282ef09a22e1c2b885ef0fda2e3482d8b8f0b6a127c18889271252225c46a8fd723ce207a29bc6a711562adc0bd817505ca0034177849f0b6e140c2b885cd134a26a488b901f09c6132c5c18a63171a2e1c1e4905b171e159c33d86e5134e14dc58b818d037201dc04583fb0056222c21a81cd120a470c2d345378ace0f242e381bf01de120c45088a70da220f429b81de934f0b94006857120b62e3c88b8b830d4e0bbc2718b8d0cf6159c2658b87064a1e144d3890a91570b9400685710d4e16dc2f785291b5a1d6432488ab156e416c3f68b8f171a2e245c183c10ace19ec53b9043036620dc0c1818d162e0d9c72ac1bf03c12e26172800d0ae21a9c2db85ef0fda2e3482d8b8f11562adc5c285b50a520e5c177849f21aa13445318b87018a3f5c44a89a7920a0c42455c00d0d4e16dc2b88dad0eb214a41cb82e505de127c88b84e309962e0c5c68b870792159c33d882f87ee3fec3bf46bf87c21562353c2e5001a15c482c8b8905ca00342b8882f170a16ec82d87ed171e2e342b08ab7134e1afc0b28b890ac200342b885ed093e16c4353832d162e14345c183990cf6221c45583c9170e136453183671fbd14360df800d0ae217b404e90d509a206e45318b8703060314077850c934f2e244178ab705ca15844d386be9c1f061c84d46a7831a2e242d8800d0ae20cb435381b91276073403b809d14c607cc5c180c5097204242af839910ca2e1a6ffc419237a107a6fcc0ef232137062d88fd722d614426c4c51118f342143bf49a7970a2e2455b832d0362025c04e809314c6037c5c183bf018a0e646e8489f916e2252417cb8909fa0b9400685710b72445c2f68b83093e138c265855f171a2e1c2e383c920b62e3c411c67b0dca1b44450892923651b4646a888f11261e141fd8183064a465a353c00d0ae226944d4817302f200ac04583e7865a06e21a0c1cd020e07ca173c82312290b9600682090402298c58b8ab70b9606fc2dd82e50682249424f83e7170a037c2da80c518f21b445c182e709ae2e1c07783c9084a11fc44f8897116a112c3c490e285cf1b445c1800d0412298c55b83e7170a03142da80df0682) (q (ReplayFast.packedGroup 6 0x9ae16a82891a1218cc112883f04ee2124403821d0422173c2e885d305360a646868c8304d611dc2fcc36106c62d8a23bc4771a020d8434888d306be173c2e885cd0ba617e44cf89a116aa42f419483830286335438787110dc613e468288bd0e8a2c5a66ac5d10ba62db4375873b0ca634122fcc6910dca1ada135c2d50c661fe411240a58e6a08b416a8c67051e339c19a8cd1107e405c81183c51a1a09b413585f9000e029411f8c83054e3362668c2110a9a153c2a8853f044e0d6c0a98cfd007a343c23481551931328e62a8ca31a8a34ac46cc52525f521e6030823e8e6b08b4631887911b21cd466a828f198719742e785d10d3a1cac386473599861cd4662930b19963344653530b8db6173c2e9835f078a0ac41569023015601bc42d9039822a334e08b82b48e6b0a3c2e885cd19ae1cd43f94ccd8cb208fa660c69920712366116887918c623646698ccd198133461c08cd6999b165c2cc91c306520974132821b0486010c653813f033e0c3418286430e9e0b4c010802901b61b0e3618622998308b466985d10b9a335c640c6cd0fe523c6055811491b31ac41474879845a318c1448cd3198a23c413b88790512334c6688cc50e3e0adc42f885d109e236464085fb19a93206150829b19023304664c0611883195411f487985aa3104660829b052e33546658715056e217443c836306b131062e785d1188232046648cd50cba1c343988cd699931c5432c8cc8988302bc2e785d30542335438a8659056e217c427823f00b2017408a8133188133262e785cd00c24c2c08b811f02463104666841509f21cec66b48f1845a318c662828919a602bc2e885d304e64c6c4788cd5053e0a6c6658cc116aa0ca418a8cc891e317442e985cf16c61a4438a88f116da330414b8299190211dc15b8b55199a216c85e873b11a6334432986eaa63733146698c63015e173c2e8931d17ce4c7c66a86910e2a23c46608299190203bc23b8ca726362a02478c5cf0ba623c298fc5cf0ba22f9c150829b190203bc5eb8ca715020ca409f825aa63b334c631931f19aa0a7c98e531f815e173c2e986910e2a4c7c66088f18cb21bac47888d3109e216c11f82b900b2018408b811519014c7e14b931d86c2332a98dc14319994c660df85af03b53eee2ae8fbaa62f17342e9820ea62b019c08a5039814a40e415a531380720d6a2f7c5710bdd4c460c3836716f20c8a987cfb7070207ca986c07300de125a7cbc0391f2d40e681c826ea6170ae47dc823ea613028c1374e43a612390c1748ecea6130b6c16c8e32a03f15c4104901ea26703bc258913303c54c1e1e484a908fd4c162578480a607081c1c153018aae1f6c15287dca5ff1d3c16752a7808604cc95346f98df20f6c24a52fd8b7a10c426686c7076e11aa8e2c5c123894bee208863f00920f0a97cc099120606cc342855520aa106297bc56325eb12a42ec52f382b602cc01552f18ac60b0219dc62706754bbe2b3867b20854bb63e2892b125a228c466847d0a621762975c56d012205ec0d952e98ac613044d552e7809218fc20883c09eab3d5c782871f1ea94b967618e870e3e3af2971c9710cf62592970c5bf0b82415296fc3e30d194b7632286490f7123fe25a88fe85ff192c17f8774a5b7004c06d52d9861a4b5e0ae82d2a5ab159425d920290ef009400b80e08bff19ec50f427188c613da00ec01d003e41da115c33906b217fc43d88772032408c115800304e117fe2ff85f506720d6443d901910d208ac00282169df30ce477c52d3946e287c2558a2aa2a315748a852d1903a2342967c1ff03e94b3626585eaa0bb082c82e52cb8fd20cbc1c252c9902e077a8dccf9d237140262df876d201235928fdd1fb0f094b1e04e84f8a1e743cc2ed52c580420602961cf9d24e60362960c027005241da95fc04b03014af600a801720ed4aee2db85690bdd4ae632f877aa56f15942ed52b58b7e1b143b687b6a56715dc2ec519d8d164672958c5ad0bb14abe3d485a6a55b16b425d85d8a557043c084802aa553013c9534e1b823e386a953c0ab01b54a963ac8d98a5471e742d352a18532097a94fc0af01b54a7610d821904bd4a6e02880550a514a661d58e5ca393061c2b283672392447e85685daa21f447c8878740a52f1ef488787baa52b053c22e8146a273159426091392095449e89388c6a5270904015529186be44b2947c839114620dc2e580ef0792224c2be847ea51b1c2c7e251e5906a03142da91e4a517160c23e528991aa413a943cfb10f794a162c88593069d4a0e139828e971f0d9c5c78602a50313b4345841ea0f71e0c83d87c4a4ff1bfc3f087df0a861de42c885291b5a19246da527d9c1e2eaa93dc437005549e624d84990aaa49de2d181faa15715ac85546a18d4210e293ac56b083d0fa61f488b2a4e7012c0278528a4e319ec7c741f7a4b607da887c7970d7a446a210c241055507de8878193a4b607e40fb8193084149be83b87e0a4db03dc07e802aa0fb1f7483e87dea473026c0a74e578cfa230c4244203840648e20f0c187037e0d9c72b81e0a4d7136c7bb48ff873216ac7eb889711fd49a63c789aaa4cf16842355265839e07da931c5931f9549862a285550839497e72b912ca4bb0a6c12f522587ba03fc24b5223813610628d3c6170ee9397604d92229c5338a416d92249c53) (ReplayFast.packedGroup 6 0x2a6121825c814b000c05e822d01524c5c08b82d5014a0c6a19ec56317f10c6e6888cd711ce4c4a15cc32d03dd031e40c80c6844716642cb85d10ba646ec1be40a9845a000c05e8cbf014b17442e692210fe501861b38363167100f602e8ccc800b0d845eb40038e6a08b416a80a5000600f4019835b107e210480b885d0152001414a8c75198601846384005845a1cd40528003007a0b54019835b107e405c420885d01520a2400241338ba217343f94005856a165c2c5811f000a0a8414c829d19c6349418d83151a2e17e468d4005991e001415b40a980ee0a3c14681330152330c12f40a98b9e173415a82b7022e04ac38780a88267173c2e98133015601bc81c4133844604cc64742238b9e174434e86690e1a1c3c39782b9023e04ac6444133823e0ad201ec003014a1cd411682d5007a0a3c146804119e2315c09980a7191e088c67185cf0b9a094469e862d044a210442e82b70e1e1c8c054c2711a65029e2e785d3015101062e785d31986029c6778c53008202a464540419986088c66f82a50082348442d833520461192053c62d044a20fc420902310ba029c622833d187a088c2328c43066a0a94624433d8b9a0adc38787230016118c09b924e814f18b4112884110ba173c2e98041067a029c054c0ab0151029e31682251082217405382b6867b173c2e684630e5e050427b40a78e4633b4644822319b9010634e85cf0ba219a4020870c807b000c39a82d5007a0a2463a8cc318e218b4112883f202e0186030829b18c9018632a823f00c20a8462e403d8006029439a822d05aa0a5401e884110ba0b540538117057200f441f9017000a315c099c13f1975029e16a85cf0b9a0adc387803d107e405c0028c571a861c7c3908d3d1a66105427c40058e1e173c2e886a905361c3415086510cba001438f8c8d10f23382002ccdf10f2322a001c2d50e6a02944cf885f00060a2400280a7056e1c540998c54814f045c05382b90e2a315201ec211044e0d6c1128153007a18b43198b62814f045c0a080a7057104ce2e785cd0e1e1c5438c80a709f2105469c400585120b5442f8005056e029e38d87151a61001616a803306b6211c40980af0512217c00283e31186029c0998117026e0ae403f871500b63232099c2d500660d6c42488070b9e173427b870f026618cc1ab421799220a7469441339a721cec6a340a78066173c2e980d502660ae403f871500b2016c05341338066173c2e9811f056e020438a8059014f045464640058b9e173400280d509f2010638782b6800b173c2e684f3067a13c2001c2d50e6a02944cf885f045a0a3c001883f108e405c81188d30d36204c00282170c72010405381330dd60fc41e284630b850f1667686990be60f141378c891a3e001c66682a319b91bae2e785d3074e10ec2e186eb022e047c0958c890156045402c806f199a3372375c2b900fe1c6c0038ced0beb1a6413745c38b9e173427885f5067b1c3c08b82b8826701dc2e7854d0b9a14fc1f18419083a118c39b84f7022e050c09b807f00b631fa053c217008218e4358885f02660f8c46180a682670cf41d386eb0e3604cc23180d50b851bae19e85cf0b9a0ae408b85f50b8612b42618c2d0d9e30922fac5cf0b9a118c27945c38b9e174c2e1433d8b9e17342e9843b02660ae408b84f3067a170e6768c510d3217cc1378c89013e4c5219ec5cf0b9a12f425384b9183d04ce2e785cd0ba61c3c38d84f119da314434c85f304de322404f80a982664c52053c21707c60ea41d384fd0b62170c2fa86990be609b413780a9014e1bac38d844b112a0cf445b46eb8b86153429f82b90dd6127c3fa84168dd7112c44a889d116e1e3c37786eb0cae11fa3fac5cf0b9a12f4253868b185917d66228cef082a33b438d82b6842f17d434c8cea800b000c16a804f08d219141e083e30fea230c002400385aa0d6c0018224800b191402784690782085c34c883f204600123fac2d507c6230c10b8699006621a43fa835a842f33bc61d8216918718b438c86531cae0892434c3e305aa00cc1ad88471092204c46188690c5a1c64329867c90d321a46778c3b881633b438d812b057121a61f1804f04de027c003807f0bef045c06d45f599d617cc13783c5190e001c68e8ccd0546336a002c04f08d20f040028217988a1044677400584de027c66980da800718dc31686390bee17d431282d5005a000c0028033007a30ec137885710d230fc64e8d2d05f6345419c8216987f11a41e08c3f02aa34fc9738c58987f30fc2088ca090bf084442f885b2032408c113835b044a000c019803d0c4a17d431686370c662d8c144826f187733ac64b8cf308d2149490b4b63994634e24cfc0a50e6a08b414a9221133d23661ad88d90449267e16a899f044a211c420869b10ba173c2e682b7056a1c6c08b8c6f09f213dc22d83e3087631ac02083a6933f18dc63b87af18f5236631b8c770c5a31c431c8c6b006600f461d88d918bd02960528735045a0b546338cfb133e0a3c6738cd1107e405c8118b631a1a0a941548cd90446320a5b1c6990be609bc64180070546333466c499f814a33ec633873505aa0a246848633044a20fc80b829d052e0a7c6418cd91a1a09ae0308ccc814b029439a85970b16319c144826b19b20c5467c831b19ee17e617a87be88ef173c2e885d30bf1))))) (q (q (q (ReplayFast.packedGroup 6 0xe548b64b918b5a128c21291271f752dee44d88ca94d70e441c980990ae61062534c57325f1293e1ca83931f5d23660df843f23fd233e1168264908f27dc1cc8a028ff308b4183443781f210dc24b473584e60a3c17c83488d4b16dc294458b818a2c6a23bc525078509c632e86a50c4508ae2b8905a814b154429f809b040e06e2020d057175a2f9c1c18207014a010400185cf0b32165c2e885cd0aa214fc1158271069a0be417b81b704ae061c23b8ba317362e7c5618a6f1f4a06fc077917288ef0d9c68c8d270efa3482138c5d10b9a2e045bf8b7d03c22ad2115ce0f038e173c2e885cd17462e6c5cf8a6f06c2162a052cbad014a085e1948382814b000c2e98217014a293c1038bac842f000c2e98a9e814b000c2e985cf163a173459084b1000617342e98b210b5e17744628905175a0cac00185d312f217445928041043216642cb85510a7e08cc8788b15069e0d3416182f7036e022c84240418006173c2e885cd0ba609c41158b2516422c7454f85af09621774462890521e22f9c5d682170706000c2e9822b153e09c402082d50b32165c58a834f014a11dc39a8c630ff2236239ac11b0232311c0ec819f193111de6418c5d024a076461e819f18f908ae1388117000611dc0df87350456211c2d785dd118a40344678a6581de21a2467c477108e16bc0018271022e1cd411585dd118a40342e785d10c062e6a423c73517ce2eb410b838504e2045c00185cd0ba22e8c11585cf06ce347c3f784f88e6b2f9c10b82710006173c2cc85970ba2173404e825b047a1cd45d18b9901de23f44238b7e8e6b000c04e8551119e11dc0df82710b9e174439a8b9b173e03bc7d288eb918a4034434c18703bd1cd65f382170006027412d823d0aa2233c23b81bf04e2173c2cc859716de1cd4423c34d05764c4239acb7d16f60d9c2c5c55d226511de00185d10b9a2afc8e48ac2842f09c408b804100062f9c5d685510a7e085c1c081b9013a08ac6308caf196e046c60f8c7f0e760a8c12e421784e2010400185cf0b2e17342e9858b042e2c8458e8a9f0b5e12c439a8b1f0f761d6423b91508e6b01040be8ca508ef076463d421788ee09c4020800305aa173c2e88ac3157a03bc1af8cd718f6085c648931319ea0aa441f8d4920461b9c984447797ce2eb41c582710082344463d812503b2316c0cf8ca484e3000c5d685cd04e229b410382b884e3000c5f38bad0ba215442e9853f04e206e41038a6f2392293a138c0030ba2174c04e8097045629945378a4f0ac6290c2d781bf0bb2451c462422b8b9e17341158271173212b45c942718962130c5c8422b8b9e17345368a6909522992020c22b00062f9c5d685cf0b2e17442c588690e6a01045cd8ba5095e11dc1c082070f7a09c469a4477983e32da020c59700062eb45f3886920ae08ac2ca85510b1614fc4238381057206d40dc8c1f0096027406f804108d63a5c3df404180062eb4115884707022f9c2cb8869183e32dc00182b90a7e15445f381b50096036405781b9014e01dc16a8ca7195e31fc020812308ed211e2cb8003175a2f9c434873520ae02f416a85cf0b160e2c66b87bd040e084435880df108e11a45358d2f0b56089c422886712020d62434c7ef11d60e2c10380de8e6b08ac0018be7175a165c2e6858b17421cd460f8381040e21a260fc5cf0b9a154429f82b9258e06e239ac0030b9a173c5cc85d3164208ac5f38bad0aa214fc39a8381057206e453680a701de12cc64447358b9a173c5cc838b1a6a081c2598a6c88ef32bc63f8cab198232ea115cc1f17ce2eb41c283830006173c2cb85950b9a15442c5853f0fde1efc3b8876f040e037c11581b7013a010c27c83c308d508ae5d68be70706000c2cb858b183e1efc10380bd05aa16640b2804b05f603641a680af0e6a11dc6658d231a2633a4319822a88ef17442e98477164a0d8c58a44778ba217340df836708ee29bc5d184b12311307e5f38bad070a0e0c3f787af061a012c0cf826504b618ec331868d0a9a14fc103905704e2418420c4be786522eb6001800c96c7013c3229060933f012c18648ff81122ada469c6fb0dea188a461ca1b141647244c44879982e304c8e48b4e90d309c43de485f86c22a0223bc5cf0ba211dc5f342718b9e173413848478b9e173469a8d4704e231ea15cc5510a7e0ae240cc21f043a0d42409c213200120462d690e6827f04fc10747f58d3209b239ac5d10ba62ad454f8e0f15851bbe40888568dd7159c47f46b78b32165c7e445f395b60d8c5854465948229348e48a4a878b184c122802a86af09dc14740618f7632043df400580c200145aa4139900e1ada052c0b50271000e00180bd014a0ad6116828c814b029400182d504ea11941168329056a0a7414b829f06ae33146418cd9078a343215ac2b519f50d5e2f98356856b173c2e98ccb2626210442e8bad056a321408b8125022a019c62445f3853a0a5c14f83810be50d5e1c18ca7053a0a5c14f931318fe32a41ab8cba8be735246488ce504d63ee45d6446586be09d42cb8599014a470c00180bd045a0a5419490bd0706119409cc5cf0ba60a6412d81392629119623285f304ca067c2fcc7af061917ce12885510a7e06dc0b9817906361ebc18345c387c613c2232c25d19860aca1e2d31306af1a3c135431b843e090496b861d0055) (ReplayFast.packedGroup 6 0x48141a74747831e1d1a9a6c8a9115e241444d928b0f8d38866f58d91023238829a5cc3520ae2f1a997c0ef084a4cba88cc49f223136262b38d88a6930f5426a8dfea68f08a420e53458ede1da431153438efe1ca49a0c7590d623f0299fc5670b620e64288877d07ed37e649588a31bf114ae295868ca67b15846c4533b85c61dfa868c67121a1434e25b90d2a673059418653378ade13442f550e1851e0a3435890e0a65f07948e3932ea66b1e8c69f834f0d5b1ab421c5333894e3f5a998c88f07ed4cbe253847e9bf312e42128df89ff70ddc7fd47ff8ad21ffa996c56f07aa134420c4229872608a2995c7ed248d481e2d892071fc22434827532998c24c9e28687bea613440498451e78cf62ec23c3c8d5111e1e1c8f383f6a0330f5480c53258e021cfa991c53511694c8621284a508894c7e26c82eea63b1b347e04171902601740b8531b8f2e1f9474b90faa6271dbc3b48b94a61f1db436987be9eb713547ad530b8f2e1f9492353098f7a1eec3b38fb0a5f319c433d8bfb09aa15ac1ea92d98136107a96bc425113a22dc29a910a86cb2f4c1b28c1aa5ab0ba476d4fa984323ea268ac6130c3a1dec68a4d178436345a967c60d0c2a1a32966c60b0c261a32963d2130d1931f61428c7ca55f183430a821b04321a3412e528b8b06111a93dc35f23354996116828f052e097292cc09924b1493e197838aa44724143e450cf80aa433a86cc67b21b148061df83bd20520124900521ba5ba0ef2908c2bb04ce0cfa8f6cb7906ce0c728efc233061946ee3709014a2f713548bd51a7845a0c328ced2d9060d46660ae82d0a2ff044403a517d881a29dc1e04f598e2a3d623a3c3d90e8d3ed610c821d0519113e1328b171f6911262248577089d45de1b0836717e145ce3f4905c9e870b6c7a1516d8cf63e028b4c2db1df53ed6132825b0cc63ed28adc22d0529450e2059142a2a3057417982ce9ebb0cbc1c14f579e123d7438d8f56890f121c2d34e1b9b06386c745514787b2023c20e51298482097a893c0ef08fd217e1b3885ea20b3b1c74587191d81430632186450a5942d61ec841e98b31fac62c50998ad64672842c4a3256141fe3ac8306a0cb09e41a74b71906e2dc2830c3dd093941763cb87bca097136c380917ca073173c1ea87469ea709cc156432986523d4a80cccdb09364006088802a9f7315942d687631a853ea610e828e9eab08dc14a4f538fde3f7a783c36523353a5e35e87bc99cf134c6734e578f1e12f44d54e058946303a6a4c41d23da106a6a3c3d5086d35161cc8f769a8712d41cc91770bb1350624c849d07aa13ea69fc5d10f463ff41a74d3d8f1e12d44d54d39897a4ac24d8c3271361181e30391a69a6f08641824d35864e19b2699c67104c50ec62b583b09a63059464e4d2f9f324bfc30486170db21efa684c36524d102260448d089a5b1ac48604d2b94ee06ca456c56f09a222b2694c42501de077c8e3847e9a4f3cec74485e91e4d34963ac830a9a473a142f48f229a4315e48324d1f8d6a1acc45c4b9b9e0a17a47874a6f964a2e6c0778a6e99af0c9c66b4d1d8fce44ea68dc4250792332a68cc6810d0e36d2683cd071a6e1c646a04d178c2a087430d92109a2b0e4c28285589a27174428185bf0f2e3e72687c0cb01a200aa686c56d02ea44a2671c56119c5342607e8241029e01d41ee84f09a0b0b0c680c18b02c533f62a18f5299f7063c03a4cf981fa33de1ec90da99e7150485a4cf187b201d2677c63f20a933b62b9809d036533ae2b0907e92d713f42d888b4810b25ac4b6802a810705f46704001810600040424ce9896e1ad41cd844499cf1c048bc4ce58dca1f24836924899c7456c3c349b193623eb2670c32d0a91337e1168cdd861a0c143a782d299b7042c7ea4cd9831e02340d94cd78ace16c41cc8763213133561ba9264989f41642a18c4e99a70414668c4d52331332e3c786e523a533163cb87dd20fa150c8044cc38ade13442f64cc18a8217b265dc1050e16126a657c4ed247132a6822823e9947172448288b30afe1f1a650c4d90bda15042a284970b4607ca64ec5b1240d32662d7911e992f3c1c7aa4c8f8fda3812646c5632095322e0c3917e991317048ef4c878aca45a2443c55f110d233e19488ce814b0cbc05243c584360f12642c5ab22a1320e0c8930e82af14040ab48058a0220123a4c4ff0e9122fe27f88be88ef192423b4c818b724b3247ac18d259d089e2e888f484230844113436b831a0daa352c5690d4931fe2b8905c98fb0c0c90d482b8ad620aa63dc79d20d531de1628db298eb1b9494587ca8fbf126c24c83dd24f50dae0ff836a8def1de43bb8db50dee1f7a3a3c5030e8d31c625483c908f912462d380b70921100e035840307c12486212892096f712f42278b7b1f7531be0e781f298d70dc49654c6782a2051c08284f098cb0da41c14c6387220e548824c618ad216dc6b24c5f872a0e4c26c8105092d31761c883930ade13ac9114c5986e20e2262bc4e114d5065e0cb855898ab027461d4c539ef63c8438a8f7c98a329ac5104c498b4a1ef2623c5ad25a931163d7828e98870e441ca85050b7e4abc6b24c3f86d207522ffc5ff146d30f62768a6a98770e441c98573083930b62738b92984b1e743de4c1f8ae60e441c9868b1f512f9e2668b92974b15b42944b938722)) (q (ReplayFast.packedGroup 6 0xe642da856707c633840b28c9d110e22bc1e383c911360fac6064a6985760c8a1f5c10507d51e562a1879487d71c2c633903109390d9604b87e5013e0bf40c38c0520ae304c1cc84fd0ace0f8c2e5832d19c248040b28dab193a22a445983c907d649ac60642fd813e159c17e81bf0b5e176c462900d030e077c07280970b5e159c2ed88c70fb2347a17ec09f20ae33840b28ae501922ba204fd05705fa06fc04f939f013215cc1b28c051826306c2da856106ce061c53487f31832334445488f7065a33849c1908702ca4d2428a8513181a1d641cb84a50dca1ee493086b11eb719c43924cd1a01a24140f387c901ca1b6c3728f5b181929a604c8573140e282c8e78a6886cb415c17e809f273e0d943ce81bf0aca16bc2ed88c5201a32648968a1714360d7c19691ae86cb06fc2e58805180a0d946098c1b17a61e3c8788187124e24b44b5880919a120162b285af0bb623148068c9923fe2f5a04fc2fd273e02642b991cf013e3fac5058a07100946be04c8573239e421c0d8818f02f243ee17891ae900b0cb4902409f813215cc8e790fb037e415c2e58feb1416281c5028a09180a304c60c8bd30b6a13f42b08361030e4f3c0f38835106e20e47f0889311460f1c1968ce12706421c0b293491bfe063c28a8513181a127c015875b0ebe0e941e883cf2492027c36f9149057e20129e7c0990ae63fac5038a0b239e03941969383210e063c0158147019600328e7c18b02e606ca7f5c5650b5e176c46288c7201a1f640df832d239e3fac84353cda3fe2f5287dc09920ae13b487d85730aa63efc0bc8dfea73f0bf40df905717f62fe47d288c5118e40343ec818703be03948e7c0971a3f4e7c67042fda0ae172c9e684fd0ac2473c57682fd15ca2bac57185b1097602642b992b1118a231c46489051fc223540c388b3078e347c3c293cf064a2bbc9c183670f924d249e8c6e515cd347e2b980990ac2347a9e7c09912c6257c6828785064a48169c19205210d0bf68e78aed279a158427e85cb15c602642b98ae515d62b542d884bb038e061c1b092b1118a231c46488cb201a22cc7f088d511f6079c1e382fd1a3f19c420e8ce1072e059428942fd813215cc572895d12c2158482b81170f0a1dfc192875b27064d24573847b079e1c943938d1f05f9473e9e6856120ae4f3c57791cf1a0a257c4b18a6915c5473e9e685cb15c62b945758ad50b62071c3c78d0921e2128c4938ae712d6041421191cea79f415c87d85430aa62b8c04c84ed083e10647df8685242d4f3682b8ae8a79719ec99dd33b0f094f169e28bb8a75302f49d453c98dae03548ad53c78d621fcc3de52b599322ef237bc7970fca4ad437b53c586aa2f4a8dbc5c109c2026c6cc83ab0ece106c34191b7162d4f0e6d6852d0ad640a237bc6f70fb94f068af81dea77f130425d8bf4a14f1e5c3f290a6a59f12a460748a5a59e22929dec64520a94eee9d18aeca77315b48b38529077200aa844d089263141fe116907ea76f405c11f53b58c6608929c4c3cd079633a49c44089812e34342b685bf0456319c93993ab031e022223bc05308ed4ece46a8b709a5f057469752598b8249629d8c5bf0f3a328c4858783275f1d648f4cd651b5a014c8f487bea14f139c88790a6a75b14a48ae8daca6f70f2497888c5113a0ed29b1c5c101aa1b5c9bd52598d963f02862c0990d164a7485bc573013232bc92c9281015608a2716c02b05e23e742d380b7029129a604c84ed218a29a40a880f701fa437485b4d0582e63412534c099218a03f427681511c5a4d8c068817314d14eae2df85030ba21e74178802b0b4e344c05b8146a70b02642df8d0d00ae4e140154cf9813233e29c2cd132709015e2b9817b00ad0986196826099f3063c67c53a9828e0544072849f08fd4e9e0c1832d210d4e9641988e4936315843b189b0a74716ec3f684ef0be14e863b887fe9a3b0ddc82d85431a394dc60b49148a5b313b496c90fa99770f5465d5093843e08741a44e2d89c24dc21f4c77121250f961f2936707d2242a079c1051c5903c61d0847f09fe140467483f70dc61b7c07880f307394e7e0a38165017a4c629cec07702ca06c21f2c56109fa1dfc99e890b122a22cc46683e50bb1338e67981b108320c9467152058aae063c1789204a7370f2425083f8a73334340154cd183ce108c21280e519a230329cbc6450c8635927f5c0e51fd5229e453883d03bd0e761ce9148a50708b494152d98aa6150c34592d89fb7133c7ed53959a1e0a328edc42523b54e4e8218928a723025c0a8538fa4da051a436c07110d94e36033802aa717139c0a85389a08a33329c3c0c50732243a682c1d11a094e1607b814680fb01f42365383812605e40d85381865a33f28d7d1af00554dfe2678436a6fb0ddc931537b8862133c2374ce3872e338a9bcc37724894dde072814ea6eb3e7421c5373a4e6036a02bc3b314ee49cc94d8056874312841d0537181aa0542660c5b9099633048ab50c785e2431a9b7c4cb0bd94db62b885ec876f0edc630536b84b23ac28e6d1cd11914da621982810d5d4d9e2b29202a6cb14cc3c153638132343c0a85361894645529afc81f18154d761938bbca6b70e649a75359864e29c29abcbbb19ae2ff29aac5b1073219ec6c45353864e2eea9a8c32d234d4d3e2b085b10a2148163d18377226a) (q (ReplayFast.packedGroup 6 0x4e8c2f6849f09b20fb466b8c1726be30521f6c09f0ae20d9411585bb0bda127c26c88050b6a06fc2b380f10f6e19ec04b83ed103e2ed46058ce10732061c1b38165193a22a49a6900d017a457c0f343ed977a305c60883ed19c11ede04f85bb0ae217b426c822b27460d942b380f1182a30746078bbb06ce061c1e48ca3115234c4670409f811203c404f8bb90f6e2baa1f6c3c902ca221a1b2c0f10b960d942e685bb0ae208ac9d18ff90bda2ffc5fe8bf513e627bc5fc849f09b22fdc57186e5084a06fc1b38ce50f9203944938fe112d642bc3c4878f17622f2c6828097065a4e0c0dc814707d7152c0c7904081e302241f689f101e2301411593a305de0c9c6048c07093e13641b392891802228449483c918e903c64f8808907da15b41f588f304560bbc24f84d9100a16d44b0890b121a244c46a889711222dc444e85671432285460e8c11140a19ec1e4842501e12586115905719522584193904e92c3159c1f18187225e21cc3ac8bd518c21ffc3ce805312c132a69ae904f1839282636d82ae940b172c83c8c1091e70fac04489f10ace0f8c1f68a0514122bac60c85b50cf6061c19387852512242c494889910d63eb45e988f318360d9c87a8ca30f920c842c1878d0f164e22479ca07141632ba1f5c08913e2159c1f183ed0ada16fc9d18aeb037e061c1f58c1b06ce21cc5e9879d11e6242c9d7912e91e7159c47943eb81124e8c5038a0b13e20f8c2df879707d61f9474b49f181120fb42df85cb06ca08ac9d18ff905de2ffc5fe8bf513da27c424f84d906ce2b8c0c3832717ee25740df85b50dca10942988535079e0f443e48927125222d446a886f0f1a1e2c89783210ec232a24b0c5bf265120169dd8aef103e2b9a1f5c7970ada16fc1f543ed8ada16fc82b8bb9176608ac9d18ff905de2ef45dd8bb1093e136440f8bb4811302241f688051a6a300a402c3ed011217541b2809f0aca12d42d68fb90bb2232419388d5209e3054402896119322ba2402c5650bb223144358fad21862f4229bc1bf22590fb604485d506ca0f8c04f85650b962ecc5db84b50b5a13f40648399030e17640b288c5119222cc46a83c9176a025c2a48325209e1e149ab83ed09b636a47b2815085fb3f8c7d240898baa0d941f1809f0aca02244fb89f517660c9c57285af2272301c17e8c99181102262ea836507c6159425a85ad0bb2232446a8ccd011214dc99d867b100a447c60e4805900a1e742b6856519a216fc8f445378aca447c57740898aca16b42ea8365096a176466688c911aa231480683e30a6e4f2c5098a0f01124f3229bc5d506ca15942d684b50bb2232466687970b7e23542b683e30fca14dc668c759225d33362ea809f06ca231480683e30aca26dc4dd8ac723fe2e9c95a8cafa1860222481c5af21e50fae3f2911b0a6d0d9604f83eb180a2ee457583650f6f304c2b0816b064e48221b2c3eb180a2bac2da81bf06ca306c5fd85730132027c5dc8a071416140c2df8d0d00ae061c1b3887317a61e7485b87f31832334448588950f6e14c4481895d181a173c26a8cf91c59257637291d92215240e2b98099140e282c24f84a5181a173c8918e2d031e03fc843824f19e11ede19385bf225e1e143ac92f91aca1edc60683970d624c821f5c3650aca19b41f5895d0aca027c2d68903256a176c46488d519322582481c5ad013e2574481856515da12ec2ec88c911aa2b1c193910e92c3305c9ae8cea920702642768e5d195e1a2c9c8890316c6485c39f864d054e097a4aec56507d602646868565013e16b470287f312ba20142ed879d1192235495a90690eb24bfc3c182d71d2925762d6856515da12ec2ec88c5119221ac48288d515de2b1c4b0895d030e0d9c19388d7225e328c19087c90f1a1e2c3b08065199a19648224e058b7e015c04c8d0d218919b62b28bff19322b8a1b2c09f06ca30145fd8bb915d60c9c3368c130ac205ac904466d813e02645dc8a07141616fc686805719f200ac3368d1317a6457c438466d940e282c9d54365812e027c1b28bf517660c9c702866d180538164fa89f719f24e121b2c565013e16b41b28feb206238140df85db118a231c80687d9235e05948b251af8b5a15942ed88c911aa231c44b88c5201a15cc2a48ced064a060c0ef80e50f0a19c49309123072e319c8d78ceb1b0e302a8d7cbb51b0f361c7eb4e05813e2bb425d91af02ca381457451af8aca16b425d85d9119223542a48325158e443e6758ae8a0632ec45fe8bf9064e1d8c6234feb813e0d942d685650f2e3fac8188165221e06fc2ed88c5118e40343ec9165a63202f40a3886981ca21a2887cd0d0b7e015c2d68565013e2bb44b18ac712be12ec2ec88c510d63eb456a8cf9275540c62df856d0b5a15942a491651b593fae2b685bf17622ff41938c470eb235946d68053264d38166438ac69b570d545ea4d1f976a0d545e74c67897638121b2c5ad0aca4b644f989ef17620c9c17e8bf9241205ac57142fd8fca1e5c2df856d0a6e1d64887849f26cd027e633809f05fa301482b8c1307320d941f187f3065a4e0c1df8eae98cf0bf457581bf06ca306c82b8c13180a027c2b3818706ce33840b28c9d115223ce80689051946079c3e483c70792039436d88f318190fae6048c9915c90d9604b905705fa304c04f8c0506ca306425b867b15d6) (ReplayFast.packedGroup 6 0x33de0478cf6989f1f9c6274ca1840a32827ecc3711fb143ce2ae920e934f15744d34c9d8abe327266cc57319b1320e0e58c828da3159c36850e38ace444a407c4b3101d431e28192c28637057418d50c5895a4a3a83ac56123e1410e2b3904290cb128443246c786e23f6437f90750f421d0436390768fc3478c3f050b788661aba853c9051e0d42763729222a137061c1a5504781de12c482382c10af615dc29881e3238e449a846c533114d42262bd85dc914f03bc4538480a0f31c2c82247b781de12c482385dd06be23143f1900d113a1b6c3db5031a35a40c2830c4c325e1411e25885dd1f4e231248ec709093910f625880ef0ac623b41e488c5087a227448e504586ee44d2820c3db19b540c646285dc906720cc2ee50018486098a7f5c395072211c270fcdbd024a387a7f1c5090a0e0b3a336c43120c10f9633683e517f919b6260866c9fb31fac8714fd39fa624b27d7c64908d53eb60778c8a9f4f227480680ef03ca078c29c91529c0b02747024cbb89aa32ea74bc647045a1b62479c32d11e534b69a78d2d08893a56332877a9a8f12ec690468589aa351a33fc6850cfd38b61cc91409c0b15cc93081b68cff19fc31148878a0a426a37ec6fd110d36a60cf82629a6f29f40778be29a6b131c1604d31950612c45fb4cf387be156266bccd71506131c5fe4ceb8cf61c92673c47108e610c427c4ce3898612a45434cd7898613045464b978d962e5a666c5070ee922fe45f9148995f087c69b4ca9a0ae2a22651c08d1fcd31e608284cf189710c424c4b938dae1efa502c763225d27c6912802a934f16ac28849a58a12141c169496b848233ea4b0c431099a11ba479c09d1fcd23ae03b81b6910f10c484e48718b9e4232434c3b90a51208e2188ce6903f03bc8f9410b821640023dbc7b709622692402c0ef10090ff662583fc900b26943dbc53909051e1e21884c922f114561bb907c887b20e480688a3118a4acc23f4437896216b42ec88c5201a227417343ed8c463fb482342e7884a03fe077843c81f310c42668fae81a7136c7d74089812e022204fc4a9239a4bda044c3ed013e159c044901f01a62ee407c8c130ec60b9c89740f9813e022480f80d301fe30641f68bb9140e282c2e08d0d064e413c485886b1f5a2f4c3ce843702f603e49c744378ada140c2948fa722ce4ee41dc8551218d03fe044901f07da034c5dc809f0ace03fc6098763225e022480f8c1307da2ee4173c90d1fc242bc57540ff8112139c80f83ed01a62ee45038a0b013e159c1f185c10ada34345758187064e0b9c0bd9391214e053c0668c1b00560d9c1aa80ff17a6145460642e79a1a139c9c880cd277103e606a800c81a70fb404f856701a603e421b816505ce1edc26081bf0b5e03dc2ec80bd030e231480693c0886f03e406983ed013e1524192913905cf201457640f981a60fb404f8567011217042e5856d1a1a10dc0b2817b103e1e1c4b1895f05ce133c21892250056033407c47878112027c2b380d31a1a172c21b816502f6207c2b681bf0b5e03dc2ec80bd118a2324806878725120c940dc818327811e1e5098a0f271d0b9e2b385cb15da2b1c57381870cf60c9c1e4878705ce23242ba85d6903f127c26083e515da284c507843101ee489405e802b01f303e40a444379a1a15b42e0854919e63e9c6d78529064a060c3ac8391086e4d9c2d7895f103e4dfc9dc481f8ace2bb4573867b0792480c2ba82e6886f15b42948391093e13041f28a0f086e4ee2402cbbb05fa30523dbcaed158e2ba42608c8687cb130496740d3813e159c04484e7029e039406981bf0b5e23ac2ed40d387da027c2b385cb158e061c19380d315d213f42d5876307ca33aa069c08909ce053c07283ed158e21c456a8327030e257c9c880d3019a2e4c04f856707c615b468690a700562bbc07f836715ce14561e493b087db022415cd3c9001903de2d78fd9263103c663c8514813f022480f809f01e2026427080f705722ee460987630ac244bc4868fe1215e0fb215cc0f7011203c42708099013e407c2b283ed037e16bc2ed88c5118e40343ec82b902ca4c6405e886902910ae604c8ced03064ddc0ef40f7811203c42708c570ae6026480f91cf0f6e281c15c8089203e02642b98a07239e138462b8cd919e610641d7802b019a03dc0a447b78f6e06fc0788099011213842b285af0bb62314463900d0fb233840b29319017a052407293a703bd1ede07880990ae6473c04484e118ae257c67082b982f20cb415c90870a9615540c7841f134e00ac3418435019a4714059814881e3027c044901f17f62fe407881870112407c5fd809f17f22b8c0df8fa5012e338446288c702ca40343ec908903bd19b62578bf687db15cc2e58ac715d22bac3b18327030e15842d591d7235205943388ce286cb0cb49c140f197620bf4571409f8112407c82b856d013e03c404c8c5709c236641d58759083246dc1ea8a07136e283c4fc895f0aca0c9c25785af240503c62b690570112170480f8bfb176215940c38ae3037e16bc2ed8097118a232480688d503be44bc0728759252a359204fc0892532022404f901f0cda2fea04fc4e71726429c94c89ee8113172c04480f106ca159c04f8c05180616ec2b8822b274617b427e8c09180e127c26c8c010792208a04fc36501e2027c2dd85710456)))) (q (q (ReplayFast.packedGroup 6 0x4ee616d82e106393d362e08f4c85f71d3c17d53b18b221aba7d5c5571f5602740aa8fe6a75f02ac7ca5123840e42026aac035224507be10381ee8de71bcc3574865873221921b9c3731fb235542d291d0a75706a40cc8558a753009401481d5110d48ee106923aa74f159c86252978b7e1e5c94b539f830e4cba444c45d228520562b68d648103222440a80808d1f1a3c01e4ec980921432755cebb07e63aaa74fcec91d821df474f5393841202229c8c10d12210c460c68365065a4a640dc81b509ea022c0b98310a2f305f43ff4481907a24bc41c88a301de1b9424050cd8ade13448669178a51f4a3c36d87c8a48f1fbc9235389a2c615629c2c3c9084a4ea47eb5383812e051a241c3c9095a120a935d26b1f754dfe2b284a926ee4c1c44e88a3118a24ac2ec85790f8d4dde2b285830aee26aa69dc7150e3e34ea9bac36117a946c68d88c70a6df170436b8c24868f0d141a352438ee231823f0d2430fc14d7e2dc84cb08d94d762da80c526654d5e2df85a6a69f403472a51a5831a0dd48d2534d8ae216ec2f6534987c60e6425c8dd31eca3a9a994c093036d4c861a49321069d4c9e02381b0a643074497f53198dae495a97cc35f26054ad613992b4825f04bc2ee52d985ce20a296ac6af26894b460808cd4a59f0d7c09852c98f0e0aa47e74f4f8b821b5c7a752c388ba4aa217bc2f71abd448e3159122a56b073c3d18379069d4ace2de83ab08d524261bd81130fc616842d2849d0aaa07ea455c0c51156242294cc32d240b02747f25187821a0a7492d516584ca098c119824121f5442e05680daa17b087c10e8352a11b141c1684445888a1c441fb5065831a07ca0f3c18706c2159c07781c7218a079a3ebc7d7055d3c5e19389ba9e2b372c08c8d6e9e273c4c78b87111e29101e9ba85a680d7101c03583e0890f086c10e82ae87d7062c1f541f183e2121a7bac09d21193b8e0e681f29d9f4e4c7834e339c660bb496a4c6f85d63b3a54cc2dd1db52a5e01582f120c91b163629186952b12cc8854a898b821b5c7e041af835e06742ac4a5994b23b9c3188ee294b318e43198f74949306341008c6e8ab724143e2420b9512082c2ad8a9906db0db4965455b8ab6082c54485bb1491156e544820b0ab6292654b856506d6296464c8a488ab72a242ad920495230da485e4a7d8116090467d82b30cce3ffa2adca890ab61fc454b4a738b724dba2adca8904160dac52c8565149232643f48a9884172a242ad8a970416252e3f8924e84172a242ad820b152d0e1e1b7838692930d7c3e3455b9292156c54c837115112526544855b25962a622adca7315120cac53e83630f1e2a244a5894914922dbc2d78a5906de07fc0c688f503f24594089855b0ae62a544d584a9152129ce5398a7ca52b073c94a5183a306188a94ac3751f954a3e2658c4a94e729241aa8a72a4d745044624faf831e02347f24c8f89c61b2c3f685bb0f7a1ee464785a11f5d430646688e4813f158c1e4809e94ef29dc9d64cb3819e035c01549a9871e26a2296d0c10a5a36b4234856b23a932c66598cb10ab139ce19983391ce549861b492449dab3b1474587151d8d392676a82e905d60b647244ed5a4c20b6c1768ed4a4c338c416e8e3890b304746e5430b8e961d4c185400790a2216411f800704dd48ce2d281fa83cb061c0f252298ade17aa911c2090bdd485e2b982290056023420c520f86de48a2904c1cb03e5481610585ee85cf227480681bf05cd245e26c8916a32702642b985bd075642ac2708057083205d411480cd2325480e0d8917d05dd017e02f80809daf480c71d82db1dad480e17482d91c9548061eb841c85f70bec7cc51fb8e321c7c7c9495d894a2572672c4a519c947361aa8bf0988b056c0ea40a5814a081c04c832f1fca06c40c591cd01a2032c0c0838b045a0e0c12d836906360a5c6228306a39b02941038099028e0cbc7f2818b03620e0c19782a304b608b4117818098871b948a04c3f837e497a052c099014a086410d832f04b5029610380991a1a15cc8e680a5065e42340128383071630fc62151cd840e026468691cd1a1e063c1979086a3e719c48f8c56523f547a624f926d029d47662d793190fb2231c2ee51cd865e47328ebc1bf0aca16bc96451cd8132081c0a38d0d036205ec93651b78aca45d2833c2070132419a7fcc2051ff104be968812ea35f0dcc965466b8aca19ec2eb866b0efd45960dc81b500ce0114979515f8a12140c0c0438986de0e2279dcf310efa3cea84fc18d03fe48ca695c56d02f634aa7a0c74f0599080e0c682028d5715b484f42838d560a0a76dcedb1daa0b7c7a04edb85ae0b6476d51538aca0b028a0c89d120a120235fc16d0d7d44d63cb85bb0fce1eea893c8d30e7942360c681ff1fc903fe44e900d01fd42262d684bd0bb9328604e88ac890346c4240491782063284102858f0b26125c2aa81f28d8f1fac36347cb8f961f1c494892d112620242c081e68f97161c2bf900703cd1216258910b118a422484641e383ca078c29c85850b0e121483687ca914f109425380ef0b6a03140df81df114e20d441c88971036245a891c3f3074d393e036807103521562719ce4f05d638ca88dc5af1201444e2d785da8cdb0444336510f97ae1b945ea510b913a4034402508d8bba0b042bb908ca08f12c47d388c5208d) (q (ReplayFast.packedGroup 6 0x4702375c4e30b5e25a407680ff0aca1bac49688cd0bb24bdc24f8c51129d1bae2ff899b235e43c451f45ff8aca2e1c88944e3a10e25bc0768c6b09c628d482b89da89c725bc2d984fd038a186407f8a3701da25a42e383910c261c3451e878f0dca4704493892b125a3f8445a88a311f6202485784251386289419585c109c64b342ff92d3143e3df41e484f9123e03544d744e398ae253425988051eea2652220d1af09c50e1e6cb82db1acd03fe076896901fe30f41c385650882259425486eb12e61fac684820312a91fae2d68c2d12cd1bae103832f18b111061c380ff01da25a422086eb0b5e159461e87eb1342288c8ff84a9102d1fae2d785650f1e2dbc4c584a927c226aa29dc78f06c626aa220d1af187a110429d835512fd14ee2d7856523fe489c80689bd118a4bd2220c207065631621c3c0ed01fe421c4b48203132a061c61e8a1f0ace081c2e38c2d144a14ec51a922720ae270a07fc0ed070e421c22080ff144a25344b4899501de1fac47e8a3c8fd70cc49f1444181fe03b44b484410dd61fac1af92cb27c21fae258856506621fac2d785d9118a3e9c4c793e324d226823f5ca2b0aca44cc4aa46eb81da0e1e3f780ed03fe0e1a220c0ed01fe251c220893703fe0dcc4a8911b12650e263f7838886e71fac1b94441926616bc19881dd21ce4f8c4a840ff983e10ec84380ed12d2009400f84f3128a07fc515811501fe255449b898b132a03143758d15132503fe00b80250876036c2128391171a129c07780ff1b7a38944628441018a2594476896e928b10ec84384f312d20e44012801f12da35140ee8115217225344a284a3206535164b6850b0876421c27980ed12d21fbc6a2916f12aa262c0629348a2df03b4877c7ef070d35161c8894d128a128c6a2496d8876421c279896d12d2009400f81dd022a42e45c6c933129a16bc2b284a3171942e625390b892db25a4843843b09e6345400b80250876036c51a896d0416128c8774d15a10e25a41c8856d0b7e14a40b28d15126e129c8b74d1581da174c0c691af1a2945be5158955132a03148c4508798fe03b281ac67b1d613e463f993da929f12c4257894e98e707f40c68c729cbb07f40c6908698ab19c462a4c7386f648da634c1fd246d11162578fbb1192223c46388970b56158c1e48425073211149bd489f9f223dfc2f48ebe901f063468a44e38f2e4ea215cc39926b903b64b480ed1286203c50582b9072239744f984a90aca227c46284e3120a43c450d489fa7ca1762271c3911cba27cc25493e6857325a40768943101e282c50984af0a02159404b84e30ada15cc50189f31f760f2446388c91fc2223c1fb884712c642bc15c89ba89c715942718989170e0b02271c1fd08a60c94271480f8b9a15c49c98989031a203c68a44ff8ae2082482c44e3a7ca47c2076c0ed09c613fc407c3310ba216ec3cb87e70a4e4ea227fc0ed12d2284c2598a0b12c613fc280c6710cf631544f944ff8aca16bc2ec88c911aa0034198861d26761dfc8f889bb0eb20c94116919c89c725a450984b314361e3c37287c5125a233427191531415138e4b48a1314361b943c787c51252223c49588a311f60e744f989270c32184c38681170b8e005c0128963038a138c4fb80db084a03142da8c731169138e1c88017072a00942dc84dd08da11ac36b80d8873b12cc2b3867b0792203a076c969206a286c4b180ed2236282a076c963038a1e3c8b789f30fda0f244b181171262171c1c8838d002e009427189f701b6109425380c50b6a227c3528165212220a444e92d7116e11fc37486e709fe140463480e901da0e6c1ce489f93ee16d421285c71406211c27e889f26b945be1c8839322dd40d619893e927d6282a271c391002e0e5401285b9206a3f0c271856900fa11ac36780d8a7d717443cb85bb21f24ea29f4c96909624f9e2b293e50bb2231480691ff21f226229f2c5af12c54f8e3cb85d10b824ea26a1c55d1a853a367398e8c9db723148424c6f9db631bc1718edaa7c30d841b189a09fa73f4c878438983fe0e22297c52f116928b640b8e549457071c0e2895494530d544dd49fb86de23d24edc355138526fe4a88a6b144526460e3925e910f1e74443496992d227ea443c5d3039e221a4b4c96906da28b41b58c7f13224724515496992d231fc515496993b626fc51689010b5e25a24dfd3e1137e276c8d792cb0f2e1fa44c8835f20d6071c92f8a28a7c3276c1aa8968a3cb06fc8f28e54a7bf16742cb8558a207158c8814c31953a2db40778c309893164c62453dd8b7e35922f5c5b90bd51bc62dd85ea88eb11d437851099fca15cc884539b88ba036a378c6990de14b662e38425116e4f2a407c80f21ad437e08d8d4c920f0f241cc84252736437c23f489b9136111a410c78f0f8e241c95b453b89420f2427e85b107322084459853b112e222c45192d8a7b71b9476353d98b8221c29ebc6e50ab549ae25786e524d536c60f985a31b614b4610292d0a7ab1fc41c553d38fce41728d9c3c909561b948d94df5822637d29e7c7ed20694f362d1846aa0eb1d8c19390749fd306340fe8fe8a797225422553c1831a04040f9532399964c8c49353bb98fe00320f1c6e5090203bc0f152d9a73601dc9c250c5a18a224c2c086a69c0f06fc96c909084774a6c11d46bfa0a61afa418c8311c0d) (ReplayFast.packedGroup 6 0x86c10e82ac98af315c46f4c5987ae06ba62bc1a11c91315631f863d1ac931462d788ec987b08042f74489a10606ca1f0c48907c107d60c6820103e930b6284908c983f025c1324be786ea04c25c6c40d23152dee2d5936694c72b0c1b38a9e8a0b141c2828a6280ff25ac015405b80b6047c03f4a998086141428480ab271929ae9a788c4949f3ec4612448f8b9e151c24785a6944b2ff425c8a8c91bf2a6463748079c660b8416f82e31c7119f640386ba84df1a6413746538d32028c137c03d207609ba2fdc6270ca617ec46f867c8a2b1e8c28a46c7944a1b1a4efc4b713bd1bce3d086f292d7022c4b54a37840e4e0a516c5ad1a8528ae09b92c28d5b317c07640bb81761ab2512ca4f01d9287e63180ec940b2f9c07649eb8b6234b24f2c58f2669277e2b08e2c81e3158407849db8ac2481a4ecc4a51a35275e2538d28931f16b45bd4971830e47b24b4c1d31a7d253e2d89136929b1584502409b81364a024a2c5bb265524f63e2906d090524ce12e81ab04bd24c62d78a2c91d3063497581f68d371a6c47486ba923f013c5b1846924ea1432434c5bd10d1242697289090e2a1c6475d49099d0a1c4474148c187c60f8240fc70b12111a4e385818d06f6044c48481fb0aa64582280c1810056063c48d40c38b66030c0b481da89ff08b4196825a88f70da498140ed88f603b449e879d128a13fc3f786930a0226ba349c93d128a03b423d84ff06da1a4c8e489b28d271fbc3ce85018d9a31248e144ff9416430c8e48a1a88f703b449e838da77616ec3ce932a81db24f423d836d071a03b44a289690112282c4b189d9128511ee23d8a3f071a207c51b447b8c32184c386838d01da25a423d8f91143511ee49e80ed08f30da47ae438d81da1864309838d0e1a11e44a281dd12d2009400f8c7f14361b940448115128603bc70b447998fe284a1c6c0ed1a3a24f20f1c5710de103b607681e3127a25144b486190c26284c505838d14361c3437284790bd211ec40289f288f70f8c255867b259a3df223cca1308f227cc966927088f3258c00b80251f8631744fb80db12860314706438d92c6247c0de8a130fce061c1c684ff12850e3635388a713ee3f0c9d389f281db078c4a280ed12d2171c1c68565103e284c25782c1118a231c46488cb11aa23ec4988963037e16bc0c391b70a0247c43bf8f1720ae280c27e875f0eb622cc1e7847b08f21c9445a8693202a230240fd1c91289078e4a281e32392081c0f18565128a24f41b6897322262314806898f12d1078e0f186190c2624f41b6870d1266207c63f8a3c926731fc51b481f927a25a4372894506d20d9c7b841e38fe224f41b6881f147a28dc1038969128a2534259836703c5207e49e836d128a25a42b28207129e0b04462900d113a263c4b88973103e24ca4c7c1bf239229944a8493d81da275c4c7893d128a27ac8e487f113c5275e49e87e9131d24f607689d5128a03b44b48c7f13c6275c49e895b13b303bc258818723ad275e10389db01da276461e89d693b3276c0768c7f13c615944a28969095207742e38391058232f475c8cbf1d5e231427389d9084a16b41cc89df12b606fc45b87890b7e4ea24edc0ed128a25a463f89e30aca256c0df9113118a40344ed8a1f13ca315c532893c93cb276c0768c7f13c627944b484af13ae4b3433d8f81040e13e250fc56512b6444c46289e5095e276417382071279276e07689e50c3225a43098c6b13d61c349ed4993914224a48d94945928a264c4dfc1ff137b0dbc7ae4993932625124cac18d18d1264e4bf898f81da27524c5c5bf110d25fe0e783751f9600324a2c0ed130a25144c4896f8fde25b61978fde928b25b44b48945132a266c25780ed130a25fc4b789a10dca15944aa85af0bb2232446588d511f61dfc8a2872492db25b44aa497f8cf631544c541ef865e07ba4b6c96d12d225144ca899b095e15942d785d9118a241444e897f13421fcc37284e30f92262c1af8c5523e20c941c1497f81da26144b7c36d131125b64b68207131125b64a2861901da26140128613003e0454107836d07021c347e68978928b31fc4c4491f8b9a0e5428285bb254523f625981e2890312cc24048cf8132107243bc5630742227476d48178b5a109497646eb91a2207409644e38dca46c2220c0d5263103fe104822a81db03b44b480ff09c611044b884af0dd623148a946eba01a24143f58973235e47fc4aa444181da31ac4b480ed01fe138c37585af0aca12bc2ec88c5120a1fac464888f136611049668a230cf6440c03b8355119e2732220c0ed12d20cc407f84e30dd616bc2b284af0bb2231448287eb088226cc0e285d50052201427b85c10dae3fac05e918902ca0d544e6832b19bd20162b983910726027420c444192d203b427186eb0b5e159425785d9118a24143f58207088215cc62b8099014a21dc19792052706114c0c180e5236e31ac4d04441900a25a419880ed01fe138c37585af0aca12bc2ec88c5120a1fac2ea84f10b82110440b8a2288831744220481789c625a42d7833101da03fc2b286eb095e1764464888f0cf6440c40285d509e21704966820707221864309870d04063b0475e8cb91d064ea438a87ab1d552016076820712d203fc27186eb0b5e159425785d9118a24143f58a6b259a40d41038117137e1fa475c47eb8f1e))) (q (ReplayFast.packedGroup 6 0x82c4198b4117d212f46358bed18fe40c45f4483398fe2524891820b0fde1bf457d85b510662d9425e85dd118a24141aa8b3106560e141af919b18d62da2419cc7f1292448c10586fd15f616d463589fb16de12f441949fb9c1e30d24a4c9491d1a46bc61b8c7f1866446c5f549499d1a1bf44fd8c7f235e080c5f48bed0416465c468881d11922354462890515f6031425d81ff0aca25248ac81651ab22df45d4832b036201dc096924f045a03946418cdc93f73a345818c7f223628c451a8355178207fc4fd4b03a35e07fc1aa8bc306562c0a746ce8d18fe4b0c5f58b6716de30ca961cc7f1d1a1bf457d85b525862d045f484bb20614b0e63f8e8d0dfa2bec2da92c316ca12ec63f8fd316c94b0e7078e8d98d61bf45f68c7f18d630d461b8afb097616d4419c8331d1945ee04c917aa57b1c7c758509f818a16d421282e727953a368ff8b6898f308b447f939494d308f45344b9d8b1e16843dd46fd98fe10ec22086fd17d20da486e8b9c8dfb31fc37e493d8dca24f237ec6fd087611045ce49fb865606344fd836f18f2072c0bc8e8d19b91bf663f86fc98071b941ce46fd8876110458386fd17c70cac1aa8bc08dfb10ec2208b070dfa2f8c61a90f1125a202461a860316062d925f1c1ff16ca383c37e8c3496070dbc1c14441888227745818ae8970f2e1c69a4b0398d62ba495e820317c62c2458590f11256228c19885f3257a082c263909f01ca044c581937718054af65558e0f16152f8e5748be3155648167078c6b161543be13b90b698f3496c08681f893bb27740069205088227748778afb182a31e42e086d706f64af2960c57f0f2645240c483d111654af63cb8a0313fe0d543df8bb70ede4c4c11687e3051e09dc83b52b5865a23cc8d38bf9221b1d643354c79940627fc0c685af18f2305c3c7835521e22edc49692e9119a2fe48cb820b01aa07f449d90fd013213840bc8173221a05228cbc5af232d481622089dd15f616bc4808881182d45ce1aa8bb6a1df11044ee85ff8bfe2d3a7eccb4f244e2eda63cc363182d277663589dc98431e5c7ec49dd95f6110463c89dd031a07fc88d8b9f186e16bc198832f240a308433583550eb22f0c116919d0f322e4a63cc44113ba2f8e0ff90ee93bb446c2ff8b6891eb049473d46fd8b821b5c8b946c786aa2f0a220c44115b62ba41b58aab23920db4585444195f611043638bd10dfa31ac5f646fd97d6159437e91c904162d042638d35213e2314072811318862f8a37ec20316822e3c36d86e518f22f8a363c44115f62f4495a8bed1fb20dc42d288f51682061c4ee86c70dfa127c8eb52b5a3922d048f18bd0a4df139c87651e393f6164c2d2924716f91106937844123c54a8e1a7829924f30cb41199278a5034ad40064f5581ae3d5293cc09304b5478e4bf8b4e888349bc57d818724f246dc07291e3181603bc1058441001949e68e48c16a4df49bc57d52778db63d4a93ac49d01d949be937836906da43745cf51e388621c2c8f19044a4e30da41979302a4df47241b5836921ba2c7a8a0c4af2281437636b8a89248a09cc69bd005051d033606690dc8dfb03944ee86c70dfa139c69b4d3388ba0a52614c2810561309e36b928298071b949824bdd847a34ca5add2771a812bee9388c2924de309c57d8b5b22362f725adcc0324e230a49378c2723920dac5ad4c8b99164c44072823d055549c66358c02a4a715fc929526f98fe300a929c57d23a548fe3f58425264548de2b88201031a06ca903c5b910e109a610e821f04d147b6352845d124947762c791dca36312d4978517786ea1c0493c516f8ada069453b51698e961dea891c32f22451526103832f0a91392e16b82e11c9538fe0768e3f0b9e040c9d451618a82150c33751458f3a0d4271fc3951c7d24e646982ac892b0e4c1ca849501d90b0e1618938a27b45dc5a1836316d544de7078ba2a2672dfc1aa8abea1730874469508d8ce2421e469873ca06f16fc3cc87670f7538fe1c9903701d9234e38080ed11a538f68438e3d1c7d421e8b48e3d85c20b5c71e506d8b421be4880503b8a064d5a81bc4db092d069e00a80270301065e0d3915f032d40d600d800f030140ce08681929d1b086484f811301da3a340864fdf8ada3e027d3cf7518893e8625b8399089125260de8587129223d27c8c36306ce2c9a7c0c5bf1efb44f411d8d6481b3008400980d89eeb00449624f038256047c70f4edb8e1a2422760c7070ef2411275ec5b926d93abe01092da9d3b4aec0c04e8d80a24c9a739c5a50b26494a738c349247e0d3a71cce3905d60b8c72f4e399d3a0b7c7324b938b822e4a719c565225d38b67468e73066a39c2712c207012206c2651c18f1945385e3ce90fa9b7b0b143ab4d6789c21b5c2394ce78dae17046734d5985da44ba6a2c62f1e05350e2de91949a7f0e5c7a74d2d919223544638fe10ac63e844d346eb8dd63eea4efc1b703620634107469ba73a277a01dc6310d3600ea694d2bd2582060268ec7130e363a12467c5530a86233a68dc49103f53456196932899bf318481b87fe807718c401d83a6997f32fc091812b1ab132fe6b781211c2132e67408d79024a374a0b8c5c108dd00be017817098df0b1c3ab443f82d610fa634c5bd10e1318e2dd8cc298bf1ef42e080da8ee71dcc6d647a18f3e1e845ca926e98bb) (q (ReplayFast.packedGroup 6 0x300a1a9c7a306a527ee19589fa82bf00cc0af47a58f4a36f27cbc62d1f2d2ba61c48ae890d315b44344889809e222258fc4a12709113e58f844ea17b424c87d43eb8aa20faa0f8c5cf03e1406624a901893cb166c4f250a5843a461a35fc5cd222e29cc35f4f15a3423c5408f90dea13f16dc2b48295051e02bc9b9507d8452107a7e1cf9d26e5358608d8d6088db3e742364b758eee2dd2424c37b0f4119f633e8848931716dc28185cd1f860eac02b84dd20de3e7490b46f78d961aae26f86f725650bd60fe818d1276246c2b6817d0d56122417a914e8def10d485583ab09be05d490b4379839e1e8c1bc90bd13161bda7e2c4251f8912260c681fd12761222601c60b0c3a300a808cdb50fc53ffe3f292968f431e8483e4ff99f620fa27edc9a305e2481a7ecc209263d3f263fc8b93043e44027e2c4a123213e8e841938e90d305ec43446c3869249041a7423b8b7a42dc361823a9d1b0d5453c4e579fda460a6c7c17502f6043269bc4a31a6e492a6acc1fd278134de38185dc9a2b05d46804c83892e03b263cc355178d241e2af84a1120d312e1398d05065a2f8261bc0ed24d930d6196809708a530ce3388ca080c3164c2d2806097832f041834c298d9a495a605c179046e0c12601c8d3072a44540764befa39a2f1a1e9c7fd202a06241e9889291bb1b9c37488dc97db383c5f74beb81aa3d3a5edc17917b52f8e0c7808703712f8604b8b1f18f12f6e11b830c978717046c74bc1a17e0c125d4c4cb22ad2e7e05e8b95845a46f25c5c5b9052611c423784dd20492df60898c4a96d3073c1ba8fc896cf044c8d24b5b952204348d24b3197c232745ed4b1f8436086412d4b0b8b92180c0c39006960f0f24250889d22a91b562af93868d871b543614a4f96063b049be8a4e96071da463b4adba6264b52555c0bd1e9d2a460bc8d148dc71b8c406c8bd101928d62dc84cb214928be7d89282903f0dec40f925b01da40ca40fc37b103e044c2ab81f894031e5c3f149fda24a1b0483b435386f2073c1a949d9894e427a230c45508c2169a4cfc70b01da2e524b7c59303e524e61aa8b329107040c7ed47cb987a164c0fa46fd848624e201fc03f08830e2460a43a98402313a19dcd0f271d0c46868826483cf1e8c1bb8fcb03a243ea01fc4410b7615c41c481e7182e280c4ff803f169e08047cd85ed17a243c41aa892912562edc44788a311f60cec1058311222e132c5fc8c0318150cee80f86fd15f500fe22085bb0712079c60b8a0113fa06fc9c9820b1c1e2f443e58afb0b6a12fc06291ad171e061c1b3890b112a23dc36e86e1069647942c1878b1a42111c35a833b0e2a00fc45e93431106159c1d447cb837e17247d18b8f030e0d9c41e86db0dca24bc605928f09961e1c072915717f20f1c2b387ca8bff491436b894888830e24609844103ce305c2b292ad118a2414278818d0bfe25bc4bf8bd092df304c2b292ad118a241421d84bb0b5e07148cd878d0f1e0d7c60587c502261b6c5ad48798b4635022ffcfe9132a49ec5e844f1871221e20f3c38909e215c411582010412082c5a787e70de216ec3cb8a0313fe061c4ec8bd11fb225bc0f38afb114e003460587bd0e161b048cf41e789ba32045fc81e7181513c61c48c13088215942d784f1031a31cc105800d252a2f440e2915902ca0d5495a8bb689e30e2460984410aca4ab446488d5169e06fc278820b041e456421b816518161c2c2ff8d5917a22edc9c0904489e32d3c60985ff17a20ddc0c391b701ca13c43858fcd001913c65a78c130bfe2f440c391b701ca0ddc2b292ad11922354462886b0876280c4ff84f1176e0c9c89782dd063e08f41558273001913c604b8ec106ee1e5c682832d22ca19c43bf875918ee13c43448b17172a30a2278c32d1a0a025c2788fff14fa052c125899f1c2d27661bb81bf1f8a1b6c3858c0b114e03bc3538afb10723f0c451848317f125be3b791348f1b1e3c2e4923e8dfb245c7fc8c0b13b22fe22f9c4a524910e261c4878d15560dac56d86fd15f625bc63f91af22462c1c58585f3041616b42b28e5692df0e243c68aab06d62b6c37e8afb161231fc8d78b07161616b42b284bb0f1e17cc4d5478d87121e341b68b0b18fe4724583478d8712481456d43898f1a25bc1c4478d8f1a0e241b586fd15f61e745178a9116ce2cc425d8a35041603148cb88c911aa2c7c8e181bd0aca35648c44a918dfa0e243c68a2f15f628d4105836d097a031484491d9118a232480688d50c062f0c2b28d58945f0dac1958a2f14620da45488b1f1f9609cc1168b0322560a32517cafb065628c410580c5097a47640b2836906da28bc5a0c3851607469c3d79282945f47245cf45f98bf20a3a3c6c38906d61bf457d878d18fe448c1b68b65041630d45178bc11467061c301836723ca20dc16d82e1202128be3c6832907111e361c4836b0dfa2bec63f836d16ca30d40c38367146a082c30191e5106e21bc3c693b917811e3657d836d186630d416a8603107a24bc41a8897097e03141b38a33145e0cc43e38b8f0f1a1e2c69086e10d6a2e2a51ad271071128c6195847a929334dc7e04833845a456c94f828e8d8f063c0dc4389871225248f1883287130e241958a31106646bc88d86c6946331fc5f1838990660e244a449fb82f23892419c9490dfa2bec2da8c7f2246) (ReplayFast.packedGroup 6 0x4d4400650d3937e16bc86989011839434e4df85af001a4d443ac866b12022ffa670c1fd19c1420e0c688f2a0d31de43bb8fb10f2e49545c987d321dd3d462d7833d1ce30d546eeca61177932a60e289bf09260f3449688cd1f4a32a484889dc879b07141e683e0892720a43ec8905118e0f8484492f4891307142d781db001a02f484892f513ba47ac7a743e1a1e22a3a0a4c18d03fa24ec333849303e6072c8418489257e40d41f081489b63040c6d84c6986de40ca45dc04719b9209e3888f249007360c74581251bb9200613c8e708dcf140c63446978dce45240c483d1112507ee2ea87c906be07ec030c061001918a63ac90688907130433d91f082af059c0ab43cda1224bd21e5c9f72122250a0b7d029233d01ee2d780c9073212d451683cb079a059c223875b0ebe3d4203cc8e51192235446387d9118a22742b285af00f6047c03c9307090616142be8697085a1ba40ed9231030a0c5c401880126ca1e14413862902de1d6c45d501184860a6c8084fdf8eb24ce253bc56d14ed2e3601292968d7b1f9435e49218abe434a0cbca05032d07268be8b8c82af07240ab44a18942248273ec2011cf92d3e1c48b4e9807415c7ef46ef88d21bba37bc6211805171e2e392c08477183c11d419790d21bda022c045032d34de2d68d36a4df300c937403b888600ea086c11301da043211bc237061a012c1465115831a23cc0b98179021a445299ac18d0a86154c548810d12d64e42998c55d09fa323418b9230a6570d9440f5329895e157433d83c907ee143c3355049a09213045e55049895e12ec5e7904917994c9e24f84a913f2437a991c99506be27bc5e58bff21be1e3c9914d458d22273c4e9870f087637d46a286e9179d0afe154873e82af0afc0ab5323893e26aa98fcfe9151d0cf62ae833c86a7087c10e835313a14c661cb935d17994c16121825ea3cf479c5dd47e186f61c2c08987e0a51b1d8c5744921873216c44904b0786ee4a32457cb071129226e4578585113521962af88649ac335846ab49218792248253bc19f14ed401e2e58187200e47fa8d1c1c715a943161e485670b96061c8624a45a44e2912862d0c5234549069208aeca5eb43c460452039f362f5284ac56721291dce2b885b702fa1dcc90152f1897e13145fa52ed864e2eca972c1bf167139f62b884529b9f0c9c55044818902180a6e6c78f07f535d62cf886c9ae739f46e781251ae923d66b988f51b9937ce0928df2a233082c3b18a70a017099412d840b0cc6402a819d25b206511362c18d2122321132621c4b31885362e0948d8a90cb16c443252db9ade39fc1f98e829a97048c0948d4a9b73049c6dc52d789762a12039c073123d4a3e38580ed043a4a3a96acb5317aa489c5dd52d3a2021d5c7d8520983224822641c393072a320a35ec6bd224927f636989fca58b14448579204a5870eac80552b58f2e4952959c3e309f5271638a902c80d301a44e252a38b264f32430c59110c147d62d081708bfb11642fe461d8c3a0e544cf91f4a53f18143ba5297802e1ab406d528f853e1e8293dc017004a281406d4c55835a066c2ac45bd8b7a315293bc5d3271149d68b181fa809b013402a847092df08044b7502da05a00f2929c3e309e947d61c992748d730f8c1e0415f8d2a1ae400340c78066031c0af51d5881640a2377c64523a9016e02d86ef23e9196e32d8065047d492e6028c1307322fea924c367183549069e88aeea3a32b541b18aee8fbb164c2c8837b23a21f724b7c18d12dd038e07185a6a373499c239846b0b3646e291fc4250dca172445a89270f89480e35285690b6e480a7bec56d1ef948760ae92bea40f07143c6520597660e645d8520197fa0e6460346ab90d21aaa8efcb8f23be4c4234dc69b1939478e05b903aa1f71874361509b86ce426a7e1c5031f85262e4c581752155243e05e8397121d17ce37285f29b87264c33d93308f1b12943c6493d9fda43ea47bc1251b850fee33d8567098a24f44c983c911ee223c08f83faa24f47dc89346d18dca1b441e492528da3172433d899307921b428efc23d24ed476e193923c9a37174c68d51d98ee216fc63d931d0fe52b6e760879d04e63ec456d518380c23f2a7a6c76923052f8604b84ff065a1fe45ed9351063605cc13a8be086af1ebc1ab93448f4f2c0c76085c11f663f0498987a726893a6e9138bf095b72b6c7e04be78a1e00fa4b0d2a317cd1e1e2e086cb1e9a1e1c4b08e9b0f7d47360628d20a37b1d645c9407f9ab2072c08081fd031a24ec61a83650a8201fa8d9c75926a146be0bc91dea1df43bc9a251a1a5d64e62863c0df0b7a431a8cfc50d0529464611689329b5306846d44d43817a19c46a19346a2831b948a04405880a1a328c3c0d527152bee2d985b515f5078e3f684d703c5460e16287f89eef1b047d88b17240123de33d88f69ecb3ddc7b28e08a2ef30948498fb0a2cb030420c515791e62d624b7c96f18793a8e7b68f630bd23a8a8aac569072203b450f93dd0f5e320247bc6e50e4e23dc44e8905236544ae8ed86a4a22b33dc9c850fba3560d3a474c1fd11d1205e25188169c0f129c70345fb8e2217ea876c04f2735275e0df89d693cb168c4f247df892a1f7a86fcc0321d930d60fe8c348f4f1e9c9b450bf8c0a48726dec11322ed359e06a8d6685cf129c1734c038726)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcf40848001001a1b3c19689bf01f616bc2ed88c5120a0f840a484c300021bdc00681c5045a0a5414780bd04ee46240b2830d268a090c340893282134cac0008df50211052688d8bfe821326fc2d780010dee10ec4ee833d01f604242ec88c5118e24143ec8fe107c20034367832d029205948798759091105262ec88c9111e0cc40d8807702920d7c4108bff1822435c3389264829340cc92d88ba8213338c69840fb800226fc07d810921fa05f40a481f789da437a084c565000226fc87481f70212086c10e89ef13ea27e484288c5113a3f141d080e51411042600090e901da03ec7ff80fb0002042487480ed11d20d7c2b28331137e16bc991932724d20d545de41f783fa00044df8097230e0032084d05701f7000407d84ed21fa0e7c07d8e5d064a06340fe8db1013243f42b9800109da24ec4df85af239e05e40848dff045218344fc89f520aa128c8f9841a821303ec87e8e5d06020004365902f1ab103ee4df810903ee03ec10f860d0432187c4db81a70eea39220fbcc73021226fc8b9800121d2159419889bf0b5e2654991932709f60d7c7dc92691779042600089bf03ee087c3068015043227fc4f783c30a7604244fa81651a4a28b229dc4e71ab2164c2d1916a83ef31cc07d856503fa000419889bf0b5e35642c985a30b4a38fc670816502f207dc1af904b26464c9c27d92690192305a27dcbf518023024254853a873f069c86f414986aa26da084c9ef019227d207dd26f000326fc00080fb06aa2eea07dc35501f5040e865912e81f716bc2b289bf020603ec0a481090bb2232446a88c70fb200040e2818d14e2003404e839f176645640b290731fce1d641928c46873f26dc2b981c521560eac6cc886902ca05d43ac81db0efe1b5c6a1414981f6040c0008565038a26fc0c685af007e05248cb83551bba231c464889711aa02741cf8bb3018a45640b28fe7064a1e0c349850f26662ed21cfc103000200fc4df80fb02920d548cb8565013a231c7f085af1bba1e5c0068573031a0e7c19281b702ca46f4879439f801a465c46488d50aca46f43c14149a3b629c2084c4c70b8e42ac43481750211043e1aa8a7081f7040c0008565137e06342d781fd1cba36c4192810f007e05242ec88c71192225c46a93670f0a1d643388d9906aa06340fe8db101da026449d8573136e2ed45d991a101f6451c1cb8d86829312ec25789f923263002087c001020643f40b2818d03fa36c42b289bf0b5e052425785d9190e2314482810e8293476c5da4103800215940e289bf0b5e040c66b85d91192052427d803f073e05942df928926b245641aa800d25da377436b8797221a1efa1cfc4fb007e040c0a4867b0b5e15944df8cd70bb2232446a818d0b7e4a24192839e89f7040c0a4867b0b5e15944df8cd70bb2232444788d5118e3f8444b87d9000207148578a71137226d4061904f09f64bb4062867780f6248227dc1490b5e00044df866b0eb200342858f510f2e2e4a1cfc56d036a06dc8718a76829326fc000839e820700042b289bf031a16bc0fe893b012e040c01f856d25d634342298325029217644649289073f0d545d84149893e0f949df84c1086227cc4f789f0820700044df85650b5e142c08185d9118a231c4828fe1215e043e8788c731779040e4df849f07ca4efc26081030862126444189f313de15040a440018aca07144df818d073e13ec0008a8d11ca231c3ec8fe1001a415c01f810f0ce70594479410f8b5e456442181db0a26301c3ac80bd1a7d000627d839f0ae60f8c2b281c5066226fc0c685d30b5e175482b803f0ce60594196809d11ca210c46288c7119600343ac875b0ebe227448287d91fc223ec11687f903b6144c15d80bd071e0e5c7a785c71a9219c43448683233a26941e68777223a10142ac8d95078e00048ac812518021ca439386df0075000649f8a85150e00041da86df0dc504264a084af0b8e0424543810f1f9d19ce841839e8213127c26384af0b8e2014543802b02123f3a2e3c4c725ad13ee1cf857318690e7e2b281c5137e16bc1cf816502fa00fc2e38cd70bb2231c3ec8fe121e6144c3ac83970ce6032427d8c0703b62aac00644fb873e05f401f8165137e171c66b85af0aca176446387d91fc243cc3ac8513072e19cc19683310baa19ec33b87970f2208b45c9919d09f61824308868d23f23ac23c8c9bf001919de01f85af0aca26fc66b85d9118e3f8487987590fb22314482848907c119ce0e285af150642440ed800d15562fd22e3cc73065a025c1cf817d007e05944df85af0baa1fcc6ac85c70b4a312400692550d823a5c83145c78fe63564809875901e10e7e2b281c5066226fc2e985af0baa17148698ce119ae176446288c711921f647f088d5065a415c3cb803f09fa19cc5468a0d14222ff4061800d045a4d44182875921e6269c0b3839724020e7c2e08ce7017a33744d281cb0efe34b443885a70cea1bac607842301d222d43c885c68ce7415c01f84fd21a61e5c19685af0aca26fc6708cd70bb2232446a88c71fc2225c46281c50662174c2ea85c521de1d6487989a702d24524006822d060a33744d280210026072c33988b70846169c3d885c109f6036c0ec8e088ce70e3c3c887930efe19cc33d867713da22f44d4883f0876031469087fb09f6036c6ef51498b5e19ac54150ef937e) (ReplayFast.packedGroup 6 0x26fc5de856511ca232446a8cd100fd000600089bf03ee01ec87c8bd681f7415c02fc1f721f2017c03d89bf182e0bf45de405f83ee43e44df800100f603ec5eb8c17032e00044df807b17ae444425889bf000201ec0fb8bd71432285447288d1103a231c44b88c5113a06243ac875b0ebe496460480c526ba34dc9b08fc5025a2e441d286910cae203402f418989fa26fc03d8a19142a239446488d5118e3f84462889d0aca063442187830efe269c0b2816902ce18ac4798bff246219d40c48313057103ee0fb89bf000201ec87c80fa85734c1c2c1842b085a22fa0fbc9bf01b24a0406c869303ee15b400089bf17aa03646398a7b232e232446a88c7112e15945e79057174e0ae45e58cd11b324c649ee42b9864e4a220fbc0d90d2607da0fdc7fd0fed07de00089bf17aa03646398a7b232e231c7f08bd1215e2e9c4ea835303ee0dec88a41f7800226fc5e78bd501b231cc53d9197118e3f845e890af174e232c47d88c9111e2354462889d098e15944ea83530ba616bc2ea8bcb09f219ec222839d07922f3436d83f70b820dec1cb8a0126621de43bb90692652394c7d991b881b301ec00089bf0ba617545eb87f3039e1e740fb81fb182e40ec21180d918124dbc00641fb937e01ec0008bd716ce26fc03d8c1d03ee285c0008bd70baa465c4638fe1215e2ef468288c911aa231426381170fe6286c0c681fb0ae62d6a0fdcc11183a17545ff84f926620dd47b341f7937e01ec00080fa832f2d9c60840df8dce0f7487540d98b7e26fc2d785d5211212f406288c7112e4f1c225407b937e25fc03d407f8b7e4c74006407b800226fc2d789d10aca01fc95b88c71192235403d80d917a2415c5d380df032e2f3425e81fa81bf01ec4df800101b22f442df80570b5e01fc95b88c911aa231c2b2818d17aa131c15c903901be2f3406281f70eb21dfc9b38671064a3eaa15ccbd5256e23144ea89d1179e42748a0835f01ca33dc48840d980f600044df80d9179e3f1c00089bf01b22f3c2d7807f256e231c7f090af174e01ec3e1818d0baa1fcc06f8bcd0ce6494206fd14d00f5036600089bf0b5e01fc95b88c71fc242bc5d384fd00f6232446a8897118a15944e889d513a6273c2e284b101b22f5415c87590ebe1d6c06f8bcd26ba0e9428791590b0e070c0e0855b05a71ba434b42b98aca1dfc64293670a2219c40b2832502930e5c70240df8d96137c2e08c890f7e0eb43cd87990cfe234c39f40d993a2275484e835f222901ee00089bf0b5e01fc95b88c911aa231c08b856513a227545e584c300f6415c5d380d917aa037c0a48bcd03f7031466881f78ada41cc9ee8165072e31b20a4c56d0b7e140c0c685d310d210c497e86cb099a1be4237906d238a431c06781cb00564aac04583dd261a01d206fc001137e16bc03f92b71192235403d9057174e03645ea8bcb0ada130c4638897022e15942ea8bcf01be2f34279935d018a109443b839708961b6c9ee86b121a21cfa06fc001137e16bc03f92b71192235403d89d10f8616fc82b8ba701b22f545e58bcf0ada130c46289050aca27544e989cf031a1b2c06f8d8f064e44bc3c287590ec21d7433893dd03f60e5c36d88dd1a8a027c39f886300ee117415b8f1503423c2206fc56d1b5e14a43ac8397067a4d9a06ccbcb064e120a03dc07f000226fc5e584c30b5e4adc46588fb1192223c4638fe1112e2314482889d022e274c4e78bd1215e2e9c0a480d91bea2f340628a2d01920e643ac816502d20cb49a8807b061a037c99f90cf1be103664df800117a22f2c2d7807f256e231c44b8bcf01b20ae45e640d9800226fc2d7807f256e231c7f08bd1215e2e9c4ea8bcb179e0cb44e888c5113a241446588fb0292045c4e989cf031a170436581f721e61d643df902f01b21e240bc8173259e1f1a0fbc5af256e23142b284fd2462061426188c911aa241408b85c502ca05a406c87590efe4d9c33a8679062e1f1c3e4937f0f1603a434b40d98b821efc184830d234e16843cc902505a6036423841498986045c3e185d517aa1fcc33584e30eb22f3c3dc8b9d02261ac4675800d0db61b5c6a0407f800226fc2b289d10f8627540c685af14f601fc0fe88e906be05246d881f7179e2f548879049242905264ea818d03fa274449d891b064a15b42df8bcb09062f548748bcf25ee12a493788c5118e4d9c5e6916f113a225c3ac8b1f072e4f72084c3dd12d501fe03f81091fd226fc1058a712232212a084c001137e2f448ed8ba680ff01fc5b3807f01da1e7468281cf031a46941ba896080ff00044df8a7b13aa01fa07dd31f17ad000608480fb0aca00044df800d0b7e4c2c2d78e70821303ec084817d210503ee07d8001137e43e40a440fb80020f3487c810901f606343398ca8879b26fc2d788e5118e1f640068fe10aca042400081c5031a10ec4ee83cd017a19cc0ed43cd89be1b345cb91f5072e472c5c9439f82ce4dc20a4c5af06aa2edc2ae8ddc821300044df800d029204242df930a821326fc2d78565021239c219ec32511d6027a0a4c9bf0212000487c8f50821303ec4df85af0212087c10c894113de158c62888c71fc20cb46578bc102fa27fa084d057021243e40004109821226fc19e80fb0b5e05242ed8493118a24141e692f5073e446c60b439f82ca26fc00691b3145904260008881137e)) (q (ReplayFast.packedGroup 6 0x45645ae8b93164505a603d838900f2210c2d7855d0bb6231c7f085130c6a1d6400081170312232c47d88c911aa1e7419882d5098e1d6c169832b02d2470c0e0cbdb22162e520b4c4c70b5e231c7f0855d0a260e3c44b87d9119213f400085c50b1625d458d81db074a05a40e181c106b21acc1e9887a85a71e741b482c304d20db42e08b930f7e2c944bc86b1065a08cc70b81090482022c58e82630dca3d6a0b4c5af115501e62d780010712157403d81890bb6232446a879d02ca0b4c1b482c302d2266c5ae832b018a01e2184c32b046505a60c4836905a60e240b4816506562d04195879d06d20b0c13483890aba16bc03d85db1192223c46a88c7112e00042c58b1b12f225d44bb8309163208cc6518e1685a706241b482d315121b5c39a42d3831200041878b2280f301e465182d280f306241b685af00020e242ae807b0bb60cac5b689991336265c3ce8369058609a446488d505aa2d5c11980791c2e04245b0430f8f3a0da41618269071205942ae85af0bb6232446a88c5120a22741b6800106562c944bc82331c2e328c0848b1909c62c72169c2332179062616a807b071215742d785db118a231c3ec8fe105a606fc0618189108603dc28991590eb202f41cb8635062e0d6443d8885074e0f8c8d68c6b17023d3c59841fb852a0a4411c830e831331ac1a9838902ce01ec2ae85af0bb6231c3ec82d3037e030c16a818913d2279c0c3917501d703ac07381fa83130624169435385a60c5e2d783890aba40fa169c5af0712157403d85db00020b4c18b837924a2210c3ac87b90dae2cf4635835286f30c5c16983890aba16bc03d85db119223544638897118a2414195811700020de45a284c718d62d1c1c2835f0f8e1e24119925510662cf435891cc86f30e242ae80010b5e0e8c63583788747059416983890aba16bc2ed88c5120a0cac0008c6b21e2469c116875919ba19ac0c59156862f0b4c2d783890aba0cac03d85db118e3f8403f8897118a241416a80010fd20c5c42185130eb20e3c1cb863506a62d144c08b47098e1d6c1d18b3d018a45642c2858706b2112c3e2887b0d6646ea1d1c7e9168e26141958bdb0bb6231448283a317263d3c0b98789019e00ac3e291c10db619b459f43538b5e231c7f0855d0a2618d41cb838f0eb21f64462890509fa00042e281c503b6456405e80bf1e9e2d745af898d0eb61e3c3f588b7085e1f1218bc2d30b5e0e242ae832b00f6176c4638fe100fe232446a81170002059418b8b4506a60e8e4c2832b0b821b5c7aa91a722b61d643d483eb0cd623cc59d43178fd216bc1c4855d00020c5c1bcca6116d90c5e0b282d3071215742d7807b0bb6232446a832b022e000418b8353a34e08cc3d78832862f1fa42ae832b0bb6231c7f0807f0b821b5c7aa83171342469c8ad87590f520fac3359156862f157453043098cf619da169cc6b0712000458a855d0b5e176c4628905000243c459242b9964e298459b427fa35a2f220f0c2dd12e104be04a90188183447c5bb409f821242f203cc55d0b5e176c462889d00f20394074809f0b0a31c436d82b1056609fc949409f89fa15742d785db118a48c40c284b11192223c46a88c70fb2171406181db02ca0304881809f0cf2143c3c18317135648543c582d2818313f42ae88c52462061448288c90b8a01dc69680c10ebe1d6c4b582d3217a1e243e24079896216bc9bf812f00f21baa03dc38905fa0e2403d81e105720db418491c914f10c4e2e091b48613000417e8a50857349c403d41e180f60ca40f0807b07120ae4184836d06250cf6305861c86270da42d7855d06563e944638fe100fe232446a88c51a0a13f42e28951030e22cc8ba8233078e03944b58e168623063c67b8a7c861301ec0f082b900020db452f42b983c20e242ae80010b5e1f0c15c80cd14b90ae60f0807b0712157464c855d000216bc49b8935065634142ed88c911aa0da41198e170482022c55b82b904c608d41ec83df0d1908ce1198093062246ba15cc10912d6295c072926a8213044408441e1946201ea0c4c1e1071103ee1ca8cd301d9033688f8a9c80ff087c10c8bc080f701ec610807f00f6033489191c915010336000912314a501fe03d838901f601fc06692cb06be071492f407f81f601fc03d40fb857201ec000912301f631ac52f40fb865616bc847835f104103368918b6f1d1901fe89180fa80f731ac03d407d840e0e2a03dc38900fe01ec03e81e105fa2eba03ec07b037e01fc1c4807d15020cac981835f24bd01f61c481e100f701fc1c48001168e294c03d91db164d01ee000898513062d141c4855d0b5e0cac10389fb00fa419c7d78173005601ec34288c5167e241437292f90f9101f64fd8207065626144c18b451676175c46288c7119222744828fe1111e138c34d8b3f167a17042678431244a01f406681730a9101fe1c481891712000403f91db166d01fe000807f23b62cd203fc001061201fc2ae80010b5e081c8bd91db165e3e44257926886131e3c00085af06120d8c9744309a3b62caa0c4c3891712062215ccb890711062600085af0312297c5b689a1164a02945ac81f78cd61d645f0419787461d7c4d34189871215742d78a6081f7000403fc35514a101ee2ec85d7095e2cec3428b3e80bf12ec93440018002017c0fb8379000203ec02f81f700f6) (q (ReplayFast.packedGroup 6 0x2a8203cc00307021fa43f78c7f00f217fc020905701ce47242148bf280f301e400183810fd21fbc63f84c7019a01048cb88c51192403443588d50259039e82b879d212609cc87d90570b7e039a096c5af030e40c48ff91d701ca04b482b8baf0aca0f343ac82dd064e41cc3c2831f0ce208f46d4412da0ae1e7413992450d864c8415886110c2e1d4c0b790730e1a065481c40cd80f2000c1c087e90fde31fc197830900f6424c139924505760332075c579213503360c381bd098e15948a991c9118a23244b9900d10d6235435381df160a039408482ab05e208f4119831f064e2b4a03cc0030fd21fbc0ff8c7f08ca16bc03c80cc81cf1e7403d8273248a1adc36193210ea605bc3a3805705e101e600181ff0fd20e043f791c918fe119402090570b7e29e41e98951064e0e8c89c879d00f609cc54981d10d86015c24980ea800726f407387c3025a01e41978c7f155a11e489e8b43038a1e3c49c90f10006415c4938b6510ea3f842b085b3249e08b45e082bb134a0cfc13382b5051e1eac3d986d71f3a10ba073c12d00f2039c4a58b6a861f15948f8857921e904b60968079065e42046358c6507060dbc1878b6d155e0e2e88d8b44861f0e0c1af838b098e159428980410b5e4854187832720ae0ae2289c565098e2a8c8789269125216b42d588d515520e2482b8dcf25121e0c9528aa687172ac45a3804106aa415c59b434b85ba3bea187c51323e104b603c832f025a0e0c1c5836f0fe2296a096c079065e31941c1836f1482294c020835520ae2942073c7e9249d01e64a58c6b065e4204632838306be01e40c385ff1caa403446288e501872fb461c4079865e31942f98c6b21020c241978c6507060d7c18781bf0b96061c8968835106e3f840328b8f1c1e23f41a586db13c627845f285790afe1e2403c8327175608b41b2905702120e242b0889317820f1c4d28cdb0056062c0b084a9253202fe9ec87590b1501e67078b8f037e44b441b886f11aa061c73d831d0e320aec3c0907f074901960df912d1072206c41b886f106a3f843ec81870b9628ec51c8bf11d3631e49a584fd0ac216cc03c80c3112608b45e082bb064608f4032865b09fe213403b809d11b6308c05f80e7098a04b2187c4c70aca061c498430983ba0b4c18783088bf342ec2fc45ff9622472458645f398d60cbc632838b0fe2217c0ee84650746171e0df8e0f225a4e9454d40cd8aca03322c5cbdf17b24d6c5f4458781de17ca2c2c36904e6491415d8c8a8a774d6c7ef80c88a6f38846b0811f024a36fa289c7191cf5143e46f8d5f100d13ee7258f431ca113ce04790b4869b05a47f682f100560d34164893c89c7022c36344cf96d630ac4ec8c2e8913122452044a9861a057418344938c2e184408482410e1a3d4a244d1c9149911163d182f1069d10be7ca924d036110b62a08555037110ae4cf87e2885347249138bc8884f120c59d43e19df23d1a1e9ca79244e297a1e6cbaf17e209fe2b2827f225d0e9e3c781c521350e969d987810f0a15940f08baa874729fc54091c914a50de6569922715610d4e2639366862f2914187c565170e472458843099c1e2c3a169cae115ba472455142c38046005410c821d1f6a036c367828e82df1e745c985bf102a41cc7e086ef00a605ba13fd0c11229070e78d8da7024a37f20cbc45b1a65062607790c482d3074c010880082cf1d4c8a84157804a0064008802101d7424c54b40c18ed631da03dc79d2385010602087ef12da0e242ae85af0bb60304635807b118e3f84462900d215e46b48ff8bae818301043f7896d18d601ec1c4855d0b5e176c4638fe1000242bc15c407b871215742d785db118a403402087ef18d60ca4060835f0a6e1b142d785db11922354000807b133a2684592922d0d9a1d643b4912680f716bc2ed88c911aa231448287c900f61b6c91686cd0eb247dc39e40c18656423a03dc00121e22c52020cc6b00820e242ae85af0bb623144638fe1215e055c13f807b071215742d785db118e1f640ab81bf01863f848578c6b008203040b483310312271c4e58bbf030e45648ba816701d506261c4855d0b5e176c856815681830e242ae85af0bb6231c0ab8fe1215e31ac0208169018206161b490dc82d3055c1c4855d0b5e01ec2ed88c71fc242bc4628c6b008246b45c38bae82af0e242ae85af00f6176c4638fe1215e232444b87d9118a010427e80010b8a2cd44be897b098e05a4198879d06d2055c59680c5032e2c4c13991c3248a4a140de82bb1292030c0ed86b102ce0d644c7844b1a4221ec2878429084e1d241e9415782d20da42e0815700820e242ae85af0bb6231c7f090af00022c4a0b4c041071215742d785db118e3f84857800118d60ae20abc2730bfd01e60c28156808306241b6807b022e0e242ae80010b5e176c46488d500f2010488f8187147e45d40b48c3080830e242ae807b0b5e176c03c8001022e06241b688cb11f6232446a879d09fa1714263836904d2010488f818722ea224c07283c70386498413991c324c6085c162894905620aac2cf86b10db619a467587250ef63ec43388c551876288a0e1c36d136629bc0b4c79d06d20b0c13483090212385a03cc07b000205a42d783890aba06241b685db16da2314482879d00f2210c3ac81c30b0e1f1c0de835f069e09cc59141c38002) (ReplayFast.packedGroup 6 0xb0e1c4800c80bf017c052427998ae3a4a134c5bf261d08365d88bbb177a1b445da41ef8b7e1fcc86a81ee83ef08748d541ef8b7e1ebc36b83c11029039e0738f211e561c4c79640e781ce1c7438b8f3281cf209c79140a598a61c6c3908f8a80bf1c643918f828007000c8918003014a017c4fd8207065e08b42a48097255e23fc60f8173259a0cea03ec92712523f84447869a80bf09a403e8003014a000c19782070ada2f8c2df80e700be07bc16b831702f605d410683551382270c0fb420d800607bc02f89e313c207de68782c280fb017c001832f00fa1fa40f780e704d22fbc103838923b607dc4de8b3283ef476c93e40e783de017c1348add161a039c001832f040e01f482b80a507061fa41c48af506be2c3c8cd892712523f84447869b27922bf20f7c003065e08349ea40e780be000c1978c7f040e01f40528b0d159e0e0c3f48af506be2c3c2b3867b04d22b743c7832721e9017e0018207137a07bc82b83890b560104001832f040e0e0c1af89fb014a159413480e703ee0b4c13c8aa300be2aa2169cadf15fe34f457b41f781aa170436b8feb03ed09e62d5856504f2231446388c9120a3f844478f0715ae1a6c56c42798bae4ab457841f7a0ae03542e086d71f6a0a54148902504ea2fac2388fa305f20c0c2d18d0081cf07bc82b85d5071216ac0208003065e01f43f480a504d2039c58881f715f107be13c85bf0aca09a40f78003065e081c03e80a50ada0e0c3f4835f05a600042d782d7062e05ec0ba830919322c9c59a805f16590c26001832f00fa1fa410381ef139a272418482c3a4da0b0a169cac515a62b44564878f09820b4c36885ad159a4d8c5654279808209a40f78003065e081c03e80a507061fa4562838915a62b241af878f0b560b4a0f7c1ef008216fc001832f014a0b5c18b817502f605942b2827901ee02f495782b9146d09e60f78003014a09a42d7800106aa0c9c2138b4483a7074c13c9144862f15b4001832f1c4a4eb216bc003040e16fc06a86d710d23fac7da8549012e0b5a184c165000202f406583090aca03da184c99d134214020f7c003040e26f40f742d782ea4e3a0f7c0030a92059419780a5255e025c134820705ae41d41c4856d02ea05ec5f181ef0676060c439895a85af000c197807d014a1fa45888ab115f2061c2b283270906413c2ba85ad12162c04918936316090b4e9748ad0858728dc00142b9820a30da134d271000509167a0903d059908de72182df05c20b5c7184185830a030c05f41858b821b5c7d480be82af323c2b493ce825b16fc98440e792e6010451e40cd8b3a165c90991008187008c00a80db1f6902fe880928680f716cc857816b1fb901e694d92730529019681e919c8007000c1978c7f03fe01e4066806518d62dac03d896d168644f449c90f10f1e415c493892916ca1f6443a8fe111aa15842d981c5045a08cc5e082bb067e099c15a828f017a1b5c0ed80db02ca008466e407b98fe01e4032800303fe31ac5b580cd065e01ec5a1913d12720714878878f20ae249c5b287d910ea3f842d98561045a2f0415d833f04ce17e415a407b80ca31fc03c8003070207fc066832f0f3a01ec139924501ce06140ab859312922d943d791db16662f6c06d82b480cb033403c8237037e000c0ff8c6b18fe25b489e912d106e21bc0c3832f048a019482b9037025a0b3491383271d3613ec19083a5033e2f72032c1bf225a20dc46a88351fc225b46358c7f065e0e242d991db0ac204b403f806501861b34362922d0eb21da4846877e80cb06fc89688351fc231ac63f832f00ca23f470780bf17c909162e38a7e846f000c1c087ef18d603340df807903fe31fc19782b9046e44f4061912d00ca23f441a8e0f171e2f947f080bf20ae04b41938f010e320e9205fc1bf21361e242bf8579171e1b6c63f8e0f13c627849d98c6b065e0e248ed8561025a2c2c1e38cdb045a08cc0848bc1005626940c5817302c212a447980be846f31ac63f832f00f609cc922826901ce06142c981d1057625241c486b10da61b043d791db23be09cc51e8bc7099e08dc1628e170216188c12282aa8573061c54d8b791c1e0d9c5c78a7f0db649145348f52825b2eac1d38bc6819b01e400181ff18fe292c5568c6b161e2dc470791ad11aa2b7444a807b12da0da4139924501ce16142c987ef12920e240c28b0d0d62253457e84bf1a422e7c5674079857201e40668041206e415c2df85af065e0e141af896d18d6000c0ff812d0d9a0b0c92387b90f121d643b688d30e82127c2ee88c51192241446a87c71c662cda15cc079019a0cbc1c281c186be06fc0b7cb8311c9033603c832f070a0d7c4b68c6b000607fc63f848905a603344a98955156215945308513233616b42d58aaf125a2aa41c486cd119a1aac8308aa6819b000c0ff807912da31fc63582d3065e0e141af856513220e2482b9037062e1b3416187b90eb21db4469873d0ce23b3c1bc4079800607fc3f787e9070201e4066804101ce04b6096838b16d904b62d7812d232e232446a88c7098e415c2df85af0aca0ae4193912f22721d64839881502ca0e5c1aa91e11676366459e412d94be240452940cd80f2000c1c087e90fde07fc1978489155e2ac42b28d35118a232448288d521e22a8c03d8273248a039c2c98389030a25244a687af0382)))) (q (q (ReplayFast.packedGroup 6 0x1ee40d3c6cd0019009e11380270aca26dc10c821f12be239446488d519a209e20c2d2190019030e9bc800c804f0a3c06187e7044e26dc0138219043e315c2dd818500190386739800c804f4aec10c8027002a087c0c082171c91030e10682270c3e087410c860d043e26dc503827f018639243d782070eea0a0c00a802323da0382061c2830432087413f82270c36009c00a860d03423a740d382ef0fda118c36c81ef0185083614782830432087413f85cd043e16ec10688df0f5e1eb414981a70ad2488c0c290c68527086410f8236851f089c50340e1924a03840a180c2830b005c10c821d04fe187c30a860d0f5e488c0c242839f6a003213fc28f0019085e30f860d0ee9083611389b6840f187c30692bb0ee9080e7738eeb0f5e3bb2076cbbb01da31fc5e240fb95120032079cbbb01da1fc45e240ed977603b459a91c918d62f22076c00115a103762c8926681a7005c10e9130810b20948cc87550f7d00a61038bb8803f007c012c2271771007e2dd8c7f0ae2082411593a30bda435424f84d90419005e113801f0b7e0e4400b89631312221c00089d514161a940be8a28802f077400b80ed072200944b18a13005203ec04489f305262f0c4fb85b5096e005c50980fb13e619ec00f80ed1fb2415c5058f1723e100a600b8a13072a007c07685cf0f2e40ec0de85bf0722250c82b88150eb23c5c014822b141616bc1a9402592c6286c0ee81bf004a250c01480852392282a042c0171426007c07686130c1645545c68c6313ee1a344f980c50cf63752014c0171426007c2df80ed0722083c40a86a522aa067c3ac8165265a0f2c4f992ef1059009600b8a13003e16fc1c880fb0d5a27cc50588150b5e443200bc39301da03cc0068017004a281406d801f000630a4014877104fe258a014c01f0b7e0e4440a401f803e085c06982271185007e0768391002e00a401286130c16007c10182830996134434680dd010a259c4b292e307320b4a06ec2d701da0a0c26582030d5a250c06e894685af080c01f80ed0506132c5c684d107220b5c5138a13144203141cc87f11c010b5e076828309a2132c10182d713e6287406ec7f101b90b5e3058613040603b414184d10d1a132c1c8867b05a6089c42342d39d5217a47bc428384061ab41c886130c1631fc402894314261a344f9867b098a3dcc423800d0dae287a101c0ed09ae080a10bc217044f000c006421781a603b42e78217141615c440742178002258a069c0d318d6258a069cc6b01da005c1c98a0301a627dc2e08227143e085c2658ff50fce1b5c141918e844f1584310822681a7280c2b0862101a61f9c113ca0b000226240c3917501ca0cf2069ca0301a6284c2d9856101da089c1618a0b097600042ec8989118a403416991ff13a90b4e58380ec858716ec99b422794260e44309860b0d1a43644f940d381da0e441ca83930fca2814069822713ee49ec4a1918113e50a0e14985f081bb03b42dd843b002e1864012860b000648ec36c80dd0f7a309414182328527050c09a8c8285230fbc6d0427f93760d544ea42338522003210bc0ed07220e549af42038e0212520ffc2930019027e2b2926881071c245d440419db20bac7a5400d801a31ac041800d040601049dd809f16e62e8c8ed82c30b7e3df41b3832712e20b6419781fe8407010404f800d27762dcc590836b2265010604f8083001a000402085af04062c4c19385bf06aa2c543ce827f0eb21eec3df87ef1646120c58c856b076236647c08dad0c2e1a8c69786c306fe237a101c0830aca444c46488d5118a21ac0068041013e061c8e48c6b16ee0c9c719878505ba300c338831f047a0cbc12e41ff9db2397c1c08edc81f34c4411e825a813f4eec04f8083001a03e40ff89af135a0d94634409fa776027c041800d01f22c8489b8c6b001903e682b8040813f4eec041800d20ae01045bf836d17461e7404f83291741027e006804106d62c841b38d05135e0b0c2b0832b06d228c45368b7111fa23545cc8233013d020e1698203153e0be4561800d030e159407c832f01062acc439847b1569020e07c8097001a15245618a9f05ae25644ab821713f6020c0b982c30b560c0c1b48ab4860747a468442f9801a0dc400682d71eb9080e006820301f10b5e006820701f10b4e9dd8abe839f16b495b40f9a7762afc0e78a9f23922b0c07c8c6b041d073e16980f9839e0be456182d701f21f8454f40f985f22b0c0e782d701f22c1c55a40f9839e290c9dd8abf197a0be4561856505ae2e1c8ff9007158240341e388c501f234e455d42f9a7762afc17c91c9153d0be60e793bb157e159416b8a430226335455a90f106c624b44668d391d4a418455d92c91571073e9dd8abf0aca0b5c52182f9157612f495888c5120a00341818ac321e2472455a8a9f039e483a181c7e900190be617c8ab927762afc00682d70fd22b0c8e4914d153d0be69dd8abf001a290c26187e90fde2b0c56091c90cf62a7c1b58ab506c60c3c193836f042e2aca16bd3bb157a290c55f800d05ae2a7c8238c6b14c50b5e00682d718d62b0a16bca43157a2afc25882d7158200340ff895912ae31a417c836b15690be637284b10f1e0d8c40b909d157623147dd886905850b5e55f82d7156a0be456190f1125a23348a942f9801a07fc1b942d786d60032169c1ff0019) (q (ReplayFast.packedGroup 6 0x17244498b7083f70e940fd47f9a42618023fbc22d04fd1ca606b8728806f00dc6c58d508dfb184430286fc8fe3159c41747ef84e609fa3b0c07500551d7e1698cf300551c5e03380d282471c5c0918db702523842091c12310b1048665f8e811c2a047c6bc411d824200dc3b0811d1ab51ca6117829480170484005811d0ebe356a090c1210e511fa63b591788fc30e9416986870e7d1e9e0a484728f4302ac037802a8f270bc41a847918d0240023b0c75f1e0600da3afcf031a951d765458001148d14c680688c51072228c842853126c11c6e3ae871b0e423e4a3aecf870e2a3e223a4c199035205b239ac3210fc518a60d2825e823b048c08e8d4e8243048431447299c3e04ac6dc472793ba304a22fc45f1fa11c8e29f855103651c7632e8663055917ce2e883c10e1617ca38bce811ba6046c70a46f78dee2a2c25f85d88def12f425d8a8c8ddf0ca482246eb8e1e1baa257c4af181a12cc54544af898e12bc54346eb98ce12bc60046e982ea00aa373c09706e51b8e0008ac6806700cc1ad46299e06387c08c8de881cf3cd4793871d1e5d02961c981f280bf039c02f871f0149036606c93c48c170a7c24143ef9076269a097c32b05ae1efa001c2270c522eec5768dab15da3074371879d0c522eec5768c1d141e1764001812f064e182c0df8b71235a25c446a882905b60b7489790910ace301c1f78bfc8c532bb460e86290dc703642b28c9916a518a682b812e83a71e74314400d83a60032134c269001901e603c800c825b04b400641f783ee00321a6c34d001915262a4800c8dbf3d540064197832e00320b4c1690019144e289800c8db3456c0064495892a003236bd2b5001911e623c800c88cb1194006435786ae0032369d19100191b3e8c1800c889f113c00646cda63a0032365cc2900191b26605800c8d8f3d3400646c1a6a20032222c44500191af68ec800c8d6f2e540064427884e0032356d09f00190fb61f6800c856b0ad400646ab971600321e6c3cd00191a8e5b4800c87970f2c00643c18782003234fc9490019079e0f3800c87630ec40064697a4aa0032346cd6700191a1692b800c89ff13fc006467fa1c2003233ccf4f001919de9b7800c8ceb3d4c0064673a48a0032336d37d0019196e941800c8caf2514006462ba61600321b5c36b0019088e111800c8c471adc0064621a442003230fcfcb001918767e6800c85af0b5c00646198d820032145c28b001908be117800c850b0a1400642898512003206bc0d700190a1e143800c84ef09dc006427b84f6003213ac275001909f613e800c819f033c006422d845a003214ac295001917fe369800c846308c400645118d92003211cc23900190a36146800c8197032c00640d181a20032226cb930019052636b800c825f17fc576812f0bb230740a4844d17aa43c449688090c06182a226cc27001905262ff8aed025e30540768355001a2f549b786d70bae06fc03d80bd24ad04be2ff85d90006307430c860b025e383c5ea412f982a301c682879d15da182c0df8561018a16cc27e8a0f022e46b45c78b0b030e0d9c84d890b112a22a436d83c723ca160c0b2812f180e28949008446825f15c42b085b3025e1ac406687590f061dfc28883250ce20522097c583018a112c4ec844d093e04bc607460b8c162d4a30cc5ff15da301c60a80ed02d64d4c90540bf817e0032309d2dd0eda3182306c4230b424392001c5ff00062a32305c5d70a4d000e2ec82090bb217fc00140d581aa0032001c08916a62bb49688bd50006149a0fdc1fb001917fe63f85d88bf346b441445f38b4e1a7c21c45d78b8e175c07980010bb3089c60c45d78bae17643f892028bb31fc45a945d78b8e000c079c22716a5000e001835501e5000e1008571001a000c507858a8b8f089c5764591a52a00322c5c18d065a2a440da84e302e604342c2cee3005515d601f8b090cf62bca066c5bb0f7d005e00b80cc825b005c09640bf802e02fa0fbc01703ed0d3600b834c83f7005c0fd410b802e042a06fc01701bd152600b8cb28627005c1894515802e4aaa289c01720d1140600b9010899f005c99a44c1802e40ca24ac01725a5124e00b86bc8913005c93b4483802e49d223dc0170f4d11e600b8ada88cb005c8bb4357802e0d5a227c0171eed111600b8be0885f005c72b4429802e212211dc0170475109e00b8ff887df005c4c543ed802e3f2217ac01705e90fae00b8fda87cb005c6c743d3802e4e421e6c017149d0f2e00b8c4a8783005c4fe41e7802e079a1d8c017145d04c600b8130874f005c3d043a5802e43fa1d1c0171ffd0e5600b93448727005c8b14391802e42921c5c01707d50e1600b85148707005c85e4381802e485a1bfc01726250de600b83ec86e7005c9c74371802e4c6a1b7c017089d0db600b8d1886d7005c6874369802e3312138c01704e10d4e00b91c4867b005c97942f1802e0bc219dc01724fd064e00b8192865f005c58b432b802e44020bbc01702ed05fe00b817e8653005c83b4321802e36d218bc0171fd90c3e00b8ff08613005c4884303802e3fba17cc0171f650b5e00b8fb085a7005c311402b802e00aa0dcc53d0a9606e2149c017088909e631f80dc84e709cc0064217900e065471c404180820b8c16f8ede841b0f945fd8c0d09563062071cc2d01c5081e14c814683df) (ReplayFast.packedGroup 6 0xe0410541df89fa043c52a8a47151e15845c78b0b0db60f1c0ef8a8307922a1c0f18ba9151a0b9454241df948e476c5388a8f021e29540c38b8f0ae216cc2e49071151a1b941f28a870eb2134419681de87fb1b7445e43e5951e25045c78e0f0db61b9453d8a871a0a134440290188703291c82b8a7106aa29ec1c68a8d151e043c52a9359171e2dc44b886e511aa0b74543904f0f0230cc54142e5896e291c0878a55037e0e642dd909b235a160c3c48895115227aa087ca4712821d741728a7b021e0b9e10085710b150b967cd875c83bf158404e91a90ce203c499e8165072e45920c9ca4711ca2a2a0c4c7af0529060e2db802901da2b1c0c18bb50312435453884b303be2ecc0c98b2904020f920efc5b700ae15a428180270b9a445c26e90ab075636640ba819f032a106c1c087f90c7a10d4406846c832716d40628e0705ce059444a912a831306240c18bb517620f2401480ed095616dc2ea801f0fce479c5388bbd0ace264c37283fb11aa160c3c7877f10164d045d341899762060c5da85b7187a488c594818914e1060e5638fd914e2064c59481bf005203b41728bb3097e16d406281830d4a41cc1cb875909ea152c5d8856720861fc43bf8837113223e41e385391226111c0ef889108460ff22a5c2e5176600a407681831fb229c40138ac709ea41cc3b38569018a12fc2db85cd09a24cdc3d787a91f86380c1978277046513d601486711942479a0c1c0290306067c27a8671115a479a27acac703262ca40df82e517663f645388165212220b446a8183033e13d43ac81550efe4cb42b38bb089eb3f645388ac705ca2ecc0c98b29037e059484891350bf22ef2172c0270052060c0c98b290ad2140c265886919020b943f38bb123ce2ef42b384f50ffe0edc0ba87010e121456195844c89eb009c3ac87a91d9e0fac5d342e5a1560eac0cf932c83073f645388ac70ad229cc5d992bb03262ca40df87e703062ef42fc909102ca41cc3d786ac83273f6401385690b6e08040c68cc314e634ac1728bb3275a064c7ca81750a2a00ac83283dd0b46127414f818305190f9656385d5003e29c406285b503064aec3f38bbd08760bbc24f8029176a13d4212882b07ca05947038b290a96225422586b10d59152e01480ed120a310c3f580e514922e9a1f2c425158e03142da843b093e15a42db86a5072e07242239237112a0b9c59441838baa007c5388ac708760bbc2b485b7005203b494d854b176a13d404e83e5246e33b45948183114d0f965388ac70876009c0b28e0716520f94832910b1e29152e2b485b704624a6c2ea8027003e4aec2e68c63275a337c0ba87af0f523f0c084854a908f1fb43dc47df86f6120a380c10b0fbd1bce11b830500511bbe380811309350a0610e82810ddd0c8619086f306521f6a419c3df19f5208e2c793b08ec30c1c0144261813a09821d3c2190c960e9a371c6e319360ba466346e385b60b6464a46a78d521a7413f458980ce00aa0e3c1c70f1e16247834641811600aa1c4c38917a118363938ae8889f183422785030c9a141c116877485ff140c28382fe85730ae40a5460d8a06113c867859d0899113e116844e8a9700ac2a3c2750465113e04e853d0a8e107432085070a061dd42ce858d0f7e14f410c8507089d14ce2818ccc89af135c254815d11be00a2298c2f32331135e18688070051064e92d85150325020604e83c2806b0fcc6aa8035010112c6284815b08ad04461ee8111092d10f62a585470a121d8221bc5410a8a01d21fbc389176d00a6113802887371cdc14a402980522ecc0ab8bb9158e00045948833005222045d94029873600a43f68bb8805300a43718b2880532b1c0149089118a403430191ff177a430c5d3439b80522b1c26b8bb900022ca40df839b176a03bc1fb8bb3086e14c429986a687ef2b1c26b8bb9000200a41cd8bb50962045c10783f71762137c75c43f7958e135c5dc8001165200a41cd8bb50b5e061c21e439b8052045c26b8ac717720004107839b17661334411900317610e6e014811709ae2b1c5dc8001041e12f41cd84d31d710e6e5638029018a135c5dc84bd0e02000459481bf0b5e2ec447688c5118e403444b839b078e14e40ef80e5093a163c306439b958e00a426b8bb9000216bc5d888ed1192223c2b184bd022e083c3878ec7034e3b1439e8e8b0d2219c41fb839b2099135e563802902ae2ecc062884709ae1c0449290cd176e2ec490284b91ec9211e8388bb502ae2ecc5638bb1108e149c5944847879200a40c389d6905f1a048434029905e00a44238bb8805300a49d188268053209c014882f108f2b1c0008b2911ca2314806884723fe2e9a423c82f108e430c5de4847905e2b1c00091c9165120ee2519120906747245de482fa246209e1138a708ffb1eec3fe87b88c2b185418b40bb81761a8413f481d8fda149a40bc643085115fe0c3857e8a1f12a428746fd85aa143a0c4c4ad0311185630a86fc884303f42104029841200a203fc07f004d203e11393928447089c111480d804e0caa3d0c21b0f41201619691ae900332bc013461b843e1d3c169423b8c3608ea367c5612589125611386ce888b17fc24a4061844e01821e5c3cb08891af611386bc8b03129c1cc8581024a047c4578fd68ffb1e641d24581920e046c432457f8ffa16042bf909a8ffb))) (q (ReplayFast.packedGroup 6 0x2fe42d98561101e2f2c3ce8367213615fc5c791ad0b060f1c36d88950cae09cc5fe88fd008e2ea41168bf525e219fa407c2270f1a2d243218e0f17fd1e36113850d13de0b9c1138ae31762164445646438a1a1f9c32142f5844e2b8c286880f16924b445e581c5040a313c5ff8917008e417c5fe88e90b7627bc80f82f517ea2bec3c6480f901e1432474c2271762143457192d1115b0d545e54643844e14342dd89ef070a44d482e8bcb0c8610a45a4922717621d061bf83c089271bfc3f290a909260d7c3a0849f1261143611388e915c622b45a488e511922354462900d0aca47fc5e588ed17620bf48978bf90eb215b42df88151b5a3f040bd81490a1923b611388e915c622b45a491c917fe2394462900d23fe2f2c76089ef11d72c0c1d848e9844e2fea023c22717ed010e0218047052922b611388ac905b089c41648dd844e2b9c2598aec827f089c09f48d199260ba465348c391a2230a46dd01b1dad236614d827e91a30bac1748e5891873bbc1768e3a8c2b0dd413986150d45020e1ed8082859f062c16748bf844e2b940008c04917b063c82948bb831605cc0db420d844e083245bc96b00551c163d782328b93086410e879e88db11b478c443f844e1e5c16a802715da301c1aa800117aa2d4c0df85c9201a231421f8c15206e16fc13487bd017e15941e08705210a303a2e4c1871caa0d7c13993210b9120ce85f88330d5922d612182aa81cf039c7bf871f1f090446088870c9167068c6d4819502d922be2e0832b05f21da43dd42f986560be485148ad97f6000457148aba6ea175a44dc00118192266100936c910f267c438478798c21fca37cc4310df21f543c345f1851a118c13f45138fce17c2215c797089a1da43b78513085522164428e3505b63b42442c2e91c89220e348867c90e30ca450040f1807e16cc0784865958e00045dc479f829209fa291c79f16e90db6343836d0a45190668286408e831bfc3a048638b764f4a23bc3e308ed217e31e861a870b1e8c2dd87e7189a4f4c321838490b30ddc84983848ec3237c3b0484b9b363c340928df68e0715b4939838a8cab115c9de41398e0646c2003c6270d2a195409c80068b13010c055858890931d2c3ba482d8bb20004576482b8e7a000c388c7111f1e3e3438a8f308e2347ec79b87110e3e3ce240fc6110c121452379c61b0de51f760b085a687eb1594481436386c600121f9caef06ce2a921b1d1d10002306c1b18bd287e306840d28d7284e318f413842918522367c7af83f31ec50a461488d9d07ea3d82148c3f105211f6e6838d3b1a061c4468547d58ece1db416947b58f56169a3d8c6ad0ada138a38dcf130e361c7c38a8f6a8e371c6c7b4475f837e29920b5c16b007d1d760008ae88e371c647b7457b844e2b52075d0310af603aa305c2a10c151ba637481c525c91ba68d18aa48d5b05ec374466d82ce3efa2fdcad5244e2a922f9c15b257d148e19487e2891f06341be440596a212ec5a540ed805203b21d3c3a71c8e0ba476943a785b60b6471b4131872604c2180c0b5015607fa17fc05f0005082e8b4874b253d06a694787da817300ac03cc0b91ff9007e1d387e50fce1ebc18080270f2e1744192875902ca01e47ba81a5033206a40d082fb01860bfc13f829500964afc8af881f02b6123c105825f0536101406a801e880b3e54230812112122a32105c6070ba21d640b2863d24264b1c69484052472048452a820b14f6210c9138a74891f0c0430382990a0a18a431e8d2885ff0e9c1808079034206a40cc81a5004e181c81a8f750fca1ec43f387af0f2e17443ac81650c960bfc12380511a52060440f855902b6169c2918c7d0b52123c08a80d5087116a615790270555148e1198505028e3c5410588431515141614e82a1140101e61d387b10f5e0c0401385d10a061db428e876700f206940cc81750a0a091c291823304ee09d4194875e8a470c0401381750eda1d9c4cf85030fca1f9c2e88c7d1a260ab4157802b0faa393a282c5d1004e09fc14a80af04ee00ac19482d304820f7c7278074874f0c043cb81a10352416417d83250eb2059434b80c30a0a1ef429187dd1eea181c1d385a90c7a08c49178295003e3e522d4cd29251e449200fc01f0be62f4c5e68c4717a9007e563801f176e2e9c5d988d916510e9e18087970a0a1ef429186071eea06843ee85a905f6030c0d49059034a0c943ac8165046609fc025864b074e34a462f91250552053c24f85fb003e32145db45fb8be64d9c5e945f386aa2ba44d88aa48a0b1e5c17d80c30d2e0c0401387b50c860f04214899f0e0e141481b8f751f4e17ca2fcc71b1e6e3ce43898f288b93404c30f454b8eb21b0227ac0c50b6a1b5464e8399113511e634b814910c111b616e8efc888f111c76f82dd1da1111e17582d91e8910d66d285fb1b450d2e171834a88473f0404243e58432087413f43818e9220ca1b4caed15ca129457342e586ee19cc16290930cda1e8c139834f0b4611e20c9c2d526b20b94105810f14aa489c53d8187148e077c3cb894106d23954806856d118a064c80483848327077c3f3819286d325040ef83a3151a16fc281810f14aa061c523835f12d20da43f38a8b041e44e48db8a8301ca015c04e8d0d005608a44b542e5948e0b549ac923c83bf077c5458a8f021e472452a41df83be) (q (ReplayFast.packedGroup 6 0x1c9e0d3822d0d0210141ca45738ae6011a37bc3dd22fd1bae11c851104fd1a3630c827e880b09dc13f41ef9d663ad438a8e8081130e540f7405780ae022420246418d16011a148c2910835189e04986408bcf16ac8b84501852e14022c2c32f0ea233fa2bec57d0d060caa2bec5e70c020caa20ec41d008d12963758949094a24ca26fc4df008d15be348862714ce204a08ccd8d1bce046470e4123829a048c031449d853a0a320a3c1470939081e1038299093b3c54031447b803202ac1ea443589da011a1ead2090b090d2e21a8da0817709fc05d87b486270d2c78641dfa03a011a047c08f008d064e1ea804680c7064c413806303be250428642618ce219ec130804685cb1dfc3588740821f19c433d8ca1008d018e0ef894311da043c47288c5201a25e40df8941041e064c89691ff104e0d7c4a283650f46018c35b847b01b508a62b78046838348a402340ff8dee252449f84c71295026602b897680ff0a84146405781fe17642e3882d01e606fc47288c5201a4a4407f85d90b8e2394462900d105a03cc0df912d000603fc0e08313013201fc65d89e505ca17642e388e511922354462886b0aca20b407980030f2e17444af80ed05fa259c22081871c66140c2df8057207645d416e896903a20bc4072831f045208f467d41c191560702189c003062641e438581050aa612742d1861e8627011c07f85d90b8e2394462889d00fe252c49c83a107924d8436d80e50c39070600180ff0bb2171c41680f3037e01fc4a588e5118a403444e81c1229644ec36d912d12da2164583887d25ba24e446783a1008d070607f85d90b8e20b40e080f281ff03fc001407fa03e171c03f84e10bb210ec001879701aa1b5c226868d20de1d641cb83ef0e4d01fe4cb85d9008e158c001807f0b8a171c0799113118a232444e8313030e1c2c49c83c918e215f444943138b8e17640238563000601fc18980f2932f17640238563000601fc07986db0b8e1764189d113118a403446488d50bb2257c00191ff0eba3b0482287a30eee11ec18980ed132b1d647194991a46e473c0bc802a931f1cfc3c3c2a10465089e11387869157089c4554363844e0d8a4c6c2271a3d21961138864880b089c202498b844e277a2fdc2270bf51ba611386e8891f089c2474727844e1c9a1f9c22707e516a611385a8803f089c00f4369844e0da20c9c2270325043e113810e83bf089c0ef4183844e060a4c4c227158d261e1138bd2930b089c5a840d9844e036237bc2270ded1bae11386ea9307089c5d344af844e12ba4c0c227262d25fe113924092fb089c96a4005844e00124bdc22725d925e61138a548d9f089c3674977844e2a324bac22723a125ce113924892db089c9ba4967844e4d4a4b2c227175904ce113813292c7089c4dc4961844e26d2107c227041d257e1138a0e92b7089c4af4941844e25024acc227130d255e1138c0892ab089c6004953844e2eca4a8c2271695252e1138c069293089c6024947844e27d24a2c22714f5250e1138a8a927f089c542493d844e2b9a49dc227176924e61138c0e926f089c6084935844e2d32499c227181924c61138c169237089c6094917844e27fa488c22713a5241e11389ce9207089c5e64901844e274247fc22715d523ce1138ae491db089c52348e9844e2bba3f9c2270fe522b61138aa4914b089c59c489b844e2d52446c22716510df6113837c90d3089c5de4817844e306a3c6c22717ad1d761138bd48c1b0f942348282889f140c22790248aef15dc73282ed1c4d15de17582e91c5d148e04c80468837106c02344cf844e2f3a23ec58f0b421ef2215c09d008d108614c828c874b0e543dc437184ee1f52190c1a70dfe44941b8922f0a461de42c7887d05a609dc190420d8f463b041bb8273041a1b0a188d071008d0af613987a306ee19cc210834f02c20a4c1b5875c8113089c0444235845a0992106c22d074a09fa03fc22707521a4c43490f9105a011c639810f099e1b6c03f8865064e413c4858913113a224447d839c80ff0ea4023869310d243e441682bd099e1b6c0c687d3079208341bd85670f2e205c1989057065a01fc84a8077114a0dfc402823518de0f4c0868310846b267c11a919c80ff089c349886907920dec445888d113a3f8423e83a10aee22fc306807f0855133e113837b0752011c2b390f9105a19ec3cb881706621f8c3bb84cf1122244c827877f064a0c9c3ac878d10c9133e3cb837b0fc6150c87c86930752011c43483c9041a20b440b909500ee133c44d832d1175226e113889b10c9133e1138077105a011c44d8865099e0cb4452489b844e0c9c89c835515d51d76117828c8a571d643c642bd844e43e41d48797102e0cc4023875d0b7e41ac2958865048a20b415e867b1e911d7687c852b07521e5c023882d0cf61a5c1138047243622fc7bc924b07321d72295c79710fa14aa1d1c7e50f2e41ac01383a2902f164440b4869844e226c5734817844e2b5400083a917a5203e262916c8f1b08b48ce47418eb20332321d1350b761f9c40b93d28a1b44d42dd87e70e824f4a17ac7e70dad011e1138ae30a1a190c4078bb106aa2f2c1c68bfd04e61e7417a8a830f1a2d245ff89ef06ce28cc19391db11fa2fd44b88bf9008e268c15d88690f25203e1138ae305ea2a0c3c68b49037e190c5ff850d20ae) (ReplayFast.packedGroup 6 0xdc119870306d61ea44c584fb030500de03c827d0f2e1ea4406832f04c619a4415403180621a3402a844f219e40a432692e1003200742b580370a9a165c3de81330136260201bc68d04320154326844f219e40a49708019278600740188255048e00dc02d82330ece036c3548e950119036e346821900aa193422790cf20524b8400c93c3003a00c412a8247006e016c0ce80db07fe06bc8b4860f105608cc2b587a900f217a43f99099013610e481d820f03d207ac67840db8e7e0bfa02dc23320ba016c2e886a90fa6023662c87d480b7016c1b84037806e02ac09a80da80b70f5c3bc866e806f0a140ce82472786095400e821919e200dc010805b0faa04b4757814321aa16a437a873e80b715ac300814301b500de82b856b00560dac88580b11a26260481d87a9101a0f5c9ef8665105500c63468055089e433c814864d25c2006400e856b20ae4f0c10c8cd91a1a06cc0d887c100560034017828501964aa43818d13091e22d4406402f8466034c0a3401da7861d9c10c861905161eb416b832f07ae00743918cd91a1a3efc0d881470056091c05984910cdd00769e1876704320b5c1eb90570c320cbc3d78287051600747208ef51bd6028c0ec802f048e3c3c1708988805f34446c882631de206bc13786651e7100769e1876704320b5c2b590570c320cbc30083d70f5a1ebc143828b034e0074123819d006e00c401740378ba21de42ac40318ba607f4293855900c613dc332853703e20ab2017c56b20ae1d9c0d387af0f5a0b5c30c832f003a18041f1802f006233e400d8063041e1f043a08183070e0b6c47b403186621eb43d782f10f264bfc010803100c6083c29b82c3022900c61f184d5027a1a8481d8c5b194a324467a803100b500be1be80050386369c7b68dfd005e3bca00ec1b71946098c0c682cf0f264c04334837d000a000c7b687191ee1006602a864d25c240a4227821902aa006401b801d0f7d00de0ca85970f3616141b9401d803a00640ca8155219e015432692e1205215ac2278219034e00dc2058da903da04b43dd859702d900de8678219003a069c145808d003206840ba905700aa088434680370572018a01bc117041e03fc43283271be6361200ec019219e05d40aa80550c9a4b84814856b089e086434685cd20e2082400e8063051600dc459812d065617a4279907d023a0cf405b8750806f1a3410c864d2052015497090cf20ae055400c81a1003a0a2c30c808d0412018c0c185cd032a113c8ea8cff065e1d4c193884b006e0b7409581251bd9023600c81a1032a433c0aa905700aa193497090290ad6113c10c808d002e1a2c34187bf0f760b5c30c813319fe1d4c19487f303060c9c189408d80320684867815500aa19349709029089e023417b83f180aa1934970844f0432069c3df859706e722cc19542f782ca0bdc3f981ed23190bde79d90b283db186410c81330fe622cc1948747088a079c17b408da0ae328489a907103060824001806309662e6c1718d26803b1ee43df85e90af90066867817502aa415c02a864d25c240a42b582190d1a07b400c83d909c60954123882720fa28ac24f83730f7e1eec30c81a7050e04cc3a3866d003a1fcc00192351942060c03186a1207602341a482a907e239e416e8e8887e3075438c889f05ba3a420eacd7f024a3762046c08d03a90dce0ba856b003241f4271818f104e1e5c3ce834b0466069c3d592bb0dce1bdc27b434b87220a741b9800507e2018a0f6d0cf20ae015432692e1205205541f1844f04321a34356845304aa091c0cc87d705160a1406592a908f6344c21187b90f7e3f0403187b503da00142cb879906560f5c9d58e950e360d2c076846d05ba047c70947d7833205d42b58147016a02cc05b8233034e1d442cb87970f320cac3d587f907ae4aec9d58e950dce410427b47518f7613b6099903a88a7086486786ad02aa40a42b5868d1fca15443a88453028e02cc8f144539fca114c21682190f361e5c3ce8799065e123c00291090fae48d427687f31d3d1f5e6b980628ea3433c814868d1fca086435680550c9a4b840aa828b050a032c95487031a263f04195848f11691a36346809d20511a36024868d013a457205cc5030aa21c0c0c580b903fd1a36024868d20ae02741df468d8d1a0274764468d813a1a32379cee505d63dfa346c68d004e462c2df916f20e629dc3d8468d84ea09fa093cd6f1972049c6e546118b36113c23545bd8c221da43fe41ed8fae0df20f4c1e903d914263f685088b13081c12f41ed83d607b418445098fce19ec00144d794021fca25ec8f3097a23fa259c4b3097e2552268d1ad21362254945448b8dc21b741ac85830f1621ec6749014882b05942a5408d831a0d04015810d011a051a180c4d1008d06b61048062827f152451a413b84ee1a32053d11702ae17342b485bd258d019e1f280430276096412b829504fe0c042c480a7153209dc139829d0542019c2609315091604fc6228173275e118402287970ea24ae209fc18b036a33f42b8813f14021fcc0028ea4827f1a0409f406784ae0a5405380430e2e10540c5850904b209d413b81ad033e484c033813f8d0e1bcc26b4067827643b4033924d027e441c10088f0827f04ec27c8113027d010644281550081209e1ec8cfa8f6b360470c8e888e83365c77f81251bdd))))) (q (q (q (ReplayFast.packedGroup 6 0xc0ab890309162294002939e8917040c40e8986890b040c4c3857b0ae203dc24088a5040203ca078c103130e078c2658003120615ec0b5811312de17840818987022625bc100818d03c6240408482e707aa260c2848d2b01e105ae2bd85b51222241c07b88a50dd246b45c7909b112a28cc245411d8092014c91b40f182d60e243b180f0820712442ea80f70f2e12bc45281870af616bc2428565236e239408e80e501de231446388c90fc6133c8068fe111aa154c72a8103212e126c48144858db61c2c24284ce895f00042bd449b8af61ba48ac431383260c4c24d44ab879212ac2b38dc28927102c8a1448f83fa04040a3411b83fa0404068814681ef025c24789871202046c2b280f7028e00c407f849f114a454c46488d52392061c2bd878d0b5e04742578983129a44bc24983890eb215b4839816f27ba068400e900a895f0cb427f82b5045a099413b829b052a18ec43840f7891e261c07b84918f1a15ec00091c9114903de24780bd01aa261c48185ad0aca15ec00080f7114a176c0c388c5118e23248068fe111aa040c72a411d930e0d7c1bd88a5030e176c535857a81ef000407b88a48237123c4c38101114a03942bd8187236d040e0b285650b5e22940c389010926046c08e8983020605aa247c49103e208142478002892306b49a6448f835a15c482d85bb0f1a17b40798401099d11ee06a81708123021c048818d02020f52236c649075d119613e85588883063422044538ae6103c0d943e390860f8c3ac83970cf111061bd810103f110fe4408002886b064c24d442783e217b2211c393005609f486d441f85560cf42944419808e33bc1d240999aca007474940038132257c41686430005105e0c98496822f045c9294413822e4aca1dec1170779083e08b84f6822b045c08a4151822e083a031c15100c505360a68062829f053c031431f863e018a189c31300c5104621a8062881f148c03140d581aa018a206c4e700c5102e27280628813136c031440189b2018a09bc13700c504f609e80628287050c0314135826a018a102c4ef00c505160a28062828305040314105820a018a080c10100c507f6102806281fb03f403140f581ea018a065c0cb00c503460688062810f021c03140ff83fa018a048c09100c5015e02b80fe870306941c041c78b96071a1a9c5c906a50ffe10e860a87eb12e427a43e38aba179a1edc5c9115d0be62e482f887b316b441d43d78b621602149d093052500660008018879b163430843cb8cda1e52138c74d04e105c60a4817087871c2482043bf834e211a1dec3e309f10ece1f183bc875f0f8c1e143ad87c60efa023c41f008d0eae20b8046874b106402343a18766011a1c3c4c9008d0dce269804686e3102c023436b881a011a19ec3ab008d0cbe1d78046863f1384023431389aa011a17fc40f008d0bf6200804685ef0ffc02342e58d06011a16ec3ad008d0b3e34480468587104c02342bd8822011a15cc409008d025604a8046855715ac023427d87b2011a137c3d7008d08ee01382d28233185c11d40f389561b4206dc21b0a010266001879712be03cc06d85d901321a5c21f80ed20ae0f3408c844081b7257c2dd87e7226a0e1406d897c83a70f6c48e40db86fe03061e0905c813b09cc1a84019803217542df809d01e6430c36686bd0eb21594472913f111902763ce82690baa0274861809910b102762ea80030d7a036c01440198e1e17542b288e5119223540e9895901822234193912f191a0fd43ac856d20e616fc3ce80470ce203ec3dd93dd02f6006404e87f32252079a060c5d503a61c3c13789590f463b04060842683a7074c13e87a306ee3b040609093084d09f60e985d50e1e09be3f98c7a83a7175447288c911aa159438785af048e1fcc88f886903a644ba123c5d511ca232c47d88c510d6061c8db80e506ee1e8c013870f0ce609cc30f861d05764c84155902f0db61c2c15e80fb047a1ac425784f7041e0c7c392877d1d6d088643483550f1908661aa8864841322fc4a841f1808e13ac03141ed879219ec2b3899323a6202c46a878905c907562748046812f025c03141c38f12195a0d8c3a1126d06be254802a833b1d640b7c5c1029246320a5c1650d81047e26e8046823b1f9482b803f0fce1e5c4c38001114a1ba47d288c5201a047408f92910fc5047e3f29057007e1f9c4c380011f4a231445280990db6047c38583cb099e2a54031411f92020dfa08ec9010ef21ddc196822d06ae467208dc35f2276452c3bc87770236047448082d706fe1ee208ed09308ca4a1416b827b0749046e3bb87790f2e1a5c01382d70f7a1ee42df87590eea1e0c3bf887d064a3eac36785751ff60e2206dc0db03ba239417e88c909e223542df89950d99036e0ee86e906c605bc2fd40998bb2000c2eb81dd01b603b43cb8099022e171c47281bf118a232480688d512fa061c3af8e33225a46dc49c875906be039430f870b089a21e206dd0570882175c2ec80db02332e243ae40dba0ae11042ec80990b56257c00185d71606036c3bc83b081b71e8c3db90791271026e08c809b023e04946dd409b9aa6046c6ae408d83aa3a1a03ccd9302563cf202dc7210e263c2a01bc11d0063052c031401d8d1a015422790cf205219349708019003a4f0c3b390570ad6086401881b7194615440c582cf0056) (ReplayFast.packedGroup 6 0x30b4397848d05a200ac3aa80b3016e117c2d385bb041d05a600d82ca82a7051c397848d0292045a095c7cf0fa60a4c6ba834e82531e1c0a3407f828e0a9c401814700c6092c0048033011a0f4414c86470e72000c116822f01da39bc0a3806f05060a8c1218d73069a01fa093c45b0d7103b609287191ba9028e388873d0005018e0a3828d0532051c14682a1011a018c7338e5b052a0024401868f02a61ebc7444063828e0a34150808d052a00240928dc51b8e200c01e884d1082054c3d78dda8013002414680a31ad6051c150808d0cb20a546b4880301da20fc80b823f00b2018a051c147084200266b78d4d028e08b41178129050e35b405180091af6049c6b582a7011a1c6481085f48013353409482871ada028c10a822f045a00cc12a824b11ea35ac095808d0cb21a642fa8857109e08fc0048fbd02d235dc0ec87450e9e405431a8d8083b30b347cc83311ac60b8448c416988b6450a095c14705520c546b941299b0635f41198d6f0066051c09482a10e76023438a8002825335f46b780331af61c7c0018733011a1a4418c41279af635bc6a68033050e35b46c1814705061ce40018719011a12341548d73066a003c4708857109e05a462080590056048e92d811481db054c3d78d8080c7051c14e8d731ade09cc00783331ae20a8404680b501da358c091822d045e0a1c0698d7d0e2a018a091cd4d03b2096c6b482e9065a2622076cd6b0cb2084c019828302ba20940158d81045e014c14a825f04b635a46bb87370a620bcc0b3863705d6054c1c780030e8a1d543f1886907fa20fa031c0ed02ba358c1768d81009709cc7a04033805a04a4093812b00c500b675c80079d02001c016827f03de0a34112812300663a9c65a8cb702921ebc3d987ab1d6e3e742fb804b1c5614b45f34225800e398424580331d4e18e41ae41ef800e39840198ea711ce0842091c007005a0612019c007005a00cc01cc27f08d20a32019c02d000e09fc09192e71af200e431f802d000e39841468033009e2d8c42286b90a16219c82882e51d721ebc1ac8eb7067218dc3b2821f0e8a0b5a091c02d000e3984758862d04fe0a345b1864508d2013c35c8039044a2114828868d253a3ae4155850b000e3984758862d0c321ebc1898eb704de1d943a282d280ff0cd40074039800e398417582e91d6e055471540078072001c145812308960aa415382531d4239ac18a8e98800f3a040168e751d6601fc12482571cd63ac4213800680ff00b473a8695007204846bc82a9054e3a84735833504da215c18a884f1d32204c12a8eb080733a041168eb500720a2c0f7805f01da095412b824b10aa40b473540399d0200b473a8dd30896028c12b85f51d62408c42d902a805b00b401c812308960a841354039805a39846e98e810246112c24e807f05323a8401c8eb51cd6210442e8315056e3a6438c936a807300e47cb835b1d620b7c12c8e9884d70a1c12b805e805b3a041448eb3050a39841b6802d0ff6210442e826b054207bc15b436d85120a14135821d027609cc150829d072207bc02f8ea100060db4002448b85d60b641748eb71d1e0bec715426b824209ac1428e6105d20b7c71581a51d3109ae70a8e8102420a141448e611d664ed441f8841202e21742458e6b04d6332475a8eb104b23a6418a829f1d41122e1288427056d112e65c8062884f1c8495e44098c82000a19cce7506723a3a0f7c1ef1a3a3a1c3908ec2825335346b78063025235e2093c12700c502be05785f6836b05cc0c581b4824304840a743d1840e08ca1e7c4090005017e02f839f8e7e000a1c4ce2d03cb0d2400740ef81de161c8e381e486270eac34680468383047c0e041f58452047c2f641bb8862105a0b5c229084d04767ce85f682071f9c309812c81ef041418940f1845a04ea074c32901b501ee2dd8512801f040c4c3800f0f1a240403d84cf018316ec3f3870b018101ee081898701d2229403d8903001e1e3407b88630d6227642bd40e98206261c00783a90f1901ee0818987001e0bd43c6400f8206261c07b87c301e2003c0ab85b9023e000c44c88a5000a23f4267819317523fd436d80e50f9206ec0f2400f8af6040c4c3890301e205ac08e81d500060c04267848b114a08040c689010ae203dc062834101d20d7c3e584c103ea17840078d2b012a06f44c8838900f6260a074c103130e240c2da80f7018a03c40b5811d03aa000c18084cf09162294100818d084a2444483895d19ca427429a83d1079e03940748829112a07cc9ae844b037a0e5c31886b3247e42443c58165073e1a941c4448b81ee061c453857a82d7040c4c380f7097e129c00181e3099d0476081898712061f0c07b811d114a00140c3816b0af6479451981652742260a0b5c903023a1f0c002837d0916000c1c485b102d63c42245c103130e229407b81e303863eb4267416b914a03dc2bd86e90c06031484d8835171e160c44b88b0823b040c4c385bb113103c6081898701ee03c40b5820105de3af41c48903073212e4753811d075905ae08189870916133c0f18003092205ac48144918206261c24584cf114a159c2bf83c717521b6c5c7857a8917040c4c388a5030e1f0c00280f7079212b4077932f03ca240c41c883d02ae228c4978c75000512160ab800281e3040c4c380f1099e0f243e180f7090a)) (q (ReplayFast.packedGroup 6 0x2cc00a821d0bee0ad205bc08f005502ce17380008047008c00a85f705050096139800e80331fb4102922a80030004059802523b60062059c001051e02cc05a8003003216cc2b08115001e02dc35881491292036c092898523fe0d840c38835106e225c7f0886f065a08b415a8bc1017a0aec7d08323085608f427f412580020a3c05b8619016617fc194814912921ac43cb85d1003206341bd86930852221c50089330f5e1ecc2838db3058e1b6c68d84a1039a15cc07b88050055036e000828f016e186405985ff065205244a486b10032045400781c50ac202d400187970b6613f413a88ef050e06a428287af01b626140c6837b0d2607e449984a501fe031410792d9066e37ea06dd007078e0cb406d927912d606ba05bc019016600041478115001e158427e87f704ea02dc30487690eee36cc163902f0a0a04944c29007078e036c93c88b6824b06348c240b78fee09dc00c80b300020a3c08a856109fa02dc1ca82d304720cb48ce40b784ee003c30287070ef2221c1bd8297130a47fc8038837078e235433786710efe0cb4295400181661e5c05b80c306ee3b04139821f0c3e168c0008b0305ae40bc1bf86af0729000605b80b300323e944638fe1215e000405a8003048e223205bc0191f4a003c1aa88c5201a000405b91ff111902de00c8fa5118a40344638fe1001e02dc00086e90aba02cc2d9832d024a08b409d8bc1025604a4104412b845a04ec05a800302de06741ca866b05ca02a2092c0191f4a23148068124825314ec2b9842b09fe099445d82cf19ba0ca406d816502f20c6c15a9159019502de00091ff12b102d60d383e5011902ce09580b302a604ac059801902d23e9446488d50aba000c3f98677025202d43ac87691086311c3bf8165064a200411683b10486098205ac169025602cc3f986770252000c3ce80191f4a231c44b88c5120a000403087b9173a125440c809d0d6218642ff835f058a0b4c05a889b0f8e1f243728d47126a031408281d2816b30fc00c40b382d2003c05a80b70166000c25d81848167069c1f2800f003205a47d288c5201a00042d9836323fe02ca05ac16900021ba400780191f4a232446a855d025617240a480b502ca076400186c10eb21dbc3b488d3030a1dfc24f867100bd07662e0814902d2006438787f30f7211f43ac83ef072e11ac24f818580323e94462900d000206148ff889a830b00642d98fd282d3205c0b4800f0f1e071400c8561025616cc1b190f11c1e249c4c287d910ea225c7f0818d03b2000c196822d178248440c241d9838a00642b085b3065a08b45e082bb067e099c15a879f04fe02f44a486b103b63e840b28573036f10ac0db41698032158440b828f025616446828985171e15fc36d83c702a6000c37289330212336c196822d0c4e00ac363813b06de46ba0a9c1a70cb504ae00c812b23b60092095c0190ac216cc0008fa5118e3f84857888d223e21a2094c0190aba16cc104911f12ad04968ff800e822b3b0447540d98cb6003a00cc019051e246c08a80d920ae00943cb8269024a1d9c4cf807f06ee0a04361412584d216fc2e8856d0a0641cc0b787bf27ba05ec35c8619003a0ca407b81e71abe1bf4222826f275503de0c7846481b3415c01280d9130a000c40b8b8f0dca24cc8d6890b0db60d5400787f3064e19dc8278949146603da06cd0570b22036208ac0191236415c012807f20ae009408a8985037e0e8c40b86cb12e602f419391ad2136061c5bc831d105215e416d81da822b415c08a41238b22003a08ac5910432003a076c14901aa1a1205bc20916de255a00cc001016e003c00c803f218613c205bc001016e00fc5a78917011a2dbc49840b791ca2314806905723fe00041aa888c816b3e9446387d90b5e076c05e83e28167003c410889b011b1f94190407f86aa003a02ec4a5005900f62618932807709bc0234033809e0e0a004c03d0066002403f80b3011a00ec02e8e851cce1c3c401873b0ade3a0a02ec1251bae27146e3403d807604ac019403b8166023403f8063001200cc02e880300760a1c05b81251b92371c01e86590fe621443e1814910fe11d4107403b80ba200c00180b3011a018c0048033028e08cc48481290462372c74286910fe600ec96f865f02d100ee1b8803b1cfd01760048803000602cc046807f00c61f9c116805d02921ebc143801d044e02dc09280ed1b92371c6ed8dd104aa085434c803d0cb20e3c31a88f5109a0b8c45c875b07ed0176031822f0462200c00181230166023403f80090066127c0a382830466242409480b5195a399c6e58d23022a017432c8691003a39fc22186310d764edc47141158b9a330408f92df0cc2197c244886d022904a609287151bad048e01981290166048c0a982330a86051c40187f302d30a74500415380c6048c11782310166023403f800900661c3c401873b0ae615b41d78eab25b604946e3856f1ba9048e019812302571ce440141238066048c094c5e51005048e019800900c601fc059808d02460524209412380060b0c0768287016f39bc73386531b9502ce0318033028e0a0c24681290e5e08b4117828710060aa46b98153016e02cc1148149041d02ce154872f0d3a12340598623025642c43868667083902de22d801c81670e2400780b3066a32aa059c48d02d202cc01081228167) (q (ReplayFast.packedGroup 6 0xbba032c00d007e031425f806506aa003c3ce826901261ebc1aa800f0f3a03043424093807e0004059809306020bba032c4bf018a0034000803f002a009c08785b70ad2140c2e690590de2184c0598301025a1d642b383550efe003c486879d184a225c06086b10892382c1cb9213032a1a92006c70f012a12cc062809901660d54007879d04e603043828015000200fc3b3876d06aa003c3ce80c104e616dc2b48503004e173461286f1017e045c1379321016e379470687f510ae213c00686a10b4e07441a180651bde355c16c80db2536378206dc1d1000215a42818015004e173417883c5031e378c90988131c15003601092ff00190306000803f0b6e15a428185cd24e6047205bc0010b6e140c00a80270b9a19941548c551fee1c0c29b40b3807e00043ff8c6102f6068400e8355001e1e7462680b30bd220c204cc0950e1e000401f85b70ad2140c2e682ef022e0d5400780b70ffe3184346801d05ee03042ac83cb013103060cc8216816f1e7401f8001257616dc2b48015004e1ebc05b86a50d1a00741d081b3031e02e205bc03f00024aec3d7879d02f61a14059c001007e16dc28185cd02390256000803f002a009c2db8569016606b43f382ef02d60d54007879d04e609a404987af0d0a025c0658703026e06cc35687b104820c9499082af25120d7c36d88a112521f240d840938ffe31840bd86b8807f00fc05b801512a600042dd809500062bec06d893b0182223444c80930601030604a8003002a00fc57d8953016e036c49d80c1097e03140df801510d225844b18b8f235a383c84d86dd0dc222541ac878b1a4221ec35a901481b7005406d888d030e229a06dc0010b76005461e8f9b0fce003c9038220812700fc05b801512a60fdc04a800315f6045c04980c1802a009c06080008127031400a800110d24d543ac80930bd208043dc8c4d111a1ac43ce8fa1001e429c44a4093802a21a41cc84bf018a0fd400a816503ae024c268888c8127042400a80270002063491b811301260f5205bc015000216ec04a80030ae206b482d85ed02d621a420080f3127500fe04a91db007d02ce0d685ee812b0054000802900870d541c6800e802b000400a82290086055c08f80b30292172401f85b3016e19c4215822d065a0b3c172829507da036c3ac8094816f0054031c32d00c502560008157072e0cf499e803e80cb025405b4063885608d2021c32d0086008c000801504521734215822d09fe099445d8663059e018c032813b05a6141c3f480f9083209f40158275051a02c405685bb024b0cac2d340f9900a1d3c3644065802a0cb4116842b04ca0b3c27f86630086008c00085e30bd203c41698015065a08b4215826509fe198c02180230c2e0e54363806480c70b3c21584ff0cc608a445d822d0b9a1dcc1b284e3085a018c0dc802b083202b4078830105a61e642dd840681b722ec1d2827d0a91005600a817d002a4e8400040158086005400080db169e157c07c81e302ae24d44a884ad018a0e646e08759077d03e600a80db00062d3c02180f912a24d5420a83f481f3005406d800112b2143444d8003169e010c0a4865b001e1ba43c7812907f624d206dc1bf000217341968571024a03e40ab81490b9200fc11680db0bd2038434b87b908fa16743cd87990ede0d4c054836f0336005a06dc5b30002055c001867b0b9205242b885bb0ace17342f580db0eb21ea46c483970f4e11ac06b838b0b3610cc1ca921302da1b4a06dc1490d8247740b280da825316cc0008157000619ec2b384cb0862441c06d839702ca152c6c440f9824a0cb42b38001025604a4286811b12ae000c33d80f90eb24ecc3bf40f9845a1b04183819f057603e2095c043037e0004011811b000600fc9aa84150da9046e2dd811a824b0cb409241298b92251a092c0010ae206d487b85bb26da17bc02185cd06ca138c09285c900450496116802b04ea1e7c15a827f022e02c405687ab0786169c28382d682371fb40d383bf0b7a1b144698727014503d64d1813e814b1fb4001407d8d6e003a021c001035a00040218401002a03d449a80a50b6a07c410280030cf6159c2dd849f0456415c49b803f26aa1d641b3811b0b0643d446b832500f9046e27e81c7001e3f04358814b129d03d6000822b0002010c0f883c9014a109410280030cf6159c24f801501ea226c82b803f09fa24844458187246103d637281ec814b000402181f1040a000c2058091880225540008571045604aa03dc1e30005010e9a68000802b005403d80430122000405280d1010f07f408083e52412021c0a740a5800200540fe80430249024600081fd01ea032c0a6404380f6005402180cb0a8d010e000801500f607f41f28043020202942d28015000201ec102810107d20242021c0d10086123a03dc001002a01ec10281290236024601f80010ae200040fe82050802416c68b8001040a000c20081f1081607f404892371cfa059419289db12aa04ae0798956823715a42db9397248607c420586b90392046a094c015020101ee00a800103fa16ec0d3807b0bda15042a28101241207cc1a085a3029e053424b80d11a2e021e043802a824b04040a64115867a318206dc0010b7211ac487846e81670cf4921408f87263edc184808f084500560008201002a15c42e4858a802b063400082010682) (ReplayFast.packedGroup 6 0x36b4474893d079200d41298d150d5a0fc41a58380806b1e4403b83f9111624141b187c6802b0004006849f0b820524013879f002a00d404980fb02de4774817800f009a08c404283af0cf2033c4c480c50ace036e00088ff15d223a42d590e7190e49a4456816506be453c09840c5889a1e240b781570183132c05ec003016f000447483fb1279024e3cf864b006a00540a480270c0e42fc19586970126055c17a84cb0bd2000c96f8eda812700044c4803500eb1d6424f8071864e000447f8b7b15d101be000800f12ea466c47440358ada052401a80b727b900d62e08503002a1e7c013864b0ece0304067845d0a521ab4045818f018a01bc01a873b25be04cc909406f804e09043564035800200d4281879f0c961d9c01380150b820304067845d0a521ab404580c50f52063c042875904c601d4419832507ba1f5408c86db0e66000c02cc67b25121e0445088f9122622441ce893c806b140c3cf864b0ece009c00680150b820304067845d0a521ab404580c5031e0214038806f006a3fdc436809304460ab201ac5c10f3e009c00a80c1019e117429486ad011601bc13183251b52140c3258767018a1ea402c80bd0ace02143ac87831226206c01a87d50ef61f4c08c4035893e052421d86510cca242406d91bf006a3aac734856f1d59036e7368ea91cee3aec318815e818b063c0a480270d2e0be42cb801702da20cc051866510d903060a48232816f117411940b39c9a0b6c79f40858292035411940158f3e047c26f801505560cf49ee864b0ece021417c809588560142042c7f302660aac19e93dd0f521e7c2e0841f0a060524013842b02ea01443ea811908661f4c23880f70a91014613782e5083900562b9811f09be1e7c0a4801500a20214325921f012a1744299818102b61184119409982b2060204ac79f023e137c042864b243e1fcc34b4085829200fe0b787f30f71005626f811f002a00fc0b787f2807f1e7c11780270c0e1e7c32584df023e00543f983290f52000426f811f063e00543f983870f3e00342e08149004e08cc22e803f04aa094c20e827d11fe2ba449e85490b561edc8a788ac807f0e2c0db40158f3e05248f78696801b17040a4800d007e19dc042841f002a00fc33b8c2d001a137c1c3874f00971a5c2cb86d7029203842e08775217e18f47f980a2807f003400a803f05564014025879e812309cc80d403f807e1e7c0258014807f003400a85c1029200fc0488471067a4012048c0150b82114404c900480ff17040a4859b089e11c201fc0150f52003426f8455007e13b4802400d802a003401fc16125fd003600a800d0f3a3d02006c0150d2e003422e8451007e13b43658f40807f005432483af0026015401f901a801b02cc34b807f002a1d3c00685c1004e0244281876d0a5204cc4128095085d024600a809100ca2092048c0b3000226240018697002a04cc30390bf200a19ec42f8091193e0ba466740b380fe3f8c2068029002a00340a480b3200a0a54230921d0ba6054446840b38b82026617d852880ff00543a7807f0ada1dd204ac7f31d823d02049c733091a0ef203fc01500fe1ea429f853d0c961e7c0488161068a406a048c14908c20a5203fc5c10cee091200ac0270029010e26f87f2801b009c0068015903e03ec166400d9e820034281801505f61a9201fc2730f3d00562e685c10292117422883470465003680285cd0b821e7c00684330f3609ec071400d8f3e132c17a8157029242fc42f870d052a055c00185cd0b82052422a87db0e220d1c3d487dd20350006048803f001e0054000800d06aa08842dc90f1125a2024301888d00fe226201fc03f000200340ab801501f642fc30382f50f3a052402180270b9a09cc04e859f0b46074410586ab01ea15243868241055e15c4436409180020bd40064043801a00fc13980fb200a1e7a01fc0010ad2003417a803f0bd619dc03f403f807e000400682f502921ea4021807f01221a9422e86848123140c000800d0b72173401f87a905ea0054013804300fe43240ab8003023e19ec2f484cb08161db43b38759029215a4342806504e6035c178879f0e061ec4192809125121e0411d86c3114224a447c891302320d7c44886db073a1f2449b4091800200340ab8003007e1ea402185e90ece052417a85690a0617341ef855924263a54484407f801a0004265811f081600540ab8003001e08846e6898c808700fc000800d002a052402186a52546019400783550305019617d809c8087010c0008015004e00340ab8003067a19ec1dc803f072e1d9c3ac850301da164413983eb098a4bbc41b86c30fe20d7c29c83c91caa24d2021c001002a009c006833d0ace055c001867b07720e5c01f875905ea003c11083551d9e12ac446893b0862044c06f8496807f0054000800d02ae0bd401380030b72207c07d8c61022a0edc097800f04420e5c255808306aa24ea006c015000200fc006895300ca0d54007879d04e60304021870518c20074146404380ca003400a895306aa003c2c889510086000401f838d0006255c2b486f112f612045b8895525120c02032c00d002a254c03f800d000200fc2db838d000606b4177809102d50036000803f002a00340c14043807e005401380010fce040c431870707810036000800d0086000a006c03f000200340328401035a)))) (q (q (ReplayFast.packedGroup 6 0x1ee48ee902f025e47d406e847b0776193431f80cf05ba1e7c02f932507fe00dc0a88006805300340a48027005e00a43d3817108661f542368055052900a600b800d029200f402f86f50292003401e80d7019e035401785c1002e055c01387d508da4a8c3158029264a00dc022800f1e82159c02840458e861ea402f802704e6164434f835106921e4c0a885f3057e0a94045843722cd00f606b802f002e00340a480270c7a0cac34b8731008a217c3ea803d075e4a8c04e4045829209dc85b403d801e005c013863d06561a5c3988157005e159c06b80cf01aa17043158029001a052442f87d50df20ebc95180db006f12b401e402f802e190400b800d0292009c02f86f50faa0524006805f005e1e7c14d842b04bd00be01780d701aa005c0a4800d0e861ea40ab85c1004e0f3421585730716106c02384590a9a09f42d385490be6072c0a881b2805f005c0068149052a263c2158036802f000400a8989000600340a48027002e05bc22687b901ba1fcc01780830a2a0b74326863f0cf61314379402f800200340a4844d02de1ee43f980dd0f12009c40f80151312000c2e0802f11ba02dc0738115251900be001863f025e02dc1724017800226241938016803f154c9064017800205243ac80151312000c00685c1004e00bc23584310866011433887811216245448288cd00b2005c12a879f04e6003c49e88dd0fd623a400f804a80b3197485887d505ea000446e8ae91f7623fa022c1490b8211ac21887590006017c36d80350856106a01ac00100b100be00081490e521d6400a8003001a009c1cb86490a6600bc02f8c970db600d42b383af0ece267c40787f311d21ea4255907b127a1e3c1f5800e806b00040a48729001a017c32483970eb22624013833d217e181c574832b0c361a5c01a805b0f3e094c022870d05ea0fbc47f405b800209d4150829f011e17ea022c1930e16011c11487f2806b0524139868501861e4c22c8110805f000432481490e5200544c4800d006a09543cf813b04e601140008255002a2624001800d005e11dc262804b9e820e9a017c00104aa1924299801513120034013833d05ca0bf43ba832b0c3600bc3a58697074e04cc9d540458002197415092df0c3606ec46e870d003e0e9a01ac0010ce2192429983970eb200544c48003001a0524013801704e2197434b92df258604cc17f82bd05fa181c3ba87810c361d2c48685591fc2026471e807915d2158416d8516802f3d5c02d8016805f000400184c711ba2ea447f40179eb23c1200ac001131200340a480d501da0a5404b8037020217ea006c5c1002a065c0178ba5005e005400680170e76009c0a48295019e1ab40459128805f0004006803502ae01d44c44017800205240068157131200d43ac849f004e1a5c3cc80710eda20bc096400d800200544c48035001a127c0a48027005e038433b86970dae003c76b804508ee159c43080d5019e035c02584cb00d6147400b406b80022624028c02701b5005e23e876d025a074c384810b0146056400b404b8dae1a5c3c480bc808b0004017800d002a262476b86970f32167401a8027070e012c19e876d0a3a0254096402f800204cc01a87a9002a262400685c102920a5439480cf08aa00bc02286e30b4e014400082f5002a052414a80cf01aa1ca44c4800d004e38a40a881ab03d207ac8a7842302120ef2028c001006a1ea400a8149052a11542e081331312003402286e30b4e1ca4067802f064a1d6401387f3023e17942f485090f02242c482806f22ce0bc2022c5c1001a00d400a8149052a1ca40678455005e04cc3d4802722be169c2f9851d0e0606940d0801f0fe6029c12f874922d21afa017c00102661ea44c48027046e457c2d385f30d5a1ec40cf8ab6802b000401a87591312005418f840d000619ec01783270f0100be00a840b093e00bc18f404384ee0ca4282402f8002245446685670125005601a80430292005414285c1005e11c421885a30b2a4654117864b001a009c045802b1a0205d485f877500d61d2c02240438292005414285c1005e11c421985a308f2465411780350c96009c021811f09be15cc028823b0fe61d2c28281470fbe0542021c0010b82052400a8285005e11c421884790086142433889890866165403f80350c961d6424f8027001205440c680851166068c03b4085974a01c2021c015050a00bc23c8035093e010c00089890eb2021203bc7d5047640d403b40858ace0c9c0608780808717a4004402f800208bc00a828500fe00d432589890eb2003424f8149008602141d78519018a055c001867b25de24a405982f5029200bc2f4867700dd02ce000898904ae094c19380b2818b1d642b383270f0603060008915119a024e16088fe810b047c15c833d05ee0dac01781510ba606344248558805f459c0d9818b005d010e2288015050a01fc01a864b0b82149423b86ed023e137c15c82f702b2056c02187cd0fe501de3a5804d91821562021d21f0d2d00d6226878902de00d40ab840b0182047a01ac1490f7205bc0218001131205240b78027103e00342e080351c92237c0cb87b9004e1fcc39d864f025e090c3144035802a09d40008027103e1704118812f089a165c00a859d029240bc07d824323ba01341428679075e0e5c3dc878902de003424f85670fe6133485c873b22c2) (q (ReplayFast.packedGroup 6 0xb4c0b182c7012301fc03a406f82ba056c29283031b660df2010c21b05a602fc01c86b9049e190403790370faa04cc010808503a23112047c04f009201061468299001500ce018803304360044011801d0276090c12082d30a0e024405080a3016609d4144802b00be093c047815902b601042fe84670a7e17342a7854d014e32c2020c02b02ba4154020817700e902ce05f8039056202ac3d085f7026a3432051c01104a2017c2348289254e0ac2050c01d0276086c12182d30a0e09040088295051a09d41398299001609340478c45063602844b2817f0ca9028603a81490081023e042861b110a0c1403a403180660044011801d0486090401882a3052e02fc1468039009e1ae421a808f039a02c40508297017e174c81d40a18436090c195408f809e007409d821b05a6141c2e9802b0872072c04780a10a420492050c6b90556026e9708dac811f14943b580b280630044011801d0276086c12182d30176026c3a7808f009e0124018408f8482086c00e802b0172453c23b808e813702ec12180110046007409d821b05a6024435180a101360124126831b0109026e00e8011004604ec10d824305a6024405080bb0482028c04780b9009e00c61468299013600c205cc21b098207a405c40bb820e09d415840b98436120c08082990bee0a32047c21b003a00e419782750532023a051c6a30022008c00e80a3049e0214029831b0d7209d401c40a38d460044011801d0276086c12182d30a0e174c02f80a30596004c0e584570d71028e00e832d04c9028612085d30436008c223875700ea150c2ab855306160c1c1278053049a017c1e9804709621ae2048c21b0022008c195403384360044011801d02760d7c0198243012201ac18b86a28067090c1af821b0022008c00e813b05a60244120800504e60d2418b82c900660a32048c3290e69008e322863f00bd008628180ba8023008400881f10602047c2e6837106d60074982813b04be099401180c500c6191403a82d30b760cac28380a1051a02441398297014617a410081a1000a091444240a1809e17dc056840680df147c2908084804300441b8836b003a0084950801d004209dc037801106e20dac12f80a10146191406240a3843a03a2050c02100220dac1b8801d04be0a5c139806f018a0d8c144809a804301bc008837106d6007405080210146083c2e78709253a09fc14680bf0c8a013c28192e1017102fe13f8b630519028e397827e80430074050806f00220dc417b836b04fe0a34322804f0146121c13285f700423f5410787391c3606840a8861500c60382051c01d014502e6195811c814728ac14640a188b611740ff406f80de004418f837106d60ae400e929d04be02843248155017e415428f80c104fe0a6c05187a908a6459c05c40c181421924008831f003a0dac037837104be02fc82a929d01821a7433487d4818300440378371014210443d79105000502fe0278090814300441b8806300220dac00e837104ca097c037841100060bdc03a80910aee0284060827e814301d47498b63009e457c8a88167275604cc81b4091840e0a32037c01d02860a54008841100de1914146861905060dc41b587f30652097c14d829709ad01be00e801106d60dc40a1813d052a0a0c146825f05360f04139829700dd004600e80910022031c0a18145027a065c1468283052a191405083b300a609cc05f839b0e72097c14b833b00df0d8c03740bf82860a540508053002619141d98283027a170c2df80db206e02fc0e985a120d6038206dc7af20e5031e00e8197018e024420983b30a220312063c091003a036c02783b90c42104a042c807061a01d2008c01d032e0214076801d0022013c02480e6802303b400880c7003a028406283ad0a06450c050821d052a050412f856d0e463efc68688bd0055021600e80030cf6038c07a86b9228618943248e63010a3afa07ac0e30122028406b803e81db0074076804f051903b6050827e81cf0e6c2c440e38092013c048801d032e051c20981050b85038603a88db1185037e3f980d702dd004600880de818f031c02980df8142007406d80cb0529036e05080c4818f014c05080c7003a1fba063c0530142031c062c01d032e0312063c053014211dc00e80c708ba22240a083ad0d720f9413286090a6244a40bb8e9300e9031e02980a10187007414a40a18c8a049a037cee11bfa388c7b68da7014201ba048c01d018e000c0cb868d0122031414a827f01a2124c0a180c2812300740cb86450d720ecc009804f00a60a343ff93a1031201d40488ed681af192423686b90ee2001a063c01d02ae069c10280c5852a09fc02780ae8187097c060c29b121100ee172803a817b0bc418140b3839606440b18fb706ea3d02053c5d30b2a054406a846e803b08b4003801c81330dcc0014095808a129c02840938fa20df2045c39521410216175805a810707540014001800212f203fc0010bf501e600083f280ef00041b4407580022622038c00112fd01be00080c680d700044ba405b80020d7202cc0010bbd0156000895a80a3000449e404b800223fa022c00111e500f60008ae8805f00044744029800222b200bc1e507c20cd41998ef68017002c018400d845215a41d74007802e001c00681490d021bec02f4007802e055c00685c10292009c014881f089a) (ReplayFast.packedGroup 6 0x4e0d680ff004e0024017800d805247240254009809e031c3bb809a800f00bc01480eb0095000e0a485c1000e0054001800900be003411688d904ba097c01f8013035607d2009c149000600340098015000e002411687b9007e0b5426285091efe3dec772862f00b500360068149002a002402f86db000617042e4800700261d641bf83950e1219a4333801b08d611f4018801d006a0c94116825c803b08a41d5401b8292002400386df01ae018a006c149000e08b420240098b92001c004865d001a03c41ca400d829217042e480150f7e09e428a4009802a001c2e4814900061704004846b086647741ca822d0eb20b5400982e5098a2964006805b1dd21c54101400d802a052452c800705aa10ec0348f231e4a3b34348867d0421000e21f8485002a052400680cf000e1b7c2e480130036017c06f804d00920e54001832b00c2037406a82dd07fe00da00dc007045a0524202803b029217240038015000609e4195401580360074003801508c6047c431808901b1006e00d8007045a00542e48463080a019a00ec007045a00542f885c908c61154009806f0996101400e860503a6008c021803081131724003801301ce00bc3c780b680d33c747658f1f276a18cc441406780d2022200dc01508c6001c11684050b92007400d806681130cb400a8463000e08b420285c9002202a41ca864f07d9019e00a8463000e08b420285c9003a0cb4054401b85ca005423184550026006c03381d301c501a601d806901110076387801c800b0cc4002403f8e1e00fa001c08b000503a60e18002816b02d400140e78236000a071c70f0779006600c800280cb1c3c107400f80ca003a04ec09d001d0386188800281bf4c9400140898112000a06dc7270005015e387805681ab1bac001408d811a000a069c385001d031e007820d00050316198836280ff0cc403f40c38dde000a03bc70f00ed03060fd8002817f188400140bd834e000a05dd079001d02e60fb800e80e31c3c038406b866201aa059cb67001d02c61d8800e815f469400740ad91a6000a055c0031b7a003a053c7a5001d028e7cd800e81433e7c007409ba08a003a049d00f001d024633a800e811f19cc0074087a1ee000a042ccd5001d020663b800e80df1334001406d8f3a003a034c73b00050176396800280a71cac001404f8dfe000a026c6f50005012637d800280771a0400140398d0e000a019c2c5001d00c638787f280430dd4007401b80360082011c70903a6044c0a88ed48043005423183e5000e08b409d801d0cc613fa00ec007002a118c1ca803e80371a1c340873b07b6001a00ac1490db2001a009c0150292035436c400d818611ca005c151005900260088023003a04ec0058c5d10e20044011800b18ba008433a8031003a0ab415980330012003400d801300a613fc03a82cb1c91006e82a83af05ca1452006c01d0276003400d9055075e16e417281c106ae001a00dc011003a013c14a814907660bfc3d786f0801b0074006804f00a60a540a483b305ca190430d87f31dae0e5403a400da0aa0ebc172864105a61fcc3a686968013007409d80110046002c62e80310036002400980390d72003201cc0d70679003617287d4801300c4010801d02760044011800b055a317415986750066006c28c827500121734492800d0056013c0c44009856631741568039021a034c380800901fa0cf401bc151006d00e6292927900ea406c03588848037008400e801100160ab462e82b30cea00c4019825b04ea006c839805301a61c0407e81a105de002419e8037806e00b2004c10d01a603f40a885f70011006e00e80110046008400582ad18ba19d401882750026006c84586b905fe026a00dc01b02ee057403a806b088d00ce02482bd04b21c5c06b84a90a1e01d2018c021003a097c02e868c801b140c036886d24260ca48b4400b8062174c01080110046007409d804d04be00cc027800b0072183423480cf08ce116414e8393087a00ec00686810fc2001c393881e801b000c01192df242617e400680de80770e4c2e982ff00760bf421181cb061d002e0268033009e007412f801100461ae4320800b055e040405585f68017000c1bd8275001617dc2fc80870fe50136034868d0a0601242e980110046007409d80390c1a2df419e82750726017412c804d2426100c16984890e961d4c3b092de80bb004402e40698092004401192fb20aa01760a4805e80630084008802300620174024808080bb007405f827300ba096a019c011003a0a54005828c8063008400e803104b600cc034803880670074018825b002200cc034c27300bb0cb4048403384be008c14682af009e02ac35c85f70c8204d4082800305de0172005c289053a002a018c68d003a00c40a4829480630044011801d027600c401c846908b209cc14e805f09320964019804d8a32146c0424033867a1834281837d0ba20ca403485490316484c02640318092004401186b9254e103c05782ae8043004400e808f00660a5c01c868d003a0044047803300620a8c008801d011e0a5c09d824304820044011801d00721ae421a80bf0a060a3410d8021015a032c058806f0b9a16dc492840706f2024a037c15102410086011821b05a600e435c8435017e0a3413f802b0042247c2aa806f01420b2405e40a18142164c3ea852c8143))) (q (ReplayFast.packedGroup 5 0x3343ac8781064e02c403a4019804a023c75182bb12e20c9c03a871d006602c2006c0090096073c462800d003202cc01340238ae206b40b585ed004610040284037808e004420e40178012004c00b8037045204140264027804e0142026c3010bda163c20b40498db6026a022c693005d000e7ce80428003000400180648087000c2fb404181de000201fc003083100ee08780008073000c02b8000806f00040018076806b161c00040318d360002015c0710001009e9eb8000804703cc00040218cd6000200ecccb0001006e8278000802f12dc000401589760002009c4bf0001002e39280008013000c02240018006002405a8045005e0004005801300a200540748083002e00a46fc88d6802f005410080150ae2021a00ac003008a02d40178001009616b47e980b50002009c09180288027000c05a802f0002002c04c804500f6012c2d68563002602cc03592688027000405a80068003000c004800100f60252005c00900260054028807b0326030c00540158026002400a80e10015005600180450026002400a892d119a0384844804a802b02d4017801521e2028a00ac0b5002e231400d86db0029006e017855b00331e3c09140178006012c0229089001100560018045009616b421280130ae602d401788c7112e43c40578021004a0244072867f0496005a009c00300120114009804b001646c44628905003200540284019816a00bc87880aa802b000c0228013009646c446289050012002c05a802f0036039487880ae80270294001807b00a2011400489251e520f5c01e40098006004c0228019009617142d6802300a200542128009005200ac0178101010a419400e806b0f1e06f4493852f24d100ae0098009088200a2004c003008a008c02880190096005402a80270aca4214462900d23fe0022013c1dd000d008e00183cf0032012c0228013005a12d404b84090326077a00ed0f10109006e09c8fc48033004c00c40158006006a009c013002a02f406c4017918e225c462889d1a6e4d8436d83c7073e0eac358839707b1005600a8097002d006e02284a300a1005e00e801b04be008c02080d10196005c05e839e802f097c0208013253a013c46c805d05360a9400b82c700d600ac0398290804700740a180be803b08b4009401b812e004c00d929d003a02b406a823924b9007600d8013017a017c0a186d88037004c00d8135050600ec060401b80360f9402984868037004c116803b007204ec1694015817a00541f2801302e6036c360401587ca005406580d10056090404b84ff0025005600980bd0db1004e001802701fe06b4009808d008a00bc01488110095) (q (ReplayFast.packedGroup 4 0xc01781cf000a231444e80490769001e003800d800600bc02a80d30a1a01fc03a4007800e012c001802f00aa003400780118ae610ac01b400f801200542d685dd119223542b28671059e0b948f8877f064e1d6403a8081045a04bc16980b905ae1a9c411400d8012012c00a85ad0bba232446a88c71fc2006c192832700ea415c116853b0079001e0258029000b00241b08b85039d000e0048003000a012c00a85ad0f86031404f400580061f0c0038201000a01648fe8003000e016441e892f1e0d001e00485bb0046004c2b8805500061e3c3e18007005601443e28425003a24ac29c88a3006a00a4439858b00e9001e00480071152222c48585710b7617b4008803b0602006c2b383250efe00c43ac88150079001e4918003801a02843e18017000e00340508017003216fc0168011102a01b45d2800f0b3205ec281802500464aec0018704802f005c01c401980121f0c006803d014200a401680190b76008c03c8b7100822354447885300a225341808075065a00c200cc0a1000d0036004800d035a004c02c80a300aa1f0c03c804116e2014446a803b003200cc03a9057003e00f4013856107861e143bf83250eb246bc021807c806701645b888d5064e07843c0401f80da00cc3b4809d0126029c2d185e9003d009e036805505ae) (ReplayFast.packedGroup 3 0x1000a000c1d4802e80030024006804b002a16b42b285dd1192235400087590efe00840074001801200140c6804b001a002c00a85ad0bba232446a8003005e1e5c00387bf0b7e00f44a68075100a1b040b280c90ae610ac1f3803f000203fa005c005000600bc1bd8009009600542d685dd0d62001c02888cb11f60154001802f0c3217fc1948797001a1f8c36d88770016003e3388010801b00241e385530aaa012c00a8005000600bc0e788c5113a001c028842508fe0ed407286db06f648cc3f14007800a000c0224005801a012c00385530052000c017800f00a2001405d400f80960f1c2a980290012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38954 : (runProg 6 (evenMask 217) (s38954,get4 s38954 0) p38954).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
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
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 33] [40] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 54] [40] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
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
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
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
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h22 h27 h30 h32 h60 h64 h76 h78 h84 h87 h88 h91 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u60 (R u43 (R u27 Z3009 27) 43) 60)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s38954 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3323,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u76 Z810 76),(R Z4567 u32 32),(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1866,(R Z5761 u32 32),Z1866,Z1866⟩,⟨(R u49 Z2500 49),(R Z7021 u64 64),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3620,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u87 Z1083 87),Z4858,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2020,Z6112,Z2020,Z2020⟩,⟨(R u84 Z2661 84),(R (R Z7337 u16 16) u88 88),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u87 Z334 87),Z3833,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1349,(R Z5171 u78 78),Z1349,Z1349⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6472 u88 88),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u87 Z2823 87),(R Z7644 u88 88),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R Z510 u78 78),Z4209,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1661,(R Z5463 u22 22),Z1661,Z1661⟩,⟨(R u45 Z2308 45),(R Z6777 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R (R u60 (R Z3074 u59 59) 60) u64 64),(R Z7836 u64 64),(R (R u60 (R Z3074 u59 59) 60) u64 64),(R (R u60 (R Z3074 u59 59) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3403,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z883,Z4608,Z883,Z883⟩,⟨Z1889,Z5806,Z1889,Z1889⟩,⟨(R u113 Z2520 113),(R (R Z7117 u64 64) u88 88),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3683,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1190 87),(R Z5060 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2050,Z6216,Z2050,Z2050⟩,⟨(R u113 Z2713 113),(R Z7371 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z360,Z3875,Z360,Z360⟩,⟨(R (R u27 Z1385 27) u59 59),(R Z5217 u22 22),(R (R u27 Z1385 27) u59 59),(R (R u27 Z1385 27) u59 59)⟩,⟨Z2199,Z6612,Z2199,Z2199⟩,⟨Z2856,(R Z7673 u88 88),Z2856,Z2856⟩⟩,⟨⟨(R u76 Z603 76),Z4252,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1746,(R Z5499 u22 22),Z1746,Z1746⟩,⟨(R u109 Z2325 109),Z6858,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u109 Z3145 109)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3489,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 (R u84 Z968 84) 87),(R Z4751 u78 78),(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,⟨Z1961,Z5972,Z1961,Z1961⟩,⟨(R u113 Z2552 113),(R (R Z7237 u64 64) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z256,Z3739,Z256,Z256⟩,⟨Z1279,(R (R Z5098 u22 22) u78 78),Z1279,Z1279⟩,⟨Z2066,Z6296,Z2066,Z2066⟩,⟨(R u126 Z2769 126),(R (R Z7391 u16 16) u64 64),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z392,(R Z4010 u32 32),Z392,Z392⟩,⟨Z1503,Z5262,Z1503,Z1503⟩,⟨(R u107 Z2228 107),Z6690,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z2890 u88 88),Z7695,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u45 Z625 45),Z4450,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1780,Z5638,Z1780,Z1780⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6911,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3550,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z1039 84),(R Z4800 u22 22),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1984,(R Z6040 u16 16),Z1984,Z1984⟩,⟨(R u113 Z2604 113),(R Z7301 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3800,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u30 Z1319 30),(R Z5147 u78 78),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2088,Z6388,Z2088,Z2088⟩,⟨Z2792,(R Z7467 u64 64),Z2792,Z2792⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4151 u32 32) u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u27 Z1584 27),Z5294,(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z6747 u64 64),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨(R u60 Z2961 60),Z7798,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R Z747 u16 16),Z4534,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1833,Z5731,Z1833,Z1833⟩,⟨Z2475,(R Z6945 u64 64),Z2475,Z2475⟩,Z3262⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3333,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u76 Z821 76),(R Z4571 u32 32),(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z1874,(R Z5767 u32 32),Z1874,Z1874⟩,⟨(R u113 Z2508 113),(R Z7026 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u84 Z173 84),Z3641,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1131,(R Z4862 u32 32),Z1131,Z1131⟩,⟨Z2028,Z6148,Z2028,Z2028⟩,⟨(R u84 Z2670 84),(R (R Z7341 u16 16) u88 88),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z341,Z3854,Z341,Z341⟩,⟨(R Z1356 u94 94),(R Z5179 u78 78),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6480 u88 88),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u87 Z2832 87),(R Z7648 u88 88),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u43 (R u27 Z532 27) 43),(R Z4216 u32 32),(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R Z1676 u88 88),(R (R Z5467 u22 22) u32 32),(R Z1676 u88 88),(R Z1676 u88 88)⟩,⟨(R u45 Z2312 45),Z6812,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3105,(R Z7841 u64 64),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3451,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z907 u20 20),Z4652,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u45 Z1899 45),Z5827,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u49 Z2524 49),(R Z7177 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3707,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u87 Z1194 87),(R Z5065 u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2054,(R Z6240 u16 16),Z2054,Z2054⟩,⟨(R u113 Z2720 113),(R Z7378 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z369,Z3883,Z369,Z369⟩,⟨(R u84 Z1450 84),(R Z5237 u32 32),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2203,(R Z6628 u64 64),Z2203,Z2203⟩,⟨(R Z2866 u64 64),(R (R Z7677 u64 64) u88 88),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u76 Z607 76),(R (R Z4332 u22 22) u32 32),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1755,Z5602,Z1755,Z1755⟩,⟨Z2329,Z6863,Z2329,Z2329⟩,(R u126 Z3185 126)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3496,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1018 84),(R Z4762 u78 78),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1966,Z6000,Z1966,Z1966⟩,⟨(R u113 Z2556 113),Z7246,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3760,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1299,(R Z5118 u78 78),Z1299,Z1299⟩,⟨Z2076,Z6312,Z2076,Z2076⟩,⟨Z2773,(R (R Z7397 u16 16) u64 64),Z2773,Z2773⟩⟩,⟨⟨Z401,Z4026,Z401,Z401⟩,⟨(R Z1513 u94 94),(R Z5268 u32 32),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2233 107),(R Z6708 u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z2916 u59 59),(R Z7726 u64 64),(R Z2916 u59 59),(R Z2916 u59 59)⟩⟩,⟨⟨(R u45 Z637 45),Z4466,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R u43 Z1789 43),Z5649,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6919 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3557,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1062,(R Z4806 u22 22),Z1062,Z1062⟩,⟨Z1988,Z6073,Z1988,Z1988⟩,⟨(R u113 Z2614 113),(R Z7313 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z304,Z3816,Z304,Z304⟩,⟨(R u30 Z1324 30),(R (R Z5151 u32 32) u78 78),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2092,Z6420,Z2092,Z2092⟩,⟨Z2804,Z7476,Z2804,Z2804⟩⟩,⟨⟨Z477,(R Z4164 u78 78),Z477,Z477⟩,⟨(R u87 Z1600 87),Z5302,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u107 Z2269 107),(R Z6764 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u126 Z2979 126),Z7808,(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z751,Z4551,Z751,Z751⟩,⟨Z1843,Z5738,Z1843,Z1843⟩,⟨Z2481,(R Z6976 u88 88),Z2481,Z2481⟩,(R u126 Z3294 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3353,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4575 u32 32),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1879,(R Z5773 u32 32),Z1879,Z1879⟩,⟨(R u113 Z2512 113),(R (R Z7056 u16 16) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u76 Z178 76),Z3656,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R (R Z1145 u88 88) u94 94),Z4870,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2038,(R Z6168 u64 64),Z2038,Z2038⟩,⟨(R u49 Z2682 49),(R Z7348 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u87 Z345 87),Z3861,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u27 Z1362 27),(R Z5189 u78 78),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2176,(R (R Z6492 u64 64) u88 88),Z2176,Z2176⟩,⟨Z2841,(R Z7661 u88 88),Z2841,Z2841⟩⟩,⟨⟨(R u107 Z551 107),Z4228,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5474 u22 22),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 Z2316 109),(R (R Z6828 u64 64) u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 Z3124 45),(R Z7848 u64 64),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3458,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z922 84),Z4674,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u109 Z1918 109),Z5849,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2528 49),Z7191,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3715,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z5072 u78 78),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2058,(R Z6262 u16 16),Z2058,Z2058⟩,⟨Z2734,(R Z7383 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R Z379 u16 16),(R Z3934 u32 32),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1466,Z5241,Z1466,Z1466⟩,⟨(R u43 Z2212 43),Z6660,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2871,(R (R Z7681 u64 64) u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u76 Z612 76),(R Z4355 u22 22),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1771,(R Z5608 u32 32),Z1771,Z1771⟩,⟨(R u45 Z2334 45),Z6871,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u126 Z3196 126)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3506,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1025 84),Z4771,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1970,Z6008,Z1970,Z1970⟩,⟨Z2575,(R Z7256 u64 64),Z2575,Z2575⟩⟩,⟨⟨Z285,Z3764,Z285,Z285⟩,⟨Z1305,(R Z5123 u78 78),Z1305,Z1305⟩,⟨Z2080,Z6332,Z2080,Z2080⟩,⟨(R u126 Z2777 126),Z7436,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R Z405 u88 88),Z4048,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R Z1517 u94 94),(R Z5272 u32 32),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2237 107),Z6721,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u113 Z2930 113),Z7751,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4514 u32 32),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u43 Z1802 43),(R Z5711 u32 32),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6925 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3241⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3578,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1067 u22 22),(R Z4828 u32 32),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1994,Z6084,Z1994,Z1994⟩,⟨Z2628,(R Z7321 u16 16),Z2628,Z2628⟩⟩,⟨⟨Z315,Z3821,Z315,Z315⟩,⟨Z1335,(R Z5157 u78 78),Z1335,Z1335⟩,⟨Z2096,Z6440,Z2096,Z2096⟩,⟨(R Z2813 u23 23),(R (R Z7511 u64 64) u88 88),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨Z484,(R Z4176 u78 78),Z484,Z484⟩,⟨(R u87 Z1607 87),(R (R Z5433 u22 22) u32 32),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u107 (R u76 Z2275 76) 107),(R Z6768 u16 16),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨(R u126 Z2991 126),(R Z7816 u64 64),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨Z764,(R Z4555 u32 32),Z764,Z764⟩,⟨Z1850,Z5746,Z1850,Z1850⟩,⟨Z2485,Z6994,Z2485,Z2485⟩,(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3375,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4587 u32 32),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1885,(R Z5779 u32 32),Z1885,Z1885⟩,⟨(R u113 Z2516 113),(R Z7066 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u76 Z185 76),Z3674,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u87 Z1186 87),Z4893,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2046,(R Z6188 u88 88),Z2046,Z2046⟩,⟨(R u49 Z2694 49),(R Z7356 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z354,Z3866,Z354,Z354⟩,⟨(R u27 Z1368 27),(R Z5213 u22 22),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2195,Z6540,Z2195,Z2195⟩,⟨Z2847,(R Z7665 u88 88),Z2847,Z2847⟩⟩,⟨⟨(R u76 Z594 76),Z4239,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1742,(R Z5489 u22 22),Z1742,Z1742⟩,⟨(R u109 Z2321 109),Z6842,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3464,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z927,Z4705,Z927,Z927⟩,⟨Z1939,Z5865,Z1939,Z1939⟩,⟨(R u49 Z2532 49),Z7200,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3721,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R (R Z1224 u20 20) u22 22) u23 23),(R (R Z5093 u22 22) u78 78),(R (R (R Z1224 u20 20) u22 22) u23 23),(R (R (R Z1224 u20 20) u22 22) u23 23)⟩,⟨Z2062,(R Z6276 u16 16),Z2062,Z2062⟩,⟨(R Z2757 u22 22),(R (R Z7387 u16 16) u64 64),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨Z384,(R Z3991 u22 22),Z384,Z384⟩,⟨(R u30 Z1471 30),(R Z5258 u32 32),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u43 Z2223 43),Z6676,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2880,(R (R Z7686 u64 64) u88 88),Z2880,Z2880⟩⟩,⟨⟨(R u76 Z616 76),(R Z4431 u32 32),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1775,(R Z5612 u32 32),Z1775,Z1775⟩,⟨(R u109 Z2357 109),(R Z6889 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u126 (R Z3206 u94 94) 126)⟩⟩,⟨⟨⟨Z88,Z3525,Z88,Z88⟩,⟨(R u84 Z1035 84),Z4778,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1976,Z6024,Z1976,Z1976⟩,⟨(R u49 Z2588 49),(R Z7292 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3771,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u30 Z1312 30),(R Z5140 u78 78),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2084,(R Z6356 u88 88),Z2084,Z2084⟩,⟨Z2783,Z7445,Z2783,Z2783⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4132 u22 22) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R u30 (R Z1541 u22 22) 30) u32 32) u62 62),Z5284,(R (R (R u30 (R Z1541 u22 22) 30) u32 32) u62 62),(R (R (R u30 (R Z1541 u22 22) 30) u32 32) u62 62)⟩,⟨(R u107 Z2241 107),(R Z6732 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2946,Z7756,Z2946,Z2946⟩⟩,⟨⟨(R u30 Z688 30),Z4524,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u107 Z1819 107),Z5720,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2457 u16 16),(R Z6929 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3252⟩⟩,⟨⟨⟨Z148,Z3599,Z148,Z148⟩,⟨Z1076,Z4837,Z1076,Z1076⟩,⟨Z2009,(R Z6097 u64 64),Z2009,Z2009⟩,⟨(R u60 Z2642 60),(R (R Z7332 u16 16) u88 88),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨Z330,Z3828,Z330,Z330⟩,⟨Z1342,(R Z5164 u78 78),Z1342,Z1342⟩,⟨Z2100,(R Z6456 u88 88),Z2100,Z2100⟩,⟨Z2819,(R Z7611 u64 64),Z2819,Z2819⟩⟩,⟨⟨(R u76 Z499 76),(R Z4196 u22 22),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1614,(R (R Z5454 u22 22) u32 32),Z1614,Z1614⟩,⟨(R u45 Z2300 45),(R Z6773 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u107 Z3042 107),(R Z7826 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z775,(R Z4562 u32 32),Z775,Z775⟩,⟨Z1859,(R Z5755 u32 32),Z1859,Z1859⟩,⟨(R u49 Z2495 49),(R Z7000 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3325,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z811,(R Z4568 u32 32),Z811,Z811⟩,⟨Z1867,(R Z5762 u32 32),Z1867,Z1867⟩,⟨(R u49 Z2505 49),Z7022,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z3632,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1093,(R Z4859 u32 32),Z1093,Z1093⟩,⟨Z2021,(R Z6124 u88 88),Z2021,Z2021⟩,⟨(R u84 Z2664 84),(R (R Z7338 u16 16) u88 88),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z335,Z3835,Z335,Z335⟩,⟨Z1353,(R Z5172 u78 78),Z1353,Z1353⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6474 u88 88),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u87 Z2828 87),(R Z7645 u88 88),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z512,Z4210,Z512,Z512⟩,⟨(R (R Z1672 u88 88) u94 94),(R (R Z5464 u22 22) u32 32),(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,⟨(R u45 Z2309 45),(R (R Z6778 u16 16) u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R (R u60 (R Z3075 u59 59) 60) u64 64),Z7837,(R (R u60 (R Z3075 u59 59) 60) u64 64),(R (R u60 (R Z3075 u59 59) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3405,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z904 u20 20) u22 22),Z4620,(R (R Z904 u20 20) u22 22),(R (R Z904 u20 20) u22 22)⟩,⟨Z1890,Z5810,Z1890,Z1890⟩,⟨(R u113 Z2521 113),(R Z7151 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3684,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1191 87),(R Z5062 u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2051,Z6220,Z2051,Z2051⟩,⟨(R u113 Z2714 113),(R Z7372 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z363,Z3880,Z363,Z363⟩,⟨(R (R u27 Z1386 27) u59 59),(R Z5218 u22 22),(R (R u27 Z1386 27) u59 59),(R (R u27 Z1386 27) u59 59)⟩,⟨Z2200,Z6616,Z2200,Z2200⟩,⟨Z2859,(R Z7674 u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u76 Z604 76),(R (R Z4329 u22 22) u32 32),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1748,(R Z5502 u22 22),Z1748,Z1748⟩,⟨(R u109 Z2326 109),Z6859,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u109 Z3147 109)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3491,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 (R u84 Z969 84) 87),(R (R Z4753 u22 22) u78 78),(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,⟨Z1962,Z5976,Z1962,Z1962⟩,⟨(R u113 Z2553 113),Z7238,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z258,Z3756,Z258,Z258⟩,⟨Z1286,(R (R Z5101 u22 22) u78 78),Z1286,Z1286⟩,⟨Z2067,Z6300,Z2067,Z2067⟩,⟨Z2770,(R Z7392 u16 16),Z2770,Z2770⟩⟩,⟨⟨Z394,(R Z4012 u32 32),Z394,Z394⟩,⟨Z1504,Z5263,Z1504,Z1504⟩,⟨(R u107 Z2229 107),Z6692,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z2892 u88 88),(R Z7696 u64 64),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u45 Z627 45),Z4452,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1781,Z5642,Z1781,Z1781⟩,⟨Z2382,(R Z6916 u64 64),Z2382,Z2382⟩,Z3211⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3551,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R u84 Z1040 84) u88 88),(R (R Z4803 u22 22) u32 32),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1985,Z6044,Z1985,Z1985⟩,⟨(R u113 Z2605 113),(R Z7302 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3810,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u30 Z1320 30),(R (R Z5148 u32 32) u78 78),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2089,Z6392,Z2089,Z2089⟩,⟨Z2793,Z7468,Z2793,Z2793⟩⟩,⟨⟨Z455,(R (R Z4152 u32 32) u78 78),Z455,Z455⟩,⟨(R u27 Z1585 27),Z5297,(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R u43 Z2247 43),(R Z6748 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u60 Z2962 60),Z7803,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z748 u16 16),Z4536,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1837,Z5732,Z1837,Z1837⟩,⟨Z2476,(R Z6958 u64 64),Z2476,Z2476⟩,Z3263⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3337,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u76 Z822 76),(R Z4572 u32 32),(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1875,(R Z5768 u32 32),Z1875,Z1875⟩,⟨(R u113 Z2509 113),(R Z7030 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),Z3652,(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨Z1140,(R Z4863 u32 32),Z1140,Z1140⟩,⟨Z2029,Z6152,Z2029,Z2029⟩,⟨(R u84 Z2673 84),(R (R (R Z7342 u16 16) u64 64) u88 88),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u87 Z342 87),Z3858,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R Z1358 u94 94),(R Z5182 u78 78),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2155,(R Z6482 u88 88),Z2155,Z2155⟩,⟨(R u87 Z2833 87),(R Z7649 u88 88),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),Z4220,(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R (R Z1677 u88 88) u94 94),(R (R Z5468 u22 22) u32 32),(R (R Z1677 u88 88) u94 94),(R (R Z1677 u88 88) u94 94)⟩,⟨(R u109 Z2313 109),(R Z6819 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 Z3117 45),Z7843,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3452,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z908 u22 22),Z4656,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u45 Z1904 45),Z5831,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u49 Z2525 49),(R Z7182 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3708,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z5067 u78 78),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2055,(R Z6244 u16 16),Z2055,Z2055⟩,⟨(R u113 Z2725 113),(R Z7379 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z372,Z3884,Z372,Z372⟩,⟨(R u76 Z1451 76),Z5238,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨Z2204,Z6640,Z2204,Z2204⟩,⟨Z2867,(R Z7678 u88 88),Z2867,Z2867⟩⟩,⟨⟨(R u76 Z608 76),(R Z4338 u22 22),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1768,Z5603,Z1768,Z1768⟩,⟨(R u45 Z2330 45),(R Z6868 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u126 Z3186 126)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3498,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1019 84),(R Z4763 u78 78),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1967,Z6005,Z1967,Z1967⟩,⟨(R u113 Z2557 113),(R Z7247 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z276,Z3761,Z276,Z276⟩,⟨(R Z1301 u91 91),(R Z5119 u78 78),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨Z2077,Z6320,Z2077,Z2077⟩,⟨(R u126 Z2774 126),(R Z7427 u88 88),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨(R Z402 u88 88),Z4028,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1514 u94 94),(R Z5269 u32 32),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2234 107),Z6713,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u113 Z2921 113),Z7746,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u109 Z657 109),Z4467,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u43 Z1792 43),(R Z5708 u32 32),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6920 u16 16) u88 88),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R Z3237 u59 59)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3572,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1063 u22 22) u23 23),(R Z4807 u22 22),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z1990,Z6076,Z1990,Z1990⟩,⟨(R u113 Z2616 113),(R Z7314 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z305,Z3817,Z305,Z305⟩,⟨(R u30 Z1325 30),(R (R Z5152 u32 32) u78 78),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2093,Z6424,Z2093,Z2093⟩,⟨(R Z2809 u23 23),Z7477,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z478,(R Z4166 u78 78),Z478,Z478⟩,⟨Z1601,Z5306,Z1601,Z1601⟩,⟨(R u107 Z2270 107),(R Z6765 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2982,Z7809,Z2982,Z2982⟩⟩,⟨⟨Z752,Z4552,Z752,Z752⟩,⟨Z1844,Z5739,Z1844,Z1844⟩,⟨Z2482,(R (R Z6981 u64 64) u88 88),Z2482,Z2482⟩,Z3299⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3357,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4576 u32 32),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1880,(R Z5774 u32 32),Z1880,Z1880⟩,⟨(R u113 Z2513 113),(R Z7057 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z3665,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R Z1146 u94 94),Z4875,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2041,(R Z6172 u16 16),Z2041,Z2041⟩,⟨(R u49 Z2686 49),(R Z7351 u16 16),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R u87 Z346 87),Z3862,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u27 Z1363 27),(R Z5209 u22 22),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2177,Z6504,Z2177,Z2177⟩,⟨Z2843,(R Z7662 u88 88),Z2843,Z2843⟩⟩,⟨⟨(R u107 Z556 107),Z4232,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5476 u22 22),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 Z2317 109),Z6829,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u45 Z3125 45),(R Z7850 u64 64),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3460,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z923 84),Z4675,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u109 Z1924 109),Z5853,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2529 49),Z7192,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3716,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R u87 Z1199 87) u88 88),(R (R Z5089 u22 22) u78 78),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2059,(R Z6264 u16 16),Z2059,Z2059⟩,⟨Z2737,(R Z7384 u16 16),Z2737,Z2737⟩⟩,⟨⟨Z380,(R Z3980 u78 78),Z380,Z380⟩,⟨(R u30 Z1467 30),Z5242,(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u43 Z2214 43),Z6664,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2874,(R Z7682 u88 88),Z2874,Z2874⟩⟩,⟨⟨(R u76 Z613 76),(R Z4368 u22 22),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1772,(R Z5609 u32 32),Z1772,Z1772⟩,⟨(R u45 Z2336 45),Z6872,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u126 Z3198 126)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3517,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1029 84),Z4773,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1972,Z6012,Z1972,Z1972⟩,⟨(R u49 Z2576 49),Z7266,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z286,Z3765,Z286,Z286⟩,⟨(R Z1306 u91 91),(R Z5126 u78 78),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨Z2081,Z6336,Z2081,Z2081⟩,⟨(R u126 Z2778 126),Z7438,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z406,(R Z4122 u78 78),Z406,Z406⟩,⟨Z1518,(R Z5273 u32 32),Z1518,Z1518⟩,⟨(R u107 Z2238 107),Z6723,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u113 Z2934 113),(R Z7753 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4515 u32 32),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u43 Z1804 43),(R Z5712 u32 32),(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6926 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3242⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3579,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1070 87),Z4832,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1995,Z6089,Z1995,Z1995⟩,⟨(R u60 Z2633 60),(R Z7324 u16 16),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z318,Z3823,Z318,Z318⟩,⟨Z1336,(R Z5159 u78 78),Z1336,Z1336⟩,⟨Z2097,Z6444,Z2097,Z2097⟩,⟨Z2815,(R Z7545 u64 64),Z2815,Z2815⟩⟩,⟨⟨(R u76 Z488 76),(R Z4188 u78 78),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1608,(R Z5438 u22 22),Z1608,Z1608⟩,⟨(R u107 (R u76 Z2277 76) 107),(R Z6769 u16 16),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨Z2992,Z7818,Z2992,Z2992⟩⟩,⟨⟨Z772,(R Z4556 u32 32),Z772,Z772⟩,⟨Z1853,Z5749,Z1853,Z1853⟩,⟨(R u49 Z2490 49),Z6995,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3395,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4588 u32 32),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1886,(R Z5782 u32 32),Z1886,Z1886⟩,⟨(R u113 Z2517 113),(R (R Z7067 u16 16) u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u84 Z186 84),Z3675,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u87 Z1187 87),Z4897,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2047,Z6190,Z2047,Z2047⟩,⟨(R u49 Z2700 49),(R Z7358 u16 16),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z356,Z3868,Z356,Z356⟩,⟨(R u27 Z1371 27),(R Z5214 u22 22),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2196,Z6560,Z2196,Z2196⟩,⟨Z2850,(R (R Z7666 u64 64) u88 88),Z2850,Z2850⟩⟩,⟨⟨(R u76 Z596 76),Z4240,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1743,(R Z5493 u22 22),Z1743,Z1743⟩,⟨(R u109 Z2322 109),Z6846,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3465,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z934,Z4707,Z934,Z934⟩,⟨Z1943,Z5956,Z1943,Z1943⟩,⟨(R u113 Z2549 113),(R Z7201 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3722,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1254,(R (R Z5094 u22 22) u78 78),Z1254,Z1254⟩,⟨Z2063,(R Z6284 u16 16),Z2063,Z2063⟩,⟨(R (R Z2759 u22 22) u62 62),(R Z7388 u16 16),(R (R Z2759 u22 22) u62 62),(R (R Z2759 u22 22) u62 62)⟩⟩,⟨⟨Z386,Z3997,Z386,Z386⟩,⟨(R u30 Z1474 30),Z5259,(R u30 Z1474 30),(R u30 Z1474 30)⟩,⟨(R (R u43 Z2225 43) u59 59),Z6678,(R (R u43 Z2225 43) u59 59),(R (R u43 Z2225 43) u59 59)⟩,⟨Z2883,(R (R Z7687 u64 64) u88 88),Z2883,Z2883⟩⟩,⟨⟨(R u76 Z617 76),(R Z4432 u32 32),(R u76 Z617 76),(R u76 Z617 76)⟩,⟨Z1776,(R Z5613 u32 32),Z1776,Z1776⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6893,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,(R u126 (R Z3207 u94 94) 126)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3545,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R u84 Z1036 84) u88 88),Z4779,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1981,(R Z6028 u64 64),Z1981,Z1981⟩,⟨(R u49 Z2591 49),(R (R Z7295 u16 16) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3773,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u30 Z1313 30),(R Z5142 u78 78),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2085,Z6376,Z2085,Z2085⟩,⟨Z2787,Z7451,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z437 65),(R Z4148 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R (R u30 (R Z1543 u22 22) 30) u32 32) u62 62),Z5286,(R (R (R u30 (R Z1543 u22 22) 30) u32 32) u62 62),(R (R (R u30 (R Z1543 u22 22) 30) u32 32) u62 62)⟩,⟨Z2242,(R Z6736 u88 88),Z2242,Z2242⟩,⟨(R u60 Z2949 60),Z7759,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R Z693 u16 16),Z4528,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u107 Z1827 107),Z5724,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6930 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3258⟩⟩,⟨⟨⟨Z154,Z3601,Z154,Z154⟩,⟨Z1077,(R Z4849 u32 32),Z1077,Z1077⟩,⟨Z2015,(R Z6100 u64 64),Z2015,Z2015⟩,⟨(R u60 Z2645 60),(R (R Z7333 u16 16) u88 88),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z331,Z3829,Z331,Z331⟩,⟨Z1343,(R Z5166 u78 78),Z1343,Z1343⟩,⟨Z2101,(R Z6464 u88 88),Z2101,Z2101⟩,⟨(R u87 Z2820 87),(R Z7633 u88 88),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u76 Z500 76),Z4201,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u87 Z1618 87),(R Z5457 u22 22),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 Z2301 45),(R Z6774 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z3047 u91 91) u124 124),Z7833,(R (R Z3047 u91 91) u124 124),(R (R Z3047 u91 91) u124 124)⟩⟩,⟨⟨Z776,(R Z4564 u32 32),Z776,Z776⟩,⟨Z1862,(R Z5756 u32 32),Z1862,Z1862⟩,⟨(R u49 Z2496 49),Z7010,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3327,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z812,(R Z4569 u32 32),Z812,Z812⟩,⟨Z1869,(R Z5763 u32 32),Z1869,Z1869⟩,⟨(R u113 Z2506 113),Z7024,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z3635,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1127,(R Z4860 u32 32),Z1127,Z1127⟩,⟨Z2022,Z6140,Z2022,Z2022⟩,⟨Z2666,(R (R Z7339 u16 16) u88 88),Z2666,Z2666⟩⟩,⟨⟨(R u87 Z336 87),Z3842,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R Z1354 u94 94),(R Z5177 u78 78),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6476 u88 88),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2830,(R Z7646 u88 88),Z2830,Z2830⟩⟩,⟨⟨(R u43 (R u27 Z528 27) 43),Z4212,(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,⟨(R (R Z1673 u88 88) u94 94),(R (R Z5465 u22 22) u32 32),(R (R Z1673 u88 88) u94 94),(R (R Z1673 u88 88) u94 94)⟩,⟨(R u45 Z2310 45),Z6787,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R (R u60 (R Z3077 u59 59) 60) u64 64),Z7838,(R (R u60 (R Z3077 u59 59) 60) u64 64),(R (R u60 (R Z3077 u59 59) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3412,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z905 u20 20) u22 22),Z4632,(R (R Z905 u20 20) u22 22),(R (R Z905 u20 20) u22 22)⟩,⟨(R u45 Z1892 45),Z5818,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2522,Z7152,Z2522,Z2522⟩⟩,⟨⟨(R u1 Z206 1),Z3686,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1192 87),(R (R Z5063 u32 32) u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2052,(R Z6232 u64 64),Z2052,Z2052⟩,⟨(R u113 Z2718 113),(R (R Z7376 u16 16) u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z365,Z3881,Z365,Z365⟩,⟨Z1413,(R Z5221 u22 22),Z1413,Z1413⟩,⟨Z2201,Z6620,Z2201,Z2201⟩,⟨(R Z2861 u64 64),(R Z7675 u88 88),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z4330 u22 22) u32 32),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1749,(R Z5505 u22 22),Z1749,Z1749⟩,⟨(R u109 Z2327 109),Z6860,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u109 Z3150 109)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3493,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z981 87),(R Z4755 u78 78),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1964,Z5980,Z1964,Z1964⟩,⟨(R u113 Z2554 113),Z7240,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z262,Z3758,Z262,Z262⟩,⟨Z1287,(R Z5116 u78 78),Z1287,Z1287⟩,⟨Z2068,(R Z6304 u88 88),Z2068,Z2068⟩,⟨(R u126 Z2771 126),(R (R Z7394 u16 16) u64 64),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z397,Z4016,Z397,Z397⟩,⟨Z1509,Z5264,Z1509,Z1509⟩,⟨(R u107 Z2230 107),Z6696,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2893,Z7710,Z2893,Z2893⟩⟩,⟨⟨(R u45 Z628 45),Z4455,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1782,Z5643,Z1782,Z1782⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6917 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3553,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R u84 Z1041 84) u88 88),(R Z4804 u22 22),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1986,Z6048,Z1986,Z1986⟩,⟨(R u113 Z2612 113),(R Z7305 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z300,Z3811,Z300,Z300⟩,⟨Z1321,(R (R Z5149 u32 32) u78 78),Z1321,Z1321⟩,⟨Z2090,(R Z6400 u64 64),Z2090,Z2090⟩,⟨Z2795,Z7474,Z2795,Z2795⟩⟩,⟨⟨Z459,(R Z4156 u78 78),Z459,Z459⟩,⟨Z1588,Z5298,Z1588,Z1588⟩,⟨(R u60 (R u43 Z2248 43) 60),Z6758,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨(R Z2971 u62 62),Z7804,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R Z749 u16 16),Z4540,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1838,Z5733,Z1838,Z1838⟩,⟨Z2478,(R Z6970 u64 64),Z2478,Z2478⟩,(R u126 Z3292 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3351,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z823,(R Z4573 u32 32),Z823,Z823⟩,⟨Z1876,(R Z5769 u32 32),Z1876,Z1876⟩,⟨(R u113 Z2510 113),(R Z7035 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u76 Z176 76),Z3653,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R (R Z1142 u88 88) u94 94),(R Z4864 u32 32),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2032,Z6156,Z2032,Z2032⟩,⟨(R Z2675 u124 124),(R Z7345 u16 16),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u87 Z343 87),Z3859,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R Z1359 u94 94),(R Z5183 u78 78),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2174,(R Z6484 u88 88),Z2174,Z2174⟩,⟨Z2834,(R Z7650 u88 88),Z2834,Z2834⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),Z4221,(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨Z1678,(R (R Z5469 u22 22) u32 32),Z1678,Z1678⟩,⟨(R u109 Z2314 109),(R Z6821 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 Z3119 45),(R Z7845 u64 64),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨Z35,Z3454,Z35,Z35⟩,⟨(R u84 Z920 84),Z4672,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u45 Z1905 45),Z5843,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u49 Z2526 49),(R Z7183 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3710,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R u87 Z1196 87) u88 88),(R Z5068 u78 78),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2056,(R (R Z6246 u16 16) u88 88),Z2056,Z2056⟩,⟨(R u113 Z2726 113),(R Z7380 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3885,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u84 (R u76 Z1453 76) 84),Z5239,(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨Z2206,Z6648,Z2206,Z2206⟩,⟨Z2868,(R Z7679 u88 88),Z2868,Z2868⟩⟩,⟨⟨(R u76 Z609 76),(R Z4350 u22 22),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1769,Z5604,Z1769,Z1769⟩,⟨(R u45 Z2331 45),Z6869,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u126 Z3189 126)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3500,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1023 84),(R Z4767 u78 78),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1968,Z6006,Z1968,Z1968⟩,⟨(R u113 Z2558 113),Z7252,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z277,Z3762,Z277,Z277⟩,⟨(R Z1302 u91 91),(R Z5120 u78 78),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨Z2078,Z6328,Z2078,Z2078⟩,⟨(R u126 Z2775 126),(R Z7428 u88 88),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R Z403 u88 88),Z4032,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R Z1515 u94 94),(R Z5270 u32 32),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2235 107),(R Z6715 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u113 Z2924 113),Z7748,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u109 Z659 109),Z4468,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u43 Z1793 43),(R Z5709 u32 32),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6922 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3238⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3574,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1064 u22 22) u23 23),(R Z4808 u22 22),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z1991,Z6078,Z1991,Z1991⟩,⟨(R u113 Z2617 113),(R Z7315 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z307,Z3818,Z307,Z307⟩,⟨(R u30 Z1326 30),(R (R Z5153 u32 32) u78 78),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2094,Z6428,Z2094,Z2094⟩,⟨(R Z2810 u23 23),(R Z7478 u64 64),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R Z480 u12 12),(R Z4168 u78 78),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1602,Z5309,Z1602,Z1602⟩,⟨(R u107 (R u76 Z2272 76) 107),(R Z6766 u16 16),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨(R u126 Z2989 126),(R Z7811 u64 64),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z753,(R Z4553 u32 32),Z753,Z753⟩,⟨Z1847,Z5742,Z1847,Z1847⟩,⟨Z2483,Z6986,Z2483,Z2483⟩,(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3359,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4585 u32 32),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1882,(R Z5775 u32 32),Z1882,Z1882⟩,⟨(R u113 Z2514 113),(R Z7062 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3671,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R (R Z1147 u88 88) u94 94),Z4883,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2043,Z6174,Z2043,Z2043⟩,⟨(R u49 Z2688 49),(R (R Z7352 u16 16) u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z348,Z3863,Z348,Z348⟩,⟨(R u27 Z1365 27),(R Z5211 u22 22),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2178,Z6508,Z2178,Z2178⟩,⟨Z2844,(R Z7663 u88 88),Z2844,Z2844⟩⟩,⟨⟨(R u76 Z592 76),Z4236,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5484 u22 22),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 Z2319 109),Z6833,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3127 u62 62)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3462,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z924 84),Z4676,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u109 Z1925 109),Z5856,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2530 49),Z7194,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3718,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R (R (R Z1222 u20 20) u22 22) u23 23) u32 32),(R (R Z5091 u22 22) u78 78),(R (R (R (R Z1222 u20 20) u22 22) u23 23) u32 32),(R (R (R (R Z1222 u20 20) u22 22) u23 23) u32 32)⟩,⟨Z2060,(R Z6270 u16 16),Z2060,Z2060⟩,⟨Z2746,(R Z7385 u16 16),Z2746,Z2746⟩⟩,⟨⟨Z381,Z3982,Z381,Z381⟩,⟨(R u30 Z1468 30),Z5243,(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u43 Z2216 43),(R Z6672 u64 64),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2877,(R Z7683 u88 88),Z2877,Z2877⟩⟩,⟨⟨(R u76 Z614 76),(R Z4429 u32 32),(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1773,(R Z5610 u32 32),Z1773,Z1773⟩,⟨(R u45 Z2338 45),(R Z6873 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u126 Z3201 126)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3519,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1030 84),(R Z4774 u32 32),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1973,Z6016,Z1973,Z1973⟩,⟨(R u49 Z2579 49),Z7281,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z289,Z3767,Z289,Z289⟩,⟨Z1307,(R (R Z5138 u32 32) u78 78),Z1307,Z1307⟩,⟨Z2082,Z6340,Z2082,Z2082⟩,⟨Z2779,Z7442,Z2779,Z2779⟩⟩,⟨⟨(R u1 Z414 1),(R Z4124 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u30 Z1525 30),(R Z5276 u32 32),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u107 Z2239 107),Z6725,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u113 Z2937 113),Z7754,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z665 u78 78),(R Z4516 u32 32),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u107 Z1815 107),(R Z5713 u32 32),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2435,(R Z6927 u16 16),Z2435,Z2435⟩,Z3244⟩⟩,⟨⟨⟨Z139,Z3591,Z139,Z139⟩,⟨(R u87 Z1071 87),Z4833,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1996,Z6092,Z1996,Z1996⟩,⟨(R u60 Z2636 60),(R Z7326 u16 16),(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨Z328,Z3825,Z328,Z328⟩,⟨Z1337,(R Z5160 u78 78),Z1337,Z1337⟩,⟨Z2098,(R Z6448 u64 64),Z2098,Z2098⟩,⟨(R u87 Z2817 87),(R (R Z7577 u64 64) u88 88),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4193 u22 22),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u87 Z1612 87),(R Z5439 u22 22),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 Z2298 45),(R Z6771 u16 16),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z2996 u124 124),Z7819,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z773,(R Z4558 u32 32),Z773,Z773⟩,⟨Z1856,(R Z5753 u32 32),Z1856,Z1856⟩,⟨(R u49 Z2491 49),Z6998,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3399,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4592,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1887,(R Z5785 u32 32),Z1887,Z1887⟩,⟨(R u113 Z2518 113),(R Z7110 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z3680,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u87 Z1188 87),Z4900,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2048,Z6208,Z2048,Z2048⟩,⟨(R u113 Z2708 113),(R Z7360 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z357,Z3869,Z357,Z357⟩,⟨(R (R u27 Z1383 27) u59 59),(R Z5215 u22 22),(R (R u27 Z1383 27) u59 59),(R (R u27 Z1383 27) u59 59)⟩,⟨Z2197,Z6604,Z2197,Z2197⟩,⟨Z2852,(R Z7669 u88 88),Z2852,Z2852⟩⟩,⟨⟨(R u76 Z597 76),Z4250,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1744,(R Z5494 u22 22),Z1744,Z1744⟩,⟨(R u109 Z2323 109),Z6856,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3467,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z936,Z4708,Z936,Z936⟩,⟨Z1950,Z5960,Z1950,Z1950⟩,⟨(R u113 Z2550 113),(R Z7227 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z247,Z3733,Z247,Z247⟩,⟨(R u27 Z1255 27),(R (R Z5095 u22 22) u78 78),(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨Z2064,(R (R Z6289 u16 16) u64 64),Z2064,Z2064⟩,⟨(R u126 Z2762 126),(R Z7389 u16 16),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z388,Z4008,Z388,Z388⟩,⟨(R u30 Z1475 30),Z5260,(R u30 Z1475 30),(R u30 Z1475 30)⟩,⟨(R u107 Z2226 107),Z6680,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z2888 u88 88),Z7691,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z618,Z4436,Z618,Z618⟩,⟨Z1778,(R Z5616 u32 32),Z1778,Z1778⟩,⟨(R u109 Z2360 109),Z6895,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u126 (R Z3208 u94 94) 126)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3546,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R u84 Z1037 84) u88 88),Z4780,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1982,Z6032,Z1982,Z1982⟩,⟨(R u113 Z2602 113),(R Z7296 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z296,Z3774,Z296,Z296⟩,⟨(R u30 Z1314 30),(R Z5143 u78 78),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2086,Z6380,Z2086,Z2086⟩,⟨Z2789,(R Z7452 u64 64),Z2789,Z2789⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4149 u32 32) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R u30 (R Z1545 u22 22) 30) u32 32) u62 62),Z5288,(R (R (R u30 (R Z1545 u22 22) 30) u32 32) u62 62),(R (R (R u30 (R Z1545 u22 22) 30) u32 32) u62 62)⟩,⟨(R u43 Z2243 43),Z6740,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u60 Z2950 60),Z7763,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z724,Z4530,Z724,Z724⟩,⟨(R u107 Z1828 107),Z5726,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6931 u16 16) u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3260⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3602,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1078,Z4853,Z1078,Z1078⟩,⟨Z2017,Z6104,Z2017,Z2017⟩,⟨(R Z2651 u20 20),(R (R Z7335 u16 16) u88 88),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u87 Z332 87),Z3830,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1347,(R Z5167 u78 78),Z1347,Z1347⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6466 u88 88),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2821,(R Z7635 u88 88),Z2821,Z2821⟩⟩,⟨⟨(R u76 Z501 76),Z4203,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R Z1621 u91 91),(R Z5458 u22 22),(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨(R u45 Z2306 45),(R Z6775 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u60 Z3067 60),Z7834,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u76 Z808 76),(R Z4565 u32 32),(R u76 Z808 76),(R u76 Z808 76)⟩,⟨Z1863,(R Z5757 u32 32),Z1863,Z1863⟩,⟨(R u49 Z2497 49),(R Z7015 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3328,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u76 Z820 76),(R Z4570 u32 32),(R u76 Z820 76),(R u76 Z820 76)⟩,⟨Z1870,(R Z5764 u32 32),Z1870,Z1870⟩,⟨(R u113 Z2507 113),Z7025,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u76 Z172 76),Z3639,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1128,(R Z4861 u32 32),Z1128,Z1128⟩,⟨Z2026,Z6144,Z2026,Z2026⟩,⟨(R u84 Z2667 84),(R (R Z7340 u16 16) u88 88),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u87 Z340 87),Z3847,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R Z1355 u94 94),(R Z5178 u78 78),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6478 u88 88),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u87 Z2831 87),(R Z7647 u88 88),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R Z4214 u32 32),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R (R Z1675 u88 88) u94 94),(R (R Z5466 u22 22) u32 32),(R (R Z1675 u88 88) u94 94),(R (R Z1675 u88 88) u94 94)⟩,⟨(R u45 Z2311 45),Z6800,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7839 u64 64),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3417,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z906 u20 20) u22 22),Z4636,(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨(R u45 Z1898 45),Z5823,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u49 Z2523 49),(R Z7173 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3688,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u87 Z1193 87),(R Z5064 u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2053,(R Z6236 u16 16),Z2053,Z2053⟩,⟨(R u113 Z2719 113),(R Z7377 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z366,Z3882,Z366,Z366⟩,⟨(R u60 (R u27 Z1417 27) 60),Z5236,(R u60 (R u27 Z1417 27) 60),(R u60 (R u27 Z1417 27) 60)⟩,⟨Z2202,Z6624,Z2202,Z2202⟩,⟨(R Z2865 u64 64),(R Z7676 u88 88),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u76 Z606 76),(R (R Z4331 u22 22) u32 32),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1754,(R Z5598 u32 32),Z1754,Z1754⟩,⟨(R u109 Z2328 109),(R Z6862 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u109 Z3151 109)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3495,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1017 84),(R (R Z4758 u32 32) u78 78),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1965,(R Z5984 u88 88),Z1965,Z1965⟩,⟨(R u113 Z2555 113),Z7242,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3759,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1290,(R (R Z5117 u32 32) u78 78),Z1290,Z1290⟩,⟨Z2069,Z6306,Z2069,Z2069⟩,⟨Z2772,(R (R Z7396 u16 16) u64 64),Z2772,Z2772⟩⟩,⟨⟨(R Z400 u88 88),Z4020,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1510,Z5267,Z1510,Z1510⟩,⟨(R u107 Z2232 107),(R Z6700 u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u49 Z2902 49),(R Z7711 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u45 Z634 45),Z4465,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1784,Z5646,Z1784,Z1784⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6918 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3555,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1042,(R Z4805 u22 22),Z1042,Z1042⟩,⟨Z1987,(R Z6056 u88 88),Z1987,Z1987⟩,⟨(R u113 Z2613 113),(R (R Z7308 u16 16) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z302,Z3813,Z302,Z302⟩,⟨Z1322,(R (R Z5150 u32 32) u78 78),Z1322,Z1322⟩,⟨Z2091,(R Z6404 u88 88),Z2091,Z2091⟩,⟨Z2801,Z7475,Z2801,Z2801⟩⟩,⟨⟨Z466,(R Z4160 u78 78),Z466,Z466⟩,⟨(R u27 Z1591 27),Z5299,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z6763 u64 64),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨(R u126 Z2978 126),(R Z7807 u64 64),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z750,Z4549,Z750,Z750⟩,⟨Z1841,Z5737,Z1841,Z1841⟩,⟨Z2480,(R Z6974 u88 88),Z2480,Z2480⟩,(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3352,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z827 u78 78),(R Z4574 u32 32),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1877,(R Z5770 u32 32),Z1877,Z1877⟩,⟨(R u113 Z2511 113),(R Z7036 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3654,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R (R Z1143 u88 88) u94 94),(R Z4867 u32 32),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2035,Z6160,Z2035,Z2035⟩,⟨Z2681,(R Z7347 u16 16),Z2681,Z2681⟩⟩,⟨⟨Z344,Z3860,Z344,Z344⟩,⟨(R u27 Z1361 27),(R Z5186 u78 78),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨Z2175,(R Z6488 u88 88),Z2175,Z2175⟩,⟨Z2840,(R (R Z7651 u64 64) u88 88),Z2840,Z2840⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z4224,(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5472 u22 22) u32 32),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 Z2315 109),(R Z6823 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 Z3121 45),(R Z7847 u64 64),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3455,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z921 84),Z4673,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1913,Z5846,Z1913,Z1913⟩,⟨(R u49 Z2527 49),(R Z7186 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3712,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z5069 u78 78),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2057,(R (R Z6248 u16 16) u88 88),Z2057,Z2057⟩,⟨Z2731,(R (R Z7382 u16 16) u64 64),Z2731,Z2731⟩⟩,⟨⟨(R Z377 u16 16),Z3886,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u84 (R u76 Z1456 76) 84),Z5240,(R u84 (R u76 Z1456 76) 84),(R u84 (R u76 Z1456 76) 84)⟩,⟨(R u43 Z2210 43),(R Z6652 u64 64),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2869,(R Z7680 u88 88),Z2869,Z2869⟩⟩,⟨⟨(R u76 Z610 76),(R Z4352 u22 22),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1770,Z5607,Z1770,Z1770⟩,⟨(R u45 Z2333 45),Z6870,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u126 Z3195 126)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3501,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1024 84),(R Z4769 u22 22),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1969,Z6007,Z1969,Z1969⟩,⟨Z2574,Z7255,Z2574,Z2574⟩⟩,⟨⟨Z283,Z3763,Z283,Z283⟩,⟨(R Z1304 u91 91),(R Z5122 u78 78),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2079,Z6330,Z2079,Z2079⟩,⟨Z2776,Z7434,Z2776,Z2776⟩⟩,⟨⟨(R Z404 u88 88),Z4036,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R Z1516 u94 94),(R Z5271 u32 32),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2236 107),(R Z6719 u88 88),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u113 Z2928 113),Z7750,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4513 u32 32),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u43 Z1801 43),(R Z5710 u32 32),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6924 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3239⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3575,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1065 u22 22) u23 23),(R Z4812 u22 22),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1993,Z6080,Z1993,Z1993⟩,⟨Z2626,(R (R Z7320 u16 16) u88 88),Z2626,Z2626⟩⟩,⟨⟨Z309,Z3820,Z309,Z309⟩,⟨Z1327,(R (R Z5156 u32 32) u78 78),Z1327,Z1327⟩,⟨Z2095,Z6432,Z2095,Z2095⟩,⟨(R Z2811 u23 23),(R Z7488 u64 64),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4172 u78 78),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u87 Z1606 87),(R Z5432 u22 22),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u107 Z2273 107),(R (R Z6767 u16 16) u88 88),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u126 Z2990 126),Z7812,(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z758,(R Z4554 u32 32),Z758,Z758⟩,⟨Z1849,Z5743,Z1849,Z1849⟩,⟨Z2484,(R Z6991 u64 64),Z2484,Z2484⟩,(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3373,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4586 u32 32),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1884,(R Z5778 u32 32),Z1884,Z1884⟩,⟨(R u113 Z2515 113),(R Z7065 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z3672,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u87 Z1185 87),Z4889,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2044,Z6184,Z2044,Z2044⟩,⟨(R u49 Z2693 49),(R Z7355 u16 16),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z353,Z3864,Z353,Z353⟩,⟨(R u27 Z1366 27),(R (R Z5212 u22 22) u32 32),(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨Z2179,Z6524,Z2179,Z2179⟩,⟨Z2846,(R Z7664 u88 88),Z2846,Z2846⟩⟩,⟨⟨(R u76 Z593 76),Z4237,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1731,(R Z5488 u22 22),Z1731,Z1731⟩,⟨(R u109 Z2320 109),(R Z6838 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3463,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z926,Z4696,Z926,Z926⟩,⟨(R u109 Z1931 109),Z5859,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2531 49),Z7196,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3719,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R (R (R Z1223 u20 20) u22 22) u23 23) u32 32),(R (R (R Z5092 u22 22) u32 32) u78 78),(R (R (R (R Z1223 u20 20) u22 22) u23 23) u32 32),(R (R (R (R Z1223 u20 20) u22 22) u23 23) u32 32)⟩,⟨Z2061,(R Z6272 u16 16),Z2061,Z2061⟩,⟨(R (R Z2756 u22 22) u62 62),(R Z7386 u16 16),(R (R Z2756 u22 22) u62 62),(R (R Z2756 u22 22) u62 62)⟩⟩,⟨⟨Z383,Z3984,Z383,Z383⟩,⟨(R u30 Z1470 30),Z5246,(R u30 Z1470 30),(R u30 Z1470 30)⟩,⟨(R u43 Z2218 43),Z6674,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2878,(R (R Z7684 u64 64) u88 88),Z2878,Z2878⟩⟩,⟨⟨(R u76 Z615 76),(R Z4430 u32 32),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1774,(R Z5611 u32 32),Z1774,Z1774⟩,⟨(R u109 Z2356 109),(R Z6885 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u126 Z3205 126)⟩⟩,⟨⟨⟨Z87,Z3521,Z87,Z87⟩,⟨(R u84 Z1031 84),Z4777,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1975,Z6020,Z1975,Z1975⟩,⟨(R u49 Z2587 49),(R Z7282 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z292,Z3769,Z292,Z292⟩,⟨(R u30 Z1308 30),(R Z5139 u78 78),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2083,(R Z6348 u64 64),Z2083,Z2083⟩,⟨(R u126 Z2780 126),(R Z7443 u64 64),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z429,(R (R Z4130 u22 22) u78 78),Z429,Z429⟩,⟨(R (R u30 (R Z1540 u22 22) 30) u32 32),Z5281,(R (R u30 (R Z1540 u22 22) 30) u32 32),(R (R u30 (R Z1540 u22 22) 30) u32 32)⟩,⟨(R u107 Z2240 107),(R Z6730 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2942,Z7755,Z2942,Z2942⟩⟩,⟨⟨(R u30 Z677 30),Z4520,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u107 Z1818 107),(R Z5716 u32 32),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2456 u64 64),(R Z6928 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3246⟩⟩,⟨⟨⟨Z141,Z3598,Z141,Z141⟩,⟨(R u87 Z1072 87),Z4834,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2006,Z6096,Z2006,Z2006⟩,⟨(R u60 Z2639 60),(R Z7327 u16 16),(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R u87 Z329 87),Z3826,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1341,(R Z5161 u78 78),Z1341,Z1341⟩,⟨Z2099,(R Z6452 u88 88),Z2099,Z2099⟩,⟨Z2818,(R Z7587 u64 64),Z2818,Z2818⟩⟩,⟨⟨Z495,(R Z4195 u22 22),Z495,Z495⟩,⟨(R u87 Z1613 87),(R Z5442 u22 22),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 Z2299 45),(R Z6772 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u107 Z3037 107),(R Z7822 u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z774,(R Z4560 u32 32),Z774,Z774⟩,⟨Z1858,(R Z5754 u32 32),Z1858,Z1858⟩,⟨(R u49 Z2492 49),Z6999,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3401,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4604,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1888,Z5797,Z1888,Z1888⟩,⟨(R u113 Z2519 113),(R Z7112 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z194,Z3682,Z194,Z194⟩,⟨(R u87 Z1189 87),(R (R Z5058 u22 22) u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2049,Z6214,Z2049,Z2049⟩,⟨(R u113 Z2712 113),(R (R Z7361 u16 16) u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z359,Z3870,Z359,Z359⟩,⟨(R (R u27 Z1384 27) u59 59),(R Z5216 u22 22),(R (R u27 Z1384 27) u59 59),(R (R u27 Z1384 27) u59 59)⟩,⟨Z2198,Z6608,Z2198,Z2198⟩,⟨Z2853,(R Z7670 u88 88),Z2853,Z2853⟩⟩,⟨⟨(R u76 Z602 76),Z4251,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1745,(R Z5498 u22 22),Z1745,Z1745⟩,⟨(R u109 Z2324 109),Z6857,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u109 Z3143 109)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3488,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z959 u20 20) u23 23),Z4720,(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1956,Z5964,Z1956,Z1956⟩,⟨(R u113 Z2551 113),(R Z7228 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z249,Z3735,Z249,Z249⟩,⟨(R u27 Z1266 27),(R (R Z5097 u22 22) u78 78),(R u27 Z1266 27),(R u27 Z1266 27)⟩,⟨Z2065,(R (R Z6292 u16 16) u64 64),Z2065,Z2065⟩,⟨(R u126 Z2768 126),(R Z7390 u16 16),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z390,(R Z4009 u32 32),Z390,Z390⟩,⟨Z1492,Z5261,Z1492,Z1492⟩,⟨(R u107 Z2227 107),Z6684,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z2889 u88 88),Z7692,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u45 Z622 45),Z4444,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1779,Z5631,Z1779,Z1779⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z6900 u64 64),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,(R u126 (R Z3209 u94 94) 126)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3547,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R u84 Z1038 84) u88 88),Z4783,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1983,Z6036,Z1983,Z1983⟩,⟨(R u113 Z2603 113),(R Z7297 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3794,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u30 Z1318 30),(R Z5144 u78 78),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2087,Z6384,Z2087,Z2087⟩,⟨Z2790,Z7466,Z2790,Z2790⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4150 u32 32) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1572,Z5291,Z1572,Z1572⟩,⟨(R u43 Z2244 43),Z6742,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u60 Z2960 60),Z7797,(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨(R Z746 u16 16),Z4532,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u107 Z1830 107),Z5727,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6940,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3261⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3613,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u87 Z1082 87),Z4854,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2018,(R Z6108 u16 16),Z2018,Z2018⟩,⟨Z2660,(R (R Z7336 u16 16) u88 88),Z2660,Z2660⟩⟩,⟨⟨Z333,Z3831,Z333,Z333⟩,⟨Z1348,(R Z5168 u78 78),Z1348,Z1348⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6468 u88 88),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u87 Z2822 87),(R (R Z7642 u64 64) u88 88),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z505,Z4204,Z505,Z505⟩,⟨Z1658,(R Z5459 u22 22),Z1658,Z1658⟩,⟨(R u45 Z2307 45),(R Z6776 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R (R u60 (R Z3073 u59 59) 60) u64 64),Z7835,(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩⟩,⟨⟨(R u76 Z809 76),(R Z4566 u32 32),(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1864,(R Z5760 u32 32),Z1864,Z1864⟩,⟨(R u49 Z2499 49),Z7016,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3322⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38954 ok38954)
