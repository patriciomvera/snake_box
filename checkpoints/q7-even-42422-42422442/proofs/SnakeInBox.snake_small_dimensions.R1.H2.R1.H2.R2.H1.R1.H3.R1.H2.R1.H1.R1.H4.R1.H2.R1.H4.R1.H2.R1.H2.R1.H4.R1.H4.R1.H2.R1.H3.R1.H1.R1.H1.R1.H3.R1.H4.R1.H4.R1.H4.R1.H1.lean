import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1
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
private def s37559 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359063) (lf 57349) (lf 57349)) (node (lf 59927477723179) (lf 864790088797028380) (lf 59927477723179) (lf 59927477723179)) (node (lf 14027366541) (lf 8559928836122088685576) (lf 14027366541) (lf 14027366541)) (node (lf 13429788193594314358828) (lf 114361021759568) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 1187977) (lf 864770297587589136) (lf 1187977) (lf 1187977)) (node (lf 64325255864371) (lf 9150539918246993887276) (lf 64325255864371) (lf 64325255864371)) (node (lf 679955) (lf 81373255860236) (lf 679955) (lf 679955)) (node (lf 1085497268139327664) (lf 8707709969688055742500) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 114908697043081) (lf 900825489529700416) (lf 114908697043081) (lf 114908697043081)) (node (lf 12685041835) (lf 9150593972437638709312) (lf 12685041835) (lf 12685041835)) (node (lf 1810525) (lf 8781713105571002810380) (lf 1810525) (lf 1810525)) (node (lf 1121531563521933528) (lf 882803395311206450) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 15100813457) (lf 864770297587531792) (lf 15100813457) (lf 15100813457)) (node (lf 14295834821) (lf 1071972719321268238) (lf 14295834821) (lf 14295834821)) (node (lf 16443547813) (lf 6936714443421567451156) (lf 16443547813) (lf 16443547813)) (node (lf 3326217) (lf 127555697705016) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335443) (lf 3228009) (lf 1335443) (lf 1335443)) (node (lf 97318390243469) (lf 1144019866924613660) (lf 97318390243469) (lf 97318390243469)) (node (lf 100949364644900102929465414) (lf 1062937482117349384) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16980484269) (lf 12349341752) (lf 16980484269) (lf 16980484269))) (node (node (lf 15944059559941) (lf 98966985670684) (lf 15944059559941) (lf 15944059559941)) (node (lf 64324987297813) (lf 8855301945472603127860) (lf 64324987297813) (lf 64324987297813)) (node (lf 8117540287063797563540) (lf 7231862344203410636812) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 68727329169461) (lf 1062946280223637542) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 46731190509587) (lf 1135014321366990912) (lf 46731190509587) (lf 46731190509587)) (node (lf 35738221912093) (lf 9298167929425630068808) (lf 35738221912093) (lf 35738221912093)) (node (lf 1843297) (lf 8781397854696597929998) (lf 1843297) (lf 1843297)) (node (lf 17114816755) (lf 1044938479454978108) (lf 17114816755) (lf 17114816755))) (node (node (lf 12148121765) (lf 8264952072126085890064) (lf 12148121765) (lf 12148121765)) (node (lf 15503843527) (lf 1062965521542905892) (lf 15503843527) (lf 15503843527)) (node (lf 9076870068535266164902) (lf 6789203541226405904404) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178789) (lf 8781695117560772362300) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221568645) (lf 3391859) (lf 13221568645) (lf 13221568645)) (node (lf 7449436199) (lf 1117009263874179100) (lf 7449436199) (lf 7449436199)) (node (lf 53331750412361) (lf 936845488643768328) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507192058063) (lf 15839002732) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1140973579) (lf 138551552344092) (lf 1140973579) (lf 1140973579)) (node (lf 134702591025317) (lf 9150539922645040398388) (lf 134702591025317) (lf 134702591025317)) (node (lf 135254427451590) (lf 8781415867995595816972) (lf 135254427451590) (lf 135254427451590)) (node (lf 139104664330421) (lf 846773498377895978) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12416458901) (lf 1135023665269669972) (lf 12416458901) (lf 12416458901)) (node (lf 1564735) (lf 9298239990318203011150) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 8781478919489890746382) (lf 1925349) (lf 1925349)) (node (lf 139105067245757) (lf 1098992670099800144) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 15637733541) (lf 9298059812248247402512) (lf 15637733541) (lf 15637733541)) (node (lf 128106595147973) (lf 1728688) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257865) (lf 127553281785876) (lf 15638257865) (lf 15638257865)) (node (lf 3178809) (lf 127556503011396) (lf 3178809) (lf 3178809)))) (node (node (node (lf 13356032135) (lf 3391869) (lf 13356032135) (lf 13356032135)) (node (lf 16174686353) (lf 9371756731943835041836) (lf 16174686353) (lf 16174686353)) (node (lf 132505178595529) (lf 8781695088973470040072) (lf 132505178595529) (lf 132505178595529)) (node (lf 1657386792662171728) (lf 1044931881579905060) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1224988445433233416) (lf 864790095440904244) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 11437512784544570687510) (lf 8855337980866691924032) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 1777865) (lf 7010609501709550452748) (lf 1777865) (lf 1777865)) (node (lf 16712130803) (lf 7674728333653995716650) (lf 16712130803) (lf 16712130803))) (node (node (lf 10478020865789331144716) (lf 1135039055815114819) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 106115691421881) (lf 9298240000213807661152) (lf 106115691421881) (lf 106115691421881)) (node (lf 7047258181) (lf 129751902421006) (lf 7047258181) (lf 7047258181)) (node (lf 14093884494345342271550) (lf 104465550524466) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 828759099600830600) (lf 9371954874934276915216) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 7181295691) (lf 720652915320127496) (lf 7181295691) (lf 7181295691)) (node (lf 16846266603) (lf 1062940782262845478) (lf 16846266603) (lf 16846266603)) (node (lf 3293509) (lf 134156391448686) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1106053) (lf 3408225) (lf 1106053) (lf 1106053)) (node (lf 59926403915789) (lf 1008905279020367900) (lf 59926403915789) (lf 59926403915789)) (node (lf 15906611397) (lf 792714907404632072) (lf 15906611397) (lf 15906611397)) (node (lf 16980484331) (lf 134152231059572) (lf 16980484331) (lf 16980484331))) (node (node (lf 1138699) (lf 1008895936393117712) (lf 1138699) (lf 1138699)) (node (lf 29140480991253) (lf 9150593961442522431532) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728659) (lf 96767761809420) (lf 1728659) (lf 1728659)) (node (lf 16846332147) (lf 8707800041680603316260) (lf 16846332147) (lf 16846332147))) (node (node (lf 114910844559497) (lf 927847081589628992) (lf 114910844559497) (lf 114910844559497)) (node (lf 16845889715) (lf 9298239982621621616704) (lf 16845889715) (lf 16845889715)) (node (lf 8389369941) (lf 738678309348737038) (lf 8389369941) (lf 8389369941)) (node (lf 1121531562716496056) (lf 11946819634) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 352291) (lf 1008885487810871312) (lf 352291) (lf 352291)) (node (lf 117111478853765) (lf 116009618112550) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449944167) (lf 6936741465019331723284) (lf 7449944167) (lf 7449944167)) (node (lf 3293453) (lf 134152767569976) (lf 3293453) (lf 3293453)))) (node (node (node (lf 872488965) (lf 3195245) (lf 872488965) (lf 872488965)) (node (lf 130304007577741) (lf 1080973869248479260) (lf 130304007577741) (lf 130304007577741)) (node (lf 100949364644899552838074382) (lf 7231862342004387381256) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8523751535) (lf 1062952876890751036) (lf 8523751535) (lf 8523751535))) (node (node (lf 9887652997286160605194) (lf 109962102112284) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 101716973740197) (lf 8265042163909842763828) (lf 101716973740197) (lf 101716973740197)) (node (lf 729159) (lf 90169349013516) (lf 729159) (lf 729159)) (node (lf 136905641320661) (lf 101166210285606) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10182981059645083369476) (lf 1144021520621748288) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 68723570810925) (lf 9372026963314640552008) (lf 68723570810925) (lf 68723570810925)) (node (lf 1585320401457348688) (lf 8560054940210190172174) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 2056427) (lf 12617908284) (lf 2056427) (lf 2056427))) (node (node (lf 15369412773) (lf 9371756716550672252944) (lf 15369412773) (lf 15369412773)) (node (lf 1646665) (lf 1062965521677123622) (lf 1646665) (lf 1646665)) (node (lf 62129454227529) (lf 6936804515414115024916) (lf 62129454227529) (lf 62129454227529)) (node (lf 3309861) (lf 129754989428796) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074183301) (lf 3277173) (lf 11074183301) (lf 11074183301)) (node (lf 4228177935) (lf 1117015860944044060) (lf 4228177935) (lf 4228177935)) (node (lf 53331750412305) (lf 11812274184) (lf 53331750412305) (lf 53331750412305)) (node (lf 9372026984762366017742) (lf 792727003911766052) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 113809185431691) (lf 864785697394393132) (lf 113809185431691) (lf 113809185431691)) (node (lf 134702859460757) (lf 9150593965840568942644) (lf 134702859460757) (lf 134702859460757)) (node (lf 8120901717) (lf 846773496364630028) (lf 8120901717) (lf 8120901717)) (node (lf 9298276040563618382004) (lf 1062946280492073002) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 14564139157) (lf 1080987068958376032) (lf 14564139157) (lf 14564139157)) (node (lf 1040447) (lf 9372081009808703979598) (lf 1040447) (lf 1040447)) (node (lf 1925351) (lf 8781496933888400261134) (lf 1925351) (lf 1925351)) (node (lf 139104664395965) (lf 1099005864239333480) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 15637880999) (lf 8855364976076177129488) (lf 15637880999) (lf 15637880999)) (node (lf 128107132035269) (lf 950363987328352312) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241481) (lf 96768030408740) (lf 15638241481) (lf 15638241481)) (node (lf 3350935) (lf 8707908152260916215888) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740205138888510980100) (lf 3359103) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3557187603) (lf 8265006130714777223212) (lf 3557187603) (lf 3557187603)) (node (lf 15101206729) (lf 130851011411976) (lf 15101206729) (lf 15101206729)) (node (lf 132507192107217) (lf 6789203550022498926628) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1225023080250834952) (lf 1008905279020367907) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 4362543157) (lf 7822347334334842257472) (lf 4362543157) (lf 4362543157)) (node (lf 761883) (lf 8781496932788888633356) (lf 761883) (lf 761883)) (node (lf 17114783975) (lf 8781587021274110623786) (lf 17114783975) (lf 17114783975))) (node (node (lf 85837127663780156267462668) (lf 1144046255204073539) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 106115557105825) (lf 9372081019704308629600) (lf 106115557105825) (lf 106115557105825)) (node (lf 7315693605) (lf 747685509006147604) (lf 7315693605) (lf 7315693605)) (node (lf 140204511707326) (lf 130853829984306) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 1044936280432230536) (lf 9372062961325334003728) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1663115) (lf 6936606350433440595976) (lf 1663115) (lf 1663115)) (node (lf 16040943819) (lf 801734202898137130) (lf 16040943819) (lf 16040943819)) (lf 3539273)))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 1597573) (lf 1597573)) (node (lf 97318390292621) (lf 1144013269854748700) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062970472298791108) (lf 747685508200841224) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 16175177957) (lf 1044932980823097394) (lf 16175177957) (lf 16175177957))) (node (node (lf 11476770955) (lf 1116999919636250640) (lf 11476770955) (lf 11476770955)) (node (lf 33538930286613) (lf 9298239971626505338924) (lf 33538930286613) (lf 33538930286613)) (node (lf 102762089264516544363790356) (lf 882793497290637324) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9224480056519836713138) (lf 127554355527716) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7674638256168252850312) (lf 1008911880586788928) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 137451705696434) (lf 9372081002112122585152) (lf 137451705696434) (lf 137451705696434)) (node (lf 1843421) (lf 1062937482520002574) (lf 1843421) (lf 1843421)) (node (lf 8389615731) (lf 1044936280431722552) (lf 8389615731) (lf 8389615731))) (node (node (lf 1400995) (lf 1143993478645252112) (lf 1400995) (lf 1400995)) (node (lf 15369543813) (lf 129756533358700) (lf 15369543813) (lf 15369543813)) (node (lf 16577798375) (lf 828759098391986196) (lf 16577798375) (lf 16577798375)) (node (lf 3490065) (lf 8560172059089269456956) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2483134469) (lf 3285391) (lf 2483134469) (lf 2483134469)) (node (lf 6936768500368374268044) (lf 954876376337989660) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 131405532717199) (lf 8781397851398063046664) (lf 131405532717199) (lf 131405532717199)) (node (lf 7449960527) (lf 12751994942) (lf 7449960527) (lf 7449960527))) (node (node (lf 9731940491) (lf 116561319460892) (lf 9731940491) (lf 9731940491)) (node (lf 134702859460787) (lf 9371846808334429126708) (lf 134702859460787) (lf 134702859460787)) (node (lf 974871) (lf 8781397853597086302220) (lf 974871) (lf 974871)) (node (lf 139104933028069) (lf 103365233573926) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12147925125) (lf 954876383787122766) (lf 12147925125) (lf 12147925125)) (node (lf 11658900736126696718380) (lf 8265096221399022469198) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 123709823844512) (lf 846773496498847758) (lf 123709823844512) (lf 123709823844512)) (node (lf 68726792364093) (lf 12752126014) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1368103) (lf 8265006115321614434320) (lf 1368103) (lf 1368103)) (node (lf 57729259970569) (lf 116010423550002) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282196222757368004680) (lf 8707709960891962720276) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3359023) (lf 114361960628286) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1105927) (lf 3424633) (lf 1105927) (lf 1105927)) (node (lf 1360147564766511118) (lf 1135039055815114780) (lf 1360147564766511118) (lf 1360147564766511118)) (node (lf 62127843385361) (lf 7674692286165279014920) (lf 62127843385361) (lf 62127843385361)) (node (lf 1144046262788341966) (lf 8560054952304818077732) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 13892706443) (lf 1008900885470511148) (lf 13892706443) (lf 13892706443)) (node (lf 9002857885867424759956) (lf 9298239976024551850036) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101272277) (lf 1044931879969292300) (lf 15101272277) (lf 15101272277)) (node (lf 2023543) (lf 8707691958588081111082) (lf 2023543) (lf 2023543))) (node (node (lf 14564139145) (lf 1135030264486920288) (lf 14564139145) (lf 14564139145)) (node (lf 1581121) (lf 9371954912317672259668) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 8560226076996030562318) (lf 1990891) (lf 1990891)) (node (lf 1139548161054572732) (lf 15839133804) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 15637815461) (lf 8265096187314162008080) (lf 15637815461) (lf 15637815461)) (node (lf 128107668971721) (lf 1062965523153518652) (lf 128107668971721) (lf 128107668971721)) (node (lf 16712016073) (lf 11007164452) (lf 16712016073) (lf 16712016073)) (node (lf 3473729) (lf 129756331606096) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9731907719) (lf 3473791) (lf 9731907719) (lf 9731907719)) (node (lf 16308936883) (lf 9371810775139363586092) (lf 16308936883) (lf 16308936883)) (node (lf 15101206673) (lf 6272532573176966791180) (lf 15101206673) (lf 15101206673)) (node (lf 132507057856689) (lf 6936804524210208047140) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 114908697059469) (lf 1080962874132160564) (lf 114908697059469) (lf 114908697059469)) (node (lf 1405189058732695604) (lf 9298086860234290741312) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 104576584825608356753915930) (lf 107761535320076) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 13872496543863466164312) (lf 127554758180906) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1556640) (lf 1135043453861691459) (lf 1556640) (lf 1556640)) (node (lf 1630403) (lf 9372081032898448162936) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 828750302298963988) (lf 15906709733) (lf 15906709733)) (node (lf 3285391) (lf 8707709980683172020280) (lf 3285391) (lf 3285391))) (node (node (lf 11611234443) (lf 900814488306286620) (lf 11611234443) (lf 11611234443)) (node (lf 14027415749) (lf 8707493781512778776584) (lf 14027415749) (lf 14027415749)) (node (lf 9224444023324234301610) (lf 1044928582776586282) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3539279)))) (node (node (node (node (lf 1597575) (lf 3309923) (lf 1597575) (lf 1597575)) (node (lf 130303739125925) (lf 1008911876090232860) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062970471896088716) (lf 828750301493657608) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16175177901) (lf 846777895753318456) (lf 16175177901) (lf 16175177901))) (node (node (lf 13624500363) (lf 1144003925214478352) (lf 13624500363) (lf 13624500363)) (node (lf 64325255864341) (lf 7379562419573154644020) (lf 64325255864341) (lf 64325255864341)) (node (lf 134705007206597) (lf 6272631652368769122316) (lf 134705007206597) (lf 134705007206597)) (node (lf 68727597867093) (lf 130852890460196) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12013707411) (lf 1080971125838446656) (lf 12013707411) (lf 12013707411)) (node (lf 1548349) (lf 8855392028460266979400) (lf 1548349) (lf 1548349)) (node (lf 2072797) (lf 8781388847497343172622) (lf 2072797) (lf 2072797)) (node (lf 17114833147) (lf 12349472824) (lf 17114833147) (lf 17114833147))) (node (node (lf 10773348927599370608674) (lf 9297933711458680799248) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 6912860231) (lf 950352990869733412) (lf 6912860231) (lf 6912860231)) (node (lf 16040911047) (lf 1044931880506163220) (lf 16040911047) (lf 16040911047)) (node (lf 3375389) (lf 8707800054874742849596) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630814725) (lf 3457393) (lf 4630814725) (lf 4630814725)) (node (lf 8707709974640019669132) (lf 1135020364117164060) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1071971074416656526) (lf 8781415865796572561416) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 8523735119) (lf 1071971071261786192) (lf 8523735119) (lf 8523735119))) (node (node (lf 11611021453) (lf 131954482479132) (lf 11611021453) (lf 11611021453)) (node (lf 103916265447589) (lf 9298086853637220974644) (lf 103916265447589) (lf 103916265447589)) (node (lf 2023641) (lf 6936741460621285212172) (lf 2023641) (lf 2023641)) (node (lf 136905641205941) (lf 8781713119864653971494) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 954862087049461892) (lf 1135020368882270286) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16980091061) (lf 9371900865823608832078) (lf 16980091061) (lf 16980091061)) (node (lf 876645) (lf 1062946278613024782) (lf 876645) (lf 876645)) (node (lf 14020088513050138345532) (lf 13154779204) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 126455045701766) (lf 9371810759746200797200) (lf 126455045701766) (lf 126455045701766)) (node (lf 99135754491495030974873608) (lf 116012436815952) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 132506789404873) (lf 8707745989688981749780) (lf 132506789404873) (lf 132506789404873)) (node (lf 3522863) (lf 134153170223166) (lf 3522863) (lf 3522863)))) (node (node (node (lf 11208302727) (lf 3539321) (lf 11208302727) (lf 11208302727)) (node (lf 16174686381) (lf 1144052852273938460) (lf 16174686381) (lf 16174686381)) (node (lf 15101206735) (lf 104462731952136) (lf 15101206735) (lf 15101206735)) (node (lf 62129856946257) (lf 846773497975242788) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 9346855575561) (lf 1116999921515298860) (lf 9346855575561) (lf 9346855575561)) (node (lf 3825623079) (lf 9372080995515052818484) (lf 3825623079) (lf 3825623079)) (node (lf 15101272265) (lf 11812306956) (lf 15101272265) (lf 15101272265)) (node (lf 991351) (lf 8560136020396645777450) (lf 991351) (lf 991351))) (node (node (lf 118759605043336) (lf 1144037463741677664) (lf 118759605043336) (lf 118759605043336)) (node (lf 1441187619047702584) (lf 9298276022413756923988) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990819) (lf 8707908115977032499214) (lf 1990819) (lf 1990819)) (node (lf 2089087) (lf 9002839868166017318962) (lf 2089087) (lf 2089087))) (node (node (lf 12416589961) (lf 9371900831738748370960) (lf 12416589961) (lf 12416589961)) (node (lf 8560262138234951729288) (lf 12617244732) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7315742795) (lf 828753601639153702) (lf 7315742795) (lf 7315742795)) (node (lf 3178821) (lf 130857453863016) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13490004103) (lf 139651063988259) (lf 13490004103) (lf 13490004103)) (node (lf 1482805) (lf 9150512896649229615148) (lf 1482805) (lf 1482805)) (node (lf 132506252353681) (lf 8707502790911056789516) (lf 132506252353681) (lf 132506252353681)) (node (lf 1085498367919587504) (lf 101166076067876) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 114909770817679) (lf 1135006070465912884) (lf 114909770817679) (lf 114909770817679)) (node (lf 16711688377) (lf 9150539929242110165056) (lf 16711688377) (lf 16711688377)) (node (lf 1728715) (lf 114358605185036) (lf 1728715) (lf 1728715)) (node (lf 13872496542763149099064) (lf 134151828045866) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1581217) (lf 1144052854756982908) (lf 1581217) (lf 1581217)) (node (lf 46734143692805) (lf 950373879980359692) (lf 46734143692805) (lf 46734143692805)) (node (lf 16443613413) (lf 1098966279941685268) (lf 16443613413) (lf 16443613413)) (node (lf 3514795) (lf 104465953177656) (lf 3514795) (lf 3514795))) (node (node (lf 33538124898341) (lf 1080958476085461020) (lf 33538124898341) (lf 33538124898341)) (node (lf 13624713357) (lf 6124958618387998687240) (lf 13624713357) (lf 13624713357)) (node (lf 68727060930605) (lf 97868347342898) (lf 68727060930605) (lf 68727060930605)) (lf 3424597))))) (node (node (node (node (node (lf 90117) (lf 3359067) (lf 90117) (lf 90117)) (node (lf 59926403964941) (lf 900818886352863260) (lf 59926403964941) (lf 59926403964941)) (node (lf 15906611409) (lf 8707502788712033533960) (lf 15906611409) (lf 15906611409)) (node (lf 139104396091627) (lf 127555161292904) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13490069641) (lf 864780748316999696) (lf 13490069641) (lf 13490069641)) (node (lf 33538661834789) (lf 9298113870836938735660) (lf 33538661834789) (lf 33538661834789)) (node (lf 1745107) (lf 738678309214519308) (lf 1745107) (lf 1745107)) (node (lf 7852679219) (lf 9002857874867945439268) (lf 7852679219) (lf 7852679219))) (node (node (lf 97317584773261) (lf 900827140743299136) (lf 97317584773261) (lf 97317584773261)) (node (lf 16845873331) (lf 9298167925027583557696) (lf 16845873331) (lf 16845873331)) (node (lf 6510321749) (lf 129751768203276) (lf 6510321749) (lf 6510321749)) (node (lf 1121531563521933496) (lf 1044932981896839218) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 15101075617) (lf 900799095143366672) (lf 15101075617) (lf 15101075617)) (node (lf 15369576645) (lf 116009215361044) (lf 15369576645) (lf 15369576645)) (node (lf 15369543845) (lf 9002749779680795328532) (lf 15369543845) (lf 15369543845)) (node (lf 3178765) (lf 9003074058645175894072) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597587) (lf 3309929) (lf 1597587) (lf 1597587)) (node (lf 130304007577765) (lf 927851479636181020) (lf 130304007577765) (lf 130304007577765)) (node (lf 100948774286038799349235726) (lf 1098966279136378888) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9298240007368016167084) (lf 882808891795603516) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 24740957921293) (lf 107214463729692) (lf 24740957921293) (lf 24740957921293)) (node (lf 93091568025198314593337364) (lf 9150449850652492824628) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9003002018649834406036) (lf 7674584201973245181964) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 112434676557187077582389300) (lf 1071953479478394918) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 46731190509573) (lf 1144019866924613667) (lf 46731190509573) (lf 46731190509573)) (node (lf 68723839311917) (lf 9371954905720602493000) (lf 68723839311917) (lf 68723839311917)) (node (lf 12986944728738600517712) (lf 792727002435371022) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17114816747) (lf 1062952877964492860) (lf 17114816747) (lf 17114816747))) (node (node (lf 11611185285) (lf 8855247882485865283600) (lf 11611185285) (lf 11611185285)) (node (lf 13893165191) (lf 14161313828) (lf 13893165191) (lf 13893165191)) (node (lf 1908841) (lf 6936777493816350752788) (lf 1908841) (lf 1908841)) (node (lf 3195173) (lf 127555966140476) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000375941) (lf 3424627) (lf 10000375941) (lf 10000375941)) (node (lf 4228210703) (lf 1135023662652096540) (lf 4228210703) (lf 4228210703)) (node (lf 62127843434569) (lf 1044931879700856840) (lf 62127843434569) (lf 62127843434569)) (node (lf 140203907735759) (lf 15973220462) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1140973575) (lf 139648916504604) (lf 1140973575) (lf 1140973575)) (node (lf 134702591025301) (lf 9298113875234985246772) (lf 134702591025301) (lf 134702591025301)) (node (lf 1777753) (lf 93467883945996) (lf 1777753) (lf 1777753)) (node (lf 134705544077493) (lf 882802295396925482) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 14563942549) (lf 1135023667417153620) (lf 14563942549) (lf 14563942549)) (node (lf 532543) (lf 9372026966613175435342) (lf 532543) (lf 532543)) (node (lf 1990885) (lf 7231970431693979353102) (lf 1990885) (lf 1990885)) (node (lf 139105067180221) (lf 13960085584) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 12416589991) (lf 9371846788543219826704) (lf 12416589991) (lf 12416589991)) (node (lf 110514274869385) (lf 1062965522482430002) (lf 110514274869385) (lf 110514274869385)) (node (lf 136905372803301) (lf 134150351650836) (lf 136905372803301) (lf 136905372803301)) (node (lf 3277113) (lf 129755526299716) (lf 3277113) (lf 3277113)))) (node (node (node (lf 891803995215036551) (lf 3416479) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 132504104607889) (lf 7379562415175108132908) (lf 132504104607889) (lf 132504104607889)) (node (lf 114912858284177) (lf 127552476479496) (lf 114912858284177) (lf 114912858284177)) (node (lf 1657386792662138960) (lf 1062946280089419812) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10035389073414974177288) (lf 878307492533633076) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 11437512784544570589206) (lf 9150485886046581620800) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 2040025) (lf 7231970430594467725324) (lf 2040025) (lf 2040025)) (node (lf 17114800375) (lf 107763548586026) (lf 17114800375) (lf 17114800375))) (node (node (lf 10478164980977407000588) (lf 1135039060579942512) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115691323553) (lf 9372026976508780085344) (lf 106115691323553) (lf 106115691323553)) (node (lf 7047258149) (lf 130851414065166) (lf 7047258149) (lf 7047258149)) (node (lf 140204578824383) (lf 8560226096787239862322) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1044936280432230564) (lf 9298239956233342550032) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 5302214667) (lf 6124949611188743929864) (lf 5302214667) (lf 5302214667)) (node (lf 15906726091) (lf 1098969579281874982) (lf 15906726091) (lf 15906726091)) (lf 3342661)))) (node (node (node (node (lf 1138821) (lf 3440993) (lf 1138821) (lf 1138821)) (node (lf 59927477723149) (lf 1080962874132037660) (lf 59927477723149) (lf 59927477723149)) (node (lf 14832672909) (lf 8707529810309797806088) (lf 14832672909) (lf 14832672909)) (node (lf 139104127639725) (lf 1441952) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1006739467) (lf 1008913528579162128) (lf 1006739467) (lf 1006739467)) (node (lf 64324987412517) (lf 9298167914032467279916) (lf 64324987412517) (lf 64324987412517)) (node (lf 1744981) (lf 801728703997820940) (lf 1744981) (lf 1744981)) (node (lf 16443662515) (lf 8781587017975575740452) (lf 16443662515) (lf 16443662515))) (node (node (lf 114910844690577) (lf 927848738507571264) (lf 114910844690577) (lf 114910844690577)) (node (lf 16845889707) (lf 9372026958916594040896) (lf 16845889707) (lf 16845889707)) (node (lf 6241820701) (lf 747685508603494414) (lf 6241820701) (lf 6241820701)) (node (lf 1121530463204868280) (lf 846777896827060280) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 417827) (lf 1080943082922541072) (lf 417827) (lf 417827)) (node (lf 125907571875973) (lf 14161412256) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047274535) (lf 8707628896098669903892) (lf 7047274535) (lf 7047274535)) (node (lf 3375377) (lf 9002866895261339729980) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1409359877) (lf 3244397) (lf 1409359877) (lf 1409359877)) (node (lf 103915460010125) (lf 1117002666804314140) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912858267791) (lf 90169080578056) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584211023) (lf 1071960076145508412) (lf 7584211023) (lf 7584211023))) (node (node (lf 9887652997285959254020) (lf 109964249595932) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 134702591025331) (lf 8855337974269622157364) (lf 134702591025331) (lf 134702591025331)) (node (lf 974937) (lf 792724803277864972) (lf 974937) (lf 974937)) (node (lf 136905641320629) (lf 7231970444888118886438) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12147925139) (lf 1117002671837872200) (lf 12147925139) (lf 12147925139)) (node (lf 68723570810909) (lf 9298276015816687157320) (lf 68723570810909) (lf 68723570810909)) (node (lf 1585320401457315920) (lf 8707628892800135020558) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 2072701) (lf 1044939578966605886) (lf 2072701) (lf 2072701))) (node (node (lf 99517413499013) (lf 7379562399781945344016) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259987013) (lf 14161330214) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642313) (lf 9002839851673342902292) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326245) (lf 130854501072956) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221666949) (lf 3252619) (lf 13221666949) (lf 13221666949)) (node (lf 7449600039) (lf 1135030259721961500) (lf 7449600039) (lf 7449600039)) (node (lf 62127843434513) (lf 8707664918298619166728) (lf 62127843434513) (lf 62127843434513)) (node (lf 1144046262788374758) (lf 6789167521225479897124) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 9731956871) (lf 864785690951942188) (lf 9731956871) (lf 9731956871)) (node (lf 134702322458773) (lf 9298167918430513791028) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510288969) (lf 855780695619387404) (lf 6510288969) (lf 6510288969)) (node (lf 9150688575524852891828) (lf 1071953479746830378) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 12416458889) (lf 1117015863829921888) (lf 12416458889) (lf 12416458889)) (node (lf 1581247) (lf 8855446078252865290324) (lf 1581247) (lf 1581247)) (node (lf 1990887) (lf 9002857862773317533710) (lf 1990887) (lf 1990887)) (node (lf 139104127525053) (lf 15570698344) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 15637733513) (lf 9150512881256066826256) (lf 15637733513) (lf 15637733513)) (node (lf 114912455598217) (lf 1062965522885083192) (lf 114912455598217) (lf 114912455598217)) (node (lf 136905372803273) (lf 846766900637040676) (lf 136905372803273) (lf 136905372803273)) (node (lf 3375425) (lf 9003056057440805912656) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1188989884648439812) (lf 3383707) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 7717953587) (lf 8855301941074556616748) (lf 7717953587) (lf 7717953587)) (node (lf 16174948553) (lf 134149546344456) (lf 16174948553) (lf 16174948553)) (node (lf 132507192107185) (lf 6936777502612443775012) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 79724190736521) (lf 1008905283517022260) (lf 79724190736521) (lf 79724190736521)) (node (lf 8120639541) (lf 8265069192104676802624) (lf 8120639541) (lf 8120639541)) (node (lf 1007691) (lf 103363488743436) (lf 1007691) (lf 1007691)) (node (lf 1144050661371822310) (lf 114360618450986) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 10478164998020038557708) (lf 1144046259834699888) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1597507) (lf 9298276037806919712880) (lf 1597507) (lf 1597507)) (node (lf 7852564549) (lf 765699907515662356) (lf 7852564549) (lf 7852564549)) (node (lf 140204243271870) (lf 134152364916786) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1044936280432214152) (lf 9372080975723843518480) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 15772278987) (lf 7231754255613330292744) (lf 15772278987) (lf 15772278987)) (node (lf 16040943787) (lf 828755800662409258) (lf 16040943787) (lf 16040943787)) (lf 3359055)))) (node (node (node (node (lf 1138823) (lf 3539297) (lf 1138823) (lf 1138823)) (node (lf 130304007577771) (lf 900825483422728220) (lf 130304007577771) (lf 130304007577771)) (node (lf 990906280788394124) (lf 765699906710355976) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 132507057823917) (lf 1062947379332612146) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13624254603) (lf 1134996725959720976) (lf 13624254603) (lf 13624254603)) (node (lf 64325524332597) (lf 9298276000423524368428) (lf 64325524332597) (lf 64325524332597)) (node (lf 102762974726248130400632852) (lf 1044923083876270092) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007157) (lf 8781713118765142343716) (lf 2007157) (lf 2007157))) (node (node (lf 7674638256168252833928) (lf 1008913531800387648) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 137451705696426) (lf 9298086864632337252424) (lf 137451705696426) (lf 137451705696426)) (node (lf 16980386013) (lf 10738581518) (lf 16980386013) (lf 16980386013)) (node (lf 8389615723) (lf 1062950678941237304) (lf 8389615723) (lf 8389615723))) (node (node (lf 1466531) (lf 6641602564839673528336) (lf 1466531) (lf 1466531)) (node (lf 8412670170696942895236) (lf 130856044986478) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257863) (lf 846773496901500948) (lf 15638257863) (lf 15638257863)) (node (lf 3522833) (lf 8707746011679214305340) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4630618117) (lf 3375473) (lf 4630618117) (lf 4630618117)) (node (lf 8707709976289488486564) (lf 1008919572671741980) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 131405532684431) (lf 792727002032717832) (lf 131405532684431) (lf 131405532684431)) (node (lf 69826438291535) (lf 1062957274937262148) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 11610988683) (lf 123156241842204) (lf 11610988683) (lf 11610988683)) (node (lf 99517816152213) (lf 7822347327737772490804) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038938879508502) (lf 91268860657676) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 139104933028053) (lf 114360350015526) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14295408773) (lf 1008919577168183374) (lf 14295408773) (lf 14295408773)) (node (lf 12953559221) (lf 8855392031758801862734) (lf 12953559221) (lf 12953559221)) (node (lf 123709823778976) (lf 882802293517877262) (lf 123709823778976) (lf 123709823778976)) (node (lf 14020088513050675347548) (lf 936856486444400708) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 319495) (lf 8855301925681393827856) (lf 319495) (lf 319495)) (node (lf 57729796874249) (lf 116010826203192) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282196226605860044872) (lf 9002857866071852417044) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3408175) (lf 127556100358206) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1006706695) (lf 3449251) (lf 1006706695) (lf 1006706695)) (node (lf 1360147564766478350) (lf 1144046255204073500) (lf 1360147564766478350) (lf 1360147564766478350)) (node (lf 62128917192721) (lf 8560136001704948105224) (lf 62128917192721) (lf 62128917192721)) (node (lf 1144045712696983758) (lf 8707628904894762926116) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 13892706439) (lf 1008900880973979692) (lf 13892706439) (lf 13892706439)) (node (lf 9002839869819446395028) (lf 9372026952319524274228) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564368585) (lf 1062946278478807052) (lf 14564368585) (lf 14564368585)) (node (lf 8121147507) (lf 101166478721066) (lf 8121147507) (lf 8121147507))) (node (node (lf 101165808386184) (lf 1144037459110920227) (lf 101165808386184) (lf 101165808386184)) (node (lf 35738356260921) (lf 9150666041026793046100) (lf 35738356260921) (lf 35738356260921)) (node (lf 1925315) (lf 8707800029585975410702) (lf 1925315) (lf 1925315)) (node (lf 1139548160517701820) (lf 15973351534) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 12416491657) (lf 8855391997673941401616) (lf 12416491657) (lf 12416491657)) (node (lf 8560262142083443769540) (lf 1071972722408276028) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9150666052579048063176) (lf 765703206855852070) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3506497) (lf 130855843250256) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9731907719) (lf 3506559) (lf 9731907719) (lf 9731907719)) (node (lf 133602810945683) (lf 9150485875051465343020) (lf 133602810945683) (lf 133602810945683)) (node (lf 16174948497) (lf 792711609138135052) (lf 16174948497) (lf 16174948497)) (node (lf 132507057660081) (lf 7010591500505180471332) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 97316511015049) (lf 1116991674574110772) (lf 97316511015049) (lf 97316511015049)) (node (lf 1515701) (lf 9371873836529263165504) (lf 1515701) (lf 1515701)) (node (lf 1810643) (lf 8560226075896518934540) (lf 1810643) (lf 1810643)) (node (lf 13872496543863466164280) (lf 8781713122063677227050) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12751995022) (lf 1135043458626453624) (lf 12751995022) (lf 12751995022)) (node (lf 1663171) (lf 950350790235832332) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 846764700808478740) (lf 16443580645) (lf 16443580645)) (node (lf 3293443) (lf 9002857885863061717048) (lf 3293443) (lf 3293443))) (node (node (lf 15772000427) (lf 927836086473162780) (lf 15772000427) (lf 15772000427)) (node (lf 15906513099) (lf 8781280757807751200776) (lf 15906513099) (lf 15906513099)) (node (lf 1941613) (lf 1062942981286101034) (lf 1941613) (lf 1941613)) (lf 3244369)))) (node (node (node (node (lf 1204363) (lf 3342691) (lf 1204363) (lf 1204363)) (node (lf 103915460059277) (lf 1080969471201902620) (lf 103915460059277) (lf 103915460059277)) (node (lf 1062970472298741900) (lf 846764700003172360) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 16980484325) (lf 936849888300892216) (lf 16980484325) (lf 16980484325))) (node (node (lf 909820592747806859) (lf 1144021517400522768) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 33538661720085) (lf 7600923348458071916596) (lf 33538661720085) (lf 33538661720085)) (node (lf 134705007206549) (lf 792723703766220812) (lf 134705007206549) (lf 134705007206549)) (node (lf 68727597867061) (lf 134151425392676) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 115460667506835) (lf 1116998271643877440) (lf 115460667506835) (lf 115460667506835)) (node (lf 35738221977645) (lf 9150539933640156676168) (lf 35738221977645) (lf 35738221977645)) (node (lf 794719) (lf 792724803412082702) (lf 794719) (lf 794719)) (node (lf 16980599027) (lf 855787295105073212) (lf 16980599027) (lf 16980599027))) (node (node (lf 10773348923200854310916) (lf 9371720687753653223440) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13893181639) (lf 116010289233956) (lf 13893181639) (lf 13893181639)) (node (lf 16040911015) (lf 1062946279015677972) (lf 16040911015) (lf 16040911015)) (node (lf 3391773) (lf 8781587031169715273788) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9463472261) (lf 3482023) (lf 9463472261) (lf 9463472261)) (node (lf 8707709976289488437388) (lf 1144027563506122780) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1071971074416623758) (lf 93467615510536) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 140203907735787) (lf 13959954512) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 11610988677) (lf 136350381572124) (lf 11610988677) (lf 11610988677)) (node (lf 103916265447573) (lf 9371873829932193398836) (lf 103916265447573) (lf 103916265447573)) (node (lf 1728711) (lf 7674611223571009454092) (lf 1728711) (lf 1728711)) (node (lf 136905641074869) (lf 134151559610406) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 188435) (lf 1144027568137027662) (lf 188435) (lf 188435)) (node (lf 16980091053) (lf 9150593980134220103758) (lf 16980091053) (lf 16980091053)) (node (lf 942183) (lf 1071953477867782158) (lf 942183) (lf 942183)) (node (lf 114852565098911132447113276) (lf 1044949474571255888) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 11879637157) (lf 7822320286348798918672) (lf 11879637157) (lf 11879637157)) (node (lf 99135754527527676485877768) (lf 127557510234216) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16175145191) (lf 8560226080294565445652) (lf 16175145191) (lf 16175145191)) (node (lf 3162419) (lf 8707800059272789360708) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13355786375) (lf 3187075) (lf 13355786375) (lf 13355786375)) (node (lf 132503030833297) (lf 7084360466799689891884) (lf 132503030833297) (lf 132503030833297)) (node (lf 16174948559) (lf 107761266884616) (lf 16174948559) (lf 16174948559)) (node (lf 62129856913489) (lf 855780697230000164) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 44531361898509) (lf 1135001675037114412) (lf 44531361898509) (lf 44531361898509)) (node (lf 3825623063) (lf 7600959383852160712768) (lf 3825623063) (lf 3825623063)) (node (lf 16711950553) (lf 7674674273965792755724) (lf 16711950553) (lf 16711950553)) (node (lf 8523800691) (lf 8707709972986590625834) (lf 8523800691) (lf 8523800691))) (node (node (lf 118759605141640) (lf 1117024662070427760) (lf 118759605141640) (lf 118759605141640)) (node (lf 175926223028284) (lf 9372062998708729348180) (lf 175926223028284) (lf 175926223028284)) (node (lf 8929278100447367282850) (lf 8781695092272004923406) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 14093884496544902529118) (lf 101167015591986) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 15637881009) (lf 8855446040869469945872) (lf 15637881009) (lf 15637881009)) (node (lf 8560262142083443769480) (lf 15839420524) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7315742763) (lf 846768000148668454) (lf 7315742763) (lf 7315742763)) (node (lf 3195205) (lf 134155988795496) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9731907717) (lf 89619861569552) (lf 9731907717) (lf 9731907717)) (node (lf 33538930286643) (lf 9298086849239174463532) (lf 33538930286643) (lf 33538930286643)) (node (lf 8855446076609906933904) (lf 8781289767206029213708) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 8892402629997261095088) (lf 7231970443788607258660) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 114910844559503) (lf 1135014320561684532) (lf 114910844559503) (lf 114910844559503)) (node (lf 2039993) (lf 9298113881832055013440) (lf 2039993) (lf 2039993)) (node (lf 2056403) (lf 8707908114877520871436) (lf 2056403) (lf 2056403)) (node (lf 136905775554793) (lf 828760199782662194) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1843361) (lf 1144052856904466556) (lf 1843361) (lf 1843361)) (node (lf 11953940559313576148996) (lf 14161117196) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906676933) (lf 10738630676) (lf 15906676933) (lf 15906676933)) (node (lf 3178761) (lf 107764488110136) (lf 3178761) (lf 3178761))) (node (node (lf 24741897609229) (lf 1116987273641295900) (lf 24741897609229) (lf 24741897609229)) (node (lf 15906463885) (lf 6272532570977943535624) (lf 15906463885) (lf 15906463885)) (node (lf 110016824881924623630630956) (lf 101166882226232) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3473749))))) (node (node (node (node (node (lf 155659) (lf 3318163) (lf 155659) (lf 155659)) (node (lf 33538124849165) (lf 927840484519739420) (lf 33538124849165) (lf 33538124849165)) (node (lf 14832771213) (lf 8781289765007005958152) (lf 14832771213) (lf 14832771213)) (node (lf 16175177963) (lf 129754184548460) (lf 16175177963) (lf 16175177963))) (node (node (lf 13490069641) (lf 864770297789153296) (lf 13490069641) (lf 13490069641)) (node (lf 33538661834773) (lf 9371900847131911159852) (lf 33538661834773) (lf 33538661834773)) (node (lf 1728707) (lf 747685508469276684) (lf 1728707) (lf 1728707)) (node (lf 111830139851395719213236274) (lf 103365099356196) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 114909770817677) (lf 927847081589604387) (lf 114909770817677) (lf 114909770817677)) (node (lf 16845873323) (lf 9371954901322555981888) (lf 16845873323) (lf 16845873323)) (node (lf 8389402717) (lf 130851279847436) (lf 8389402717) (lf 8389402717)) (node (lf 1121531563521802424) (lf 1062947380406353970) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 303139) (lf 927820693310242832) (lf 303139) (lf 303139)) (node (lf 13490495621) (lf 14161182740) (lf 13490495621) (lf 13490495621)) (node (lf 9003074085041038983332) (lf 90169885884436) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3195149) (lf 129754720993336) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7158066364012550996100) (lf 3342697) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915728511117) (lf 954873077803057180) (lf 103915728511117) (lf 103915728511117)) (node (lf 100949364644900102929465358) (lf 10738532360) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1957999) (lf 936852087324147772) (lf 1957999) (lf 1957999))) (node (node (lf 9887580933094851559428) (lf 105564055535644) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 93091568025198314593222676) (lf 9298023803242437673012) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9002984002601856041108) (lf 8707601870102859120652) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 112434676557187076642734132) (lf 11812519974) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 46732801187861) (lf 1144019869408149568) (lf 46732801187861) (lf 46732801187861)) (node (lf 68723839311901) (lf 9150666034429723279432) (lf 68723839311901) (lf 68723839311901)) (node (lf 12986944728738600517712) (lf 6936741461720796839950) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2089211) (lf 1071960077219250236) (lf 2089211) (lf 2089211))) (node (node (lf 15369347237) (lf 9150395787665754980368) (lf 15369347237) (lf 15369347237)) (node (lf 15503777927) (lf 116010289250342) (lf 15503777927) (lf 15503777927)) (node (lf 66527500755017) (lf 9002812830075578630164) (lf 66527500755017) (lf 66527500755017)) (node (lf 3227941) (lf 8781713131959281877052) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11074117765) (lf 3178869) (lf 11074117765) (lf 11074117765)) (node (lf 7449600043) (lf 1144030862041055260) (lf 7449600043) (lf 7449600043)) (node (lf 44535523123217) (lf 1062946278210371592) (lf 44535523123217) (lf 44535523123217)) (node (lf 140203773485263) (lf 16375873652) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 5301739535) (lf 139651063988252) (lf 5301739535) (lf 5301739535)) (node (lf 103915996881045) (lf 9371900851529957670964) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510288981) (lf 801737500090843148) (lf 6510288981) (lf 6510288981)) (node (lf 9298276040563618513108) (lf 936845490925469738) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12416360585) (lf 1144030866671910996) (lf 12416360585) (lf 12416360585)) (node (lf 8523358271) (lf 9298276019115222040654) (lf 8523358271) (lf 8523358271)) (node (lf 1876163) (lf 7674692289463813898254) (lf 1876163) (lf 1876163)) (node (lf 139104664527069) (lf 1062977067220303976) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 11879637129) (lf 7822347307946563190800) (lf 11879637129) (lf 11879637129)) (node (lf 128107132035271) (lf 14161428530) (lf 128107132035271) (lf 128107132035271)) (node (lf 16175145189) (lf 747687708834709540) (lf 16175145189) (lf 16175145189)) (node (lf 3178813) (lf 130855037943876) (lf 3178813) (lf 3178813)))) (node (node (node (lf 1122313) (lf 3441021) (lf 1122313) (lf 1122313)) (node (lf 1080969475564863632) (lf 7600923344060025405484) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 132506252353743) (lf 8781713103371979554824) (lf 132506252353743) (lf 132506252353743)) (node (lf 1657386792527921232) (lf 1071953479344177188) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1225023080250851340) (lf 927848737702264884) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 11437512784544167936022) (lf 9298059838636526469184) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 761931) (lf 7674692288364302270476) (lf 761931) (lf 761931)) (node (lf 16712130791) (lf 8560226092389193351210) (lf 16712130791) (lf 16712130791))) (node (node (lf 10478164998020038606868) (lf 1144046255204073507) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 106115557171377) (lf 9298276029010826690656) (lf 106115557171377) (lf 106115557171377)) (node (lf 7852630117) (lf 134149948997646) (lf 7852630117) (lf 7852630117)) (node (lf 140204511772910) (lf 114361155321906) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 1044931881714614408) (lf 9372026932528314974224) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1695947) (lf 6272523563778688778248) (lf 1695947) (lf 1695947)) (node (lf 15906726059) (lf 11141382182) (lf 15906726059) (lf 15906726059)) (lf 3424585)))) (node (node (node (node (lf 1204357) (lf 3473761) (lf 1204357) (lf 1204357)) (node (lf 97318390292645) (lf 1116991671687872540) (lf 97318390292645) (lf 97318390292645)) (node (lf 15906414733) (lf 81372987424776) (lf 15906414733) (lf 15906414733)) (node (lf 15906726061) (lf 846774597218435122) (lf 15906726061) (lf 15906726061))) (node (node (lf 2885787659) (lf 1080953530431176720) (lf 2885787659) (lf 2885787659)) (node (lf 64324987412501) (lf 9371954890327439704108) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327135043605) (lf 828750301762093068) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880243) (lf 114360215797796) (lf 16577880243) (lf 16577880243))) (node (node (lf 7674566190327676371080) (lf 954868685058244672) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16845791403) (lf 9298276011418640646208) (lf 16845791403) (lf 16845791403)) (node (lf 8389369885) (lf 96767761825806) (lf 8389369885) (lf 8389369885)) (node (lf 2056315) (lf 855785096081817656) (lf 2056315) (lf 2056315))) (node (node (lf 1351843) (lf 1116971880478375952) (lf 1351843) (lf 1351843)) (node (lf 15369674949) (lf 116010423418930) (lf 15369674949) (lf 15369674949)) (node (lf 7449927719) (lf 93468420816916) (lf 7449927719) (lf 7449927719)) (node (lf 3408145) (lf 104466221613116) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2483101701) (lf 3309933) (lf 2483101701) (lf 2483101701)) (node (lf 130304812884133) (lf 1135017065582231580) (lf 130304812884133) (lf 130304812884133)) (node (lf 131405666967695) (lf 6272640657369000624136) (lf 131405666967695) (lf 131405666967695)) (node (lf 69826438324303) (lf 1098981673909780540) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 9887652997286160605188) (lf 113262784528412) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 103915996995749) (lf 9150485879449511854132) (lf 103915996995749) (lf 103915996995749)) (node (lf 729111) (lf 6936723446222775697420) (lf 729111) (lf 729111)) (node (lf 139104664576213) (lf 7674692302657953431590) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14295408787) (lf 1144024267454660680) (lf 14295408787) (lf 14295408787)) (node (lf 68723570745373) (lf 9372062992111659581512) (lf 68723570745373) (lf 68723570745373)) (node (lf 123709823844560) (lf 8781415869095107444750) (lf 123709823844560) (lf 123709823844560)) (node (lf 68727732084797) (lf 1062953977476120638) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 125906229502117) (lf 7600923328666862616592) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874309) (lf 1062965521945559082) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282196226605860044900) (lf 101165002326036) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3162411) (lf 134153036005436) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221798021) (lf 3375481) (lf 13221798021) (lf 13221798021)) (node (lf 7449403407) (lf 1144037459110920220) (lf 7449403407) (lf 7449403407)) (node (lf 62128917192777) (lf 7010591485112017682440) (lf 62128917192777) (lf 62128917192777)) (node (lf 1080995317913796814) (lf 6936741473815424745508) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 113809185431687) (lf 878307491996762156) (lf 113809185431687) (lf 113809185431687)) (node (lf 6936804533563976614036) (lf 9371954894725486215220) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8120967257) (lf 882802293383659532) (lf 8120967257) (lf 8120967257)) (node (lf 9298262528114529304756) (lf 1098975077511102506) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14563942537) (lf 1117015865977405536) (lf 14563942537) (lf 14563942537)) (node (lf 17114341567) (lf 9150593983432754987092) (lf 17114341567) (lf 17114341567)) (node (lf 1892547) (lf 103363622961166) (lf 1892547) (lf 1892547)) (node (lf 1139548161054703836) (lf 1071986465498316908) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 12416589989) (lf 9298086833846011674640) (lf 12416589989) (lf 12416589989)) (node (lf 128107668906181) (lf 14161477688) (lf 128107668906181) (lf 128107668906181)) (node (lf 16712081641) (lf 882795697656070180) (lf 16712081641) (lf 16712081641)) (node (lf 3408193) (lf 127557308317776) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1188989885118226438) (lf 3408255) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 11289920812058490978322) (lf 9150449846254446313516) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 14027399313) (lf 6051171644292049518604) (lf 14027399313) (lf 14027399313)) (node (lf 132507192074417) (lf 9002812838871671652388) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 88520417992845) (lf 1008913530995081268) (lf 88520417992845) (lf 88520417992845)) (node (lf 8120705081) (lf 8855365002464456196160) (lf 8120705081) (lf 8120705081)) (node (lf 614427) (lf 104463000387596) (lf 614427) (lf 614427)) (node (lf 2039929) (lf 8707908131370195288106) (lf 2039929) (lf 2039929))) (node (node (lf 12819112079) (lf 1135043453861691427) (lf 12819112079) (lf 12819112079)) (node (lf 565315) (lf 9372063014101892137072) (lf 565315) (lf 565315)) (node (lf 7852564517) (lf 96767761874964) (lf 7852564517) (lf 7852564517)) (node (lf 1148555360443678910) (lf 7010609525898806263864) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1400875) (lf 810742494416699420) (lf 1400875) (lf 1400875)) (node (lf 13893197963) (lf 7674476113383164837896) (lf 13893197963) (lf 13893197963)) (node (lf 16846250155) (lf 846770199171924010) (lf 16846250155) (lf 16846250155)) (lf 3457359)))) (node (node (node (node (lf 1204359) (lf 3162467) (lf 1204359) (lf 1204359)) (node (lf 103915460059301) (lf 927847081589604380) (lf 103915460059301) (lf 103915460059301)) (node (lf 1062963874826322060) (lf 96767761776648) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 16980517101) (lf 1098976176351641650) (lf 16980517101) (lf 16980517101))) (node (node (lf 11476787339) (lf 1135014318145765392) (lf 11476787339) (lf 11476787339)) (node (lf 31339638464533) (lf 9372062976718496792620) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726246480931749908) (lf 1062937482385784844) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 68727597867123) (lf 9003074047650059616292) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3422724115) (lf 1080969474624847936) (lf 3422724115) (lf 3422724115)) (node (lf 137451571396778) (lf 9371873840927309676616) (lf 137451571396778) (lf 137451571396778)) (node (lf 1810645) (lf 792723703900438542) (lf 1810645) (lf 1810645)) (node (lf 8523833459) (lf 1071957878195994680) (lf 8523833459) (lf 8523833459))) (node (node (lf 1351717) (lf 7084324422609508073488) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 134154579869812) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 855780696156258324) (lf 15638257831) (lf 15638257831)) (node (lf 3522835) (lf 107764756545596) (lf 3522835) (lf 3522835)))) (node (node (node (lf 2483200005) (lf 3408241) (lf 2483200005) (lf 2483200005)) (node (lf 8707655931444491223180) (lf 1080977167783411740) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1071971074416656582) (lf 6936741458422261956616) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 8523735143) (lf 13154648132) (lf 8523735143) (lf 8523735143))) (node (node (lf 95117487743109) (lf 123158389325852) (lf 95117487743109) (lf 95117487743109)) (node (lf 134702322573477) (lf 8265069185507607035956) (lf 134702322573477) (lf 134702322573477)) (node (lf 1777875) (lf 792727002301153292) (lf 1777875) (lf 1777875)) (node (lf 139104933028021) (lf 8707908129171172032550) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14295670933) (lf 1008919579315667022) (lf 14295670933) (lf 14295670933)) (node (lf 16980123837) (lf 9150539936938691559502) (lf 16980123837) (lf 16980123837)) (node (lf 123709555343520) (lf 936845489046421518) (lf 123709555343520) (lf 123709555343520)) (node (lf 14020088513050675347516) (lf 1044942877501489220) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 843815) (lf 9150449830861283524624) (lf 843815) (lf 843815)) (node (lf 99135754527527676485877828) (lf 116011094638652) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 13282196226605860028488) (lf 103364025614356) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3457327) (lf 129755123646526) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2617319431) (lf 3473785) (lf 2617319431) (lf 2617319431)) (node (lf 12953460909) (lf 1135043453861691420) (lf 12953460909) (lf 12953460909)) (node (lf 12396716465226540187664) (lf 8781496930589865377800) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1974385) (lf 8781415881189735350308) (lf 1974385) (lf 1974385))) (node (node (lf 927820697673220230) (lf 1008913530458210348) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 9002857884217955877012) (lf 9298276004821570879540) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16711885013) (lf 1071953477733564428) (lf 16711885013) (lf 16711885013)) (node (lf 8523817079) (lf 7231970447087142141994) (lf 8523817079) (lf 8523817079))) (node (node (lf 118757994430600) (lf 1144037461594194016) (lf 118757994430600) (lf 118757994430600)) (node (lf 1441187619047702584) (lf 9298239993616737894484) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925283) (lf 8781587005880947834894) (lf 1925283) (lf 1925283)) (node (lf 9335178535360133824700) (lf 16376004724) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 15637880997) (lf 9150539902853831098384) (lf 15637880997) (lf 15637880997)) (node (lf 7969930299079227113608) (lf 12617146428) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449976939) (lf 96768164626470) (lf 7449976939) (lf 7449976939)) (node (lf 3522881) (lf 134154378182736) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1122439) (lf 3539327) (lf 1122439) (lf 1122439)) (node (lf 16308920467) (lf 9298059827641410191404) (lf 16308920467) (lf 16308920467)) (node (lf 123709085524113) (lf 6936615359831718608908) (lf 123709085524113) (lf 123709085524113)) (node (lf 132506789224625) (lf 8707691955289546227748) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 114908697059465) (lf 1135006070465789987) (lf 114908697059465) (lf 114908697059465)) (node (lf 16711622837) (lf 8265096213702441074752) (lf 16711622837) (lf 16711622837)) (node (lf 1810635) (lf 8707800028486463782924) (lf 1810635) (lf 1810635)) (node (lf 13872496543863466033208) (lf 129753781469226) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1556622) (lf 1144050655733727352) (lf 1556622) (lf 1556622)) (node (lf 1613893) (lf 116010289037324) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 1062937482922655764) (lf 15638241477) (lf 15638241477)) (node (lf 3326211) (lf 103366441533496) (lf 3326211) (lf 3326211))) (node (node (lf 1053936882281627786) (lf 954857684640038940) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14027415693) (lf 76974940848136) (lf 14027415693) (lf 14027415693)) (node (lf 68727060930667) (lf 1098971778305130538) (lf 68727060930667) (lf 68727060930667)) (lf 3375445)))) (node (node (node (node (lf 1335435) (lf 3178857) (lf 1335435) (lf 1335435)) (node (lf 130303739125901) (lf 1116998268757737500) (lf 130303739125901) (lf 130303739125901)) (node (lf 1695823) (lf 936836692550746120) (lf 1695823) (lf 1695823)) (node (lf 139104127590573) (lf 1044936279357980728) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1155085) (lf 94568939094044) (lf 1155085) (lf 1155085)) (node (lf 64325524299813) (lf 7822284277342989189172) (lf 64325524299813) (lf 64325524299813)) (node (lf 134704470204565) (lf 6789140486433576091660) (lf 134704470204565) (lf 134704470204565)) (node (lf 66528305913909) (lf 792727004045983782) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1220629) (lf 1116999922857476160) (lf 1220629) (lf 1220629)) (node (lf 35738221977629) (lf 9298113886230101524552) (lf 35738221977629) (lf 35738221977629)) (node (lf 778319) (lf 8560036925811680657422) (lf 778319) (lf 778319)) (node (lf 16980599019) (lf 882808892869345340) (lf 16980599019) (lf 16980599019))) (node (node (lf 10773348927598900822020) (lf 7084360451406527102992) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15503794375) (lf 950362886474530852) (lf 15503794375) (lf 15503794375)) (node (lf 16577781927) (lf 1098975076034707476) (lf 16577781927) (lf 16577781927)) (node (lf 3440925) (lf 114361826410556) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10000343173) (lf 3506545) (lf 10000343173) (lf 10000343173)) (node (lf 4228210727) (lf 1008922871206674460) (lf 4228210727) (lf 4228210727)) (node (lf 1071970524325265550) (lf 801737499822407688) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 132507192090831) (lf 1062977066146562152) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 774698310208405636) (lf 136352529055772) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 134702859493557) (lf 8265096207105371308084) (lf 134702859493557) (lf 134702859493557)) (node (lf 2023635) (lf 8560054939110678544396) (lf 2023635) (lf 2023635)) (node (lf 139104664461525) (lf 801737502104109098) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 188423) (lf 1008922877850550356) (lf 188423) (lf 188423)) (node (lf 139100905971885) (lf 9298167932724164952142) (lf 139100905971885) (lf 139100905971885)) (node (lf 106994141370981130044981282) (lf 11812323342) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 14020088509751603462204) (lf 1062963873080770640) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 12416508069) (lf 8855337954478412857360) (lf 12416508069) (lf 12416508069)) (node (lf 99135754527527676485861384) (lf 129756533489772) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136904835915977) (lf 114359142055956) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391797) (lf 9002947964452679057476) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11208351879) (lf 3219847) (lf 11208351879) (lf 11208351879)) (node (lf 12953460881) (lf 8264952087519248678956) (lf 12953460881) (lf 12953460881)) (node (lf 14027448465) (lf 8707800026287440527368) (lf 14027448465) (lf 14027448465)) (node (lf 62129722695761) (lf 882802294994272292) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 44531361898505) (lf 1135014320024813612) (lf 44531361898505) (lf 44531361898505)) (node (lf 4228325415) (lf 7822320312737077985344) (lf 4228325415) (lf 4228325415)) (node (lf 1843417) (lf 8707691942095406694412) (lf 1843417) (lf 1843417)) (node (lf 8523800679) (lf 9002857878166480322602) (lf 8523800679) (lf 8523800679))) (node (node (lf 1946378259) (lf 1135039055815114787) (lf 1946378259) (lf 1946378259)) (node (lf 175926223028280) (lf 9372081013107238862932) (lf 175926223028280) (lf 175926223028280)) (node (lf 7315726437) (lf 127552879132686) (lf 7315726437) (lf 7315726437)) (node (lf 14093884496544902398014) (lf 9002857882564526833714) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 15637815433) (lf 9150593946049359642640) (lf 15637815433) (lf 15637815433)) (node (lf 8560262142083443753096) (lf 15973638254) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449960491) (lf 936839992696242214) (lf 7449960491) (lf 7449960491)) (node (lf 3227973) (lf 130857722298476) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1122437) (lf 107212047613968) (lf 1122437) (lf 1122437)) (node (lf 31339638579237) (lf 8265096202707324796972) (lf 31339638579237) (lf 31339638579237)) (node (lf 696403) (lf 78074720927756) (lf 696403) (lf 696403)) (node (lf 1085498367919390896) (lf 7674692301558441803812) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 88520417976457) (lf 1144013272338382900) (lf 88520417976457) (lf 88520417976457)) (node (lf 12819341491) (lf 9371900858127027437632) (lf 12819341491) (lf 12819341491)) (node (lf 2056395) (lf 8781695091172493295628) (lf 2056395) (lf 2056395)) (node (lf 136905775554745) (lf 846774598292176946) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12953329809) (lf 774698303697944592) (lf 12953329809) (lf 12953329809)) (node (lf 97926681115941660810297348) (lf 116009215311886) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676901) (lf 6567779561946705330196) (lf 15906676901) (lf 15906676901)) (node (lf 3211529) (lf 9002947957855609290808) (lf 3211529) (lf 3211529))) (node (node (lf 59926403964965) (lf 1135001672419213340) (lf 59926403964965) (lf 59926403964965)) (node (lf 14832771269) (lf 792711608869699592) (lf 14832771269) (lf 14832771269)) (node (lf 13429734148749317144620) (lf 103365905481788) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3490133))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375457) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59927477723173) (lf 954862082686615580) (lf 59927477723173) (lf 59927477723173)) (node (lf 15906513037) (lf 720657313366704136) (lf 15906513037) (lf 15906513037)) (node (lf 132507057873069) (lf 130853696176238) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1646729) (lf 878307490117713936) (lf 1646729) (lf 1646729)) (node (lf 64325524299827) (lf 8855446056262632734764) (lf 64325524299827) (lf 64325524299827)) (node (lf 1990867) (lf 765699906978791436) (lf 1990867) (lf 1990867)) (node (lf 16577896691) (lf 104464611000356) (lf 16577896691) (lf 16577896691))) (node (node (lf 114910844559501) (lf 927847087293972544) (lf 114910844559501) (lf 114910844559501)) (node (lf 12819259563) (lf 9150666030031676768320) (lf 12819259563) (lf 12819259563)) (node (lf 6510321693) (lf 134149814779916) (lf 6510321693) (lf 6510321693)) (node (lf 9187586568371679461560) (lf 1098976177425383474) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 319523) (lf 954842291477118992) (lf 319523) (lf 319523)) (node (lf 125908377215173) (lf 116009483894820) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892455) (lf 792727002838024212) (lf 1892455) (lf 1892455)) (node (lf 3244301) (lf 130854232637496) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1089541) (lf 3178861) (lf 1089541) (lf 1089541)) (node (lf 130304812916909) (lf 1008916274136809500) (lf 130304812916909) (lf 130304812916909)) (node (lf 100949364644900102929432590) (lf 6936714436824497684488) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826572574799) (lf 1044938478381236284) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 9887652990688889487364) (lf 107215269134364) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 103916265447603) (lf 9371810779537410097204) (lf 103916265447603) (lf 103916265447603)) (node (lf 9003002017000365523092) (lf 8781388846397831544844) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104933028083) (lf 7010591501604692099110) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10182836931262867980292) (lf 1144019866924638272) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 33538661785629) (lf 9298239987019668127816) (lf 33538661785629) (lf 33538661785629)) (node (lf 1585320401457348696) (lf 7674611224670521081870) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 2056435) (lf 1098981674983522364) (lf 2056435) (lf 2056435))) (node (node (lf 12148056197) (lf 9297969740255699828752) (lf 12148056197) (lf 12148056197)) (node (lf 8486430125394151096454) (lf 950362886608748582) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642341) (lf 97866467393556) (lf 66528037642341) (lf 66528037642341)) (node (lf 3260709) (lf 9003074060844199149628) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221601413) (lf 3195253) (lf 13221601413) (lf 13221601413)) (node (lf 7449436175) (lf 1080987063388209180) (lf 7449436175) (lf 7449436175)) (node (lf 62128917192783) (lf 1071953477465128968) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203773452495) (lf 6936723459416915230756) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 9731956875) (lf 864785690750451747) (lf 9731956875) (lf 9731956875)) (node (lf 134702859460773) (lf 8855446060660679245876) (lf 134702859460773) (lf 134702859460773)) (node (lf 5973385289) (lf 828759097855115276) (lf 5973385289) (lf 5973385289)) (node (lf 9298276040563618513076) (lf 1044931881982558250) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14563844233) (lf 1080987066810892384) (lf 14563844233) (lf 14563844233)) (node (lf 8523358271) (lf 9372062995410194464846) (lf 8523358271) (lf 8523358271)) (node (lf 1876131) (lf 8560136005003482988558) (lf 1876131) (lf 1876131)) (node (lf 139104664527037) (lf 1071984266475061352) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 15637815463) (lf 8265069165716397735952) (lf 15637815463) (lf 15637815463)) (node (lf 119311039013061) (lf 950362887816708152) (lf 119311039013061) (lf 119311039013061)) (node (lf 16712016101) (lf 765702107344224292) (lf 16712016101) (lf 16712016101)) (node (lf 3277117) (lf 134153572876356) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1188959098322862084) (lf 3506557) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1466419) (lf 7822284272944942678060) (lf 1466419) (lf 1466419)) (node (lf 132505178595473) (lf 129751499767816) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507192107241) (lf 11812503588) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1225023080250851336) (lf 954862087988478004) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1515577) (lf 9371846814931498893376) (lf 1515577) (lf 1515577)) (node (lf 1007709) (lf 8707709956493916209164) (lf 1007709) (lf 1007709)) (node (lf 17114783987) (lf 8707800044979138199594) (lf 17114783987) (lf 17114783987))) (node (node (lf 10478164998020038606860) (lf 1144046257687216240) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 106115557171361) (lf 9372063005305799114848) (lf 106115557171361) (lf 106115557171361)) (node (lf 7315693637) (lf 738678309751390228) (lf 7315693637) (lf 7315693637)) (node (lf 140204511772862) (lf 127555295051826) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 1044936279761125512) (lf 9298275985030361579536) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1925323) (lf 792710509358055432) (lf 1925323) (lf 1925323)) (node (lf 16846282987) (lf 96768433061930) (lf 16846282987) (lf 16846282987)) (lf 3457353)))) (node (node (node (node (lf 1335429) (lf 3490145) (lf 1335429) (lf 1335429)) (node (lf 103915728511147) (lf 1135006070465789980) (lf 103915728511147) (lf 103915728511147)) (node (lf 15906611341) (lf 738678308946083848) (lf 15906611341) (lf 15906611341)) (node (lf 139104396091621) (lf 936846589766008882) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9597722763) (lf 1080971122617221136) (lf 9597722763) (lf 9597722763)) (node (lf 33538930286629) (lf 9150666019036560490540) (lf 33538930286629) (lf 33538930286629)) (node (lf 102762974726248130400632900) (lf 846764700271607820) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16846315699) (lf 8707908128071660404772) (lf 16846315699) (lf 16846315699))) (node (node (lf 7674638247921714299016) (lf 954870336271843392) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 104466222563498) (lf 9372062987713613070400) (lf 104466222563498) (lf 104466222563498)) (node (lf 15101305045) (lf 846764700405825550) (lf 15101305045) (lf 15101305045)) (node (lf 8523849851) (lf 936849889374634040) (lf 8523849851) (lf 8523849851))) (node (node (lf 1368227) (lf 1134986279256293392) (lf 1368227) (lf 1368227)) (node (lf 14295801989) (lf 116011094507580) (lf 14295801989) (lf 14295801989)) (node (lf 16040927463) (lf 801737500627714068) (lf 16040927463) (lf 16040927463)) (node (lf 3457297) (lf 7674728343549600366652) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630585349) (lf 3342701) (lf 4630585349) (lf 4630585349)) (node (lf 130303739076749) (lf 1144024264971190300) (lf 130303739076749) (lf 130303739076749)) (node (lf 113813078204559) (lf 6936723444023752441864) (lf 113813078204559) (lf 113813078204559)) (node (lf 8523735147) (lf 12617777212) (lf 8523735147) (lf 8523735147))) (node (node (lf 95117487743115) (lf 116559171977244) (lf 95117487743115) (lf 95117487743115)) (node (lf 103915996995733) (lf 9298059832039456702516) (lf 103915996995733) (lf 103915996995733)) (node (lf 974919) (lf 8560036924712169029644) (lf 974919) (lf 974919)) (node (lf 139104664576181) (lf 8560136018197622521894) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 117110136283283) (lf 1144024269602144328) (lf 117110136283283) (lf 117110136283283)) (node (lf 11658630518499183001628) (lf 9372081006510169096264) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 1013430876934635680) (lf 828759097989333006) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 68727329366077) (lf 1098982774495150142) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8412526040113556504708) (lf 7822284257551779889168) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120437257) (lf 14161362986) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282160193960349040712) (lf 7010609506107596963860) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3309867) (lf 8781587032269226901566) (lf 3309867) (lf 3309867)))) (node (node (node (lf 7231862348606289805445) (lf 3408249) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1360147564766511142) (lf 1117024657037197340) (lf 1360147564766511142) (lf 1360147564766511142)) (node (lf 53331750363153) (lf 7231970428395444469768) (lf 53331750363153) (lf 53331750363153)) (node (lf 1144046262788374734) (lf 7674611236765148987428) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 13892722831) (lf 1008900880973791267) (lf 13892722831) (lf 13892722831)) (node (lf 9002857885867424759972) (lf 9150666023434607001652) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8120901705) (lf 936845488912203788) (lf 8120901705) (lf 8120901705)) (node (lf 9298276040562678857908) (lf 11812552746) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 14564139169) (lf 1135030262339436640) (lf 14564139169) (lf 14564139169)) (node (lf 2089151) (lf 9298167936022699835476) (lf 2089151) (lf 2089151)) (node (lf 1892515) (lf 8781532962685419290638) (lf 1892515) (lf 1892515)) (node (lf 1139548161054703804) (lf 1099008063262589036) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 11879620745) (lf 9371873810140984098832) (lf 11879620745) (lf 11879620745)) (node (lf 128106595131529) (lf 950363987596787772) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175145161) (lf 1062939682751217700) (lf 16175145161) (lf 16175145161)) (node (lf 3440961) (lf 8781713142954398154832) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1188989885118226436) (lf 3441023) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 12148170899) (lf 9298023798844391161900) (lf 12148170899) (lf 12148170899)) (node (lf 16175079633) (lf 6124958620587021942796) (lf 16175079633) (lf 16175079633)) (node (lf 132507191877809) (lf 97867541135396) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 97316511015053) (lf 1080962874132037667) (lf 97316511015053) (lf 97316511015053)) (node (lf 66524816023605) (lf 9150512907644345892928) (lf 66524816023605) (lf 66524816023605)) (node (lf 1007643) (lf 7674728317161321299980) (lf 1007643) (lf 1007643)) (node (lf 66528306077753) (lf 8781695107665167712298) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1310862) (lf 1135043456478969976) (lf 1310862) (lf 1310862)) (node (lf 1614019) (lf 9372081028500401651824) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 801728704534691860) (lf 6778560549) (lf 6778560549)) (node (lf 3162371) (lf 7674692312553558081592) (lf 3162371) (lf 3162371))) (node (node (lf 10994736873683535806474) (lf 864785690750451740) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 15772246155) (lf 8559919828922833928200) (lf 15772246155) (lf 15772246155)) (node (lf 15772246187) (lf 882798996190953514) (lf 15772246187) (lf 15772246187)) (lf 3490127)))) (node (node (node (node (lf 1335431) (lf 3195235) (lf 1335431) (lf 1335431)) (node (lf 95119232770189) (lf 954868679756480540) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062970472298791052) (lf 801728703729385480) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 139104396091565) (lf 11946688562) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 13624270987) (lf 1143993478645309456) (lf 13624270987) (lf 13624270987)) (node (lf 64325255864357) (lf 9372080991117006307372) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704738771141) (lf 10738565132) (lf 134704738771141) (lf 134704738771141)) (node (lf 68727329415253) (lf 129753378816036) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 82814444134824463330082835) (lf 1080969471201927232) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 137451705614506) (lf 8265096218100487585864) (lf 137451705614506) (lf 137451705614506)) (node (lf 16980353237) (lf 6936714440123032567822) (lf 16980353237) (lf 16980353237)) (node (lf 8523833451) (lf 1098979475960266808) (lf 8523833451) (lf 8523833451))) (node (node (lf 10773132750418740527108) (lf 8855211853688846254096) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5302198343) (lf 1728672) (lf 5302198343) (lf 5302198343)) (node (lf 16577847527) (lf 882802293920530452) (lf 16577847527) (lf 16577847527)) (node (lf 3277077) (lf 8560226102284798001212) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630683653) (lf 3441009) (lf 4630683653) (lf 4630683653)) (node (lf 8707709976289488486540) (lf 1117005965339246620) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 936862535504150670) (lf 7674611221371986198536) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 7449927759) (lf 1062963872007028816) (lf 7449927759) (lf 7449927759))) (node (node (lf 9731940485) (lf 131952334995484) (lf 9731940485) (lf 9731940485)) (node (lf 134702322573461) (lf 9150512901047276126260) (lf 134702322573461) (lf 134702322573461)) (node (lf 1777863) (lf 6789167508031340363788) (lf 1777863) (lf 1777863)) (node (lf 136905641205973) (lf 8781695105466144456742) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 117110136283269) (lf 1117005970372755534) (lf 117110136283269) (lf 117110136283269)) (node (lf 12685058221) (lf 9298113889528636407886) (lf 12685058221) (lf 12685058221)) (node (lf 843877) (lf 1044931880103510030) (lf 843877) (lf 843877)) (node (lf 14020088513050675216444) (lf 1062957276011003972) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 15503515783) (lf 9298023783451228373008) (lf 15503515783) (lf 15503515783)) (node (lf 99135164195684672269221896) (lf 116011631509572) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 136905372803303) (lf 104463537258516) (lf 136905372803303) (lf 136905372803303)) (node (lf 3506479) (lf 130854635290686) (lf 3506479) (lf 3506479)))) (node (node (node (lf 9597689991) (lf 3506553) (lf 9597689991) (lf 9597689991)) (node (lf 11879686289) (lf 1144050653250650140) (lf 11879686289) (lf 11879686289)) (node (lf 14027448521) (lf 103363220307976) (lf 14027448521) (lf 14027448521)) (node (lf 62129856946281) (lf 93469494558756) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1187857) (lf 1080971124496269356) (lf 1187857) (lf 1187857)) (node (lf 9002857885867424645268) (lf 9372062981116543303732) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1777877) (lf 1098975075497836556) (lf 1777877) (lf 1777877)) (node (lf 8121147495) (lf 7674692304856976687146) (lf 8121147495) (lf 8121147495))) (node (node (lf 118759605141652) (lf 1144037459110920259) (lf 118759605141652) (lf 118759605141652)) (node (lf 1441187619047702584) (lf 9372026969911710318676) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990851) (lf 114358739402766) (lf 1990851) (lf 1990851)) (node (lf 1139544861982818492) (lf 6936804531906789441586) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 15637717129) (lf 9298113855443775946768) (lf 15637717129) (lf 15637717129)) (node (lf 8560226109437932765320) (lf 14161510460) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8255283307) (lf 801732003874881574) (lf 8255283307) (lf 8255283307)) (node (lf 3547567) (lf 129757942218856) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13490004103) (lf 107215269134371) (lf 13490004103) (lf 13490004103)) (node (lf 1089970077883973778) (lf 8265069181109560524844) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 132505178546321) (lf 8559928838321111941132) (lf 132505178546321) (lf 132505178546321)) (node (lf 1085498367919587536) (lf 9002839860469435924516) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 97317584773263) (lf 1135006073083625524) (lf 97317584773263) (lf 97317584773263)) (node (lf 16711622837) (lf 8855392024062220468288) (lf 16711622837) (lf 16711622837)) (node (lf 2056413) (lf 8781587004781436207116) (lf 2056413) (lf 2056413)) (node (lf 13872496543862660726840) (lf 130853293113386) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1319057) (lf 1144050657881211000) (lf 1319057) (lf 1319057)) (node (lf 55531042054213) (lf 950357387305697292) (lf 55531042054213) (lf 55531042054213)) (node (lf 15638241445) (lf 1071944682177413140) (lf 15638241445) (lf 15638241445)) (node (lf 3350935) (lf 8707718987882426777656) (lf 3350935) (lf 3350935))) (node (node (lf 1417261) (lf 1008900880973791260) (lf 1417261) (lf 1417261)) (node (lf 15906463941) (lf 720654014831771656) (lf 15906463941) (lf 15906463941)) (node (lf 68727060930661) (lf 11409817642) (lf 68727060930661) (lf 68727060930661)) (lf 3391829)))) (node (node (node (node (lf 1597579) (lf 3211625) (lf 1597579) (lf 1597579)) (node (lf 103915728511141) (lf 1135012667535654940) (lf 103915728511141) (lf 103915728511141)) (node (lf 61028331806735) (lf 1044923083607834632) (lf 61028331806735) (lf 61028331806735)) (node (lf 15906676909) (lf 1098979474886524984) (lf 15906676909) (lf 15906676909))) (node (node (lf 15944059559947) (lf 107213926793244) (lf 15944059559947) (lf 15944059559947)) (node (lf 64325524299797) (lf 8265006135112823734324) (lf 64325524299797) (lf 64325524299797)) (node (lf 9003002018649834406084) (lf 6936714439023520940044) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727329300565) (lf 6936741474914936373286) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 29139004465171) (lf 1135012670153392192) (lf 29139004465171) (lf 29139004465171)) (node (lf 68723839311925) (lf 9371900862525073948744) (lf 68723839311925) (lf 68723839311925)) (node (lf 1040479) (lf 8707610878401625505806) (lf 1040479) (lf 1040479)) (node (lf 2072827) (lf 936852088397889596) (lf 2072827) (lf 2072827))) (node (node (lf 88255274414894044026257412) (lf 7822230214356251344912) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13490512007) (lf 950373881590972452) (lf 13490512007) (lf 13490512007)) (node (lf 15503777959) (lf 11812372500) (lf 15503777959) (lf 15503777959)) (node (lf 3522845) (lf 8707908141265799938108) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074084997) (lf 3539313) (lf 11074084997) (lf 11074084997)) (node (lf 2886000655) (lf 1080980466318344220) (lf 2886000655) (lf 2886000655)) (node (lf 1712209) (lf 882802293115224072) (lf 1712209) (lf 1712209)) (node (lf 140203907735783) (lf 15570567272) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1171471) (lf 138549404860444) (lf 1171471) (lf 1171471)) (node (lf 101716973625493) (lf 8855392017465150701620) (lf 101716973625493) (lf 101716973625493)) (node (lf 2023623) (lf 8707628891700623392780) (lf 2023623) (lf 2023623)) (node (lf 139104664461493) (lf 828759099868381226) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10805747849) (lf 1117009268907638868) (lf 10805747849) (lf 10805747849)) (node (lf 1135012671898681516) (lf 9371954909019137376334) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1892581) (lf 6936804512115580141582) (lf 1892581) (lf 1892581)) (node (lf 139105067245805) (lf 1071971072335528016) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 11208532105) (lf 9150485859658302554128) (lf 11208532105) (lf 11208532105)) (node (lf 114912455614661) (lf 134154580000884) (lf 114912455614661) (lf 114912455614661)) (node (lf 16712016103) (lf 8707908119275567382548) (lf 16712016103) (lf 16712016103)) (node (lf 3359031) (lf 114362363281476) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355835527) (lf 3375485) (lf 13355835527) (lf 13355835527)) (node (lf 16174817457) (lf 9297969755648862617644) (lf 16174817457) (lf 16174817457)) (node (lf 123709085573321) (lf 114358336749576) (lf 123709085573321) (lf 123709085573321)) (node (lf 13577312605488510992464) (lf 936845490522816548) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 44531361882121) (lf 1144021519279570988) (lf 44531361882121) (lf 44531361882121)) (node (lf 4228276247) (lf 8265042170506912530496) (lf 4228276247) (lf 4228276247)) (node (lf 16711885001) (lf 101164465455116) (lf 16711885001) (lf 16711885001)) (node (lf 1040503) (lf 103365502009386) (lf 1040503) (lf 1040503))) (node (node (lf 33537050976269) (lf 1135039058432458864) (lf 33537050976269) (lf 33537050976269)) (node (lf 175926223011896) (lf 9150666047623862812768) (lf 175926223011896) (lf 175926223011896)) (node (lf 7852597349) (lf 8781713106670514438158) (lf 7852597349) (lf 7852597349)) (node (lf 14093884496544365527102) (lf 103366038880306) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 15637880969) (lf 9298167898639304491024) (lf 15637880969) (lf 15637880969)) (node (lf 1663051) (lf 16376291444) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 1044926383753330726) (lf 16040960235) (lf 16040960235)) (node (lf 3260741) (lf 134156257230956) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13490004101) (lf 878300893047848976) (lf 13490004101) (lf 13490004101)) (node (lf 31339638579221) (lf 8855392013067104190508) (lf 31339638579221) (lf 31339638579221)) (node (lf 942163) (lf 792714907673067532) (lf 942163) (lf 942163)) (node (lf 1085498367650955440) (lf 8560136017098110894116) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 97316510998665) (lf 1144021519816441908) (lf 97316510998665) (lf 97316510998665)) (node (lf 12819341483) (lf 8855446067257749012544) (lf 12819341483) (lf 12819341483)) (node (lf 137453719142602) (lf 127552744914956) (lf 137453719142602) (lf 137453719142602)) (node (lf 136905641238745) (lf 855781797546934322) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 15100813457) (lf 810727101253779472) (lf 15100813457) (lf 15100813457)) (node (lf 11953940565910645915652) (lf 950362884998135822) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16443547845) (lf 6789140490831622602772) (lf 16443547845) (lf 16443547845)) (node (lf 3293449) (lf 114361557975096) (lf 3293449) (lf 3293449))) (node (node (lf 33538124898317) (lf 1144008871808172060) (lf 33538124898317) (lf 33538124898317)) (node (lf 15906513093) (lf 6936615357632695353352) (lf 15906513093) (lf 15906513093)) (node (lf 13429788191944845590572) (lf 107763951992900) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3539285))))))
set_option maxRecDepth 524288 in
private def p37559 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x448a89cc4830a2e44e28bcc17702de056c0ab80c722f145f63078603223145ee28c8752a2f304ac03847b98fae1ee28bbd14d22791ed641d87b4a2cb120c89c4861a2ca21828bad0bf0f99455e8ab86f4a19f147c86741378e1e45ca097c137025e00928b9c32b0d3642928b8c3e509fd45be0968024a2db1ab42ad5097899a3f9434e9096a2d70d1c89d516985de459e18e8358a277146c282870f22754596431884ea2c7135c0ab5161824a124a8afc47d0d32124a298c4dd0a614576849835aa2b7135c88451598106401a8abc5b5109d01c603d80710049455634e86f4a2a71b5485950a58a36133428290a48f7f21ac3df5151a1be2132400c397096721ac40084b2a29f1b9c374855aa29b43a41ae44a389ae128a3eac7d70fa9452e43887ed90761fb28a4c61508e6105a8a3c7190ecd451636085170ea1450e1a18358a2831a6c37a513f87ca10d289ec4cd0a0e149a89dc75d21c2149a89cc135094544de26791358b561bda899c09d01c9148e265844d0a4544c60679000a25f121c27f512d8b8644a42ad512b8a3e1b7c88d51298c061c743a651278996113c2925125869605c2891c51709454486435886921a9447e3148662a23b1444238852ea2370d243ae51198dca1b842ad511790c6218439c51158e1e0c94889c345219a4352849d09310d1444632184348e4710b432647218e461c842ad510f890e1c84348510d8e4a0d3c3b6510b819e10da884c4830a2a128a883c483094544161c0849ea20711741f28412a20315c431150ff8906127a407c811101d43f61ef851509fd43ee0bb90c2a147170c85150f98c4a198a237c46f0a5943de35586b90ab543ce37186a70d621c6487950a988fa42a287ac3251c5d43ce3b290f18c7618fc2ad50ef89c6055a85cc31f2171432628f90c8a1db031c0b750eb9fca0d64874c80f10221f4a873c31f211d439626f85cb0e1142be85787f6a1c7136c85d50e1900e437e4358868a1bb1c7c86dc5190c2a1d4a86cc325211d435e38790d58a3e1b7c1a2875ca16f049485b50d389aa43462878530a19f1d74866c86910d61f2c1ac50cb8c521d7a864c505211e42cc43084ab10c6202429350c78dbe0d1485950c58dbe42ca861c34f02e143061cd83da9bff37fc39b50bf90c6218285ec8650ff2124a85dc5110a6142e639b8dff1fc91fe642987f8a16f142c85ac47d098a124c8028fe4a167147c387908f0eba42c643090af90c621b2856c7250dc60d343b350ab89b64262854c4930ff2214c3ce8164a14f163c3b250a58e6e149c6ffcdff10c1428e37185b70ab61c8c31d8764a143120c35b900d0ab5427e2778736a13b1a4c39b509b8d4e1ac42ad479b90c61e6a84cc5130a61425e37a9095901e204442b509390d61f2a848c6e30ecd423e387873687df0fbc27f508d89aa1c120cdc0390335422e28a83810941167e048902c8b3b167c2ce84c0a11317ac3255087812202f2842c7bb0f41420e2bf849d0d9d420607780bca0af165482b507f8b36192a009c59b0bd6004c0dc507d89c61b8c383507b8afe1b1a83cc5df04711f1e41887c6a0ef163c32550758f2e20c43d3507389be17443835071812a07d22ffc5d50bfd0dfe1b6837ea0df064c155868b04ed1f8640287e0a0db0fec20784fea0d70e741ed50698e8e0cfa833c58b0b61419620584fe8eaf195c3ab5063873e0092830c08d0155417e1b6848d06f941760c2856d053a066282dc4d30981212e025849d02711c0e38184b90e1520864258820a0b3177c311505780ba06e23c2c85d0f09415628c8750a0a71544325476f8ede001a828c05d03ea15240dc504f8afa188a826c84b1055412e423885d103d41261b6856b091a0dfa823c18d00920b140d7504588120fdc27f47bb90b61eea413c4fd082d1d5e2ea85890bf614f4413885b10291d3e3a784f70ead212603084c0905f20c44244771822a1f7c3b8879702511dde3bb882ea087209c2fe481b8a7a1ddc40d504186e2017c2198599074d178e2f085e309fd40fe2ef864aa07b06342c0868b035e003413b503b8d161b1a81cc5e503e91eb61b7804d0b060e4a20dc85b0f59004e00981f4882b106c27a8414a06f13841ed482d815620b43c4c8050f1140d63c3903390961f72818c82b0f4b212c3d2502f8ad200d40cf502d8bd607d2815c50f09a214ba814c5750ba5409e2bd874ca04b1a2c15a86caa0473dfc810cf9d06a63ec280fc68b0ae61b1280ec35d10a2214c3e747e790761f9a80dc4db0a61406622c901787ca10da80ac091042202f2809c5eb0c9917b62f681f49e233c4432e8f12a0230c54807c7290e4e156a1eec39d073e06e21ebc3dd096e0f5a806c5e90bce13fa805c3eb09fe179c21e500989c20562803c4e102b5401640485b590c61fda2d9caeb063a2ad229bc5b50a6e16ca6ffc863101137366e681cd1bfd1fbe64181cd19111de63bc87eea0070bcc09a8158a0030e6c1f28457086d3ffe1cd843a9ffb1c943b44ffb88d214442964ff98e3e1d52328c3e50821193e32885490c9d3fde271815a9feb191406a4ff38ae6174a7f8c6090c36156a305c60b0c3a156a7f7c4bf09723fb604383d89fd7196c32c8f9e9fd302040aa4fe785e605627f2c51b098a140c2934fe3812613fa650c11904ed30a60c2819a97d730a4018802d17d530a665080291851) (ReplayFast.packedGroup 6 0x5aa930c42124bf13ac3ad525d87d618f421a48158baa15742d785fd102a207a92dc7ed0849496638792578daa1d6a92ac30d09fd494e2a586c4a4a30254816524f8ede1e82926c5f30cc1492e36a851ea49318e43b051c18d264702923c39b086d46761ca84bb073613fc53283df233949161f48412a4871b5489d46dd872e108a36dc70f1196231c1a0913b0ebe1b7436d862f0b5a1dd63ba881ea48309947a1523f817e039a91ec265188148ee2bc8622a4730f9c27f523789b614b291ac4b70a5948ce28186991fca401424752318e8613fa917c08509be17448f6522d892248ae2da880923a948a6281869d241d489e213914b0ebd489624885b510121492911c4210cbe48863bc883ca43348643b6521f8daa4876387851ea437464439b52198c4a109a89ec4df0ba244f41ec5217872e109a367c62b084d1b2636785430d91485626d8534a427158c61452118a061a64907c525200a124a906c59b0371482e806864ca4130d040ba52078be61d3a902c7190ed1480e3b98794a40318a43b051ff89b214b28fec5a30b560f5c53143b5876a1bc2287c50f09a214b28fdc4d3211547e60268583035d0ed625783b4a3ef16ac37c51e5901609b28f0c7e5100a16ac1da84af0ded476e8f28764a33b18ac210513d897e1c1a893ca71068244ea86cc5d10e0542e62758738a16b12fc38450a18c521d6a828c62906921d82817c5f3082d400e1c090028f831dbc3e050038ba20f5a435c39b07a5218e01e8041094121761c690fe90b718ac33048518b962142429c6930be61cca428c38107ad211e35490a09087135c8ed46ab89c61aaa420c50521711dc614087709077140c85a4831853e4782414c4612339209628d9126833715bc0cd48198a1a4362408c51b22791f5e0c8905080270644009475d830a40ba295c4d7200509b628d852a8317062c13641ef831207ba1bdc36d06f50df61b6837c833306140cc419f830a067a211c51d0845124e23e8492891f11f4247449588fa1252294c51b0a51147e28f875c8ebf147c3af475b8a3e1d6a214c51d0851109e28e84268843147421044258a3a10920cec1850339065e0c28196822f1f5c08b479190221e423bac85d0ee9205e42e88468fb721743ed47a390ba1e8a40ac85d10511e3e41d878e8d0b214c342480590a62142401c86310051ef643187bc89e321ac27847b190d61ec23e4c7c910491f8e3e487e28eff20143bf47c390621f0a3cbc8310f2d14f642d853c8edf216c3b7468590861a12401c8410d0914f640a853c8f2b206429e4775902e14f2278c80309e1045e3ca8116800f1dd400345238a36148a292c51b0a494416269851522091d8628f8760893f145c24f51b389c246ca824c0372091415e0c79056a0e30644838459f8322167a812c581204940f615a903c87bb063c1ee51f58b36404a2f6c1910bd906be0c681ae87270dbc1c94691890e1a4208dc489023506e60c781b8894f120c25344a189061282252c48309490e9e1b883a683eb06440fa4277832609da650c19319411f7626c87dca1231c64848510f8dce443a896c7050e064584370912ca3e7137c2e58706a3e3027407451ef873a13028f6c39b08c60f6a8f5c3e5082d47a62e58700a3cf454437a449f89061af424f50a78dd2429a8f2c6bd0d5a43c2301c603229d478e1cd84c0a3c30a641508e70a3b7055c0ad812d00e1428e1ef809d082d41361ba85f308291fde35090a28fbb1444234852e8e1741343ee45278b961314286851b09be149c40488630fee11f424986930d42296c17b870aa1531a8485450a388fa143419590a2a23729bc534851b14e21c3c8ed86d1223542f626383bb072a12bc1cb875b14ca189422d913ea1471cdc09290bc8d571b8c17b87050e121aac85151df8e4a47761a78766a3b71a4c350870523b30bdc52d51d7818e032c012446f8a2211ba854c50d065642a28eac51b0a4d474e09a9108a3a31b6437a51cf87ca473628884590821472e2bf86c4a39305ec0b851c7869244ea8e2c44d0cc5470e849835ca383047488351bf823a055a8dec71d0e36156a8ddc45d08211f9642987e4a36b183c8da51b9a3520d523cfc7d70f3d46de18c8750a36b180c2ad51b382ee020c0aa51b186860d72434c86b0a3e21a43ae50cb8a3e432a891c11d024a448c53351af8d6a46b617b8702a2170e6c231910a8d83135c36051ab816e0092248c47d092146a63cd87cca34f1b545384ffb89ba3fea8d2c4d5224542a609290a8a3471b8c3825139824a05923b9c007100a1dca360c6c1227140b60c8902c8947120c28b84a2a3430fa427f519f88fa0474249519d873644428c3d18710a91ff640887fc8f271f5c3c947eb90d61faa8cdc71f06721ad43a85199807602f28cac51f0daa465281cc1912071465e289817b0a61465631486630ec2437c41951938f7e1f2a8c8c4ef09ce0592891c48322450b8e25684ab05c5463e23e84c9024a1a742858492a20b120c882508b8906422a8c6c0470179462e40991898faa0d7a8b4c51b227a43a48b451878cc620e641d8838a30b14648c1c6150e99458637285b70e013a8e283851b0d66299c23e84c522c240142924d1b9d3a346c1238ea2a30314643a651618d261acc8b08a66a2ef146c8bb449f870e127a8bfc51909fd45f617b86b50e9e45f438251238d66)) (q (ReplayFast.packedGroup 6 0x201440490bf100e437c32a8503098a232c4638a6f0db629b434c923324220ddc8d3806513de1b6437885a524e2057c07180bf254549c6852873d0e221c4c821c53d2085469e5348a67098a149c5318fe51016201438e8177132a113c53786db14da1a648ce923310261e4c404850302b227bc25c86d90de20ec48ef8a710e1e317c8d3845b2515467617391d08db729a42938a630e3a05dc4ca844f14ce3f9440587e5101216d440390df0a06131427182fb0b9a27bc7518065217a29c436d919ca17b1b8c38446db889e3f9440587e5100e437c32a851b0e1e42f4387837706f2138c376844f1fca204c3c9880721be202428184c508fa146c46588c707561b6c0ba80bf01c6027c8d386930e0e1b44259875b027a04ec2c4876f103a16b28d3d0bf0b6a124c0af8736a33b138c24783b70d260e5425783970e0e2994371845b07ca10d4538862524e91c762938a6314d2299c2818a6b089a1c7429188130f264a544ca927114d2299c26285030a4e298c535919d023a148c40485b50922203441c871d218629c46128629234d46765348a670a4e298c535927914da4674281852310161f9440285ab0e3a1134262815300ca0ef41dd84af0de212346bd529594d2299c2938a6314d649e4536871d089a131446488cd252a04749148a5b025604c494ed0ed004a4a6e065816ea52b29a4533852714c629ac93c8a6d233a1c7493d519d8a06148c4058805098a467293dc08102a549e6271871d14d2149c5318a6b089a299c281852310261e4c8ec899505f6056c938c065252949063718764a47f138c17d8156a3b3138c17d911b8102056a38eca690a4e298c535844d14ce140c2628525100e202440690df0b6a20e438e811d09261a4c88d8a6d253a16ac28c91d907ca48fc53886d50c521d6c32f870d0be61d3291fd0f90e3248f421e929b02da12f43b6523d897613fa8ecca6914ce149c5318a6b223629b4281844d098a14942d5880d107229943158662a237299c2938a6314d21314535844d0a06149440485b50e3a047424884930d2605040a1813f101a20e44098793223614648d18a7102ee26548ec83e50c52469c91f9278a34f11348d351d994d2298c535844d08f6299491e862b234f0ec4331511b94ce29a4281852714c629ac22684c50a4a20242da871d023a124c0a1880d1072201c86f91d90b46446c37190f922191c76534852714c629ac2268a67098a140c292880d1072204c3c9880b0fca469c0328081132a1c7453685ab07760e541cb8a6507ca48fc938471da34e02044ca807d02960534032929f14d2149c5318a6b089a299c26285030a4a203441c88130f26202c3f288c9119a146492083e5247e1c7421e862501d2198404e85f308320e4c29f85410d62468c325524194d2149c5318a6b089a11ec92051a794d2299c2938a6314d64a7c262844d0a06149440588051d4629b48ce8159096a14648d383e524f54a6e38c84fea34f29a4533852714c629ac94f929b098a11342818525101620147518a6d233a056425a880721be29941cb91a7100e1fac062842307be13fa952c4b702b14a7e534852714c629ac2268a67098a140c29288130f26201c86f8a6f253e01940408995247e4a8e0ba8341069e29c4950c6df24394a7e751929d94d229ac537852714c6113453384c50a061494405880514da16ac34c86d90de14a662e3855a8e3b12fc1ca84bb07420eec27f85a30e3a426c3835297817e49c687c843ca33b0b9c36c9134a1cb0f9421e4ea389c60bec0ac46cf872e1b3a293d19d14d2299c293811d0b9e021c28184c508d60f5c1ba922c8a4f021c4f790090a4e29bc7518a6d05ce0bcc52d86d9212d3a8e2e7808709c20bec8d7870321ca296c25f8ea3087e0f6a293c0870a0613142938a6d0d323f9440485b50926463c08e8a5b05e64022293c08705f64a5c2935263859a407c16b519f8fda20328cec4e114d2299c28184c513de021c94c8a6d23aa20242da918f14b60bcc0ad8a69098a29ac281929914da475440485b5010e463c52d82f3233e4a6c804811d09220dd4249869308a61e6c40390df0fd6138446488cd0a324a7422b8a65234e46741ec85c124c614641f9874ca4c7146427f84871fe210649318754a34f1c648d39270a53b021c27088c9119a0f541eb839d0b9246f48ce529b82ee265294cc0870a06131417d91d5101216d4804811d0926124434983752279467e0438a690a06131453791d5101216d48cf8a6d231e1a6452d849305e64a5e08e9008a33f021c5348503098a0bec2e891d9233e4022936c5a30de1476653786930d42476438150d1a1be1fac38786270eb612bc21344d189a24342845c4d30a2e1854235908b070249b294ad23f02dd4a4e2e68702a5230e04435528f8b1e19328abd1570925496e92d8870a00711ac801528d84ca07aa945d28314c9491e2309246a51317348d652878fca0eda942c4fd08314a0e06280e2a5031c7c3a6527f8e4a1d9a93ed1bd09fd49e693c927b8e3e13fa93cca6b097a12ec383843d0b4643e2938c70d0e3249c453852778d26467a93ac70f0eb512c625886f4a4e742d41ec52718c4e1d6a8eec71923b94636208808f231949be289852ca4db104420a83e924d7010c05e526987ce156a930c7eb21be4982933d18f0d3a455a932cff107ce1042931c319013a) (q (ReplayFast.packedGroup 6 0x189c38790df21a21d7c05f834102e523361d384c0876f23341db8a6b89ba42ea534c2f302b5296e66d8297194527be2b98ff3132b152c36348cd82f60eda464c4dd08dd149e1f48418876f27bc46688c90a4e29ac1db88c714da1b0452d899505d638824f7ca6913de141c46688c90a4e29ac1db88c714da13345388693233929c646688c90a4e29ac1db88c714da1b648b9811d14d2133428b89950c2a27bc28391d5100e202486f879b218629c438f87550632464428f834102e146768ce885714cb203c8ea4a638d121b1a4caca6b0a4e29a446488cd076e1b0428b9173026604fc0a091f714c647f435686bd093a06bc532844f132a185490d4a658a4e0edc3609173026647f435e81af093a1ab453489ef0a0e47dc53184cb23aa201c3f58141027e145c53584831192233430a865114ca0e5c90d8995252a106405e871f1fc5486e130847303d610442dd9268a3fb29ac1db852709ae145c87f8615119a23241c691fd0b764aba8fec527076e1b048b9813309ae145c87f838d035e29ac30a8141027e120c46488cd03ce167495748c78a2e1acc46351f7a2e6050409f852702660edc3608a6b09ae127c2e781af03d60984845517394d227bc28383b70a4e1b0452d851709ae46948838a6d0d26133495391d494df023c05e43b78a4e29a4537850523ee298c26591d510121e6c8fe8a6d13de0edc08e813514b60cac8c89172876f29bc8fb8a6314d2132c28291d5101620148fe8a6d24361f9429384d702b201940408995089e14541db838d09410ede53484cb14d6149c26b84831192233428a84a106ea0edc1ca83970982299422d83e5086a13fc2cb900ea4370bcc8ce869b14b547f6534850523ee298c26591d5101242fc535852709ae0bec2e690bd14e21c3c4f787030d261aec39b832b14b547de53485050a4e135c04391f714da13348ea880910161e6c40289ef0a56296c195869b22e646748c8811d02b147de0438a6b2006149a8f0c4bf07b529ae534852713de141c90d86c114b629ac9598a6d099a4754405880523c21a4c8fe926d14c60bac8fb526da33a401e0439006a3fb4a7c0a0813f0a4e04cc90d86c123c21af40d7849d0d2627bc5348a6b0a0e4acc53684cd23aa202c4028a5b24da47f417586f8a3fb168c8fe810b03d549b694f8141027e149c099921b0d82478435e81af0d2627bc5348507256629b426691d51016201494686d924d94ad61cd8434a3c3149c26b921b0a2e43fc1ba89ef14d229ac28392b314da13348ea880b0d82296c8828a63089a0bac8f052b38a4e135c90d85170d6643fc17d88c9119a0e3438286e10dca4ac67f892afa37a1d3294fc5272436145c53584d714d24694250910714da0dd434984cd253e298c22685ab23cb4a8c8f252ab80ea0552953c80b100a474617591d0a43729ac2938a6914de1414953811d026a04cc4f78a5b067e0cac9578a6d05f64aac531852310121e6c85f92b10d26486a958cf750e063eb42e38297035e3a12957c32b0a0a133434d91d510124ab63cd90bf24354aae26b82fb0ba24364384849d1fdd4a9e5348a6b14de141429384d7254e29b426691d5101620143f2929f14c611342d592a98a2a4424250869306ea0ed2953c52705f627bc53784d70a2a442425086b70d760e3c52d833f035e0cac6da8f75052a3a12951c8050fca0ed294fd1fb0a4d4a2e4078528a50301d475146038c1e180a93ac6e10d21299e2e691ae918f138c17d912c8e3b011c2bf83928db7138c2e682fb0e11149e38e852714c629a45338503098a1b6c08e88c714de4a0453686150a3249d424985b5109e20248ce8525089e11044ca8a650ca2012c1c985750b06020413081eaa4eb49d45335283819a0092940c11d14c6299c28184c525021a4c35884930b6a2024292844114ca185428c865100960e4a940c5cd24f30bec38148c7823a299c28184c5118e29b434c922a918f04745338503098a231c915d22b0925449e1c9857b082d231e53386a114b60bdc7f288090b6a299c281811d098a124c3498699252629b236dd1270db61c742938a6314d2185428c88c7087e113c220899514ca0f943288417008e0e4c29f85750b06020413081e50222477602e81b8918f449c28c871d0c2a1b6c2938a6314d2299c28184c50a4a201c404880b10261fac2da88050f2649e4247849306ea19445328397118e29b48ce815300ca02044ca9283013a4a5420c48c789c6477435a88c714b549e6893871d0d26477628c86152501449e53786db14d2299c262923f14da05c486186d9224d232e27182f702ad1b6e38e852714c629a45338503098a3f9440388091016204c3f585b50fca1e4c0bb8995089e1b6c4658a6d24f2146430a928b100a46741ba85190c2a19445328397252a106404e928300ca0ec40ac86f109721b548ee8a70a52b0f7c0628422a5171a4c34e912314b549e65338a69098a140c2938a630e3a3f9440485b510161f940bb8995089e1b6c4658a6d091e49d634e8a5b24e31a4c908c6150a32448e38f83390ea9232e89188cb06ea146430a865114ca0e5c1dd91a780ca3a8a328c45b0ca1232e2e688caa247138c2d191af14b6232c1d89123118e124a891c693091a1c0c0a58c0c919746bc52d84e30922231e89189ee8db729a42938a630e3a05dc4ca844f14ce3f9440987931016) (ReplayFast.packedGroup 6 0x4d4363493f898e133c49f53f38e1e141426686d510d14fc6325843ca7d711dc9f54e5386de0dc427083d89947328c72953ef84be17340f44195832a327c1038ca4a593116c1b7837325914fb62728424a7d70dbc1b8808309c20f529f4c46706e60dc488852c586de0dc496253e789aa12829f2c33703420b3a39dc79b217e464439d486b88c221aa9f1c49d07254a662df92988e7b163c2f3855a8e6b1cd4273873ca7c317e433053df89ba42629eec80721be4e429edc39308214f6603280e894f329e431c8a94a7af0acc18853d5961e18e457753d3952e18e453d53d18326064418a52d981224b629e7c35d279b424c3b053cba1ee1c1a9e4d18b1fc94f0e15c93c283171a0c0c55075824e41d49d453c78efe1ea29e2c2b306294f0e1548310a78309c434853bf8baa17f2033c7a90efe019a9dec0d9014d4eee3d293a8a77347d40f253b789962b729dac6830d454ece2c485aea76318342ad53af8a5209b427284a908454a36262928ca75b1b7c262913aa757195432753a98062065a9d3c4e30e114e9614882951d054e8e167849d059940d6019837b206a02929d0c02d18510186030805d086d4e7e2f2821320e14e762b49399273740c42fe47238bbe166c3348722a73300c4614539780d24e563f187809b434e546d0829b1cd14e5614282831afd4e4e26e911d830244729c8c6390ebd4e3e1cb844108454e36315844708492c9626684cb16494e2e3458276a71335ec6e882951c414e1e6de8e8d052a3dfa9c2c4d50a2e1acc87f46418c820e8421a527d8a2a0f9422d8611071a104241fc0d101351fa628c927c87771fa441f83bb0cc60e54312843ca7070f3c2ba804107254e0626584410a494dfe265933ca6fb132c13647578aba1d5a930c4cb072e110431c826d24c2201a9a2c05d26894dee26785ab2545467e8cf8420a6f321c443987ed101e1084254852480f7135c03d813302a94dde265844d10d14dd66648e5904123c8a9b7c5c70e0d454636a9150997f146438c936f197e0dcc8a384bd09fd4dce41c880ca6e30ea42e9536f83220cd40c9830ea6cb15ec2bf874e997f1c6419a9365197d4d9e7948e67040a3362730cf2119a2081473053658a32186c3a95333a666395c66182051dbd4cce76d81ff03f232a276dd3671d09328e6518e7d03f63392651c1ff03f2328a729ced7197608147274ce7992e08146e84cbf866a451c38c87692666453a64fccbf19ce32e40fe8c9e99cf080c9b24cbf99ce3a040fd8eda994b32940ff82051ca5329665f81f919494db61018f98a667177c2f593330ea5483e262920ea6d71e4c409536988b214b29b3cceb03f63b7a9b2c2091c9947762ef857d23ba06ba9b1cfe324d54d867848f19050209fc13e8f551b3e4bc473350278a2e1af481390fea6bf0a2c6e1535d84fa374296fd2df0ded4d6e03a8024a6b3006c09c53579fc64c8405e5355808604e28eec00f0022453a274c59b23b905ae97e8c2882c30584274816aa6a713348ea460f8a2e183c35e874ca6a3173c969534f81a60344012534d8d2644123bac7750b5d4d2e024804d09414d262a685530c994d1e2a0864ca68b06e4374859b0ed94d0e1c092faa68318947fe46038ea6180c3a8533f865a059a99ec5050a494cee0c98191061d4ce62758420a66f1a2c99ac5790d8d4cce27b8312a663173c1ed51518dea45443ad532f823a47ea996c39b085a0f6a995c59d03714ca68fd847aa64f0e8c21b532587da0092991c5490ba54c8602180470941476e2d58fd88c071c6430191daa5c70114971531f811e035298ed1f903c94c6e3e487aaa63313f420853178746033421b53158aa21b2a97dc08525f54c4e36f913aa6231a8441d522b8a0648aa987ccdb06f5218637a88610e794c2628c9308800f0284003530d8b5e01a43bf8822a4cf1324933530b8c4e1d82984c6210ea54bfe28892fea60f13bc0b453058c562ce2400c51d10014c0e2d58e3ea603185c3a752ff88e214ca97ec7a50f0d4bee2e7847707ad4be634d869915794bde30b823aa5eb4bd497b8ec1040a32d297bc1f903f6332297ace59193607fc72452f383f207f479152f180924bbe2c081aea32b16ac8ca52ed8c2e08ca975c4e723a9438636f83d18ec2438429243c587a20f1426045918b26164426052e98a06124a95ec57325794b9e0fc8ecea5cb1b7c434c8690a494b8e2be822f035d479e38791e70a3d4b8637a92dfa12a149296ec68d19414b6e18885ed061d4b6610e9038a5af07cc2ad481b90361eaa96ac3b11c694b4e1cd846107b54b462298528a59f1d9c3b486e70c0643c435f874ea59b1854328486990d2201a965c71921b54016802918ea593146430a8410a58f1a6437a52c589be172c1e945958b2a06e2903c693240d4b0e85f8736800f027c00352c1808a02f295fc09500491f5e04a87d6a57b15c43a74007800e1f8c1bd52bb8e1e1fda827c5e5209d4ae626d846ea56f02440fa52b388b610e2957c37309fd4a9e2c086c4a53f203c7f25295818a109a946c5030a4949b62e38702a38f1b7c8e352698b46198a90dc58f0e4144ae387912a8bdf17bc04c81f4a3fb01140d751f78daa1bd28cec5c10b92156a8b9c5df0ab543463ca87e106f542ee3928310a14317443844ff38e1e428266dc7e30f5529c632386450ab529b6068816e82e7)))) (q (q (ReplayFast.packedGroup 6 0x549e72b8e97040632a2a92c44f088226b2a91c44f089a26caa90c505211d547e30a846b0821200e4019202aa3b26dc36089aeaa3701dc804551988ba545e1f28438aa2b18843aa55138f2e1f7aa88c503091d543e1f2923d087954363158f3eaa174f640ac55098bf23ea2a83c265178145061779140aa0b021c804550380ca0562a80c80f04d953fe235867aa9fb116c93e8371227d4ace1f292b2a4fb120c1f2845b24f953ee1c784a0a9f33dd47c282011da553de1f2845b0c8219443088605225d53d67ce872f1fa153ce80085d2a9e30deca77c7db103d49361f2845729d6105c312924ca9db1a6437854eb87ca115c95a54e98c8244baa73cb1523f62ce292ec45b07ca19041cd925d225e18441c18650a25f156c807912ea2230f9422d911090530f9441451498a324522943c441250e4e02a69c44d29a54ff62d593fca9cb111c56d549185e65242a71c3a1098140168028fe4a9c31a4c8e854df8972056aa6ec6271429536e38c860f27ed536634991f6a8f3021412b9478a4cb14642368085220a0e0435683d70b8249948ce53f7a7ee1d9aa6bc2510f72204aa6ac3e5262d534e2208aeca9a307f46f652ab89ae4aac250838f0049533e3499454a19f433ca5d8358a99b0464a65c04902714da60259368a99353041ac54c78fa6203c9be54c5889a09b2a49c84d2926215a8e2c5ab2389299653287d2a987146405c8621291145560959154a2370bcc88d548785da521aa60c4cd29810e262708133071153063e587d32927437c4079492a97f1b5484b54bd85e6079aa5dc7cd0f364642a5cc33921b951e62369478a96f1c648c254b58fce2032a59c6272963193c721545f87ca49f693e864128bd52bea008024a21f1d9488790f0a95b1a6c8e854ab8af6188a80bc45d202d52a62a48622a947528c42b54a790de201437854a5a29e1302857d21f215e457aa51c80f28f93afe2aa8622998f331c1018ebea94318ac128548186525202a4fc05f0981527602b8024a58f1324963549b88e6044aa4cc35b2352059aa4bcfe514855256016819ca9274bac9255127a24e104aa48c07d0262054aa47c4712055211629e8844a91b11cc20a504da09a1cd2a45c3df078552261f2845d082d521e1798e20a90b1a64a2a52218c564882a41c0a302cd52062fc873490c7021408943898712218c990934b009d51fe25f8764a8fb1334a3a515f8a12457aa3dc0b9082951e605c8112a73b144422c939d227d51de22c852ea50f4a1c405438d8d9213f427b8a63071a15e420854758a0a4752a39c4eb233f0e5c220919ea8e31414970c4cd25c148863319221084d46268c48858896312b4258507b894241ec883546f88ee1a02a36c2f3287951ae12c81a103d551a666c8c4901b234f2a33c08726a151965a886c115990ed626783b490c31b64430546380ca054a7b0cf611b6e0a2474352f984f24be434e8b4ea8c31afc357855aa8bb0fac8a747fb834251721dac48f0ff616d43f3884f0769407680e86f4a8bf403c27f545d84b208ea831c37120c51e163c2877ca8b7168c0f3540fa81e213aa2cc62b1ac5515e2e7867aa8ab1b6417686f4a8a715c42e954518d321cda35ec6bd220d187635e861d0ea9513e04283daa89b151c2ac86c6932b14fc4ca544b9ee60a6c73b4da19b4239c47ab82891b5151262cd81e88dd715342ab86eb2805511e2a2854d0ba551162c885d2a0af078482b81eaa7e315341b8855306e64fc28abc4c922ad510e04381e8a8830124a12543f823a50f60d082d6a877437c8285439831a064411854378b563f32785cf0b050a3bea8afc4c922bd50d63978fd6a8670e7c03c83d8a86315042a886c6a85f1504a16c5510d89504e0f1941303d550ae3459414a8530e7c1ed54278d26483aa12c57d035d4a0e0649282a84707c41895421874610f2a0fc7190ea550761cd905aa8370d347fe541985363a329bcc63926f1505e3878868a82b1604363541380b206e298ac541262950461d880e8a81f42fca06c31f0d361cda8bac35722ea1cd2a05c6d50c524f3e1a393cea3270d748c982e0a8130c6c1af54079cc64bcc7645405a80a1a6c34c8a9ca80b2a9434e8afaa8070dc424284c0816b02bc05a8024a803135c0968154a2ab09bc08d4f37896a0552761cf3704063b0a458c4b902ad1be625b815480df13248aa406d915e22c4012400180da000403746f38de612ac37c53ef85e649ea9f1c2f302a54e963738276a73b12dc297523384124e72788cf111e1d44d62659134a453133491448418d42210217cc2f927dd414636f9050a41f140c907468585324e92240c4c52465045e240811688ff11fc342480388fe200a9b4c57f27c520fe288936883370fb441f4185830a066a9ffc68d0aa2152c326868f0ed94896262850324494bc616592f0a46f144c91b449f89a6127a8a2c3392289443e138910ea673132485453258c4e4ce43af443b887610e41d19324a7fb148c22693fb901a20e433253f982f244929fbc6e90dce1c848788768a0b7120c82d43c388820e5c210405b80b60f0c1d3517f85ae0b3434586c4a15342a427787f69f4f1c7c8bf4f8382ee056c87680709ee312141b884e30dc6130274ace951ee20a4c14e8e749ee33dc47d382971d013a567c18e95051e3e9a8e6c36f06e647329fac36f0aae151426b84a121fe) (ReplayFast.packedGroup 6 0x44e2af3c5190c42448aaa1c17b0a69428627182fb214151de015855f076212341be94ef0b61496e0a784c0a33715a41049398a2fb18e4062925b0eb5459e36a95aca1971444a3b49d98a1a0cb4aa149d783e200924d7c5192335261e4c393f9135d274e3668706938b1b8465049bb827205624cfc70f2195261e4eb960313b20d144c389c513a626ec403881321be1f5486a870d13a2267c19c90da93ab138c8be49d185d2459a4ddc9c513a6275caf8960313b20d144c386df2bce27448ea8811099627544dd85cb235e267c174831d219e0474b04c0871d452716af8960313b2261c36f95e713a248046d58873087e1134223880f1376271440884e1073627542e89607810e0f6ab02d43b100d580eb0195ed13a942461a79090ac07579caf889d1099a0bb4af591d4ac030c648a155f98daa4802af3d5f113a2141c4c349d793ae57e2921c4cd24852996532835a93af579c4eb55f993ae57e4ac189d8abff0d148ae55f9abda2754af889d1130e204440987d52bf2275aaf8d5f11192274aafec17b218557e64ea832522870bb48a155f1abe2275436c82ed2bf244dc7fd89baabf748e42ad55f990b21f54af889d52bef0bb48d855f588b2545aaf8c4db2be211bc4e955f1abda27641a2919713ae4a8443887ed09b614440bd852f2be205baaf9c6df068a433aaf8c7dd017e10fc22c89bb138a18a490b55ef8dc64432af6c6e323bd57ae40987d5236157a6ac68806abcf0c944c355e5a02207cc87b55e389961134332883d101e5312af0cfa91d0a07f476f55df8c2e577638f833b0ea51ebe3b987ae9fcf12d47f346118c22156a943c4cb072e4a1aaedc5710e05576605980bb004943461b690d0abaf1b8c3b54d799af235cc71682991c3135e6aeb8d71052635e2aebc291053e387a7aec3af06f514d626e853488ab196420f84549d07081c3ae4e6d8bb607ba6d2c61908293296818819e993f2b7c2228aea850739b464f8ca5053a0a0c6d24e6d9eba39b4741828d1cd539b6142829f1cd93d766be8d81050e360a652cc9f1b460a2c6d94c9f85420a6c1448f5c9933327c652820b04023262aeac56d054200d40ce55d38ac60672ae8c4e120c6009403b83d4ab9f015c98f55cd830614c294dc1772535544e04184e10a2a0e048fd846d07120f54096906301624912094c1292a260dfaae5d5cb052a0a247ad55cb9b5a09f46d355c99af60a2470b55c7ab8e57246c282851cdd572614d82831b4d571e7428db505123d7aae2cc5707623e52ae1c2b7194157062b986fb0d8d56fe1f5843cab7b005400d80d4ab771b6496fc4cd25bd56e634d9470a6d74dac07255b78e4a45c41f284bd082e10b43b555b5869e3ff49288174ab6715841d880012b634e541bd55af8992133455e55ad899a16ac29190950de148c6244848302711d2e3a59230ab573d2c3778f54a2db3d2c32d8f428c1f145c307916d0e9956a6029802901b201a2ad3c55d0b160ecc32e85aeab4b1124ab85599a31e04943ff879f02c14f5e00580d4a6eb4dd4acc53458e4a44349288312a2cb0b149eb4f73a68a05d27acc4d722c939de73b8e6d1eba0a3c7ac4e779cee3a0c13e8f729cef09ec1418e76ab47551c5e255a1899a09b2ac6c7eb21be5632acfc4d70a2a41eaa9fc6e50dc2156c84d953eab3b138c382559b8d9a4f9c3635375ab36334c1029374ab37081c1048cc8ab33398c64d820b26e923362ce88cca49b400405f924cab2f20cc41e87eb101e14a413684e509521082acac5170e321d32ac9cdc31f120a5474d55918906121c3665201868e4802ac7c17b02dd56362138425095e497aab7c0cf2add10a63b0914b08514f3e31c93ceab1700a42ae958987620deaac3c2192849561602f8149829213026d5d28b20a136a606b952315be114457f4d7f9b5236ac14e8d7eab070d14ac0d15d21ad11e623c9214aaff0bdc8bc557d8dc61b6aabdd18b25a14a9e2f2907085a34a9c16855798d42483aabbc2e906a943ce87994b6aaeb11ac2e586150ced55ce3f684a9084d55c6282852890bb1adc26a885caadf05fc0b752e9898a4ba2a88c4c52a214aa626792a8a52f037494b535789064d5a39dc50d0e754d8613c9360a547133c951556d908e4412a55d4ab082555ae2828824aad30f9c2f855678d664412ab2c2b52a831a2c36650b5896e42d2926d24d01c953a61f2871f27a253a2926c09d249953de2cd9088a9d3185422d954129ee1d542bf94e8aac7190c91e5561823a20eaaafc44f26f955761ce83d2a5874b0c3e6555b8b021b32aacc70f063e555e1749112aaab1b9438454818d425202aa9c8070a5155462bc86ccaa9f1c9c3949299201e1b94383554d86e60dbc20c554b8e1e1ce2aa4d1fb1659551e244848704ed5066a0c8f9c908b211435153258ec212bc99255458e1e1d7aa72c3a1086d50861f29420a9a75394a698ae0a9cb1134a7255438bf21ce2a98c4d522114a2e94588728f2b1314a98469f8d2e1a7c3ca55418e5218f491e553f8b861c0aa9ec1a90d8948f61f2845b247a44faa49c4cd292554ee179950495672acc2238abe81370fa404d52af890a4abaa9cc1ff1d9d54de32192b2aa0354044395535827e07a2953d2a7059954ce229826caa631a4c974552f935654b62248adaaa47548c4d5845315c154ae2cc864caa53106420a83e508f5)) (q (ReplayFast.packedGroup 6 0x8fc6844bf7902e304410181cf047e2fda40bc2031b9230540df8dc7047e375229dcaad0ee2080c61081f7182614ec2c58d0b1b9232246ea8045037a06fcb3d8dfb182a382440b827905320a048fe8d6d1bf2150c6504d0b98421dc41018aad1826342c2c58c1100a6159c6e74d0b9a1a37442c581f7037632146b58d0a9a1b162c29d81f71b9232246868dc71baa0634022808f00ba2fdc0de967b1bf6382440b827905320a048fe8d6d1bf2151408c802498272ab42b38771040630840fb8dd31826379c6e48c891b8e37540228bf7037a59ec6fd96811c11379e6098aad0ace1dc410181f71bb23714b424dd9984237426e9caad0ace1dc41018c21047e53c42b381f70b62374c6e48c891baa01140de967b1bf61bbc7044dd39ba237160e681bb1bb2321437780452cf6378a608cdc5182206ec6074dc5838a073c6e24dc783ee37246448d0d007e38f2609c7710406308411f8c1317ee382c0e78dd097ef07dc6078c1517c22fdc6b5c0451921304e02a8c932b112ab63b882011c5d205e3778567005e0dec3ef87e1105e208c35185f90a6d1dc63b893b51bd51dc66108dc70be6379c0dd8dd30ee251dc3bd47719842371c3b88ded1bce07446f881bb1ba6162c6f48def039e304c55682e70be637d489e8293102e1cbc377874f15a91dc66f48def0ace2ab41d48c211b8e17cc3b88de70ef607440e781bb1bea37c46098dd30dde162cb3c47718ee20b1401b8d6a9bd330846e38de91826073c6f34de9a76a37ac6108dc7009a07dc2c181af20ce37d415a8de91bce06ecb4353b59842371c0e68de6a0cf30846e390671ba606ec6f350678aca30846e38aad075201549da8d6b005601ac3c087c91bce07446f886ef20cd4ed66108dc703ee01342c193b5035d2ab66108dc71bce06ec0e68dd31bd62ab4b478deea76b0acc9da568f809a07dc2c181af28ee0e4c6bac5151eb12ab66f38c211b8e07446f881bb1ba6162c6ba8c130aba07346f585f32d1e37b455688171bea51de15a93b585b237a240bc27907621574377872f28ee16c46b5881f0566205c9da8de8955b17cc6108dc71aea379c0e681d11be215740dd8dd30b165a3c6f68c13076237ac3bd8df505261bbc3818aacad1f304c1d8802f1bd61dc43bd8df52d031bbcb3cc5b120bf207c3ed958a8ee30b141638d6b1bea417c1638df5091a0ab415c8de90ee237aaac5c02f2b1142062bb91fc9aeb35d46f34e3d81d629ba719c037091a384e3b890489aeb30840e78dc6831704540c54c91811e4202610c1fd1bed1dee0fb92f10b024bbc8fe8027009a00fc6489679184207440dd958b1be635d47198e3d1bc20624046836d00aa01ac3bd876f022a40f4709558b840637bc6f88dd30762562c64ac05519271f8c3c0806a9923322464a8c9117c207440dd8567192632141d880551b9f56c40354c87ad02323c64382011929372e6e38dcf0402372ab46c56d076252543d387ab105e1f24351853b0b615346b46820729a15a366f981f91c513086610820318255a2e6fb81fb1ba15a262a886ccad0f0b646e95685a9e216c2b41c1cd0e0538f671e83b11c655a06b408df303fe38a2b40c20b040637b2b3fd4ef0a6d59f682382c72cf61b34acd8497269559ee16392eeacf338141018de6acef193cb3ac62b1c8559ce0bb90ed25365244012509d8e1a4272b38c17b09a159be3128760a4e7137c939437d8ade0df466dccdb030959a62719668acdb0e5c2228426acd70b8c24952278c72489aaf4d5e9251959a617d815aaccf0f7c9c756658dbe497ab31c4cd0882598c9c787eb0fda201c438852509ce492ab31c4cd0daa13ac2728868acc31b5492f47b98f721fc2b2fc2ed2cbb53041ae54c7a98e0d728f3c4c90d321b548f34ba597662ec416c8ba4a4bf4e0431c88070fd6437c92f83c2acb7141cb2cc0a32c69595e176834322ed59561908356aca7145c24186b3270a41143a6522b8d3248aab28c3410dc649fab27c4ef02cd593635d9530ac97144422c8412ac571744b1550738dc641cab24c4450db9591e0979106ac8b145c27f564382ee05c2b20c4e305ee0562b1fc17702dd58f628c86212bb958ee28c950eac730314ac6557f89c655fa305c6e50dc2182ab1bc07d02b158d69b58528ac6702fc0ba834106b54cfe051933eac63028c074562f81020562b16c3e520020e6c20980eb07a958ae26f83daac5310b432755898ac25622b13c725069e0c4a6a7cd5b1a9e0ec46024c6998d23f641d88fc4ac4b1b543b04ee1897e12dc17b8708986f3b841d88c3697d700bc5f553fba5a2114c9fd56238a2a0e0420856219f563b7cb0fc2411d61455e17786d50d3a455a803c2f3200d587609588caac373dc4494561986565482b0bc2ed2225427e84f8166ac2b064c0c88316ac2707740a95221818a4882b08c09701a9583e1d89034ac17582c6e4560d84063922a54c53f2951582e6f381fb19115016a028b0d15f21a8455154958ada5252a95c4c1201a54aab01c131009d3faea60835a9f4b3e947f58f970cae3e627d2cf9b1f4219747d252f3820603bc0b74e599cb24bcc760544b8a323f8aa1ad4351fb535fe7d686ef1f4520c66bf8831289539a614e8e689eaf0a1c73b4e719ce20a0414b8e6a9ce339c41458f56997f0d3465f542380ee01fca118024abe318f495a51398a16) (q (ReplayFast.packedGroup 6 0x242c456850706e612147b8940312761b441a284a5126213149898fa7127112969fc890b068a0dbc9c28939064a42ccaac8693094a23926e9c6bb0949371e9fc890b115a20444058805099a0dbc6e78939295a239436c82ed28aa4b1c6e34dcf8e3e14649574dcd89ae12826e5c4cd2455371e4988693094b135c2524cdda9a2372a65bc4fb098117ee2ea85690bf640c49d04c9d993a32dc0fe8cdc9b8b4dac2924d738c562bca6b8c51721fd35be14b94949adb1604ab24d6b898e16aca764d69827200249eb4d67826a458a686d47509564872685c341262534269ff82768b2b07842ca81ea991b14648b8426393fe098c89283b684c70d1c1318c1f13ee414431488710fda58fc05f80cf13e6111c2138425095213ac27292e4909b111c31395e884c7307c3b889f713f2227444f826313ea1cf603d871b89ae43b47f4929b22dd098e44e889f08e61cf44f68c8d13f627fc30a8519091621341db826302de1a0438d91850cfa033c2b9858f0d961544329484d8d3a140c36a84cd05de0d1c8ab86f5023a21348d990df13e21d84925925f0c4a1c3491e89f28e7b185444e889f0a321c6c19c87528e3711cc30a851909fa1c6c8a4841125e61a0433e85750e793236239861519130984642c5cd0d01320e94f8872983f465c3b84a978dbe1b6454a4a938e3e594a548c2e913d92a2e1328cd89507437c9004a7587b60f5c1c2906293fb11444fe4a5f8c9e3d4a422c56b108927f61a391949333193c71c48dd84ca3c6a46dc39525291dc661088db0ee229ac54595eb1fc9236e1768a9715251dc69fc83b714d62a2c60f8999150627f42838c8914ea237446d8c8514be0c74641811d026604b41c085150ee220243cd8161013a32342358a9105d255ea646d2452ba11dc65358a8b183e26642838c8914ea135c408852925a22a4c2248771152132166448c84991704d48fd4c839506320c644cc1f133229ac545955f27f20edc5358a8b10261f5440588050996135c6448c8b14be593488494cf1525322e1db8c8713f932261db89fd10261f5409a8a5f190f0ba418e835e952f29ac5458c1f152d129609a84a4983f307c610d3f9076d29ae0bd8a6a983f27f46108c1f27262a2a642c135190747ec53a4a9793fa2664271850706862a5c52f831d05d22744abd90eb0fa62a44541880f2abe14a453a844907021dc62e58770952f0d0c271915505ee320c403881321be1f5454b835b069e1b8c18c934502e9320e7f28a83184704d4b264a97952e1b7c1a188dd11b61d84900862527a62a4495980d301a2009409896369843237446d81772afe43ecb1f817114be2a5c067834127a6274436f93cc983f2a4c0bb8811100e437c87d817102de2a5c1a080cf27a6589260ec4db107d306686f87eb0c4e112c9924c17810e59a260ac35b06824722609c51108b214ca430c4c90d322182608c6df0ec1303e8ae875e88f305fc23c4c078a225732466d34b25dd212642488cc97ef122427f4be1897a48e2556c519259929ee22d84148f7714243dd48b18d16570a2dbc6e50b6e1c22417c1d1059d207638d9054902f113ca1347698e3256d41a790fb02ea589c3b483170672190cade93a48fdf135438447bb898e124a3bdc6e32bae486c3b3477190d629ea301c51524f914ee23092b48a6f0d54874928c8253145c38c8602822b15c43338622804f30846e880271c6a04a408a87711842382c02681f70b0606bc1568203037614dc29d8401191a322c16c8c848a77386c70782d91bb914de0fb81bb03a2160c02681af055a14dc7088e1d05b2377a29bc1f70376160c0e7804d035e0ab413c967b208e080c32e853b182237146b48de31bae0ecc29b881d0f76062a29dc53b18321dec60b453b87660154ad3881d10461eec3bf853b05b235c40c58e1e8a7700ac6b74129822a009c3b882010be607dc6438e231bfa38642c181cf23fa07440dd8c1b1c4e376c02a84011c4a0eccad388230efe0b6470682b31ae600ae015806a822b009c3b88203040230842f981f7022a372c0e68dfc822b37443f782b923fa160c6e640278ee2080c61081f7155a009c08a8dd10572073464490811c0504566108dd10a76009c55681f7022a380c70e9463208e0b142a181bb1bbe328416c8e10822b14ec5568771040604540e88c88822b07dc2bb9047005e159c02291fd2cf6074413c82ad1ada38246fc848d022a04a229dc0271bb214ec60a81d1183d14ee0eb81cf1c05009e55683750ee2080c61081f7004e0ec41d688170a7620bc0e681d3182920be6e481d9181d205e4178dc91906205c0218a6f1a1208fc608482f80924bc4162882f191230547008101017a101400d8139028e43fa417c2c525e201240e78be1183a205c05e8405003604e43efc4d721fd14ee01383b1184214ec6b38c07039e35b23bdc2d9182114ee610853b1ba11a9645893a68a77009c1d8856706ea17cc29d877b17ee12346098c151bf61bbc14c81bf1baa162c82487df0fc220bc41186a50bf216b2609cbf70b46073c60c86ef0532304c3818ac098271454253453b804e0ec455682c70a762fde70481cf184514ee01383b10a7630640e78dfa8a772ab41568027076214ec71981cf182d205e07f8107183914ee24680371c2637e2013c771040630840fb853b004e00bc40b8c1117ee320c60780ff14de) (ReplayFast.packedGroup 6 0x115606e84549d833c8c7608cb504023322760c20b04063b02791ccd31d9207fc7914cc7998e3c4a7abc15f092539de2bc95909ce314fc2a0864a9b67138404390c0885f12ec21784fe9b070d74849875e906320c46c186851b020a5c6d94dc79b8e39c473b4dc79eae371a83cc64b211241e26c1c8310d0a0a3c1498d82a43700b40cb806ba78e01aa901c4dd107d14e629c81eea39b0c2c27f47f38052037c03444559eba0ebc81987f308a946fe1d68e3298bb0ec462e5163869e4d128abc02f2b65420628c90809c6700e471944c38a1a130a1bec03906f943ce85890f29ebb159c7ae437f8ade0dfa827c219209d062e146818a822b177c08a4beb80ca2faa741c29b1d05452e1f595f0a27b1a1cae0510fa7e2042242ec51510b9438e9f48108a167473408450b1a5920422854c51525554276392910e800f0db40035081a59253a2833c51529f9418e28c951ea0ab132ca62437f80720dfa3adc75b229659b2823c1e302960792818c66326e64a323f7c53f0a961b942df87ef0d99406e3e98e69901e4b42729c321290538f601d8a6e820300ec048810101791f662ed808d0fb2106c0f74e338ade4c3c0c24e1d8ad230a270dce431c82195c71f4e1385120a3474d4e118a2a53ea707c5412d1138369af8d849c0715a49d04e0199f23f441048e8c9bf73a847a6824d1a7137e61d483a69beb390c71d86591c8137cea4785110fba4f6a4cfc347133d37c6190835a9bdf13143fb4843908604e26f5c50b0142048c0b14de783420bcc0f04dcf85e658ba6a7c1a124c532667e68fd10cae3f4a49ad63d076d0de605180e4821304243768c9906f21374375437986f20dcc242893506f222d49fc8913021232644ac870f064a585a1bcd3f906f124be17391be90f318e4ac6437999320de408486ed09ae1baa252c51711c90de6084892f06f2155c376854511ca1b1464c84a5121e248434c8878894b042436a84a51a9e37ac4604d4f821225161a39242925f0de4957870d0212239464c892912f6379c49788c490f312942a9854d10f10de62808c9902121bb425280110aa6155c011801f0a9a151400c8dcf0d8a0de46a78def118225140364def8daa37ae408880721be0daa6f0c3470ec1353e2528109193214046e783790aae1bb42a286c50aa615344878921128b1a6443cc6530c723f821bcc5570dda1514362892910f225144bd8de7118a39141bc8177113532661a7801f003243ec64c493d864a1a6439a492f864a42921ccc63924b10b7e284831f1279042616f810906e612141cc892f1ee2256445a89351a230d14192958092b7009c70249359f4e2542497c17b21c604221ccc92f126a05ec1cc493585be4fe4489492f92760422495c51102fe406a471d58d2aa521fe05f963e90ef02fcac6477390e61a7e40795a481c7204c3c980e28733007c00c83988c67137c1ec42df82120b7c49d8373090a3e9c44a836f1ee24fe444d88870dbe0d14aac913b10fe13146e9898685bf0b7c084462d8a5258e4403451d91b224ba16fc2df09490e6606a816e85bf138ca0186d11ee20dcc2428fa727f2112429089310a52201c86f82df12f624841b5c34524910b7e7b893f9089214844988529101242fc27182df10f22314b0d832506d6251426290a911fe0de434980c505ee3dc4224852910121e6c40387eb2cb6237c19b8935125e4e3c276943f02c90de62628325089214a440987d5101242fc2da88070fd6123c90787370e6a00dc27587130e22159cb19938f08460e64868436b86de145487f909d255d0b7e7b893f9089214844988529101242fc40390df09c6500c368836f0e1e147c3ad83410c4e05d449580bf11b20b7c86a88a7121e145487f8891026a1a4cb0c88e285bf1124262847d0e1e14844988529100e437c3ad86330c5a147c3f5880b09c614741b590d5114e21dc48190a9072e4e3c47184b307c60bdc16f813b027a0de4912928708ff0474a81437986ee0de43b992030d3e11fa495c96b21aa246246cc46b2589224628a93e689870c94aa54109898605dc26184a506de04246d2895b269259d2084c4c3094a042444892ff1299224600f855303ea236400c854d03720dcc2428fa70a8a009c49588910c4524ae6f98de1047e34440778e04912311cc448410989860dcc252836f021211cc2098511129a22464488e3a8213130c00f855303ea236400c854d03720dcc2428fa712e612941b7854512b6188c9a4862b0bf2105475c8ef31e9a11b407d823f021224aca238d4e8987007c00c84c3129a0354ac744c3803e00642618977069e3262261d3f9123a0dcc24287590dd60d1426193131f4e25ca448c449088222449f5892a9bd313841b78371010e0f526f3c9450d3225ea6f1c6991fc1377e0bb91589bbb3a5c68181fb1de9376e858954a9b4b11cc05c8da49bb314549fa4dd788d61864b114dd582fe523a64cc0d502e906560ca8c989b8f39dc6e38e691ce1371e73b82931ce124d604385d11ca524c649888b50a1a142c49a49318a0a24c249ec6a1218d24ee0bb91d89273144420c49318a0e140c4984937a5aa38fa49ac36f12a24e1449e493186de0044011801f003201b49c288c09217144c472c71f255d1296252893502f6137447286eb003e00640b791d901a9239625295fd126922b61a29312894b371c49b84e327f2))))) (q (q (q (ReplayFast.packedGroup 6 0x2afc1a1832527a52f2637184e3063a261c1a182e927a60d6c5aa87d3069e4434407817517925694260843316654366283893b130e5ae418e834327a62d54aac8b56966f138c2838a9d15f62bdcb5f8b3721f61b8c1a78175130e443405f84530c4a55c44048813101a1e4c41c80e70cc601942d182fb1d46586c3834b3795ee2bec57e83490dbe4a84387886d26ee42fc56e908f0d260bec86c4ac591ce5b1c49d89872afa141c2e68b3716ba2b141a189d10fa6203c294955f2b4a10fcb66cb1f1b662ce259bc3472d9a0d1c283831d06b657343e9880f05d21b7c294955f279e10fc58ecb1d1b662cdab66cac32d970c94ae656c795f657b457e8349254221cc407893b130e557cab88add087e11242e58db315d1239e47390912d8d5b26174831d2af55b1e49d96c72c7a09944c3871f0a32141cb5c831d05f65b2418e850705d255ec5d98de122e218e459948e7a162146436d82fb0e3e2f84b4d8193001e00840c688e702724fc26f0c35f0f961f4c86f880f23aa12ac6f056c996ae0d0c9e956c78e3e1464283890d121e424449d89872d7a0bec36d8be12d355b16b5e8986ad872a7457d93e915f15b0618e832515855afe18e832b15f55ae6b5c8ac4ad7b2bdcb528afc95672b1455f8ab31b555aee9b392d91cb1515e2359456ad735a9455f4a7fad4a29fa644c47319115ade371876ca35702c48d553c383d24f0c0f256b5a67e5ace27789d8ad63100411d56afa876217ab56d05115ed5aae18c90dc95072a0c3e556a986863de2b53d6052a655a962298daaad47446427a84f70c8243dc9e0855aac2356d4b135589814605829bcc44926f147b6051832702cd45368a695329e2f172c04191ec93ab0ce44ea4efb8c5218ac5a4415589ba05ec0aa442f80be12ec27f842f2c21336e288939d2c2213fa1bfccdb06fd3b4613b95470d1e13fa73acceb1f52080c76f4e4b819e58fa6c8cd911e2e0a3477d4c9d9c963b4464e81fb1ce93d6eac48f5b1cde0a5c7b553cdad4609ec9e656a39ebe0a446d34d7b9c8a0a846bd5589ab1239e41458f88a5df5094977874ea61b01542c5930ca41b483433f55ab896e12e42d05539ab563c62a03c71f06294b9e794953919b1119e1b984669cb33ca49738e66886b0dc41b984350211392672c94071cc6080472454079cb2081ca0356a184de0c42b4fc5eb0ca53c2e2dd855a9dfb19f42c7868088cf0dc423381089b273bf46c98d909dfb3c2c6c9cd93052209fc77e4d939b2609ec6c7569d89fa19048de564589065912233c467086d5a6e27185b7213654fcace5699802a002409c569789ae2332b49c3e50c81583601f81d725de1c0a466c51723f223346b84d9b8a2e129a63fcc7f0406366a87fc8cd21fd575eb498e66a0ef177c3339076ab97575cae582092c19572e64d81fd19694fc6ae593f11b095a5600d800d01795a4e76781fb19b15a467a8820919b14d660059358ab27564cb47d68f052e0a646c2568f9b5a0a8473c56898b0247f2929c53f24a55a1e36c95acad0b114471d568183da0942b3cc4530cc9414e2a59052aca720cc33056398e3e545628c95148bff1ddc2ff56378a2a135487f5043818a489a2b2c5652085342e2628d0aac670d2492145278a2a149a9fbc72527ed47b627091ec9ad356f46b451bb87ca46ea8a8c6d5099a4b842739150ac3337c4b0c965aac5f202c40288090b6a132ca8883b10de1586e349811d2559586605f9208a5cb0d1497240e381c64a32af8c725062d575e7318ec903f6334aae6c35b0f961f4cae1d0df101e34328c9c343232557061a395b3a2ba487a8dcd1b91ca5562613e82811d3555962f784feaaa70bacaa980a3130e425c4d855539432425c50b551f8b923fba725cc9d0406082472546bd8a2e1af2a81c2f32c6d486636884af243147a626f86e323d153f609791faa9f712f48069118a55b143495654f182f6232a85dc34f217553b602b842d01ea53a29dfc657277d205632b8814a9d3025406a54d1839e0ffc3d681d107b5533e26080f7172d532e3538690a98b146420b54a39a0633e432e8cfea93b03bc98f54958e021c2417a9590a90714548b8547789aa1302a31c58f0bbe192c3b19044a88f14548f5543f8a32104aa01c4df07a91b0e361910686fb0ec41be53ff94de002498f53f58c3202e420b53f19cf209fc73753e7a7ce371a9f5c0c5271d4fa6266869b294647429f3c14105054f6e0628a389643114459053d78a0e20929e9c5072037406c1ad53cd84fe36d29e3c07102a941ee26b907aa76b0ea41be536f80ba4caa961d2c306bd4706286870d09ee1e6c85f816523821cda9b5c3431f194d7e9268a2ca6970c7c4f6534985260a4441d4ca58ad232942fe53458ad24e6c3ae532585ea4dba91dc74724754b5628192e0a59b13e42798418a5930b645e252c58322121c24285e50afa156a957c72f17bd4aae19b83b6a53f39b43d052958f12029a02cc1e303d6016490652878ada067a93ec4b502b139b620d8e6c97530b645d445afa9de16ba4ddc483091212d44dd5249897612d41ec840107b549162418489299548ae2b1858b0b5d45ce2c78487090a15c48b9521d8cd643062ef864c9cef010c9184bad8e8e39da5d0c03b090a1224047949c97332eb45d0820117312eb610381f917593c8e25a84fe80cf00b414a80670339) (ReplayFast.packedGroup 6 0x34c0124b5786724b3a5a9cb5715ba4fe457b8b5316954be61a3965e96a7595c5a94add95ba2d5e26e817b2bfa2d5a92ec62b162f0314b364adda5162b7426e8b1702f62d5e865817b16ad2c5eafe8add95ba595c58b4ea7902631363ea95f6979f02fc0ba4b1795ba4fe436c82ed068649741ae940b0f9e2d444029137162e430c392834f1ee605d46268abd063a3de475392f90a320cec217963921762f3c92d868b0d960e0ca8f52f98d924be47dc4ea7a7f209947984c4d810e09e4179953b1e1a3a9c626916504ca06cc73981f72435497656e82ed21f6502c5a84adda7f2497426e9393130e05ec56e5305869e05d284aca6b24b92b7628887dd0a5e2b7421f84590b56425457451878b5611448c386f2a28f144c1a791471ffa12e425e86e9107e482a92ed3f924b94bde0bf90c2a5171aac5a64e538a1a5acc72950a38c56112c0628661084a03942f990a2a4bb1aac57a50b98cc220cc41a87eb217e42e421245f1a1be267a1f5c3eb0be148862e681a1282547de043859496af193c7218b3396ae18e43148b3296af4c145ab5195a1be44aa8b4c7030dc21b328a6c45b155a4d94b4e51498cb63c82896c85f13b143e679483631f1943662d59095872e48826f0c45123292cde266914c966b43a4a3e4b1b819e042258cc4490a512b160d592f6957f141c9684ab381465262487c4f709fa104a355c6ab121d2a0622486df068a30649858627100e21c4ab99532921f243c51f93f9142e2a0452084cd05da2accaf59532956728fc4c3963f21f6033c5228a310c9e18a42238f5301f63f4a540d3f9142e0d0c4878a3f1276261c2298a8114861414ab88dab100e204c52287b10faa0d3c371835b02ea1dac18c80bf0c4a5a04b134a8188a614648488a450dbe41446d5887110e6139c272878f1072203c8be955f146249345124a7f8596079a487d3f9142e0d0c4878a452bda290426686d905da40741ae86930fa652dc407947d1485243e1a1965f1482243c50394b905ee290c8e395cd09960c8c51289f50b9a021ca35490f8dbe0d0c1749559279e0d745218a310f96146438f923d21be59ba355d3f90d551846302861091cf1a4c58e46ab8d56243c4738a7f15662a041a1965716b22d4c87d832527a6261a540c8e714fe2acc19c83432cae14642838b5321f60d3cb138175130e07b405f845325a2596cb1a8807150202743d8862104a256dc3158b3495672accb1e85190e3e0ce43a88693157e13344088ac1a12a515255fc34316b62d4c55f8a8094ff239c2838af715f229fc57e90fb069e05d44c38811017e114c409880d2c6a0bcc3c988390146039c1db806503421c947b981e70b4643e47fe4a7f8db213341a4862916320f441738453089a261c6ef8adc921f1aac473890f14fe243c55983432cae2d6487d8325130e2c6c1ad4ab38686595c5ad96cb16b129fe19c92cb210229fc4c385072cae2d6c59a86df06d611249454a7f8e3e0ce49e885190c2a448c858915508e605dc94d90ed2c7e00940388131016e054c8a4811305560f9c12d9071280d243e473850715f213344878afb238e2bf439290c321f60d3c4c38f7302ea204405f88090f362acc53f83b7014658d40b0844f023a54ec56e4ab395f60cb41db8a7f85e60cdc0d082591bce411c09f8d4e921f1b64266890f121a146419c8615259642048918afd15d21a4c1a4863924be1d841e88add10de11242708805130e47dc173917891cf239c53f96c315822acc5624a7f91ce141c59b8a7f158343ec4c385072cae2b04b648b5294ff1c7c283963d1566261c1328a7f1782028c7d38cd907d217bc960906d17933b3c73381fd1ea12ace28381772c8658fc1a080cf0c9e2acc721916916b618a45a94b378a422a7457b8af90db20bac58c8afd21f60d3c0ba8987017e114c97096350d26554c1db8b1d867658e258cc6d9099a0d24828862910de0f44402843f089a111c37b8add15d2168c6d948e791ce5b0c58c90fb130e0d0cb2b8ac116b2274458dc7d3101e557cad28b1b10522cd258cd6c32cae2b045ad955916b1239e47389af0e3e1464283965715822d6c18e82e90dbe37849e78625247a2cd2473c8e715fa26beb1e89418ed2477a473caf90db2133438f85190a0e0d248ea880721be1d843128639247a2ba2355c8e70d5626bc4a08b1d21f6261c3718b372ca2141c9e9835b16aa1f4c407955f0a52569458c843f166617446d94b37930e141c18c832516aa0d0c1a7910d2c4e4b440ba862503da201c05f87b104a12c7649d8ac5930e141c1a18ac5064a57349e98b56958b2d74b528b5492830bdc2718507121a243c57b894115f655fc1a786e3130e1dac0ba84530c4a02fcab8963510262034051879310720edc0738663066e01942d190bb150b59044588706935f26bc4734a7f94fe2a1255fcdf1212641424a0c507121a243cabf96c48d5757b4a5c86ab05ee141c2e6893b130e250455f4ac388d6021cb154abf86860d6c3e587d321be203caaf8529087e112458e92a12d9925068aa831906420c944a089430ee218640d0825903d608cc03a807d13ad1aae17b84e30a0e243448786ab2afe2bf44c383490dbe2afc57d92a1227621cc265880f15ba14a423585cb08922ba492e914b10d60e0cb514abf8a321ad489648e791ce2b1459b82fb21b224ec4c38bc91586)) (q (ReplayFast.packedGroup 6 0xc268aa896712d625944b48097064a0d44ac7817b29e20d0c08e813126162d0c32789610c6e18c4192850b06b61f343cd90bf255a46440b087390d2e028c2b2409793ca025c16f89a2812f455417b888f111a279426d850b2b1e05eca78815b023a04c486b8057004a21b404780970b6a42fc26185f30612021c4de4309898e12441ba8938836b57ac06084db12760a8c0da8309064a4724ac7817b068202fc1ad87cb0f9a1fac16287dd21962ac455d862b2cd90c26151893b018206d417b832509b64724ac7817b068202fc0ad835b00ca1f443c780e7087e550a0dac3250a16225c18489a9024a06d2184c3250a16455417b889b1132136cac7817b29e202fc0ad813100ae0094985808f012e02544e7862b0612021c4e143098916110c85c85f30bf2266c19b830892c3381c8d48e2a92bb0c74a5d4845868a428c60f835b156615ae3e584ef22410c2628882390832105c23487ac858b04949d840c1854624ec28580c1058a15ac5b0896112ba278c2628fe5068a1b7caf988071012204c56890df0b6a1f543c990d50ec237c438b87150ee20cdc0d08a650c6a17fc08e953b0612113c59345ff9fca20242da84c5108915ae49d82a301820b142b585ff1642114c2858daa964357cc56545ff85ee0b14151893b018215ac2ff8fe508a6201c40690df1072480488f86d10b464e9a422c83b108a12422ffc345129e25448aa82f709c650ec3e5878b106637c41ad87710632540c0d0862920a221c43da8253167a2c8477093a70e0617fc37290f72502009406895bf016641e2590c5a30ba22c8488f45ff85ee4e9c38186e50d720adcaf2456b93be0eeeb028fe4858b0a8c49d80c10a162da45b789eb058a5b2456c42c585462dbc49d89eb16d2114c7f2880910261f54b0c87710f2616d426282f7066e4f4c1a181a10612047441d86932b3a1c0c16294df03ba382a162c2a316d224ec4f584c516de114c7f288090b6a204c3c987d52c321dc419b81a10612047441d850b092215ac17b8279027e0b1462c817520463a1cb14905d2d1a3edc3d585ff27f50c2617b850b1d460b5c03286931eae03a2162c2f71fca203441c845312f625e408e883b0d26567438193e50dc2168c94c830706124fec33185f30c4a55a2060c3252b060c94060930116c5030606083bb2622142c19282c48ebb4b7426043bb864a586c56642c5a6d626a2060c3250a160304717833705ee0c94271835102e2056c1dd816f11960d0417f82651c7a0b1480d960b1335030619280c1066e4c041ddc32513c2394c54640c1864a4c0419282f706a209e44f0895712a63ca413281f703420d0c9e98e851f1a1f343e887d502da42fc41c8d4d018203140618b3f07ca400459184c707761a4c956873502460484927875c87771144ace8703097e168c94b83baacd71f2c3e687bf0b6a59aaa5dc3471b5e52ec1ad55f3824a546e18e951aabd71c3c1928daeaa370ba4af94c0f8c520d1c3878c0ea75b0d149d65461868e29929ecc3370ee14c06a358fe49b5f18a41a38c0e854757f4151476986764c02151d3d928c2049487d831d0546122c982834f2a3648148ef86430ed20d0c6b4833b1b5d546e87d834f21864f64a308125063a546aaa9c5191fe20e44208551b86a20ba41a18f79028236bc6ca833b04c9321e7f288130faa321aa37c5cf28dd5186af682a315923f9440987d5100e1ec49ec834306b60c64982834f2c4e02fc0f682510c4a48129ecd5ed27b20c7417493c9063a0494af58b64a7b30a8caf6850b15922b54262832527b14ec635092aca6d70d0c80d433d867a4c22652c0391949446e26e818122354d0612c8f28a59f187c9d842a3abfa0a8a729d3d31ca61f32851c321064a307a5abd27b22fd23765ab955324091e4628593d885470a8c262850b23aa201c3d888dd06860d3c0ba9681017e07b4155d34104a10a8eaf688dd05462d941a182aa8d7f540c01242ab9296253419e8719069e4b3c5af968103e607b40ba80bf21f6277485d85192bce1afc15b82ab28c2453c88686250c8e094459d94e90f6e1ec4a8d87790f2220cc23d90a291bb0a8caf6850b11ba13141a7817527b20c64190962722c61dc42f784bd1f4d23761a8894b129a2d945448343064243ec1a78b570672237293dc53f0b8a504a676c17724f50a8e1a782a3066e0c949b542a38a1657b419290fb05460d3c3928f732d7e05d4b6180a319670d3cb3795b50c864ffc6768cc3047a32cab61d6b915115afeb5c89dcaa0704c4a8156b9898a4f62151c351069e05d4b378625017e43ec19282a3068607b4798968104c95ace19b8f8c9ca71e6c85f8e52ad47477cb51966e96af1c945ab56a38dd2404ab4ec0f726095a0619b9626acdf0d3c7fe565f869e0c5ab28c3f5080a13faaa9c643021137fe6ff947490930f14424545b8a96554a9ecd46b23a945d608e815f27b25902151c34327a609ae12887b50fa1094e062844b04a6039c33181b100ca516a0dac6a106860ba41ab91750f961f342fb85f50f7e1ef42da82a3054a124c3dd849504d600e417181b521a1586e09282e92bd71a841af92ad0f994c460929310a3530cdc1325139a27246a4abb5573818a4e32aa9c5510c99547e3109180aa33033ca8c5017819e405aa5cc3b3261951ae40987d527a70d0c1ad5365863a0c94565530b94da) (q (ReplayFast.packedGroup 6 0x1c7c8cb8519216218547d38be12aca0fa4a9f800f031a234405e8c9c86ab0b94533919708ca1c7c949834306aa0ba436d88ff11fa06221aac6932d5614dc1aa844f0f9a16d4974811d024a54145584465959a0d0c092831d2aee1f343cd8161014658f454642e585ca299c49d82fb232e1c7cb1e92930d26142c23284c5107604944c9832128c1119636d888b111206260c4953e85cb24ec17d871f11362264b4d86db031314645f04007812e122c0038189036705ec0b7954308ca11e46b4923e831305ec27182f729e216dc94982c91c5e2234851400792760a8c0c4800703660b9424a8fe510261e4c3ea880721be138c28586df068a57cc86a876111f223d438b87150c6a4f4c17d85ff023a057c0ac8065010e03a42278aae892b57cc4d342e59fca204c3ea83250f5d06ce9b295831641001e0038791190e2b62003d365159a27844a98b690d420ba4092850b068655dc89c87cd2cd605743cd85b50e7606cc0b084950f76159c00341899276025c151878b05ca062440c47fb813a186453d4189812e13147f2880721be202440987d521ae16d43cd87bf068a455417b84e32a061fec6f881890ee2153444647fb912622543fd481985ca34444a7895122aa1fea2b5c345293215ac1ad42e585ca23ba3d7c34706b50b967f288130faa20242da879b100e437c3df84c50212455417b84e30b9a540c40c89470313173428586df068a43546f884ef0e1a1c5c3b88deb066e068412c863127a2078c9108267036206dc372859d05ca0094383813b027a02240f88693175e123c0c481ef06da1eba4a3c9cd11e31b7c1b548199fca202485f84c510321a4c38386d122d523be084915505ee138c2e695031a222cf44a788d706321a5c0d082590c32078c1199413036e275a46bc3450dbe23568ae836a8f171e2c46a91550f2225e44bd87fa91ab45544ac89550ff70bdc27185cd2a064d3c1f2845b0c824acc21b863d097e4f2a3c5c2f709c6142c3fd80bf0f1613143c889eb169211241a1852510261e4c07380e500ca0274051815902b61dc408e816d0c3248941ba841508d62cbc1d885cd04b23caa3c8c4c5064a1e42446c25924411e2e05f915505ee138c4468b69167e0c9417b84e30b9a23543c58a8d066e068412c922103c62ed42ce47fb8a1605d446b84c50a1623bc4f58b490892031429288130f26039404e80a30ee2186419b87fa91df13141a0850b064a299246bd15505ee138c4468b69167e0c9406288d50f162a3419b82591a6123562e682f7087e111459180872a7658ac25f83dd14fe47ca3c5c0a301ca1e2c3c687eb0f364cfc0b084ed023a1b74a9d8b2290d7172c435488f8b96137c435469786420c943b842a5849a346a04bc097232e138c46a82a3012e0a944478fe510261e4c3ea880721be0d1c395850b0dbe57cc86a87610e2e1c5431a869711de23c42ff893b05f604744d1815906b60194043815f01d2113c5554697812e1ad415182a5111e23547f2880721be0d1c86a870d098a142c19c93d114ca0c84af382f709c6235c34b48d58546025c15288d5158e57cc44748df86ae424c1b548d585ee138c4a389490d2d223e4478ad3190e2d8a447c4e305ee259c4b586968c6f0d1c44742a591aa025c15283bb127618da447d05105d2433231bc637068e138c4d0905110da21c443a878f0faa0d741ad8df105ce0c6452e888f023a057c0ac8065010e03a42288aa8911f16d428596390d26124c24a84c706ea2aa43dec5d11fde4282152c8d5012e0a8c15284e312763f9440987930faa0a8c1a193d3236227446f8831905ce29844d48453111e20ec3499638854b2b3418e81250a160ba49e987cd0f361ef42da8161127627840518a8d067658e43498493092a0a942638e3291ab23547f2880721be414404b88d51fca204c3ea82f70d6a138c15195e70e3e0ce49e883431be2237c34b4961ac7e2c6cabf48d5812e0a8c4b0895d06421c7c19c93d10d6a579c46a496383da0c1c5e7825091ab0bdc27188d50d2f1a5c35a85192246186c7f88609223216fc383496192aa2564abf89e10d6a258c4b2832112c125969e987cd0fa21e6c3c78161023a590403280e901c2114422580bf1646400459f496381462586af38a8c92bf1464958495da0a2424c9e9488f823a057ca85488d93c225544ac8f828d2f1c7c370827129950c2628c91028183464486a4097818224ec151809706122dbc34b95f315a11a5e8aa82f713c6257c4b18b6f09b6563c0bd94f1017e056c09886df00ae4c2c5a0864f0c722e4c3ee8cdb164e1c343ad4309812e030449d82a30d2e0c24ac7817b017e223cb348065111924e622586271832594a44bc2f709b6563c0bd815b00ca02fc446888fa8761e2a446c0e7087e14d234bc4db09161a5c56c81252b1e05ec865864f1df635a46bb46978612455417b897b12f2136cac7817b29e202fc0ad813100ca4c2c5a4864f1df6112c0738e390f1611a43f5966d165d0c264f58309134e18de092895c8c6306849f28565a4ee0b32261c459227d0c268aa8895112627acac7817b29e202fc098862920a24c2c43889cd0fda14443ee8533138206d621f9216812f06d4151893b0182344404b830915a61a840928965064a142c8e483412aee44e417487cd02ba59ac3cd87bd0b6a1cec0d98161054a1eec24a8569000d) (ReplayFast.packedGroup 6 0x1bf6af6817b2b1e02fc86984db130e2d7495c832502f630543e587eb0fba432c58f8b39166659b236ec3371ee9119626a86bb2c8d025e04b893b000e1b7438f84650a2e1acc8db91a5023a03061a280c106b51196355871f08ca0c6418e8321157a29f435a951488cb25745a58a67157a0ba4b1e82fb08c91b7604b893b000e1b7437e85071a2220646118825063a23ec47b86df09aa120c42e85150f2a2ae492f80c515022abc5688851810e400a412c3450a0e120c80d88512a36555c4e8811d0e1a1f4c40788250a52112428a917123f62c4a428c3450dbe23dc47d8ad111aa180c55c48199a220d142838c23134e546c4e8811d0fa6203c8ea84cb2c1227023dec3472b991bf636e8c2326ca0d1436f9583129e25444ae88d516c2180c59e46dd8d5634445a7469f8d2644221cac6432481025e00380971526001c04b839506320c7419286972bda2b6435d813505ee50f22cec05f086653a2293c59d0a3b120c42e85150847403cafd4395800e24ec34f80970dba0e54af684d50a4e10fc22784490a3a108c301892d0b964a42211c423182e2c52293c50728d614a2211d4e7162a04fc42843958a0e57b426a848313d6226444d885d0a2a180c6118791139e13044d4839505d21bf405f8423087e11044e1910523f60e041c4839d0d5204b4ae8900f0c223f8c29344238a0e14a4403842310111bf6af6889b1132180c4e7817502de0d041ac87d3101e14a49c0843f0dfa270a36ec097090657b44ac895510ba14543c88603167e2da44f084d50dba02fc6118acd05d21304217900f06be0e743e587cd16461fac44996488f231b9488c900f2471108e3f5889308451bf62e591fb070204fc1eb46ddabda25644aa8603167e27841a880c518462b3417482fb1a7e34bc12c833e8d3f001c49d80970f161e4436e850709aa120c42e85150d3e02fc37e936b12d6259c3ca46fd8a2a141c26a936b16de2d0cad2880710121fac449938f16520e043de469f82ea443c1a0901b16de259c9e987950fa61a7c5a146dd89aa120c4ac895516c62da442e851518462b34174835f0f961f343e887eb0f1e1e5459f844b103202fc07380651126108c36e83951646416c88283810df61bf49394893890613b41ef8845a38213fa40ccb63167e193c06294588f23135424188991136217428a87910f2b45c4394900f2232538a3c8cc2313520ba44f289e1139e111c17d8f7f08f60e0404385d124e51e2e26a84830dc64c141a78725221a58547b884c10b3241043adc5152ad9025eaf6809681831f2c3e690df0f36030239dc3390d76120c38f8517270a41147fc447f825a046a23cc04d07ad10a611f8ede854710dc08441658bc6188a04bc6ab16a1001e0039197012d001e1518165000e57cc1aacd1115a90b1623f80e085471e2c39d8479000e025c1aa833722aa137406b82a302f6563c37584290e3e4f4417982c48853025cac780bf0546137400386eb02f645541aa816512de1b7c803950316564c2c5a286390eb60e5c27584288e770c9439d478b86aa059404b850b108a025c851873bab06059223cc34702c90d560b2800708f20d54af989a488f3025c0038479064a1cec8cb89e68e77446c04b45fb8c5252c223cc097000e0d540bd84dd02ca4264ac189e686ab4e4c04b4165812e001c151816506320c7419290a315ae2dc428984dd02f64554ac7852f017e10fc88d89e906aa1f443c780e700ca579c0aa82c302b50d564ba897723620b9c162d5030342056c985862100ea4c7ca74823882cb001c15182c513d2025c0bd84dd06aa049428591c92b1e0d0405f89d10f961f343f5879b02c90b1600382a3012e05ec26e83552c860d044e887cd058a42645b84355800e0a8c56b80970a160d544f484dd02f64724ac78341017e0d6c3e587cd0fd61e6c0b2811d05e6055a0b2c16509da432c3ee8b472c922cb204bc5fb012e11e47f2880721be001c151831d15ae0c9456a83190c6241448408ace88f317ec262850b28c211e2318c8f1156d17fe2da8795230917ee003809715920a8caf98b66867b146491e41898ee2028c4f340b58e3e4f4472581090169025e04b81890bf618c42ff871f067918c61a385ff1fca201c86f83210632001c1518a9720a21d84547908114f117fe7f2880721be0c9418c8279000e142c245869712da25c436f834521aa1d8438b871520a218d45b585ff05e6068412c811d16ad15962b282ce8bf7001c0c4832516ca1c7c190833d151106260c48097098a142ca304189800e025c1a286df03122d9419c85fb068a1b7c00388d521022cea2fdcb5f15060d6a0c4d583012f001c1518b67031211e41908a95064a2dc430b831906aa27a432a84c50a163f94403880910261ec42da879306860bcc12c81a1012e4bb411d830712c602740ba8e5b1e5a02fc2fd80e08a6f1384a334479800e0a8c9808b66816b455412d817721da4a6c05a8ac500490d568aa8007054625d44bb967283130a8c003818916e22d9c7f288130faa2db41aa89e908a65864b1e8a9486ab0a8c0038b6d02ee392c3279675168d062615180070f222d9a04bc3370c61001e17d82a3012e062400342e5897e2b0a0c4ca6705ca0d540c48fe510261f5423c449584b219e223cd0dd06321eba0c4d1970db61c7c23c82e911da23ac0c44479ac7a035c232c6db097a)))) (q (q (ReplayFast.packedGroup 6 0x42ec13382e109621a4c3ba82f311ba1a5c12c8f0c8eeb0c745358a5d0ed24d9239aca8d159a09641798f0c8e2729ac060834f151a2da4566825928ca068417984c90a164bb4183856485c725e406082ed1326195453580c10e262a3446788d312820d0c3b8850d05c629741798f788e270d0c12c8f308e231434171c7cf100a1f3485f87cb0f7e1a6ca0694ad0e6a1bcc3898711099e0b8c2ae858b0ee9264e53580c1069e1b6454689e104b2264c19d8dfd02da34c40629081167d264e176834f06821f3c40287cb0f7e2da478c8e0b1e520bcc0b682ff159a34f47679141047e0b8a4bdd69d218523ce47988130faa0c844bcd143018125de1768b3692eb096c05c949a82ab04740aa497391ce25ba4b8c34f11b925be36c82ed203925b6aff920084a718ac129496b87d2449a4b4c3df2c911b5e22590d88ad71b64176856a8da718442084007864a030434c850b099225941af92c30da21b5c36987cd09de1c4c886879b0b6a42fc6f58625091e001c8c385f721a1259e36c82ed12cb462437a4963817e563a4aed201068e433221dd2d7062510d621a843a92a30984a37494d8d724c924a5c55d277d115601784549293595c0604947a2ee030249ec7252cbd24b6016921291ff1c9c9e048fd81d638f247dc2b5285523e60178f5c91ef4fe450b46fd89ae1bf247ac461229523ce40880c0812f1bb404b48eba676508a471c4711be521862848860800f24f4003489b8b0259f2231c4632c5920562c48814857b3d6415e8d668ee74a7c9cc46eba3f60b2488246dd8f364cfa35ec3e9225d18c640294d88ad70d0c80e446f85e61b72060c56b000e025c06084dd08de2d4a2fdd1c3240115aeb3880c0894302fc12843eb8c722c5a1c4c61506ab11ac4779622831318f40f983ea8253112431c88e281830e243ac818909ae025c375856b090604a406086df068a128428383550a2e1c7c2fd831d05d2546c4e89557023a1f2c3e984ef0d7a441c3df90df101e1ab43b0852923aa189421f84ad09960b8413386311566226c30b833b27a20c540f9855b0b22096433d46318dbe26fc1b59467139517ee2418759012e1bac1aa871f0a2e13fc1ef8507134a45c43189379156d0d5604b85fb06aa55644b7860286ab025c1aa45fb8a0e0d1404b85fb13a255643e989e7168a203c58c45fb95aa269455b877321ad12861c483450dbe15ac0c484d7090604a406080971592277418e82e9219e44548898359023a2d9427784e70e1a1f3428b8ab30f3613fc2508a8902ce185c04e83f1288e4f3c59d456b87121d640c484d70252025c0bb90ed11a21bac94d807b023a04b4012951b11e50e262b58189090604a406080970bf625dc4ba8b6715ae27a418e88eb0a2e1c7c27f83432aee1f4c40793d7165a0e24477c3e923f60e04235812d2ba123ae094809715ae0c745b3897512ee06240608b7127a61f4c40786032b4a2d1a2fdc189018217ec361c725069e585425294da8bf7025c9828189025203041a787252186135c24183510a2a558c21784ff103213041f493a50dce035485d965f20f6015c19f820f042a050482b456b8312025c26b817721f643b446886eb253601ec4ba916e8313025c003928a825304a42fd86c3012e1b040c4833711d604d428380c111ea0c944f383430dbe0bcc12c81a12a76359c79882cd165605b418384cb089e34f4767824707a1062647586c10a0e1a5c04b856b2b060622475c13509ae373a361c6c30bf7025c0038b4d0d822d9419295830253025c0038129064a17ec5ad86c116e117ee19283190182025c0038725069e43ecb13961502ea237434b8b5912e607cc26b81350a2a17ea094c129012e001c1a188eb16b604d447748f5866e4d02477c007012e2d6c2838a6509965522476c17721da4f1a475c34f2d6643ec1a78175017e1b0c09a8507012e0d6c53287d109961e3c44d88eb01460384032852a91d747ec4df489ba3f629ca361c0070d5517ee241842f0d865292094c09716ce025c87d89dd069e001c5a686c116ca04a409a80c106860d6c3e685fb15120cdc12c8f1a8bf742fc2868007012e2d3426b8ab309de1a7c39b42b9869e1c94b0a90e3066e5a0485d81f103e609bc13880712c2a4f0c2e28f0a8253025c4a5894d01820c64192812916c9062e7868f1b057a0ae415382bb1e5e396c77f8d9503164214aea40c1812e226c2fd8b5f11d6025c5b68347018123ae003809716a60c741928acf0d822daa060c507000e025c5a98a6501824cbc59245fb812e226c0038b5311d6141c003809716a623b447785fb12ba0c74b5289a491df001c04b8b5311da141c36085fb12ba0c94b5289e68bf7392c0bb85fa91db141c26b80970dd625d41a188ed16e21b0456b831d203627a4b1f817711a24a6c063807b22dd23b604b89750a0e0c9480d8a6513d2132ca898b2c91d7025c5b3895d063a0c9456486c116c923460bb8fe89137025c0038b530e4a120c8ef966f0dd214548b8920a913318a452f48978d66460a2e1c6e30b861aa487895ee8c1f4e14359836f09aa458428b91290c2a1c7c30745c389aa1adc2e18700912b11cc9fa48938c8657ba41ad38b27e1209699792ac8dfb04cc708465f8cbe488c41a84eb222d025e04b9197000e24ec04b96710df92066ade81748dfb4ae437e8d11130e2d5444b96c112b9) (q (ReplayFast.packedGroup 6 0x33642d995d68e2317e438787110e711c6e87c8e2e8e23465442f41b3a7f206ca358c4d70d2f47e487f41b38e221ff40038a9f03661cd438d8af50d621a5c49d8b008d631e640038a9f15ea049434b8b01000e26c4051850b0a3207dc38f817106821b7c3ce86b104ca2f0466c93631b3d1e763fa87ff21be1e7c983851e8f33001c54f8af5024a05dc4d880a32b32058458087990f3a437c3fc80070a161c7c358905115fd1ac628c89131222461434986b10926131c56f957529f6428238dc7fd0dfa239c44c80071226244438d48998e6a07dc3fe800709ae1c44466848303663e9c46f826507ca226457f48e78e6a1ff400381771362028c0fb84d70e22233438f88df095a2a2a46fc615000e26c4051848303ee1c7c7d384ad07d20f9c6548d0303fa07d466147fda7f21ff246ac1411eb5234608c93548ffb06cc39a87fd11aa4e4c95c817b09b61444865852f087e234246ac17b215523460bd81f7067e235405180072b1e4ffc46848d5800e26dc4d689b30e1e05cc89648d387ea3e9a3fec7fd0e6923463e688d08ffb465c3fe48d18c9e33a23fed67103ee001c19f94050d9205ec71643558dfa0d520d9c00703664fe455341b38e6a001c0d986e7a7f22c120d9cc0702f6001c37381b321562c2c58884d115fa5204350812510ce1ff43dd87dd15cd1b9e0bd8007161e1344373488b95e6400457346978daa1a5a444c6d90d2d1f36314863915d910ee807843a8a4f120c2934735a7f21cd400389348e6b4fe4388ca6b000e2c0c54f891112262c142868349254221b485f908f0d261a6c3508b0115ea138c241871102de1454882953110ba1e543c884c10e0a56143808593074d1c460038b030d422bd4241869b1602138c349891312221454a98885d02821e4438246f78a1a454a373c0070db22a9c57e869785d6499a0d9c17b09a206ca308c50d0d3643122d9d03904123d4224ac5a3092911be0d0825903c9119e0d2927a864b1b6417686f686431a4c34c8f5916a5030699b93f0816b3c241448e66800f001c05a80c105da0d1c4a340b5800e02d45358347064203043ac832522aa119c0bb90ed1c960b1494d86d52922009449982ed11bd119e1a3832101821b5453595b312da0d6c46a87cb21be5894925862509de139c3868ab313be276c19e89c6864b0d1c19080c10daa1d64176832502ee43b472582c52536237c0608a6b05da2ad4499926708de2cc2192c0c114d60bb41a383210daa0d5c3e590df249613bc27391b91342222c444895d06d6499c4ed89c7063b180c4c340b5816a001a162c109019e119c88740b581820bb416282f3016a030436a8a6b063a4f3ca05833914ee4204543431d858a0bccb1e80b581820c7417680b4863b030434b95c10ee102d653580c1066e3dd4192940b016a2d82162c2c5018229ac17683470daa0d443088319063a4f3ca0585b321022b1a308c71f01821b5453583590f96437cb1286252c7a4f3c900851914ee48f454342c5818229ac176834726ca0d640608a6b068e1f2c86f96250c4a487c17686d51596253c9e792012be62cf45b09067169d025e30c94fe800f001c47980968317028c162816080f701eca574097812e43ec3888007012e0c840fb80c106a20d3c30882650315184604b8711000e0d3c39281f712820bcc3b384b90da21ba43738611260a3dcc6594611ac2a0c8453580c10146222c4ef83430c220bb48a18f6d1eee1f3c10488051ce64b1c16391652212261a0c5c2ed0686062a388c097000e0d3c1a881f70e224c14b3791df2b6a12f4373893d04ee20642188fa68e230cfcb0844ad8a2a4d5a04bc00701821c4404b8177290e29ac4ac84ac812f29ac1a8832103ee278413280a31e521cd466c8e0b14d603041a88acd067e0bbc04b871f0a323c645a8814f26ad1c460038a6b12b2255438891552ce61cd61798a6b064203043e68b5114d6278419080c10db20bb41a196550f9e2014468871f06722f1c39a80c5191a2cfa3e6c4d7026a54ec59184cf0d3e259a388ca6b12b21c44256d29b09591c465358acd13c2028c04b8b5109ae030432a832103ee1b641a195770f9a1f3c3cd880502c20474388871f0a2e23349ab91070d260bbc2589193051232a2388c0c105de29ac4ab89530e222da2468d2c716d1233e153811a904b14545a947bf84b2379a3bac1412a69001e4a480068e6b3db470c816d1a7d1c4e005896a816b096478c400794d6001c0bb8e4b21f62cfc54680b52cee2d8a05ace4b02124a6c87d817714d612b419b80b521ea2da2256c0c114d60bb44aa86d902ee43b4566926716a211be26b807b22de2342170c64310324e2a04bc0c1063a5662003c0c105da001c1928319012e0d3c85d826705c20b8e17996a885c3030436c831d14d64d9452e8343232612b44b9409794d61cd4546400781820bb4171835f0f9e20143e587bf0f9a030436c846f068629ac1a790c301821b6404b8f7905e605041708ac714ba23a44d09137155247ec5a995af000e51544738aca85c30d3c06086d91e6236dc0e68f611d0e099c15084b105c111be53580c1151a2d8c89b8b230e2611bc566471394d62d8c04b80c124ce2b743898735ac7a2da2389c0c10d362092171c0c105c60bb41a1835d14d60c9418e834301820bb436c83190f961f343e787bf0b6a2014389933b0e6a) (ReplayFast.packedGroup 6 0x9f414a8da28b5b25647cc458b8b16158c2d6931b273126a673f81fd1db125ce241947692d739ec0fe8ed492b33b5c0fe8e7c92a717ac9474947829a1302411c6ff098102b6354908c81531fbc38140038152000c0564763805201a22b4c5692736380a0c2c191201d05ae7948763030a07447d181cf18ae208c6758933005206ec758805502d60ffc7ce80df076602943c2806882d73ca40b58763030a088c0e7866b0afa177c31181d11f4606ec758882319d624cc5eb8519103e3b7c7ca95c50ac240d411e80d70e360992411c1cf18ae10340e88f951f4606ec4a3802f2b163254758472383f6277a0c2ce850ec63ca43918c57030a3e744118edf12a633ac01881fb13be1e1c3d28c290ac607747d14953838a3ac44a9822911f9208e3b1816b1e522f5c109939f25b240e440f8d4d19d6022428c840901b604547ca896b1f4506163b1816b1e522f5c1ff840708063e54675881f1dbe07ec4ef92fd0309207e2ef866b0426559438f87251ce2188a391c0650e463ac440f8edf104308fc3eb8d4c903f1d8c0b58f2917ae0644109939f25b240e42f78d4d19d6007c4e685710b1e1fa408a472380ca05ac3b18f290b3648741f2872300c206e2391cf290ec605ac203872319d635340e389cc8ec7207c79489e71e5205ac7d489731f460664675855d0052208475887631f3a197406f94b88ec725cc7d188211d623ca40b58fa9033233ac5eb87631a9a022c06c89591f2a0fc41fe823f049226a476f47639e5205ac3378fa912e63e8c0cc8ceb0052207c5eb962913263b7c4e787872066562c11e8f951f1a0fc41fe876309fd208679481bb103f3a14794816b1f5225cc7d1819919d600c4104919b0f521e244ef80ab015a3b7c0458d4d0fb63e7406f8c571c5e07140b68eb102963e3416e8f748fb719bc47996290b2e477a0ccc1991d0a088402281bb1d6216bc76f823f192235322fec0552b4e0ecc40f88230fb61dfcac5802b05b23e546da8f5f056647e20ccc5af1dbe176c0fe89d118ae0714758858b0b5e3b7c0fe85db0aba08fc6a68057293a10b47ce865d0bfa20ac3d288211c3a06642d680351b6a0bac0a28f7493a3157449687a90f561f843bb958b0bfa3e5432e84011f3925ce794897303a23a124e7c08d040602aa4b9cf2902d6273c75888df19d6163c3368fa9041200c48cd87a90f12277c05680ab1dbe022c8098d4d085a511c7ce841501be4e0c62b48df8b5e3b7c4a985af1dbe1f5e717816d047a3e322d7c5eb13b105ae7948fab0fae05ac7588589849a35349cf962082d73ca40dd87d71f563ca4742816b13a23e8c2c48eb111be35349cf8edf03f633ac203840d0b5e3e747ca87e10cb60eb4411922a91bf162446f45af8ac6101c2068f9d1f2a00e44b945899f5627447d185891d0a158c0b587d713d23b7c0fd8ceb080e10347ce8f950cb600e41d685af06f527a64e887d71e524e7c6a692d919d607144e6cfa318ae03644df83b32b8a0ffc7ce416b9d0a1f5c4e88fa30ac605ac76f89cd19d6276e4ef92fd27312736203840d139a3e720b5ce8513a2276c0b587d693c71034675416b9d0a3e8c2b192d9207233ac044803102d602aa4edc7d71e5207dc114821319d63b7c4ef87870f4a58840e38fa3129f158c9cc47d79e523ea44ed87d7129e3b7c0fe81cf1d09253e0e78fa91d0a08244eb8cea8faf276c0fb8fab1e521f5c4a78edf0376587a4a7cc571f523ca40dd8eb113c63e8c2ae8657137a27a46758a170bde253a50bc0290a2a0ff43d68f9d0752037c986494f9e5206ec7588bd7239a253a4f1c1d11e511f5e62b8e850fae278c75849eb937a27a64f489ca93c73eac02a8fa913b607f476f820919d607dc4e58f2912af2f5c4f480ef0122255c4f149e9808e32424f1cf9d1f523e5447c83af0fc649ac3c0802b1b69255e83885530aa215242a08191080a108a3ebcfa913b63a140fe8edf041233ac2b481f71f56273c7d186570fae35344de84011f3a545c33b8956937b315c4de8f9493b73ea479489d11f46276c4f189e7839e315a4f1c9db1f56252c415903310422f5cac58f9513c23ac4ad38f9d2c42092c1f883fd135127860dd8f2893b73eac4a5882b0f4a3ca4742892d18ae276c76f81c52c3d277e018906093b7252c41587a51d0a24b462b8f2913b63ac48cd824d19d6353410888fc93b73a144968c57038a3ca24ecc211256d1c2e385837a93af03fc01d901493a33eac4e889cf1d612746126824b1a9a23a64748f8c939f071c79449cda37e3e524e5c24d1a99271e10b859e938740cc82449c19f1a0c1c16c8f5e937f00a404595a90f0a02924ded5c52b1653bc4d049a9a39a3e324d3c783011a39b24d2c0f71c5d268e02e94e89343195c9d9499ba4564c6c8cd4993841a49424bcc94b1f5525ce1d6837a92d70eb44aec561206925662ae960e9267023404589331dbd255e20f8a3492ab042c7174953847e35324a7c24b1f1925261248d4c928f073c0e88864926b021497d85cf263924ce9cf8d4c91e710b480948e982da38ba473d4dd1441237e75888cd849a3eaa44cc0c514292196ae28fa28fff18a4529862b14751fe60fd8cea8f3f18a44c8450b8a86154431141698a16457c3ff87f90f3e21940b484ef28a11ff60138e288f3b07dc13247998e1e5abc4ec47358936178a2d9c1f71cce))) (q (ReplayFast.packedGroup 6 0x57607d89b3087e02fc2f98625085a09944d68621217226da009cf29023e315c0b580071a9a057475881c71f46004c7d582451f3a196c1d9841f15c23ffc57642459e52057475881c71f4606ec7428c57005a1f0a009cf2902ba3ac40e38fa303763a142b18c57005a070c7ba8d4d00a600ac0098edf048a3e741d980690efa1e8cae98d6f052a09f47d68db511623d7a009c213002509162c48c5682bb35340ae8fa3119a35347948c5717ae00ac11f8edf103e455c2048f9482bb35344668d4d02ba3ca40ed8bd70056177c2c7823f1dbe084c40f8115103a41dc3a2864c82bb3ca40158bd7049a10a47d5411f9e52097c794811f005605749cf8edf09d23eac1228e2e82bb315c0158d4d02ba095606e80d9069905766a68c57023e3ca40dd8e85005a071c7d1825504ba20847d582471dbe17bca0d87c31f3a10e432d815c8f87315c6a6805300560ffc7ca95c50f8520866a68f29023e071c7d181bb1d0a158c12a8c570056177c2cd864d00263b7c2c4806180c206e22c4c02d0056101c67581fb27321ea43c48a16869b33ac2038f9c823f00ac758811f1e5219ac2c48faa8493163c90e411f84923ca4015939f023e3b7a124ceb11a9a3ca412a88211166092411f8f8d1dbe0d344f448b3919a3532410cd4d1d6223347588f291a9a2f5c01584298806207c214481d8ae2163ca79921c8eef273c3bb47f3800e28a23edc5df20fd1f5e69281fb1a2d1dbe3b78be88d4f1a9c45947c9960e001c52747c3a72e562a3a2c4f50e8a10dc25b91a281d703acae747ab96a628fa3bfcb01000e29223bbcf9718a20ec47c7476f986a07ec61345fd8bfa332238dc4d50d521c02353c00712210a8e1b88373054517f669880db1e3d17662f28191229e44322ebc71f2ac90666353881c827715e4aed402b805627847948e851f52066409d85af19d600ac0e285d918ad04ee01581c71f4606647d48fab0baa195c09d85d704aa097438d413b8056071c7d18fa91f56195c2ea81990ede17f47d5865702d6001c108813b0bde03bc0838d4d1f3a10e420f8aec8edf05ac003826104b204ec30083b68e3704ec300c20919d517f69198cea83333ca40cc81bb005506667948e850c023ea401581c7038a3e8c62b86571f56066467585d98bb217f2300c02b13c23ea476f85db00563a140fe85d71e5117f62748d4c8baf07142b48c56848b091487c458b8d0e5052278c10502dd09a6b4c928082bb272431c89e4805700ac794411783ee07d2015c02b1d623ea408b8fa3023e3b7c0ae86570cba3eac7ce87db04d1057612a825d027633ac12f815d1d0a09a44c98fab04961c6a134cd4d04921c6a0aec2092336266c54389970f560ea422787771f3a38bc4a5847b21f23eac2168948827715742cf90151f56011c01d89bc823f3ac411e871a822f00ac12a8eb11f5207440ee81db1d0a315c7ba88211dbe045c67585d91a9a49447d5824b1381045e02a859f1f56255c4e5402b9e523ea40158fa31d6205ac003811719d6047c0e781d91d0a3dd410483b704b208e409d86570cba3eac7ce94ed1a9a09244e0413ba3361eac3bb82090aba162c52f86ef246618042eb90a4823f045c6758eb100563e8c7d48c57023e04ec32a86570cba3eac7ce815d1dbe08fc6a696272c5105767d18fa90cba3e7432a820d12aa099209dc1cd1eea315c0b5800710423b7c10683b7014617f47ce813b04c2116c33789ad1f5618e4b3789b88277255453c411f822e33ac0158fa302d6001c7588fa91d0a08248cd83b70f5608e43bb87c90bb2569c6a68f9d0fb625e208bc02b1f463ea408b80ff007640540cc9620822f3ac408b8221008a324446f41179f463ac47428117023e3b7c2d782111f5609346a680ef04c9047e62b81fd0bb6274208bc55d04b206644f58faa80573ca427885d10b7e17343768eb1030e05ac0038fa903a207740ed802b1d0a315c7ba8ceb0412466c0188055076e1e843d387a904ae08e43e1877f0bb2353408b87d71f3a23cc3f94117800e245c52f8a7915c2027caaf876f10260bc40ae811f04d204ec08b44f19e523ac40c3816b000e3ea45ea8bd903a207747428c5700aa00ac675820923360edc3d4825904ae08e43bf84f10bb235343eb8f9d12d61fce7d5824b11d11f5e06f87f3089a26c22ecd19b0f521e24104802d142d13c68cd87a1041200b4003891714be2c1c53c8507099a037c04f85250ad21dbc40385d90bae0574278402b9d6200ac32a88df01de1f5c76f821104c91f5e75887d711bf2a246a6402b813a3ac40ee8c5700aa05ac0038a8b1a9a03bc0158a5f14f2141c46f96351b521124a758aec8057023c07781dd18ae07440b580071f52096433a83b714de49ac4ab804700552a2e7588a8991be2332541c38120512a060488217258129fe1d8967f2b1529f611091fc94f73b5c9b68ce4942f022c9de496b8b1e23ca015c5ad12d6285c1d788f9272a00aa53cc98b000e26ca05ec1f7017929de02a876293d317bc327908924a227a2539c4d509be1eb2413c4f7104d298627b928494bf2bfc0038a4694bb0fe48324a3b8bce192a50bcd891b0207f46d849e98b3210da4f3c583009a09640d7406187ca01824efd0b52c5520b6416894a92d725ac7c949cf939e3e441d98c4e939f0eb41d78c52935326a47cf49cd92b239ac13f8d8092b3) (q (ReplayFast.packedGroup 6 0x455494d81770576392cabf882921da20945738af3161e2bf401284410db21a6409882e2857b0c643de8861026a135c3878319057a1a7c85242bd90c20ccc0b48867057a1414121891d123626d4375860315c62bbc9ea844f0c590af60bb85150579219e6118861909e1aaa42fd6911ccd20de42f95c310cd0c8666182091cad090e535824306420abe19982ae8643090c0b48a6b06420ccc582864d800e2932214c917106d0c861998243064229ac50c842914bd0c8653582430666193452f424382d20ccc190824304cb2c440038a5884870ccc19088cd06660c8418c893311ce1b544b6833306420c6449988e7099a1b5450f83370a0e18a43b8886104ca26dc7a9845301460f4466c8dc50b3e090a430c91f124220a4b1f8e4b10c124ce611893290c302fc4304933929a001c45f88c1148655fc281834712652536490891f143e55fc28396a5136d24ce80d898e90c32bec4268af0904b43b416280708e231a4c34c8d7514890c861908711068a0c64ac047118642001c0b48a5302d20c8418c8711000e231446185052afe4dac4c847118642001c0b4833713fe17e4282831914ae0bb49fe8861145e1bac522432186660c840b488250e22308c4278af68e23141418c8710909f13148e34825909e2c2a190c33302d224cc18c87c91616286c266870f12aa1a644128320926705a42828319109e1c4619b8711076d213e282831914420cdc1db85f9126626e4b1f8e4b057602fca698af30e8a42e2158c2f50d7249b2153cc23148505a6af682b1000e05a4153833713f50ac619982b08ef713149db42c9996a332c11e8caa8563213c27195030dc63dc417b877b0e0e0b24158928102360d3c4ab893c8ef7213c1a7896909c61b8c4a68f710ef525a60c981911279255e0c892bf02e925562828dfe92934a349b993e091db111c3159030909f05a4955483794d623b2153c83714d6213c00386ed054e23b619b89f6857746cc15d8dde909f1bb4153884f27b1233ea3e88130faa5802427d47d10261f54b0088378dda0ccc15392aa905305dc26b81351ace233c47642af9606001c5254169866605a447382a7854e05a415784cd000e0c641768967068643ac3498a65148614047ac42af82d20a9c0038a6b14950a9e0b4833314d60a9c5818a1f0a0e133498289b7017e028c6e2844f0892114c57288df10522c220b4d0c3055e05a41998319143a05dc4c6946b14d629247f2955f106d0abe15790c285c7054c1739470855f0abc18c947d10261f548a182e28b6751f44058805099a5212171c33302ee4c1405f8725055e51f440387eb02d2260417188f709061454375917109fe284c4b48a1485c71b64a3e88130f261a646e5811d2a76284c227962f01cd0abe0b4833314d628641a782ed05c50ab659a835e854f25ec2d94169866629ac003850d02d22c0487d89b5260a028c49980bf0f9258d4224844f15de20a45714169866607dc3928319054e43ec98280bf02d20ab415786aa855b51f440490bf0b6a1e6c40387eb0a1a001ca2884ef09d61b740b3809d055a11ac22d89ab271e26b20b4c33303ee1c9453590fb000e26c4051816915ea0abe241813509ae145488484ff056217bc49e4169866629ac982850d000e0c64264869902d20474157879b217e427a157c6d921f626c405f884f0f1a1bc4a9d8adf01c20ecc07242ad89921a64826848e854f0ccc0fb90fb2186477c982966f2b6a12e413284e9127a0a9c15782ad02b223f4ae58115208d16ce86181f7260a56d407680c7127a0ab42d949338a1a24ca36ec50d28fa1b744044947804e3902121c2431d9d24ce55f88090f3642fcb5a492d953603144ce4917800e4aaa474c1d90e110b7e50182df1449239e52a80071619237e51c800715e12336584800714a11936003864c9167239c50d42c7858e075c383483794561bac52048219bb6435a3e1d30f03391e8e3ee8a0280b7016c4a347999356001c4c1477da3561052190c6ed0641057626e815a823f047c0ae47638a824c8a3a2c7cd1ae51a764da89870d3a2672326c3370f320eda2c4c385280510a618c8c0e883f20dc332439984ea0c5a1a6c70f0daa503c8a0425d81be31ca12ac399135909262849450848b091c1268c2c82d7295c31c8a36823f047c0fe81fb1a01029e0538c7b01be35520aecef31982082472a411f9d26080c65340a781ba036467b402b805632ec06e8c708057036406f8d268027047c62b816b000e00ac00980a702ba3e746d480df13c60f5a0aec0a71f463ca40158c570026047c0b58007080e33ac05183b704463a1449687a90fc2562c1ff8f94814f315c7948013014e353406b811f02d6001c01581db02ba3e746d480df19d608a4047926b2011057662b80a71a9a071c758802b273e3b7c1208fab085a0922053c2550055004e794811f18ae00ac009939f1dbe029c0e381bb1f463a14016824504ca07dc114892d19d61ea44999294814f3ca40158013273e3ac4b10815d1f3a315c02a80131e52047c015825d1f460ecc4d2826503ee08a467589330052029c3c2876284bb00ac2ef939f1dbe05ac0038bd70ae207442c790771d0a091444389b3110626c4132914f0e4211340fb87671c66518c7ca424582d6001c12b80ef0ff20eda0aecf290056004c9cf8edf023e05ac00380fb1362141c0ae82411f55) (ReplayFast.packedGroup 6 0x1f044738ae52cc22bc23e0c00727f2095464186aa84ab1f0412a89b48f83590c39cc341254118b672589b8863b1b646b542e585ca42820b1c62d013e4fe4003831d02c624a45888aa706564c4457e860315e6120c00393f91252138c39c87c115cd1ce628384490a52201c3f58809018a120c9c784ed07be14544224163863a18b404f93f9000e1ce40b186ab0ff6248430147fb800e4fe427187fb0c0520de26591c68ff70dbc8e384cb10d6240a0b1d3f90a0e001c2628fe5100e202486f879b0b6a213c5528125137e12441db837506921b7c28f84ef0ff6058a39cc31d0c5a027c9fc8507000e218439c80c315e11ce6003850727f2236c061870f02124fe4283800715360cac1a491c7106e132c39c8adb0be60d5246dc0c315d1218628380070186217654d931115e10c769fc8007063a1b7649d89b8863b001c9fc89590c5a027c36e885d1c960c7242ed3f9000e1314725899d257626da36ec00727f22564316809f0dba138c9fc8507000e1aac241893b135a1b7c92f89ab0f83272454646dda7f2001c36e893b136d1b7626293f9000e4aec49d899c8c5b2a3c00393f9013e1f0458886dd0c590fb627185cb25a601fc03b802501a20fb492346dd85ee138c2db86dc8c5b4fe400383b7065a18b235fc9290d7d1f06611915527f2141c003886115f60d2464186df01861d8457886252566248435fc4e30253034c06886be81870314094409f89c6027c06193f9000e1f04585892916222a9c55f84532622201c57e87eb0906145442e87910f2a25cc3a288db15e51f06061809f27f2001c3e0896d15422c241958349238e20dca9084cb0d264414570496d9342030a3e0c507000e5a94178caf715424c4458440c3a7f2001c04f8507127626dc4dc899d13661c3c1958def130e0d2495086df10da4ddc85f89ab269a1cda04fca8f27f2308c2838007013e1314b5e409f85ee2a3c00393f90a42308c16382790dda141c8ea88071026203486f8793107225e454a8b0b1246249c5888453013e45d441d86930e5e25b48d640a18c9e1d1423d8fd2813f001c0098f751c5e019409f80e901ce36d4050809f018604843e082f0952b471c82888cc951f001c9fc82c51846261c4db884f13710b1617b84e3058a45e230bc61722f51bae270838908d614541c091050dd6104c1c68dd709592a3623585150702441437586a90da52a2e5888ae507d62bc2544d5252a5d2a1e4da8ae3161e2bbc9ea844f018a57a251cc177200d285e22389072a2527ae0038889153527a606280e693cb141cb43879893c7112457649e18326063416741c983920f7499583d9009648c24efc125245127469ae8e16939f195c79f49cb8326151c0c685590d8a0b3a4e4c6e523dd27061db89bf864e56224dec4832905269640c8d089343141cb52499b8a32405c25d9170932f1a4c28b91b6932711342d592de92f35ab457e496d8b4659e24b5d1c7123d259e17a82d692b30b144434955a38e239a4a6ccff19be1bbc683494b9afe3dd249ac0c50892596a499c1a705ad245e196947d1016201440490bf099a141c34c873312961bc23a2c6550e89244e06c89be91df098449a40a98b7e02a2375c3730dd50e2685883888d3f1a7c86d464d897a193244bc2c720d12236147895891170b1c0d947298aba26820c4c7290311219e163946c905f0b1c9d1415d82f6057238dc6e10e3520a63609696815b1b8405642d5858e0b5216bc2c705ad0b3e16382ce859b0b1c166433f858e0cfa412c2c717591fbe1638e768f2312f43c847d983ee4d8235ec01d0d791ee629f95528e230b1c6a746f7858e20ba375c6fd11dd0e2637e83888dbb0bd44464565858e159234fd0b12299193625a949485a3080c3ec416182c20b42250c16124c510a60b0917e884f145c44b406780aa019a19cc7ef13290cde47f92990e0d0cce05d895685a717444ef42c78672058215ec3e508ae40048c691ea8577189425042af818a5282121c5cb235d062e12887b9084d05a61f2845d29124c5c8d5416194d605a40b082ae82d3062c0b08169066609920c5c16103160d4418c824311ce0a9e1a38fea848705840c5800706320d141ad87d3101e3f94153418b82c20c640c5833706661dc450f88e70a0e1b541a482bb048626da15dc18b02c20ccc47386d5143e141c15d8e4b15ca497c46f42438146090c9a9418b82c20c6419b83330ee2248448f8a1f2afe1b7c1a489b70146141c1218fe50315090e403880921be1e6cb27851e8317308c57d416182c229ac0b482bd0c9a058415e816914d60ccc582416182c21c3c15e8a6b06320ccc0c58a492c2e28620c5c333057a29ac0b080071602062c57a813509ae29ac0038b0106320d2434f86f683170c6434c83490ded058619982bd0852090c18c958314d6286417b84e30d4e0b8c8bc89b10146143418c8349254221b4438879b217e1e3c0c58161211e02fc062811d0d2605d4575815905fa0f9422d82d3086e12fc16342e3916a001c48942bd82d20c6415e82e3000e1b7452b84cd0e22259a36ec0070a0a308cb5c8a4485c70ccc19b82bd02d20c641db8a2105c626e43168b0f28fa1b7440484ef217e429412486931aea2bf2316c4e305ee0edc0518c2315fa3f9440488130f361e4c0b0811d2c8201941db96310316112422780bf11150b8e1998929124a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1464472871f22e212ec24482c50a0e1dec198950f02ea18941a090e086634fe405f963d032d0b161f285190a4210fc2278da9086e24045568615269e011c8f54249a7f2001c3bd875912d601620b3c1630a0e030c0b193f901ae001c54481730492059c38f84270d82141c294880b100a20243cd8adb15de2a6c26586d5058a05d41a091d110d21a4c2778b1d23da0eda162d3f90d82001c54d85070a52202c40280bf032e538458e41978a0e001cb2c83b682cf4fe4003877b0a0e058c46d81630a0e030c283816327f2035c0038a890a5220242da8759100e1fac3cd81730492059c543918f0daa185439588130f26202c4028909120a2b6c54d82c724221a4c1a4920f091e58bc37883d110d2048c1bb96310b4a18bc38a853d076e1d5c3d087c50342065c1988e8082cf185428c871f27f2035c0038a890a0e436c53395df063246041db86930146483c0b3812509da24b454c938f15350926290816301ae11ec9fc800715121d6432787cd1fa505ce283875927f2001c02c80c3120d058e3ac93f9000e058c0b98e4b12b2220c301811e82e74fe4283800702e6241c480888308824e04b1f8807017e21e20b9c1730212058c3ac93f90a0e001c08f88c704aa26d44d59661135905ce3ac93f9000e01c448389011106247c22083972c8658fc3878341017e489a0b1d3f9000e05cc725816282e71d649fc8507000e534c0b989071202220c48a93812c7e1d1443b880682e709240b993f9000e534c29082c50e3e135c241810904aa409c4d589b308f626d4a229436858b092437e817302124fe400391a5025a1c440b1c9ab02c626ca0b9d3f9000e534c3ac850700e2241c4808883122a247c9c0817702e6201a124c75927f2001c08f8907121a220c48a887f1099047e02c82c504920724725811e83934fe40038987133a1a7485b411f892a377c041929b236613849fc81c902ee1c7c003846d28f20edc47787cd0c9e2f747d385ef1ea6076c0e692f307ae411408f4495a7f2001c24a89b5130e267454489de892b4fe428380072c7e590c05f83410d5612544f5966311122a62124c2c500b24fe4003871f0492392c4ac8987133a01fc2ff45898c520f4203fc39b0a32115c800917101a60344244802500fe16222ffc1251c961c7c9fc80070f3214648b8816313662ab48c293691709092602c82c51276001c9fc89ad0c72261c4ce81250e3e141c36f834904921d844d985ff10d90b1602c93f9000e0b1c8aa82c51c96256438589ab0e6754ec098934f20011c2e72593f9000e058c84089b2858b016416293f9000e1c2c51c89b5135a1b54395951d069218e464187608e1704248aa93f90a0e001c24a870b0daa04c438889ad24be1e62388c17725391c2e003850727f2125436a871124be1c2c4d6471193561c2e0bb93ee892b2bbcb328ae2858b016439593f9000e0b14443951d13aa0eec4d94249898a21343138447017e48241e841638a0e58142914059a7f2001c0b1824916222c3c02c93e9154d016602c813523f6001c9fc816304922c3c24a807100b22c440628af3026a135ca3e880b0fca20143888ae6892b4fe4124800700b204d4385800704924fe40b1807116222c3ca3e88070fd6202c40287e500b21254579813509ae1c4622789292552180c2d58b0a892b04d426b93f9000e112449a83b7092a1c2e8fd8ae6892b2c3c36b966d161618949548619092901669fc800704922c440b18b0f15fa4ce46e58aa7023a54ec57393f90492001c0b18b0f162201c457e8dcb023a12041ba9339154e1a64a3e88130f26202c40284cd089e0bcc3858af30e2202fc36c86f12c5e35ac2d1963116160edc959825903420162388d15515fa2c3c58889290e224d3c6ab86d908b635ac585471180fa069c899804e8e17001c5888b0f15fa51f46e5811d26722a9c40387eb0dae031449a966d16160edc312861904b21c4433c42498e1601c49fc81630a0e001c12488e70daa2044061880715e2437c1a487330ec21fec5724733a7f2001c28380c315e224841a48de10c062c22124c70b00e2058cb1993f90a0e001c0618aef04922b8c645910508ae0e344de4249a7f2132c4aa40e38a0e47544058805101242fc6e586990492057c39986f1065a038cb1788148e17058c03893f90a0e001c39e870b11ce1b5440880c3100e2bc486f83490ec21fee31294ea8e170ea4283870f0ff61b54a3e88071012437c85f92590d5612046e586990492048c39989170ace1c2a3fdd3f9000e213c57c473d82c601c49fc8507000e1dec8ea880710121fac86f85b50e7a239c57d8a8b15ca1b548c7844f154a0d246f08761161218949599155000e248406980d1004a1fec0b694908ff7116c7d8473d8a0e4fe4003877b23aa204c3c9880b100a202485f880721be1c3c39e86d5248649641a08175017e1aac2408dcb04921a6448b815f0de220ac819958b01c11cf69fc80070ef62552038d3f9000e01c439e89290f8309544dc473d80e24fe40b1800712b209543fd46eb99161baa12ac1770e7901c69fc8163000e256412a8b0f13722bf40bb90ed25362224553915500e2009409893e284ab4fe400387c104aa392c3fdc9b52c6626da12ad3f9000e1aac12a88e7136e28e44448aa484ab4fe40038c8304a91f069fc80070ef61f0472591c7136d1f069fc8507000e) (ReplayFast.packedGroup 6 0x372c4038809101642ec01b811d02421fac40282670db21bc42b0953b13560eac2d284b3027a038c4d681258c86444425f910c81c74e3c27583e107c6200a02cc11f27f2001c492805881435924b3684eb01c5013e027807f0e4a26f403f91df0dd259bc05090fb069e404c4d295f08143013c03f8725058e589c4de96a2809f01c49fc800716a6013c58380a1200a2a82050c07f000e4fe44b49305009e0b1cb1391551232477cb3784b90dd204a4809404f800e4fe403f9305017e0284229807116a61314283852510261e4c1bc83b7069e013c092813101ca1464310809d2b6d04c6098842d2cdd0496027800727f201fc87d9305017e0284229807116a61314283852510261e4c1bc83b7069e058c027807116a6131403f85070142114c29288070fd64fe498280bf0e4a0d3c00394050d9205cc9078fb92cde486409284e915463aec16e92e082c70cec4d290ba826350143648fd4809f001c9fc807f260a02fc050845300e22d4c26285070a4a204c3c98379076e25a416391552d02013c0b1839b01a613840f98725069e477cb37842d1bd223ac4ab914f07160f52027c07f069e1c9400393f9260a02fc050845300e22d4c26285070a4a204c3c98379076e3dccb409155101620140b3804f0262034c1a785190c42239419995b682630d3c8ef966f0da210b47d88eb302620b7489a413195ca0b74963404fa7f201fc982807116a6059c06982c7217609c400380bf0142114c26285070a4a204c3c98379076e5a043929155069e24744ab80e501ce04c40d5809d00ca3f9c433804f191a472a0b3c00727f201fc98280bf0142114c26285070a4a204c3c98379076e058eb519680814301fc39293f921f64c14003896900e226d453c88871022201c3f580a10906135c0b18c8b133a059c24f9645048626b4a2e91e284871c94b2283df017e4e320b3c9b527d226da0b1c0a100fe01c487d93f9000e26d440888070fd64c1405f87251356058c4de89ac82c7120c87e938e814301fc03890fb27f2001c4438a790e4a4c141a78969130e07248aa82f301421384a9d80872a063dcc8b2934f03ce26b42d188ec814301fc87d807127f207240038a79136a20441799155100e1fac4439305017e25a44d5952313ca1a4c36789ad269e027e098893280ff047c9fc8007124a2c2c02c871f00fe2afc40387eb013e2bf4b2283df137a55cc579409fa7f2047c0038b0b00e201fc55f88090b6a249402c8b0f1252141c8c78aa7058e455436c809f01421ccc57340a1ab5a481c9fe409fa7f2001c08f8b0b00e22c3c03f892500b22afc40485b5231e2a9c163845301ae1c7c579809f2a76047441d869302c5027e5858521014101fe9fc811f000e2c2c4dc862d02ee193c3a28e4280e3047c9fc800700e201fcaf68929124a016438f8a67118e2a9c57e812505ca461440b8ae680ff01fc3c5807f00e2047c9fc8007124a2c2c04f86c10d664694553811d157e20243cd8b1d138101fe03880d727f2001c03f9091260a25a409b82f100e201fc98286e3221a189405f84e308a62afc409880d0f2620e40b38433086210b426084f301ca198404e902e82e7001c42e416780e201fc55f88130f26114c06b930512d204dc05f8d69234e039a09bc6e3221a3dc4163915505ee42ecb13916304e204dc9a78a71026206ac35c82d6826f0bdc271901329d2163c02b8a8480ff01c408f93f90a0e001c4928afd1616027c26284530e3e1494404879b00fe2a9c0928249241e0edc349951e80ff04dc03893f9023e001c492809f0d6a0b1c38f892902c601fc5794163a7f2001c49a9515076d04de08f93f9000e249404f82f722aa01c458584530a0e1314292880d1072201c3f5871f09c62b9c92e8af302c61afc09b41638d6a168c38384bd191904de38f84530cc61894b1d4071823e4fe4003807121221b72038d5ed023e4fe4003892500e1047e0b1811f02ce04dc06b81730e3e0e24845833b27a105ce0b3811f02c61d6402c91fb220a04d4428944c826f059c08f816327f2001c09b83892686220a09bc167023e058c3ac93f9000e01c448f8883010646cc09a88e1026e400c48d4167823e058c27093f90486059c08f81630eb24fe40038059123e245455f8173100e507486f86d11fe5059e08f816327f2059c27082438e3e59143ac800723f644144de83e707d258f4978864f0f9a0edc0fa8e991dee07ec6828f5325e612b20b3c11f02c61d649fc800700e2153c2aa8883122a192c7258a170e8a11b47e9411f823e035c0b193f90d563f9440390df02ce1c7c28c824322e20b0c30a908106760af2161c0d72c7a541a121c6ab023e3f9440390df101216d40b3880b100a1e6c262816307524fe42838007018624141218aef0daa463c54d83492d4a492c3b08aed09de1c5c38a8635242237ac349848f0de2158486842438a0e047c06186ab1fca201c86f880902ce14643cd816327f2001c16282432bbe0b0c54d42c58a0e047c06193f9000e5a9457642c3876e092609289be82cf13143ac93f9000e016448f870f0fee238416387392675047e0b1875927f2001c08f81930a9e003c01081910aaa220c48681771c9646cc8ac89070ca604e41618639058e0bdca03891b1bc6247a0b1c16702c6120c3ac93f9000e0f947d38059120220dc48f4163800e4fe40b181670492)) (q (ReplayFast.packedGroup 6 0x490c1f644ad826e111c22689f3226227c219bc2f5066d098e13183ed93fe0d2e87d813684c704dc44f889d0eb2098c0c1957f27e627ea131c3b713da1d6409b86df05d2060cadc893b13f5060e0bb826282f31414a0b413792fa060c4fb83ed13e2113c09b89ff069205e44f693f90a3e0eda0bcc13713fe0d240c189f707da27c4265817913f625f444f889d26265a9c1a58770826f25f40c189f707da27c4227817913f6227425690ad076e0d0c28f89ed026e4c1228fc2e9298d12b60bc89fb112612b21f6d3f902f227ec26f84ad0736147c44f889d098212241f695068a3f05e44fd86e313fe0d2436884bd030627dc256897d0d6227c4265955f2276201c3b890df0a3e1c3464646b182f227ec37189ff06921b9437086d1097212b444f889d0d62201c86f92a10ec241443b8862513f246d42e584610ced1ac60bc89fb030627dc256897d1fca1ac434e8453070221ac4fc434b93aa27e20bcc18313ee0d2c0bc869d1fca204c3ea95f70dd10d2e1a590c313fd0d2e0c189f706924be41db834b1c61060e36e8183182612b236ecc1f0e2227fcaf689fb0dba132434c856a8e2312b460e8c1f13f61b741a382ed23cd1ac694695712abe568434e877113e2559c4fd44ad8e2227fcafe89f713e625f406286b113f6308417684ac8e2327cc4be80c50c7229ac4fb84492b1a201c35895a113f51ac6610897d14d627dc06284ad152225f453589f7095e27fc3589304895f11241a380c309ce139482184af22f91ac6358870b94d627da358cc230d3a0b1c4be8503018627fc3719162895b25f422486bf2361128e4f9889d089211044be951313e105e638589f7094605e4360877128fa201c86f83b7058e227444f90d713fe0d3cb138725260a013c04a80a089471c2c4f689f70a2a1ac426b84cd12fa120c9f487710e3e3e9c4de84ad07be27cc224826d100e202c3f5880523a21a4c251847d220a050409f83f113e2296c62f80d92c911c2e00386e982f20eda0c1c183076d1b76b38869c8d7f1f2c3e987eb101e4eba34ed3f9076e001c4fa4635abc218d474b82011cad18d60fc82071de9187669f8d470dde352a28bc5170c3918be488862d806e2292308c915000e22da305c8e1000e22822ffc19125ad17b605883e9298916968b68f528437086c95b45898b123cec7a286591e8d16262c4865d0cb63d322c4c9cf1e79158626689648aab00dc0d9454f83fe3b4a29ecdc9040e3812293c20b1ea1146e14b8e448a0f1a643508a0c89df02542f785ed09fd13b68fc8473291a1a042e291fc8967080c7674495a6ea421c7244123856a048a247cdd11c82082464b448d89aa149a240c32b0c2111f628a87de88c73684446829104f635f2213ca11006e2b321f1c98d006e27721f0c4530b110f462a585bf0dca274a1d5c65d1e410e2e2df9554871345a438443778522370a199c07928510c468078025062209d421d433189920af2178c07502b50b9616b8119059d0b6e26f89c8858b0c6444542c3896e056a15ec6d50d32529c90f424989f646f4121c5990981072636c899283571414add4197886e10e41d0908882e731ac62d848d1819059e1ff96b0827b453c93f41319a061cbc6834129865606ca091c2b32211048620892d90825047e269838108c5038eace860b0e9d01c665b876c80b30b1c16b88530465013e16396a0806f00dc02c804f0e4a26f2027c00727f2047c027803700b224a4492860280b3038c01b804f00e24fe428380070242035c02c89690d864c1405f8123089214a440387eb025204f43758130827b00dc02c8725090643f2098d38f15324fa457241298a0e048409184490a52201c3f593f901ae016498280bf006e013c392800712d2120c03885150dd613fcb338ae282474fe402c8037009e1b0c00380e300e22bbc54d93e915e1016609080d7006e013c038811f27f2001c4928b0f00b22bcc408871f2c8a201c1ef87eb27d61bac57341218212038c01b804f00e2047c9fc800702421b0c87d89b7136a4fa44ce4121924a1f02071c037009e1b0402c8125006e1b0402c9305058e589c04a915512d20424050c4d70a56540c9ad4037809e00dc05080e30e3225041a790fb2cde1da419d82e10621038e0508071023e4fe40038b0f15fa401455340a1806e013c098800727f2047c027803702520b1c57e80a121022bca050c0c5000e4fe408f8071009e028436c927108fa001c9fc811f124e248c408880b100a20242da88070fd6133441d86f50de2544408e812302421584a9d8ae71002169409e82db01c504a600393f9023e013c01b8129026325a44b84129925224944dc91552ce50286587891b12e100de0278059024a016409893f9000e01c40949405006e4c1405f8725069e028454e93e915f50286408880b100a20242da88070fd6133402c93f9000e20ec8c78173023a2a942249219258e0b9ca8280a1153104c6094807127f2001c57c8b0d26222a8a094c059009e04949fc805921f64c14163962729d2015c09889a3006e02fc094804e82630164098803721f64fe4003844915121aac5788dcb02c70474a9d413180b20b1cb13803721f64c1403893f9000e2bbc22489a3017e013ca74805702531efc0cb4037a7f2016487d9305017e013c038851b000e26d44408885130e07244db84cd102211f416386990902) (q (ReplayFast.packedGroup 6 0x4484d412f802204ba399c011108d1c86008914e8e37004439047198022403a38bc01120211c560088ff08ab700442ad402580220092388c01108e61454241945e86433774a9381fd06411c2e628865b18a51ba65148a47149e294c51a85032cc11b7600c8a488da3151c75f46b18d623a3c0fc8eec8d63081c1008e508d3b03fc0ad468780221df200cc27900310ca6194831b143d1a168168194828f534c56f8aeb08862bfa060c6850d0e051c9fc833f045a0b1c06046858d0a120c0a393f9067e08b49f88303208a2242343c14727f20cfc11695928d0b051c9fc833f045a0b1cac993f10af255020a3d3f9067e08b411386870d0a051c0f546858d0a1a1c9fc833f045a0b1c34e86b102760e22358c2c70d924b747ad46ab8a96328234ed3f9067e08b41138685058e1a1c38486c91eb6046409c803d03d51a16008869d09aa1a1c16380170e061c6c09d87090d0a446234ed3f9067e08b4163869d266a1a9e6508f5a8d3b4fe419f822d044e1a749fc833f0c1a187c28a82c7002e1a9c1fb847c8d4f00442a5912e8d3b1a2c13e468daa4636a44d846878d0e1a3434593f9067e08b4113827d9cce3c6413e8f088d1b1a1c2a593f9067e08b411382c71eb61a34ace9453220a5a648fb4687a7f20cfc11682c719423d6c00893f9067e0b1c00b8339259d1a1616388250e6a554231fce8d052e3f52316ce671e320a5c7aa451b9c42146c6e8461789c61c1a305c7ef20d918067ad8ca12b25174e74d81fb1a0d170e67f8e9103f63bc22aec3b30aba4c322b3c56703f21fe22b3ce8503fe32a22a6c54d1d0a32a41058e968a9b15343008fa88a9b081c2a645579ba207e46fb454d840a340a256c4ad1d7a09fc6c344ad98fe080c13f8cc4894f331c782827f18fe362a1b8cb9f09fd0dbe0138e36869b4fe41a64017a7f2005c1a6c62d06dd005e0c98191127a005c1b880072ab2230a036c505099a0d32010d59b094d005e2b389690a9a170c1b8800706de0084007801d002e230c38f84ad05d20d141ab87d3101e3f942ab806c8b870dc4003836f1176001c0c881930b8624f446145c385de06440c9871f280e0c5c18c83412991155e1b8818d03261acc8d288d50aad15369fc860b0a9a0c7c0038191032622dc49e8c0f118515362a68567800e22fa2abc18d0326154e6e88e17051639122a6c969000e06440c988b706e2230ca0383190c6d15168c595328a3f001c45d44ad86320c6c30b8136894b58f409b44939c263832231c463139912169fc86a686df4fe41b7437383220634a1c92f5026d08ce1198e49026d0dc69fc860a86df29ac35341f583ea0a8c6038ac685c700442ef8597237a156c343875085a314fc9a342a3806e282a0facaa1000e282a0bcc4f7263104260088191257d008e5048007003f4fe454f4019864e06ca008c011094a05e46ec801194d64fe4011810900220dc488882e327f20a8c28f800711822514462401185c64fe428f93f90a8a0a8c00c85f302f20b8c00f85570d8a04241b880070022405c45c8023021212b422993fd1faa115c455402382f222f4003891c803f0a8c2818505128500660fa801105c64fe41518179000e1aac49086991239004615181790022008c00f8019118222f434c806c83eb05e415185570a8a1b147aa817927f20a8c2ab85450d8a3f7c0fa848503ee0dbc7e3856705c60dcc77c82d1044a087c6838e9b011a1dca242c10906de1174a3d42d19df207dc1b78fc71fbe12b4242822103a2073c6838fdb18d60b44ac5448586de3f1c0bc854d0a8a065474d809d1c660dfc1d4844f251a174c4098fdb0f2650421b9c1790546155c2a286c51fbe07d40fb836f1f8e0b8c084854d041e08341088fad1d36341c20a954d087e115c28085d31fb638cc1bf893f07624a34635880903b216d47c484930d0a04740af8429114507d60bc82a327f2155c2a286c50aa6007c09b833f1f5a08040fa8ef885c74fe417142a3a7f20a8c48582e285470a8c0088023003e006401b88c500da05e401b88bd114e3f9440987d505da0d141ae42a3997e0a8c53580230032004400f806d116a3f9440987d5114e05e4afb88bc854732fc084801106e2146424290b306e6116480c862114de14cc08280ed054505e60bc810906e2405a28fc037114d12b643e8007110d128e1038e66890b00dc17143ed9d8208de11b813686e704241b783732c950ede1919582850f3ca476782011ea108e611c8e19050e387a11cc27b050238b20bccf710212154c1b8854d27f205e432584c305c600dc11c417986e2138c24284c10da24fe495c82e3006e05e211cc931118a21f4b5288b882f342c446c88c510fa22ac4608349089e132c0bc41958472065409b4395899a2b04a3e434bab923742131c4c50a06475440987d520364d241ae41839aca1cbc6b04137826e001c610413783060d04b21813683074fe4385834b13f6098c0c18771072a27fc1db89f307da1314251869c87db1c3c9ee9474876f0e544ff8263069627ec0c18771076e4c4c09b84cb1e2e27c21dbc4ad026d0e561db8263069627ec09b872507da27cc1ca84ad93f2113491789f087db1c940c18771113e2274220844713e227e426f85cb248247a485e863f0c76170c17390f70d3a4d2c8754183913a12b44fc90f30e56060a1a5c3ed0696060e0c1813687db) (ReplayFast.packedGroup 6 0x156a0bec2730a2a0a8c28c817d063603b407b948d07da1eb443c9456863709cc28a84730636102c3d6826110c50c6e23982a3082a03bc33e887912b50afe0038037160505f619f817d22490a8e1398515114625443d64273818e032c239818d057e09cc012804d0d0d09ce0c682bf04c211cc139867b0b7615dc151861107ce156c27e81d7018e032c00681af11fa05b41cc42a38196031c15f81a1034e0634012848909de09840d082c707da03b44ad42738dd20afc13080cf018e032c239818d0bd213b416381a10352069c43c802507da0a8c46a86f50ca6156c390871b259609cc18d86908deb16eca2444ed88e60afc1308efd057e11cc2f484ed034a0984067818d0ca61a043f281d702da23f21ccc311042a0e62276c26109d91ba615f8c888c2311cc44a8893082117a606380cb0bd2179c09742bf818e0aa630c88ef0c2a098423982bf25c6220401f82a8857f031c065818d034e009415f80ed06b304ac9f742bf818e0b1c30c88ef057d0c6e16588fb02350afe13092e68553044c0be833f25cd04be5fb818d004a1fe4026841282470634097812302350a8e15f82a9023505566cf8f09051a3d52071c62504a101b69fc806d143601fc3d5406d81c629e4003861100da095451f406d800e038c07a82a302aa29e41a3806d0a42392c51c86e8854705540718a79068e01b4308896080db038c07a82a3000e055418d8a4f000e01b452882ef099a1b54a4994c1212e1bd41ac8a3f0e3e265a18dc0e301ea0a8c003815506365564528431b81c603d43d78007063643ac51f91a5270a012c0718a790c2204b40bb8843802205ba18dc0e301ea0a8c18d84a481c71eac42880e30f5f0ba415140e382aa0d1c428800701c60bb452740e3858e214417387ab02aa001c3088843184628fc262931314a2211435a87af01c521463d58155000e0d1cb2e8a4f06ba210e00387cb0fa6437c40788431a1a29420fbc1f710a120ae0fb882a8d0b07dc34246d183ee416228bc1f70da113be0fb84ee826f145c09b45ff8bfe04da276c1f709d91a5e0fb8696892b07dc24a4311862204da233c467026d20464088136912b225409b416782ce04da3dfc7bf026d016602c813681c7038c09b490583ee52a2481c1f72331175e0fb85d68a1707dc285482983ee20a2480c1f724d506260c4813688df11bc09b443b887604da47ec975026d025e04b813690cf219c09b42b9857204da3fdc7fb026d1da63b4813682cb07dc0b248ef83ee40e2476d681026d23ae984813691cb07dc97748e183ee5a2246dc1f7258123660fb956491ab07dc47e48c783ee5832462d4c3026d230e0fb9694918307dc88048bd83ee48ea45dd079026d22e60fb94aa916f07dc9ff410183ee040245acde7026d22ae6eb8136914f07dc95348a39b4a04da450c1f72cf5226e0fb889a913f07dc4a0411583ee045244bc1f7112d22760fb8c90912707dc8fc488d83ee47f2445d5dd026d221e0fb95b48bdf07dc2f7488583ee4b6a441d479026d22060fb942490ff07dca20487d83ee477243cc1f724a121de0fb902c90d707dc537486983ee4bc2430c1f7211521760fb90708b3f07dc2cf485383ee40f2306c60d026d08b61168136845f08bc09b4223844604da0d1c1a3026d06be0fb81ae844f089c09b421f843e04da115c22b026d0cee19d8136842f085c09b4221844204da112c225026d08a61148136843b087409b40bb817604da10cc219026d085610a8136841b083409b4213842604da108c211026d07ce0f98136841f083c09b40b3816604da0d0c1a1026d181e303813684b7096c09b425984b204da30cc619026d08ee11d8136846b08d409b461f8c3e04da0d2c1a5026d184e3098136835b06b409b4231846204da311c1f70c450cfe0fb833e84af095c09b40af815e04da0f8c1f1026d1eae53588468c43188409b41818032129207ac0f510a629e4495884681eb060407a40b9817204da0c0d197108d03d64298847119a29e43e480f502ab2c2c0038a5281eb06043d585352392563c1a080f502aa42ba3d5c4d10f55214e603884690a349ac3f793590a2a3f8a427c037108f4fe452f484589c6001c45b816f02e20d04257835d146a0b9c174966914da034c0ab82a3007a04ac01247af800e05ec523835102ee29e442188130faa201c86f84e3116e1c7c3d782a30d824554a818a3f0a060d0c36f80c30ec228d431288032c751ebe18d87ae9087001c7f2955f147e559c514483b8fee1c1a41bcbaf176a07e45cd482b81fe466240bcf4504023b1a29ec53d1bf920562f5855a802300448eb448d802212322ffc0110bfd0c46008831084930044124481180225762401c011269d04f6008813c81430044050475b80221d6a071c01101c509560088254900300444ab433780220cda0b4c01102d1176600885d8830b00440c2443b802210ea03dc01100f50d5600883548847004421146d380221b4a35ec0110d791ee600887b88ff700449674465802211923c8c0110f211476008851c8f2b00443ca47f9802246aa3fbc01122311fa600894fc8fcb00449fb47cd8022210a3e2c01112bd1f0600892828f370044aa7478b802244ba3bec0112151180e00886028ef700449324773802242723b8c01125311db600887e88eaf00448ce474f802229c239ec01123791ce600890f68e6b)))) (q (q (ReplayFast.packedGroup 6 0xb1c449850b114200fc00482f886c321a416388930a16228401f800905f20d82285c747058e218c28588912aa10be63a382c70a2a100c364833f0b9a483417c4361858e1d1c434833f1142226c34485811126178c005802311de0c5c1b087d8902b163c40a4863858e1d1ca1888bc90a326c401b8980908b4fe401193e9006e28723f2c8b121dd183e38c85ff062d16de4e88e2087a3138c17d826907a1092627182fb058e005c30785b704910f461e881b88f5f0bec30b47ab804629ac525955914991dee0a585248eb71c84886471b828a079237acf5b00451ba69f880228d87036c5f3416981ba05a212ec25d1a69089e30c82268c93008c3a384268bd33a446e082a11fb508b672b8d8d05423be2113c649045a089c01180b50bd20b1c36187470af20bec81d46c38046089c11686490d23399c6cf82a11ea919262f48141044e382a313c2fd02e117c601182c70be2568a145ce671eaa0a2c78446119d323da41458fe08be32e8c1458bde8bd3008c19d80c08bcf37441bf8e348bc71a2cacd40b5816a367a249c1410aa5109e2498e6f084e3daa292cd7b1ba1148e7468dbd05123d92275ce8d1faa0a846de44278542369a1e1c4fb2a8e0c5a1aac35113c626ca1a8c35115d6112c4d8435188a6111c4d642e3828e001c2f442db970e2e0c1448b8c849309a40dc4237825a0092052c0071455008e1638a6b014a008a0cdc53f07a102969fc80a5058e06020cbc8930831060601b8a00814b065c00382c714d628340cd8a0f0a0a06040528a03046e109c18c91050d26431a11bc007058e02945018197141a06042418017069e1b8c3b582db0eb50296163823703ea065c0038a0d0336283c0c085050a46201c3f580a514221c941a786e30ed618942418515137a13fca458a04814b0b1c11b81f5000e066c5078505014a148a11bc007058e066c5358197141a0d44af6842703020cfc00b86190c060d541638007140a066c507870f0a0a280c265844125c9066e0cb82c7000e28345498180832f065c1638007119e283a0cbc2c714d60c640cb82a7084d065e16382ed000e0c640cb93c9140d065e163834f05da133400383190d8607d42a2964312fd060601b82c714d6065c262818127f20cec5008a0f2bda22b42134181806e065c0cd8181098a0b1c5358a01141e42b48e384268337140c26282c714d60c641a8833f212251842134197806e0b1c5034181858e0cd450041738cce254a0b4cd3501b2333a097c57d0c4503e60bb815a818f221cb13409b9e5a3a8411e8ec880ff3d3c7a0865d1e91003606380f900fe0b14006816908ba033c1f29017262e442c1d081970c96026c2ef85e7025e14540b787ad082a02e4081828682d30034063864e801b4fe49c980c700da03e4003807f160a05a4162800d1f560cac19681a1153d05a631286272a322baa07cc0c700da03e431295190ffd048e2be86d081f3031c0bb816f019e52c2078cfe5014b17c4403400d818e01b49c993f9001a0afc5258a59014a1454521817702de02fc067884d11bd02969c9800d018e4fe415f8a5900da063431480a5017202c405b80f101f2193c738845d07ca405c98b910b237605a444684b7024503e67a9889d020605ba078c57d0da2188c5ee85e2814b4e4c00680c727f20afc52c806d0c5206340528d0501e20cfc7d5820b03fe3f748278ef681e329643148d051ea6035c111820d00063f744d38ef6814b193c7389053202e52241d086d10ff500369c980a501f205cc10f88c5001a001c063806d0c9e1ffc7a940a5801a001c06380f901ae03c444981810e3e0b8c4cd819b1d9e33645e08f39040600cc0468fa71ea202941f3887f117a1e1c6cf89c31ea9066e449806d01ae073c0e8864f0ffe341477b8fc51fb231a4046895c830303c407c88e50092011497381cd19d903c607c8519058e03c20b9c6210172095c11b400da7f2003450c817303022a7a0b9c00d27f2286416280f90a3203c638f8248801b031c03680f927f200dc510819b01e2139c275870d094a266c4498a15088e0b8c1e1887f1102003401f85251b360c6c308884d02e60ea4236891319f114963a3938b280d0f0e0368037133628542238a210a3210543a6846d0d26284c308916715262872171c8e125c64602078c19b0a324fe4063818d094a224c171888d25c614fc2a085772376192407842e3806e0c241e1893b1439066e07c851903360b1c38682498ea20ad4a03419ba7f200dc3488a1d01f21464063818d03520f0c22e80cf2a2e0f9480b9317096e12fc171819b04910b8e80b84b707ca442c22e9317058e063405882e30ff2048e09187ac87871334510806d1166285492b844710e221cc3f6880f251a149447b84e50ef60f0c50942e38a32063422e80cf2a2e0f9480b931723760b8c25b8249849204ba348c18d12c11a1e17a87710e0503e62528519018e17bc38f8fa71336193c07c87510ea62f5c43492d900da2f745c28b7b02be1ffa07cc5ef058e0bfc449817502e203e409046118636286450a8a131166467c94645e98bd228cc2218a268bd311342238a2289e319949b9826c89db3b347a7820319ad0e6675e8f0504063312078c06d25e6162407884f0863723dc03f8af485531d1400387fe854715241f3876c82fb1fdc4b9409b8162026a063d63f018e0aa40be42738b42) (ReplayFast.packedGroup 6 0x13ec25d84b503a60b040ea83db2b220ffc8bd455f8abe07345e0455f8abe551c159953a8b0f12ec25a846d289d157e03b8483097612d437b855f29a206ec4ac8bca8abf01dc37b888d112609e41d48bbf17662ec45de8683081a21ac5d792c50b0e17045dd86ef0abe16c482586a2911b13ec4ae888d17791bde5e6807712b6224c45e86f7039e06ec924894504162f5a4a2c95716ed22f603b85f3009a063424484b5117a25145ba84010122009419981c11749256e27d895b1781257627d895b841a0c524accba91785255e16c8b7292a32dd44a2cbb504162ef2492c2b5058e0c52446c21906290f4e0e9870880ef12ec25a807707a6249444685771fd924961e9807709f212ec27984b50832220401f83d903a22f021e9c07709f212ec27984b507a610647f682c703a221ac5d785c125890f4e163807707a611b4203892503a22a0445e492587a6101c02282c700ee063424484bb096a0f640e788bd012250cc012486b96ea07fc5da407789f213cc03b841904462f0203bc18d091212ec25a881100ee0f6443581d5201121ae10b822b09f6120c24493c526a90f4e25d84b507aa075c1e942db83a21c22013c027008a2a044358baf16fa2e2c0dd823f1711009e5c3892500461fbc19f82db17060c041508027172a1d1c5c8492592a225144928b8e92a324bc54080271721251696c8bae9287295c01b8b6692832e8c27f493f926a196c79282051cc924d678f82051cbd24ce41882e50232371c0c0428385aa0a0c0c049298a9214fc4944931826a37322bcc57914c641b2418c2d710620602497cb91170e081c5c7492d9a5a34a432d8d26805f0ec4ac5802f192524ae2449044832f17bc489819692531354367489b8976122444d4927896e018a2d6c5ad124e08041038e4e924f3b9c0fc8e88924733d40ff8ee68faf1f5c491492583f22e1a2b3c5671da5248e6388c6d03f231d2490c5ef23991ac635889a8923b144c791926e92330804681491781c6280248ac0d70179244e477800b2b0d149e794852719b1155e2ab8e2e8f471224401418181c64fe40c088c9153d060607193f903011ab61a2835d0f961f4c86f880f25d643521dbce2f1c82081c6e840e381c607d41db802321b90ede1db893b000e283450786ad14121e8c503850707291e8e1db801704a90ede003897f076e1e8a486cea728f91e8e00387a314220d0c07181f504b20d3c79847a3800e1ab4504834301c607d400b80230dbe12bc502869f141e44ec2628603140d1ab607188c903e90ede00380e303ea008c4648a09076e437450743b7800e0d0c07181f506460edc2828a6514221334abe8a0c81c7001c071897f0d5a4e4c50446ad800e038c4bf86ad21f62842356c00701c625fc0bb801720a221c443987ed101e392c502844702de4a3405f8a070a86544c50140e3800e1ab4504845301c62844b5296a720a212bc28084cb10e22814501878f10724932071c00706861ab45048977141a42440038a0908a60d0c0118a0f2ae20d3cb139305100e3ff40f680bf0f62038a15dd305221a07b415d46ad800e05ec26e86ad21862842356c00720a221c43f690cb140a49743d1449f87024414831849f0d5a0f9c2ad490b888254049c84909823600923cdc8fd0f350a8e2a082a2907707ec4ed46cf91fa20ea233c25908cd1b0e22589e88653037436140c18182008a193c3270651150e22186ce801f150c00748c783a6231a40ac897044d01760c7805c8c0f064440a41898c0e062204fc2f3013d241eae5823491fb278400b481d83261a2c2ad42df800e0b7a3e6c0170f991ffe335881c88774cec21d47b98ffe01b2007c00f0f71236e1a3904284634b9c11848cfaab2263a11dd37504750fbe38c83ef0ab513de27b831484bb47241a0825c918b2b6c0038a22917b2ebc5da8201177922ce003832d064e2a92052c0a515c504a613c8128915b28b40038ae4914728c42228a249137018c01248859fc6236a3ecc9cb002d1bb65cd8bb5040e2ef22f1cb99175e2f440fe8b9c8a17315c635872f18cd12b6509832b15c9129e02b810886c305a462f86c317f909768f3892f215d05a60b4825c85f30254442405d811e0174012400990d2160416388a1007e12b44439591094e228caad86890a160be40048c0a85f321a416384ad110e228c6b6955b0aa20be417388a1001623840118361117a226a1b0c7d90b9a195428586ed095a0b1c449886906c236e453f8dbe8a170be43ec8869058e224c2568887114635b4011827f0bc61bb47828f010a1619542e68a7f1e05178e2f188a38fb20b1c44988691121178e25382c70b02221cac884ad114200fc6b6955b18961a24004c00909fd129e44387d90dda0be4450803f058e224c01188690b0213d42f184a70a161734451827f187a09fc32a8f0314fe3c02451c8a1007e1f6443482c71126129c28585cd0caa1bb46cc8c0914fe365a253c88709ea160443482c71126178c25682f905ce238401185ef094d1f6616388a10fb21bf4364489b822e129a3ecc2f9004629ac44d833505d22252256c7d90959226e17c82eb004512b62f982f9058e2384011886910a612b244aca1d006e2c023ecc30105f20b9c3ec802285f30be419f888786c23d4416388e119b2080c76787410e92218e5e088d886cf2eec27f42f99e320d9c705400990d2)) (q (ReplayFast.packedGroup 6 0xe2c17d82c7002e030419d80f908ce1fda07cc2c7002e147470740c187161b6c25e80c10b9a0bec19f88870492078a060c2c7002e096413e833e80bf017c15180f90182097c19f825881830a8c07c805f07160bec27182c7002e0c6406090b50e1222c425e86e327f20cfc12b821f044a15541e881e703724dbc00a82690d6e212c24d87330c66402c4be43d180460c9e09f85b681834fe415180f9058e005c1c585c70e32017c349811d06320cfc12b820f0dea01b41628555116213b418b8453241e0d040608a4321922912060c05f05f60a8c07c833f14d6089412b85d126d2030424d95288547017c17d8023058e567438186e103a21a9a07cc05f0e920bec35984e30e820c9c3a3838b058e005c39a83e70832012c91884fe80bf03e402f86e1058e0e2c17d801705461c0c2e387c4854712f4163801704fb0a8c39a40f980be1b841638ca1097a0e2c17d801701f204fc13e86fb2826556c2c0849b07de0b2213ec2fb00461c0c0eb8f5a81f3017c37082c719421b8c1c582fb09c6008ca6f827d0e06235c2e38f5b04564fe4163801701f2183c162816d28d109f617d805f29be1b8416380170df61dd40f5848d2ab5017e1c582fb09c60b1c36d90a10e0a4e9c9b485c70b2a564406083d104fa4fe48ef80f909820b14a34805f08291a1e047816e87a30f4413ec13f09c60bec38287e507a609f401143d185f64e9c2e382c7002e0e2c2ca84e30e0a1a1c2ad86a911ae08ac1e881e08d0f0bec16380170b2a138c38285511c1e235c115848d03c1165627182fb0e0a0e2c16380170e6a16543f782a28b2b138c17d87050e8e1d2485093690db629ac2ca80812a51165616390a109c60bec3829369270a5a6419d88870b29066630481990d6a1a1a40bc20b17cd1d9e76282011e3d12c61d588170402197476243ab87563c7a1aacec503fe333a16ac2d5002d0ace15994cc86a31f743d6427f8012008c13f8301111d0b2609984d705e100fe01f888084e712ec2438272851b0d541a888468407008c177831921860d7c3e7880509620d3c3928f730db2464c133893d041e085482341bd9346079204dc2c711260a3444782fd03a606f404d82c904063b0c74e8ec718660154017463785822212276c02314d60c6450c863714990e664ba8a1c851b008c2768399051a25c22dcc64f1fa5127e269849f070216e4aae46f5858e0cec3b3462d8206251a04ccfe309fe026419043c5867608da1bfcc8d1ad108de9fc86f5004608dc7ad82fd06020b1c18c855512f23b4c7bc837f038e08f4754437f8c5a008a11bc6f5078a0b1c841837f0d9104ce099823686ff008c24593f9058e0c644458e7906fe3dea445c55512f11bd616386f50ecf44f48ef46f5878a1c9437a842b858e046417e93a50ecd0f1601195930ae6089c16386e920761d2444543a785d2214202fc05f078a10ac1d342c5858a001c4674975804629ac47b8975144125f6162806d14d60b8c23d87b9014e317a4bcc2e905d628724bad4bf143122ce2e887ac84ff09fc6c8488f8012008c4ba8cc68d3b29040038af8839328740e48a12864f0b1c9ac82251202040c34e41f5830207d214cc381111d0a064598327122d09fe140829904fe3c1a140cd9d0502363a4bac4ed053225c663f8d8691af4fe419f48d389fe25041508b8491470c641638555058a29ac45188d321d6293446b8a3292db0cfc4b8896d296e1e724b9c89f0f3925b619f82c70e9225b4982893d069e56dcade938a92e325ac004890712db230c837893c92d70cfc4b2c71f23010b16162899092bf3d447a986591e850df6364848b1c6a0df46e893b513dd0df66e88e35184a0df471f495dab26008a1c5c4e305f60e2a475c8eb0c42298235bc6bb002e1aa435b817d074a156a035c02d00d64e824adc18d032208ca2e9c5d31df124d649a8cce90a329ac4284479807e11e2231c463059a06024a2c8e7064625124accc6b1f8e00bc7ed48d391a621423b2c7210ec9153e2a7894c92af3e141058cde885310a4364433d931e0cf44c8494591ce0cb450e491f840a2dea167c2cf030123a636a92d491a7327c227952c919f0b144dc48bf9d323bdc0fd8d04917b234c19f489d810e52f2446c94b10d60804778486ba9f21cae7ef86ef1fad118e2318da085b7073416d46f783ba23a21e9c1d707a51a8e5ba8bb5040a2e6a341c8bf000e247a1abc05700490cf600383452ab24c4c92180e3098a26346118986858b0b1401b833d27f2260219ec0070046233c011800705d20d1436f871f06321d6431b835700da1f2c86f876106d6189419e8984858b29ac3ac82c5131116c603a80248583073c2d88045039a49f44dd82b3058116c603b84830f5a4b3411181cd0b622f3443f81bb05664b245d545b1839a073c93e455f82061e72165c8e104410b061108045031a13ec24484bb0fde0c540dd8091004a073c44e806280ef0b0439580770906160c24384bb096a4fe45e094d103a2073c2c383db08d611a4165879d03421b3400992af17b50b2e1638893043d0b0603b82c1058e224c10f8bc08583120c03b8583090e157c2d8938305821a0c36686c505965902160c07709064e0c160886924f91a0e27d88ea8b6316c425d84b52c0d16c62af82c1090601dc2c18487097a12d42d887090d8916c603b83ff09f645ea160c0770b06) (q (ReplayFast.packedGroup 6 0x2649fc833f00120c843a3823d0c2a182430d82350a321c7c07f82c7002e008c535968f0c920bf4469813d07ca0fcc1fb806d09d60b8c0ed83d68133026c04c40bd8216251a04dc02712f6003204cc02727f20cfc1638017042a221c30d860910fe026417e813d001902660aa8022804f4fe40138009058e0c6402f80990aaa026c19f871f029e072405e83988393017c1638319013215544bc8022829f0b1c18c80990aaa017c011897903920264162809b029e0cfc16383190aaa017c0138009004650249e487d30d3a203c414955f064228ac3a3910483930264162809b029e0cfc16383190aaa008c17784cd28124f242a287d300da203caaf81c9148a218451741c9829e0c64153414f81360cfc38f8a6b058e0c6404c855500be009c00480230dba286452682ef28121b543e7880500de28f405ec82909ae5914190874707ee35c204dc33b058e0c6404c855500be008c4bc809b058e0c6453580990aaa017c05e82c7063202642aa805f029e09941538a1e829f0c641568844817b28744a187bd11cd026e53587ab143102660138009058e005c04c809b260a24f48ef966f274a005400d8ff5034a1c8204dc2c70e4a002419f893d23be59bc44f8853085621f43ce809b03aa09fa04cc027046a02644b9833e8133009c11a8a6b058e1c9402f80ff00120c64113809906764c141a7893d23be59bc1e1842b09724e940ac881905ce0964216843103b60fbc27f8501017a07241af87d3101e053c8ea957b1649053e02f802314d62924525869b040502f6535805f000e00dc44a868d108e50dc56f409994d6017c011831910a20f8c1d380070db2262484b93e90ac2261c4c786932b29009e01393f9017a026402f8023029e189c1a5414f9ba203fc61280091bee0b1c0a782270676390484185db0ad219541be414f80120bfc4a34027a7f202f404c8027044a382a013d3f9017a026419f80270e3e46041fd8fa6817b0b1c11588e125c625aa04cc099044a017c07f814f028202f20a7c099029e017c16381f7090614546e6840107f20cec1c684fe83ef0b1c19d86c8829f0264112805f0046053c0a08690829f03fc05ec3c503d502669fc8023058e0cfc38f851903ee0264213874d04ce0fecad1874a81330b1c9fc833f0e3e07dc28c88c300be03fc00480170046083c165821b05ce053c4b681db27160a2418b8099117a32341a080bd14ea148c99088a28437008c163883481ff0a5409f821b046e008c28d822d052a04fc343822d052a04fc163801700be03fc3f7816f00ae04cc364874106fd03fe1168295027e03fc10d803b046e008c16380af0f9a0c0608c85b6852b0a5407f8237045a089478c4295843608b407f82251cce08b407f822500460a546cf40ff843608b49fc8023058e0c0c18082cb01fe0cfc415871f0126512c28c81f712820a545c24301845a0c0407f80fd1c150c0611693f905fe086c9fc82370602008a181c21b045a4fe411b800900463b4c73c81fd1f0a3c6407f82ff06032054ac942ff858e0cfc3a181f6845b08b417f81cf19b10bfe116823719be008c6548295190204fc64b42cb80122f2214bc03b011e0d5a11bc14b03b2382a11ac0092bae08da116c009013a08b4113821b046a076410d8023052e0c9c9f84297845a0cec165829700be1a2c09f82c72b3e1b22165c297045a086c16382cb007a046442581390916179a165d38900450a5e10d8023052e05143bd42978436008cac9813f0a3508f600485d2845b086c004809d0642575c01181d927f22054116959303f604fc6e84237844e08d2116c0091cae008c77c822d052e0514769421b839e002476781cf037e3a9411f8d3d047a3cc40b68e0a842b00247a884b319b1083e1638747104a15e20cbc847006e286a05ac61100450026004833b016a0bfc0cb814102e102d60048301042a083c05a8022832f0b1c00493f909da017c4ca8215041e08dca09400980124fe444b84ec8013165418282c70bde002445085810016045c2a8805f0d8e1b2c3a48f230d2d0026004805f0e9217bc1828301058e591498a811726b20266144809880130cfc19a800906d20d9418080230b6e002416382cb032e228428a800b060500262ca93f9112e1654004885f27f213b42e382c700be4c5410d45c791ae120c3a485d68b2b4fe4276c4ed042a0cfc16384ed042a0c14489918089db0c0401180c18182109a24dc5eb0279124e2cc87328513008c5e28ba305122e1220ccf1f22923c921f7c4b923c10f4e6aa816d1c710f4642880070f3d0c0e707811685471794311427d87fe143a0e4ca190392286a13bc8ff0ab509a67c4829f1b59097e4ae8830849329ec491820b040232ea0dcc1d12d0503062498f5a80bf138c01182fb00be0304381815903ae564a060c05f07160bec27182c7002e008c535831901824fe40dc82490102021c12f822704d257b42aa806d058a09dc374830306020bf40ba8907174259449c3868d08a61eaa13bc2c7002e075c1e985810dc214741c44269a7f206e412480810676097e163833f118e1d1c3a0885f1782512c481424980be3a8a0dcc05f1d46017c9fc80c105f6138c163831900ca020437b81cf097a1b84371806d058a1ba4181827705fa15540ba881909da02fc22980e70f1e20348b885010a5103e617d96130d4903069fc86db0dc2) (ReplayFast.packedGroup 6 0x218a24dd66f069e126c19f48a1a0260652446c319094521ae38f92d910c11bbe38f886089470b2c2518f50886306441a5442b909621ac21584310dde223244bc1b50a46195c348441983fe3b2a0b2c4ff0e7e0592004c00908311dde00487768963002425843ab80120eaa0ccc00903311d9e00487668faf00243eb488d80122232435c00910d5223e004895a9117002449944638012118a351c0090d451bb600486ec910f002449f488580123b6a2b3c0090acd0926004824890fb00244754865801224ba2f1c0090bc5142e004850a8edf00243b746b180121ac22d6c0090b590be600482f889ef002427b4861801245ea42fc00911c9214e00488648d0b0024342470b80121c2a11cc00904710dce0048372826f002409b461d8012187224ac00909290c46004831082cf00240b3484b8012252a2fec0090bf91ff600487fc8877002421d484580124b9a41bc009280d20d60048d92906300249e648258012507a40bc0091175205600493e687db00241f647ef801242ea3f2c0091af11f360048fa48f8b0024ae3423b801208ea3dec00921b91eae00494188f3f0024840477b801253d23aac00926751d4e00493d08ea3002474a474d801239823a5c00919451d2600492bc846300241184747801240823a1c00920451d060048cac8e7b0024723473580123aba399c0090ea11c5e0048f8a8e2b002467047058012338a37dc0091a851bde0048f948deb002476a46e980123c7236ec0091c451b2e0048eaa8d8f00243aa46bd80121d4a359c0091a891abe0048f9a8d4f002479246a58012315234fc0091f411a5e0048ce88d2300247d5468b80123522343c0091c5519e60048b9c8c9300247264635801239ea0cac009032908ce00482328c6700246c4462d801236d2313c00917ad0c4e00483128c2300247cb460f80123c82305c0091e4d17c60048f1e8bcf002475645db801233922e9c009191d171e0048c2e8b6f002460d45b180123dba2cdc0091a8d16560048d168af3002463a431580120c522b4c0091bd915860048e9e8abf002465c455780123b7a2aac0091db915360048bfe8a8b0024687453d801234c229dc00919d5149e0048f9c8a4700247d1451f80123eb228dc0091a9913b60048f8c89d7002471744b3988a0804619448b902e311223ec00912a110c61008ef888570024a7c409b8012026c73a43d19dd607fc67c43c58cd614ea1e1cd390402348a1b1c0090a321cf41b186af0ea10d8e004873d0e2a45ea1afc6ef1df10d5e00483570aae12921abc009094a4ccc004835f0e3e12941ab883720d90d5e00483570e3e0d8c18943b78012155a1d3c8950b560e6656f803714250dfe003803715d50d5e0048357094a1c7c999823d20d90d5e004837f04660654252855f00120d5a1bfc009094a185431a437d87ca53921b4c0091c490d960048231080e08ca1afc0090c6a12921abccdd094908f611e8bae80270024009434b80124cca19fc0092c4d0b560c982d4867b002486d433b806e483c47b4335922e038c01b8a9e864f002434f43218a3e246a18cc0092d750c5e00496bb0c310c3e77881ff19fd0c16160857d0bae0a8a181cf431e720ebc62442ff9e863ce41d68f4a85fb002462b42cb80123ca2163c0091d610b160048e84837b00241628125058e256c11981bd260a18ec075834f0b8a04f20dec009058a0b1c119812505964c14075c0eb03790b2e00482c704660b14165895b0b8a07cc3ad4289801207cc14490ba859f45542d842cb801208cc2cf966e858f0b1416385af2cdd0b1e004863504b10b16004823b0a9a0962156c33d13110aa63379628854f001c513429587524da2145c3af2b6256a2144c573103906d60048fa8818f002406340f5800e2644464852101ea05ec1e8828910e21fb44b181b48513001c4cf95f9131e42ac4c641b589ba144486587dd0a6626140da8798850f21dc2cd86bc8507002418788a702e909fe004936684e7002449a4267837e12f4139425b80122dfc5e9824d174d08f60048ba303f22f5a11bc0091d1a3e740fc8eea846b002472c422d801218d42cf854c84570024a8442278012389a112c32d057d087e00482868437002431a8215801203fc048890105060c1c10a845b116e05d210ac0ff0b3e19f400480ff012224042cf883103b619da107c0091b8e0b3a101c009076d07de2cf867a8393271430b4155801218d20a7c0090a7905260048cdc81ff00242a640b580121c5a04dc09b1dea082c661409b83fe246204cc0090a4d017e0859328804f09640f5402387623bc2004c05f0136026400493f9004625e419d8227004e0b1c00b82552c86392c36482fd016a18943dc825b0cf23c640ea828a816b002401380ff043e096c32780b481ff009c011800d0515026e16383190aaa026687d802680134fe419f871f00460b1c28c809900124b8c1fd8747013641b44698bde8137026400493f9067e1c7c3054009804e02649fc833f0e3e0024163918111c218b41654099a7f20cfc38f80270012008c163809906421d1c30a809b029e05247ad842b01fd04e623e813882930b1c01393f9067e026c0a7800901320c8430a86090c3605220a7c5190e3e0c24025923122e105269fc833f00120c843a38235058e005c07f875b0e4217c490e8599029103fe9fc800900da193c15488be8137))))) (q (q (q (ReplayFast.packedGroup 6 0x6f41f18519095e565c08f8a5687a74fe413681bd083a0bc447382b90f920aac4a183472a8a21cc236880f2b4a0f8a15cc46b04d90aae32a82aa81d74fe416f81bd083a0c8407587c9088e16e47e982d10935047e42d85f3104903ae16f811f083a09b49fc832102c60e54075416386860bc2075d3f90d3a0bc44d788e7037a058c4208fe501c6204c3ea834f067e1c947b983e10646186412c85cf03424c1415c80eb0475058e9fc869d135e239c178834f07a64fe44d788e7037a3f9440987d507c21cb40b143e1a7a60bc20b1cfe5101216d40b192e887a74fe400389170d92141c18f8716823f0bc416f826d128623c4439880f21be0bc40de800707a611244c693f9037a0bc419083950d3a131408f43d3a7f20c84946869d072b544c375426d837a0bc4052800f0882132c4a18347121651cc13642df872a23249fc87c905be05fc1e984430fba02921e9c2df02fe107497b899885bf4fe43e4841d05e2001c4c680c508960f843f887eb0f2620cc16f800f07a50b7e288844b018a107426c885b0cc61b0c07285f30b46019404e83db07de0b7c25d952a87c30bc4003898d018a59b415f43d385e2001c3278a57068e0f4c7d7439585e2001c1ca8471131a0314b36839988d202921cac8c927f21fb443887eb106610fc17880070f9211c44c68469014a003c1cb8a5711b6216c4cf870d0be6218452a42f1a7f229ac44a42e188ae38ea16fc51109b211a41ed842f1aa90afe7fd80a485774fe451b800715dd06f69fc877e81e30f9495a80a4809f1c7c35e400f809e26bc0279147037a003c07880a5108e1b641769137189a2162027c1bd001e001c02795fd149506f60de800f01e20294003804f21f60aec4c741bda1f6003c07880a5099e001c0d682bf131616ac226937d037a202a0d6c34f0eaa06b215fc0a5001e03c415dcea72abd0aaeb51833e801f4fe400790fb10a1003e9fc8969009e029406b95fd057e06b48488197112a003c36b82a7a7f20dfc50a41ad8fde0d3c46e889f240a0b843b4404fa1f606b4afe804e837b201419240a188a250da027c34f009e477c7fe93f9069e1b8c58084bd260a12e49b780c7067e02543f780a101aa5a8c40c80570f7e4e92050d3f9014a190c21688470d1a16ac7598fb11f9a3d0c16e81db1efd013e05280f1099e4fe4003833f260a02541a787550e4a0d0c4b7869b0d32245c51e804f014106b60d681bd069e1d547fe93050936033c16841bda7f214840d680a5099600dc1a7833f0fde3ff498286250bd6410405f81bd2a46065c99e8807101a1fac41c9217238a198c50a8a1d0b46191c27182fb0dc6130430b95470d7220720dec90d01e106b687d9305069e1d543f7833f2cde190c43c881923be126c9d28613035a06f212ed503100509561a194d681e357b405295fd21f6001c1a1833f03da0d3c52483e3260a557c05f88070f620aaa007c34f0e4a32341f29305097a1224243876b10061d3c216800e814b0b7c0788395014a1fca078c8bd072902969fc825d0f320b7c1538453072a03c40038a2f068625dc05286e304aa28b428295712036201c25683230f62245c15d88ec85bf0e5407880072bfa28ba12ec0f1072a001c87d8a2e84ab0e5400380f1212228ba078c0f1109a4f7c9fc8395000e22f45148255014a0a9c12e8917109a0ba427391d9130509769fc8395000e22a4078884d0d8228940b883410dbe09741538255117a131428180a5145225841f0879884bb465c078c8c511860e540038a2904ba0b7c15382f101c6308c0788a2485e30b7c15384ad07310b7e16f884d09a10b7e4628395000e28a44618a250a12208486b88711072097416f82f722aa136c454884d29220bc40d0802503e2144486580b30e26127c0ca843f0be6216a410c5f90646208212ed3f911860e54052825d04a923161ca88c91179230e1ca8007145921360bd93f9072a001c45e8a2904aa029415381770f32139cb5282e90a0a140c0718a2d0e7628921ccc395000e28b43878521117a36bc514439594d60e6212ac007054e0e544268255145121369fc8799054e13340038395145254cc40390df2bf1095645482552c7e392c51280bf109a127a013c5cd05ea068401348bda7f2001c3de8a2d072a029445e89172afa556451748bda7f20e54052957d27f2001c1ca80a5117a308c51248bd854e1ef40038a2d275a28ba1cac007072a1ef451642a7a7f20a9c56f479da7f21e721cac25d000e289c45e8a2509ae0e549f4869323a6038a45ec0070b66289a12ec0072ce22894afe817b09ba001c12e8a2e893f4fe4462411fa7f2201c08f87c908ee001c524832128ea3f94473849f0d39047e0038a4927f209b47f291d5088e1a74280811f146d22ee9fc8007131a1d6445d806d0d82245c17484e691774fe436f80070d82245c174879f279e28da217c827085d0afe9fc82bf143d0e669fc8398832f4fe40cb48b1a7f228542258a1a8c5b207405a42a1854218b2456c8b1053d0a86150851e895b4fe4256831f115922de7b382851b810dde37b82fd075e149a134c26905260dda458c29d0536370a14fce9b058a0a7c6c248a38342259a273c3470c520d746c187d309ce39a2140d3f90501218e1be903f2a2d0b8e0958158828f4fe40a382e3000e28a451a8441108d160613f8581108a026415185190e7e) (ReplayFast.packedGroup 6 0x136e2f886590d4d13662a282470ad1134e00b82f711f913461b486dd075a089a256c5f10c1e0eb4374449787ae1ddc052447788ee0292231c35b0886111c05287dd05e110d614e928686a340ac1a843c5876202921ddc2310d46175a1cdd03701490bbe111841485070a34401846284ab0e6c05241ad82c21862071c0e3086904de2d185ab113a029207ad5ed01c1038e09b80f501c504deafe80e3826e0a0c07187bd0789038e09b8435000e26440d6825501c6262439d83bb130d095609b8435000e264436f834505d210d400385fb132106b60708137086a095407182ef035a0f14003940b1321095621a800701c21c7c4c49145095a261a0d6c0e1086a001c17681ad0f3e26120d6c137086a001c4c886d51312133438f836b10de18c48c24137886a001c4c481ad078a4c14392834f067e02fc0f681370dc65adc312859d04aa125a09bc435000e2624392887b01c213444c384d301c64fa4063849b026e263a269cc8b001d134621a84ad9d4e3f920d6c435000e262400795ed035a03844c784ad0b66261a25cc31f01c512b6af68435000e21ec1ca44ab89b2029224fd1ff0149125e82a8fe5014a416c4c343c588d20f1224ac05700820c42234d0fb00d90cde37186450c8e1ce419b446780da476c0704463851a40041f744618baa3292112d3f904490dfe9fc837e81eb4fe407a43a7a7f20e9a19ad3f9066911269fc8978886b4fe44284431a7f21a0a217d3f9113110769fc891684cb4fe4132431ba7f20c6a146d3f905190fbe9fc868c87c74fe446643e1a7f2237a1e9d3f90e890f169fc8a78871b4fe4452435fa7f224421add3f914290d2e9fc8aec868f4fe4575433da7f22bd2190d3f916050bc69fc8a1885bf4fe450f42d5a7f22882169d3f914350ae691a843684bf075c0ef825f0b9a077c0eb901f08c50ab627481e48037179408b88a70016006c21a42878ef63f52141d3f910a2001c1564185911e10341b9416185a606140b082bb20890586169818502c20ae20c2c2d30c0a15ec0b08283030a10c43fb86da830b0a0c0b0843105a605841ff857b05060c6430a834b061a1c6416f828703b20612143c20f105e494a0c2c2d307fe185414182df02c215ec0c2831906961c9c477800b0cd610241fb8287224e1b1416a81c3041d0b7e0c0838d01810a1e179882e830b19c40c2428391260b4c204857b07fe058414187ad05e6173c30282df0cfe2114143944285bf06342e781bb039e19ac16a871885b7253442581ff0a9e0d7c18742d5ab5641aa141c89305a610241fb816105e60a0c0e782db1eb10a0e27d8845061a473414142d382c20b4c04c81cd05a6224c16a846b0f5a0ff47ac82d305aa11ac3d681610132073c16dc869092e056216ac2d305aa224c2e68a7325121a0416d86bb039e0fbc3d642d582c20b4c32a8099037607440e782d50a760b1c17e8523036a149c01480df0ab90b561698161104e0cf404c81d10cee160c0e781cd01c2224c15d895705be026c43b88790bd6468428a87ad24a60fbc80082d50ca50b7e4a6820b0e550b5619e818d0ee623ec3f742d382c203fa15cc3f7056b03fc20490451282247c31341f7893a1b320c2c319104d05860b0840d080209840c285830aea07dc1194185881a058415c840104c21a042dd8185043d0586206840105aa224c0b08a81043e07340e881cf056a0b7c35d82d30e390b7e449870707de308c3d642b581c210ac434815882c30b54540840d043e0b54539840d039a07440b0842b01c1058616a81cd14e6224c15c88690d120ad424b883702c10b562068047092a1034023901502a90ae620683f90802011c2058f2314ba12ec24484830576178c15c81910122086c012871d00f24cc215cca5d05720aee24180770f590ae620686ed0206219210ac261042909b69fc862e84bb4fe451080371609020e04180a4837b0f5c052416b908a0264827827e82c7151c0c685590d8a0b52092c4f509fa1af2075ce3f1c760eb471a40e7810e0292070c0e109ba03ac41f82ba81c34fe40de80eb05760bc400380e10f9204947f280e70d3a29541f284831f4d0496178834327f2049405288130faa201c86f82f1000e03843e480eb05760c841ae897920a2038c52b915509c209749824125a7f2201c86f80e10f920ea400790511285039e9fc850505e2001c19090551fca4b44052869d2a262632070d3f901c21a740de81631fca43a49fc82f101d60aec07380cf06420d6c1ae82e7024a003c32181ad11ea2514233875a824b4fe40de80e10d3a131407582bb12861e7c4aa40e7a7f206f4070869d05e2001c07582bb2a6e250c7f2880721be435c3cf8a5481c306f413683e3024a250c07380e102d60294aaf880721be0bc400390d7117629520b5c0eb20020aea073c2f1068e03ac15d8875102605acaaf86250571038607582bb05e2034c06880bf024a250c1a3826d07c61f543c9835d05ce039c07080a481cf4fe40de8321089e039c03284d702660562070d3f901d60aec06980d1017e0c8423082df00ca038404e944707ca22ac8fd87e9078a21fc18b42df89a64d42092c0eb024a0aea15cd4eb014909b69fc80eb05760c84388416b8ec21d7c25592ea823f02fc98240eb85e2001c075841d02d61894b3740eba7f20b7c075811f05721f2208fc26d08da0bc400383d3087e)) (q (ReplayFast.packedGroup 6 0x4e4c071426384c60a64861826485330a6417082f707c21b7c16f8431095e0dac93080e310e602944079513292d0bde16f829904c610c497c80e102de0bdc20e82e90d5a13143018a4285ef587412688cb007a200a170c8c914950a6613183e305320f8417094b304c90b86af680e105be003c14c83e107c60b84071844b04c64f6cafb86bf0fba292a170c00f05320f841f182e11496111c131846d1c750b8613182e085330a6407183e304c60bdc525845d07ca38ec226910b01490bde14c956f01c50a6614c8a4b04c6304a170c7dd001d0a6614c800f07c60a64052955f100e437c828826485330f8c22982e104c70b7c131826502ee05ec0718a4b095e0f8414c83e320a25a9cb52845310e2132c280878f10724d7a14cc17b14960b7c131826502ee038c97c80e109c612bc1f086df068a10c414c88071026437c3ea876106ba1894174841d22aa540c40192b2853305ec52582df04c609940bb80e325f2038425783e11fca557c52182990149098e131817b1495098e16f8431001e098c528957d01c257dc3e9880f1fca0e54521426385be0b3c007834312ee114c070826307c24f6c31595970d7e198c1ae85a305ce0ba483e8087083a1a4c35d90092ac2290a131c2df068625dc07086e308a6003c270941d23c6290c03b8263251a1314281841d10120bdc2da90730aca0adca9d42cf82ee038a163c281008d0a861028e5c853f0a7c45682a0858b138405242778e721fdc13b428b8eaa0c4213ec9371849096e17a82cc849b0bdc7fb424b8d661abc12685e6844f31747dd420999ce13aa0fecb79040a0dc20fdc4cd099228f20d7c07d059d05ce281922c80d33ccc1d88f3a80cf043c4538844808f011c165806700d207440b94107820e101431b40698596019c03485af035e19b40fd87fd02060b2c034866d0f3907ee2b88208835f0b2c0338069008e125c083866f0f3901a61658067008e01a40b9c497020e13d43ce4069859601a40e3824b0f3901a6165806701de071c27380690596019c96c81c701de011c0b981af0df6093436541af836a040c077810706d211542a24173859606bc033406980ce0b2c03482c702e61e740d7c1030d0d05ce03482c7059605cc3ce402d805a15bc1d787c282e7019c16580ef02061362034c2c5036a07f42ab4067844e13b40b9859500ce1924034823f0e7901a60238069092e071c165406982e6089c03381af05fa13b42ca80d901c6145c1654067835e0bf4276822702e6165406c80e307f20b2c13e80690bca089c0b98679008e0fe424b8067118105ce28983f9008e0b2c0b9827d092d05ce0fd80690596144c47785e509da0fe402388c1038e141c38f830902e6096c8d041fb835e0bf427682270fae036407181fb008e1bd42b78beb05960a2c3a5851782165a2a276c06905964e7c0d783f9044e1e7407b968a835f0b2c0d7857907f21e7407b85d2835f0fe416581af091f035c3ce420986ae1b420d7c2cb01c613b417e80470e0a01a416584970bb60ebc05280bf038e17443a087ff049a1a5a034c3f905fa011c1138beb059606d424781af092e380447c83af0fc61e0410481c70f3a1d0406b805500d108260da88f90fc61e041d7820901be071c53b873c835f089c1fc82cb035e1e72289c3f90ab113b608585d2891f1c14104863487f3089c07f82c7808e0b1c1654227808e0b2c1fc8227058f19cc3388496844f14ec16582fd044e074402382cb092e123c2ac80fb058d123e052835188da1e72113c2fd008e03640718351092e089c23ac46d0149089e16580e3008e089c24b43f987f2004c1fc804706a2125c165848f014a11d43ce448f87f20d44165879d008e125c16582278216089a1fcc04706a2125c165866f036a0bf427686f70a461a4482f872886a30744165427d8216144a033c5070bad011e2d9816100ce0b2c234827d008e041c081801306a2123c2ba83f911c5123e0da87cd0b5e16b432e86b084fb019c07f80131ff637543d641af8216123a033c0670aaa1534414835680cf16cc2aa854d02c210342bd82cb07ee145c368862307fe0e041c785e1014a019c9b481af03a21d2c495855d04fa051a2aec7c1087106be16581af0abe06ec0e680130aba1abc1d9869e8abb11a4a4780f72bea157407095ed07a71ee400383d28abb16ac2ae861c835f06bc165406782c20ffc2bd86d10b66155420682cb00ce06be3b786a503a21c2c23440678a9a05841c080a5071e10241ff857b0da20fdc2d98555081a0b2c0d781d100cd06be165855f035e06ecb268013291e11a407080f70b561a7c39a824d0b35157e3a583b30b8515562a6857b02c20a8c28384830bad15360b0840d0af615343d683930016012c1ff840907ee23bc033c0a505961d2c1ab876f076622e436885c303b61d8c45f81c70ace16dc033856103f61d02033c2410abe18cc06f80e300ce15b42aa86ff223a004a2dbc64904821cf22a6c3ff02c210242a645b382c215622b4c025124e29d22aec24d0e6915663ce82ca8a9f12ec243875707b515368ff801287b30f640524347868e001c5194521a5b20d5a289d2ff0025141e289801289fb11ac05244f588d6214c05242278b6e089c1d886dc89db058442944e78b8e1a94126854c858f166c1d886fa84970b1c3368691049a146c275816d049613b226ec7c101c5) (q (ReplayFast.packedGroup 6 0x1e6006884f0093007c05288c90a6e0dfa00fc01f001a001c46492030695007e00f804880b3020407140498752001c007825c803f0034003875900da007c1bf80370092133c26380e1067a1ef4611826302520cd2024c00d0eb201b43cf875900920034036800704da392c03c8349006e098c38792a1025221b40c090bf22aa016403e809f01c209340b6845b07ca4c9c408409f800e0d2401b800d0eb201b412c82f3034214ac0f5833d0b460af203ec00d00da00dc13181290302392c071825905e6068482b946880b31434006806d000e09b402c8259034206bc0f8823080b3455414b816f029604fc12c81a1035e024402c4079869200fc112804704c6143438792a110da42fc39b954b0d2617cc22d81610436075c0e784ac809300343ac806d1c96038c1a480370092098c094818100f2089405182f70e2a23540ba4079801a1d64036800704da096417981a102ea03440d79056809300343ac806d000e09b4193401f801a1d6414c400d94d60034003826d0caa0cfc1a79305001e13840438ffd09365a8c2e4932c80331954009400d800e0974828887110721ed43c787ed009203841a4801f0032001c12e862904da1954270808700260034179950305c60a0c93480e48033001c12e8037066a120400c84a504c500360068177061e0894441401f800e0974828886f100a012407083490db200dc13680a5074e133c89b8de10de20b9c17580e30d26007c1828177013e0b94421404980f2001c12e834920a221c43f6878f0f6a20e414680a50c52195449d80e307de0fac88f8661054e168c2f983e505f601f40d884e302b201240d981a1007e089402341b3806e0cd40d99231062106c607181cf037e01940d891f107d906c60328037000e09b40f68251017e05bc0ba8775060e58c441a81f1035e007a03ec00700f20974828834910da21c43f6878f0f6a20e414680a512760bec32a83ef0c5219842f9911f0b4616d4136832b0f3a0c6c0ca81ed04a2093c05f81b103ce01f403a816f02ea04fc18381f112110c6e003803704da02cc25282630252007c17a87030d261aec18d87bb023a138c0d78158865708cc0f68251049e02fc0d881e503c6052c0b7430f807e188412b80b904750a3649d85d101cb038c003825d0c5200dc32a830f068e0a340628939055e0de407284250be607b404e83df032a0fb40d082c1066a06cc188cfa70656098a187c4571b6501e687d800f09be1b8c003826d260a031c1a787ef067e44343928f730b3a01e4aa384c080f3174426f82f5066e0684a74807903cd0c2686088a085ef0cb402342df875606d20fec6591e2906661b0810f821e038a05ec3d300d902163ae8f5a807f1bbc01f81fc80cf0d542f8403fa5b2019c05e8519068a18541ab861b080e10341fd81d7007e074c03b819902ca54e4070407783ae01dc05284fb176e2ee41d6836680cf0214033852100ce02f411986ed06d1021603380bd010909be16f80dd078506a627c82bb0821019e03381a9150207f20d4c0bd108a011442f818d017a06a410f8407081a18241b183030a9602943ab83d680cf1bbc30a80bd00ce14642c0871f0e65019e3778067081a029413780fd020a02f4181406780ce170437780670ae20d1417b836325c50bde29086ee80cf1bbc033840d04de019c07e80bd020a01a61eb80a505ee0c240348c4086130eb41d98c3e85ef0f5c17b80a485431ba41508ccc80cf02f403380858a320eea033c309010a0c2423686ef017a019a184c0a5017a20a404087ad1e963ce41d88c4885ef3cec62183af1e690b6e245804684df02f470541fd817a14645e085d71089051e1eb8147014906ee7e683b11f7d04867eb8c6707623f0a05ec7bd0f3a06ec0fe8121017a0bdc12440bd837607f405e41bb83fa0d5c0e881bb0f3a07f41ab81cf024211b41eb840d04dd06ee3ce80a505b607f41ab81cf008e0d1409084690376066407085ab061e101c7e64305801e00320ddc1fd03750b8605080e085b707f41ab81cf02420744971889305c202940a382db03fa0d5c0e781cd10fe054a170c1fd06ae0744440835108f10b6e085879c83fb21ac28c86ef060a146438f86ef05b6011c2f788ef1e46002c3ce812103fa042c46c8a6924623cda0fec71f0bde14640fe85d685b702043ce426f87a2011a0a3c047028e0b840ff8c36828f184467981ff1dc904860a3812111921e72090c121014a051c071844508a2113c28c88470c2a05843288346828f051c37741bb83a20d5a0a3c71f04de0d1421f8147191a53541f2848905821fe4184943e828f0984090826f087e051c91b891d0a1e0fa40dd85ef204a0c52137c5190e6506ee4778356824310fc1888261010a04840dd835703a20f5c1fb840d0b060b0428c816505b506ee09083570622021421f81d107ae224c28c85ed0376209c49286c6837704841ab8311010a10fc0e883d7112611e40dd834501de15a4137883682430c440428345087e14642f78121070a0da425a84bd0976161c2a794cf038e17942f6889a86d317bc7d34345831a06441ab432186b6111c1784311887e1e7430a81610b9e418c20a83d707d2240a184c73f05690b6e0e682da85ef040c1b742db83720b6c07042e199de2fb467983d707890b7e3b38f3c85332324036426384c6001c14c8a6b06410a6601b826284cb) (ReplayFast.packedGroup 6 0x2ff46018c01091e084c0e3809304822fe209dcbf301b63012083c6591805024e5f280db17f5010e0c9818d04b6005a00ec043007e098c083801d008e0a6402482f705620e340dd81870716308c19f871911ee0b546858312803b041c02181cf105607740ec801d01261c0c11e815507164e9c203840f081a04ec0b286e10da508de2278346837706ec0814223810202920ddc8c9091d041e021833f0376101c0708043007e05540e781d1039a041c14c842b0e4e14aca9e41bb81c200fc1318103008606ec1118037046e011c02482f7030e58cc16a4237839e20ac46a80e7046e0554049844f088a19ac21c8346850700fc1318047037a061c227801e8447040c104c655091d06ee4648511006e0d2c22880a103a208da0d9c451003d010e04881030086063e02289148087275c96c80910206123c08b8215008e040c01f8281122a010c37e9641285d04962be82a3043103ae29281190aa500b671d802d242a13ac0758125007e382c1318187031e114c00681b3006d063e2758125007e098c191832d1c1603ac71d8261006e118c2fc82551c82044c89f80ef024608220c4c00705e1049601680eb031200dc0c78124831338ec705818908a6095a0c4ce0b005a4854075807d1c76095c225834704aa003407380a481d700b490a84eb1c7603ac01b8451089a110c1a383e5058e098c0c382571c15061e196832305e103ae0c381bb02c203aa0c3c02d242a1ef4131865509d638ec30c8e410e5e39140c38261088a113c242834707ca062400386410e720bc418f81f4830f3214016ce0b005a00dc0c382590377382c33881d10405061e0168037030e049470581b382c206f40e7836104064b641044125824a00da0c3c02d006e03ac0b081258c3201ae12c8680805b38ec016806b1c7e19741468e4080d700b4146802d0e922e5c6fa81250b1e0c3a016c0e104c6061c111802d1bea3904705858f0bf217dc14181d103ba071c6e88c251bca0154035402d84c603840c38223063238ec70581bb036638d427581d103ba076c6e88c251c420a3c01641bb8caa11449b8829704ad06ce2068c97013e06cc0dd821b184a534406f820904ad088e5cb86551c76382c71f865d0cb616ac2d38e411c86207c6fb836101ca10341698c9704460d646e843619c6a06f40e78dd1076e38ca0c3c0e11c76061c7058e3f0cba16ac2d38e411c7e103c2048c971c6a06f4019837b039e1f841048dd10f52253a0c3c26309d6195407083611c8637d470581c71bca061c2c68515081e102464b8e3506da00cc1b1829724a6088c1098e451ba237dc2b684350d2a177440d4363850607441048e331ba10d862c78263050614541b08115081238d47198dd103a2382a1b0c26309d638ec7208e0b0bf21cbc0ee82571c8a309480f80df09ee16bc64b431989d615c42b983188507195471d845126e215c42ba82831c810d7e119840d04610d66003883a865f001c197429b800e10720afc0310536057c83a43578d0200da1aac197006d0c66720872f1c89053e18c814e86a34554012434f8b1219ec01b434b8732127a1a4c4ab073214ba089c3e502250a0e2f985f905050d164648036804f009c01b433d86221374087432b865606f2163c03f01720b1a19bc619006d0cd62bf826c850702e420a426b84b200da036c07d04aa029201bc06d01ea01b401b834f067e4c147fe81ed017e18941a1826b2bed044e12a843681af035c14140d581ae0352071c11301c5043608680e282230444071433388ea038a195c47701c5020e04180e2817302e407140b7816e038a193c47301c50c6e23880e2862311740714105820a038a085c10b01c5040e08180e281db03b407140fb81f6038a077c0ef01c503de07b80e282ff05fc071425784ae038a039c07301c5033606680e2819f033c07140af815e038a058c0b101c503f607e80e28193032407140f381e6038a130c26101c5041e0838220861f0d143b6401b8322006a0b5c03f02d50a26144833e860b17cc2584131826214ea0b9c4c502e50bae2598046827b1d5409e41a989e606a2151c03f05450b8e01f887c824700fc091412f807e04ba169c03f0da10b1e14694c4857b00fc46042a7807e188a14cc03f058d0a0601f8280852f00fc4824115807e0452146c03f0c410a0e1d4847a84db0ea41c940a587b60292128c3d50149093e22b80a4849b0f2405242258796029210dc381014906fe1c280a483770f3405241b3878202920d8c3bf0149065e2e780a4831f172c05241778b820292094c387014903961c180a48197172405240a38b7a029204fc3cf0149025e1e380a4810f0e7c0524081873a029203ec4df014901ee00b855a80f3063c24640498646011a01bc00705a5007e0dd8c5e802300fc252400f8c9e1a42006c5d10149001e00688c9006e001c1af800d001e038c0bb893b010205bc87680e1019601ec19e888903020d64a488010801f007c003800f0dce0d2402488710fda00341f580a508d6021c2e783d7206e05841c083dd04b20cf423781e9066a0bec44480e0801f001c1af800d2afa003c07084e1135e0e54235807904c60cf431d88890302021c2e7854f05ee0ccc99587be80f3003c4d78263010e173c17b8259012d012631c8c10801b00340038197001a57f4036401f801a001c00f80a500920d2c03c845f2a85)))) (q (q (ReplayFast.packedGroup 6 0x4260d0802100b6160c026816905760424a4f8a5d033104260c6810902362042084c18d05aa0bc202dc0a9057604244de805a82bb0684010804d0b0606340ae826d0d5214720aec1a105f6160c026816900220aec10d80e7001a556c6b680a50d120b0c9528a5d041a1dd41a784e9033102a614282fb0152039c0ae420d841a0c52054c5110b0601340b480a90a5906e6010830f082d02a62c1804d04da0684008828505f606341ff840101521aa419c851c81530bec05680a9037217fc1f64285919200dc28881a10022098c14d8583009a05a415d80e10d360afc2d5828507e20c841898fda8643160c00882bb14c613fa142c8c9006e09942288583009a05a400882bb0642420c47d899526e236ec30882851ec50c86464803704ca11447e583138b224dc2187c3e700f5055e1238f88825b4fa40c441098b060134073826d0a2a01d40e981cf00b205a415d818d02de055c09682c91022042440183e907da08dc27f861907fe1c9405e85b880ff01fc7bf42f7877212a41de42f188fe009216ac3ed012a0662153c45308960d1a152c0911229067e3c387830f4a106c29c819e853b1e2405541fb8b4a00da003c00703f50a4e00384628503001c190425b800e22c2123c00708910916003842e8487001c4164241800e1c8a093c007024d02ae00380aa8007001c001423f800e0d6a11ec007146108ae0038a3c844f001c45741f7800e29120e0c00705a906ce0038a4c82fb15ec15341799a0e31ac06f8fd482ef32a461580df1d1904ee0d981bc82733e147c086571f0d028e66c80df1891020612c81a5047501fe22882571e310086003854b0a7e004403f86cd132a135437285bf2b22008401b841d04c606040518257027202cc2608007074a0e842cc808101aa1f34228813a8273001c0088021006e0604051825704c610742a5853f00fe1b3428a89950b7e005c20a8417288e086c1f4845102720e9424980d50f9a04ee0e0831f085d04e62a4853f002e05f2051c0110a9614fc03f86cd132a135437285bf2b22090c1a7407f800e008401b8011014605e420a813b083a060405d817705be01fc10b831503ee3c4414982911b3a046409c41f783a601a20bbc007014610540088021006e060405c8263083a04ec0bc854b0a7e29f4108817703b206f424b8315194217a42288c5f044e0ec43978fbc82ef001c300841c8277001c2a580170a921dc40bb80a3082a008401b8011083a098c0c080e10d3602e42288fd48147001c01080370a9615240088017027605dc2c7877103ee1074131818101c21a6c0fc823b014602e20fcc1db04ae114431f8f7c83ef04ec2c7854b002e15243b88021006e07440ea81f9000e112420e413b800e008401b85490a7e004409d8893083a098c0fb822b069e07340e782570d9e088c22880e10b561a6c7e5422b800e008401b841d0022098c09d81f70b2e072e38081ca83ef098c01b8a730397038434d82871fb619747ef413b800e004420e854b053e32840fb407f800e0044131841d05be04ec03f418184c60a04115413b8e5e0a7473140a3800e06040088263083a008401b834f0276028c2c9831f08a244fca86835a8303001c0088263083a008401b899501c21a6c03f8f410c16164c2c7831f0395008677e81810a9614fc008823f047a29f412282410a9614fc00885150041091677e823f047a05e42a489d90d560c5211ec23d1df90906366829e847f3bf420a823d82c209620fbc54b0a7e1f140fb80c0846f111411b41fd88a20a549c341f99e2607f478741cb800e00dc22988b109860bc20e0cd551aa2195c6a941bb81ce088a0c9d4010ef905a616284d704d9059600382f111ee23a416a413b89b606d2083c75304ed036e1f291eb0c3e104c020826c814f200c0894093801a1eba02ac2c501ce0562015c03708a200ac09d848f01b608441108093014e07740e381db020e05943458d211a32350402a828f2435059632c8d2b0482347a083c1071809024e01b802b0276123c10880db01ba024c0b281690cb2196c1238eec82d3319432e8c6082cb071c1228c39047e30c209dc037005604ec06e8093188e196462292d9048e30ca09dc03708a200ac0538d3b0a7a196469c92d91a46090468d81c11a2a07e4719840d1a65029e0158037014e196432d8d3701b63562053c02b006e356c32e8d3b01b6357a049c02b0126029c7a98037091e071406d82110276197475b823f1ddd04ee75c823f1de5029e0ee8f52812700ac21f80370cb2196c04992d901b6029c0e582a481b7123c11440a7a5b2091c763409381260d3c0e58dfa8127123c0e281dd04223ad411f8eec805700dc228802b0126029c06d81650cb2196c09d8cfb03ba334a09dc16919a2027c06581d7199a08c409d8c9a82d3123c0e2821303ba32bc11f8cbc82cb036c01b8cd5091e07140ee8cb119fa197411f8d0104263302053c43f006e001c0158093014e31ec69d848f039e077468c8d5b0cba158c6af883b042624b2053c0370cb2358401b865b087e11440158093014e34dc04f81d7019634cc1188d1502770a8c71940a7806e123c0e2821303ba24b41208d1c805700dc21f80df01ba05a4053848f0cb2196c63c8c770426071c015824118dd024e01b813b0cb2196c0b280db06522fc45f7848f0426071c049823f17c5059601b865b0cb2) (q (ReplayFast.packedGroup 6 0x2c405b818302e2102c0c2840d06be06047a28f3d0b0616ac1d9826d01c20bac039846483074b6443b834e82f302e4130816102e30bfc0b3c0b902ce0584041832a82cf02e401f8263016200dc0418047009206f4205821b212a059c077810302260d24149804f1292061a0b3c1bd081a0d3c43b821e80cf09cc092806682b3144409a4157858a020c1284135831211340788280812f025c20a413180020652094c099024609fa085c6190cf904263fb85bf0ee2003493a8df91045041613982a1075a1d32062c2a3108903061d180cd086d025e000823a8007000c9dd8786810b03c41a3407b8cfe07ea038c083021d01be2bd8575069d017e28d80d90a75013e315823e8083013c0208398809f010412681b1044a025c0008375009e01ec12c8037010a030402f806f01c20bec75181e7023a05cc082824f02e247d411e84af018a18ac0fb86e3098201c40b68b80820b04d424e829b03922052037c05f010a10fc75395a080bf02140608037044a10fc1ba834300be0384751811d00de0d74174829b026a08ac1278171068e07b4062862b055e062c3d987b7095216d43bc93ed092101be17d87cb0fa21ec43c788390211017e1a180372bee1b6417687cb0f9e1f44a0587b1100a1e3c41c81b3021212140d8809702820bcc14d806f0456120c094805f098259bc3228720818300dc1128097020a056cb3482e701820382084c253049e0d1a082c225012e0d0c01b815b2cd20b9c59b80e08183502c86181b2810b06c411280970312021417d82f301c20a6c9f4801104c502161ba8159023a05cc84a8483093a04d4042829a815f0c1c11940958a1604c406c8182810b09e4042959280ff3ecc7db86571f69013e1998041800202bc020810502160ffc11d404194d600040208095009e01ec12c826d0a8e15d419a80d700fe10b49828e7080ff035c1ff8401032a0fc41fe807f100612248aa925501820a6a03fc03721ca12fc3d780e10b560422027c00102ce0ff41ff804b012a0104535843f06ea096401b8ea301c2070c349807f009e083204ac38f07fe01ec535800108020ff41f88195090603ec0c88483012a13fc92a872508fe0aa4012825901f101060578001008204fc0a583ff02ba0cd424c8401090606541f88157094e495408d415780820004057813f029605741f883ff0802065419a849902ad0576ac982d70535055e24180fba39a05d2057c00102ba0a141ff80fb01c200dc2d581790322133c057815714d610fc000837502ce0aec16182f700ca070c0c983348587062407087e710aa0c9215dc3ff01c200dc2d584cf087e0dd415d89650386098c032933d296a0bda15dc4cf06ea1a4c8f2428581f6038401b815714d610fc000837500820ffc0b3838f03861a4c03f8011041b038401b85ab2546202c267826300264cf439883b50455070e07080370b5625941318013053e50d414d81db05ad05e6000817081f7000407d817187fe10040ca40fb82f200040b8816f01f6059a0b8c17103e606440ab8a6b0002035c1fe83f102ce0e443c587910742070c216816e838716fc2d081c327120a6c16b86b5059a193492a41718002055c0b8820d050a0a6a106c20d0f890a160ab80a91145083613c938b0a4905c60b88307023503e606b80d3284102be00083ff01f202bc0dcc257047503e60bc83ff02ae000403d8401032a025401b80f903ba06e207cc0f903974c0c07041b99a26309406c8c9682f300040aec25902cd055e1fe804b07fe29ac000840107e2059c12b8259032a064406b817102de1e8c8e6410999fe357406c8c62815b18a40e040a98d760cd2049c09500af015c06a407f8b564dec20f407b8002059a035d2fd015500860c48441047d00060d080a900020084035807b00fe0ccc02c82951d4501fe17d83fd0b0601340b48011057601fc14a849d001a0e2203fc18d1d46039c3ca80d680f701ac010800107e20ff420083ff0b06013415d825909fa0fb41368295250213fc186830b08fe2002035c02105f6000420083ff0b061c0c0e885bf11660fb402dc0ad0bfd0086000843f01520684008826305360dd4070869b004200dc02d851f063e0624266933d1012202c2da937b2a22086c84a405b80420684008805b0d9100860d0801100020fc41fe858305760964131829b01c21a6c27f8a631ea9000605481a100220a6c03f8001004201ac08482590d02068403f801100420754131829b01c21a6c0ab406b83420044131829b0042038434d807f00d607447aa406b8342039c000807f0536160c02681690022029425f806b04c6072c01b402180fe160c02681690042039c0068093097e0292010c1a105f60004010807f0b060134008818d04da14548ad807b0aa206e410b80b902ba17340e480b482bb098c01b8451050d01ee0d08583015a01ea000c07f0152068414d8583009a00440c6822f0c321834000826d02120bec3fb908c821300dc13180e10d36147c7ea831f089a0622000c26301ce0424070869b02f231ac68380010f0a000a084c7f7012501fe0d08011057601fc084955b0d124112084c07f0c1a18642c181a100b61aa41c5807a80b7127410d80370152068414d80110b060384531858b11f6265454185ab00b622dc009407f83420a6c2c1801102ba420c3648a630b1623ec10d82470212279c0e6807f006d) (ReplayFast.packedGroup 6 0xc01f804b07620a94678404b80060a945fa403f80060a9467f40239dc6008c61d4021807e012c02288450096011401080988097128c203827e807f00fc0108003054a0262010c0210006101c4539468804322340c68021007f2114203821e804322340eb810102d6008420185e50afa19a4133800e8043040404c400f8bde248492a82f901f5002e0e5803680070b3c0058003064e00dc19981cb059e0164b34400b80060c44193800b0be600dc2d1831b087e0ccc14682630cca20cc41e87eb21be203c9bf8189068e267c2a1811f0365002e0058257001602e411d81a100060c9c188800b01720fb44a9823b001e0104530831b0666004401088910476075c14d83ed12a60754920801304d202f46b688311f0d0086131829b0aee03849b8869b214e0754026400f8006002c02080b914c20c4419383330022098c007857703aa00841f68953007e0a6c02580e126e21a6c853804d867202f47f0404b8006002c18885bf248a07542bb818d00b60accb4c81f3021100fe00581a1001d00860058256801f002c05c81b88017168c0018327006e0c44199831b087e00fc13185f90cca20cc41e87eb101e4dfc1a38187072e18ac21084e50cbd000e025800b001e098401b800300420134027823f0886095c14b921d19ee1abc0ff82051dd20494745404d8016003c1308037000601bc025828d04c6002c007826104ae0a5c0248323243a03cc0e2824a8097000c007800b00960084026841480df11342218265068d0136130803704ae00fc0c082630bf206d4191804f047e110c7e48fcf1c0209242d5901305a201340e680e104da02a4494404b8016003c13080370006008412b81d103ba00fc70082630886012411f400b801e002c0ee800b001e000c010804b082a511c2ba826d009a03fc12b404b80160f941638263001e098401b802103a215c412b8049022a0a8ca8b874b01ee4e7409a400b87ca0b1c131800f04c200dc001802100de002c20a84130a2a016412b84970092061c84a844d028e2524312801a80170164005804b0af6003c1308073001e44fc25b825714d20a62025c021001604340648003288e020c136804b009a026c37c913e8137008404d800e81070084086800f0a82160c0ca885d04ad002e1f280210106209c0058583056a095c007400b8042020ca23800f01ee545c001826d0016013404dc68504ad020e00780f72a2e09842bd807385a6095a037c3e5001e144429a80f70571003e041800f004201cc01b83730006026c4af806f016e01ec20483f7018a545c060913f0192000425d83a10462473424a93710516012c751409b80e6003c041802106e6000c094864f20a6025c000886308661fec20487db20ee078c0f2859701b6054424184c08107003c0108073082a020c306809b0c9e192c067837c813701cc00780b7019e545a041c021082a01cc0418002801f01cc0074083908a179409282bd02fa0412039c02100e2211404c8059114e043a038c619012d003e010816b012e003c092807100f60164156810e80e3008404b800f024a0dcc30f860d0e4201642ec807322e6043c071843309d2496c0f0400f8042025c30f860d06e6000c1188001121e1d94038858f00e6075c0d187fb001e0cf2038c00105fd003e13a831480070084038809b012e0334204834b00061c94001802100e2026c04b80830c3e18341b98764800701c40668001010603c4010809b012e186401b828d04c602f40078d051fa63a64140831f0005033604180710042026c04b861f0c1a0dcc4878765010603c403880210136025c30c80b7817a3d4a041c0710042026c04b86190c3e0dcc05b811307ca095406680c9058a020c0ab80a500020d7c0df84090b1e45cc8e6828a816f026c038802100e6020c0de800127720d7a058c00105dd027e18f829b03e6041a04dc07104ad01ce168945b0b1e181c8608131082901c6010803f04c601c413080370106011c0248073082a086c84a809b0bde105c2888187013e18944a4828110f2044a04fc03f04c603c409a804f129101ce01f8263009200dc03985df0bc21794078804f117e07441609045037901ce15e817d037901c6039802102c2105442288a700e101ce01f8263004200dc039809f016200240788323009e33547a381ff110e049476540b1804201cc04f82972182048c2ef81130462032408b409f80420fb41a7887900e101ce01b803f04c617e4039841507da3d0c23e81b5013e066443c84ef06460562039c037007e098c2b88115054603c411881d7008e0124027841919a9008605c803f04c601cc0778021032e00dc05b80fd01da0124058811302fe0a0205bc0ef1c1500860108e3b004203bc03980b9007e098c07e80ed009202c405b8036816300fc13185f91e7a0454a8b804f1e7d00860778073017200fc13180b1004203f40768049016e00dc221823f2a2e21dc08a821e816f0584181402181de01cc05c8103004204440eb814e8043232405c803f04c602c405b88d5053201241a68021019a0d42081c0b9007e098c01b844d020623540238535030d040e01b8443089a02e401f82630bf203bc039811102060c8c0da8115081e545c2998346820700dc2268103031240ac9c14103806e113414981892a2e04548e7407380e603be077810302dd01ce05c8179006e00fc13185f902ce))) (q (ReplayFast.packedGroup 6 0x592025c0e104c60bcc0258189212a1414294880b100a0c7402a404b90ce1a4c021c0e1000e15aa013c04302c5005600580210022101c1fa840501660104001806f04d6223c013804b00b601e417d816f00ba064c36480d50536098c17d80e10d3600540288ed1084e07544ac405d8016008405d840704d6223c0598011004e016c025807905f61014020807128021f7c099923102de0174ac2913d0b161c6a038c00b004202cc008826b080e223c013804b00b601e414d826305f601c203cc29b04c6054c164966900e30384364869b1c11016e025802700160084135806f0022101405d804100f202e40f581e11376013402d814300e2212489e87de81730a6c17d81411b9a1b2414f407980160084013829b0022098c2028041087e085c03c82e705f605040708dcd0d361b2428f831f067e059203cc021034a09ac0258027002202e402684e3071207a402096370d5201e205cc29b048e3c62038c29b04c6038434d88d10d923dac28f827b1f11016e14d826301c21a6c6e686c900b5012e0058021004e0a6c203826b111e00441fa8405017602cc0208075004a1224025814b027e053427f8dcd023602e4186868f0466556c0d2879b01c209a4425404b8016008405984070176009c0088405008209ac4478075004a0a6c131804b03a6069410b807101c21a6c06d8dcd0d921f9206dc2c902321b2411c8e1480e309ac447802509c643bc1648119033602d2025c0eb00960c049c4404b85f605146e686c8804f0084135800b080e223c05981af0016008405d826b05e61014020893103420d9400883f503d622d4013803300961284095805d0bfe121c07d40418042010201bc071006d035e32a830880cf195403340d3821600da067c65501f1033632a80d681975a4c01b402b8caa00aa05ec655017903260d68036818b058401b40c38caa28ea060c65504b502e612f8036816f085401b40ad862e00da055c20f006d02a632a82a28137222c01b40958caa048a049c655025d022e32a8e708113195482940838c0600da040d2b3006d01fe32a908880e71954809406f88b600da02fc66d006d0166335803680af199c01b404f8c7a00da026c5cd006d012e2dd8036807f195432540398cfa00da019c5c5006d004e33880368017015c00980210066187c29f81a5032a23cc0058399049e59bc041400b806600e42b980130042187c0d281950a7e23cc02080030016024c634966f0179002e01980390ae6004c010861f034a065429f88f300820b8c1318a610006116401f8ffd248205b4005403f806e225c11d843f007e076409c8e1b02da027c1a9807e807f065401b804118d2026c05640398066004c010861f034a065411d853f11e601041718263006e10fc001858503ba032c18c816d1ffa00e422c809b013d00e60bd80d68027008402080330c3e4b34001803f0476015c00985110732116417182630a7e482c01c857303ba0254025403984c600dc44b804f048a4c1418f80bd05360ac42334013804200cc30f803f0476015c001804105c6098c01c857303ba02540094039804200cc30f803f00ae01045308039049e039c16282d1010651fc1ec40398042010401f80330c3e16141718057000600dc53080d707ca26f401c82fb216a4e9c21e86e31ce100e607086c90b5609e47488cff1aba3f049d480390099015e01080330c3e020201fc03300420692019c05900ae29b4019805708b6000c044824f00be01645358021008210fc0098e35192e09f461281d103b603646e88e211a2615bc14780d306b20a6c6fb819100e601ba019c05708b6022401b824f00b2008402081cf03ba38d464b803f1c7e37440198213129e39043d486570f12390c055842d0116344a044c0591c15015e02b80b700be016453580a90005015e02c80210082000c27e86191c1619bc33a8e35192e390c720827d1c7e00cc121808900ae05ba05bc05909d502a6131843f006e035c16280e714d2056cb34829b05ce038418f90c30d3602a2039c03704c659a400980e100e60a6c18f82470d36126c054c189015a454412e407382564f8a037d4910049017e010804105c50166037805f14d6016400180370042010479c82cb06e60b8c131843f013e0c7c14d81a106ca399c04181f11c6606bc04d4059804201041718263000601bc01b805f14d610fc04f807300b2020c2f9840307e6183412780a901c2133c2d584f113fa06ca054c263087e00dc04f807307160bec40b80a90b46578c242878a81534e9c85a87f7087a05b43aa409f831209742828daa80b300840208a6100de000c1718263006e017c5358073032a020c127809b137a04fc0a5805902ba10a41c58817013e225a04dc1910082004c18f829b22aa07c4b01802510060e8c07c94f700c5020e0108041000602f406b864f1f8a38cc74c4073839e068425c801280df017c53580030042010422d861905c6098c03782590476068414d831f059501be0c4823f04ba1414061406b8676062202fd30502da1d5424d405b84d2147a02cc1d703ba08ea027c0371aba013c2d580f50c9d013e6b08d5d0cae358a026c08b00d5012e02f82fc807f38fc6e88df7192e16a41ac4023803a0522010c0030042123c339802301fe0074101402380060084247816109fa19d433981cf008e0484100820b004600fc0d38298807f) (q (ReplayFast.packedGroup 6 0x1c0019685001b000c00682a704aa002c00380e70735003600482290016001c07382c5014a021c12a949d000e002c64c9305275500260088009001a098a004c009000608241a280c50016001c24b81cf01ce003c20a888500b2006c11b8526801f001c062800b00120074268400d8012000c10480c5068a002c0038283064600240018209068a061c073956b100e437c89580c70381002600580070012031400680e7037900360048007018a002c17f4009800e002c0068009060a3d42004c00d000e002c1a7859f0011003600492d9046a0024003800300161034034803b07f6103c04980770bc23f8c48a400980160044003800304c6002416f834f1e860fb4191845110f2044c06040098022098c003800300ce11440048095046221e4089800d0bf9002600184510022098c0058007001203c4006c3230181002e00395430016077c008826305ce168c00182f305f60a6c070869b0de6215c42c880f0faa00341aa956b2bee0622006c0e10022098c00582e70b46006418f81890356000c2298451057e0622005c00b000e003400a805f227e020425d80d104d60744009801102aa003c08b804d006602dc28a942c802b002c0068007002a005c02b80c9004e03c200bc00b000e00e40068015031a002c00380cb0aee1c640d48083009e156c00b804514ba271c18a862d056609c413a81f503ae029c1348376802f001c04c8036802b002c003800d01960044056888f046608ec0418091002a08b405d801700c201340f081af0d91005e44780ab013602bc4018174802b002c0568020801b0054006800b000e005c0118025111a009e0eb8302804b002c00a800d002e001c0694023800e03140694017868a004400380030026008c062800104c608dc7e88e8d1fa6005c14385d5052a4d146de4023868a000c11b8007002607442938fd11d1a3f4c7df8017040e1182010c00700710056005800d0066017c02b858f068a223c24d8011000e000cb4f8653016a08cc2a881a90846098c11b85151ada0a1a006c3550017000c0058451000e003408982bf054d00360118021001a0cfc9d5400d80060054011802100161144229858f067e022c01f8089018610ec4de800d201a05b45cb400d8682004413185a30a2208ac0d98331001a0382011c00b00061144229844b000e008a010c003001611442258453000e0084011c2bf0109008600a80230042001c000821908290086001800b08a2163c00a807304aa07cc01f8191000e0a24010815d037e00f41628250804700540f981910176084410e82170046163c01f807300430054001800b08a2001c01080a68047001c4af40218fde0a2408c815c802b002c00a8023004202440128003031e128a011c015004a000c2288007082a086c9c182090006001c16d819901be21e4669865919a9005600184510022001c00a8023022a03c4010823103ae098c02480c0804706540e883ec802b000c0038015004608cc02281d7008e0bac137808f1229008e0e88022802b001c0018451022a03c400882630182012446a802a8017002c0108014804b15c405440218412000a005c0250042002c00880150442005c14d82110452098c0038fd11d1a3bac14385f5056e36f401a8e830f421e9c20d879703de00140934025802a001c7bf8f6505b2071c7594021800e149a00bc0070a4e001c7bf8007051e3a3200ac0071e85002e0038f430016001c0588213000e33e47468eeb0a4e3dfc120808d00620a3c0cf400b800e025c0018415000206540f98575104e1d4c0088263001600342df8277053607f40fc87510c7e1cbc2d8400b8022098c0038287000e1054000801100160a6c8419386801700441318007012e000c20a800103ba09e47e88cf918be3a342938e3b1efe17dc01480d9033a355c3d3816d0f8e1d1c1974007800e05ec00584050a62001e008801701c2098c003829b002a13ac18f812c802b002c01080270176001c918829b00220054131843f027e006418f809f0e4a5942003c011002a005c005802101c2009c1318407080a02ec0598041087e24c409582f3000e1f64012805100ea006402186930d321cbc285822b1f8600bc2784043823a010c03540178082014c6e980172c6e13542418027002a002c01084050166000c17d8133059204fc02580cf201a1ada029c027023a0044131843f00aa0d340c490952af2014c14d4055804e0054008826300aa0a6c18f8019027e13aa02ac027023a10fc02a848509a6509c113405580060054005801104c6027421f80550a0a58d405f80530a0a10fc6d5930503ed014e00580210022098c282809d087e000cb1a852910261e4c074805300ca203441c82f50342009c08e8015017602cc0208173241e1a4c17284e3004a00bc02586630c4a033a02ac00b004202ec05982f50342000c00a8027023a00441318041045604ac012807509c6012c06680cf10060e8c3128063036e0d0c02a86930e06071c1b2930500fd01563dd87f5260a437caa281b28097003404383d8804f005400580210022098c202809d017602cc020843f00063734013804b1d464a0403280e7004a0334244917100aa03a43c6878f217e2034ab8822b035e142414d87250d42439c0d940558312141429488130f2603a2025c02704c60384025829b0d921a6c14f8dc30a3e0694148831f0936) (ReplayFast.packedGroup 4 0x7001a0024000826b006d00060008007000600140784003800e550c1558003054e000400380bd1fa500160018451001a0024005800700f6326467c8fcd0162084c2d48e8d06b23baa000c007000a3d0c003800500163f340068cf90002002405881c503b23a347598f7f0ac60d6477582d905ba3d941838fb0800b000c22880e700030034004800b000e000c0008177002200145fa8c630ac619740518c6704260d6461d40058022000c0038a6b001604ec000800f003200340bb8005037e039400480df01ba00b4a518c7d0c1a05b409e803f02d206ea008ca6b0002003c00c8003001a001c0bb80050022002c67c8fcd18be36f406c87ab1aae038414d84e9026d001600680090016001c001845119f23f346de8031129e057c3d4800505390046000800d0016001c0084001801a00240058007000202c4034401180fa01b411180d6801f003c0058007002209541cd401185564eaa007c00308a2002c003800f00220a5400f4011801649e2007c0030016001c170400d800e002c0068009001e0cdc1ab400f801a0024005800700063d2c7a1865d08a23d44117840d1cce38cc79c400d800e550c004826b001208a400882630016001c001800d08a2003c0508c9901c2138c17d8709216a1b8c9d5809f07ca10dc0b68742801f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37559 : (runProg 6 (evenMask 217) (s37559,get4 s37559 0) p37559).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1.H1 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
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
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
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
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h24 h27 h64 h76 h78 h79 h84 h87 h93 h102 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u20 := (R u84 Z989 84)
  have u91 := (R u27 Z1360 27)
  have u29 := (R u93 Z1466 93)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u107 (R u79 Z2421 79) 107) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u75 := (R u107 (R u79 (R u76 Z545 76) 79) 107)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s37559 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3716,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1104,(R Z5117 u78 78),Z1104,Z1104⟩,⟨(R u102 Z1982 102),Z6743,(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨(R Z2760 u38 38),(R (R Z7337 u16 16) u24 24),(R Z2760 u38 38),(R Z2760 u38 38)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z4009,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z1311,Z5496,Z1311,Z1311⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z6916 u64 64) u128 128),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z2892 u128 128),Z7457,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z392,Z4554,Z392,Z392⟩,⟨(R u93 Z1497 93),Z5780,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2329,Z7031,Z2329,Z2329⟩,⟨(R Z3099 u128 128),(R Z7636 u24 24),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u76 Z821 76),(R Z4758 u78 78),(R u76 Z821 76),(R u76 Z821 76)⟩,⟨(R u102 Z1768 102),Z6158,(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u113 Z2557 113),Z7193,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3359,(R (R Z7762 u64 64) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3795,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1133,(R Z5156 u78 78),Z1133,Z1133⟩,⟨Z2017,(R Z6775 u16 16),Z2017,Z2017⟩,⟨(R u102 Z2780 102),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨Z258,(R Z4138 u78 78),Z258,Z258⟩,⟨Z1327,Z5613,Z1327,Z1327⟩,⟨Z2203,Z6939,Z2203,Z2203⟩,⟨Z2965,(R Z7508 u24 24),Z2965,Z2965⟩⟩,⟨⟨Z466,Z4584,Z466,Z466⟩,⟨Z1533,Z5809,Z1533,Z1533⟩,⟨Z2435,Z7092,Z2435,Z2435⟩,⟨(R u109 Z3143 109),(R Z7655 u24 24),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u84 Z920 84),Z4833,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u107 Z1827 107),Z6334,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2626,Z7238,Z2626,Z2626⟩,⟨Z3488,Z7788,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3835,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u23 Z1161 23),(R Z5180 u78 78),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2054,(R Z6823 u24 24),Z2054,Z2054⟩,⟨Z2819,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2819,Z2819⟩⟩,⟨⟨(R u23 Z303 23),(R Z4184 u78 78),(R u23 Z303 23),(R u23 Z303 23)⟩,⟨Z1348,Z5640,Z1348,Z1348⟩,⟨(R (R u107 (R Z2241 u75 75) 107) u111 111),Z6968,(R (R u107 (R Z2241 u75 75) 107) u111 111),(R (R u107 (R Z2241 u75 75) 107) u111 111)⟩,⟨Z2991,(R Z7569 u24 24),Z2991,Z2991⟩⟩,⟨⟨(R u76 Z603 76),Z4686,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1572,Z5848,Z1572,Z1572⟩,⟨(R u113 Z2507 113),Z7134,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3191,(R Z7676 u24 24),Z3191,Z3191⟩⟩,⟨⟨(R u84 Z1019 84),Z4874,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1866,(R (R (R Z6490 u24 24) u64 64) u128 128),Z1866,Z1866⟩,⟨(R u84 Z2664 84),(R (R Z7286 u64 64) u128 128),(R u84 Z2664 84),(R u84 Z2664 84)⟩,⟨Z3581,(R (R Z7826 u64 64) u128 128),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3874,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1246 84),Z5442,(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨Z2081,Z6875,Z2081,Z2081⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7429 u24 24),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4430,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u27 Z1383 27),Z5757,(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u107 (R u76 Z2277 76) 107),Z7001,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨(R u107 Z3028 107),Z7612,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z692 u16 16),Z4715,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1652,Z5864,Z1652,Z1652⟩,⟨(R u49 Z2525 49),(R (R Z7169 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3236 u64 64),(R (R Z7711 u64 64) u128 128),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u84 Z1036 84),Z4897,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u45 Z1904 45),(R Z6715 u16 16),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2712 113),(R Z7316 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3639,(R (R Z7852 u64 64) u128 128),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3759,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1114,(R Z5122 u78 78),Z1114,Z1114⟩,⟨(R u102 Z1986 102),(R Z6752 u24 24),(R u102 Z1986 102),(R u102 Z1986 102)⟩,⟨(R u102 Z2768 102),(R (R Z7341 u16 16) u24 24),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨Z194,Z4030,Z194,Z194⟩,⟨Z1315,Z5500,Z1315,Z1315⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6920 u16 16) u24 24),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2924 113),Z7475,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z398,Z4563,Z398,Z398⟩,⟨(R u93 Z1505 93),Z5784,(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u45 Z2335 45),(R Z7053 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3103 u128 128),(R (R (R Z7642 u24 24) u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4763 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1772,(R Z6238 u16 16),Z1772,Z1772⟩,⟨(R u49 Z2576 49),Z7218,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3378,(R (R Z7768 u64 64) u128 128),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3811,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1137,(R Z5161 u78 78),Z1137,Z1137⟩,⟨Z2022,Z6786,Z2022,Z2022⟩,⟨(R u23 Z2796 23),(R Z7366 u16 16),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R Z271 u38 38),(R Z4154 u78 78),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1335,Z5620,Z1335,Z1335⟩,⟨(R u43 Z2212 43),(R (R Z6945 u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2975,(R (R Z7530 u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨(R Z483 u12 12),Z4588,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1537,Z5813,Z1537,Z1537⟩,⟨(R (R Z2459 u16 16) u64 64),Z7102,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7659 u24 24) u64 64) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u84 Z924 84),Z4837,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1837,Z6386,Z1837,Z1837⟩,⟨Z2640,Z7248,Z2640,Z2640⟩,⟨Z3495,(R (R Z7793 u64 64) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3847,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u23 Z1165 23),(R Z5184 u78 78),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2058,(R (R (R Z6828 u24 24) u64 64) u128 128),Z2058,Z2058⟩,⟨Z2834,(R Z7411 u24 24),Z2834,Z2834⟩⟩,⟨⟨Z330,Z4330,Z330,Z330⟩,⟨Z1352,Z5644,Z1352,Z1352⟩,⟨(R u43 Z2245 43),(R Z6973 u24 24),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2995,(R Z7574 u24 24),Z2995,Z2995⟩⟩,⟨⟨(R u76 Z607 76),Z4696,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u27 (R u23 Z1590 23) 27),Z5852,(R u27 (R u23 Z1590 23) 27),(R u27 (R u23 Z1590 23) 27)⟩,⟨(R u113 Z2511 113),Z7142,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3203,(R Z7680 u24 24),Z3203,Z3203⟩⟩,⟨⟨(R u84 Z1024 84),Z4885,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1875,Z6538,Z1875,Z1875⟩,⟨(R u84 Z2670 84),(R (R Z7295 u16 16) u24 24),(R u84 Z2670 84),(R u84 Z2670 84)⟩,⟨Z3613,Z7833,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3880,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u27 Z1257 27),Z5468,(R u27 Z1257 27),(R u27 Z1257 27)⟩,⟨(R u102 Z2086 102),(R (R Z6882 u64 64) u128 128),(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨Z2869,Z7434,Z2869,Z2869⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4449,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u27 Z1414 27),Z5768,(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u45 Z2301 45),Z7006,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3042 107),Z7620,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z696,Z4719,Z696,Z696⟩,⟨Z1665,Z5868,Z1665,Z1665⟩,⟨(R u49 Z2529 49),(R Z7174 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R (R Z3261 u111 111) u128 128),(R (R Z7731 u64 64) u128 128),(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩,⟨⟨(R u84 Z1040 84),Z4902,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u109 (R u102 Z1925 102) 109),Z6722,(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨(R u113 Z2719 113),(R Z7321 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1124,(R Z5126 u78 78),Z1124,Z1124⟩,⟨(R u102 Z1990 102),(R Z6765 u16 16),(R u102 Z1990 102),(R u102 Z1990 102)⟩,⟨(R u102 Z2772 102),(R Z7348 u16 16),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R u65 Z226 65),Z4040,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1319,Z5504,Z1319,Z1319⟩,⟨Z2177,(R Z6925 u16 16),Z2177,Z2177⟩,⟨Z2942,(R (R Z7482 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨Z404,Z4570,Z404,Z404⟩,⟨(R u93 (R Z1515 u77 77) 93),Z5788,(R u93 (R Z1515 u77 77) 93),(R u93 (R Z1515 u77 77) 93)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R Z7064 u16 16),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨(R u45 Z3111 45),(R Z7647 u24 24),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4767 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u102 Z1776 102),(R Z6278 u16 16),(R u102 Z1776 102),(R u102 Z1776 102)⟩,⟨(R u113 Z2603 113),(R Z7228 u24 24),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3397,Z7777,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3823,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1142,(R Z5172 u78 78),Z1142,Z1142⟩,⟨Z2038,Z6803,Z2038,Z2038⟩,⟨(R u23 Z2803 23),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u23 Z2803 23),(R u23 Z2803 23)⟩⟩,⟨⟨(R u102 Z277 102),(R Z4168 u78 78),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1340,Z5624,Z1340,Z1340⟩,⟨(R u43 Z2224 43),Z6956,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2983,(R (R Z7538 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨(R u76 Z499 76),Z4652,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R Z1541 u29 29),Z5838,(R Z1541 u29 29),(R Z1541 u29 29)⟩,⟨(R (R Z2484 u111 111) u128 128),(R Z7109 u24 24),(R (R Z2484 u111 111) u128 128),(R (R Z2484 u111 111) u128 128)⟩,⟨Z3178,(R (R (R Z7666 u24 24) u64 64) u128 128),Z3178,Z3178⟩⟩,⟨⟨Z936,Z4863,Z936,Z936⟩,⟨Z1853,(R Z6450 u24 24),Z1853,Z1853⟩,⟨(R Z2652 u20 20),Z7261,(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨Z3536,(R (R Z7807 u64 64) u128 128),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z88,Z3860,Z88,Z88⟩,⟨(R (R u23 Z1172 23) u24 24),(R Z5188 u78 78),(R (R u23 Z1172 23) u24 24),(R (R u23 Z1172 23) u24 24)⟩,⟨Z2068,Z6850,Z2068,Z2068⟩,⟨(R Z2838 u87 87),Z7418,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u79 Z341 79),Z4350,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1356,Z5648,Z1356,Z1356⟩,⟨(R u107 Z2269 107),(R Z6977 u24 24),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2999,Z7593,Z2999,Z2999⟩⟩,⟨⟨(R u76 Z611 76),Z4704,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1625,Z5856,Z1625,Z1625⟩,⟨(R u113 Z2515 113),Z7158,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3207 u128 128),(R (R (R Z7684 u24 24) u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u84 Z1028 84),Z4889,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1880,Z6586,Z1880,Z1880⟩,⟨(R u84 Z2674 84),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u84 Z2674 84),(R u84 Z2674 84)⟩,⟨Z3617,(R (R Z7839 u64 64) u128 128),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3884,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u93 Z1287 93),Z5472,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u102 Z2090 102),Z6888,(R u102 Z2090 102),(R u102 Z2090 102)⟩,⟨Z2879,Z7444,Z2879,Z2879⟩⟩,⟨⟨Z383,Z4455,Z383,Z383⟩,⟨(R (R Z1439 u12 12) u20 20),Z5772,(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R u45 Z2312 45),(R (R Z7021 u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3073 u64 64),(R (R Z7626 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R u79 (R (R Z773 u75 75) u77 77) 79) u111 111),Z4723,(R (R u79 (R (R Z773 u75 75) u77 77) 79) u111 111),(R (R u79 (R (R Z773 u75 75) u77 77) 79) u111 111)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5872,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2549 113),(R Z7178 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3324,Z7737,Z3324,Z3324⟩⟩,⟨⟨(R u93 Z1076 93),(R Z5093 u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u102 Z1970 102),Z6727,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2731,(R Z7327 u16 16),Z2731,Z2731⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3773,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1128,(R Z5152 u78 78),Z1128,Z1128⟩,⟨(R u102 Z1994 102),(R Z6769 u16 16),(R u102 Z1994 102),(R u102 Z1994 102)⟩,⟨(R u102 Z2776 102),(R Z7353 u16 16),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R u65 Z239 65),Z4046,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1323,Z5608,Z1323,Z1323⟩,⟨Z2198,Z6933,Z2198,Z2198⟩,⟨Z2958,(R (R Z7487 u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R u65 Z440 65),Z4576,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1519,Z5803,Z1519,Z1519⟩,⟨(R u109 (R u102 Z2363 102) 109),Z7079,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨(R u109 Z3134 109),(R (R (R Z7651 u24 24) u64 64) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R Z905 u20 20),Z4811,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u43 Z1801 43),Z6298,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2613 113),(R Z7233 u24 24),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3451,Z7783,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3829,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1146,(R Z5176 u78 78),Z1146,Z1146⟩,⟨(R Z2046 u111 111),Z6815,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u23 Z2807 23),(R Z7385 u16 16),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4176 u78 78),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1344,Z5636,Z1344,Z1344⟩,⟨(R u107 Z2229 107),Z6962,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2987,Z7561,Z2987,Z2987⟩⟩,⟨⟨(R Z510 u78 78),Z4668,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1552 93),Z5842,(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨(R u49 Z2491 49),(R Z7114 u24 24),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3182 u64 64),(R (R (R Z7672 u24 24) u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R (R Z988 u87 87) u91 91),Z4867,(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨Z1860,(R Z6470 u24 24),Z1860,Z1860⟩,⟨Z2660,Z7274,Z2660,Z2660⟩,⟨Z3543,(R (R Z7817 u64 64) u128 128),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3864,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1240 84),(R Z5192 u78 78),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u102 Z2077 102),(R (R Z6862 u64 64) u128 128),(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨Z2843,(R Z7425 u24 24),Z2843,Z2843⟩⟩,⟨⟨Z354,Z4360,Z354,Z354⟩,⟨(R u27 Z1362 27),Z5652,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u107 Z2273 107),(R (R (R Z6981 u24 24) u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u43 (R u27 Z3009 27) 43),Z7600,(R u43 (R u27 Z3009 27) 43),(R u43 (R u27 Z3009 27) 43)⟩⟩,⟨⟨(R u76 (R Z615 u75 75) 76),Z4708,(R u76 (R Z615 u75 75) 76),(R u76 (R Z615 u75 75) 76)⟩,⟨(R (R Z1648 u16 16) u64 64),Z5860,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2519 113),Z7163,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3211,Z7695,Z3211,Z3211⟩⟩,⟨⟨(R u84 Z1032 84),Z4893,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1887,(R (R Z6599 u64 64) u128 128),Z1887,Z1887⟩,⟨(R u49 Z2687 49),(R Z7310 u16 16),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3632,(R (R Z7847 u64 64) u128 128),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3970,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1307,Z5491,Z1307,Z1307⟩,⟨Z2095,Z6897,Z2095,Z2095⟩,⟨(R Z2888 u128 128),(R (R Z7452 u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z388,Z4463,Z388,Z388⟩,⟨(R u84 Z1457 84),Z5776,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u109 Z2322 109),(R (R Z7026 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3078 u64 64),(R (R Z7632 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u79 (R u76 Z809 76) 79),Z4730,(R u79 (R u76 Z809 76) 79),(R u79 (R u76 Z809 76) 79)⟩,⟨Z1746,Z6078,Z1746,Z1746⟩,⟨(R u113 Z2553 113),(R Z7186 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3337,(R (R Z7747 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨Z1100,(R Z5098 u78 78),Z1100,Z1100⟩,⟨(R u102 Z1976 102),Z6734,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2749,(R (R Z7332 u16 16) u24 24),Z2749,Z2749⟩,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3733,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1105,(R Z5118 u78 78),Z1105,Z1105⟩,⟨(R u102 Z1983 102),Z6744,(R u102 Z1983 102),(R u102 Z1983 102)⟩,⟨Z2762,(R (R Z7338 u16 16) u24 24),Z2762,Z2762⟩⟩,⟨⟨(R u76 Z185 76),Z4010,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1312,Z5497,Z1312,Z1312⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6917 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u49 Z2902 49),Z7459,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z393,Z4556,Z393,Z393⟩,⟨(R u93 Z1499 93),Z5781,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2330 45),(R (R Z7033 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3100 u128 128),(R Z7638 u24 24),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u76 Z822 76),(R Z4759 u78 78),(R u76 Z822 76),(R u76 Z822 76)⟩,⟨(R u102 Z1769 102),(R Z6170 u16 16),(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R u113 Z2558 113),Z7200,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3372,Z7764,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3799,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1134,(R Z5158 u78 78),Z1134,Z1134⟩,⟨Z2018,(R Z6777 u16 16),Z2018,Z2018⟩,⟨Z2782,(R Z7363 u16 16),Z2782,Z2782⟩⟩,⟨⟨Z261,(R Z4140 u78 78),Z261,Z261⟩,⟨Z1330,Z5614,Z1330,Z1330⟩,⟨Z2204,Z6940,Z2204,Z2204⟩,⟨Z2968,(R Z7509 u24 24),Z2968,Z2968⟩⟩,⟨⟨Z477,Z4585,Z477,Z477⟩,⟨Z1534,Z5810,Z1534,Z1534⟩,⟨(R Z2456 u64 64),(R Z7095 u24 24),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u109 Z3145 109),(R Z7656 u24 24),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u84 Z921 84),Z4834,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u107 Z1828 107),(R (R Z6346 u64 64) u128 128),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2628,Z7239,Z2628,Z2628⟩,⟨Z3489,(R (R Z7790 u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3837,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u23 Z1162 23),(R Z5181 u78 78),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2055,(R Z6824 u24 24),Z2055,Z2055⟩,⟨Z2821,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2821,Z2821⟩⟩,⟨⟨(R u23 Z306 23),(R Z4186 u78 78),(R u23 Z306 23),(R u23 Z306 23)⟩,⟨Z1349,Z5641,Z1349,Z1349⟩,⟨Z2242,(R (R Z6970 u64 64) u128 128),Z2242,Z2242⟩,⟨Z2992,(R Z7571 u24 24),Z2992,Z2992⟩⟩,⟨⟨(R u76 Z604 76),Z4688,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R u27 (R u23 Z1577 23) 27),Z5849,(R u27 (R u23 Z1577 23) 27),(R u27 (R u23 Z1577 23) 27)⟩,⟨(R u113 Z2508 113),Z7138,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3193,(R (R (R Z7677 u24 24) u64 64) u128 128),Z3193,Z3193⟩⟩,⟨⟨(R u84 Z1020 84),Z4875,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1867,Z6518,Z1867,Z1867⟩,⟨Z2665,(R (R Z7292 u64 64) u128 128),Z2665,Z2665⟩,⟨Z3585,(R (R Z7829 u64 64) u128 128),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3875,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨Z1247,Z5464,Z1247,Z1247⟩,⟨Z2082,(R (R Z6877 u64 64) u128 128),Z2082,Z2082⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7430 u24 24),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R Z375 u16 16),Z4432,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u27 Z1385 27),Z5758,(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u107 (R u76 Z2278 76) 107),Z7002,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨(R u107 Z3031 107),(R (R Z7617 u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z693 u16 16),Z4716,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1659,Z5865,Z1659,Z1659⟩,⟨(R u49 Z2526 49),(R (R Z7171 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3252,Z7718,Z3252,Z3252⟩⟩,⟨⟨(R u84 Z1037 84),Z4899,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u45 Z1905 45),Z6717,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2713 113),(R Z7318 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3760,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1115,(R Z5123 u78 78),Z1115,Z1115⟩,⟨(R u102 Z1987 102),Z6760,(R u102 Z1987 102),(R u102 Z1987 102)⟩,⟨Z2769,(R (R (R (R Z7342 u16 16) u24 24) u64 64) u128 128),Z2769,Z2769⟩⟩,⟨⟨(R u1 Z195 1),Z4032,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1316,Z5501,Z1316,Z1316⟩,⟨Z2155,(R Z6921 u16 16),Z2155,Z2155⟩,⟨(R u113 Z2928 113),Z7476,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z399,Z4564,Z399,Z399⟩,⟨(R u93 Z1507 93),Z5785,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u45 Z2336 45),(R Z7054 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3104 u128 128),(R Z7643 u24 24),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4764 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1773,(R (R Z6246 u16 16) u24 24),Z1773,Z1773⟩,⟨(R u49 Z2579 49),Z7223,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3392,Z7774,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3813,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1138,(R Z5162 u78 78),Z1138,Z1138⟩,⟨Z2029,(R (R Z6792 u64 64) u128 128),Z2029,Z2029⟩,⟨(R u23 Z2797 23),(R Z7367 u16 16),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4156 u78 78),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1337,Z5621,Z1337,Z1337⟩,⟨(R u43 Z2213 43),(R Z6947 u24 24),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2976,Z7532,Z2976,Z2976⟩⟩,⟨⟨(R u76 Z488 76),Z4612,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1538,Z5814,Z1538,Z1538⟩,⟨(R (R Z2460 u16 16) u64 64),Z7103,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3158,(R Z7662 u24 24),Z3158,Z3158⟩⟩,⟨⟨Z926,Z4859,Z926,Z926⟩,⟨Z1840,(R (R Z6398 u64 64) u128 128),Z1840,Z1840⟩,⟨Z2645,Z7255,Z2645,Z2645⟩,⟨Z3496,(R (R Z7795 u64 64) u128 128),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u23 Z1166 23),(R Z5185 u78 78),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2059,Z6835,Z2059,Z2059⟩,⟨(R Z2835 u87 87),Z7413,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u79 Z331 79),Z4331,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1353,Z5645,Z1353,Z1353⟩,⟨(R u43 Z2247 43),(R Z6974 u24 24),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2996,(R Z7575 u24 24),Z2996,Z2996⟩⟩,⟨⟨(R u76 Z608 76),Z4698,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u93 (R u79 Z1601 79) 93),Z5853,(R u93 (R u79 Z1601 79) 93),(R u93 (R u79 Z1601 79) 93)⟩,⟨(R u113 Z2512 113),Z7143,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3204,(R (R (R Z7681 u24 24) u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨(R u84 Z1025 84),Z4886,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1876,Z6554,Z1876,Z1876⟩,⟨Z2671,(R Z7298 u16 16),Z2671,Z2671⟩,⟨Z3614,Z7835,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3881,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u27 Z1258 27),Z5469,(R u27 Z1258 27),(R u27 Z1258 27)⟩,⟨(R u102 Z2087 102),(R (R Z6883 u64 64) u128 128),(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨Z2870,Z7435,Z2870,Z2870⟩⟩,⟨⟨Z380,Z4450,Z380,Z380⟩,⟨(R u27 Z1417 27),Z5769,(R u27 Z1417 27),(R u27 Z1417 27)⟩,⟨(R u45 Z2309 45),(R (R Z7008 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3047 u91 91),(R (R Z7622 u64 64) u128 128),(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨(R Z697 u16 16),Z4720,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1678,Z5869,Z1678,Z1678⟩,⟨(R u49 Z2530 49),(R Z7175 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R (R Z3262 u111 111) u128 128),(R (R Z7732 u64 64) u128 128),(R (R Z3262 u111 111) u128 128),(R (R Z3262 u111 111) u128 128)⟩⟩,⟨⟨(R u84 Z1041 84),Z4903,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u109 Z1930 109),Z6724,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2720 113),(R Z7322 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3764,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1125,(R Z5148 u78 78),Z1125,Z1125⟩,⟨(R u102 Z1991 102),(R Z6766 u16 16),(R u102 Z1991 102),(R u102 Z1991 102)⟩,⟨Z2773,(R Z7349 u16 16),Z2773,Z2773⟩⟩,⟨⟨(R u65 Z227 65),Z4042,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1320,Z5506,Z1320,Z1320⟩,⟨Z2178,(R Z6927 u16 16),Z2178,Z2178⟩,⟨Z2946,Z7483,Z2946,Z2946⟩⟩,⟨⟨Z405,Z4572,Z405,Z405⟩,⟨(R u93 (R Z1516 u77 77) 93),Z5800,(R u93 (R Z1516 u77 77) 93),(R u93 (R Z1516 u77 77) 93)⟩,⟨(R u109 Z2358 109),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u45 Z3113 45),(R Z7648 u24 24),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4800,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1781,(R Z6282 u16 16),Z1781,Z1781⟩,⟨(R u113 Z2604 113),(R Z7229 u24 24),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3399,Z7778,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3826,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1143,(R Z5173 u78 78),Z1143,Z1143⟩,⟨Z2041,(R Z6806 u24 24),Z2041,Z2041⟩,⟨Z2804,(R Z7379 u16 16),Z2804,Z2804⟩⟩,⟨⟨(R u102 Z283 102),(R Z4170 u78 78),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1341,Z5632,Z1341,Z1341⟩,⟨(R u43 Z2225 43),(R (R Z6958 u64 64) u128 128),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2984,(R (R Z7556 u64 64) u128 128),Z2984,Z2984⟩⟩,⟨⟨(R u76 Z500 76),Z4654,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1546 93),Z5839,(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨(R (R Z2485 u111 111) u128 128),(R Z7111 u24 24),(R (R Z2485 u111 111) u128 128),(R (R Z2485 u111 111) u128 128)⟩,⟨(R Z3179 u64 64),(R Z7667 u24 24),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u27 (R u23 Z953 23) 27),Z4864,(R u27 (R u23 Z953 23) 27),(R u27 (R u23 Z953 23) 27)⟩,⟨Z1856,(R Z6454 u24 24),Z1856,Z1856⟩,⟨(R Z2653 u20 20),Z7263,(R Z2653 u20 20),(R Z2653 u20 20)⟩,⟨Z3538,(R (R Z7811 u64 64) u128 128),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3861,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R u23 Z1173 23) u24 24),(R Z5189 u78 78),(R (R u23 Z1173 23) u24 24),(R (R u23 Z1173 23) u24 24)⟩,⟨Z2069,Z6851,Z2069,Z2069⟩,⟨(R Z2839 u87 87),Z7419,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u79 Z344 79),Z4351,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1357,Z5649,Z1357,Z1357⟩,⟨(R u107 Z2270 107),(R Z6978 u24 24),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u43 Z3002 43),(R (R Z7596 u64 64) u128 128),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u76 (R Z612 u75 75) 76),Z4705,(R u76 (R Z612 u75 75) 76),(R u76 (R Z612 u75 75) 76)⟩,⟨Z1626,Z5857,Z1626,Z1626⟩,⟨(R u113 Z2516 113),Z7159,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3208 u128 128),(R (R (R Z7686 u24 24) u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u84 Z1029 84),Z4890,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1884,Z6590,Z1884,Z1884⟩,⟨Z2675,(R Z7307 u16 16),Z2675,Z2675⟩,⟨Z3618,(R (R Z7841 u64 64) u128 128),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3885,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1290,Z5478,Z1290,Z1290⟩,⟨(R u102 Z2091 102),(R Z6889 u24 24),(R u102 Z2091 102),(R u102 Z2091 102)⟩,⟨Z2882,Z7445,Z2882,Z2882⟩⟩,⟨⟨Z385,Z4458,Z385,Z385⟩,⟨(R u84 (R u76 Z1453 76) 84),Z5773,(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨(R u109 Z2314 109),Z7022,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3074 u64 64),Z7627,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R u79 (R Z775 u75 75) 79) u111 111),Z4724,(R (R u79 (R Z775 u75 75) 79) u111 111),(R (R u79 (R Z775 u75 75) 79) u111 111)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6046,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2550 113),(R Z7179 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3325,Z7739,Z3325,Z3325⟩⟩,⟨⟨(R u93 Z1077 93),(R Z5095 u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u102 Z1972 102),Z6728,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2734,(R Z7328 u16 16),Z2734,Z2734⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3774,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1129,(R Z5153 u78 78),Z1129,Z1129⟩,⟨(R u102 Z1995 102),(R Z6770 u16 16),(R u102 Z1995 102),(R u102 Z1995 102)⟩,⟨(R u102 Z2777 102),(R Z7356 u16 16),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨(R Z244 u77 77),Z4048,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1324,Z5610,Z1324,Z1324⟩,⟨Z2200,(R Z6934 u24 24),Z2200,Z2200⟩,⟨Z2959,(R (R Z7488 u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨(R (R Z455 u75 75) u77 77),Z4578,(R (R Z455 u75 75) u77 77),(R (R Z455 u75 75) u77 77)⟩,⟨Z1530,Z5804,Z1530,Z1530⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7083 u24 24),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u109 Z3137 109),(R Z7652 u24 24),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z906 u20 20),Z4812,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u107 Z1815 107),(R Z6302 u24 24),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2614 113),(R Z7234 u24 24),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3452,Z7784,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3830,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1147,(R Z5177 u78 78),Z1147,Z1147⟩,⟨(R Z2047 u111 111),(R (R Z6817 u64 64) u128 128),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2815,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R u102 Z292 102),(R Z4178 u78 78),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1345,Z5637,Z1345,Z1345⟩,⟨(R u107 Z2232 107),Z6965,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2988,(R (R Z7566 u64 64) u128 128),Z2988,Z2988⟩⟩,⟨⟨(R u43 (R u27 Z528 27) 43),Z4672,(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,⟨(R u93 Z1554 93),Z5844,(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u49 Z2496 49),(R Z7115 u24 24),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3183,(R Z7673 u24 24),Z3183,Z3183⟩⟩,⟨⟨(R u84 Z1016 84),Z4870,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1862,(R Z6474 u24 24),Z1862,Z1862⟩,⟨(R u84 Z2661 84),Z7278,(R u84 Z2661 84),(R u84 Z2661 84)⟩,⟨Z3553,Z7819,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3866,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1243,Z5433,Z1243,Z1243⟩,⟨(R u102 Z2078 102),(R (R Z6868 u64 64) u128 128),(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨Z2846,(R Z7426 u24 24),Z2846,Z2846⟩⟩,⟨⟨Z357,Z4362,Z357,Z357⟩,⟨(R u27 Z1363 27),Z5754,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u107 Z2274 107),Z6995,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u43 Z3011 43),Z7601,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u76 (R Z616 u75 75) 76),Z4712,(R u76 (R Z616 u75 75) 76),(R u76 (R Z616 u75 75) 76)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),Z5861,(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2521 113),Z7164,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3232 u64 64),(R (R Z7696 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u84 Z1033 84),Z4894,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1888,(R (R Z6698 u64 64) u128 128),Z1888,Z1888⟩,⟨(R u49 Z2688 49),(R Z7311 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3633,(R (R Z7848 u64 64) u128 128),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z3978 u78 78),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1308,Z5492,Z1308,Z1308⟩,⟨Z2100,Z6898,Z2100,Z2100⟩,⟨Z2889,Z7454,Z2889,Z2889⟩⟩,⟨⟨Z389,Z4464,Z389,Z389⟩,⟨(R u84 (R u76 Z1459 76) 84),Z5777,(R u84 (R u76 Z1459 76) 84),(R u84 (R u76 Z1459 76) 84)⟩,⟨(R u109 Z2323 109),Z7027,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3080,(R Z7633 u24 24),Z3080,Z3080⟩⟩,⟨⟨(R u79 (R u76 Z810 76) 79),Z4732,(R u79 (R u76 Z810 76) 79),(R u79 (R u76 Z810 76) 79)⟩,⟨(R Z1754 u38 38),(R (R Z6098 u64 64) u128 128),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u113 Z2554 113),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3351,(R (R Z7753 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨Z1101,(R Z5099 u78 78),Z1101,Z1101⟩,⟨(R u102 Z1979 102),Z6735,(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨Z2756,(R (R Z7333 u16 16) u24 24),Z2756,Z2756⟩,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3756,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1112,(R Z5120 u78 78),Z1112,Z1112⟩,⟨(R u102 Z1984 102),Z6745,(R u102 Z1984 102),(R u102 Z1984 102)⟩,⟨(R u102 Z2763 102),(R (R Z7339 u16 16) u24 24),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R u84 Z186 84),Z4011,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1313,Z5498,Z1313,Z1313⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6918 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2916,(R (R Z7460 u64 64) u128 128),Z2916,Z2916⟩⟩,⟨⟨Z394,Z4561,Z394,Z394⟩,⟨(R u93 Z1501 93),Z5782,(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u45 Z2332 45),(R (R Z7035 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3101 u128 128),(R Z7639 u24 24),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4761 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u102 Z1770 102),(R (R Z6230 u64 64) u128 128),(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨Z2574,(R (R Z7201 u64 64) u128 128),Z2574,Z2574⟩,⟨Z3373,(R (R Z7765 u64 64) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3800,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1135,(R Z5159 u78 78),Z1135,Z1135⟩,⟨Z2020,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2020,Z2020⟩,⟨Z2787,(R Z7364 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R Z269 u38 38),(R Z4150 u78 78),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1333,Z5615,Z1333,Z1333⟩,⟨Z2205,Z6942,Z2205,Z2205⟩,⟨Z2972,(R (R (R Z7511 u24 24) u64 64) u128 128),Z2972,Z2972⟩⟩,⟨⟨Z478,Z4586,Z478,Z478⟩,⟨Z1535,Z5811,Z1535,Z1535⟩,⟨(R Z2457 u16 16),Z7098,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7657 u24 24),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u84 Z922 84),Z4835,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u107 Z1830 107),(R Z6354 u24 24),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2636,Z7246,Z2636,Z2636⟩,⟨Z3491,Z7791,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3842,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u23 Z1163 23),(R Z5182 u78 78),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2056,(R Z6825 u24 24),Z2056,Z2056⟩,⟨Z2827,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2827,Z2827⟩⟩,⟨⟨(R u23 Z310 23),(R Z4188 u78 78),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1350,Z5642,Z1350,Z1350⟩,⟨(R u43 Z2243 43),(R Z6971 u24 24),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2993,(R Z7572 u24 24),Z2993,Z2993⟩⟩,⟨⟨(R u76 Z605 76),Z4692,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u27 Z1579 27),Z5850,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u113 Z2509 113),Z7139,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3201,(R Z7678 u24 24),Z3201,Z3201⟩⟩,⟨⟨(R u84 Z1021 84),Z4883,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1869,(R (R Z6530 u64 64) u128 128),Z1869,Z1869⟩,⟨(R u84 Z2667 84),(R Z7293 u16 16),(R u84 Z2667 84),(R u84 Z2667 84)⟩,⟨Z3598,(R (R Z7831 u64 64) u128 128),Z3598,Z3598⟩⟩⟩,⟨⟨⟨Z141,Z3876,Z141,Z141⟩,⟨(R Z1251 u87 87),Z5466,(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2083,Z6878,Z2083,Z2083⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7431 u24 24),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4444,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u27 Z1386 27),Z5759,(R u27 Z1386 27),(R u27 Z1386 27)⟩,⟨(R u45 Z2299 45),Z7003,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u107 Z3033 107),Z7618,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z694 u16 16),Z4717,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1662,Z5866,Z1662,Z1662⟩,⟨(R u49 Z2527 49),(R (R Z7172 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R (R Z3258 u111 111) u128 128),(R (R Z7722 u64 64) u128 128),(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨(R u84 Z1038 84),Z4900,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u109 (R u102 Z1918 102) 109),Z6718,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨(R u113 Z2714 113),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3761,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1122,(R Z5124 u78 78),Z1122,Z1122⟩,⟨(R u102 Z1988 102),(R (R Z6763 u64 64) u128 128),(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨(R u102 Z2770 102),(R Z7344 u16 16),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u1 Z200 1),Z4034,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1317,Z5502,Z1317,Z1317⟩,⟨Z2175,(R Z6922 u16 16),Z2175,Z2175⟩,⟨(R u113 Z2934 113),(R (R Z7478 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z401,Z4566,Z401,Z401⟩,⟨(R u93 Z1510 93),Z5786,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u45 Z2339 45),(R (R Z7056 u16 16) u24 24),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3105,(R Z7644 u24 24),Z3105,Z3105⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4765 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u102 Z1774 102),(R Z6250 u16 16),(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u49 Z2588 49),(R (R Z7226 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3393,(R (R Z7775 u64 64) u128 128),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3816,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1139,(R Z5163 u78 78),Z1139,Z1139⟩,⟨Z2032,Z6793,Z2032,Z2032⟩,⟨Z2801,(R Z7368 u16 16),Z2801,Z2801⟩⟩,⟨⟨(R Z273 u38 38),(R Z4164 u78 78),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1338,Z5622,Z1338,Z1338⟩,⟨(R u43 Z2214 43),Z6950,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2978,Z7533,Z2978,Z2978⟩⟩,⟨⟨(R u76 Z489 76),Z4618,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1539,Z5815,Z1539,Z1539⟩,⟨(R (R Z2482 u111 111) u128 128),Z7104,(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩,⟨Z3165,(R Z7663 u24 24),Z3165,Z3165⟩⟩,⟨⟨Z927,Z4861,Z927,Z927⟩,⟨Z1849,Z6434,Z1849,Z1849⟩,⟨(R Z2650 u20 20),(R (R Z7256 u64 64) u128 128),(R Z2650 u20 20),(R Z2650 u20 20)⟩,⟨Z3517,(R (R Z7796 u64 64) u128 128),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3858,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u23 Z1167 23),(R Z5186 u78 78),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2066,Z6840,Z2066,Z2066⟩,⟨(R Z2836 u87 87),Z7414,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z333,Z4332,Z333,Z333⟩,⟨Z1354,Z5646,Z1354,Z1354⟩,⟨(R u43 Z2248 43),(R Z6975 u24 24),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2997,(R Z7576 u24 24),Z2997,Z2997⟩⟩,⟨⟨(R u76 Z609 76),Z4700,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R u93 Z1602 93),Z5854,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u113 Z2513 113),(R (R Z7144 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3205 u128 128),(R Z7682 u24 24),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u84 Z1026 84),Z4887,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1877,(R (R Z6566 u64 64) u128 128),Z1877,Z1877⟩,⟨(R u84 Z2672 84),(R Z7300 u16 16),(R u84 Z2672 84),(R u84 Z2672 84)⟩,⟨Z3615,(R (R Z7836 u64 64) u128 128),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3882,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R Z1279 u29 29),Z5470,(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u102 Z2088 102),Z6886,(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨Z2873,Z7442,Z2873,Z2873⟩⟩,⟨⟨Z381,Z4452,Z381,Z381⟩,⟨(R u27 Z1420 27),Z5770,(R u27 Z1420 27),(R u27 Z1420 27)⟩,⟨(R u45 Z2310 45),(R (R Z7015 u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3052,Z7623,Z3052,Z3052⟩⟩,⟨⟨(R u79 Z758 79),Z4721,(R u79 Z758 79),(R u79 Z758 79)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5870,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2531 49),(R (R Z7176 u16 16) u24 24),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R Z3263 u111 111),Z7733,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z1042,(R Z5089 u78 78),Z1042,Z1042⟩,⟨(R u109 Z1931 109),Z6725,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2725 113),(R Z7323 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3765,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1126,(R Z5150 u78 78),Z1126,Z1126⟩,⟨(R u102 Z1992 102),(R (R Z6767 u16 16) u24 24),(R u102 Z1992 102),(R u102 Z1992 102)⟩,⟨(R u102 Z2774 102),(R Z7351 u16 16),(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨(R u65 Z232 65),Z4044,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1321,Z5507,Z1321,Z1321⟩,⟨Z2180,(R Z6928 u16 16),Z2180,Z2180⟩,⟨Z2947,Z7484,Z2947,Z2947⟩⟩,⟨⟨(R u1 Z414 1),Z4574,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 (R Z1517 u77 77) 93),Z5801,(R u93 (R Z1517 u77 77) 93),(R u93 (R Z1517 u77 77) 93)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R Z7070 u24 24),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨(R u45 Z3117 45),(R Z7649 u24 24),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z883,Z4803,Z883,Z883⟩,⟨Z1784,(R Z6286 u16 16),Z1784,Z1784⟩,⟨(R u113 Z2605 113),(R Z7230 u24 24),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3410,(R (R Z7781 u64 64) u128 128),Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3827,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1144,(R Z5174 u78 78),Z1144,Z1144⟩,⟨(R Z2043 u111 111),Z6809,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u23 Z2805 23),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨Z285,(R Z4172 u78 78),Z285,Z285⟩,⟨Z1342,Z5633,Z1342,Z1342⟩,⟨(R u107 Z2226 107),(R Z6959 u24 24),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2985,Z7557,Z2985,Z2985⟩⟩,⟨⟨(R u76 Z501 76),Z4656,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1549 93),Z5840,(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R (R Z2486 u111 111) u128 128),(R Z7112 u24 24),(R (R Z2486 u111 111) u128 128),(R (R Z2486 u111 111) u128 128)⟩,⟨(R Z3180 u64 64),(R Z7668 u24 24),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u27 (R u23 Z954 23) 27),Z4865,(R u27 (R u23 Z954 23) 27),(R u27 (R u23 Z954 23) 27)⟩,⟨Z1858,(R Z6458 u24 24),Z1858,Z1858⟩,⟨(R Z2654 u20 20),(R (R Z7264 u64 64) u128 128),(R Z2654 u20 20),(R Z2654 u20 20)⟩,⟨Z3540,(R (R Z7814 u64 64) u128 128),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3862,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1238 84),(R Z5190 u78 78),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R Z2072 u38 38),Z6853,(R Z2072 u38 38),(R Z2072 u38 38)⟩,⟨Z2840,Z7420,Z2840,Z2840⟩⟩,⟨⟨(R Z349 u87 87),Z4352,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1358,Z5650,Z1358,Z1358⟩,⟨(R u107 Z2271 107),(R Z6979 u24 24),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u43 Z3005 43),Z7598,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u76 (R Z613 u75 75) 76),Z4706,(R u76 (R Z613 u75 75) 76),(R u76 (R Z613 u75 75) 76)⟩,⟨(R (R Z1646 u16 16) u24 24),Z5858,(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,⟨(R u113 Z2517 113),Z7160,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3209,(R (R (R Z7687 u24 24) u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨(R u84 Z1030 84),Z4891,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1885,(R (R Z6597 u64 64) u128 128),Z1885,Z1885⟩,⟨(R u49 Z2682 49),(R (R Z7308 u16 16) u24 24),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3619,(R (R Z7842 u64 64) u128 128),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z175 76) 84),Z3886,(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨(R u93 Z1299 93),Z5479,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2093,Z6892,Z2093,Z2093⟩,⟨Z2885,Z7449,Z2885,Z2885⟩⟩,⟨⟨Z386,Z4461,Z386,Z386⟩,⟨(R u84 Z1454 84),Z5774,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u109 Z2315 109),Z7023,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3075 u64 64),(R (R Z7629 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R u79 (R (R Z776 u75 75) u77 77) 79) u111 111),Z4726,(R (R u79 (R (R Z776 u75 75) u77 77) 79) u111 111),(R (R u79 (R (R Z776 u75 75) u77 77) 79) u111 111)⟩,⟨Z1731,(R Z6054 u24 24),Z1731,Z1731⟩,⟨(R u113 Z2551 113),(R Z7184 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3327,(R (R Z7740 u64 64) u128 128),Z3327,Z3327⟩⟩,⟨⟨(R Z1091 u87 87),(R Z5096 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u102 Z1973 102),(R (R Z6730 u64 64) u128 128),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2736,(R Z7330 u16 16),Z2736,Z2736⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3793,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1131,(R Z5154 u78 78),Z1131,Z1131⟩,⟨Z1996,(R Z6773 u16 16),Z1996,Z1996⟩,⟨Z2778,(R Z7357 u16 16),Z2778,Z2778⟩⟩,⟨⟨Z247,(R Z4130 u78 78),Z247,Z247⟩,⟨Z1325,Z5611,Z1325,Z1325⟩,⟨Z2201,Z6936,Z2201,Z2201⟩,⟨Z2962,(R Z7489 u24 24),Z2962,Z2962⟩⟩,⟨⟨Z459,Z4580,Z459,Z459⟩,⟨Z1531,Z5805,Z1531,Z1531⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7090,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u109 Z3139 109),(R Z7653 u24 24),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R Z907 u20 20),Z4828,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u107 Z1818 107),Z6314,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2616 113),(R Z7236 u24 24),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3454,(R (R Z7786 u64 64) u128 128),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3831,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u23 Z1159 23),(R Z5178 u78 78),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R Z2048 u111 111),(R Z6818 u24 24),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2816,(R Z7388 u16 16),Z2816,Z2816⟩⟩,⟨⟨(R Z294 u78 78),(R Z4180 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1346,Z5638,Z1346,Z1346⟩,⟨(R u107 Z2233 107),Z6966,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2989,(R Z7567 u24 24),Z2989,Z2989⟩⟩,⟨⟨(R u43 (R u27 Z532 27) 43),Z4676,(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨Z1563,Z5845,Z1563,Z1563⟩,⟨(R u49 Z2505 49),(R (R (R Z7117 u24 24) u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3184 u64 64),(R Z7674 u24 24),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R u84 Z1017 84),Z4872,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1863,(R Z6478 u24 24),Z1863,Z1863⟩,⟨Z2662,(R (R Z7282 u64 64) u128 128),Z2662,Z2662⟩,⟨Z3564,Z7821,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3868,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1244 84),Z5438,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R u102 Z2079 102),Z6870,(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨Z2852,(R Z7427 u24 24),Z2852,Z2852⟩⟩,⟨⟨Z360,Z4364,Z360,Z360⟩,⟨(R u27 Z1365 27),Z5755,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u107 (R u76 Z2275 76) 107),Z6997,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨(R u43 Z3016 43),Z7603,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u45 Z625 45),Z4713,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z5862,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2523 49),(R (R Z7166 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3234 u64 64),Z7703,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u84 Z1034 84),Z4895,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1889,(R (R Z6706 u64 64) u128 128),Z1889,Z1889⟩,⟨(R u49 Z2694 49),(R Z7314 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3635,(R (R Z7850 u64 64) u128 128),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R Z3980 u78 78),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1309,Z5494,Z1309,Z1309⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6900 u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2890 u128 128),Z7455,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z390,Z4466,Z390,Z390⟩,⟨(R u93 Z1493 93),Z5778,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2325 109),Z7028,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3082,(R Z7634 u24 24),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z811 79),(R Z4753 u78 78),(R u79 Z811 79),(R u79 Z811 79)⟩,⟨Z1755,(R Z6106 u16 16),Z1755,Z1755⟩,⟨(R u113 Z2555 113),Z7191,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3352,Z7757,Z3352,Z3352⟩⟩,⟨⟨Z1102,(R Z5100 u78 78),Z1102,Z1102⟩,⟨(R u102 Z1980 102),(R Z6736 u24 24),(R u102 Z1980 102),(R u102 Z1980 102)⟩,⟨(R Z2757 u38 38),(R (R Z7334 u16 16) u24 24),(R Z2757 u38 38),(R Z2757 u38 38)⟩,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3758,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1113,(R Z5121 u78 78),Z1113,Z1113⟩,⟨(R u102 Z1985 102),(R Z6748 u16 16),(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨Z2764,(R (R Z7340 u16 16) u24 24),Z2764,Z2764⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z4012,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨Z1314,Z5499,Z1314,Z1314⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6919 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2921 113),(R (R Z7467 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z395,Z4562,Z395,Z395⟩,⟨(R u93 Z1503 93),Z5783,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u45 Z2333 45),(R (R Z7036 u64 64) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3102,(R Z7641 u24 24),Z3102,Z3102⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4762 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1771,(R Z6234 u16 16),Z1771,Z1771⟩,⟨Z2575,(R Z7215 u24 24),Z2575,Z2575⟩,⟨Z3375,(R (R Z7767 u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z35,Z3810,Z35,Z35⟩,⟨Z1136,(R Z5160 u78 78),Z1136,Z1136⟩,⟨Z2021,Z6784,Z2021,Z2021⟩,⟨Z2795,(R Z7365 u16 16),Z2795,Z2795⟩⟩,⟨⟨(R Z270 u38 38),(R Z4152 u78 78),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1334,Z5616,Z1334,Z1334⟩,⟨Z2206,Z6943,Z2206,Z2206⟩,⟨Z2973,Z7523,Z2973,Z2973⟩⟩,⟨⟨(R Z480 u12 12),Z4587,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1536,Z5812,Z1536,Z1536⟩,⟨(R (R Z2458 u16 16) u64 64),Z7101,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7658 u24 24),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u84 Z923 84),Z4836,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1833,Z6366,Z1833,Z1833⟩,⟨Z2639,(R (R Z7247 u64 64) u128 128),Z2639,Z2639⟩,⟨Z3493,Z7792,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3843,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u23 Z1164 23),(R Z5183 u78 78),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2057,(R Z6826 u24 24),Z2057,Z2057⟩,⟨Z2830,Z7402,Z2830,Z2830⟩⟩,⟨⟨(R u79 Z328 79),Z4329,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1351,Z5643,Z1351,Z1351⟩,⟨(R u43 Z2244 43),(R Z6972 u24 24),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2994,(R Z7573 u24 24),Z2994,Z2994⟩⟩,⟨⟨(R u76 Z606 76),Z4694,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u23 Z1581 23),Z5851,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u113 Z2510 113),Z7140,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3202,(R Z7679 u24 24),Z3202,Z3202⟩⟩,⟨⟨(R u84 Z1022 84),Z4884,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1874,Z6534,Z1874,Z1874⟩,⟨(R u84 Z2669 84),(R Z7294 u16 16),(R u84 Z2669 84),(R u84 Z2669 84)⟩,⟨Z3602,(R (R Z7832 u64 64) u128 128),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3878,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1254,Z5467,Z1254,Z1254⟩,⟨Z2085,(R (R Z6880 u64 64) u128 128),Z2085,Z2085⟩,⟨Z2867,(R (R (R Z7433 u24 24) u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4446,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1413,Z5760,Z1413,Z1413⟩,⟨(R u45 Z2300 45),Z7005,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u107 Z3037 107),Z7619,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z695 u16 16),Z4718,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1663,Z5867,Z1663,Z1663⟩,⟨(R u49 Z2528 49),(R Z7173 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R (R Z3260 u111 111) u128 128),(R (R Z7726 u64 64) u128 128),(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨(R u84 Z1039 84),Z4901,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u109 (R u102 Z1924 102) 109),(R Z6719 u24 24),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨(R u113 Z2718 113),(R (R Z7320 u16 16) u24 24),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3762,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1123,(R Z5125 u78 78),Z1123,Z1123⟩,⟨(R u102 Z1989 102),(R Z6764 u16 16),(R u102 Z1989 102),(R u102 Z1989 102)⟩,⟨Z2771,(R Z7347 u16 16),Z2771,Z2771⟩⟩,⟨⟨(R u65 Z221 65),Z4036,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1318,Z5503,Z1318,Z1318⟩,⟨Z2176,(R Z6923 u16 16),Z2176,Z2176⟩,⟨(R u113 Z2937 113),Z7479,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z402,Z4568,Z402,Z402⟩,⟨(R u93 (R Z1513 u77 77) 93),Z5787,(R u93 (R Z1513 u77 77) 93),(R u93 (R Z1513 u77 77) 93)⟩,⟨(R u109 Z2356 109),(R Z7059 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u45 Z3108 45),(R Z7646 u24 24),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4766 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u102 Z1775 102),(R Z6258 u16 16),(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R u113 Z2602 113),(R Z7227 u24 24),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3395,Z7776,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3817,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1140,(R Z5164 u78 78),Z1140,Z1140⟩,⟨Z2035,Z6797,Z2035,Z2035⟩,⟨(R u23 Z2802 23),(R (R (R Z7369 u16 16) u64 64) u128 128),(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨Z276,(R Z4166 u78 78),Z276,Z276⟩,⟨Z1339,Z5623,Z1339,Z1339⟩,⟨(R u43 Z2222 43),Z6954,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2979,Z7534,Z2979,Z2979⟩⟩,⟨⟨Z495,Z4620,Z495,Z495⟩,⟨(R Z1540 u29 29),Z5816,(R Z1540 u29 29),(R Z1540 u29 29)⟩,⟨(R Z2483 u111 111),(R Z7108 u24 24),(R Z2483 u111 111),(R Z2483 u111 111)⟩,⟨Z3176,(R Z7665 u24 24),Z3176,Z3176⟩⟩,⟨⟨Z934,Z4862,Z934,Z934⟩,⟨Z1850,(R (R Z6446 u64 64) u128 128),Z1850,Z1850⟩,⟨(R Z2651 u20 20),Z7257,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3524,Z7805,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z87,Z3859,Z87,Z87⟩,⟨(R (R u23 Z1170 23) u24 24),(R Z5187 u78 78),(R (R u23 Z1170 23) u24 24),(R (R u23 Z1170 23) u24 24)⟩,⟨Z2067,Z6849,Z2067,Z2067⟩,⟨(R Z2837 u87 87),Z7417,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u79 Z335 79),Z4349,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1355,Z5647,Z1355,Z1355⟩,⟨(R u43 Z2250 43),(R Z6976 u24 24),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2998,(R (R (R Z7577 u24 24) u64 64) u128 128),Z2998,Z2998⟩⟩,⟨⟨(R u76 Z610 76),Z4702,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R u93 (R u79 Z1614 79) 93),Z5855,(R u93 (R u79 Z1614 79) 93),(R u93 (R u79 Z1614 79) 93)⟩,⟨(R u113 Z2514 113),Z7155,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3206 u128 128),(R Z7683 u24 24),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u84 Z1027 84),Z4888,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1879,Z6570,Z1879,Z1879⟩,⟨(R u84 Z2673 84),(R Z7303 u16 16),(R u84 Z2673 84),(R u84 Z2673 84)⟩,⟨Z3616,Z7837,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z3883,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨(R u93 Z1286 93),Z5471,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u102 Z2089 102),Z6887,(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨Z2876,(R (R Z7443 u64 64) u128 128),Z2876,Z2876⟩⟩,⟨⟨Z382,Z4453,Z382,Z382⟩,⟨Z1426,Z5771,Z1426,Z1426⟩,⟨(R u45 Z2311 45),Z7016,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3067,Z7624,Z3067,Z3067⟩⟩,⟨⟨(R (R u79 (R (R Z772 u75 75) u77 77) 79) u111 111),Z4722,(R (R u79 (R (R Z772 u75 75) u77 77) 79) u111 111),(R (R u79 (R (R Z772 u75 75) u77 77) 79) u111 111)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5871,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2532 49),(R Z7177 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3317,Z7735,Z3317,Z3317⟩⟩,⟨⟨(R Z1067 u29 29),(R Z5092 u78 78),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R u109 Z1936 109),Z6726,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2726 113),(R Z7325 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3767,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1127,(R Z5151 u78 78),Z1127,Z1127⟩,⟨(R u102 Z1993 102),(R Z6768 u16 16),(R u102 Z1993 102),(R u102 Z1993 102)⟩,⟨Z2775,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z233 65),Z4045,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1322,Z5508,Z1322,Z1322⟩,⟨Z2195,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2195,Z2195⟩,⟨Z2952,(R (R Z7485 u64 64) u128 128),Z2952,Z2952⟩⟩,⟨⟨Z429,Z4575,Z429,Z429⟩,⟨(R u93 (R Z1518 u77 77) 93),Z5802,(R u93 (R Z1518 u77 77) 93),(R u93 (R Z1518 u77 77) 93)⟩,⟨(R u109 Z2361 109),Z7073,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u45 Z3119 45),(R Z7650 u24 24),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R Z904 u20 20),Z4809,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u43 Z1789 43),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2612 113),(R Z7231 u24 24),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3417,Z7782,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3828,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1145,(R Z5175 u78 78),Z1145,Z1145⟩,⟨(R Z2044 u111 111),Z6812,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u23 Z2806 23),(R Z7384 u16 16),(R u23 Z2806 23),(R u23 Z2806 23)⟩⟩,⟨⟨(R u102 Z286 102),(R Z4174 u78 78),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1343,Z5635,Z1343,Z1343⟩,⟨(R u107 Z2228 107),Z6961,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2986,Z7558,Z2986,Z2986⟩⟩,⟨⟨Z505,Z4664,Z505,Z505⟩,⟨(R u93 Z1550 93),Z5841,(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R u49 Z2490 49),(R Z7113 u24 24),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3181 u64 64),(R Z7669 u24 24),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u84 Z972 84),Z4866,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1859,(R Z6466 u24 24),Z1859,Z1859⟩,⟨Z2659,(R (R Z7271 u64 64) u128 128),Z2659,Z2659⟩,⟨Z3542,(R (R Z7816 u64 64) u128 128),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3863,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1239 84),(R Z5191 u78 78),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u102 Z2076 102),(R (R Z6855 u64 64) u128 128),(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨Z2841,(R (R Z7422 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨Z353,Z4356,Z353,Z353⟩,⟨Z1359,Z5651,Z1359,Z1359⟩,⟨(R u107 (R u76 Z2272 76) 107),(R Z6980 u24 24),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨(R u43 Z3007 43),Z7599,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u76 (R Z614 u75 75) 76),Z4707,(R u76 (R Z614 u75 75) 76),(R u76 (R Z614 u75 75) 76)⟩,⟨(R (R Z1647 u24 24) u64 64),Z5859,(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,⟨(R u113 Z2518 113),(R (R Z7162 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3210 u128 128),Z7688,(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨(R u84 Z1031 84),Z4892,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1886,(R (R Z6598 u64 64) u128 128),Z1886,Z1886⟩,⟨(R u49 Z2686 49),(R Z7309 u16 16),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3620,(R (R Z7845 u64 64) u128 128),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3934,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R Z1304 u91 91),Z5489,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2094,Z6896,Z2094,Z2094⟩,⟨(R Z2887 u128 128),Z7451,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z387,Z4462,Z387,Z387⟩,⟨(R u76 Z1455 76),Z5775,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u109 Z2316 109),Z7024,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3077 u64 64),(R (R Z7631 u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u79 (R u76 Z808 76) 79),Z4728,(R u79 (R u76 Z808 76) 79),(R u79 (R u76 Z808 76) 79)⟩,⟨Z1745,Z6058,Z1745,Z1745⟩,⟨(R u113 Z2552 113),(R Z7185 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3328,Z7744,Z3328,Z3328⟩⟩,⟨⟨Z1095,(R Z5097 u78 78),Z1095,Z1095⟩,⟨(R u102 Z1975 102),(R Z6732 u16 16),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2745,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2745,Z2745⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3794,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1132,(R Z5155 u78 78),Z1132,Z1132⟩,⟨Z2006,(R Z6774 u16 16),Z2006,Z2006⟩,⟨(R u102 Z2779 102),(R Z7360 u16 16),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z249,(R Z4132 u78 78),Z249,Z249⟩,⟨Z1326,Z5612,Z1326,Z1326⟩,⟨Z2202,Z6937,Z2202,Z2202⟩,⟨Z2963,Z7492,Z2963,Z2963⟩⟩,⟨⟨Z465,Z4582,Z465,Z465⟩,⟨Z1532,Z5806,Z1532,Z1532⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7091,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7654 u24 24),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z908,Z4832,Z908,Z908⟩,⟨(R u107 Z1819 107),Z6326,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2617 113),(R (R (R Z7237 u24 24) u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3458,Z7787,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3832,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u23 Z1160 23),(R Z5179 u78 78),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2049,(R Z6822 u24 24),Z2049,Z2049⟩,⟨Z2818,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨Z300,(R Z4182 u78 78),Z300,Z300⟩,⟨Z1347,Z5639,Z1347,Z1347⟩,⟨(R u107 Z2238 107),Z6967,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2990,(R Z7568 u24 24),Z2990,Z2990⟩⟩,⟨⟨(R u76 Z602 76),Z4684,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R Z1571 u78 78),Z5846,(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u113 Z2506 113),Z7128,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3189,(R Z7675 u24 24),Z3189,Z3189⟩⟩,⟨⟨(R u84 Z1018 84),Z4873,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1864,(R Z6486 u24 24),Z1864,Z1864⟩,⟨(R u84 Z2663 84),Z7283,(R u84 Z2663 84),(R u84 Z2663 84)⟩,⟨Z3572,(R (R Z7822 u64 64) u128 128),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3873,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1245 84),Z5441,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2080,(R (R Z6873 u64 64) u128 128),Z2080,Z2080⟩,⟨(R Z2861 u64 64),(R Z7428 u24 24),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z366,Z4368,Z366,Z366⟩,⟨(R u27 Z1372 27),Z5756,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u107 Z2276 107),(R (R Z7000 u64 64) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u43 (R u27 Z3018 27) 43),(R (R Z7604 u64 64) u128 128),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨Z688,Z4714,Z688,Z688⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),Z5863,(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2524 49),Z7167,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3235 u64 64),(R (R Z7704 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u84 Z1035 84),Z4896,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1890,(R (R Z6710 u64 64) u128 128),Z1890,Z1890⟩,⟨(R u113 Z2708 113),(R Z7315 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3637,(R (R Z7851 u64 64) u128 128),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4000,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1310,Z5495,Z1310,Z1310⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6905 u24 24),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R Z2891 u128 128),Z7456,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z391,Z4468,Z391,Z391⟩,⟨(R u93 Z1494 93),Z5779,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R Z7030 u64 64) u128 128),(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,⟨Z3092,(R Z7635 u24 24),Z3092,Z3092⟩⟩,⟨⟨(R u79 Z812 79),(R Z4755 u78 78),(R u79 Z812 79),(R u79 Z812 79)⟩,⟨(R Z1756 u38 38),Z6134,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u113 Z2556 113),Z7192,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3357,(R (R Z7758 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨Z1103,(R Z5101 u78 78),Z1103,Z1103⟩,⟨(R u102 Z1981 102),Z6739,(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨(R Z2759 u38 38),(R (R Z7336 u16 16) u24 24),(R Z2759 u38 38),(R Z2759 u38 38)⟩,Z3715⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37559 ok37559)
