import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s34706 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440975) (lf 90117) (lf 90117)) (node (lf 88859811120682653817520134) (lf 16643981352) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 106115691389105) (lf 8707628891700623392780) (lf 106115691389105) (lf 106115691389105)) (node (lf 15906676901) (lf 104464745218086) (lf 15906676901) (lf 15906676901))) (node (node (lf 84122371432581) (lf 13087473688) (lf 84122371432581) (lf 84122371432581)) (node (lf 8707655931444491223180) (lf 138553498501216) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1663051) (lf 90169885884436) (lf 1663051) (lf 1663051)) (node (lf 139654017663206) (lf 130853695766576) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1187857) (lf 136352529055784) (lf 1187857) (lf 1187857)) (node (lf 101716973740181) (lf 8264961099116549947444) (lf 101716973740181) (lf 101716973740181)) (node (lf 5436448841) (lf 1392682) (lf 5436448841) (lf 5436448841)) (lf 17114800375)) (node (node (lf 12282175639) (lf 7379562399781945344016) (lf 12282175639) (lf 12282175639)) (node (lf 106115288703129) (lf 6272640657369000624136) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810635) (lf 7674638258362913259556) (lf 1810635) (lf 1810635)) (lf 3260675))) (node (node (node (lf 1597579) (lf 3375457) (lf 1597579) (lf 1597579)) (node (lf 57727112241161) (lf 109963242962996) (lf 57727112241161) (lf 57727112241161)) (node (lf 97926681115943859833552900) (lf 8560226075896518934540) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8121032807) (lf 7010555475006696325162) (lf 8121032807) (lf 8121032807))) (node (node (lf 11476770955) (lf 11544059948) (lf 11476770955) (lf 11476770955)) (node (lf 11142328850567661928462) (lf 7600869293167915466782) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 100344827939109294114947140) (lf 7010510426915794632724) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1657385143260479536) (lf 114361557975096) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 114908697059469) (lf 878301994975412276) (lf 114908697059469) (lf 114908697059469)) (node (lf 34638307680295) (lf 8265042165009354391606) (lf 34638307680295) (lf 34638307680295)) (node (lf 123709085556881) (lf 104465953177656) (lf 123709085556881) (lf 123709085556881)) (lf 13872496542763149099064)) (node (node (lf 101715094462613) (lf 123155503644696) (lf 101715094462613) (lf 101715094462613)) (node (lf 4228276267) (lf 96766150443016) (lf 4228276267) (lf 4228276267)) (node (lf 16980386013) (lf 9002839860469435924516) (lf 16980386013) (lf 16980386013)) (lf 3375385))) (node (node (node (lf 13221568645) (lf 3178869) (lf 13221568645) (lf 13221568645)) (node (lf 1053936882281627786) (lf 139650191573046) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 13893181639) (lf 130851414065166) (lf 13893181639) (lf 13893181639)) (node (lf 15906726059) (lf 104465013653546) (lf 15906726059) (lf 15906726059))) (node (node (lf 112709673787531) (lf 15033172003) (lf 112709673787531) (lf 112709673787531)) (node (lf 4362477609) (lf 9371954882630858309662) (lf 4362477609) (lf 4362477609)) (node (lf 8707800064226900869260) (lf 134150351650836) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 66528306045013) (lf 127556503011396) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10134659219) (lf 1008916280780783688) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 9150539936938691559502) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 120960574849172) (lf 1704016) (lf 120960574849172) (lf 120960574849172)) (lf 16980599019)) (node (node (lf 1288063580369010702) (lf 9150395792063801491480) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 4362592287) (lf 9003074032256896827400) (lf 4362592287) (lf 4362592287)) (node (lf 1892581) (lf 9003074047650059616292) (lf 1892581) (lf 1892581)) (lf 3457321))) (node (node (node (lf 13355786375) (lf 3441021) (lf 13355786375) (lf 13355786375)) (node (lf 3020201997) (lf 113263388508236) (lf 3020201997) (lf 3020201997)) (node (lf 99135754527527676485877768) (lf 8781442890692871716878) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 139104127590573) (lf 101166881374256) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5301739535) (lf 900827138461597726) (lf 5301739535) (lf 5301739535)) (node (lf 1089970077883973778) (lf 1144019866924613672) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 936862535504150670) (lf 101166210285606) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 136905641074869) (lf 134155988795496) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 117108257235077) (lf 105562780467216) (lf 117108257235077) (lf 117108257235077)) (node (lf 35737953542185) (lf 93467615510536) (lf 35737953542185) (lf 35737953542185)) (node (lf 5973385289) (lf 8560036937906308562980) (lf 5973385289) (lf 5973385289)) (lf 2089087)) (node (node (lf 1466531) (lf 112160789856286) (lf 1466531) (lf 1466531)) (node (lf 69823216672799) (lf 127552744914956) (lf 69823216672799) (lf 69823216672799)) (node (lf 1876069) (lf 8781442903887011250214) (lf 1876069) (lf 1876069)) (lf 3522881)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375445) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 126455045701766) (lf 100067101294636) (lf 126455045701766) (lf 126455045701766)) (node (lf 12953567408) (lf 7674638245168773726220) (lf 12953567408) (lf 12953567408)) (node (lf 7047274535) (lf 8560226090190170095654) (lf 7047274535) (lf 7047274535))) (node (node (lf 684626317392527492) (lf 878300893584719896) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3288686631) (lf 139654889193596) (lf 3288686631) (lf 3288686631)) (node (lf 13893214411) (lf 101165002326036) (lf 13893214411) (lf 13893214411)) (node (lf 1144045712696983758) (lf 9002839868166017318962) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 26939175854089) (lf 900827139401121836) (lf 26939175854089) (lf 26939175854089)) (node (lf 134702322573461) (lf 9298023803242437673012) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510223433) (lf 114361021104176) (lf 6510223433) (lf 6510223433)) (lf 16577880247)) (node (node (lf 12282224791) (lf 9150485859658302554128) (lf 12282224791) (lf 12282224791)) (node (lf 864792845495992472) (lf 7674593206973476683784) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1663131) (lf 9002803831672416895012) (lf 1663131) (lf 1663131)) (lf 3211529))) (node (node (node (lf 872488965) (lf 3490145) (lf 872488965) (lf 872488965)) (node (lf 31338833158153) (lf 123157382692916) (lf 31338833158153) (lf 31338833158153)) (node (lf 125908377215173) (lf 8781695091172493295628) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500509225) (lf 8560090984400371990570) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 13624270987) (lf 13087703092) (lf 13624270987) (lf 13624270987)) (node (lf 3288702993) (lf 7527091324072197799966) (lf 3288702993) (lf 3288702993)) (node (lf 130305886871749) (lf 8707655917696434176020) (lf 130305886871749) (lf 130305886871749)) (node (lf 1657384043480219696) (lf 130854232637496) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 97316510998665) (lf 878307492667850806) (lf 97316510998665) (lf 97316510998665)) (node (lf 93696104730989123407757334) (lf 9150512902146787754038) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1008921229322190992) (lf 134152767569976) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 136905641238713)) (node (node (lf 101165338640532) (lf 711652306692849688) (lf 101165338640532) (lf 101165338640532)) (node (lf 532525) (lf 8707691939896383438856) (lf 532525) (lf 532525)) (node (lf 1135030266232471756) (lf 104464611000356) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3522841))) (node (node (node (lf 11074183301) (lf 3375481) (lf 11074183301) (lf 11074183301)) (node (lf 3288703019) (lf 116561118134336) (lf 3288703019) (lf 3288703019)) (node (lf 13893165191) (lf 90169483231246) (lf 13893165191) (lf 13893165191)) (node (lf 16846250155) (lf 8781587021274110623786) (lf 16846250155) (lf 16846250155))) (node (node (lf 112711552868493) (lf 16643981347) (lf 112711552868493) (lf 112711552868493)) (node (lf 12886352044) (lf 819754091852234792) (lf 12886352044) (lf 12886352044)) (node (lf 1695823) (lf 97867541135396) (lf 1695823) (lf 1695823)) (node (lf 112434676543674628493180980) (lf 8707908152260916215888) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12013756563) (lf 1008919579315667022) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 5239505895649074839560) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 729159) (lf 1900648) (lf 729159) (lf 729159)) (lf 2072701)) (node (node (lf 87421510402190) (lf 9150449835259330035736) (lf 87421510402190) (lf 87421510402190)) (node (lf 69823350956087) (lf 6493893502061884063756) (lf 69823350956087) (lf 69823350956087)) (node (lf 1876131) (lf 6494019617145101828134) (lf 1876131) (lf 1876131)) (lf 3162419))) (node (node (node (lf 13356032135) (lf 3408255) (lf 13356032135) (lf 13356032135)) (node (lf 97318390292645) (lf 138552156323916) (lf 97318390292645) (lf 97318390292645)) (node (lf 110514274869385) (lf 7674674275065304383502) (lf 110514274869385) (lf 110514274869385)) (node (lf 1135037413930598572) (lf 8707746005082144538672) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 87420906365067) (lf 98966985670696) (lf 87420906365067) (lf 87420906365067)) (node (lf 3557187621) (lf 1144026463994478632) (lf 3557187621) (lf 3557187621)) (node (lf 1712209) (lf 130853024677926) (lf 1712209) (lf 1712209)) (node (lf 9298276040563618513108) (lf 134156391448686) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 954846693886673028) (lf 116557896908816) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 66524279119913) (lf 127552476479496) (lf 66524279119913) (lf 66524279119913)) (node (lf 8120967257) (lf 91270471270436) (lf 8120967257) (lf 8120967257)) (lf 1720444884563640382)) (node (node (lf 88255274414894044227608610) (lf 136350046027806) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 140200686117023) (lf 6493992581253686394892) (lf 140200686117023) (lf 140200686117023)) (node (lf 7852630117) (lf 7010564480006927826982) (lf 7852630117) (lf 7852630117)) (lf 3293509)))) (node (node (node (node (lf 1335429) (lf 3490133) (lf 1335429) (lf 1335429)) (node (lf 31338833174565) (lf 113261241024556) (lf 31338833174565) (lf 31338833174565)) (node (lf 614467) (lf 9002803818478277361676) (lf 614467) (lf 614467)) (node (lf 15638257863) (lf 8707908129171172032550) (lf 15638257863) (lf 15638257863))) (node (node (lf 900803498022609030) (lf 954870333587488792) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 2886000655) (lf 918821190502776862) (lf 2886000655) (lf 2886000655)) (node (lf 13893197963) (lf 1212436) (lf 13893197963) (lf 13893197963)) (node (lf 7449944145) (lf 114361155321906) (lf 7449944145) (lf 7449944145))) (node (node (lf 44531361882121) (lf 927848737165393964) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702322458773) (lf 9150503893848021368884) (lf 134702322458773) (lf 134702322458773)) (node (lf 114912858317001) (lf 134152230699056) (lf 114912858317001) (lf 114912858317001)) (lf 9372063017957968363702)) (node (node (lf 31337759285257) (lf 94568200896536) (lf 31337759285257) (lf 31337759285257)) (node (lf 1116998273120780440) (lf 9002758780282980319240) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 6510321749) (lf 8707664933691781955620) (lf 6510321749) (lf 6510321749)) (lf 3293453))) (node (node (node (lf 1409392645) (lf 3309933) (lf 1409392645) (lf 1409392645)) (node (lf 57728186064937) (lf 105565330604086) (lf 57728186064937) (lf 57728186064937)) (node (lf 8412670172896167502018) (lf 129751768203276) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 136355080093924) (lf 7010591503803715354666) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1155085) (lf 13087801408) (lf 1155085) (lf 1155085)) (node (lf 401449) (lf 9297978755151535980574) (lf 401449) (lf 401449)) (node (lf 114912724033677) (lf 9002839851673342902292) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577880243) (lf 8781695118660283990078) (lf 16577880243) (lf 16577880243))) (node (node (lf 792713258540826760) (lf 1008913531129298998) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 135802102669491) (lf 7527172407557188288576) (lf 135802102669491) (lf 135802102669491)) (node (lf 64327135043605) (lf 134153170223166) (lf 64327135043605) (lf 64327135043605)) (lf 136905708339384)) (node (node (lf 1269787) (lf 819738698689347608) (lf 1269787) (lf 1269787)) (node (lf 1024045) (lf 104462731952136) (lf 1024045) (lf 1024045)) (node (lf 193520556802136) (lf 8707800041680603316260) (lf 193520556802136) (lf 193520556802136)) (lf 3473695))) (node (node (node (lf 1105927) (lf 3473785) (lf 1105927) (lf 1105927)) (node (lf 59926403964965) (lf 139650862661696) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729259986953) (lf 7674611224670521081870) (lf 57729259986953) (lf 57729259986953)) (node (lf 8389500973) (lf 129753781469226) (lf 8389500973) (lf 8389500973))) (node (node (lf 7527046280383705464964) (lf 16912769148) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1466419) (lf 1116991671687872552) (lf 1466419) (lf 1466419)) (node (lf 12322920481182758551566) (lf 127554355527716) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 136905641320629) (lf 9003074071839315427408) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 46732801155093) (lf 1144052856904466556) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339772813337) (lf 8707493781512778776584) (lf 31339772813337) (lf 31339772813337)) (node (lf 581655) (lf 1949806) (lf 581655) (lf 581655)) (lf 139105067245805)) (node (node (lf 855771350710796430) (lf 9150593950447406153752) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 516151) (lf 81373255860236) (lf 516151) (lf 516151)) (node (lf 1892515) (lf 8781415882289246978086) (lf 1892515) (lf 1892515)) (lf 3506487))) (node (node (node (lf 40133852274697) (lf 3539327) (lf 40133852274697) (lf 40133852274697)) (node (lf 130303739125925) (lf 136353267253326) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912455598217) (lf 8707745986390446866446) (lf 114912455598217) (lf 114912455598217)) (node (lf 1957999) (lf 8781587024572645507120) (lf 1957999) (lf 1957999))) (node (node (lf 113810124972175) (lf 107215269134376) (lf 113810124972175) (lf 113810124972175)) (node (lf 3825639461) (lf 9150395803058917769260) (lf 3825639461) (lf 3825639461)) (node (lf 44535523155985) (lf 101166478721066) (lf 44535523155985) (lf 44535523155985)) (lf 9298262528114529304756)) (node (node (lf 1237015) (lf 139647641436176) (lf 1237015) (lf 1237015)) (node (lf 66524816023577) (lf 6125057697579801018376) (lf 66524816023577) (lf 66524816023577)) (node (lf 8120901657) (lf 7674611236765148987428) (lf 8120901657) (lf 8120901657)) (lf 140204310388927)) (node (node (lf 125906229502117) (lf 12080021544) (lf 125906229502117) (lf 125906229502117)) (node (lf 1144019871287656606) (lf 90169349013516) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 7852564517) (lf 97867675353126) (lf 7852564517) (lf 7852564517)) (lf 3424585)))) (node (node (node (node (lf 1335431) (lf 3490135) (lf 1335431) (lf 1335431)) (node (lf 26940786663433) (lf 138550008840236) (lf 26940786663433) (lf 26940786663433)) (node (lf 1613893) (lf 7010591487311040937996) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 9003074048749571244070) (lf 16040911015) (lf 16040911015))) (node (node (lf 2885787659) (lf 327715) (lf 2885787659) (lf 2885787659)) (node (lf 7449403407) (lf 1134993975837786142) (lf 7449403407) (lf 7449403407)) (node (lf 59928820162629) (lf 8560027921910960783380) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315726385) (lf 134152364916786) (lf 7315726385) (lf 7315726385))) (node (node (lf 10035389090457605750792) (lf 1135014320024813612) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1098977826827436180) (lf 9150593965840568942644) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 114912858284177) (lf 127555295051826) (lf 114912858284177) (lf 114912858284177)) (lf 13872496543863466164280)) (node (node (lf 84628054252196339615170568) (lf 109961363914776) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 417835) (lf 6789194527430081380360) (lf 417835) (lf 417835)) (node (lf 8389369941) (lf 7674674287159932289060) (lf 8389369941) (lf 8389369941)) (lf 3522833))) (node (node (node (lf 4630683653) (lf 3441009) (lf 4630683653) (lf 4630683653)) (node (lf 1400875) (lf 116560447045686) (lf 1400875) (lf 1400875)) (node (lf 8412670172895966150788) (lf 93468018163726) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315742763) (lf 7231979454286396899370) (lf 7315742763) (lf 7315742763))) (node (node (lf 9887797121270329483274) (lf 13691805772) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 3288703017) (lf 9150512888952648220702) (lf 3288703017) (lf 3288703017)) (node (lf 130305886822541) (lf 127553281785876) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727597867123) (lf 8707800059272789360708) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 936845489248256136) (lf 1135014321366990912) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 105015642841255) (lf 7600977402648716738632) (lf 105015642841255) (lf 105015642841255)) (node (lf 121510330671253) (lf 127557308317776) (lf 121510330671253) (lf 121510330671253)) (lf 1024123)) (node (node (lf 86871821664394) (lf 1134990677302902808) (lf 86871821664394) (lf 86871821664394)) (node (lf 1423205656265392172) (lf 8781695088973470040072) (lf 1423205656265392172) (lf 1423205656265392172)) (node (lf 15101296848) (lf 8781695104366632828964) (lf 15101296848) (lf 15101296848)) (lf 3227941))) (node (node (node (lf 4765048839) (lf 3219847) (lf 4765048839) (lf 4765048839)) (node (lf 3288703013) (lf 123158724870216) (lf 3288703013) (lf 3288703013)) (node (lf 99135754527527676485877828) (lf 7010555459613533536270) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 139104127639757) (lf 9002812845468741419056) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1171471) (lf 878296495940796446) (lf 1171471) (lf 1171471)) (node (lf 133602945179827) (lf 1116992771199516712) (lf 133602945179827) (lf 133602945179827)) (node (lf 131405666967695) (lf 1343524) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104933028053) (lf 8781713156148537688168) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 99516071190675) (lf 9664004112) (lf 99516071190675) (lf 99516071190675)) (node (lf 66524816023607) (lf 6493920521460625080328) (lf 66524816023607) (lf 66524816023607)) (node (lf 1630359) (lf 6567788577942053109796) (lf 1630359) (lf 1630359)) (lf 139105000128732)) (node (node (lf 417827) (lf 98966650126366) (lf 417827) (lf 417827)) (node (lf 1040447) (lf 96766418878476) (lf 1040447) (lf 1040447)) (node (lf 1990851) (lf 7010555472807673069606) (lf 1990851) (lf 1990851)) (lf 3375425))) (node (node (node (lf 79791760605864921497911300) (lf 878301992559493136) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 130304007577741) (lf 136353669906516) (lf 130304007577741) (lf 130304007577741)) (node (lf 936859236700815496) (lf 127552879132686) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 8523735119) (lf 127555160834096) (lf 8523735119) (lf 8523735119))) (node (node (lf 927820697673220230) (lf 116561319460904) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 3557072917) (lf 9150485875051465343020) (lf 3557072917) (lf 3557072917)) (node (lf 6510223439) (lf 127554758180906) (lf 6510223439) (lf 6510223439)) (lf 8523817079)) (node (node (lf 3691241495) (lf 810727101253877776) (lf 3691241495) (lf 3691241495)) (node (lf 136901614297269) (lf 8560027915313891016712) (lf 136901614297269) (lf 136901614297269)) (node (lf 1007691) (lf 6567833613938326896676) (lf 1007691) (lf 1007691)) (lf 140204243271870)) (node (node (lf 1026919682161262724) (lf 13690830888) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 4362592313) (lf 6494019602851450667020) (lf 4362592313) (lf 4362592313)) (node (lf 15638241477) (lf 8781478932684030279718) (lf 15638241477) (lf 15638241477)) (lf 3391821))))) (node (node (node (node (node (lf 155653) (lf 3457359) (lf 155653) (lf 155653)) (node (lf 127005875298439) (lf 16912449576) (lf 127005875298439) (lf 127005875298439)) (node (lf 106115624272048) (lf 93467883945996) (lf 106115624272048) (lf 106115624272048)) (node (lf 16443547845) (lf 8560172046994641551398) (lf 16443547845) (lf 16443547845))) (node (node (lf 110510650499205) (lf 878288798956634136) (lf 110510650499205) (lf 110510650499205)) (node (lf 1062946280693907596) (lf 139653010145376) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5302231115) (lf 93468420816916) (lf 5302231115) (lf 5302231115)) (node (lf 131407344877774) (lf 134152230699056) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 9346855575561) (lf 139651063988264) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702591025331) (lf 9150404814656219037748) (lf 134702591025331) (lf 134702591025331)) (node (lf 6510223437) (lf 97868346441776) (lf 6510223437) (lf 6510223437)) (lf 16712130791)) (node (node (lf 10671546515) (lf 8265006115321614434320) (lf 10671546515) (lf 10671546515)) (node (lf 136902151184565) (lf 6494001586253917896712) (lf 136902151184565) (lf 136902151184565)) (node (lf 2056413) (lf 8560081973902582349860) (lf 2056413) (lf 2056413)) (lf 3318163))) (node (node (node (lf 1335443) (lf 3408225) (lf 1335443) (lf 1335443)) (node (lf 31339370061861) (lf 112162266251316) (lf 31339370061861) (lf 31339370061861)) (node (lf 117111747322053) (lf 8781587004781436207116) (lf 117111747322053) (lf 117111747322053)) (node (lf 8121032777) (lf 8560081977201117233194) (lf 8121032777) (lf 8121032777))) (node (node (lf 13624254603) (lf 11543273516) (lf 13624254603) (lf 13624254603)) (node (lf 11142328850567259275278) (lf 8264952079822667284510) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 100344237589254090412032012) (lf 8560036929110215540756) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13577299093589848621104) (lf 127555697705016) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 97316511015049) (lf 1008905283517022260) (lf 97316511015049) (lf 97316511015049)) (node (lf 93694038668630720082395158) (lf 8265060179407863906358) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123709085524113) (lf 114361557975096) (lf 123709085524113) (lf 123709085524113)) (lf 136905775554793)) (node (node (lf 101715094462601) (lf 136349643374616) (lf 101715094462601) (lf 101715094462601)) (node (lf 8254808107) (lf 8560090965708674318344) (lf 8254808107) (lf 8254808107)) (node (lf 14832804045) (lf 101166076067876) (lf 14832804045) (lf 14832804045)) (lf 3408153))) (node (node (node (lf 10000375941) (lf 3277173) (lf 10000375941) (lf 10000375941)) (node (lf 1053936882281627786) (lf 109964048269376) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15503794375) (lf 1163278) (lf 15503794375) (lf 15503794375)) (node (lf 16846282987) (lf 107763548586026) (lf 16846282987) (lf 16846282987))) (node (node (lf 112711552835723) (lf 15033720928) (lf 112711552835723) (lf 112711552835723)) (node (lf 3288670225) (lf 9298275992726942973982) (lf 3288670225) (lf 3288670225)) (node (lf 8707854109071898132620) (lf 91270471270436) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 66528305913909) (lf 8781713136357328388164) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10403094675) (lf 1144024269602144328) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925142) (lf 9371954909019137376334) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134155184283796) (lf 129757942218856) (lf 134155184283796) (lf 134155184283796)) (lf 17114816755)) (node (node (lf 1288063580368977934) (lf 7084369463003828371480) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 8523358271) (lf 129751499767816) (lf 8523358271) (lf 8523358271)) (node (lf 1925349) (lf 129753378816036) (lf 1925349) (lf 1925349)) (lf 3359023))) (node (node (node (lf 11208351879) (lf 3506557) (lf 11208351879) (lf 11208351879)) (node (lf 7315234853) (lf 116561923440716) (lf 7315234853) (lf 7315234853)) (node (lf 99135754527527676485861384) (lf 96766553096206) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 130307497500845) (lf 8560145030894435418160) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 2080497675) (lf 1008895937332641822) (lf 2080497675) (lf 2080497675)) (node (lf 1089971177395601554) (lf 1008916274136809512) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1071971074416656526) (lf 104464745218086) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 139104664461525) (lf 9003083094431732973676) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 117110136316053) (lf 109960827043856) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737953542169) (lf 96766150443016) (lf 35737953542169) (lf 35737953542169)) (node (lf 8120901717) (lf 8707610890496253411364) (lf 8120901717) (lf 8120901717)) (lf 1720444884832141422)) (node (node (lf 1351717) (lf 113260301500446) (lf 1351717) (lf 1351717)) (node (lf 8523341855) (lf 134149814779916) (lf 8523341855) (lf 8523341855)) (node (lf 7852597349) (lf 9002803832771928522790) (lf 7852597349) (lf 7852597349)) (lf 3547567)))) (node (node (node (node (lf 1106053) (lf 3391829) (lf 1106053) (lf 1106053)) (node (lf 1035927981061849222) (lf 105564659515436) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 106115624272048) (lf 8560081960708442816524) (lf 106115624272048) (lf 106115624272048)) (node (lf 6912794663) (lf 8707800042780114944038) (lf 6912794663) (lf 6912794663))) (node (node (lf 7379382255801213173892) (lf 878301993096364056) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3288686607) (lf 810734797835272222) (lf 3288686607) (lf 3288686607)) (node (lf 15772262603) (lf 104463537258516) (lf 15772262603) (lf 15772262603)) (node (lf 7449976937) (lf 8560145031993947045938) (lf 7449976937) (lf 7449976937))) (node (node (lf 44531361898505) (lf 918828892922937388) (lf 44531361898505) (lf 44531361898505)) (node (lf 101716973625493) (lf 9371810779537410097204) (lf 101716973625493) (lf 101716973625493)) (node (lf 53331750363153) (lf 127555160834096) (lf 53331750363153) (lf 53331750363153)) (lf 17114783975)) (node (node (lf 12282159239) (lf 7600977371862391160848) (lf 12282159239) (lf 12282159239)) (node (lf 1116998273120780468) (lf 8560036922513145774088) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 2056347) (lf 96768029491236) (lf 2056347) (lf 2056347)) (lf 3227913))) (node (node (node (lf 1409359877) (lf 3514795) (lf 1409359877) (lf 1409359877)) (node (lf 57728185999397) (lf 136351522422836) (lf 57728185999397) (lf 57728185999397)) (node (lf 117111478853765) (lf 127552744914956) (lf 117111478853765) (lf 117111478853765)) (node (lf 136904835915977) (lf 8707664936990316838954) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11476885643) (lf 12215148598) (lf 11476885643) (lf 11476885643)) (node (lf 401453) (lf 7600878300367170224158) (lf 401453) (lf 401453)) (node (lf 130305886871693) (lf 96766955749396) (lf 130305886871693) (lf 130305886871693)) (node (lf 7852679219) (lf 134152767569976) (lf 7852679219) (lf 7852679219))) (node (node (lf 114908697043081) (lf 900827140072210486) (lf 114908697043081) (lf 114908697043081)) (node (lf 93696104730988573316399126) (lf 9150593966940080570422) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1008921229322158224) (lf 1507384) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 136905708437736)) (node (node (lf 828746454143238280) (lf 6641539518842936737816) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1024065) (lf 8781478916191355863048) (lf 1024065) (lf 1024065)) (node (lf 1843297) (lf 8560172045895129923620) (lf 1843297) (lf 1843297)) (lf 3359007))) (node (node (node (lf 13221666949) (lf 3408249) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131661) (lf 123158187999296) (lf 26941055131661) (lf 26941055131661)) (node (lf 15503777927) (lf 8707610878401625505806) (lf 15503777927) (lf 15503777927)) (node (lf 15772246187) (lf 114360618450986) (lf 15772246187) (lf 15772246187))) (node (node (lf 112711552835717) (lf 16644333688) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879678096) (lf 864790088797028392) (lf 11879678096) (lf 11879678096)) (node (lf 61028197556239) (lf 101166076067876) (lf 61028197556239) (lf 61028197556239)) (node (lf 112434676557187076642734132) (lf 8781695128555888640080) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 801725406134829203) (lf 1144030866671910996) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 1515577) (lf 76974940848136) (lf 1515577) (lf 1515577)) (node (lf 974937) (lf 130857722298476) (lf 974937) (lf 974937)) (lf 8389566573)) (node (node (lf 104464276209814) (lf 9150485864056349065240) (lf 104464276209814) (lf 104464276209814)) (node (lf 4362592287) (lf 6789041407241773760524) (lf 4362592287) (lf 4362592287)) (node (lf 1925351) (lf 6567806593440074252326) (lf 1925351) (lf 1925351)) (lf 3359031))) (node (node (node (lf 7305658333200028598407) (lf 3441023) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 97318390292621) (lf 139651667968076) (lf 97318390292621) (lf 97318390292621)) (node (lf 128107132035271) (lf 8781478919489890746382) (lf 128107132035271) (lf 128107132035271)) (node (lf 1067481769849749676) (lf 107763951239216) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 113809185431691) (lf 107214463729704) (lf 113809185431691) (lf 113809185431691)) (node (lf 3557187605) (lf 1144030862041055272) (lf 3557187605) (lf 3557187605)) (node (lf 44535523156041) (lf 1359910) (lf 44535523156041) (lf 44535523156041)) (lf 9298276040563618513076)) (node (node (lf 954862087250813074) (lf 123154966773776) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 66524279119897) (lf 129751499767816) (lf 66524279119897) (lf 66524279119897)) (node (lf 6510288921) (lf 6494019616045590200356) (lf 6510288921) (lf 6510288921)) (lf 14093884496544902529086)) (node (node (lf 88255274378863047984037892) (lf 138549069316126) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 140200551833759) (lf 6567779557548658819084) (lf 140200551833759) (lf 140200551833759)) (node (lf 7315693637) (lf 8560090982201348735014) (lf 7315693637) (lf 7315693637)) (lf 3293511)))) (node (node (node (node (lf 1597573) (lf 3359063) (lf 1597573) (lf 1597573)) (node (lf 22542605918217) (lf 116559775957036) (lf 22542605918217) (lf 22542605918217)) (node (lf 1614019) (lf 96766418878476) (lf 1614019) (lf 1614019)) (node (lf 15638257831) (lf 8781695105466144456742) (lf 15638257831) (lf 15638257831))) (node (node (lf 900803498022609028) (lf 1135014318682636312) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 7449436199) (lf 927828389891735582) (lf 7449436199) (lf 7449436199)) (node (lf 8634004080183119200394) (lf 6493992585651732906004) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449944113) (lf 127555295051826) (lf 7449944113) (lf 7449944113))) (node (node (lf 44533509398541) (lf 1008900885470511148) (lf 44533509398541) (lf 44533509398541)) (node (lf 828761849185206420) (lf 7822347327737772490804) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 123709085573325) (lf 1441840) (lf 123709085573325) (lf 123709085573325)) (lf 2039929)) (node (node (lf 10330428896601853558792) (lf 98966247473176) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1116998273120764056) (lf 91268592222216) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 6510321741) (lf 8781451909986754379812) (lf 6510321741) (lf 6510321741)) (lf 3375377))) (node (node (node (lf 2483134469) (lf 3285391) (lf 2483134469) (lf 2483134469)) (node (lf 57727649128457) (lf 109963377180726) (lf 57727649128457) (lf 57727649128457)) (node (lf 7822338331541218279556) (lf 130851279847436) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 128108541542600) (lf 8560118005998136262698) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 42334217707533) (lf 13423108168) (lf 42334217707533) (lf 42334217707533)) (node (lf 4362477585) (lf 9371810767442782191646) (lf 4362477585) (lf 4362477585)) (node (lf 130306155323533) (lf 104463537258516) (lf 130306155323533) (lf 130306155323533)) (node (lf 16846315699) (lf 9003056047545201262654) (lf 16846315699) (lf 16846315699))) (node (node (lf 936828446616682632) (lf 1144021519950659638) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 105015777091751) (lf 8265042170506912530496) (lf 105015777091751) (lf 105015777091751)) (node (lf 12544308438262711230532) (lf 1556542) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 136905574121656)) (node (node (lf 253979) (lf 864774695634141208) (lf 253979) (lf 253979)) (node (lf 8389140533) (lf 8707745983091911983112) (lf 8389140533) (lf 8389140533)) (node (lf 193520556802128) (lf 8781587017975575740452) (lf 193520556802128) (lf 193520556802128)) (lf 3490079))) (node (node (node (lf 2617319431) (lf 3506553) (lf 2617319431) (lf 2617319431)) (node (lf 3020251149) (lf 112163608428616) (lf 3020251149) (lf 3020251149)) (node (lf 57729796874309) (lf 8560054940210190172174) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315497005) (lf 130853293113386) (lf 7315497005) (lf 7315497005))) (node (node (lf 918828891648401546) (lf 16913031292) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3691421747) (lf 864791188308672552) (lf 3691421747) (lf 3691421747)) (node (lf 12322920481182758518798) (lf 129753378816036) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 139104664576213) (lf 129756331606096) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10182836929063844724740) (lf 83572547584016) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 66524279136309) (lf 76974940848136) (lf 66524279136309) (lf 66524279136309)) (node (lf 974871) (lf 1998964) (lf 974871) (lf 974871)) (lf 139104664527069)) (node (node (lf 303139) (lf 9371954879332323426328) (lf 303139) (lf 303139)) (node (lf 4228309023) (lf 6493920523659648335884) (lf 4228309023) (lf 4228309023)) (node (lf 1990891) (lf 93469628776486) (lf 1990891) (lf 1990891)) (lf 3522871))) (node (node (node (lf 40134926016521) (lf 10939924496) (lf 40134926016521) (lf 40134926016521)) (node (lf 130303739125901) (lf 138552290541646) (lf 130303739125901) (lf 130303739125901)) (node (lf 128106595131529) (lf 8781587005880947834894) (lf 128106595131529) (lf 128106595131529)) (node (lf 8523735119) (lf 114361021104176) (lf 8523735119) (lf 8523735119))) (node (node (lf 113810124955787) (lf 109964249595944) (lf 113810124955787) (lf 113810124955787)) (node (lf 3825639445) (lf 9371756731943835041836) (lf 3825639445) (lf 3825639445)) (node (lf 53331750412361) (lf 104465013653546) (lf 53331750412361) (lf 53331750412361)) (lf 9298276040562678857908)) (node (node (lf 2080579607) (lf 6715326490739862650896) (lf 2080579607) (lf 2080579607)) (node (lf 66524279021593) (lf 6272631650169745866760) (lf 66524279021593) (lf 66524279021593)) (node (lf 761931) (lf 8560054952304818077732) (lf 761931) (lf 761931)) (lf 140204511772910)) (node (node (lf 810742502000967812) (lf 12214255656) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 139650863194270) (lf 7674593209172499939340) (lf 139650863194270) (lf 139650863194270)) (node (lf 6778560549) (lf 7674674288259443916838) (lf 6778560549) (lf 6778560549)) (lf 3457353)))) (node (node (node (node (lf 1597575) (lf 3359067) (lf 1597575) (lf 1597575)) (node (lf 57727649128487) (lf 139649520484396) (lf 57727649128487) (lf 57727649128487)) (node (lf 46734412161093) (lf 7674674273965792755724) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577781927) (lf 129753513033766) (lf 16577781927) (lf 16577781927))) (node (node (lf 2885804043) (lf 1335336) (lf 2885804043) (lf 2885804043)) (node (lf 7449600015) (lf 1144001175226744862) (lf 7449600015) (lf 7449600015)) (node (lf 44535388872717) (lf 9002749779680795328532) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315529777) (lf 104465953177656) (lf 7315529777) (lf 7315529777))) (node (node (lf 10035389090457605734408) (lf 1144008874291871788) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1098979476296204436) (lf 9298167918430513791028) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 123709085573265) (lf 130853829984306) (lf 123709085573265) (lf 123709085573265)) (lf 13872496543863466033208)) (node (node (lf 10330573028832560988168) (lf 112160387203096) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 417819) (lf 8560081958509419560968) (lf 417819) (lf 417819)) (node (lf 8389369933) (lf 8560118002699601379364) (lf 8389369933) (lf 8389369933)) (lf 3178773))) (node (node (node (lf 9463472261) (lf 3457393) (lf 9463472261) (lf 9463472261)) (node (lf 368683) (lf 123157516910646) (lf 368683) (lf 368683)) (node (lf 1630279) (lf 96766553096206) (lf 1630279) (lf 1630279)) (node (lf 16040960235) (lf 8560145027595900534826) (lf 16040960235) (lf 16040960235))) (node (node (lf 9887797121270128132100) (lf 13826023502) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 35737416605713) (lf 9298086841542593069086) (lf 35737416605713) (lf 35737416605713)) (node (lf 130306960629901) (lf 8781713109969049321492) (lf 130306960629901) (lf 130306960629901)) (node (lf 68727597867109) (lf 114362363281476) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 936845489248239752) (lf 1144021520621748288) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 105015642841239) (lf 7822347338732888768584) (lf 105015642841239) (lf 105015642841239)) (node (lf 134705007206549) (lf 129756331606096) (lf 134705007206549) (lf 134705007206549)) (lf 1040507)) (node (node (lf 1302559) (lf 7084360455804573614104) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 9003056017858387312648) (lf 1564735) (lf 1564735)) (node (lf 1843420) (lf 9003056033251550101540) (lf 1843420) (lf 1843420)) (lf 3309861))) (node (node (node (lf 9597689991) (lf 3375485) (lf 9597689991) (lf 9597689991)) (node (lf 3288702989) (lf 136352864600136) (lf 3288702989) (lf 3288702989)) (node (lf 99135164195684672269221896) (lf 7674638246268285353998) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 139104127639725) (lf 7674674293757002055728) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1140973575) (lf 819744752982736926) (lf 1140973575) (lf 1140973575)) (node (lf 819754100241744018) (lf 1135007169977434152) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 113813078204559) (lf 93469628776486) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104933028021) (lf 9003074085033454960744) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 117108257235091) (lf 94567664025616) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339772715033) (lf 8559955857719852957704) (lf 31339772715033) (lf 31339772715033)) (node (lf 2023575) (lf 6789149506826970382372) (lf 2023575) (lf 2023575)) (lf 139105000063196)) (node (node (lf 1351843) (lf 100066161770526) (lf 1351843) (lf 1351843)) (node (lf 8523341855) (lf 101164465455116) (lf 8523341855) (lf 8523341855)) (node (lf 1990819) (lf 7674638259462424887334) (lf 1990819) (lf 1990819)) (lf 3440961))) (node (node (node (lf 84122371432583) (lf 878307490117713936) (lf 84122371432583) (lf 84122371432583)) (node (lf 130303739076749) (lf 138552693194836) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044945627757707400) (lf 8781713106670514438158) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 140203773485263) (lf 8781713125362212110384) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 927828394321764490) (lf 123156241842216) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 7852171301) (lf 9371846803936382615596) (lf 7852171301) (lf 7852171301)) (node (lf 53331750412305) (lf 129753781469226) (lf 53331750412305) (lf 53331750412305)) (lf 8121147447)) (node (node (lf 10268893331) (lf 819734300642836496) (lf 10268893331) (lf 10268893331)) (node (lf 106115288719513) (lf 8707601867903835865096) (lf 106115288719513) (lf 106115288719513)) (node (lf 614427) (lf 6789194542823244169252) (lf 614427) (lf 614427)) (lf 1148555360443678910)) (node (node (lf 8412526040113556504708) (lf 13825065000) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362592305) (lf 6567806579146423091212) (lf 4362592305) (lf 4362592305)) (node (lf 15638241445) (lf 101166210285606) (lf 15638241445) (lf 15638241445)) (lf 3457357))))) (node (node (node (node (node (lf 90119) (lf 3490127) (lf 90119) (lf 90119)) (node (lf 100066766635142) (lf 17046683688) (lf 100066766635142) (lf 100066766635142)) (node (lf 106115624272048) (lf 6789194529629104635916) (lf 106115624272048) (lf 106115624272048)) (node (lf 16443547813) (lf 8707745999584586399782) (lf 16443547813) (lf 16443547813))) (node (node (lf 110511187370117) (lf 107212584583192) (lf 110511187370117) (lf 110511187370117)) (node (lf 1062944631225090188) (lf 138555109113976) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7181279307) (lf 96766955749396) (lf 7181279307) (lf 7181279307)) (node (lf 139654017663182) (lf 8560118010396182773810) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 26939175854093) (lf 878300894926897196) (lf 26939175854093) (lf 26939175854093)) (node (lf 99517816152213) (lf 7822284277342989189172) (lf 99517816152213) (lf 99517816152213)) (node (lf 53331750395921) (lf 101166881374256) (lf 53331750395921) (lf 53331750395921)) (lf 16712130743)) (node (node (lf 12282159251) (lf 7527172381168909221904) (lf 12282159251) (lf 12282159251)) (node (lf 136901614280857) (lf 6567788562548890320904) (lf 136901614280857) (lf 136901614280857)) (node (lf 1810587) (lf 8707655926492527198244) (lf 1810587) (lf 1810587)) (lf 3514795))) (node (node (node (lf 1597587) (lf 3440993) (lf 1597587) (lf 1597587)) (node (lf 26940786647049) (lf 113261777895476) (lf 26940786647049) (lf 26940786647049)) (node (lf 125907840344261) (lf 114358605185036) (lf 125907840344261) (lf 125907840344261)) (node (lf 8121032745) (lf 8707655929791062081578) (lf 8121032745) (lf 8121032745))) (node (node (lf 10403045515) (lf 13087637548) (lf 10403045515) (lf 10403045515)) (node (lf 1450033) (lf 9150395795362336374814) (lf 1450033) (lf 1450033)) (node (lf 100344827939109294114947084) (lf 7010528441314304147476) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1657385143260282928) (lf 9003074058645175894072) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 114908697059465) (lf 1116991674574110772) (lf 114908697059465) (lf 114908697059465)) (node (lf 93696104730989123407855654) (lf 9150503894947532996662) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1008921229322191048) (lf 127555697705016) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 136905775554745)) (node (node (lf 101715094446217) (lf 138548666662936) (lf 101715094446217) (lf 101715094446217)) (node (lf 11585104751532353863706) (lf 8707664918298619166728) (lf 11585104751532353863706) (lf 11585104751532353863706)) (node (lf 16980353237) (lf 8560145024297365651492) (lf 16980353237) (lf 16980353237)) (lf 3424537))) (node (node (node (lf 11074117765) (lf 3309941) (lf 11074117765) (lf 11074117765)) (node (lf 128654337392778) (lf 112163071557696) (lf 128654337392778) (lf 128654337392778)) (node (lf 13490512007) (lf 6493992582353198022670) (lf 13490512007) (lf 13490512007)) (node (lf 16040943819) (lf 8560226092389193351210) (lf 16040943819) (lf 16040943819))) (node (node (lf 95117487743109) (lf 15033172035) (lf 95117487743109) (lf 95117487743109)) (node (lf 4362477585) (lf 9372062969021915398174) (lf 4362477585) (lf 4362477585)) (node (lf 8707854107422429315212) (lf 93469494558756) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727329169461) (lf 129755526299716) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12013707411) (lf 1135019269370642508) (lf 12013707411) (lf 12013707411)) (node (lf 9076626847213796245654) (lf 9150593983432754987092) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134154714382484) (lf 130857453863016) (lf 134154714382484) (lf 134154714382484)) (lf 17114816747)) (node (node (lf 10551816850382935736334) (lf 8264961083723387158552) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362592311) (lf 130851011411976) (lf 4362592311) (lf 4362592311)) (node (lf 1990885) (lf 130852890460196) (lf 1990885) (lf 1990885)) (lf 3457327))) (node (node (node (lf 13355835527) (lf 3359103) (lf 13355835527) (lf 13355835527)) (node (lf 59926403915789) (lf 123158993305676) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912455614661) (lf 8781451897892126474254) (lf 114912455614661) (lf 114912455614661)) (node (lf 139104127393965) (lf 8781505959779352690736) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 2080497671) (lf 1008913529518686238) (lf 2080497671) (lf 2080497671)) (node (lf 1482805) (lf 1135017065582231592) (lf 1482805) (lf 1482805)) (node (lf 1071971074416623758) (lf 114360350015526) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 139104664461493) (lf 130857722298476) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 117110136283269) (lf 112159850332176) (lf 117110136283269) (lf 117110136283269)) (node (lf 66524816023605) (lf 101164197019656) (lf 66524816023605) (lf 66524816023605)) (node (lf 5973385241) (lf 8781397866791225835556) (lf 5973385241) (lf 5973385241)) (lf 1720444884832141374)) (node (node (lf 29140078370853) (lf 116558836432926) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115691372703) (lf 1146892) (lf 106115691372703) (lf 106115691372703)) (node (lf 7047258181) (lf 96768163708966) (lf 7047258181) (lf 7047258181)) (lf 3227973)))) (node (node (node (node (lf 1138821) (lf 3424597) (lf 1138821) (lf 1138821)) (node (lf 1035927981061849222) (lf 109962706092076) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12953518256) (lf 8707655913298387664908) (lf 12953518256) (lf 12953518256)) (node (lf 16040927463) (lf 8781587019075087368230) (lf 16040927463) (lf 16040927463))) (node (node (lf 900799099506311300) (lf 878307490654584856) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449485327) (lf 819741997224230942) (lf 7449485327) (lf 7449485327)) (node (lf 13758980235) (lf 127553281785876) (lf 13758980235) (lf 13758980235)) (node (lf 7449976913) (lf 104465550524466) (lf 7449976913) (lf 7449976913))) (node (node (lf 44533509398543) (lf 918841537910636588) (lf 44533509398543) (lf 44533509398543)) (node (lf 134702591025317) (lf 9150485879449511854132) (lf 134702591025317) (lf 134702591025317)) (node (lf 5436416017) (lf 129754184122416) (lf 5436416017) (lf 5436416017)) (lf 17114783927)) (node (node (lf 6715326495144419672198) (lf 86871619387416) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9150449853405433594008) (lf 8707610875103090622472) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 137453719077018) (lf 6789203550022498926628) (lf 137453719077018) (lf 137453719077018)) (lf 3293449))) (node (node (node (lf 2483101701) (lf 3539297) (lf 2483101701) (lf 2483101701)) (node (lf 57727112224777) (lf 138550545711156) (lf 57727112224777) (lf 57727112224777)) (node (lf 125908377247941) (lf 8781713105571002810380) (lf 125908377247941) (lf 125908377247941)) (node (lf 136904835899593) (lf 8781451913285289263146) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 13624500363) (lf 13087719478) (lf 13624500363) (lf 13624500363)) (node (lf 4362477609) (lf 8264961087021922041886) (lf 4362477609) (lf 4362477609)) (node (lf 121510062301381) (lf 9002812830075578630164) (lf 121510062301381) (lf 121510062301381)) (node (lf 16846332147) (lf 8560172060188781084734) (lf 16846332147) (lf 16846332147))) (node (node (lf 114910844559501) (lf 918841538581725238) (lf 114910844559501) (lf 114910844559501)) (node (lf 101717107957927) (lf 9371954895824997842998) (lf 101717107957927) (lf 101717107957927)) (node (lf 1008921229187940496) (lf 129755123646526) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 136905708437688)) (node (node (lf 101165338640520) (lf 8264852997332330070040) (lf 101165338640520) (lf 101165338640520)) (node (lf 434221) (lf 101164197019656) (lf 434221) (lf 434221)) (node (lf 1585320401323098192) (lf 8707745998485074772004) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3408159))) (node (node (node (lf 13221798021) (lf 3424633) (lf 13221798021) (lf 13221798021)) (node (lf 3020251173) (lf 136352327729216) (lf 3020251173) (lf 3020251173)) (node (lf 8486430125394151096454) (lf 8781397854696597929998) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941613) (lf 8781695107665167712298) (lf 1941613) (lf 1941613))) (node (node (lf 774698310208405636) (lf 16643981379) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 105564995944592) (lf 900818886352863272) (lf 105564995944592) (lf 105564995944592)) (node (lf 12322920481182758551622) (lf 104464611000356) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 139104933028083) (lf 127557308317776) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1220629) (lf 1117015865977405536) (lf 1220629) (lf 1220629)) (node (lf 35737953558581) (lf 6493884492663606050824) (lf 35737953558581) (lf 35737953558581)) (node (lf 729111) (lf 134156257230956) (lf 729111) (lf 729111)) (lf 8389566557)) (node (node (lf 104464276209806) (lf 8265096191712208519192) (lf 104464276209806) (lf 104464276209806)) (node (lf 8523358271) (lf 7674485122781442850828) (lf 8523358271) (lf 8523358271)) (node (lf 1990887) (lf 7010528451209908797478) (lf 1990887) (lf 1990887)) (lf 3408183))) (node (node (node (lf 1122313) (lf 3473791) (lf 1122313) (lf 1122313)) (node (lf 130304007577771) (lf 116562057658446) (lf 130304007577771) (lf 130304007577771)) (node (lf 128106595147913) (lf 101164599672846) (lf 128106595147913) (lf 128106595147913)) (node (lf 1135037413930401964) (lf 8560226095687728234544) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 87420906365063) (lf 100066497314856) (lf 87420906365063) (lf 87420906365063)) (node (lf 7852171315) (lf 1117015860944044072) (lf 7852171315) (lf 7852171315)) (node (lf 53331750412365) (lf 96768432144426) (lf 53331750412365) (lf 53331750412365)) (lf 9298276040563618382004)) (node (node (lf 954862087049461892) (lf 136349106503696) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 35737953443865) (lf 134149546344456) (lf 35737953443865) (lf 35737953443865)) (node (lf 8120901705) (lf 6567806592340562624548) (lf 8120901705) (lf 8120901705)) (lf 140204578889919)) (node (node (lf 88255274414894044026257412) (lf 139648580960286) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 105565935550622) (lf 8560027917512914272268) (lf 105565935550622) (lf 105565935550622)) (node (lf 7315693605) (lf 8707664934791293583398) (lf 7315693605) (lf 7315693605)) (lf 3375433)))) (node (node (node (node (lf 1138823) (lf 3408215) (lf 1138823) (lf 1138823)) (node (lf 57727112241189) (lf 123156845821996) (lf 57727112241189) (lf 57727112241189)) (node (lf 1630403) (lf 8707664920497642422284) (lf 1630403) (lf 1630403)) (node (lf 16577847527) (lf 9003056034351061729318) (lf 16577847527) (lf 16577847527))) (node (node (lf 1138699) (lf 1144021517937393688) (lf 1138699) (lf 1138699)) (node (lf 7449436175) (lf 1008893184392364062) (lf 7449436175) (lf 7449436175)) (node (lf 1679437) (lf 6567779561946705330196) (lf 1679437) (lf 1679437)) (node (lf 7449747505) (lf 129754318340146) (lf 7449747505) (lf 7449747505))) (node (node (lf 44533509398537) (lf 1008913530458210348) (lf 44533509398537) (lf 44533509398537)) (node (lf 1098979476296319140) (lf 8265096207105371308084) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 114912858316945) (lf 101167015591986) (lf 114912858316945) (lf 114912858316945)) (lf 66528306077753)) (node (node (lf 10330573011789929414664) (lf 100065759117336) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 516147) (lf 8560054936911655288840) (lf 516147) (lf 516147)) (node (lf 8389402717) (lf 9002812838871671652388) (lf 8389402717) (lf 8389402717)) (lf 3440913))) (node (node (node (lf 4630618117) (lf 3375473) (lf 4630618117) (lf 4630618117)) (node (lf 57728185999369) (lf 112162400469046) (lf 57728185999369) (lf 57728185999369)) (node (lf 8412634141899923931268) (lf 8707529813608332689422) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136355080093896) (lf 8781478934883053535274) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 9887652990688889487364) (lf 13423370312) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 532529) (lf 9150503881753393463326) (lf 532529) (lf 532529)) (node (lf 130306960629957) (lf 8707800032884510294036) (lf 130306960629957) (lf 130306960629957)) (node (lf 1126035163149394098) (lf 130854635290686) (lf 1126035163149394098) (lf 1126035163149394098))) (node (node (lf 7674638247921714299016) (lf 954870336271843392) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 101717107859607) (lf 8265096213702441074752) (lf 101717107859607) (lf 101717107859607)) (node (lf 12544200349672429617172) (lf 129755526299716) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 2056315)) (node (node (lf 10671579283) (lf 900803493189976088) (lf 10671579283) (lf 10671579283)) (node (lf 8389140525) (lf 114358336749576) (lf 8389140525) (lf 8389140525)) (node (lf 193520556769360) (lf 114360215797796) (lf 193520556769360) (lf 193520556769360)) (lf 3522847))) (node (node (node (lf 4764803079) (lf 3539321) (lf 4764803079) (lf 4764803079)) (node (lf 7315234859) (lf 113263120072776) (lf 7315234859) (lf 7315234859)) (node (lf 57729259970569) (lf 8781415869095107444750) (lf 57729259970569) (lf 57729259970569)) (node (lf 68726792233005) (lf 134151828045866) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 918828891447050372) (lf 17046986878) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7717969971) (lf 900819985864507432) (lf 7717969971) (lf 7717969971)) (node (lf 12322920480632667160590) (lf 130852890460196) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 139104664576181) (lf 130855843250256) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10182981044251920580612) (lf 9150269686876188377104) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 35737953558569) (lf 78074452492296) (lf 35737953558569) (lf 35737953558569)) (node (lf 1540295949652901910) (lf 6272640672762163413028) (lf 1540295949652901910) (lf 1540295949652901910)) (lf 1139548161054703836)) (node (node (lf 319523) (lf 10603528222) (lf 319523) (lf 319523)) (node (lf 8523341879) (lf 8707529812508821061644) (lf 8523341879) (lf 8523341879)) (node (lf 1925315) (lf 6567833615037838524454) (lf 1925315) (lf 1925315)) (lf 3391803))) (node (node (node (lf 40134926082057) (lf 13087408144) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318390243469) (lf 139651802185806) (lf 97318390243469) (lf 97318390243469)) (node (lf 128107132035209) (lf 114358739402766) (lf 128107132035209) (lf 128107132035209)) (node (lf 1040495) (lf 8707908134668730171440) (lf 1040495) (lf 1040495))) (node (node (lf 113810124955783) (lf 112161125400616) (lf 113810124955783) (lf 113810124955783)) (node (lf 7852204085) (lf 9150404810258172526636) (lf 7852204085) (lf 7852204085)) (node (lf 5436465225) (lf 107763548586026) (lf 5436465225) (lf 5436465225)) (lf 2023543)) (node (node (lf 3691192343) (lf 8264852992934283558928) (lf 3691192343) (lf 3691192343)) (node (lf 106115288719541) (lf 6493992579054663139336) (lf 106115288719541) (lf 106115288719541)) (node (lf 1007709) (lf 8707628904894762926116) (lf 1007709) (lf 1007709)) (lf 140204511772862)) (node (node (lf 1026919682631049378) (lf 12885426216) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 139650796011678) (lf 8560036924712169029644) (lf 139650796011678) (lf 139650796011678)) (node (lf 15906709733) (lf 8560118003799113007142) (lf 15906709733) (lf 15906709733)) (lf 3490121)))) (node (node (node (node (lf 1204363) (lf 3391835) (lf 1204363) (lf 1204363)) (node (lf 31338833174537) (lf 100067638165556) (lf 31338833174537) (lf 31338833174537)) (node (lf 97926681079912863791333380) (lf 8707745985290935238668) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15503777959) (lf 130853024677926) (lf 15503777959) (lf 15503777959))) (node (node (lf 9597722763) (lf 1597480) (lf 9597722763) (lf 9597722763)) (node (lf 11142328850567661961254) (lf 9150359766565317345310) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 59928820162573) (lf 90169885884436) (lf 59928820162573) (lf 59928820162573)) (node (lf 7047094321) (lf 8707800052675719594040) (lf 7047094321) (lf 7047094321))) (node (node (lf 79724190736521) (lf 1144021519279570988) (lf 79724190736521) (lf 79724190736521)) (node (lf 1499191) (lf 7822284278442500816950) (lf 1499191) (lf 1499191)) (node (lf 123709085556937) (lf 134152364916786) (lf 123709085556937) (lf 123709085556937)) (lf 113643491687329514818043960)) (node (node (lf 10330573028832560971784) (lf 113259898847256) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1007667) (lf 8781442887394336833544) (lf 1007667) (lf 1007667)) (node (lf 15101305045) (lf 8707691955289546227748) (lf 15101305045) (lf 15101305045)) (lf 3277077))) (node (node (node (lf 10000343173) (lf 3482023) (lf 10000343173) (lf 10000343173)) (node (lf 94569476931722) (lf 136351656640566) (lf 94569476931722) (lf 94569476931722)) (node (lf 5302198343) (lf 101164599672846) (lf 5302198343) (lf 5302198343)) (node (lf 16846266603) (lf 8781505956480817807402) (lf 16846266603) (lf 16846266603))) (node (node (lf 9887797121270329483268) (lf 14228414548) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 4362477613) (lf 9150593953745941037086) (lf 4362477613) (lf 4362477613)) (node (lf 8707854109071898132676) (lf 9003074038853966594068) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68727597867093) (lf 8707908145663846449220) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1204243) (lf 918844288233209928) (lf 1204243) (lf 1204243)) (node (lf 135802505322675) (lf 8265096218100487585864) (lf 135802505322675) (lf 135802505322675)) (node (lf 134704470204565) (lf 130855843250256) (lf 134704470204565) (lf 134704470204565)) (lf 17114833147)) (node (node (lf 1288046537603203086) (lf 7379508360984463310872) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 4362592311) (lf 127552476479496) (lf 4362592311) (lf 4362592311)) (node (lf 1843408) (lf 127554355527716) (lf 1843408) (lf 1843408)) (lf 3162407))) (node (node (node (lf 10134560903) (lf 3391869) (lf 10134560903) (lf 10134560903)) (node (lf 7315267629) (lf 138551887888456) (lf 7315267629) (lf 7315267629)) (node (lf 99135754491495030974873608) (lf 8560081961807954444302) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 130307900154029) (lf 8560118009296671146032) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 2080514063) (lf 878301993499017246) (lf 2080514063) (lf 2080514063)) (node (lf 1089971177462849698) (lf 1144014369366392872) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 131405532684431) (lf 96768163708966) (lf 131405532684431) (lf 131405532684431)) (node (lf 136905641205973) (lf 129757942218856) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 117110136283283) (lf 98965710602256) (lf 117110136283283) (lf 117110136283283)) (node (lf 66524279136297) (lf 90169080578056) (lf 66524279136297) (lf 66524279136297)) (node (lf 16510402710) (lf 7010510435711887654948) (lf 16510402710) (lf 16510402710)) (lf 1139548161054703836)) (node (node (lf 1368227) (lf 105563719991326) (lf 1368227) (lf 1368227)) (node (lf 4228309023) (lf 104463000387596) (lf 4228309023) (lf 4228309023)) (node (lf 1597603) (lf 8560081975002093977638) (lf 1597603) (lf 1597603)) (lf 3473729))) (node (node (node (lf 110510650499207) (lf 1008913528579162128) (lf 110510650499207) (lf 110510650499207)) (node (lf 792728653582860428) (lf 139652204838996) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1044949476249747592) (lf 9003074035555431710734) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 140203773452495) (lf 9003074054247129382960) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 927828394321764486) (lf 123158389325864) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 7852171285) (lf 9371954890327439704108) (lf 7852171285) (lf 7852171285)) (node (lf 5436465169) (lf 130853293113386) (lf 5436465169) (lf 5436465169)) (lf 8523800631)) (node (node (lf 10671562903) (lf 1143993478645350416) (lf 10671562903) (lf 10671562903)) (node (lf 136902151184567) (lf 8781388844198808289288) (lf 136902151184567) (lf 136902151184567)) (node (lf 1007643) (lf 7010555471708161441828) (lf 1007643) (lf 1007643)) (lf 3162371)) (node (node (lf 1368103) (lf 14227767336) (lf 1368103) (lf 1368103)) (node (lf 4362543153) (lf 7010528436916257636364) (lf 4362543153) (lf 4362543153)) (node (lf 16443613413) (lf 8560145025396877279270) (lf 16443613413) (lf 16443613413)) (lf 3359055))))) (node (node (node (node (node (lf 155655) (lf 3539279) (lf 155655) (lf 155655)) (node (lf 126456052375714) (lf 98967589650476) (lf 126456052375714) (lf 126456052375714)) (node (lf 12953567416) (lf 7231916387398939181068) (lf 12953567416) (lf 12953567416)) (node (lf 15369543845) (lf 107763280150566) (lf 15369543845) (lf 15369543845))) (node (node (lf 110511187435657) (lf 878296495538143256) (lf 110511187435657) (lf 110511187435657)) (node (lf 1062946280693858444) (lf 139654620758136) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5302214667) (lf 97866467393556) (lf 5302214667) (lf 5302214667)) (node (lf 139654017630414) (lf 8781478939281100046386) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 44531361898509) (lf 900814494413422636) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702322573477) (lf 9150449850652492824628) (lf 134702322573477) (lf 134702322573477)) (node (lf 5436448785) (lf 104465416306736) (lf 5436448785) (lf 5436448785)) (lf 17114783987)) (node (node (lf 10671546503) (lf 7600959357463881646096) (lf 10671546503) (lf 10671546503)) (node (lf 136902151184537) (lf 7010510420318724866056) (lf 136902151184537) (lf 136902151184537)) (node (lf 2056395) (lf 8781442902787499622436) (lf 2056395) (lf 2056395)) (lf 3547567))) (node (node (node (lf 7158066364012550996100) (lf 3473761) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727649128485) (lf 116560312827956) (lf 57727649128485) (lf 57727649128485)) (node (lf 112713432342661) (lf 8707908114877520871436) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047028777) (lf 96768432144426) (lf 7047028777) (lf 7047028777))) (node (node (lf 11476787339) (lf 12080930868) (lf 11476787339) (lf 11476787339)) (node (lf 3288703017) (lf 7084369466302363254814) (lf 3288703017) (lf 3288703017)) (node (lf 114912724082885) (lf 93468420816916) (lf 114912724082885) (lf 114912724082885)) (node (lf 1657385142991847472) (lf 129754720993336) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 114910844559503) (lf 1116999922052169780) (lf 114910844559503) (lf 114910844559503)) (node (lf 93696104730989123407855638) (lf 8265069186607118663734) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 941365585509941392) (lf 130854232637496) (lf 941365585509941392) (lf 941365585509941392)) (lf 136905775456441)) (node (node (lf 84122707067016) (lf 139648178307096) (lf 84122707067016) (lf 84122707067016)) (node (lf 532533) (lf 7010591485112017682440) (lf 532533) (lf 532533)) (node (lf 16980353229) (lf 8707718976887310499876) (lf 16980353229) (lf 16980353229)) (lf 3490073))) (node (node (node (lf 13221601413) (lf 3252619) (lf 13221601413) (lf 13221601413)) (node (lf 1417261) (lf 113262583201856) (lf 1417261) (lf 1417261)) (node (lf 15503843527) (lf 8707601871202370748430) (lf 15503843527) (lf 15503843527)) (node (lf 16040943787) (lf 8707800044979138199594) (lf 16040943787) (lf 16040943787))) (node (node (lf 112709673787525) (lf 15033983072) (lf 112709673787525) (lf 112709673787525)) (node (lf 106114751766673) (lf 1116987273641295912) (lf 106114751766673) (lf 106114751766673)) (node (lf 8707854109071898083468) (lf 96768029491236) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 112434676557187077582389300) (lf 130855037943876) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 12013723795) (lf 1144026468625399884) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 9298276022413756923988) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098999269653250196) (lf 134155988795496) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 1144052860663513322)) (node (node (lf 105014031999119) (lf 9150404799263056248856) (lf 105014031999119) (lf 105014031999119)) (node (lf 35738356211743) (lf 78074720927756) (lf 35738356211743) (lf 35738356211743)) (node (lf 1876163) (lf 134151425392676) (lf 1876163) (lf 1876163)) (lf 3522863))) (node (node (node (lf 11208417415) (lf 3383707) (lf 11208417415) (lf 11208417415)) (node (lf 7315234829) (lf 136353133035596) (lf 7315234829) (lf 7315234829)) (node (lf 128106595147973) (lf 97866064740366) (lf 128106595147973) (lf 128106595147973)) (node (lf 1135037413930598604) (lf 8560172052492199690288) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 5301854223) (lf 1144021518340046878) (lf 5301854223) (lf 5301854223)) (node (lf 3825639475) (lf 1144024264971190312) (lf 3825639475) (lf 3825639475)) (node (lf 1071970524325265550) (lf 127554489745446) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 139104664330421) (lf 134156257230956) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 810731505810817156) (lf 113259361976336) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 31339638497305) (lf 114358336749576) (lf 31339638497305) (lf 31339638497305)) (node (lf 6510288969) (lf 9002758795676143108132) (lf 6510288969) (lf 6510288969)) (lf 1720444884832075838)) (node (node (lf 88253503491431971867082756) (lf 123155906297886) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 140200686117047) (lf 6272631652368769122316) (lf 140200686117047) (lf 140200686117047)) (node (lf 7047258149) (lf 6789203551122010554406) (lf 7047258149) (lf 7047258149)) (lf 3260741)))) (node (node (node (node (lf 1204357) (lf 3473749) (lf 1204357) (lf 1204357)) (node (lf 26940786663461) (lf 112161729380396) (lf 26940786663461) (lf 26940786663461)) (node (lf 565315) (lf 8781442889593360089100) (lf 565315) (lf 565315)) (node (lf 16577798375) (lf 114360350015526) (lf 16577798375) (lf 16577798375))) (node (node (lf 900803497552822404) (lf 900827138058944536) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 4228210727) (lf 900806791724859422) (lf 4228210727) (lf 4228210727)) (node (lf 15772278987) (lf 134150351650836) (lf 15772278987) (lf 15772278987)) (node (lf 7449976881) (lf 107764085456946) (lf 7449976881) (lf 7449976881))) (node (node (lf 26939175837705) (lf 927836092177694764) (lf 26939175837705) (lf 26939175837705)) (node (lf 134702591025301) (lf 8265060178308352278580) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510223377) (lf 130853695766576) (lf 6510223377) (lf 6510223377)) (lf 16577781943)) (node (node (lf 1253401) (lf 10200875032) (lf 1253401) (lf 1253401)) (node (lf 1116994424628740248) (lf 8781397851398063046664) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1810525) (lf 7010564478907416199204) (lf 1810525) (lf 1810525)) (lf 3244301))) (node (node (node (lf 4630585349) (lf 3309923) (lf 4630585349) (lf 4630585349)) (node (lf 31339370061833) (lf 139650057355316) (lf 31339370061833) (lf 31339370061833)) (node (lf 117111747289221) (lf 9003074034455920082956) (lf 117111747289221) (lf 117111747289221)) (node (lf 1117020816129425608) (lf 97867943788586) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 7453250302387237781643) (lf 12886237248) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3288670225) (lf 9150404802561591132190) (lf 3288670225) (lf 3288670225)) (node (lf 130306155323589) (lf 97866467393556) (lf 130306155323589) (lf 130306155323589)) (node (lf 16443662515) (lf 8781587032269226901566) (lf 16443662515) (lf 16443662515))) (node (node (lf 114910844559497) (lf 1008906383028650038) (lf 114910844559497) (lf 114910844559497)) (node (lf 101717107957911) (lf 9298276005921082507318) (lf 101717107957911) (lf 101717107957911)) (node (lf 1744981) (lf 130854635290686) (lf 1744981) (lf 1744981)) (lf 1121531563521933496)) (node (node (lf 101165338624136) (lf 810731499300388888) (lf 101165338624136) (lf 101165338624136)) (node (lf 1024053) (lf 8560145008904202862600) (lf 1024053) (lf 1024053)) (node (lf 1585320401323098192) (lf 8560226089090658467876) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3440927))) (node (node (node (lf 7231862348606289805445) (lf 3449251) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 24741897609229) (lf 138551351017536) (lf 24741897609229) (lf 24741897609229)) (node (lf 1646665) (lf 91268994875406) (lf 1646665) (lf 1646665)) (node (lf 8389501005) (lf 127554758180906) (lf 8389501005) (lf 8389501005))) (node (node (lf 918813498284261508) (lf 16644595832) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12886352016) (lf 1008905279020367912) (lf 12886352016) (lf 12886352016)) (node (lf 12322785372643846045710) (lf 114360215797796) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 136905641320661) (lf 8781713142954398154832) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 46730922074131) (lf 1144037463741677664) (lf 46730922074131) (lf 46730922074131)) (node (lf 31339772813353) (lf 8559919828922833928200) (lf 31339772813353) (lf 31339772813353)) (node (lf 974919) (lf 1933420) (lf 974919) (lf 974919)) (lf 14020088513050675347548)) (node (node (lf 104464276177038) (lf 9150539907251877609496) (lf 104464276177038) (lf 104464276177038)) (node (lf 69823350956063) (lf 8559928838321111941132) (lf 69823350956063) (lf 69823350956063)) (node (lf 1892547) (lf 8560054953404329705510) (lf 1892547) (lf 1892547)) (lf 3424567))) (node (node (node (lf 22541666230281) (lf 3506559) (lf 22541666230281) (lf 22541666230281)) (node (lf 95119232770189) (lf 123159127523406) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107132035269) (lf 8781505941087655018510) (lf 128107132035269) (lf 128107132035269)) (node (lf 1135037413527748780) (lf 8707800048277673082928) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 113809185431687) (lf 107214597963816) (lf 113809185431687) (lf 113809185431687)) (node (lf 64324987412501) (lf 7379508371979579588652) (lf 64324987412501) (lf 64324987412501)) (node (lf 5436465229) (lf 97867943788586) (lf 5436465229) (lf 5436465229)) (lf 9150688575524852891828)) (node (node (lf 954862087250813060) (lf 138548129792016) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 66524816023593) (lf 1114120) (lf 66524816023593) (lf 66524816023593)) (node (lf 5973286937) (lf 7010528450110397169700) (lf 5973286937) (lf 5973286937)) (lf 140204578824383)) (node (node (lf 99517413499013) (lf 11543085096) (lf 99517413499013) (lf 99517413499013)) (node (lf 139650863194294) (lf 8707601870102859120652) (lf 139650863194294) (lf 139650863194294)) (node (lf 7852564549) (lf 8781451911086266007590) (lf 7852564549) (lf 7852564549)) (lf 3408201)))) (node (node (node (node (lf 1204359) (lf 3424599) (lf 1204359) (lf 1204359)) (node (lf 31339370061863) (lf 136350985551916) (lf 31339370061863) (lf 31339370061863)) (node (lf 1663171) (lf 97865930522636) (lf 1663171) (lf 1663171)) (node (lf 16040911047) (lf 127554489745446) (lf 16040911047) (lf 16040911047))) (node (node (lf 1006739467) (lf 13087522846) (lf 1006739467) (lf 1006739467)) (node (lf 4228177935) (lf 1116979577059868702) (lf 4228177935) (lf 4228177935)) (node (lf 59928551710789) (lf 6789140490831622602772) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315726417) (lf 130853829984306) (lf 7315726417) (lf 7315726417))) (node (node (lf 10035389090457605750796) (lf 1116999921515298860) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1098979476296319124) (lf 9150539922645040398388) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 123709085573321) (lf 104465550524466) (lf 123709085573321) (lf 123709085573321)) (lf 13872496543863466164312)) (node (node (lf 10330573028832560988180) (lf 105563317338136) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 516139) (lf 6567833598545164107784) (lf 516139) (lf 516139)) (node (lf 6241820749) (lf 97867541135396) (lf 6241820749) (lf 6241820749)) (lf 3457297))) (node (node (node (lf 2483200005) (lf 3408241) (lf 2483200005) (lf 2483200005)) (node (lf 89464347826477860678582280) (lf 113261912113206) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8412670170696942895236) (lf 91268994875406) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136355080077512) (lf 101166478721066) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 9887797105876965343236) (lf 13691543628) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 401425) (lf 9298077834343338311710) (lf 401425) (lf 401425)) (node (lf 121509793800333) (lf 9003056024455457079316) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007157) (lf 134153170223166) (lf 2007157) (lf 2007157))) (node (node (lf 936845489248256140) (lf 1008913531800387648) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 135802102669479) (lf 9298113881832055013440) (lf 135802102669479) (lf 135802102669479)) (node (lf 12544308438262711230484) (lf 1605700) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 8523849851)) (node (node (lf 10671579275) (lf 1116976278524985368) (lf 10671579275) (lf 10671579275)) (node (lf 8389042221) (lf 8707908112678497615880) (lf 8389042221) (lf 8389042221)) (node (lf 15101296848) (lf 8707908128071660404772) (lf 15101296848) (lf 15101296848)) (lf 3178789))) (node (node (node (lf 2617368583) (lf 3187075) (lf 2617368583) (lf 2617368583)) (node (lf 59926403964941) (lf 116561655005256) (lf 59926403964941) (lf 59926403964941)) (node (lf 57729796874249) (lf 6789194530728616263694) (lf 57729796874249) (lf 57729796874249)) (node (lf 110016824868412175078228012) (lf 8560090987698906873904) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 918828891648401540) (lf 17047249022) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 92487031301390908245950482) (lf 1008906378532012072) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 131405666967751) (lf 134151425392676) (lf 131405666967751) (lf 131405666967751)) (node (lf 139104933028069) (lf 134154378182736) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10182981059645083369476) (lf 86871082516496) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 35737953558553) (lf 6493893499862860808200) (lf 35737953558553) (lf 35737953558553)) (node (lf 2023623) (lf 6494001601647080685604) (lf 2023623) (lf 2023623)) (lf 139105000128748)) (node (node (lf 352291) (lf 94568603549726) (lf 352291) (lf 352291)) (node (lf 516127) (lf 90169349013516) (lf 516127) (lf 516127)) (node (lf 1925283) (lf 6789194543922755797030) (lf 1925283) (lf 1925283)) (lf 3244349))) (node (node (node (lf 79791760533807327459983364) (lf 878288798419763216) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 130304007577765) (lf 123159530176596) (lf 130304007577765) (lf 130304007577765)) (node (lf 1044949476249747652) (lf 8707908115977032499214) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 909391) (lf 8781695110963702595632) (lf 909391) (lf 909391))) (node (node (lf 711647915559436422) (lf 113260637044776) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 31339638464533) (lf 7600959372857044434988) (lf 31339638464533) (lf 31339638464533)) (node (lf 44535523123217) (lf 114360618450986) (lf 44535523123217) (lf 44535523123217)) (lf 8121147507)) (node (node (lf 2080563219) (lf 9150296708473952649232) (lf 2080563219) (lf 2080563219)) (node (lf 101717107974297) (lf 7010501413119470108680) (lf 101717107974297) (lf 101717107974297)) (node (lf 761883) (lf 93469494558756) (lf 761883) (lf 761883)) (lf 140204511707326)) (node (node (lf 1026915284114751620) (lf 13422362664) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1581121) (lf 8707610877302113878028) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 8707691956389057855526) (lf 16443580645) (lf 16443580645)) (lf 3375437)))) (node (node (node (node (lf 1335435) (lf 3318163) (lf 1335435) (lf 1335435)) (node (lf 57728185999399) (lf 105565196386356) (lf 57728185999399) (lf 57728185999399)) (node (lf 97926681115941660810297348) (lf 107761535320076) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1908841) (lf 134151559610406) (lf 1908841) (lf 1908841))) (node (node (lf 10403029131) (lf 11543085091) (lf 10403029131) (lf 10403029131)) (node (lf 11142328850567661961230) (lf 7527082316872943042590) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 59928551661581) (lf 6494001592850987663380) (lf 59928551661581) (lf 59928551661581)) (node (lf 1657385143260479568) (lf 8781587028970692018232) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 97316511015053) (lf 819754099167117364) (lf 97316511015053) (lf 97316511015053)) (node (lf 31339772796967) (lf 9371810780636921724982) (lf 31339772796967) (lf 31339772796967)) (node (lf 114912724066449) (lf 1458226) (lf 114912724066449) (lf 114912724066449)) (lf 13872496543862660726840)) (node (node (lf 84122774184073) (lf 116558433779736) (lf 84122774184073) (lf 84122774184073)) (node (lf 1007659) (lf 9002803816279254106120) (lf 1007659) (lf 1007659)) (node (lf 15101305037) (lf 8781478931584518651940) (lf 15101305037) (lf 15101305037)) (lf 3293461))) (node (node (node (lf 11074084997) (lf 3506545) (lf 11074084997) (lf 11074084997)) (node (lf 128654404575394) (lf 138550679928886) (lf 128654404575394) (lf 128654404575394)) (node (lf 98531217785703672605851654) (lf 129751902421006) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906726091) (lf 9002866885365735079978) (lf 15906726091) (lf 15906726091))) (node (node (lf 95117487743115) (lf 14228676692) (lf 95117487743115) (lf 95117487743115)) (node (lf 3288702993) (lf 9298167906335885885470) (lf 3288702993) (lf 3288702993)) (node (lf 8117504253868195217548) (lf 129752305074196) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68727597867061) (lf 9003056050843736145988) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3422724115) (lf 954873085252239432) (lf 3422724115) (lf 3422724115)) (node (lf 7010591510958326464662) (lf 9150539935839179931724) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134155184283844) (lf 134154378182736) (lf 134155184283844) (lf 134155184283844)) (lf 16980599027)) (node (node (lf 1288063580369010710) (lf 8264952076524132401176) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 532543) (lf 8781713103371979554824) (lf 532543) (lf 532543)) (node (lf 106994141370981130044981282) (lf 8781713118765142343716) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424553))) (node (node (node (lf 11208302727) (lf 3416479) (lf 11208302727) (lf 11208302727)) (node (lf 59926672416781) (lf 139651399532616) (lf 59926672416781) (lf 59926672416781)) (node (lf 99135754527523827993837576) (lf 8707655914397899292686) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 139104127590605) (lf 9002839867066505691184) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 43432789811215) (lf 878307491057238046) (lf 43432789811215) (lf 43432789811215)) (node (lf 8929043885775664726162) (lf 1116998268757737512) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1071971074416656582) (lf 97867675353126) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 136905641205941) (lf 130857453863016) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 99516071190661) (lf 100065222246416) (lf 99516071190661) (lf 99516071190661)) (node (lf 66524279136281) (lf 91268592222216) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510288981) (lf 7674593222366639472676) (lf 6510288981) (lf 6510288981)) (lf 139104597410012)) (node (node (lf 1400995) (lf 109961766567966) (lf 1400995) (lf 1400995)) (node (lf 8523341879) (lf 107761535320076) (lf 8523341879) (lf 8523341879)) (node (lf 8929278100447367282850) (lf 8707655927592038826022) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3506497))) (node (node (node (lf 110511187370119) (lf 10939990040) (lf 110511187370119) (lf 110511187370119)) (node (lf 1062946280693907620) (lf 136354475212896) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1044949476249731208) (lf 134149948997646) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1144045712696983758) (lf 129754184122416) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 927828394254614662) (lf 136350381572136) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 101716973740197) (lf 7084369478396991160372) (lf 101716973740197) (lf 101716973740197)) (node (lf 53331750395977) (lf 134151828045866) (lf 53331750395977) (lf 53331750395977)) (lf 16712130803)) (node (node (lf 10268893319) (lf 9150395787665754980368) (lf 10268893319) (lf 10268893319)) (node (lf 136901614297241) (lf 90169080578056) (lf 136901614297241) (lf 136901614297241)) (node (lf 1558312547454107674) (lf 7231916400593078714404) (lf 1558312547454107674) (lf 1558312547454107674)) (lf 3195139)) (node (node (lf 3691323431) (lf 15033172008) (lf 3691323431) (lf 3691323431)) (node (lf 1441187619047669808) (lf 8560054939110678544396) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15906676933) (lf 8781505954281794551846) (lf 15906676933) (lf 15906676933)) (lf 3408207))))))
set_option maxRecDepth 524288 in
private def p34706 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3fc42d8506587a234ca831c1630a8541862b6905f8c461c7a82ec3e31fc116b62b385090b59416e0788f24a0b3184c31950578146009a82ac73f0eb1414e2a78460a0a31cdc7f3504f80e2065281dc6fd207541362fd81f4a0970f94825805b039d412e1f28ff91f4e06d4013502b8e6e40ac77a50498ace142c2d750478b4a150a803c7d90fbe219c41587ab1052401c0df50458cea1a9a821cfe502e6410641681bf0f6b1f8c3da503f8b3e14842dc503d810e18ca81dc3df0ec940e62c58758a06f0bec6cb5035909e1f3a819c19720632094817c84f0f4940b638186ff0bbd40ae7868fe6a0531f643ef886710561eac41481bf204f15dc2d84fb19f622192812c3e90396162c3ba4ffb836616bc410886702e60f5c7fd4ffd9ffa1eaa811c56b0366404e80981bea0431d143a185dea03f03c4270501d8b46150a80dc4230a7d40662fa86689a0f34841fe8d06a02f20ac4144f918c763e4280ac14505b5404e78b8196812705cc7ec40918122002c04950118b421d62807c35707fd4036306900b8bea18ca804c0dd0385401e2a685b0a00b1b4436f85dea0070ad41ff500187ae06fa7ffc351064d3ff643388209ff71eac0df4ff987ca3fde0c481ca9feb16c441088670f5621947e54ff3836e03a40e44fcd8aca3f323e9c7e30fa53f3e414882b0fbd202e7e7880a9fe320847f7c86710c93fb637e83c90ec93fae4108ef69fd3066c17981949fcf1bf41f087649fcb15ac2d84fe38b3a16ea7f0c6750ecd3f7e1e88e8c9fbb110423e4fdb90be21727ecc3c1036606fa7ebc4631fab202c3f7c85f0fdd3f4e1c38fc8901b213c4064fd18abe14dc7978ef69f9f217c4344fcd8a6e065c3d1c80b10be1e8a7e5cf27037d3f260be81a89f8f18343b94805900a21727e2c18103513f0e06f81189f831b7432285de9f7f1b3436b85de8f6720ac3d94fbd8e0a1cb27ddc5a10b753ee62ad872c9f6f01b408c4fb5905220ac4294fb38f563ec643387d89f5f060438683429f5b1c043ba4fab8e023ea6370872c9f4f06dc0e54fa58b46108c2a04fa386e215c40cd4f2189223c827d0c0a11e9d187630e861b0ab93e7e32386809f031c343ba420b83ba18741054f7183ba3dc419b855d0c3a3e027b8c1dd040e0e2c3818f709f3b174c2eb814905c13e6e2eb85cb00be08227ccc8531f2f20ac3d34f95814203327c9c5f50c613e462fa866a8f93047c06642438c820284139824281af02ac2c640d381a6003406b47b98f921ee27c7c641047d3e362fa86130c613e160f08f849f17180c3754f898c760a127c3c6131ec13e160a283091ea53e0e2ce85429f0301a41044f7f814e09027bec1e106061abc16f47e9903e1fa23dbc7bd0f6d12ee20082c8895712ac25d858c9ef709ac050823c9ef310041674f7784d6090a7bac445004d107e2078531083d3dce2fb8632841701a41054f718c3a1572798c04b1e613dbe31d86689edb169c3ac4f6b90ce21223ebc5d30d011df63be80088eff1dfc00447c9908e1f5a3d4c6490b1910e620984b908711e1e42b87c88f071e1c3d4475f8b0e130a0abc6c902ae1e0c42247578eae160c3af4f69882610e27b3c0690ab93d9630686329ec718343184421881e108436487e7108720cc4214f6180c608227afc205040e00542e582449ea3076c7a847bd90ae1ef27aec1db009a181c0fc44dd882a019426e861708993d6e31d86808407177c01382030bbe009c387818b068d131e0ed8f5b03ee17042e184c69eb7002c00682090b960902799c641048120c6209804d0c0e10d23cfc413009a181c21b47838f061e7a003c1d9043e0c7c799800705ad131e104801504811306263858109811e46418881f0f211f963c788470fc93d660ed804d0c0e07da7abc8470f713d5632580ad04853d4e35782e09ea3181435782e1001e07ea7a7c647048119be2ce85b88cdb19b42e1866e99331e4c4e1c8670f5503f62ff875481f703ec00a80fc930f1abc18386ee930b261c28685011309261e4e1898509de261a4e1c50709fa2ce24d8c36f06b20dc44d8498b86ba0dcc4e14985931613d44c24af985f60bf464c4ac7958e189c57c4f4d815a16327a5c0a70c8209127a4c6f90e3e3d1e1ff884d109e1f6a7a2c8510fe720f43f946378a4616e231ac6370b8218d25bcc21b041e2de27a1c5131e83122427041d783aa074c0eb8d549e7f028413580cc88cf119c2ae4f3d8c8e1a0a79dc7710d093ce632482409e6f191433f4f099e12074479ac1b7004d3cce30482009e63104c29e86030871191632286430b193cbe4118f2d90be202a795c1b7015d201642f88228947120c251476d8aba1db42c647858f0a2012794c5810b6d3c9e2a987649e4b1104244851109c13c8e22084e49e43110428b84e09e3f147478ec59f0b6d2a5e1c38a969e371acc17046878c8e0912342c6870b961a1278cc19b1e2f1eac43387a09e2b1c341f94f1386fe06b2788c1b30e760704787c7651e1b1ecc415886e9e1702ac1214f09830606d40e84f078bee18ba32cc6591e0b197c2ef4f0387522852780c65b0cc2177a77fc34d077a3bf6169832692431b9c3718921123e177a77dc57106be1c6a77cc3c71de93bde2af85910b613bd60bc81be9de7143c778c56b0b693bbe2b585ac8147027c051858c9ddb051416f41eb83a607aa775c043019d) (ReplayFast.packedGroup 6 0x1e8c0ca50afa15e1c5a8bbc64f0d3d3f4631184628f3720547e8904b08321adc2a3477d8efa1e6a8aec6bd1df543be026860703f5432e7da85b4a15f153c22c504b8c461c82800c9c31ff720842da4fd1a23a205431184590a9e1c7a7e0c73d0ee53e3e24184cc9eef14fc2a1816508693d7e02584349e2305cc8004b798ce613323c4c73720b91dfe382872e829f00ac0a780790efe1e224c5c35b22b9248601e80410a81219e0c5885f80c2157242cc42d0a7d215e33b86a4830b0614013484f89de193c25084cd0ffa1fda426c6cf1f81211e0c4904a884317bc210483d8da62482419c2c121dd20be37e90ca905715ac7fd481f8b223f4240ec3db1e21206e0ef8f5e9033077c7c7481783be3dda20ec36f13150b5e10c8b7883b3076416b41e9881e10720e9c1d303d107b60e981ec83cf074c0f3478190561e023fac82b0fe91e2e423878a8eff21643bf47fb907a1fea3cbc83d0f2d1f0641e87c08aab213c2aa47bf909e1efa40ac84f10991fae42f87ea8ff3217c3fc457f90ce15fa3e1c8670f8510fe40f843e8f1b207c3c6479d90661e723bec8570ef916fe41785be8aff206c2bf47eb903a15fa2aac8170aa91e0640c85548c1320542aa443f8fd610fa004c7810011080639d81b3215d075630481d5040145d600e82e0a2e70c0c3578147065e0b7a80dc5a3203545c60be81ca9df71bec77d50c18b4a43028b7c37f1f8940560f090149eff077c7bf4f6183ba3d827d0c1df1f413d2e0ef8f4a930f18144c34f5383c23d4a7a8c3071ea145b630c8f3c9e73077c79c4f1b83c23c6a343c1df0d0d07ee0ed81fa83f3076c0fc4431882610c221bc413086d3c2e0ef8f0a83eb076c0fa41f783b607da0f9c1db03e508360ee820c847b077c11e420983ba0822103c1dd040d08160ee82048927105c2494433882610ca21ac4130869113620a844c848b077c122423f83be08fa120c1df04810b860f082e085c7078417142df83c20b7a16dc1e105b50b760f082dc9ddb07847764f1383023c4a8b5c73d1f59426e1f3909a8487077c1214f8783ba3e1a7aac1df1ea9131e13484c6a2d305ec0d35167888615728b2c5030c9e3b4a8b1c57b099d4586220851908f9457e3278d4ea2bb05d48adc56b033640c477751598912130a811c1732045455e7f98026a2ab420c38d515387d63fda8a8c5f70dd21734318514f82ea0ca2860c6e321813f1e3858fc6a29b1cf487e514b888215728a4c1a9035a056c8445147883211e28a2c46d0ab9450e16186a6a283187c39850e58d4e1fc687287f0a27f1f8c43147ef8fde1fe289ec5fb0c6520a67ea84588f4b3f9441488251056213c42987a521e944ee20c86b70a7d44e607480ed004d43d62b8837300ea18a487a513788fe11e42fb86110c611eae43387ab20dd44d61ec9068a267212c38b513186ee058c7e2512f82e606fa896c5090d4d41360ed904ca2571b6c39650f78c4a43da894cfb107fd449e0a68542a24b153487b51238e821cfc2ef51218a2a12f288fc5850b161d7288ec84f0fe11e9e41587a7032543d687a819aa23705f404381a6a2330f141ff51178e3e2124432c86710ca1d9288acfb50e3d444e433886520754446410910f90ce2194885c73b2215443638286db06f21cb2885c3d91fc140ee39d903a9feb3fd4884c54d0a963c3a883c70506fe1cc2882c6db22070e1439950ab8e761be438f90ab1091407e2208519203d44061ae90ff8df61c7a87ec3eb1f01429e39d90a6a1f7031c01350f98a7e406c214866aa1ef0ffc3ec87db10ce213c3d5884d037e43d62a9871ea1e719c479147cf8f5e213c3e790b2a1e318ec84050ef8c4a39e2876c41b1d8143ae21e8460a1d31aa4873c84d21cb213c41c50b186aa42c2871c1db06294386380872ca1bf106c22c50718db241c2869c31521a60c5a85dc6e721753d3e0ef8f4ea1bb05cc0cb50db80de066a86cc3e11de9435e11a8b7ea1ab053429b50d3809207da868c1af034e06041c550cf88f220462ac81a68fc720ac40847998fc61e62866cbb916fa08545c747fd90ce1ff2864c6db0eb13cce37c90c8833b077c7994193833a15340c950cb87be42ca864c6750d4e1da4863cfef106943162a6854b065120ee41e883aa187189438f50c1885214fa85fc5a50dce150a85ec6d9208d42ee2d29062a16f05f40e481ad035203a485b50b98b4e1d6a85bc15921111f1e3f187c6a16b0dbc85850b383fe0ca2858c2ad07fd217643687c5907a1f121a0c34110b942be1ed8f0ea13f15c484f50ada1161c6a855c86710ca429a854c16502ba009a853c3d90ec942962d2875ca14712242c650a182b6009a834c5950e6e41a284fc1971f321c6a1a0c85f10950cfe19f855b0681427682987169e1f3c3c0df509b8e1a41d284cc3e506f6101a84bc375080d425635e8536a127188c3535091837e3ece7d983fea11f136407d4ff78b0a3fda846c0870359422e796884aa113020403d8026a10f1b0c38d47d590be1f52842c41b0a651f2e43387ca9ed73dac3e550839fde2122409c86710261552840c7070e16177a83fcfcf07fd41f62be8fe6a0f70ba466547e18fc61f8283cc2b307fd41de4368803907a200a83ac73d0ee941ce37390718b4a1d62815c3e1205541be1ee8ef4a0db0e040d74efd8df60d4c77e506b87021032834c76520cf)) (q (ReplayFast.packedGroup 6 0x42b635e90aca677148c2de533989061faa99bc41b1a6d42b685685329dfb05e477e52cf82a24b3a99ac5d30cd54cce3d987d099030ba46404efd87a63bf27e6c5991f993d5e7ab878ea66309f47a5828697d32fa412c824d04c22fe25f4d33117d2094c6b553318492096c5f3532f8b9a1bba996c04903f718140fd532b8cea3ad2994c6231e654c9e1e98d16939b15a44e6501382e6404a992c04b1ed14c8e841871ea64340d4435903aa63f15d42d849cd8ac615c44e6531d88d615725a2c6110c1e15724e7c9cf0ad62d1298dd08b0a6d4b562fb92d48f73074c1dcc7b907714bf681b92fca42719d490953198dfa4bb697685aea06f0bb481b53178c0209ec0fd531581e20722989c59124114c460ba8196a5fb4bf468e530f8ac61b0c2cb9208a61b106c29a530b8d7e455639b91550ec94c2638d93079f6a16ba982c6f90df62cb2981c571102a40bc38f8553032d4c063578eeca5ff003412052cf8b324b3a97ec2e919ad4bee2bb85751e1d1f4e3e98870a5f3158c35e85992411427e0ba909ea5ef0f5477e52f59df64bce841903a978f1bec8aa903a96ab2f1c5aa810f18754bc628785b2a5df4b1c23b52a782f24a9a976c86510414bae7fe92be82df120c07391ec82d705bc007816aa5d348ac26952e78d7a1c6a853c8211fde429a967c1750d8a4b3a972cfdb0f594b8e37c881d81ba2072970c37d1f794b7e35b9180a5bb444477b52db8c3e411615b9044a5b3029c01352d78db61cca96ac5f50ead2bee2848afaa5a7187c15286a8a5a3193c25247ab8f562082967c3511f99436e1b990daa59b028412052cb9dee41f683e8820a5931f2c3d052c780823da2962c4170b19483e35f920ea2bb45747da8ef6a58701cc08c52c1905a1e6408c500987c6402295fc5910b5d4af67fe8ef6a5774acc3d052b9a216286a95bc2b701ba046295ac48909894ace4e19220a563183481052af8ab60742956c0710c463e62955c37d25531dd43bc90e10e621d143a1860d0bee177a953c3dd20114a9677b83d3254706cc41089c31de94a861b98625058601bc11b529f83664a761eb81c0a53706cc1ed873b1fe94a662fe86eea52f18ec2ef529580de4a3c1b988531f2e066a949cfef0f114a463f281e8a51f0dcc3128720a43f037c90f84d0a51b40ec50d528b81be06f2944c82113863c460d98f10a40f06cc90352878c9e283a942c3dd14114a0e037898aa50339ac2988caaa4ff19f433d85dea4fb17fc21a527b8df60d4c38e5279836e03cc0e452778ffa133a93acf450e2d49ce226855ca31f05e48c7527190b61d3a937c53321161c5a936c7390afd49ae02d80f88f031e044295227a44e06f2934c1bd0f6219dc40184d2a4cf173437552658c0610c2931c48d0989498680b85b0a4bf1ab4375525d82fe023292dc55708f949660c081aca4af1cf43ae52558882137a929c5a3203a150435b8419215d494640a911d215d47e632791f90941493e80b85b2a49b120c2bf524b808e10ca924c55b0351491e2c484c2a48b10f47c752438b22157c27f841b235549060778026a47f18a4880523d8e021cc291dc73d24731c043b9523783fe08da91ac06d069606ba919c6fd233d427688e8815213948c624484e68de710f4379522f8c0e3da2672cd3919ca0854667522d8ab606b2915c803104d48a60be81aca44f1544267522589da3e3a911c6590eb948861e981b31de9487e2bd81bca43b1104294521b88f2486620c8534a42f18ec33552158b3e16ea909c2b70d4948461f581caa41f0dac38d520d900621b43b4520b8c1a1a0a7ebc41b0b2e3f5c29a5209a15a14da903c3db225d48160238434a40714cc89fd13f0e9d476e8ed886ca403133483b8762a3ff156c0e551fda23a11820cac151032a47da8fdc4a523f315e43a751f78b3205443628536a3eb161c26251f38e1a0fac3bd518f8366463a8f1c6f923c547c600b8166a3df14bc20d91b71d8947b63ba8773077619c40e184d123d7200c3d851e9a246163286ac6b721a9479e39b8762a3cb0dac0cb85530e35478e3398762a3c31e8c0c951df8916177a16cc70905b21ad28eec5790ec543662158478a0fb270c7f7907d21b1476e40184d0a3b31cdc8ebc6f90ec5182623e847f087610643048f2d0a653e668dd8f9921fd475600e81668f071e0c43851d38b9a1ba27eacfd50a6547460538f4ea39f46ec7cc8efaa39b154422d51cb8c9a1a928e4c73b238f1be43b251c58cf21da28e1c4190981449e35b9126a1ff0d7c87f51c1888213828dfc41b1e5d46f624684bea37705d41af819aa3731be483451b7808210ca84ec6bd0c4642720c5c2b7023106160c58184a36b21bc3d981c2a3671cdc3a74f2f8b221af477b8f2f0a6546c629a8f2d104616c28d7c5910d8646228d6c4d320ee1d9a8d5c5351e5a208c2d748298b2e106c4148534a35319dc8d3c4cd0d3e1e163c2883e8fdf11643f784a0a34b050c0e451a38306009a8d0c6f9233f1cdc3b2519d87de073a8cdc64f0d49466630f872ea32f180c21a5195a11614ca8c9c48909bd46462d085b88de719dc26946ed8de61714376518f8e760f4c787518d8906133a8c5c5910d7a46262d78f2f0a6d461e0c1814aa30b1864106518390620c6a8c0c64d0ead45fe1ce857ea2fb19d43b4517b887e16fa228c451102545e62fc8434832b) (q (ReplayFast.packedGroup 6 0x38c41298c188f73187c00d801308262404044847b0c4623ca1dcc01900364202190c24d19e507c630093b903ed074e30081f6806f046c17290750e161c1c39e877722d6426c3a483f7048e07c43ad87590c76198433286e727723da441e8f93123e077c1368f01006e22b419081d3113a085410d8d7c83a7398c6d28ead041e17cc3dc4037a13641d4383870b0e7a07c43ad892522d63e4c01b83951bf900de39e81f10eb2046c3ad891f04da101418790750e161c1c139909b124a20f412382e50e920fdc6b483b90bce07b40e980370066089c5e94985872a3732492c1dd041a006c780483d84ee0c3420241f1823620f40f8830d080a09a448fc395073239020f8c11b107a41d438581f10b4e16940f78f6905ca45ac3a4875704ee09c413d8f93080a0c2c4bf891f072a178c49248f98a6223e2492c6ab07322ff471c8ca5006204fc2988156923f0e541cc8e3e907b169408d82d10e7a1ddc83a891f0c761d4c33093b9277e20f248fc2d10236247c2d385a120ea1c1c39e877722d61d5c3728aa500264ee493f864704fe0a14163803b008e14a489b898512492a9639e8777154a09fc1438647269525264a485090a0624f24a4c94109ea2522552c11b0eae1b94168891f0e7a1ddc83a82c7154a0a143238687162f00848404aa5a13641d4385820722d64f4408d87570dca169c2d28f690b421c1c2ab873d0eee3cfc0678021013a49fc294847715492c462af9188954b26142948e4b1c1e0a4463a4925873233da48fc5a70b4a007c00881db03be247c3a9827f050a0b1c067491f83b6008c008883d862a0c641c08168823741d438386f522d6426c41e858f0b4a168408d85c90dde2a94492891f124625e44744aa583b60b4497e411b954a41d4385916b21364f444bf8f09023525fe1ca83991c75046e8b590750e164f44552883d0b4e16842d2858f279e1c1c2ab909b21e2305458b8ad115e22c44493855f0c4e140c7808b0d0eae1bbc301860508f611dc142827f00da04bc05882a512fe16bc08d92eb8f3220b2878c62513e12a9655284089e13364431282d313e532062af92ea954b08e441e85a10b4a163c39e87770ce241d437a855b22d6426c15293c7058e09a43438015001a007401080a702da3c246408aa4960715a4983871c95932c0c3128ac8954b287414e8aa5154625e4545429da4420f443d887c5053925e61ae8e2a853b0a7c14e80dd03fe25e241ed0750e7a1ddc3ad863b22d64a643ac870b21364f5c878801b041a20f416988ac907b1c2c41e8ce311d54f5e453909b05a622aa9eac5130b6d4f4e30281f4a7a34b543184bd7849a2f5a9e7c73d0eee091c9e390750e16426c10393cf05a60f4411d8dcd03fe27c29e7c3ad14394ed602281f2a1e341d439e877722d64a643ad80fd21e14c9e39e916b01a6169c993929895eb1cf42d28af501fb169437180fd0a7d2bd657a802127694f366c58bf104be370a9e5cbe51a9e095c68043a187423402785cf0b0b194f26983871ea78f191c11f53c583fe37ea57ac5a50e7a42043718af50ea94f0e1108d569c5715a431291150b61338e1e881ff19c5364651582d314792a9655282d3155d305658c82d31655093e7158d9104a2093c60a4d919b22095c5f54e2b9c5635b41328bfaa78300740b653b5a7724efc840801b27694c9e051913901992bd69bf853f0bfe4efa54ecaf5264e2a72255c63b095603340dc93bda77a073a9dfc023004a42029dec0f10d054eee30081f4a77300440099080a76f183c38853b582ce009c2098540a76715a42d853b1a72616c29d7c4d10ae616ba9d6c14d1f494eae2c985aea7530fa479a53a78b26140c2d740f381ea03cc01353a5813a033a9d1c6b720354e8605080cea73f01240268540a73b173c2ea8682a737170c3415399841a1c2c30c877aa72f13e4512539582f21bec2b483e127264bec2d85393a226208283ed07d0b614e46281882aa24f20548179126a19715a428490cb20bd427e80d8fa50d6e053484f538f90761a929c6c5950b5d4ace9598848a71715c40cb52ad8ae24ab2893c571224e3bea9c4c5790999449e8938196a13f1bec84f53878bfa1baa9bfc53f26fe150a9c2cf010eb54e0e16e86b30d621dd29c0c5430a7e05149bfc04b02cd4df639b871b21061d8a9bdc00b019d4de639e858ca6ef124401353178b120742146c28b051a33f289cc043008e150279ad3632272061e9b181cf039a061c79a4813808a4c5a2dfc09d01f110fe28392d080ab120c24288130b7e015421f53758b8a0b723d5c7ab1ded4dce39d92ec9a07340c1cc8ceca6e3161c25e536f814e1a1a9b6c55908f54af628f847e9deb4af477a536b889203bc2705369953e13b455053138df24c4a9b3d36519030bac6405365990e0be466452f7a0761f4c97b50698dfa41a29b1c1b50306072a8c3c1b5230d4d8616e86b30d5e1d629afc3d302f23bf40d987d10f6607129aec2ed064d3c1631d8f04a6b7169c9acc6650eb54d5e0da858ca6ab00ec067535389da4d4624184d0a69f09fc9a6c2872697028412253499dfa4ccc9104fcd82a23f329a3c6bd1d6d4a6683a873d0e0e1d6494c875aa347061c8d14b798a02120c21e8b78a68b146c2dc534382ea05cc4ed53418df61be452051ffa3fe16ea99fc7810e3d47fe2c2858307d247fc99ec3e90ee9) (ReplayFast.packedGroup 6 0x2ce628184f90a122ce26a5c63b0ccd0bde6488cd905ee34aa60ac05d033e305268bc5a50db214fa66fc5a723d1333623985f9008210da493c163203a249c2a24ca38bea17f439540a5828602940134c678ace4e32605c5670b692fee2a48551208216ba5f5c18907ca073a38ec6fb0c521c725d1c56d0c4649425c1c4f90ce62dc43b1854b0a9e16bc5bad22b09992dc6436886f1006405c2668af58a9216ba571c67316f21bf49064ad5810205840d34aa58ace1424976494da69a08fa493c70503021cbc0d588fd808217e42398434907b190430082710cd51ee6312862315c512ae6a58d0f0d323512147c26f008a035211cc623116900de83a916b006e2a9411c873d0eb616842c7801b0e161bd484d820d27a20a3c1a588cf107a231a147c58f051e233c44e897911590a3e4a6893111fa18941ae81ff1be900de2038aa50472104c83a855722d61cf43bb870b1f260a3c2d385c70baa19ac00d8021082e1684255855b0b0a072c3418409058e03dc270852d08f6009484d870705c609dc1068753006e1bd41a58381034a1ee49b389268f7316842d2858f17f61ee447e48f98c5227ba41ece2b11391ee62098e2b1d323a3c47c8cae89570a3c2d28aa50472009400981690ea6169c2ea85c720ea1c1c8b5909b080e10241c7866b04ee0b8c18c428f89562a9411c90750baa00942e3801b006e1c2c383909b0f720b7c204866b04da083468b8cdf051e33ba3dcc7b90702101a3dcc4ab0e7a1d64552823920ea175401285c7003600dc38587070aae45ac84d82e315aa4a64335883d041a3e4c20482c70f712b56552823920ea1cf42ea907315e912ae55282390baa008433282410cca2a9411c80130b8e07dc332873d154a08e483a8013004a0084385855b0eee12ac56a47b997f61ee468c4ad5954a08e483a8025006e1c1c84d8ad505c62faa566c569159a16d258bc83b104d2b5655288a504712b369c78826959316942d38f68954b41d4385916b27a200dc0ef81e103b607745648aa51ada363c1478d589593426c47683d103c200dc7464aa5954a077c0ee81e1042a2c5a552c1df03c207745d14a9d8bfe180c3ab4a8b8c4a27da4c2c623159924964928227043608cc5b84925930a08b410a8b82920324044924985a7862dd2492cd8b04c2304a480c25904b62fc211cc23908110a7614e824904b235ca14ecd83049a388a127c24f181609645f6424f84c2096c6c14239920200dc83a870b0e0e1bd439e916b21362b5496a80fd124a2a741278f01058e1d6c3ab858f0b421adc37286030c0a0a1411c8a8b130a0a744f84a8b9bd62fd46b08e111c063bb424f8ca305f2288a4c2c5a10b1e26140ff8a1d147628d41b48503160526160ff8a3c853b28044f989f913fe0d4c4c2423984721cf43ad8585054a00dc3bb867120ea156c8b5909b27061a1c006801d014e05b40e88bfb26ca2a2c14e8ac8849f093c1654a9d8b4e197c3ad424f92022b54127873d20ea4b542e180370e161c1c2ad877722d6426c4f793bd154a0b749e38a9d0c4a2e8e7148deb051e3a2a552c73d0eee41d438585c301fa101c34192d5006e1c1c8b5909b0dca0e043ab86010bfe333456389ef154a0b8c00b800f011e2e165b48ce704263342563c9ef0c4a2b1a552c9ef06322a9460a8d97174608b410a8b84974737ac1098ba2982b00f40474bfb9992337c10a8d18974f06940b54b179bd20e5c6e549258e7a41d456a85c312021c2c38385570eee2c5c3ad87570b021b943028ba7058e09ac341892509b2426c9c180371c5e426c9c180371be20a4463349258e7a1d6c2d385850b0241d42ab855b09c20274492800b039603da58bc5c30cc23c142fe80d30eb2047c096858109c21a0a127cad50b8641d438587070aae1cf43bb8247049e3c142fe87590b02305458b80d297d72fac126826117f52fae6b6825317d533362ab8ccc982b093c3008c151949333628c8476994b2f5c6bb826118052f5e1298bd698eb0c6c60cc14505c5305639e8247278e1dda5fecbe504c23362127c2470b8600dc39e877721361d6c3ab85810dca18145d393c72706093a5d3d0750e16155c39e8777264e2c5e08d868295ab00dc83a87070e7a1ddc8b590810c761d6c3ab85a50dde347c181840692ff25fc12982611ae925fe600824d17dd249616580cf0509240683a870b2136081a1dcc6251bb907c61658be88237047c09684e0806f1cf43bb89250c7607c401b90752136046c1dc8901273225fa08dc73d0eee249431d81f1023641cc01b82d120ea1c2c84d86e50c020c6418a8381154a08344bf8241001a00740b44aa58016005c0b44925806e1cf484d90750eee046c0f887570dca2404492897e930b15a4281930892ff0e644c249258e16081a0f8c39503e123ce727824d1b7907c60f888f30e7a1ddc01b93c720ea1c2c8b58f9312fd247e010801301a924060ef8647162e0902479c0370e7a046c3ab86e503e241d4385877722d64f1c1cc86311c750c860ff89ee83e31cf43bb803703e24f1c08d87570dca41d42ab916b2136240419088f31b4e09546b748f38c3e3d6418681f7008a00fc479847b063e087c56c862315a924064f7821f044208546d4830d03ee00fc5d341f1806e41d439e87770c7624040f889ef042a3332480c73d0eee00dc31d93c7064241d40f88da891e7)))) (q (q (ReplayFast.packedGroup 6 0x528e2e285d30ccd528624191eca93f158c2b68b3ca93b120c276867916e21da28bdc06d02711e9e3d388528d831b048bd549b89da4eaaa4cc0ef027149060759240a92f0f8c98554958c0a07e2985c6f92615524e4e192a6a923389c12c8d76a91f1ebca46d02f21b5522e22484e6a5774aec86d54898e7a1d6aa43c6f928c5128e27684a2a90b08ec713548387ea100a9f6c3d327d952061ec92eca8ff07bc143547d87b64722a3dc3e7080d51e672582551da547962b485b1104a205481791e4839b03c40e6521d88f6487423f547781b2139aa3ac73725d951ce22093de892f3f6c796859b0ac61af42998497286d51c627184e7088214b224bc4970e9d14de3618536a8df187c23e546d8b263f92a35c3db26e551a686e90311fc9519e2be81c0a8cb24840d349bd86ca0dc44de546382e60802a30c67728b61e14352545f856a513aa2ec5070cee516c3c2919aa8b719dc9a854598016003407b4fdd8a2e3f72a29c0dd07963ecc0e14f49879e514c2a68f48a24b06cc1e091251da1515e874871ea8a3270c7f794509da306cc1e09090996b3b4465a85311d7151561708348a8a71be41e783ff21221f642be8864a8a30f3c8e3857d225d513e1e1912928413e8e1e08173264e3c5c7d1544d8ae20dc438f4b379a420e5c678434186821d3a58fcd85049a3892584c6fb0df22c7a582cb090d7e1af45824b0996121b0c59b544b882a1572a24c6530d49511e2c985aca88b02fc0628026a2d3056c8b451958ac64652608cf930bea4c1a5e9cc110a622f4a0a5c17b0295510e0bf806aa883106c3148ec0a87f07840ee8344a87b111403553ff810e50549ff543b88fa11e42fc8f68a873016c01d808c9d23392c1cc8e90a10f158c84354378b2e1faaa1ac8bd117e009aa19c8ad1156009a545c623151550c69a887850d4d3f567ea84589c53060471447198e32152c390542f9fde5082936c6730ed241dc9a85195a32a1c8289fc1b324d923762b1913e91b7236c46e8026a85b05fc03f81a6a85707342c285baa38314648e052018ce64802a14c64f0c461404241843d234d20a60a88828a61b165c9864e9983ba3a6238ec35d0e3925e637d8978a6fb1be49be53138ad24c4a7e6c6c51f9906562b28194a1b715c486d51cf8ae2473a8dfc567237d4a3e2b8928ea0bf159c82f4f998ae23e628d7c569235d3f5e2b08fd690531584414504b8ace412a9f0c64127c12e661158b989623164458849cf939a273a797c55f1e5d43fe2b890fea37715c48dd53d98c064f62a13c7371fd94f562cf93d4851f02841475425807e07ca908c189242147de2b291f69ef7077c7bd542384da20628d5c55f0b2246aa996c3112659508639d83c3238d507e1bd8fc4a6ef1394271844926ed50762d68509104e20ec354541b89e610f4266484f8906166c427541980e2062aa0bc17d035a3fcc8444ea5882a341e380855c97071cec5c143fb9a0e0fe41fd8d049b3b1b6c3ab49459d4a0bd417d8d9c9233243448c865312893a9675282f11b8150562e785c70c61504e37e8aa4921b193c328890ca82321a47ed874ea81f167429f540d8826105c2cf85210979433620984150b9e171c291863108ed2446488867312392e2e5c590cd044208b46b2540b870e48f29f8c51f27e150263a3858ca27f1af489f5407870e4382a02c7370b2a15a437c92ec9d7b106c75e4ec99d9239b43478ecaa8071be49b954018d02139a5cdc58b0eb52e2e5dc8e13042636e2492c50905563cca16bc92517360b5c6b0822517154ffe209841508f54ff69b681ac9f970f6c7e553fb8aa606fa9fcc2c708194fde037915aa7eb078c131897ea7e710549f4c70d27d14fc6209841527df021c23c4b9b924a2e6c6c182131bb94fb60d98c80a7d7105438293e9830215729f3c38703514f960a888be990332040df53e383120d1a9f0c26d0cd53a1e36d838521c1364e13b87569297252c17382e91b3d252e6c982f11d0d251e4a389430836252a40bc0a1102d1fc63f886a8a7bf03ac24884e0a7bb352c333863d0ee544fe2cc913f0a6d466e283919aa7b716742a053d98a7a10da321c60d0c86177a954c7012551462e2b4918aa7af05e40de53cf8aea15f482153c38f6a21c43b353bf8ae24bcc87f4439808e17fc21c53a5847a08fc00693a4a77b172c1205029a0520ffa9dcc1df0482175401341d3808a074a9d2c5c303ed4e66050823ca71f17ec9b2c04503ed4d363098206a69700cc0f65327836644ba3ddc5fb0f1b00fc0fb407980f21e343dd53078b9619aa95fca3907aa29f294cc033012e07b675681eca41b017c10651e98c32081a8c7c0630409462602f8208a2ff017c102512b80be43c63098208a0eb0f6454d5041870644aa7abc6fd231d3cfe22785249e130e6c8bf4f058b2a4a6a756cf5701693a66104801b0bbd3a3e2c8929a9d1b039c0e04e8b87821cec2ca8ff49cc7113c21a8e418b860912559c3d707b22aca71fc05f1c7318641044e318202033a714c3770359384632e85de9c0716cc2da85730a92133a6e6c50f0b69249e1bc86e1124d372e2af92be864b18647b04323864a154c1914b99844e08b45cc4da9862a14f418940b7806a07a43f280b69b4f19041368f7e9b2f11c44184d8f8cf21d9a6bec43d09e6133a6b7c67709f213426b6c6af05bd356601d811d2749) (ReplayFast.packedGroup 6 0x556c0ad84791eea028c2469580a37f0f8c0e04b058f6e291458290af237e1af4a3795452b3951be35e859b0a46021c32794bf102251bc8cac811035e11e41a59194ab3b1edc521559b86ba189437d910110921f2caa055998c4a27d28dfd1bf270f1edc52451bf9fc62c16ac293870f6e42bc5828a45149246fc51886bd010e1bec856835d13e92c1685793870f6e29143db87132b321bb45828d52ab331edc0c08377211a46fa857d0af0f6e265aacbd169004d565628189f5146216bcac9c6250df60d7488a554182f20f7485947cf82f20f743e7906ea70f42bc3db87132b0a265c52285950c9e353cac98a1f270e5502ac9d13113ea56464bc8a30ab1f0ebc50f558d89ea562e21e80e72aa542be85787b7149d4a2640387b5037949a627a843d01ce49a28d4c7fd2a0d42be944903f0f6e29143db91a914921af4944933b215e140452151a98f6e4a2433784e90a46146c8d48a44a15f42bc52151a98c9e290c8d48a46a5134a24ac2430f9f4a0c3c80d55898f5a3c42ac3c37313e956163db8a4a9e8314547a043a18742347a944c7b7149e15c49449556a37f29248df8a428f4b27d43d28996ab070f4c82150cf8b9619a259dc50909f22cea856c5950ad24be48569309029a106427490ceaac321ac40a8716a9830da4ab0480ba342202ca604f1982e63c640de55818a3e108c25f50438b2a410aabfc375081951a62ca9468aafb1654aa1d2891fc914d6aa18534a5cf158c973557b8d7a55128fcc59b23f148fe2b6923eaaef3d5c51f556d94f6297420d8a6895b74c7c8e347b78f6e0eacabb957b0f6e06cc1d591252122189456d47b78f6e0dbc4dcc3ab14051edeaa3956d137107563db81d493730eacabd91251da205cc31289b8aaf70eacaba5091878e05e484855799e3e29a2abbc359147d55d61568a02aae70f3c69983f703760fcaab8c1ff19d555be2e38026aadb0ddc695517b837a066c06c917aaad7122428a84c2aad3053498155598ad20d641e381792ab1465620c9194aacf0ddc7e255538cee554a89cd139019d1e76250879d0e9d5146215892122724e7c027524589d64912813c569079e1be40b99451279e20848138f0eaacb15a4aab5563829a53062cc94c0aac318a438c52bd8846021c95e555f88463dd403e8478aabb032409d5559856a40a292fc5230cdd3be6a8b884910a6270c80b90271df110b637685870b06497c2169558aab7161c2c1901b0846497caacc5fd0979555e2ca85b096eb15e421e84f316e955562ca93098ad24c22aa9c6a70f0a134aaa8c3cb056a4242aa7c4d70ab955361d58a2c9f1715047c58542a353120c21e86232351552e1e581c08e43188c2b688150e42153c830554989de29caaa3c3ab074e28b2aa2c501215d351e38986351516351aaa1c41908fd550635f8d529c571be4715518d89da4632a9fc3692a5952fe0a694bea15f165c20d8623215d51de3879166a27f270c0bc81b307a644fc0e2848128ed54f6160862506de4492857c56d215d54de3e59536aa77110428c943a8dcb1b9436a85deaa7315b42cb841b0a661c5422c55379092421aa9acfc70c5d49be2b1926eaa671be41ed873b29ce471c435881505ea1c5aa98c50121bd3ece0d983c11f660702a97c5170b6d54964189525086942be299880f1e5a1fcc42590aeaa5b189438c4f479e8e1c6aa95c64b092554a61598116a8a70acc1ac817928a50cbe197855caa4f110428b8478aa1b0dc40b9950c9eeb10547ba55258bfe09fa8fdc7f91fb647eaa91c79302314bbe28382b728c1439e89190e6a277145c22092ef1fb91c8640a911d0e4244ec22c55218fb60ffaa8fc5070166194c252551da4fe1dcaa8dc70d0ee5546624180df037a1fac3d6479d8832054e35b940e801300243ce8152aa2f1bec1ac871aaa2b17d431755138582189489255118e161deaa87c3e3234154361599452aa17146479155098c461404353550789de039ca2d550589de039c0e291eb28b5439e3ad87590da63c02375c71921ce1a7a2edc5db0dd5540e0229494a4cf1704933550185f23682a5ac5c1296953fe2e785d90e22512aa04c5d90baa105ca0454fd8b8e173c31754018b9e10542ea8417280153ee2e09324a9f306ec1fa54f78df653d62b19208a9e706cc39c8496a9e3016c07b4709868e0cfc38482e0a45f013491754ef8c5201d45de54ed81222dbaa75c62929cd53a654e8430a9cf1be439d83db222d4f467e393d0a9cb170c2e58630a9c70c2ca70c04903f1537e3129456a9bb11d431a4c7598ea0c52a6dc09d01ed53663128d24a9af051417054d58e1e1c2478053238df24c8c8e354d3968a3e4a991c6252645531631194c4a9a3081410380670c39533e2008d32a99b02b412254cb888a157299ac5c5266953260ed81df04f94ace9598efaa98f188c76654c5856e3cca7ccc06f0c4a3e624c2c625130945e62379178a98704140de54c18ac64252a5fc73911b952f62ff863f0ccd52ee30081f8a973190433354b78bee499c31854b58b96199aa59c641048952c63a58edc8d5b1ab43a354af81be133a9c3d4a3270d52b602d8088a94f1cdca534f8187ce3e02a55c6fb0df22b72a54c5c30ba61ba29bec60504ea4d92945c67926f90cf60b9928a86770cf419d855ca4e31ce489f9270a94f50448d054a584f219b2972d2e50e9d)) (q (ReplayFast.packedGroup 6 0x38a451895910a3e4fc4a16881113ea11e4acf842710a6009c80b88c51b9613e45234609943e28c45248a4b0d860d4c0bc86fb0ac616449048609029a187c8ca4b0b88421c6c389931b010e147c80d8423226d2c261588f3295ff111c2ae471b8bb6016438d8fbb14952b8631483690e3d1c6e2d5922300b21c6c5254acb968a18c238dd1a900b24c6c522859308422cc438d8acb00b22c2404385690a0616bc412881515c2421c1a58353035e053458e4ae18b5e20847f78b0b20762bfa565c71b166210840438181034e0534846834b00b229245288a1f0d864c4a38dc059148a016438d85930ad2140c2d788211fde294481d8a308e3701645228421010e0604846834b0bb6430459885a50c1607e42b480590b2616c45b78cd9104a205456582fb0e361c6437c822d15c12b2e5858e2b159552762c9949ca637016452151a980b2292c8d48059148946be2b485910d864c6ca9f4b1d95fe46bc58e5087a10e29228d4d1a900b2164c2b49594a35310840c0870d00b2290c8a585930ad2291c28185af23522082ad0c6292a2b1cec8484b3180b2292ca8a856d0842176c02c8b31148a13fc9d58825102a48fc4fa4b31ab4642ecad081af00da15b42278b310c4629149d58825223a118c20d8a48ab470ddc51855a1829a29149218a48ab3f1894880559d8df60d74aa0559182f605640d355158842176c02c94ef0ac629145258a430a064eac41288152b325452ac5c673148d545602c8421010e38a4518910113e953be85d8a48a88300440118166a1e7146487951e5a60620928dbc2ab2b15422e2c881510d8647926a3c48926d52cc6284850316611e962ff8f6888430164389959d00b2176c389899713ea10842d086370c6a290c7f1903f29de292452291b72881108602c89970ae25454acc842129ce2942210c0591496265c2b895152b3227d42ed959f148a108452485911dee1e944108825104e290c4e1902f1076564439e870d0a3e05cc0d99327037a422c1dd80d9054a1dec7928671148e13e43534421948a566417287490a5e1b9c80d8a430842351aacfc593272126eeacf89b306d226eaacfc36b06e62b2aacec3932a2a34aaac3cd0104aa353aa8ad587132d0ff61fe8d2a9e0f3f1ca8a8f070ea94f6602593d8aabb13a433755518fbe405c605553793864e8e28493a2aa2728e420d8a34a8df14242da43fd87fa344a2aac8490aaa214aa17d42f10414e8e4108c0aa25b188c89652a58a82465c2a1526189fe54e202cc0592447113ca3751478ffa4892892c3a713e1445e93087dea1231be488b4efd8b4e0324332956a9df301240f949af85b2488a37bc36506de0dc44d744218ada14246058825102a447438f854f0dee1164230802f0841016602c8fbb0bb52b6e5b78cd9042633aa4dec1310276146407f48c5aa7603ac79248c182f20f1c0e146c186b20d9450e460b82c251422aacfef202e2b6a242c6fb2a6e3bf216acf09064d01664de95511df2176c89283c10366021c46088c5147605e437d835924424d2484887ad0f5e28a41528f03102a40d485d90a5064e0ca453b8a65073a0b542b185970fd61554a8b84850906182c02c86c0a24b021c71491469df355444de85db224a4a941d385692a2616442c98a27143a288c9d18ef8aa2716c441089c324422872952c0872176544c952834b06b242340b88fd91386208477b8a38a54b06cc952955d244242441d489c3054a208485295859dee284aaaec3c1036628e42c8900707fe0ea415290a514114a9651a92a514c5544e2b485930b6220844e18fd9244205c4846834b2a2627ca892c9bd010e0604714908d074e0d2c4f88b6f1ee233ac156822122493d2616086251e91556e3ef857724c15546857955106de27daaa8c9bd0bb629641e081b32176295c2c8900707fe0ab44fb54bf962e1a9a4dec5db137a168431b946f8e2618d45458d48a57b053480949bd937a26840b98371056a3b428a3c3a7145126f68a389bd257a0e9c4c952bd8bb64af441687e1215a0dbc4c7546d8a0635029c3c0d91e494af62b48ef70b62267c2c986e72036266a929c62505821a9a91aca2f02a229f28a3d147137945ee54e8f68a28f0dc40b99147074e3e8c1d48fd91da201b450389c3054a4294410946d1445451e1b881730bb60f047d183a91fb23b44811806d13860a940a68821217e51b477b8a631426429628f955ca13b1b9c85249bd94b2266484e89bd02e6451c7f285772aa1451e41687e1215942be1d38a20a13b42744cc50ad8796400a84ec5db02e6427477b882113863f6284ed02702e60ea47ec8a0d1386295c52f88210dce169439e946d0eba199452950959dee20844e18092a11705cc8bd505f88b23d1483045db8f6e176c527504b8ce61a146a84b0580da05340d745db960a42bc81f85db0ac61af42cc87b72b0a417c52185090b5a462c412814d102a427491a904aa0bf158c35e85990a3e021c82f8a3102f21bec85686090696187c846926f0ab2451a82fc5630d7a16640c08e29034e27d450f814d2a7e422c84a45dba15e4e1c3898b050bb640fc3db95850ad2165495e8825102a4474a378a310df6290c311850920be494c1a98163143d176e28f85daa8df44c450f89f50d7e54fa95ec5af0b5a13a452185db9f4a05840b1901b257a51bc2fb85daa8df168c7d28423010e) (q (ReplayFast.packedGroup 6 0x128c5334aaf81da5344a214a9782fe42341bd8087152e2abc55a81ff29a250f409080ef0cde2ae455e84ed1712357c1128dda8857021c8b482c7214a04c4b1393f9070210acae280a71eea564c14386410cce10a4a5a8f9308f5564e7ae81f90bf611ea375ca81145229bc53286eb13fd52de2b494b714d2280cac993aaa96f15a437d85952aaa16bc35f882513e22054acf46eb8d7e19dc32786250dd510ae043842b15aa05842a294b726d958ae0d99504ac534d7c5145627810e0b1c09890c10b4a182c85d81f926615896a6982d6ac47021c23c847b024218c43099442a0db021c83652eba5d6045ab0bd4bb050607ca671d09907d228744f8961719c558862b486230b5a3ed438b561f82fa1c04812561d870e02960d681a900b600f4052556f83b655bc0fc561b807e58662fd81f8ac2f018c84c8204ac2b585473c86911ce5585634a86931d993ac61ec86751d6151960b09464ac271abc16e561182fa3fcc0e48139036a42229ebc1b327ad583e18894e0ac1b4cc402494bb03f20a0c2e1960b814e0912afec00d01f14f36afe93cc9d1315342a884609b4336846ca82f11d11368617382e91b4158261a781ff05a6379aa17d42f2c09581e2a98864ac0b15a42da56038ffa3fbc268509787ca425a955c3e70e1a4aaab00c1ff054102d601880b4abff0c34a4a4d9b9af6366c10d8d5aabfb09641318261181949ce30e9272abf71cf4808477d8c9208fa0aac77d02a9488e79280d9058a488aafcc5930a0a16ca266c835107e1ff480b85b30b6a15cc2a484cca4af169492b55f78286059aaf8c3ef2be150662869418a32b142c8ca55f587ee0162af9c3c520054776386877a89a3134c268854f23b9575607893450b02161427085590391574e1bd908ca43713ec90d88212ba6575226ac1c3038215442a9857b0afa135483b876aabe305f40e7530185f20bec1748c9f1bc64c046ea524f85b60b7400b85cd041932c6927903a966704044c0850d1665325e65882fb192d57be1c38730a2570e1c0c08f1322de1c1488392e11f0a44ac1a255ed870a42de85b81b5282d3e8e3208f7e9da30f040d985691f4644bc76889c3022a3feaaf5d2211ffa5592af4c18106f606b40428846aa9706ccaa54f27879e3c9aaf3c1810e0a0dfca1f55e58c5a18ac810510983661cec88485b49e4f3fbc4e18f26a10f070c0e0854d210d486e3fe89c324352c763d88b1d1006152426955d58b6616d42b995d4a99b16542d954bd89f652be8b18821295d527e00c801f01ed216636e8858a0034004993545b89de516a38ec56d0e3950e62b4949e895312a4a5e530d8ac24c3208ec11d2871192e32594cca24f0d7c89352958ae24a528f7c44f23dd427e1af909ea4a315b4928484d909a406a824c59520914fde1b393f6abc718ac39555e18a9e1daaaefc6d920355776410946787c6519aaedc6d925c1576636c87569f9706cc7f789c30e763f2aae4c3e30cea5722aebc3cf0ce64feaae1c34b07fd488e08b80b124454bee28792f125f616d2a33c9c328ce570aa57c0df09f6573c2da85770ae615240e091eb295d57562a69288a8cf0374a3355d38aee16ca944c0df25121342904c0df09f6573c2d983bb10421dec4e187fd0ce2482297dc54d0a964bea793c1c1038615f479355d18a16302aae7c4fb0b66458c41055cd8c56110c23b5033a06616d2ae5c4f90b65219643287d8ab9320849fdc9c31fde1d9c3b4857d27f5571e313941cab8b0a0ca5d827cab873fbc4e183e31e4e4022ae0c8210b6556fe7fe85b298b718ac3984bcd85ea1d3a087cbcd021e316a83ec45528391e863d0902f1386209483e44cfa456133aadec44709c156ee1ad882eab731224a4555b789f2039c33b8b1d038556d62ca8591168d56b603795acab67143c94153cf87c619d49e7876710de56c680b87b320fb3f942bb912e9e1f15ac0b983e10dfa41f49e785771e1d51a62b59468a49f493c43755af80ea262aad6c35b0335458e3fe89c301be070c0e0855122c556ae0b981c2ab5315acaab45378ad214da388c9c3161515562b485548c2b1854388552981ba54a2a39c51928e53f4620d8fd0a1bb15a486e55a7879642d2ad2c2af0231568e1ac83c707fd2c4e27c8b12ab3312340574ed182e60dc476855958a1e4c6e98d886eaad30dbca9654cb8dea532a4c0c5090a1e2602a77c6170d05512628a93af8912138a99fc6650eb914de2c88536a637405c2da442f885e15023cdc5690c4651bc28488252ad21e6a989c74b1da5487e33886a4a413482490f529d856e466a90fc4fb243d486e06f921aa44f0afca245223891214448d484c3239719c48e5521ba43e48262a884d2a36f0374a0c4b0b83662c2a8d7c07308c146a6244851124a946560388118a1bb0dac86e513783820a7c3e287b0a10f15dc2d74e2b8e1a0f9c3bc4d4789062cc606f9226963b1ec44e1880310424eba585c0dd253923160a890228e3714546a34059a4460162304c4f5236d176e311941c80b323142ed871b2636147c2108087161640fc02c8608918b1c6c81f80591496108498d80870302069c0a685db1616016450f8a49235e27d22edc4212636021c71485db0e36147c585903f00b253bc5188a4b0b2205e4462814d0df6158c4fa959906ba567c99f884b08763cb490d48c58ac622bc81f8a4b010e) (ReplayFast.packedGroup 6 0x4c42557c10100e253b2555d0771b1d2aa61f48036953f193c15a9460952f05f40d69417024a2a4e0da81c891ff0f940c4917106f60292409c15123c247da3e7c51b2ba91bae0bf80ed0391182e04385a308463e9428f860b08f2056c7ba80c1237916a60d4925d035d123e277926c87430e846994485842608946f2446b86123bb2215c48f09cd0a0600b801d01f1013e9fc8381090a11ac1638087214a10ac375804f018a0a049ff87cf029a4cec5878b150b2e0dec5808b190df605b400b85a903422c641a592f929ea2c6c35b875710265892242d33b08d6021c16390a514ca013c9fc842b0dd64ffc3e7814d08d60dec24247cf810e50b40d3817b2889121699d834b090a29fc982930f14ed121699d80c5275229fc51d89e7090a29da140d33b13fd013e9fc837b070211ac1638087026204ec06c852305021f3c1638409010e0b1c9fc838106f604c402788ff05020fd247fc73d27a258348c7881111fd26f616d9015028e069a47fc47b1eba0b5a140c2c7010e04c4b06911a809f021c163813b0a4604c406c93f927fe0dec1c0846b0dd6429447f911b285a20440d3817b0f9e013cac9800d1379013e027820505ad013e23787cd009e4b6414047cf952a1f3c57648ff810e0b1c09893f90702583247dc27d11ef52cc14345a9841a53ec2d448ed828606e23e7cad726be2b3a3e6d4b51f2511ae375842b010e0b1c85293ff08d605c40be817b02fe0604a228131027613a428c88ed0f9a27a45338a710f9e2a1c01b83bb2c5523b62b48087058e429421586eb27fe11ac0bf817b288a23a409d851909d204c40c0817d0b5e208441289c30ffa20542b488ed13aa567c4ed48ed81b24f5c51b9507146923a62c8859314c51f360b8817d030223a43e68ac291d356d406c818102fa28f44f4873903664f5c3d689c31042372c59f933916811f3659793ed168d11ae04382c7034e11ac0628049050e021c0d3846b00920b1c062800d296609f22d4c20b041a184c23d446ba11a0dec1c0834b0856021c16390a50f9a11ac2d486610f4a52ec23f847b09d2082cb1288ec8b531f342e18087058e4294215953b034e0534846837b07020b1c85285a88f9f28f45338a7113d20f8437e949c8b5316a43b688f50e921f3c8c5476d875e28aa2d4c76d0b522a123b6c34b0b522a5ca5b8a3e8b531d5caff934e89272a643278a9088d742341c08087034e1f342e285c3058e4294215953b27fe1bac2fa85f702da005c00e814309261db423587570272124c2d585a90b1a1d1c9d480fe8f9f2a5c1d793968edb069c0a1837b0aba4edc3ab85ab0b521db420447cd810e069c21582c7214a4c943e68443168a11ea3e6d08d06f60e0404381a7085605b400b820d028a050c00e81f9058e4294992953b029a4ffc37587cd04fe23a48918f010c62589423d85570f9d23a6846838103f20b1c3e6827f010e069c215816d028642942d585a90cce18fc31e858c8f9b42341c08087058e42940d3842b264a05b400e8143028a1f341bd8017041a07e4a9d88e891eb0ebc51348e984e6021c16390a5034e10ac992814d211a0dec1c0834b27fe1bac31882d708fe11ec274855711d223b64f994b7140123a61c091230f9e1bbc3ab47cf86f60d2c2e986b509261adc2c6858f13e62804a7b89fc8f9b07e404382c7214a10aca9d93ff0dd60a1cae286310c8211ec24985df0cce155c39f86b50ea61632375c42b010e0b1c85285c90ba200440118f690dd60e043e6816d034d1f36043863126d91bae043863127f915de37d87ce8857021c163842b24be15dc0ed81dd0ba2172447d863105ad15de21581db03ba17442e481e1010e0b1c852857706960e041bd863122c20b5c47b88e911da23fc47a84ef0df6164c81b93088aef076c0ee85d10b9207840d681af02c618c49b682d71e624bf4474442ba7fe10aa251c8ad07a6225a215c08722d20b1c852842b018a02fca228f75285a05fc0b1908d06f6564c25190c10b4a588c798857729a205fc043943d0242534c23e457784fe1d743a082448947021c1639169085651143e6817f211a0dec1a5942d02c6497c85284a30aee2a4c3758a9f0b2615a4a5b8a3f146e287407384830d7e16bcaaa88210a9e49da550c56927912a7e5348a23146a1afc37d9554952715dc2518087058e45a421594450f9a50b40b180c5017e3dd40bf908d06f60d2c92f90a509d204e423e80d90c3e2a4c2b48a9f0df61c7c42487cb154213b4ace89f8954356744fd4a9f946e13b451a4a9794d213b45394a93ac5228ea2bbc4a3010e0b1c8b4842b288a1f34a168163018a02fc7ba817f211a564c1bd80b124be4294557857709d204e423c80631e622a4c5568aa3157e2a540ff86bf1bc6359c1128b9095274da41d78abb09da2ada2bbc0870f9a05fc846834b0aed1f3628c94988aef279c2bb85930b2a29a22bbc577153e2a445548a97156d15de3e6857709062aac5508a93152f1bec35f862516051f362b48ab115321bec312871f1f6a4eaa2bbc5692756208c3fc92d08947021c8b4842b288a50b40b180c5017e3dd4ac982c7214a05fc846837b010e2abc54b94d102fe42341a580b1010e50f406c812101de11e43378419140215dca6584a28aef2c945958b2909da333c684822516cd128e0bc83dd2a821f343e887f90f6607142bb8a7114fe))))) (q (q (q (ReplayFast.packedGroup 6 0x85c6af4cff8422088c6ed4cf782ea56ea67acc1905c60c6c00781f699df1cfc7b6933499db2d948bf8ce099b741ec68a4cc58b9a1c3c170834295cb3264a0c4ac3a4761b3493f418d803600940c6944a95770f9c1a348458e02579439848439bea089c6eb4841863a07fc1a782d329a2379a3f4c54d0b5d1f9e28f84c28f7b1c0458a92b10ee908d60ff82348f4737241cc8dd486670ccc8f447878ad61b2e0ba95ac8d934ccc95346c7875e2bc2355c20723d2186c3bc4577836615da2f5c20723d21c2c7e04251840e463c10285cf0016061a11ac2d307a237a20f4c021004a06e496241d98a0a4a0a0ccd48f201100be3d18198800f01bc0d98f18800708ec128864d048e331411a844f0d9633d40018cf12796011412e8ced0d9207cc1858c82800719341288cc5046a113c3658cf50bd61f9c67f8247279601149c7825d05ea1d2c0fb81f319f233b42e087150d92320c1828cef0d561b1c42088450f7a1e1c3f4800719b6210c0f48003005e07645b0831d2419210e32686cb19ea091c9e5825d19da125424c8ac319ed1b269c78cf900721b223f3c2470c0a07dc02293ca883f00e420f46cb84a233141238f58846b0944662864d048e08d467c938f279508d655d8b6104a233141238f5919ea193422a86cb00924cb40f98cff061633c43a582350eae2b92365cabb16c2094466282471eb233d422a802f2c92193464193cb0d933d6467a85eb008a4df40f98cff05ca14c420f87e710861d2c36586c90e2a1aac67882ff19dd2aee55d964984ba33b255dc251198a091c01f864d279604a455d41a380ba068c0444abb957603323e4c09d0f9109461288d00ac8f331412a8cd29a6b14c469a564584c6093467d53fb808249f28dfc5570e550bbe1298d0084972f94689824b1a01055e12380d28117113c045413f827e1aac1778156a24f05d4893505d879e4fea268c7b510e21ec440180df0ce61342786d1bf1e1a4172794c5171e5249527c3cf870e65590e21e91aca89f0dc4a275627ac4e4c32b20d2110b1647cab1fd1a30ab958f638291071ee61cb2b1dc37b0e1a0d1ab1cd4670f264adab1bc43d09ee134a8d6c679235958d633c96338e761d9a5c4cb891b954c662c893189afb15a427985791afa1ff4401882110da16bc2ba91c68af315a437c85790ae64bb23e3c7c7100d58c681a90c4ac5f0d64aa8d55107fd45562b186bd0df2455216cc73f05b1429e85393b2ac5b1cf483956298e7a3db2b13c8090ffa4912b12c59d0dc2503caaa8f76ac471b841c190e0a8a30594a28561d8dc24072b07c59f0a2612fab06c5a50b1957de1c281aaabab06bc92484750e613f5e399872d0c3e3f5aae2c38127f156d638186ff1e0146fe06e91beab270e1ca0b5581879a5272ab0c151202554a6a3387932a5154868179520aabf1bb475550438366410aa8ec3830e02438439886df0da25794a8e55558bf21caaaa9c5c10c1a1bc4395554187b24c2aa88d5010b12161428f8fa52b02182c0a195f70182557c85455018b12161428f8427018e12fa8e2c3d9238953ee26c8684a0eb0f5c83a4acb8bf62b2aa7bc6052c1d11b62ae846d03590cfe0f081dd067d53d61ec8a04a9df280c1ec803714091a8e32786a29c1b39241488e0ca9db081c8f495109ee319d47b890aca9a717d433354cb8b46108c25e54b7855e5802a58c2b10cee0a825c8c17b02b22e42a4ccbe904fa282a49dcea512753f5e924922d029a01b47eb4f0b9eaa190478551438c4a450a969cd9d0e66103432692d2813f027c067546182fa0722a2fc0e12aa502a605480f8a87b2f640818b628bdb05fc42f41ed84ca17b40f650cf8b82433aa16c55d0c8a53ba9f6c18102fa0fb29e8c50d0c4639b29e4c77d278e1dca9dbc631272f1c142ae536d81e22faa8d2c17d035a505c09191a4a6d306dc0e4535f8df25584a3e5339a9623b82992c3e505c54c4639e93d0992f325c17e95009b1b0bec6c6530f85da368278dc3e70e1a3ebc78d8774a60b57bc2fb940689bb1c040be85bb0b0616142ae923909ba072297cc1a5007a048ca564abf957e53428edc67901c2476c3b152d98ce613f439b919b106a4b463fe8fef1f1e153c3b152af86fa1c141a152778a0616ca936d16f1e2600f40b6525f869e550292ec3830b42367436d8b250c1d44d62b486f9226947de30686810b8618c28f0d61d039d46f60c0870525c216f4af7931d237317dc8c5cb450c6544267c090c18b0616ea833d4d11c0140de39b8fe09f3715a48dc4f71a7f61f627a4c36f1e913bb635b95fa9c5f0d64af94d95856a4ca26b3c37128bd32b60348208992b1f84af94be79e2645bc1bf81810e021cf48709239220e1b3436b8f850c1a177c7cd834497230e140d44b89ac0620825b3c56920ce5082307c7590e661cb43079122968f05fc03f81ac832f05d41af8196968357248844b3f84760b4c7174b2fa55e1dea595c92125492c9636f8b1b8bea1cca58cc0c30196009a58ac7010ef12c3e5878c8905ea323a587c2f305fa34a2581c46f08612bb6123866a959f091c11e4abd866a2af2561c12d01a52afe19a8f70957b082c10680670ab92aee00a800d01192ae655c82f905f60ba46564ab995720bac17e8d94957332541768c9a956f0054006808892ff25fc133825517cd076635581d8956b162c0e84ab186ae) (ReplayFast.packedGroup 6 0x1c04a4e818d0b0638ac2db867109d24a2443a4891804200940dd81b903662544a04858f289621d2447d1a5037616ec99d8583293a223c4a88b791125223e39c8b791122223c44a95158ce6213a5bccb7911ad52763808f8103192de624181b3240e1eb43d8943710062de449f4935927206cc241888d2b121ce4a1b91a51269512e0b99518a7ff485445c44d38f6a21c43d888030ce60f6caf084d292a31cec39c8950a6fb0f0cb1a537b8b224dd2975d5cb11753a960be8ea4a5a74b4c45d83ab11a64dd446b83c32c6a21bc7dd92eaa6eb104c00980250042006ca1a8d1711a54cce0d98ef4a5e70fac8b552eba02e3bdc46352d38756234c933d39d2475493e1d588d2a34b104c009802527b6503c3708166a33f4e4c77b50d38dc24cca853d1ff03d31cf40f44e138df2429a6f5c6f11f7133feb22964699eb0fa42034905804a176417183830026177436d8d9d18ea0c5c0b4906b04ee24125cdc5cf00361c140c483e504120d1a485d09712152e26382818928952d2e063808302752bf697585ae95f716145cd4af58b4a14fa427c43d0836213a579c04903ed2bc61c186db25a52bbe2ce912689ab120c2bf84d4805f1584017930c952f04145a545bfabfe1caa04ec09d26f616fa48ec16d001657f248dc381122f058c0d449158e76471c7f893b29227555c2a5919e921f15ac834490b87061b6c6ce93f9164a33bc67a90e321a52426012816c920f18a484847bba6ea07e2363c383081912ee4f784bb063a1b1c1289570897727bc25d87bb06b62642482c6db1b3a2c9486947bb87d2286c1dd89ef03fe12ec37e903b10d640d4194817513211b1e4f781df03ba07840ff86c68a6f0e1c20644bb82fa3fcc11e853709760e048468635158e27bc18e86d5231e47a47278edf052a31e236ac1ff1c2d14ee1588ddc897714dc4f7831d03fe12ec00d802527fe2414a7e8917040a0b6c31282d31bd512ee4f7817d0a6e07fc7f9823d063a12ec29d911b202a1b1e6f883991ba514ee31a8ac71c2d12ee36a89ef0a6e14ec0be8b890e923fcc18e81dd04a212ec103918f040a45fc92783bb07d258442e09267001604c40fb80d525fa1b1c28f8af32a2a2bba36ac9ef0a6e14ec0be908d0c6a2b1c751453b86ba0d3c578453797121d240be8ff3070e14dc2e085cd0b9e174438190b722921bc45a2872e8a6f05f418e8387035a45fc846961f27ce2e244f7853b0f7614dc319453b82fa0c741c381ad22fe0204846961f27ce2e244f786d503e614ec29bc5c70b922a5c8d285bd19fe14dc57d8afc8dab05f41c3908d2c3e1b5448390b70baa2424340867503fe189c70949078bae1a0433a81ff1c391b5648d891d216d14ee0be93e70e920c7480a853a8a6f05f484686fd07be1cdc29b89150daa242229bc17d211a1bf44838a97234a14dc67f80f1142a1cdc2ca8aa515e9241e39b8913120e1b562ca8aa48a770e1c0be81ad211a587c9f38ff32bde1ccc2ab86f50dfe4f643788fe30a76101c20683bb025e04a409181c90b12138425f86d52292246c485890e97132864554832095ef3a4c751831f1c2d2bd627c8af68e374bccacf4537952e4694b08435381e21a12190ca1b2b5a28645c48a0b142a0f6433a910b10da21bc4019017064228245f5936d01b2284427c8d6f09a615cc57a4321a21621bc80b886b102a1bf49be899102fa5274503832127ce446c50b8a0d06a64182190d10b10de405c9be899102fa52745038ff310d23cb445088a5029a0c840078ad52b26284c29b8a1686434df44c886fd221621bc80b886d100621ac81a873b0cea228445291a3293a281c169871b141a42341a5832106451c6e45088a50a122a94a238dcb0ae6283c509941b02b6284438d8026a93b0e0485d9654a6fb442c435903502ea56ec4f7490b922652744854b89879a56b450c8a1517120624885886f202e4df44c896572cb30e9c5035657a1760ddcb2aca13211a1644b29c5ad14194df62b593a71dee359ca378a0f1426285caef8a0c9713282481d886b10de40bc80b8b89132215ac9be8ef71562281c509814d217d2e261fb817d114222941f78675039e3cd406c80f115aa284450984f9171157ce1ab95f2aca319cc968564f89f219cc5c4564d87aa4df281cc58520714df637e937d2075592e0e48589203d54562b686232a295486436880324894e263119090a3af05d4038856f06ae3c1ea90819a9cbb1cf4783492190ce2484044494b887a13d4339938923ad24461088e5c8dab175433f89051222252a16cc6d505b1592658589d6855b0ab44f755ad9f7628626cac3cd1b2934f63428d3caa1353ec6a8541987ae34ca812c1890e1a40929bec7d31ffd11460ba86fb21fe11448dd4fff82ea0b4c7ff5335a58e3bda999c1630a894b1e3888820a5630dec92c4feba0ba3faa3c2c43d09d60ad433b95090f0a3e3a939c1632c3941ee27e83cf09a113563fb84a489a319cc26880df09a9413e50685bb1e3e16843368a1922be283a7eac6730c9e3b927b3c56f209d2b960b980dd15ca071278cc51b0b7907ee9cf81fa9beb180c9634df39ece49ca6f4c561083613ac21e8fd49bcf502c2dd85831f8e1c04982933b0c65375e337940f0bf211bc319446b8d5e11aa673cce70456330a6ccc1ff069e356c1748de699ff33fc72d8df3041e366267fccff1b02)) (q (ReplayFast.packedGroup 6 0x13469ce91f289970ef4999418d8d1214fa090c0f9119e22c443b8121031a0a8e85d83a711510636458877910ee048446388810b4a0dc43cd88b482431de409088b110f222ec0c6867701f2252429294fd0546188c9ce8eca87474e9c9159244854725242928941127e24f46e588210ffa22ec9a885d50042173c00d82450d060efca838e0d1d5e23841f5820c831b252429288bb082617542e7867f1daa3aec3398946824322fc45a8779116221dc43c943901f253f445d887b0b2213cc2d78821104e20ec43e818d1fde508445d85a70826105c2ea85d9004a00843118883098a12f4064812d0242235c45282410e7a0af415192c509a2388c62e82e30362132c72b83a30afd220e32682b5283906362d384130026105c010852b031921f6458877910ee21e445d887b09e650e42d788211fde50842d38417004a008446b81b926f121ee3bc88c690f303e4467487791a60eac45847798bba22c2344c6e702cd17761d58fbb11a5134e0be94fe89a313d484944a387823a32003c57106e6001a19cc6f90e7615a4a4042a38baa173c3419640851b06cc93442899fb644ca0c6c4bf097a199406640ff87d643f40c48ab481f34b4c07c80ff051a0ce40c689390b2a223445d84fb1dde20b43cc88f100de0384ad2418d831a0a22146d2670513128c146828911a60e0c2098d170db60a8c48244a38672235c2ca929b112e0ce42ca88bb01fe235c27d8013004a008400d8cb1171250ca1a1c59309062e0a19ec6e120350ce644788c685c3037c39d84fd09a50a3644788c711ae03e444088bb01fe223c44888a909f63bbc4108fef051a154c8e2428da7ee2272145c1b3067903fe07f88d70512063607c888f1176004c01280210036063444088c709f222fc145943302ea0a34449889709463202145c289051622a41c180f9111e220445d88c709f222445cd882b112d0a8e20a85cf0b8e3ee49db8732831b004c012818d2c46059a146c5d50b9e0fa43418b14851703e4440828905ca00942ec82e101f2004c0b3818d051a4f94145428d8e0217642e3837d07ce426c6f58342851700942ec82e505c2004c010801b28660b4c657418d8e02104c2a085830eea4cf41f3818c85134b4c45840ffa5a622c43b080f9117617542e783d90cf21a2443a828d01fe0a2406c8b890cf20f642ec80250b9e006c171888b041a1bf48e2886d0f8a0a8c14583991bdd0a8e151828b83fe2212144c5d5004209142ec80250b9e006c5f582e311160834144828b1c5a3744169831f11120e0c71a428b84760a441458887058e3782144cc6f18aa21dc62684010512318207fc5cf0baa1a24010824501f222ec00d888301fe039c2ee8c6f18aa08ec44382c706710a363b085cf0baa1a2401088bb0036134407f828c867331841cc828918ca0ce462645dd8baa008412285cf003608341fa8c6f1bfe0a4471e428d8cf213442ea8021048a33f4620823b01ce0a3446c82c71a1d134633c83d90bba13440ba88788bbb0f9469744d18cf2176401285cf00360b8c10684d110f2349c68d831f19d1134600980250042006c1c1943307b21bf48e2886b206a3ffcadd88ea81f3177443a887b0ef2587c1c380250bb2134418e82e30bba22ec2ea80210b9e006c122820d01f21a24070887718720a4c61b487798ca31ac18f8c4c8ef3223c44884d10bba22ec3bc887709a21de443e888f0bba224445d887524421ed4438903b2b9e253a43bc8e510ee239c27d8cb08ef3173c2ee8701111e224445d85d50d061de41dd8897118e573c43a48dba7ea25fa44acda11b1a0bd46d0487d87a60f54473487ba5a622ec44784d10bba21ec43e88df02fa24ec49b84fb112232c243ec93709f60f4ca5744d1a5a613449f5892890f3004c0128021003650ca268c5dd111e22ec20a887910fa24c427e93e91712240c4a788e50776134243cc3870bba22ec00980250042006c44a890311de21e427e82c31212236cb0f817d2452073c499806d01b219ccb019522921352bc90d83db0ce22c544994903870e17542ec85cf0b8e06043828e99068d22561dd88bb0026175401280210b9e006c9f5887909fa52bc46d961f0cfe03e433b80e11881224648488c68bbb22ec48188210bba13e448c8dcb112917762ee888f1122253a48cc90310424baa2eec9031042223c45d92d311620e1c46384f91b9622542d68b830bba120c48c8181211a22d248cc92b27e224b244ac59526e9177681d84f91b9619cc2ee85ad16e2120c45f88b90c1622d2448d2d3116222549f888909207443c48149098b2a4dea481d2d3116222449f88895070e173cb1e89430bb200942e785c700360b8c499820d120618cc3138af6912b173c2e386332815224e0d988969123171c2ea92d31162224433385d9070e009401093f90482246472893eb05c60e6474a4891870e104c00985d50b9e171c68b93f90cd636744849249035e40f4af7488fa5a622c42dd859f1172223c7dd88931bce2242449c8bb111e0e1c2de85bb0b0a224c44a84e91f764fac44b88d30366120c39c94370ffe1eb40d992211a8e21e244acfe300260094010801b2869224e010801b02fa48a40e4812501f1223e447889725a622c47dd93ff23fe224646b88d3092a22ec2ea85cf0b8e19fc3338fd4911f4b4c45d93ff1f7624d4440888f090622440b981b30376) (q (ReplayFast.packedGroup 6 0x28a48ff89d91bd20f9c1eb8fe30dda4d1c5134de9885a356c50f8805145247fc4ec81b3145615c40c7836b0e7a0e3c50e835f07a637a451386bd2abd37a63a1873d0b064af47c54d9b82a22922402c36b1ab6563c1b5842d100a3636abe89d8900b363440287430e7a162c2c18d9b29ae3e2a6cdc3e70e1a366c7154d8d86d610b451588050b062874ab291271049323e0d995829083162c908480586d610b45158a270d7a55944128815251e27c23d3c8050e9d10b61d7836b8e7a363442089a51bd22a141b5842d14ba323c54087a70b061e6a647c73d1bd210b44208d8d1fc6280c5428a5d0c5226940b586ed14f605443618635196d10b639e8d8d108226946f48a85085a1e9e0b586ed14f605443618c8e885b1cf45018d8d108226946f48a8506d61d0c2c18f8b029a3f8c5408dff14d2406c35b842d0a3e25bc03787a7251d37fe2b8862523ca4e9a6f4cde90e7a23444698d5b2556293a6f4cde91b1a1d0c16e873d147e37be1698fde9bd703845394de98e7a363442089a50776356c52783e7147e0fa44f581b305a60d4489787af206a0c8c0ff8a0290831cf46ad8a4f1b1a1d0c2c584d113d637a41f382dd147e4d2454283871082280a6f4c73d0b16356c52784d113d623444698d8d1bc22a146f58e2b1bd137ae6ad873d149e234c4688de10b1613444f58d8d16822a146f4d349147d37863a18b15281625fc3214ddb8a9e47f44124dd18bf217dc29f4da193864a7a6cdc1890692074619281d096830dec4d78b411f5e051471f81ae9b1b1cf45164d8187ae2b926b0c1812ba5356e39e95469a8f1c0487085f70e6134be84481a69a370124b0c4d0f805604fa67ec2f505e6207a657c37703552c0e2fc8b0299370eac50c4c97865a47a2637c247278d31ae00a86868447088c4f747a580821e92632c63b0d052fe6632826704aa2fe2632cc0d04a63892630c36d15a131762e085c30d01313600d802101ed30961498e1e983f158484244db829a4c3224ed5dd1ded126624c8c1f1d761274762449f89b6163224cc4991da6126c61844998932127c6124c41902a40bc87a4c3987fe3ec43b34c37802e007407b4895a61e2252603c6811f3e3e225e9cc9705e60bc417a8c9a97373c541f64b838b3e16846a54b7997a6301a5b8c3cf1ee12d2e21892652aa92af62ad8abc83db00cc0f64b4186f63c6a4a1c50112852b861e08b4092830adc4a041978ae2065a55ac51f169526ee2cb8de883b3164c0ec49af830258ea4bfc701260917be380872a883f17bc20f47b78e921eda4a8d40101f1252e01f95fe929309d49c741d384f6074a056c0ad2a5521662d1885885530acc1548a0a88233d842e58f7e80ab104402a49478b4e26ba101c33f0405250e2b18fd092830384a2e493f89de50c249ec49523dd24ee2b68ae09273141c91349378ae2483a49ac0e125dd24ce2b3946e8def1bdc4dd47638ec624b683b963692571a9c58b8dca92531c0c309873092331e4c3cb89c3104e421a488cedd1b8608b45e1490f80920c2c0f949099aa2353c3458d48885f168c2174905a5023a0a481c903120a360410d8dae920b08541078e6c920738246ed82271abd210e3468ea88447088c4818d9b042e087c6c14223920a210c111822b1bb924166ad8d5704623582481c20f042a2442347cbad0426368a0fac1f503e6170c97f44ab8956240c34786931a85240e686868b1a1523c630683e91f3d23be0c4870891d727c40ff8a1c889b113c22648e79aa235043468d4e91c30f3481b48df870e48a22bfc5d50b8e15fa444c4fb11112006400886b1295236629f83110a811a261e68f9a8aff5034344857e9177000c68648938ad657cc7e793a6911f580cae0488d89da164c2a5854f0b5e48ac7c7488b9816417441043a38ace0e8a444c3cb295d221e2c9848316e24b443b188210a9616ba442c3c5201d21f67fe94cc8ef3189c875457f8826105c290859f097d04861ef890e81f303e4467812111761de42b484f910fa234c2ca85af104220947f7881510f2235c2bf93f311a615a42ca85af104a205400980250042006c4408885286a1af4947889c910b220446985690b2a16bc4128815110a2274209928f0d6e1512442c8810ad2234c2ca85af104a053444e862506e64c0a2bfc013004a008400d857f286521f627c887d11072084b02487d80260094010801b13863fbc43c88d71552426c44b9221286521ee2098415282a11da43cc73b23c51de64638013004a008400d87791fc650d243bc5a1214d1de67dd88d30a5e176407c85c71f761ba435e8d528d130324334440586ea10120f4caa903d106362d28413002600940c6854089a30fa48b8412190f222c445d8013004a1054010801b024213e4344943309a222049f4942f11ad13460098025117622c443c81210042006c27c8689286615a42da942f1042235c4e18093112e0eac469873d09a11a262b485b5104a20542bfd59f1139048607c81210afe433446345dd82fa42322bfc8b10afe1774463457f90f222c445d857f0ad222fc43a84f91b9a50bc41288d7102a493c2b484130026009420a8021003616942a0853f0d6e1b9ca8b816727d250ca2bfc879116222ec00980250042006c2c8887509f20b145b385b311ae20b43f083ab11a61cf42bf94330cff0d6488c457f8e1a22ec2c89209112e) (ReplayFast.packedGroup 6 0x2c1e9b388a693831bdc4e08c61160d3bbe37d8aa09b13324c17e8d88965706945954e3da31e45fc0984d758016005406a44df882a105c26f80f8963f2c7c71e824904ba35d271ecd8504aa35aa58fc25904c62c7a6e4c9e701ce29ba67dc0a104863ce43ad4aeb81422baa676c38325ad339ead789fc99c34bfc0fb4c1f8b2e307a665c3d907a22902643c8190efa1d6a60cc23b292130062d2873f0da61d625fccd550492355a5afc259049a3722560c3d707b22b02587cbf90492097412d8c0095d700ec06a4ae98b9a1c3ca2a4ae7802e002c0b64adda05a1cb254dc00319f52a5605581c8952315a42d741fb8b4a43bc0fd8af48a8f16942a34a8f83f614fa546c50f154126d600693c082cf00f40b349a9a2ea09024bed2e105b925ee1eb89ec92130a9408a8109021d23c62e091d290fb0c349e946318c26462492c449787ce26ba249c50f072b0f5c757431f863e339c670431f863e34941088cd0863f085410f8cca853308545af429180de0d6c67640db858e0e5420380db07d20f9c587831f13fe3f8c14889d513e627f414c81b324421ce406e87ad1886125c07d93d513f10a4618f829113fd0c7e643839501b616ac20383e707d20eec48e89d5140627cc0d9873d20e638f214cc74901ba16ec2c1859f140227e42de87011a8e48e432793dd211e30fa148cfbb1405079e58581d58a1e21f206dc395080e036c1f289d5140a2b4c58740db81b63f8c16381d512fa2b74575829103ce2a6c06e8c4301f65164a7d8f2927aa10cc573933715d10a462dc8d410b3e141c57441d5872a34ac06d8407058e19d46a88685161e0a442de94fb0a2e0754621809101ba2dbc4d48071151d07560ea89f28523317434285bd1f7616ec28994fb1a9616146218d4f01ba518424940db961e036c50241e7872a34ac643840703aa35440f38ceb231e206c62182951a01079e6a882990526310c68081c704da09a4b0589090b86172c2e986330c6231d4391931c83ab1f5c8f494fb19d6310c18f82911a3e3404992801d0d0d036e6438395080e0b941638247136a25ec33a8c431aa2037406d91e9151a33ac1488d0104d209ac4788cd917ca352401981d503cd26d61ca840707760b1c37e94f9152226d454a8a8f1dde45f24dacd2b0cea35443eb91e919d60c7c68f93251832005c0078183036a324404681c916de06bca7d8191136a14346a04eef9fe25742548c675072a101c69594f9152235443eb91e919d60c7c68f9325030606d40e494fb1a82143c4ff4a91952a19d42878d511962350434285930a222a42694c50f25823bca68ec70d03120d1c68ad641064a073a66dc6712c813326070945a961f0b1c4ac46b185da33243588b0f001e35b2664c2ed29ae11ac2e294e119ad322633a8f1a990f0e5417a89f095a706cc77742f585da0bd466b8f8505ed0bd656982ed85da0b9c64382f105ea3324a7b8d1c85db345466d82eb05da3224a7b8d28990f34541798c869f63162c2c293588d632c3ca4a82f68d5b168c0db80c3091a1ac42c686650cba1ab27c5d4f72c361cca3ebc5cd0fad3e26a338675106a1a9266bccd705f60bd46654cd79a520bc466b4f818b4e4cfa569cf7f161e3d4c0078ad29eff0124a6b85c503f13dc63da887120753bbe39d8f0c9d5f03740d981c11ffa5812662c91d140523be9b18189039e23bc6628f6095af0dac7c04395a99e3abc2008ad706f63e249c183951a3d2b5ea678eaf08023dc483a8ad71e2a0e3a56bd4cf1ee2100475790750e1a3bba4bdc97b15ae2b7428786752a1235027b8cf711efd3e261ec83d115b93dfea7a94ce9ee33abc7b89025071d3dc62008eaf1e293c6e863919a9e2b1c04777c36b0ee93abe2008d3306ea0f444f94ea98702024274cc081035d1dbe2c3876f09cd3a3607091ac9caf05f48f09170923b27544ff89f3123a57ac5004e35a7be27ea48ec9f3123a27fc0d98e35191e263c1e981b3280e0ebc4f886e11c7b3bd44fe4e35a056281248ec3ab13e91ac62d1926285bb0b74b0986b10e590a06140891c9c5b16242c280c70a2a03c425f8041026504de07881369c4b12248904b058a0645da3f4c7930f2e270c41387e90379250e58289429be737cc1a24e23874e28aa553c3bf07a20f5c5534e0d93e60dbc51e49c7936626c41b68355138d2b6632f84c48c8b19148164ad3860e52524d9cad3136626c44db4ad395b22b4c1af8ade95b30d5c4d88ad89c13179c11681ea9bff140c4d04de98cee26726f0c5c1260d1ad636686b497a7169c26149d18bf618c24e7c5a7097d07361f481cc939b273c4e6855f0aca27425a0cbd329ae2252420c00b23e1001e06e8006900b145426f46eb801a4752321c6eb22ad15dea6b8344885b374436e872a86d710b4420880513260dac50e83e7168238aa1b5c84106d627c42c5880513261344515835d0aee27621b5c58b108220144c984d113b20dac8608a290b2a22a44538743280e502caf2861f0bee378451090210c8627c41f385670a120ac43088a1d0b5e5634410913f1449363696395649ab70ebc4c948419ab610b450f480586d60ebc8608a2906d63634402858b242228741ad89f0900b20146ad8a1f1bd227641f48b1510823a6c1be91e911d63802420cde913b20f444208a1c9bd34304514957d06d520161b58d5b0e7a20142168a1f1456)))) (q (q (ReplayFast.packedGroup 6 0x21564cf964d1471079e53e947d14f107360d98f0c826f298c09b81e71472073455d8a49162629e437d83590ad221548ea871e962b15a483c4b13875629ec743923c957707340f38a39026e2aec53c8b1314f6169c8f08a1304760eb45138381190e483c71b4b13839a079c51c8137108a279455d8a790ad245dc4b488bd117e16541d78a27162616b42d78a5709f2021c8368a6d2b22057c9208f249627489c4124abb826e079c51c81cd108a27941c389af14f64784743923b14264f1c51382dd167d26be2ca83b1142647bc9fc8968908b22f445f817d15520fa48b881cf14f60ebc5138381014907364cf81cd03ce28e40ba89e507a606cc0df89c3104215ac09b8c8f126616d453d8a5709f247845368a131e4a46a4155823b01b219c489b41cd83ce28e40e68a49077a211441687e1216227f2422c56b1de624cc2da8b1512d107360f38a39026e22f445f8aa914f6165432c8a7906be1bec422896927524754550850909f2295c5369501039921162ca850f250627f232ccaa914f616541f488bd117e1c0478a933d0706211452b850919cd079e0f38a491576279432c8a792a7a27f232cc1e7149226bc09b88bf0756196453d4abba24e04da4d7c1e71492267c2b589af157627941d580931da20e9c53d89c314f220841d485b51626284a55dc9af03ce29244cf8137157629e41b883bf056a0ffc3ef90172c0a24cc58ac4f92242295a55dc3eb22d640aa4d7c1e71492267c09b870d12d2143c1628ef3104220b441389c30f3220ec04989e507d60624b20921122a6073c338858901b21a9408b91950c9a02c452b84c3098a11942ae41e7826e426c53d81e712d20ec41d78a13144e1916163957e86530f9c1be840683cf0ca44f281372136079c53d4329826e426c53d88bd117e0ca49d4921117d64db4a8080d914da2cec52b8677087a4ba46334329831204dc1f389690652267c68a89ae8653062409b909b14f61c3477988250f7e0ca453c83af144e0dd455d81fd254227f2194c18907ce1c3458a837d21fa2aec2c581d0826f29f439d8e8b026e267c1948a390dfa40ec435886f1fde205480b86451492474c4b49201251229e2900c8bd117e57b491e51d38a1e474c9788dcd14da15cc2a492008c8b29f41948a391d1604dc4cf86451d2e4aac53c4e97947222f445f8fd311be57b41c38a27202a27f48bf96088c8b29f41948a39207621b441d89690a1e411432291d514f1191653e8329147240ec436883b0a1e3a2c09b899f257e411430f867510de405c3e2873b117a22fc7e988df070e00f49318a7b0b4e2bc4af78733144e0b740b686d705a606d43228e96a4c71bf42ca8c6725da295c2a48e8d13fa29b49c394b6865304dc4cf8e8b14fa1cec1948a490786442c4378fef202e498c4b4926714f215a49588a570bba0d2c99189fca56314246ca5267a41248f2931c50f23a6373453685491d190ca67458137133e29f445e88bf07ca57a41948e5714ae25a453c850907b2531209bca7d026e43344b44137826e29f41948a4907861cec15a867518720db44fe43299d16062453e873b117a22fc1f28beb26da3cd40e580d914da54041ec84f92c86295a09bc56b1d1629f439d8a39257e1bf481d83292c9a21bc5248a27202e3bcc4b4926314f2242c53d859507624bb450984e909f20324163813714d9498e81d886b244f20549404e8b94fa27940d99269256208044b4922714923a2c5708a7b09f2499a100cfcb104237342a6854b0401489e6b08a570a12489c6b08a5707b6478c53c91c910da200c99491610556498a958c9e5279e267a852c08721494aae81d886b102a4a262b49281ab3e27f2934c9e514fa3d5c51c52678752498e5368efd142548f61d38a26a0570eac53d432982ea0d5c2b583bd0e763fb437e902b10d640bc81a819b065208644fe52279e0a29ea907c35d13f94826af393eb2bd9449e89392109f7b0dfc7de51fd8b4e522232cc5a72bce0dfc91d923d21c21834366865929112c4e06484e90b4e199477e8bd31626161c36d875ca3e346240d751ef8a1e56fc91051e3a21a4b8436691e2a3cb579c9f992aaa3c71c148838181070e4f9c3188576a1931cf486451e18b4e1994a4451d58c4a27f28e9c50f0f26208441a95d125e2295c8d6c58f244545de9538ffd1b99458607386f2a2af032ca3f513f8bf6181439751339202090c60c512f83fe0d746fd51278b1643f23bdc7010ef543ee06090fa992b12c41434855992a2152815c3c906ae15ac8155121a0b629b288cd3931b99445e2878cb0a1eb0fa478a50cda2223bca85bc37d1f0f06241f28705068e4abc7fc81b5039e425c7a98f86a14f4b6c398502ba0560ffc849c575222d41e66e68fcf20f1421604391609da30fdc768805912d1211e9588847007a507a83bd1530b7540de2a687b3201140ae7f683572251403e1c090b69fcf4e649e64bcd87ca3cd21f0c7370dfa05e41f08fe710d221ac7ed90350e9e2f349ae47f787c6039c8d6479d8ce61cdc2cd864f09064b443fb885b0f391de62b780750ef1127e33b9428815305f40d3406580ca163424f80a89fff553450f4fdf97d209f44f74fd5808a58627e8d65914153ce60ed81df163e09fc4504d9b9b36265a794cfbf0ead26de4db89c09e3737ec75182211759318647485b0936f1bdc1b18361136d) (ReplayFast.packedGroup 6 0x3ff633c8ffca3a71b840b190d3070a49ccafb88fd0e653f3e7e795f29eef13b48e99352909b168c4264dd18dc23ddc6e891d8a3c719e4a908d8ea3bf19e44469580a3b31c141bc872ea3ab579c9f5837f2291474e91585b2a0e31cf48384a9f89de2a7a8e2c4e101f121163278844a3331c141bc8fa8a32b147cae65161953216e2189c3130629437e27f90dea26f32b41a3512182fa49e42f680269be70dfc0be94171be606d498a50d5995a0d12331c17f00f606b2212c6630982130c21291de8627435418951138a26464a656c55d0c3a32b2884d1990d5137ce0be870506fe48248b7926d0bba05146f94f738e5a3dcc398429385263402882c17d039216143ac50c986d643f268ac18106ee0fac68a90209c23189c23146638cc63842592cb250d510d261e290b0860306241f5870d20420c041a450c789ea4582862c59f0a26456281ec5092aa1408638683eb27c5403e7e0865b21012a56343936f15293ff607094b69fd309fc7ea82829e831684a444c9f83fe327a6edc5cd1bb53abe0ff8de49d2f408491c4e95a4fe03ea54cc5850391247648e8a989caf16848644d6f81c235ba6f3d39b0c65376e2e9868295e303c4a2449af81e23d0247ac6270d4d1de627a8778917f19dca0d47558b4248ec39e86db0bde40343aa4847856a140c35348458a061a92195c5bb0b0a45c20f3d27901ea009a0dec0e12c6d04de0ff90c52b3d01ae076806a81a7079c06989e5037a22fc45e8e5707ca3a5c4b4961f14fa28e437e873b077604dc5318675056e141c3b5886b10da21bc81a883b202e466c53d8fbb14ee4e9c578854d144e0b4c4fe81ff0655079e53c80d313ca04dc53181e714f63eec5548a7714fa164c281833883cf06f406989e5026e298c2cd873903ce28e437d884714ee21142b4850314fa4afc9764847947204dc531864f0b3606f406989e5117a22fc8ff8a7d257e529c81d86bf10da289c41d900f12d2141c90941e7837a034c4f288bf108d034e0698fbb14ee04dc53181e711ea28e44d7896924423ff4afc49af83ce23d451c80d3037a0e1c0dd813714c6101493493f9144e0b7491d897f14260b4c90b86531d2923d606991e30379079e0698fbb14ee04dc53185030b2629e42b485af1042270c7f781e72136431a0e8c64f1965034e0698a7b037607444b488f5147249a409b8a630e7206f41c3864f0b36438435b80dd25ca4f5a47ac1bd237a479453b820114f9074653d81bd01a60e1c0dd81d1147223d41d8903c91eb06f41c38de7135e29da0e8c1bd01a604dc5318a7b0b3646f46b08f1323ca29dc52b81d100da29f44fe8567288e51ac3138dda81a729ec0de80d3070223d2069ca7b14f23fa44b48eaf147204dc069840d01b64406a68912ea10b15a48bb4eaf94f204dc5318eaf14fa079c194c86d10760ca2757c13714c6141c1eb8eaf221229da81eca13058e520a7f4c1bd14f60ec41d78a132b8a289a7d7c23322013786043953a880b0e042024b098c4a2c22592c61f210910166ce9041080a44146f08b25207a48b21f0c64f07c13e269d0827e9d33057c74c4e2ba7d6395a6c0c83b15e12cfe1f28406967b5774afc4abba526216a485c2b11cf119161bd947a85c30dec7d741d18a06140459e41bd83a206f47dd8a7a837b07440de91ff14fa04dc5318675221621ac436903510760ec41d78a13144e0b8494e896885c307440de91ff14fa267c3228a3919ee27f20dec90b12d207440de85a1133e27940b9813714c606cc1708a7d213600dc1dd8b3f2a0a54bc53642e193ca242c4b481d1037a16844cf8173117a22fc90387af05c240bc536952f14ae15bc0388fe9144e497455d4cb3856e3e22069c96914f6298c50980b301a5318639b83e30ae20dcc99141bd94f6242c4f2896903661ce409b8a630b36267ca258a6d02e607442838c6114ae54bc28b84410b02138406c81bd0f621e5ca2c92b700da50ea630c9e5133e06cc6c0490b83a2279499d81d1133e05cc52b828d1e3229b242ac5170b7919663808ca327b910161c193f881a7298c33680d30c9e30c2194c6752539074653b899f0ad604dc5318593080a074453d8329155229f439d865914724afc42a86fd144e4bb448591368cb32aa453e837d07ca44340b58a2707b232cc1798e9a8653074453d8a77133e15ac09b8a630b262794630929b104229f44e1912083a329dc4cf856b080a04dc531832903a228e49d386591042444c53e41d18652267c20288f514ee15ac0e88a7d14ee04dc5319111274d07461f28705267a38ac2c581d0865329dc4cf813714c6164c20289e52536323c53e8329147144de2828968939b16042c387588d971b2c9648cf6880b29dc20289cd026e298c53d93a71042270c7f79121221629f2890caa921362794863d2211471101653b89cd133e29e447a813714c6166c32793a7104220944138fef102a20ec20292811471101609b8a630a0620ac88589e514fa101471582a5243d41e69908cf68cbf169c36d8d9d0cbe183a496d1c50cf2038449641d1870606240e88346a057411486391d89e1b1834398440587ca1012423c37b07ca0cfc4234137a42a04da768d3c70efa48e2745c3831e2938de3118ce7887a0adca2f4b3f93ca28e452b81b307a62b9259dc37515ad2c4e28694c49577267c4f2948714f104de24a813714ed)) (q (ReplayFast.packedGroup 6 0x169c7aa8819047d53fe244851526d6428c0db81b51c5a009a7e1c0e71f8508fe11f823d273202ac26285c3001a583421b54fd8abe15ac4cf519f950e29e48cf8a3ca717442c543405580aa12828b8c4890a2a55ac9b590fa9a1f4e2c8dd8ef71a1d3dae0be8f6b22e148de1539236a9f30e0420540a581f20292a7ac55f12d1029619f80a4a8ab4a6c4f550c3a8aa269273ec56b2222555a734c17d122d382e1b990c29abf18949df42378c4e01d411b4ca9995239a42988e7c97e7357c705826517e53abe1588eaea9df0b8c1d046a38c3e1a8aa70c1ff299f08ec6e954cb8dc21caaa62d05b148d24ae27c8677125552be37091d8a94f194415586a0a47f0d7491f862900e621443e08236a93b406c4cc4d2187a2348257ec59301662bf2a48ca4b0f6e279a46ec14d02c62374069548386ba3a8a997c5c1265d52065158a23145a55ec510547f875e2a12a37c9df244228ca883d10707d93836706835506b228020d5c3770302057c04281aaa8bb545451251eb9f7629a2772c6751dc946e61b18993069a2652883d33b220e3ef40c091b887df1c141f74655816619521b1c35706c628728e6d45d1349431e3f991cc9f87431c8f5929e96b7189c5ad492d8df224b264cc6252a6501860308f4285170a2c64c8fc2829705640a54fc389fa3f0a872d0fb09811de631390e50ef1517e1d7895ca8bb2a24a2ad48713d50f6e54383db13d14a7639d929c805f01d4017544b96c6342c1168cc6a60b2a1c5338a5b14e24c14b13543d87aa4c8a944d473251150ee71b8a46a29f1bec8a7531d8e0a16746e886e10cde4c748ec4e0981ce2a7a3a3c5cb0b9a1d1a5e4c8390d512d261ec8e8c939704340898b48822304445e449b3883a26ca4c4d305150d25564aa806f00e6272a4aac98900ea255203cca5b00ea268a016c02d045a115c03c8e088c3709dc165405fa312186c02f90f122fe0df43984337866a0cdaa1cc64104e21804670543782ba42fa2abc55719452b767df8adca86300fc0fc4a9383062a4a8e2c415082e4712a0ec00f05b530562398633182a2d1254bc6cd152d2c6e2fe8b1aa01f19848075409a69a184c878806928114516227852c80bb017442f4723807e52522f6c723228a17b29e4c701058e4f22a0bd1f50eb550367ae86e7245d1d7e2c1875ea3eb160c8fa52478b0a491aa04c067276d4dee23a8090939310cc218800b26f50d9e37b89b706ce2722a00c207040a170400581f6a77b0814103801527794ffe3be8772a417191c90553f9940607fc51f53f78c8e3cf4a398244a7eb40fc5224de78a36379a9f8c015001a023a9f3d2e5149d4e3e9c781f303ee0e0c36f8732a7c71734aa953df848e08fa2dfc5bf0e6102f62fd8f6281731acc17140018172000405e53dd8e561c141c453c1a45e11bc33745ed811a17b40484257889e10d205dc09904ae02ea092c05b02494e860168ead1c114e762378830a70f2c5c9d34337866e15729bdc5c104114de630082770f1902de04b80b6a6ef126c948d291017902de08380b6824b0494046535d8c1a44f205bc4530936179405b52058bfe48129acca6101ce27828c2cf2d183d31ae6359184a693562c528534781c2291a99fc3bf07a228c2977c3bf25dd4cf68858a88a6530adc15a8960a64b19d4981525d82fa4972990c6492c152d0e33a867716854c56500915514054c3e06e80e712cd4c1e4f089df08362792982c67314e14c0e33b8a74a60329ac20d8a5ea5ff3e742c652ef87b22942975c96101be291a96dc2a525b54ba60438f12a5cb293435e8a48a5b71aa431280daa5a70eac53447ff89061ffa968c67512e14a1e33a89a69ecf3d9cad6865314d13d9e32892868f53192c3d44bdf9502193c5324bd197a22f7c2988be2966301c42b7911d205e3d9a3ffc7eb0f5a1ffc59852c9848e0b3210cc2191ad14b16a1281f3009206ba4bec3870db207ec4be88948cab19546184f6b814a073a4a1c943261924ee7b5893aa5831bf481d87d324bd4afe7ae92fc9377189c36289baa57b15c4855c62521554ac624494caa5571f4c67b52a190d640d44174f67a39a3d9a94ec3d923c51e76277879ca5270ac4b00413786ba04da715c37b07ca0cfc7154aab9556516a944c18522954a0e37d83590e3d420e37c917d2106567a87bc2c121ed4a0607c80f112a149b656a9596a4d349f4143526786b22c5287bc36f21ed498e37d83591e8d38de27e8e36a4bb2a642dd5257a7aa03e291ec2b51cf1470e8e18458a457122457f8cde910f13b44434be7abce2f9a913c4df26ed26de1fb89b6a43f0fac68e4ad98b4e2b624e3c3f7138d0b861f382e09d330e0474c4f7f860a3dfa704c02d1c1129260698a48a427049c84744518ae21142908c3bb29dd2abe2278aaea36f1594ab04cef85ca4c025aac50d236d09460ee8250952f33bc3ab410996aa50f40848a96a273028c89c4caf830232ba22fc6230ada117a907c6e70ead45268f590c6837b19e40de4d2f82fa3fcc8a4816320c634bc181918695ff1c3c57f488f89f619e44474d2f82fa3fcc697518b877e0ffa5c1c70119462e0a35ac467231510b6920950a8343345c20990bd0db21694380923b0e7a495c870842d0e5618ec7e390150d6a177ca2081a108ce40328e9c3850dc23ee48e95209888211e2894d12920754806037836d0335) (q (ReplayFast.packedGroup 6 0x3aa44aa8bb08333001c7f180d306960a5c0cc832b06ea09446658e0122aa2db60ff8a408f0751a44d3432b871e3fdc2dd419983320dd43c142979fc6034c2b1834b07020dec90a85bd06561bb427494d11f9a2db41ec86c31d6d001e8ff8007283227a2003d1ff1fc6034c1a582971eae0dd400386bd2a5a21243e58c7f252a276c4c681ff07a2453a94ad2b326864a52959d59d132931fe4af959d12ad0a5e8ff8fe301a60e041bd85bd06d61bb4a76877716da423c3618c7f1d6e0a5c70f5207a40e05cca47525f92de269451f925f13d53d5e56b838e8f073d5c4ed89ed12ae263481d93430f053d5e95994871eae2652959c9711482269c92fc1792575001e4b789a5000e27aa809c3d303664acc80986b70d7a05347c180d2a2ab45549fc50678586254a81bc2c312ad37be1ea92f70a9a4c2a67bc2c312e12a361f2840883330d2c81b9497033227ac4ec89e913da15c4aa0429ba47e100414d92e706ea573451d81ff20cd0a6e91f8401054a0d2c14d838306fa0e1c7458cf726c60b6c6f78e8b070e0df41c1925e85372a341c08375270608cc14d89a51f3228fa14dc2330ad21654ada89950a1e18946948d33053652fa9c1c95f03fe0f448334a8d8696517c546938315122a14aeec3d90a1e2c229c1c34b28be3884546cad727062a346f7ca3f1bde28b2546ca8d2a2d56d6ada8232a9bb2a2451f8a2d2c9a269292fc595075e463e50e8993145e15ac9d84a8d8b2a0ebc51586fb0c4a2a32710c595075e28ac7098a2e9bb325c41ec925e98b31894287806f1a923424a6e8b629037376440d91e9231e3884732829518b1545ea8b8a3eaba725bc4ab8c8f12a5517ea2f896eab9f0abc4af525f92de25c44b6925f12b944d651f8a41226a28f2ae6c3d11475545e1d78a1caa1f2a0c5408a3b0fa626823b6c76d1509512e40d91e9231e389c740829518c54b9e54083af145148fe1588d1296bb07fc91f4233950a165497389a2844b512c1128b5d04663342960ca291476054464fc2b1193d49a627084e3088e3e7a5d0c04b24d12db650e8b6d13b11216185854284334b045d084850431537e3ab95ff050d2b9e57381a6a013036c2044fcd9aae4d04a6f479580de543a0ccc1730f2a2a240cc8a848f2b0d2c7e680d30cde13a40b9806f055e037408c87930f2a270c817900921b62a1aa87c2af01ba2d8c42f8c3a9f9b05cc7e6951707c628baa4bc95d12da25c44ab949712dd40de4c98953134626944c689a72a1e0f8c437903726154b065d08b7f041e2e4a5d0cba1090a362a64ac4af1929204e96088132b6327c450192cf13e5204e2b295cd00de15944098a1d0d9628ba960c993131e26544c692c1134d545e5168a2b22aa28ba98ad3151409355e535864f151133be6778d5690bf2adca7841a3a9a20b5c0d1885f01111e0e3c190daa8d3545c4ca52e7947a56cc4b6508387be420a49bc6f9126d0d0637c87370d7a0d0497352a1875e28ba67bd5cf254227b44c68cf713d54a869508a3f15123c3c4d252a1a8d24a841f189952b6221bc3c454699482269c51781ff07ba51a4ad882eb0fa20c8a67bc9db0fa733dc1ef87d324654a860bc92a120a1497e2b4930a927724ec92f55cf940a263c4ea8f0f13e5573651f896f15121b2c4d254978ae2525aae5c50314cd2da60698591147a25b48f789e8844b512c113822516d1571651d89a11f3225aaae0ca3b2b3a279aadfc6251dc156ee27c850f12cd56d62ca8978961b166c3a74ad1989a25424c2c98515a2189c5864b6d83fe0f747004b6b96da1d2c5b5486782c632bc0c0870d092e219c30e8208ab5f0f9c78a431786ea0c5a212c4232036465428f86cf084956961ae81ff0bd637ea363c72d2b6a1d5a30dc6db1b3a0e0c18d861b0d8d52fea5f85b0a5870b0c96147e98fd20462acbc2b1195500fe0af803f035d563e06c964e807f00fc01e831a9bc33c946f0440587061012a41d4f70e4606ba485c6252905197e312890a880b197c20252dfac424b7c2ed558ba5e60682935c5cf0baa1a0426f4e1180e63842321c17d0c85223e070888ea307058c1c286e121a649cc8c14fa79f4e49ac0e743158f3e4f6418a5583810e177488d817d1fe6057c0ac83772b05562615b80e10231560ea689580a1c707848714f899f120a1aac0c0271eea01aaabfc5ad0a12189ca5f4353839e0d4c75a556b81e2592a0b6c0250826345c0b64df382fa3fcc7fe93eb1be555861ae8d2aaabf0b2c6958ceb1f16336410880daaaab15a485555538abe4ec26c9c3111b25027e8c7881b039209f413f8665013d39c63458e70aa771b1c8208d9d0db61bfc9bc8c74a2cf1c0c8b3553182fa057c1bd81a8aa5707f48a74d2980de0b0c6944b318a162cc2a91c705226d54862d390a2a413146490455198a12188c550532b87be4caa934c83124d11ad62fc86b4aa2f07fc1ef8e0095fb141457e5515a37643fc7d782211bc93ebe7d791ba9a3b0fa468e550989de59429c7c045271d15862b09530a7833a2c203514f86be453a902d3c1106107ee85d81faa3ab12e49024291863a0a42358c2e50d613ff60c091d49be7579c6f946318c624d32557c18f155d3dde1ef8ffc99cf164c7bb4bf98a1a339a5afcb5f17f10bd617282f4aa0b1ceca82485d90ba4a4a841c5692105541631285692121540633a9632847f) (ReplayFast.packedGroup 6 0x29fc98883b8852f28ec51482d30535027e02a909b0bd647845548007058e0b6c04f838326223abc14b430f8562337216dc007069627544f989f90b26140c415898f070e013c50089f70df6546204fc055006e0eec84d85eb23c22aa400382c70696027c1c7832b02820b6c50e8995118a276a16dc16b0b220b6c64f815114464e444ec42db83fe264c16982b1053733bc6ea941d0f75027e00382c700aa426c2f58387009e4c4404f82978cbe28f204fc09f046b296c0ff86270a75027e54586d480ab027c1c08375070601546658251046a26945018a3f15122a1495591c884a3543c4ff4235813e0dd402a8ccb07060d2c2ca8235262a09445008a05295627cc0698409277e4dcc545830f0a0627e211ac739013e0dd402a8ccb07060e041a58235132a28f45208409264508d604f805507060e0411a89a30fa62a1a11ac055013e0dd42b4838307020d2c66581ff052e068e14d89a680ab001c163809f0346015444e889b275200340f780c511ee3f7a02ac007058e027c0d18375046a22b44558054846b001c16383e906ea0f440ff82b11035068e04f8375198a0e0c1c08007058e068c4d28a81147e2a144f5840924420f4c3d787a1102a40d4a95951483470e0c1ba8381046a29fc4d084091476068cae0423587060dd41c0823508120b6cabe89da85b70e0c64789e907a207fc14bc1a3229d08d64c689a30ad2265495981a38f962124acf409f813e068c0da838706fa537411a89f1132628743e98a2e846b0df41c381b5075e53720dac3e91d15068e04f838706fa068ca6e8d5b036a28a43108a3a836b356c14b859525364a820d1c09f06fa33141b5923923d20df4ab89516813f001c1a5809f071e068c1f2936d03122b5c0da8a8713120f641a941b5836a2a045148a83134229bc35f8409251506d62b481b5140642ac54441b58ad20ebc4f890ab145d068e04f81a3150a29fc4f485951eae4a6c54341a3813e068c0da8a8114522a0c4d089e7126e3f2c42441b5a39a16541d78a2f253627620d1cf57013f001c1bd804f013e545c1bd8ccb03460d2c3b681b5150228a46f78a82836b15a40da8a892b4229720dac5690e720ebc51789071441066651789d929d6288204fc37b0346027c0be84d107d2073c0da86ab19c60b6c11a8782813f0deca8b92e703461db4003804f0df6027c5168a5d127627aa04fc6fb069616541d79519144101561f48f35001a07bc06288fa800f001c02a809f13e60df45008b3b140a1be40cc80db15190666a3189d480ab06647dd80548333001c02a86b9131e280c0cc838314020d2c3ca91ff140a0f5481d931510d62bbc0694795931e15c480989d48d730e047dd81a282430484502409f813e27ca310d64d150501563108055000e1ae44ac89ff13e6426c8668a048d73188402a800712b227fc2b58ef322ee20844ea8fef155240ec502462180aa001c4ac898f0702027c1a589f1131e27fc4f983870a1e28042b486fb22ee27545548a0507aa2f1c39d92ed27121adc361859313ee034c80d89f880ab001c128834b0f2a0dd41c189591132280c4ff89f314021024ab285950a1e05d437d915d1042208c9848aa122b64ab406987f90d761ae430f8a8b0c4201b4187921d13f2106432780548f2b001c0d14783875e28fa128c1a30702263a0d1ca0303330ebc4f8409f86f6263a003c0071f76027c003838306ea0e041a5825103f20a6c0cc84090d9628f40d18a3a881315ac2b88a7e85371cec4d089a3132a15a4a1e41f9950625c454381a3a682204a0ccc96d1abe257a04fc0071f76027a0a0c5a50db2345c85e8c01031a050204fc00703320e1c195837d053607e404f840103450cae3a480d326ea169436c8d17217a30040a0c75726fe51040258f010cca49f40a0916683470f6439d81a30aca0cac297816b02a2322a0d1c9a10abe068a195c95d0d9628720fcca8312e229044d381d92b6629ac2c886652bb2034a0d1c78312a5027e003819908120a6c1be838707ea027c0fc8199070e0df4003874901a64dd42d286d91a2e42f460087590eae4dfc54e8f5d2882012c7808741030640b45a281a283f314bc0b5832a813f081c10285c10016019c0fc809e8f0726844ca850f263106660038fbb0536066453f8a8712da43343ca89a283331e0c200829b000e0d2c3ca838f155e3fe49b1903915f63d4c0cc4aaf955e2d8c37c8d3310262b025b1d55512d52abe5418971134e01bc55786250a1e2dbc52f8d4908ea35023cac29b0f0610041bd8ccb1a651e0e0038fbb0f061e54546838e902715a431291151b991e563c1881312da27a43ca89a290270a6c3c1881313ce25ac4d092071505204e40989550402263481b806f16c6143c31280911a1211d46a4495592a6521c4ab481392e2269c67b8c588f07001c7dd837b05360d2c20483bb0562512c6f28b6d03fe28f4a828a3a86570ac46428cdd11d607fc0a889948537001c128c037080248fa0ccc26d0741001e14d834b000e0e0c1be838704a210047458fe30b7a5344069816b033228b44d293f91996054465041998332204ca1594fb0f06545c967932b145d0a5e4f689d92c9a276a128c00706fa0e0ca688250833306644a94251856237940ff95168333257c967895c800f0a6c91f82a50802001c0cc8a85150e0f6433a8eb5075e1a1451588550702)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cdc158895712be25ac37e90510b2a19d4552886d12c61f1441d9293108a03649878f2512c90b6e2ca850f1fc21bf4976886b0a9a157c81a882f01a60d3c8e989d8852f0f8c06e86750f1221b443787c5202e1ecca5b8a3b0a1e421a0d1c97114822a0c02789ec82d705ac500816b01b6068c003840307760f9c16d89ff14063e6c502416b8346001c14b853b080e0f9c4b68a85150e0ac4885867510da20ec8cd816b14cd14ee0d18297000e1884069840707ce0eeca0f855312de14ec54445538776053440585528c433f8c14b45538e724a8446e92151aad14ee5848b130a0e55e452e44d194fe2a144f48f05150d0a5e14b8007034629fc54285950c8a2a1c94d8b3f13d10a5e0d18007167e068c14d83e70a760eec1f38181000e0a5c4f3896b150606cc8d080dd10de1ecc0e2854d0aa61344514455386d24c2a14bc3e7000e165414b83b99b1a0ee44f6429787ce0eec0c08971052e134689884d101a514ee4f5896f25c62a2214dc007080d0a5e4ae83691bb1068e00383530536001c0d1853b13d225b446788cb23fe3dac1dd829702d73c7c9ea8a5b02d629c229dc29b000e14ec7e491ff029a440451f95cf148218941ec880b01a65574799453b800e068c4ed835d0c4a276c0ff8ea30c6237ea14dc1a3000e0a6c48e80db140205f450183af13e239a4a7c80d307760fa450284d1901605340d4429b8346001c14d8a3b13b628fc2ca8a3d1156257c4568f6b07d229041dcc50f06710a6e0d1829b13d229fc191c00707a207fc1dc83e9150e40ec4359035233e39a46c88a2b069e0c8a1dcc8cb119e001c7b5429b800e44020d1c00706a6134400381a3147a25b40dd829b081a16ec06e81ff0b0616f4a688c4f28b2484c1dc922d0ee513460d18007081a16ec7f1859f0b7a034ca6884e9000e44bc51f8a3529e6193c41b92da8347068c4b68a3d150a013c53f41a38376068c51d896b0d9257020d1c49303450f6e003840c834725bc2ca81a2871f27ac4ab838f13d90ee607d851702490e3e312867520550d4e06d840c85b7280c4ac8a0523420adc589867510da27dc41d8f1f233627e214dca8712da28f454283e30cea1e2406e885c852f2a1c4b68a3d150a299c1588c89246508d66368c4f042231220eacceb19b2084469541bf968e536c79241a392be25e44b541998ab206b20b5c62717f1054632d8f01205a578a0a0c17321b63c5c0df409f8d92567203ccef3102620942a9948c80ab436c8188ef2809f07549104007800e01547f180d3009e0e0c1be83870b763eec90a85bd2676160c28d814100f256c44c740798b7a13a41c38383242a3eec1be80d3069601e404f815114ba28b45398627087a20a20a8c56502d601d420d8151261a00bc863880e82a30544a2e923482d7297c519964d1441050616386590e0248e49f18f3d050609fc7f480c50b7d027e5348a35259e288a03cc99b132626944cc89bb1339013e0278a01009e001c02a8fe301a64cec4fb8079207e53a431a8a8b21da27e203cd33b13ee3f8c0698a03207e55ec4fc404f809e0dd40038055058e01e451e8fe301a64cec81f863514b6299c313841b046a0ac44e48e6680f3001c02a82c7267618d432f404f800e0154027838f167601e44d18a2b1fc6034c0a8947f0b4240fc31b9345260901e61c78b3b1fc605ac069834b00f23eec59d8fe301a60d2c376933b0c6a2a2c04f8a2d0d86054465b409f8ac6027c9b683af0331027e35e928f10920ebc7f78a2f10f2289203cc5632156269a027c00700aa3f8c069837b009e3eec81f948128fe158c54586c32a2e0ebc93d8a5d23d646144254055800e01543a482c70696027c0a0837b06fa068c03c8a8313420a5c53f41a3913a226c502898f14021cec20486f903362fac9b68bcd01b248444fd9389091e27dc55a89f88337263ca4389d480f3001c04f814106fa0b1c1a5807917d60f949b6818901da4a049b1868503364db41f2955513120f641588e6483371a1446a8a872606511431282b126622b2c73b407980aa027c0a0837b06fa0dd40d1834b000e0a6c20482db145627a41ed81b3253605cc3d09023236e164c0cd814d01a6299c7d2807885b71be4312871f29ce21244298fef202e21e49d389e31dfa278214dc98d1326268c2b48c9883470d2c51789ed150e269c84580d30b4a1e6c52f81a310a654fc35b9381257e2bd20d1c569202e3e5c9d390dd275a29aa0a0c09f02820e041c181a313fe28ec54189a11abe29fa0d1c09f02820e0c1c0834b034627cc5208995147a0a5e20490aa8347001c02a809f02820e0c1c081a3140a263c500903b08124efc97a886f15161adc80b93a713f21994064851f0ebe3e020d1c055013e05041c183810696068c2049079000e0e0c1638a872b3e214c80b93a714d61994064915729bd050604f800700aa0b1c14b89ff14762a0c1ea829b071e2684195814102d65344960429b813e2a0c39d800706960e1c0278a7f14b21ee42b69090852f027c003834b052e28144f989f10e761bf41ea82d30eca5934435898f206a0e1c02783271402153414d4297813e001c02a82c7052e287416d838f132a0cac0a0815102d6565a16dca410e76001c1a58387009e28f41ec856905372a2c8484297800e0b1ca688eae813f001c02a82c7213617ac04f89ff14760ac40ff82970706) (ReplayFast.packedGroup 6 0x4c446a4423386a608ca188c3110776101a1a9c353037e001c0b5840712ae0f944b6908312bd0d4e4b881bf009e001c554909b12ee05acad28972837f188402781bb088e06fc0038407040205ac7dd864506a603741fa912b1886102461b9459295a05a45b7861b00de26fa322c1bb000e101c1008fbb1506034c6958ef719fa209c2878d81145d18860278fbb12d6111c0df81bb000e101c4b883f522564f3c4a94201abb60fd20dfc201037e16a602785539f7629fa100c1bf088e154c1008a868aa725b40dfc553037e013c22392e31f762a0a2a9c1bf04650c468c884e9161205aa119c04f1f7625aa0dfc1bf088e06ec2b483111b9906fe0278007088e25c42b481bb1f9620849d389332c0a4ecc119896512c613a4add858f0cca06fc8ac453b8776402226acfcb0a1e220a236cf71254d111e027800702d6426c223846d247606ec87086cd0dae135406e8c4289ab527c6268e9488db426c22385eb0e02426c87090412c262574b04895e888f17ac9888d491a56087c67543298652442a0c5c0dd0a1e24640c5440b8a1e4dca118c2311779102600382f4880737ec5c982291ad1036e7cc835f056e036c68243df8c9e1e9c9d343b981a627ac7478a88871f2a2454286f912de20744f54353893a034a18fc7a904890c4e4ae8a2f14562c4c510431190423fbc38881a285b716541dc418b8a1e062a148c6e11f521ccc3818dd6851701bc1ad8bad22fe4f12140c281043a08a470b89d11ad10a065c98bbd042227445bf42518e06316a11ac055138908ce4b8895512d907361088b7e80bf01bc1ec805f17610506a3388210a1e5332092c3d71d3504866de8ea304522ef2027c007009e0d4a04fc3730c4a349c8fb8d24809f04840278125000e050459f809e838b0dcc95e409f838a027c5448ad313d5027e0e282b1013e01bc0e685bd0e0a1cc49bd8b6e839b08cc39c8235039a27a204fc9a7250e442c436883b013d0716158896f12e20714968910b242a16f4382886d12ca13a4398883b0d4508d6037837316ca024455b94f11e3e30f49aa8bdb020e0e3c6918517261d08ce03789ed150e0dcc06e8b6510be30f20e2c95712de25c44a98c6112d905060a08121009e001c59f81950466071416d423393ce2b4c54141c580de15ac2ca955710423fbc15883130347442c4f6419592ae25bc4b58f0512e10506090804f024a001c4d389a1134a165494d8b3f13190486027800728f5013e003804f06a501561ae81ff20760f7c38d963110d5013e02a804f0242257cae78a41147e0f6433a950110da20ec8cd921514690486092804f00aa048400381a28243254c4d29067132a269c81d886d10764a1c04fd19b242a266a02ac007009e049420682a5080e0eec7f180d323fe01549a1809f115622b451f895f13b601bc0d9814115ca06541458a3d14662874a8e8a36813f101c1dd81a300ab47fc4a98995131a05e40d9809f01ba268c0e285bb0f62160c3e292390ce24a4a027c04f13fe01540278125131e280c09089f280ab013c06d8007198a0fa4205404f824a01540278a3b132a28fc73e8a4080ab0154027812504a101560278125000e068c4a989a5134e143c2ca8cb0809f01549e083e9009e28ec0928995147e257c4ed85950a1e20aa027c125000e013c4d0896b00f307fc148404f824a01549e083e9000e34acae9835b134a013c4c6405580aa01e40928055000e55844d1896d150e10243654079a26a28ea02ac05507d2049403c41a386b634aa03cc1a32b8a08cc4ca895f06e601e2119c00706ba348202ac1250346571492f859512f201544af41a3846629fa02ac995147a28ec9a18054824b04940b5c0db07b504960b581a3237a04920b8d45b0f8e52c2092c16b0346001ca6884070b7a3f8c0b883f51f9248a492e803d024a215423a82810e660c4418f417182d6068c2dd800729a2101c1dd85bd09d2163c2c192151a8e47fc8708701281648e432c8fc70c66423c42a95d508da3cf4a7b8171050a02c411a89eb14d258ac5394235880608d44ed89e113c607fc32780e1189508d698782348807255c4b289670e7206cc32784d4862706cc06e850f0fd1068e0b5912b03450b6e4f5820115110a6e28692c28347068c5408a3f12de05ac003850f05362a2481d886d10de1f1441d90170f663ddc8228dcb254e29cc31380d313d62974734817d1fa6237ca688b47145a49e401e901502b655bc6cc429b92de001c0b5850f2782587c1dd89eb036605e417a8c81145a474c0694297a9061ccc396961b2459068e0b582b105b6068c0be94d105360eec14b8a3b150619d40ff8e1d25ce2a543eb8b911ba60b8c1cc8df0852f05ac46f8fd3007a001c2ca957112be2904a80850f0cea21b4437957f1076405c519919b0d4e372c5a38a350c3e034c211873302b61ab4a1941a383460f6414b42db800e05ac20693c129a2587c87082db0806279c4ed85950a1e07fc6fd834f13b22e448e986d101a60b8c2af8dcb1be2208c1cc8f2d1ba609a41894403800e05ac9e082db01ba5344b0f800721c20bd467581d5188623ac0ed81ef29ee03ec626951d0b510b6e158940b0c3e5344870897f0e0221cc43a895f12d607fc1d7895d1722474c36880d305c624ac6f889670732547493f8dd31ee648e422393210edd0a5e39b8403052e279c16d89da8807)) (q (ReplayFast.packedGroup 6 0xd1c84d912b1ac20b445028a0113ee41d4545892485a3017c6b0863521360b44543835b14b50b466b0805f21360b444f689df07b20caa168c05f1ac22a2c1a3909b000e0b4452f82b9047618242848a75061229ac2c986530bb50c2628a83091c890b460d98d61151615a41a383d92a664d7ca3e86b710d221b443787d51076405c39d85691ac2017c15c93a7071e288452990bb04762c2433a85a7074a13e435082d114aa193418b83151c490e3e33a912c868f001c4eb805f2136286c4f7929b0b22284caed8a170ad2521c4c890bb1932281a184c77d047d049645d82491535017e02f8d1d028204940698309134a1644aa189ea80bf050409280d30b222a2402f8e131509017e184812502820ee40c483e51512034c382834700be4db45f5958f14e5017e50189a500be25ba184c141000e286484c89eb06120f9c8f28a85071e358431a8a8b0c360f5c11d8e3a871f050484c89eb024a034c99a896e861305045448309150a1be409280d30b22157c4f5838f28d635842848a5c861304940698591028238aca2a412582820c248988447092e487c0a083092262111c24b83e7140626945428373024a27aa24bc141150a2a2459f90c2888f05048cc8309800e0b8650c83ad145906560ca825904c634320caccc704ba334a0a0c3b1088e050400383af140e14ec81289d7032a001c81289d707ce0dd406987491ac2479417084970c6a285c1848ac70d7a0f5c759453b8762001c0a0844701a6286c29d936d17d6563c508453b876214ea184c8f1061247c2223c0070c420ec422383af1436281c1ba921e888f0ec40a0800712b6034c28784468c43050406980070762256c99a89d68a77001c29d43b7876e27c20f3d3cd1f2a2c7a0a0c141212e079c56b8e208c374f1c3be91dc8c2b3f9c58f45ed9eb22362268c24f27320a7216dd0ef151d05060a080070762275c0cad57d1321050616d8195000e05044eb419586f6079c00381951ac244c492c92c50c6a1034152812909a22a2c6de8261185513462ca8a0114b61944ae34195832a0b6e4338ad6832b079c3a485ab09a20b6c0ca45a98ca20afc2ed426599b2353c1328be48a77286c78289d6867f15ac2b3899883cf4b8429d818907ca0df438283470c3a4abc19f8b8903ce1b7436785df1f3a3fe229dc1e72b5e079c00385a90bda079c2ca80070282185435b83b7145e2aec29d46158bda05040f3870506fa1cbc30f83b7145e1e2433a886d1076529a0a0c595000e286c3c4814110de256c80b8d612ca517b60f380070b5217b41db8409881228ba2f6c991279e286a2d4c9d7076e276229dca2f140e19448d941e786fa3e1c3a489272c46079a230c3d912f5111e8888dca885b576c06984258b22068a205cefd13f510269e7899287eb268c9e789e887b71644a8c435b8a12442c33a886d10760a2a195c50916110c8e06485a308490c4630c8325231204c216ec56b27190b1e7e9815b2b250a5ea098a1c85170ac447a423580ea1182119cfcb2745079e0d1859503cd068e119856b0b6220847f79543034508ce4c6929b134d0806211919483cf26944f593cf1511075615895c6838b10b407c851909bd06fe2448804800f001c16383da82d71c0c78640db8b4a439a03ccb45224501568919384809f3d749cf94950a7d00f682a8c74800f013c00381bf080e036c01e83e51f76279a01ec007009e01547dd80db007a05ac0df81c503aa25ac3588b0100f226fa0e2c975135a0a2c55640db80aa036c0e281d5809e001c85b840d0db6367430d90e31b26198432d8c750b9a176456e41c580aa00f402780db155242dc0e2832b0b22463a0e2c0070d61036e01e804f037e036c84d89ed131a43344ab40db807a001c027805502d606fc69586b113b60d6c0ff89ab19d64d34676403d800e013c02a816b1f7606fc89580db038a07540be8fd311be54ec7c582dd007a05b451d81ff1bf635a41a7822b12462bdc2f686c683ab3eec47288e3155a1b1c0ff86db290637ec6b482f115450716494820681b7013c02a912b000e103406d8fd311be5344a9d955e81b7013c02a912b000e101c0b581bf12ae0eec06d820101a6276c4f6855f0b221bf420540db9d0e17ac14b81d4814b15c4705405580aa079c2d440558646001c59f804f000e029418881e700aa02940b581c50469029602a804f06462aa40f382331f76001c4e980db1659015602783231552079c0038fbb00aa0f9419f90090c4a23bc05285cf0baa253ca0a86811d610156191804f000e08cc0f38aa91f760fd40b5817d00aa24c449783d916262c2459084fd0a0e48a45938b23010a46a422092790fae1854b1f43f59f762aa45414323809e3eec0df81e713cd02960c483e5039e4d8c0528ff883cf079c1fa82330812233c465832307ca06240e790cd11fe268a191c23307ea10240f38a3d207621bc80b8ef3134628041918a3c8813079c37c85690466577480483bb2b2a45f20fcc5112561079e1fa804f155208cc00388d711aa07e41f281891ff24d8c80481cf01b223bc69489a7014b0294a9881e683f30fd40278aa90b5628145208a8706ba07e21fac3f5046606fc4f486f90a1e19d4b028821104e3fbc41d917d228614ea1fac1bf009e0fd484d89ec87eb06fc02783f5158a2da439e9073081228aa1fac1bf009e27b40b583538c4a) (q (ReplayFast.packedGroup 6 0x159c1668a1707a245dc4eb83b9140e0fd487a8a0a87eb0d34aa843b9871e285407d8a0d0ace256c1118a0922ee275c1e882b7059a285c1dc91d707ce26421dcc2cd142e282c0dac1b519e9088e07d8a0d12b60e3c50a95d110423fbc95c822313ae0e3c50a805f14160b3450b82a9a5e6326a111c0fb141a256c1c78a15258e574207dc95b044620844e1964901f611041dc82a907d305f42ae42a987d2282c111882d0fc2256c15480fb08820ee44c88885141206242ae43e9859a285c1c78a1512b6017c5048223104220944e18fef205e4a9c4eb83e913221e1c4f743e9ac3e4a321dcc2cd142e1c0450d870514120e969c98223871e28544ad850f04450b361d28a1b07ea275c1dc8a0912b641941f482a9059a344a1fac95b071e28541dc908514110ee61d28a1b071e28544ad91270926275a1d2c38f142a256c1d28a0900be282c287942e874b0e3c50a8569207621ac40a959f13dd0e3ead6874901f6256c9ea866d1ece0adc1658e7e8447372ca6695d12c0a57e45098a19141a285caef8a0e81f728444ad83f51436088c4c880fb142a0e3c1d2888913ad0e964ad80e107ee0e941a5835714120fac16683fa871f256c50a84fb132215ac2da88211386282c02f8a09254e275c1f4906481f70fd407d8a1a84470fd450d822301f756b407d91ff071d03ee508895b01c203ec62142239422256c50a822313ae0f5ca5e4223942a28444ad84fb01c20fd450d83b9142e088cb0282b3074a20841a583590f86282481081fd077e336c15043f59422256c070867907ea26442048a1509f6486cb0189d710420ee4b028a168813256c21295ad0e6e413c4ad83f5132219e4070843d0ec61fdc37c89d70772285a1fac0e10cf2102450a83f5084b13a42788f1d141d0fd60708679081228541fa84250ec6413a212c3f50a9e2d22204c4fb0ad6580c7fd43f58aea1cdcad6888f14290ee64ad83b91416587c7158a1b141240ec43687c51eee27ba1dcd65912b60ee450a83e514360f9e7438c9a87cb13ec1e6888f0aea15cc746854f23b50ee6ad6904f089e13dc21e84dd14360f3439b8e8c8447256c508817d14160ee450a856909f6017c50486fb07a20f9450d8aa907d228647d383af271a281c411891b07023cb41119563035d0f9627d873b0af2476a1dcd04f23fe24b450d43a587ee256c15484fb068a462a1c7c3ab14150d6e7f18a12868f282c1d595ac868b1f643ef87fd202e380a111c0d31415071615281c505a107ee3868181044607eca1f432b868e27c2111c73d0e1a3f049f980a301fa16943ad8c01252d07ee44d85a52176013c0fd81a503ba2b6a0fdc5a503c242ec0278b068337001c16540a3830251dc05140ad977a084c70b40a3833602b416780a28337001c05682cb014502b60c0870f0b9a42ec056837b1f8a18742bb40ada176028c05690bd0656066c2d292a50e1e0604111875b0aba07ec3af432b82524342056d0bb030217442e7819b02b60d14056832a868b1c3c9f486171f8102b605180ad0447199416440ad8b4a42ec0c0870f0aba112c30e815b0b9a535c574822307e62cac056432b95f6190c30e83f315d1088e38790d4841f03042468bd283f704bc40841e7ac2a3a0476f869d1da902b62e885cf1fe649b2051c70f0b9a172c0cd8181217602b40fd80a30c3a0d14a3b8b450aba088c22589a90ba2173c2d28be9163e475429f85410ea2056c82b40a3830218741bf80ad03f61c3c0cd818121761694a3b8b450aba10ec22581e70d6e028c10793cd13de0b5c03681a50a8210645038a17141a53047a2845e841f028c056837f030251dc5a281fb0b4a33ec58f8ac713de36f473c820f1c2d028e0cd80ad030251dc5a2870f0aba112c0f385d10b9e16943a8832b23aa028c85085408657066c056837b06fe0604a3b8b450e1e157422581e70ea207ec2d28f0b17d252647ef8833142d079e0fd85c10b4a411c29f815b034a3d7c16b89ef03ce12e440c8fde83cf17442e793cd21f6079a056c0ad0b960cac9a74347874e27d2195d0bb0b4a013a18bd17504890c261708e6d1cea1a3473b42e185c21a5c3488e7a85c339c473742d19d921a5434d8ed8838b1a4c34e8ece8347068c082810d1835068e6348113179502b685d85a5009e19940cd81810b4a02b413981a30a7e51dca9241a3815a199438785d10b9e066c0c085a50ea2028ca3b855d254a112c0ad94451dd502b6332819b0b4a09f40d187510159068e33281810b4a411c29f9477174102b60c08aff015a1c3c2e885cf28ee15742c692a5089602ac850419b8b4a0604a32419196a62fc41168c2a82831b647de40a599e2320c0c88b6080bf0504003805f06ea0b840a0805f06f6426c052837d000e286c4c88a17290e275c1908007014a426c50d805f06fa285c37c89ef0696204c4ad40a580be0dd405283ad13e1029684d805f06fa0dd41a583ad145e5554515409f80be0dd41bd909b013e0eb4204409f875a276202fcb3f00be426c18482d1038a027c1fa856903361be431283d9034647242aa85930b2221bc05287171336034c80b86b71266527204fc05f06120b440e2909b013e2a1a0e2d09b0859027e02f909b06120b444d38a0511aa1c4c1b9842501a616943cd8a5f05ea027c5178671260650dca2881c4862b0eb45174309800e0b2c20642d180be) (ReplayFast.packedGroup 6 0x94010801b286a22b444b9333118d05b62d0952e81ef064c00380f7123e17542e3866b002607dc0b640f7832603dc07c85d50b9e145426f86810006169c0f4419381ee03e40c9851503e246442bf41f19162231c07b80f9032614548e2841508260ad468981231a8211e428488b4832703dc07c84130326231c0f88749055a22c445c93750a060ad47358e730836146445a42ad83e2064c46388b1082e03dc20a80f902360a943a4841311724dd42818dcb104e20ec15687011f8219c442386a50c9a126428c889d0c4e22d2156d26b01ee049c4a841f18326231c44880f701f2104c2ea85c70cce22c40f888b911a60a9432791651d8a146409788b520fa2f0a0f8c5c70baa199c45c88d3056a193c73f419381ee3c6407c40f781ee22040f888750326053416380250036004c01094350aca22c419082ad104a20b481787e1068e225c0b9920111390d1e5c495f311590c8619088750326053416380250036004c010943524ae22e420985d50b8e3eec46986670c9e34d46a6432183e221d40c988b1029a0b1c9f288a90db6493a163c1f11162104c297854526ea1b841d988a8832707c407b80f90826004c01285cf0b8e006c04488b1113a0db40378193205e209415691a52a4e05a445a863316b50ab646388910ad6143c2d741f1800e004c2e381f7002617540038021048203340f880fa82db001c1564003800e03ec00d80250042004c9dc80030baa171c3348d4e81ef0b1c19080f7070e4fac00992291fa654ec0b640f7858e0c8400380fb01ee175401085c704824f2c33585a703d22b42190c8d3058e0b3600383b101f50b1e16682c711620ecc46942c791620b3407c85d50b8e21d446988a9058e4f5445c866722bd0b1e012801b0026008420990d3286a4faca1988c71dee0b1c4109493112d0b367dd82cd118e1d249f58013004a008400d8875286622c444b9375078e4b2c46b8e87034222a2166cfbb118e22443a493eb00260094010801b1d4a50cc46b955326e90b1e009802100364fac01294331d4a235c1e4841320d20ecc2af88a921a650d2156c5d50042090411142a9961e0a0e14180fa851b03e420984172c1d0a1647485b281ef03dc07c93eb0026175420a80210b9e033c3409113050a231a07bc0f927d6004c01284150042006c75280f7019e3d0c44888c710ea50cc8f78896850b004c01280210036224446b8875222e50ca128c4b31e39088e14288db01f506d62b494028343157c2c885b1105a1f841628cfd07fd053e2af859107bd04fe79291a901b219c49e195aa81f703ec0a78a0a81f704fc07d83d9143503ee07d81a113ae47fc50a805f097628220d0c13f250a04fc1dd81a114362cec20341a187c604fa0a7c14f14360f0c09f414f829e275c1eb813e829f04fc1e883bf14124094505413f81f62294450813f055a0aa450a805f1412053c0d0961f070e501c4bf82512816275c5068179051a284456185090c3e2864633840d1042209c15293c920b2270c41d86a713de4f5c0ff82951ba50686156813f029e0aa450a89910342286482181b513ad0686156813f029e0aa450a805f14122aa44eb81b31dea284cb1181a0829f04fc1548a1500be282407d8a1b044628340a783210599053e09f82a9142a017c5048a1b0b2a48cc4379017029e3f944c8414f855228542ca814f1426088c5068a1b027e017c50482ad01f6229445082c723a6182c4eb8a0707c2283a0a7c223141a04fc1548a1500be282450d86fd0abe053c166c9d71e1e2644128c13f055a0e1c07d8087035e423433182a9142a017c50482511f7227bc106932d03fe100a111c13f0552285402f8a0914361bf415680fb114a22842b38509029e088c4eb8a191e1e26442028a0712fa284c2c8937285530ab407d8fe3209e3eec90a85bd14264cec507866d1ece146c20d8ec51422499458182a90bde286a156c0fb142e0ab450a95ad209e0d6cabd903f141d0ab650b82ad13ae04fc02f8a090ad2566c4f742ad827e017c50484bb01f5053e0a780fb1436088c19042a9ab5a1e74339884f1425065e1b68b70827f04fc1a38a14827f282c09f8197142e0aa40a789d70a0614245078a0d1e4a03641d5954b1432270caef88212b090aa627c8a10832f04fc505814f13ae54f44f7414f81f613e428185091422283c82d8a0c827f282c07d82cd14360ab40c7856b0b6a20844118825105a205481787e10552285c210837113ae0ffc1d58a19027e4534504413f8f9615ac07d81011146227c0ba81970df643fc77d914f23763ebc19385e300a600ac1ce839b027e164422887eb141a053c240901f090e2842154ca0b055a15ac2da882d0fc220844e182cd14360e3c50480930552275a1c7ca0b069227ba156c2cd1436282cb2c8991055a0e3a1d2c6b70e9644221c7c99107ce285a156cc9b071e275cb028821138603ecaac8a091fb21544aa580d9104e20ec41687e1104a44744118f2d2176284c15683ff01ce28440d58a0d2a7244b45078671289106ae0d58de0871f03ec45288a12bda3454ac18a171412283437d83590756286485d8a130b2223e455042cd81f6229445087611fa20b344eb838f13220c84af69405142d0e3e2b585b510423fbca8042cd95c2282a111c59528e903ee1118a0901f60e9450d40fb92b60adc1118a09071e285407d8a0d0a16)))) (q (q (ReplayFast.packedGroup 6 0x82017cfe3081a00e4502801b134e0d2c069837d0b7a0e0c90a8a410a4648d45358175005e297a01cc40d000e03ec01c83831f7648547b3866d02420a9c73f40399fc6103401c834b14024cec4fb86f901a6001c07d9061102a20044fd851b232203e45014039a67600e209cd54914d103e62cc8651068100e604d86351a16001c15380fa803700e41c0801b0271015e09e89f6807300e402b81391f7627fa02bc00302aa00e402f89f30272226c0b680f9080a280437d8e9901a616442af906b054a4b7c4fb808720da2d1c0cc9591029a009ca39805713f6372c49588230c3e3cb490c93fc82db001c17292c500be0bb466b846b05ed055609c90bb0037006c07c413d8c1627e209cc039000e03ec1d88a0282430edc501405789d213e471a4039800e04e401c8387035e48b4090913f15e500e602b83811d3204e401c800701f604840fb85c10c0217ec09e8edd1d46095414084c71c9d04f60038057070204e40908f591d3207dc2fd93fd0135015e0038155276a00e40aa812d00ae04e400380fb027a358423f847d10224e644de8cff087212e429e866d25fa03e209ec057013604f20aac057027a04e401c800701f605540038f591df2204423d809a82ab06445eb826504c2508c6bb4057827200e400380fb209a18d4a72805717ae099460890190a3e03e409981e51b4e35da02bd4e50072001c82680fb00ae205c67f413d8072001c07d813d02aa4ed46de415583c6098c4798edd0c82205a09ec00701f630ac13382611dba4eec6de4139807204a400380fb027209949e5813b800e4e9209cc03926f204a40038819047904860e68631023b048408e822b045a2eb208ed0d71b45018e262812d097900e62068387000e018c31a80870072015c608851f027500e60038039081a0e04031904d01f64f34050838729ca0902031c039081a0e0400381f5081a0e1c00380fb023a018c1128087013604e412c82631ce904e66db825d1b05047601c840d070e001c07d824f023a0b5c2088130823b021c04dca8b0c4e296a031c2430073103400380fb00720dec0314039800e03ec206838102720e1c5f481f300ae0a745af821b0071015e7c98c110c6a110c25c84b327dd00e62068381000e04e407d8b5f03ae07cc5f4838706f6063c14e82d7042a021c0d2816d023a35ac8ea8c931b1231146bf82eb007217f402b809b081e35e46b686af027a1bbc2978154871f000c8724063a2fe018a1b0c0070c2a03ea1adce5f05f635ea1a7cf4f04450d1e2278632864327ccaac89d4862b1bdc4db8ade858f0b1c4fa834f14610b1e1b0834d13e50ab64c08b3313050a8e72a8ca70a62390a0e6c4030d1e08740e64297800e08e407d427f8006433c33485d70c763a5a11ec007194a03ea11cccd9049a3402114c70107dd07c60f883a7114d083e7d880fa819f033c11141f183e222ba102c1df03b653245f480fa83e709fc58f80fa83e3001c07d83ad114d07a62e0939a831b160c9b84139a77607cc02282a880c7081471e940100c635d458f84b3027105b60439425130a18d414e40f981f2033402f94d1000e03ec02f88eb299d03e6066805f000e03ec7aa81f5277a03e40b68087025204bc091823d278e206410784e3167223ac5f9416d800e08f40018007019a017c07c877d03be4ef47aa800d003a02ac321960d136a28744ec81af07ba23ac2008e008237001c40c40f9800e07d407d80f902364f347d181308237001c9cc40f9800e03ec29b81f5010e18d44c284d081ef3e14a6b86b30eb903465c78df904523592066cfbb1451027e001875716361684307403782ea0d7c6874021800e0c5407d401b800e0eb407d4013943a288439d83d5052d000e07b8013000616940108fbb03d2231c46b805f115a006c44b928110ea40ec43790171de6134c440401b8042000c7dd88c700be22b400985a503d2235c9ca801a80430084009818d000500860098003054622c2001c8d30756000c45840138bb203dc2e380370dd2173c00988cf004218bc11c8ee0804303dc01080f90a2e21ea010c09f004222c2012d3871089008601b924e803703dc4674013806e03dc00980250042006c46988cf0d7a50d204fc8c7000e03ec04f8651019a001c2ea85c7006e19a400380fb01f2105c2ea8415004205b408d82410249033600385d50b8e00dc334809f01f6004c01080d1019a165407b80f90826130428888cf10ea16a445a40d1800e17542e380370cd2008400980d1013e24340b6c00701f617540108c3104a60904728409f91a600de0f8816d006e03dc00980250042006c46b88cf286a225c46382ad000e03ec04f939511590ab624e887501ee0164467428d848a088a0b6c03702da034c0f888d72502001c0098021019a231c02f88ad10ea0a349c98dca851b104c20b84e90a0a273c45c41f182da001c07d80f90026175401280210b8e006c2d085b92772144c335958682db05b47dd88c682db00dc00980250042006c46b94350b2203dc4678b67116100de00980250042006c01b816d286a231c77b882d0fc222c407b88cf082a0efc15a8e2f07fe22b41b893e91101064e1dd87750e1a2a9a0b6c5c70b9e03e407b816d0c5e57ec35b80370e7a004c01284150042006c4679435116222d411c954511720a347a1935b0f9248f201bc877006e0eec554909b0026) (ReplayFast.packedGroup 6 0x18c1ba80c70c0218ec2d485a70e7a12fc3418c6f0c2e18643ac80c108be10b48c384b903b601ac02282c9049501ae12c806b004d03fe1d683a9143d031e1ba91fd0b8e018e1ba8531050609dc134837500c60fac06380fe80c70a0c0ed80c904d209dc1a881ef082a0dd4060825923d2018c0768127071e009c260877107c216cc7bf8307035e0e0430d40638506076c064826904ee0d440f7841506ea07d43b8806287030e047538dfb0b9e3aaa060c0e9018110560978123248e030416843e186ea1dc414191e906a207bc13b80c903b6018c07680e9024e071c01384c10b66461c0aa81590f3e186c2338f1b07030d2c20e82811f561e7c23385be8503271c526406383b60d440f7828304d2030412c91e904ee2a4c0e4802707c216142c4806b26ba018c225879f0b7e0e041c8861b01360a04751435186a210267ff9547075e293a1f3c2b5148d0d462988374867f288415a9550862346e44cb8a1f06a228c2141c3750a62032420a867103b60c44141936f0c8e0914006801d036e0f9c30d833f149e265c2ca82b12afe290c28f93f71e4a04d4523806d09f210244c58a30867f076c20a80c906220a0c3238245036e003400e83e7067e186c32583ab134a0b041df836d07fe1f7c80b89330b6229742c787e68623105406483750c9a183c893857906224d7430d8621149e165430e4621875629749fc82c10c4e3772307c61b0c9a105433881db0c1d18760ea8a428c1f0cfc30e8a4f134a0b041df836d07fe1f743ef883b202e1a844998ef70c4a297453d832315090cfe2b585690c1e0cfa30ec5952aae209c1d5883b05621a94abf84f9298a290a30dc9b913e910561ba861b207e14c420a8a4a8c3740fc304438f81d21a1c063c0ed03b6031c0fa9363009a0aa4093838e8c13182454044bf891214549b583750b4e1cf4a9081b7097d16a630085a88c2b16542d695a91332555c9d983b50c1f53f419189a28c130eac52545ed89f23b521bac3750d0a4c946a843758a2a03c424489af26d649a454980c106ea156454c45df9442189c4f845db94be19cc52a45d98bb229bc27a8a588bb3142427c8a548bab1aa458b85b486130cfc2da42d184b207220e2c309038a1a6416842038b96122c10140c1818206dcacc45cf8e964fe22e3c3a90762293a25fd35706eb076c0138375009a12fa2d9c30b05fe461a202c6ff0e0603e60f180f90eb908f642c86e1031252bc0018b45047903ee20280fa848f091c43e45af848e4b321a7c247069d16a61238f6e84ff091c13f457f848e17b206dc0db01f5102e20580fa8af3429407d4323864603ea16dc24705b50f8e1f180fa8aef3e2407d4575992a03ea003c00701f515961238ed0847f091c11f4555848e433a2a3c24715d514fe12393fe8a7b091c54b453b848e4d9229bc247280114c68f080fa8a17091c7c844fb848e4e3a1bdc37b01f513de1238ce089c73fa407d44dfa6b603ea26ec247190d134e77e80fa89a3091c80c44c7848e4e62262cc0701f50676123819c897b091c48744bb848e485a25cc2470f191276123877c8933091c40c4225844a03ea24bc2472749121e12391d088d7091c9dd445f848e4cb2228c2471f41111e1238f54885b091c7a840f981f203ea212c65d01f5105e32d80fa84f709ec07d427784ee03ea0f7c1ef01f509be13780fa84eb09d407d427984f203ea139c27301f5032e06580fa84e309c407d426984d203ea136c26d01f509ae13580fa882b091c78140c3818603ea164c24705910b2e12382ca8827091c33640d5848e0352143c28701f5104633080fa84fb09f407d40bf817e03ea062c0c501f5103e7c080fa880f199407d44058e7e1d4420241518cde167485e86d91a2e300420390110eae012c3a084af24fa054487c4409831251da02ac05501f5101e54e86e3281d032606480fa880b19840a84403a6d2009a1fdc159004d0fd617b872e87df0c2c18685448547184c4e841f78276001c0fb860527a64d9437386db130e03ec1778c030732305a0fbc7570c02001c07d8f5903a607dc024800d033a151c15140d381a60fbc12d825d183a30bc2988bd48547034c5e8825305450fbe654826716f1031e06381f480f3191c01c4003800601e206dc00301b5015600180548647000c1914151800605421f3c0030c850f8e0018b1881e7000c07943e1800656021efc00310990f76001958287b3000ca7f43d1800645c21dcc00325110ede001963e873b000c74b439b800649b21c3c00324550e060018d2e86fb000c890437b8006403a1bac00321f50d060018f2885ef000c81642ed80061ef2153c00324810a76001951084c3000c37242598006468a127c0032bd909060018be6847b000c4a34225800653520c2c0030309086e00192a88407000c66f41f580063cd20c3c003030d0796001927e83c7000c89141d7800640120ccc003211105b60018fbe82ab000c854413d80064202090c003040503e60018f008073000c2ef40278006009a010cf191f761a1481f8021000e3d9c3368ee480434cec7f180d30036269c2b28021140a0a9400380fb14be01d4313903f14d64c042808653005f1fc423140218036001c07d840d069600e44d38a05005e2a1c0108375148203e499d8a5f00ea18a438e88510f8248da07cc039005e2a1c7f180d30d7a3eec54440218072)) (q (ReplayFast.packedGroup 6 0x546c27491ca813f2c2c4e188210f621f143d68f2d0366037491d90710a6219c45138a23053e3bdc2cb839f145213c404f8a2481ff030400983f707da1b048b58a2a819b03fc1d580cd145903fe1fb8fff0182004c4ec810f1456556450e83f7084203fc33881fb144e3bdc413883b075204fc511850324a627c209fc5310181043e0878a2307ee03041d485311ffd043e09f8a270b22030407f8013021e20843fe89c30ce227640f88503078206cc910809307562fec50e8993145a48941bf82a1144904fe06090712a99043e0f88ef71266194c5138a2114460a7410083de81ff004c060836b13b248e4afa8a2a8183004c4ec8a2f01fe030451085090cea222a060c01301fe28bc4ec80c112ba57241e792fa818303fc09f8821018203fc09f88210ca6288c08781f12bbe182c30a8a2c827f004c51789d91e4e575c82e80d921e62892087c01313b228bc5158f4913e103fe00989d9019a28b407f87b7145503fe517801313b203fc0878a1d0e0a065c83d8a25027e264c0c0914a827f03fc517801313b2065c83d8a25019a28b439b83cf027e288c32785071965065e0878a1d01fe0664517801313b2065c4f8419992ba4ba44c9410f945e0334516942710e21f8400989d9079e42c44f840ff81fe004c5148a2f13b2257483d8a25021e288428681990c9a43140589528833328bc0098cb313b1043e00989d901fe257451780cd145a288428681d1144503fe5178675144228bc0668a2d0e6e28a400989d9079e1d9c436883b207e288c32785010bbe1a7a04fc5a103e2054404f952f27aa043a063d557122615348da4013837a2874009899301fe28a42b580c71f9e16d2063c5030a1e142427c8a23018e257207fcfbb2a99004e0be82b501fe25740098a29019a1f3c81f8a2d144a288c54f864f0cee13bc2cd80d90d4a072441a81b10e724932009c0ff12ba004c281850909f2288c063ca2120b62892009c013145e0dac0be80ff12ba3fcc15a81f103fa289406380f12ad6208c41381c915262884796883b0b0a16240cc81f507b219c451184e7102211240a6839b261a289a0fec0ff12ba004c517817d1fe60ad40de8a1d078a07c433b81fd010e177488d834b029a0c4c5118593111a0b546e5949b144e15a456a916914563dd438083b685ab120c41087cb0ffa3e3c2a882d48627021c0f8851f0c16289c2af85911b9624ac411861f1e5a14d20fec677144207d441a883f0ffa405c45f85730b5907d62ef86a6802703fc4ae81bd143a40ec4379017018e004c51240ff837a28740fe8a290a1e03fc5179117223240ec1f2858f0b26159c4368a25144628843cb883b244503fe0de8a1d078a07f451481f51456143c15a83f72a8e48ec1898671144a038467380ff0a62288a189c70102fa452c51481bd143a0f140f88a21067e58bc1a58a2b2a8e0a8691d90e102d619ec0b641fd9f76551a063c17d0f9e55ac51486451441004e3398a1d207621bc80b873b03e213e44438dcb1446289c3058013144215cc06341f58d822c520dec1bd145e4534aa341bd877e06240de81cf01b24d8c0fa895d058a442c33a886d10e21f143f082a103fa570c38441f5837a06240f883f7219228bc1e1873b03ea3fdc0e581cf0b12036407882b50cea0ea45128685018a2aac7328a23024e3ffc20384c2837b0eec1f581bd14420c4c5148a2f0e76442c33a886f202e190c32d8a250d0a17b232dc3bb07d606f45108313145228bc885886f202e21b441d87970882194c51189af12ba143c8d692f08ca7164c93b46438c86289428c851112ba57e45114643910e288c28f83e512b90c4e517873b0c8628946c7886d10060c4c291851d12ba332451146438a2e0c4e1fb91911ffd06f61f58a2f0e760eec2278643037a28943e7895d05660c4c88586750a1a1c144368c3910760d2c85341bd945e1cec94e8d8f144621b440181bd207e2572322d27903e25744a23895d144603c428a848903922a4c9b58e2d004d190e514893307d64444517463189e64c6c6c744bf897e29522dfc56721bd080e2e1820287eb16fc1fa462f85ca2d02310c50d1c21187627e95888c33585c13e457f929a07ca16dc57f05b5183e27a86f28b9f58b4ac544fb89f6001a00dc01b00b101e60ef80788b7f438c0f8457983c21abc01c44f189e21ffa299c4f50ef113ae1e68e8c84fb092c13e436788360d9a25fc41b14d90a1e9e6828689730fdc2e3428193660a020b4c1690631117e10a8b8686e7265c1b98a4c8897187c937442d875625ba1c0c3ab14b9044e5f18d3f022634420d1c1a3180a315c0838e5a8217055c132406380c62ed41c0810a883b0dbc1b689a2882b1d2c29943e187562a12085c10b16ad043e35b8a271442307c511406380c6043a08ac11513810eb620384c0871f048c1674381870224245da425f97ca353c12f8d12870324244e540798c1a01e21b3c4eb1d750c864ff832114010c560c0837f2a4504561728367062901862fc8c1480b7016c0304111938620843d88803293615248c6410d81ce339a047c44f011d042e08681071699018e0858062821f043c08a811083d73ab40f543758a0613e4530415b82b6009a1a8c1ff29610a0e3138e1683df405c16e41038ad64002063d37d0ce621b4401941a81833bdc513406b8a92451c41a40639212043c0818c08808b) (q (ReplayFast.packedGroup 6 0x587431a44f78c262af43938cac84a7393c1298c2a849339cc1248e4a89e338340b58a4c89db113c9ec44dd8bee15e21d8c3b112de1cf44b58953074e004c839896909ba42544ab44dd8e7a25ac1d484df12ca254c893889312bd12fe7dd842c897b0e9c09f424d9b6a093472542d9a42a0b6224ec3850e5d0fde5dd83f71b75125eb028a5a83d700cc0f5446b856227d222fc5cd0b8a078c20744558b92175c3338f3888933c1cb0383fe888f4f743994435875229320b5c16b13e9104e270855703c9103610a8dde880348bc78f879e87ef084c70a43e78ad640ca1efc56b0ad2268a1e7c3cf0d2e1a446df43cf9b621a2c6d943bb8fc238ba1dbc6230ada417a1c1c25d13e905860d989dc82b705840ad436184262eaa1aec9e70a06278212ec1ff1461096e12d825d18610bbe22a8ecc815702ac7a6429d8dc61b4c051803881f71d5c07d8758840b137c20391f483a318cc805820480d317c42f98ebe80cf01a4033939729a105be0e8816e851b29142778a4684ff29cc27a8a5c840b170c14641079886041c5f241f5844235520f4c1e91b9e084c5ca41e9845a08545c041d183a237f41098bae83a308b422f419b845a08545c64199971a08545db416f82de36920cbc221198505be6ae822116ed05ae1ae8a30821f36f46b4822116fd034e6b18db704422dea067c00701a616f40cd80cf000e034c20081f5021e05bc0b58647279505be00382cb01a505ae067816f000e16f4069840103ea146c0f484f7021e0a72069c0cf000e05bc0cc84bd242a48bc0cb810f01a605bc087816b0b860744003416f821e0d8408780cf000e10040fa8205044605bc38585bd1e7a146c16540d581420352102c10f000e3dec67f41d18b5e0492067c0cf021f485414b40cf821e033c003820501ae167c0e84205800e088c90a8156821f4854067800702ae09fa067c0cf0e1a1c1c0038079081a3f8c81f8fbb0b7a0a5c04e8205021e09fe24b93ca821f31d4317810e840b52a437493df0c0a088a0d8cbe505de001a067c40d242a033a0cdc12d059505be0038c6f0a7d05ae29d8006819f001c2dd85bd0b061dcc04e800718de0a5c9e5409d825a055a03cc079013a066c04e8079059d027603c8205019e1c040b581b11e8216ec2c1859f247209fc36886df03ca05bc18682ed0e62482c154809d2652318c6f583ab268d0bb6216896084ff06c47a0816b0811086e1b59138836316ec2c18b83247105ae38080071f7605ac651827e82d7001c2b2836109f60aa203cc205207e01e47f1816b081a065c0d8416ba07e3eec32c8079040a1c040b5933b0f9e16ec2c192391bb607a4378816f061a0bb4398416f84a215fa0b5cf190436441c10d83bb1f7640fc0b5816e843740fc7dd865900f208140678fad04363c543a2830d0afd05be4cb899b131a2694704899c82d740fc7dd865900f21c040b585b70b060e0c0b789e1076e27aa0b7c6590e0205cc96983b714e604e40b743b78c9e39fc76984ef07cd05ae7dd903f0e0213a42918b4b0b76160c91c867102d605cc69b83cf076e56ac529914914c10edea5084be82d7278c4f089df13d6213c4f24079a07e01e47dd865880f33d042de8701025a148c28d85bb0b0648e46ed81e9076e1cc40b58079227a088a1dbc51b0b76160c91c8fe30a4604bc27482a5040a376c0f486f1061a0e143948671207e1adc1db899b13f2294c2998a60876f0f7c1db899f14da14cc4fe43df94ba27dc3278910876f106c60f8809101e20343fe87fb10c249148fc8a72840b17bc10285bb0b0648e47e385bd2676379a1c1c9dd148a265c52381730906039c27791ec84a3191c31d81f2840b094410285ef21820bb691c8f65201a4d742e1857e84a343848608f791f59081687085ef019e18b41768f790bde18b431580cf05da0e7412890e1066657ec78f865903e60aa41db84fb06f20bfc102896113ea0b0c68142519e7a1a1c0538f20840b4ca43d183ab27f1033e0f882051e3e395c99d80ce840b07c40ef81db0eaa0e0c10281f304a21962067c1df03b6004400f8659019d0e0e0f8875511a2077c0ed80110b921c044598383207e196421a9625116e088c45e864f0a02106c0968eb887070b3c0f885d10e020e0c7b943cfa6b24c1c07384be87630eac1d8800712c10edea818fd50bdd00de1b88569078a00da179c2f3027d0e7e281850f12c90a5e08d8297000e104c0fb8ca48737368c6e387151b790cfe1778be4852f074c12182968627074c60c42db8b9617041fa42d982ae001a16acc5518a61a44628412185b2048214fcc5d0975095612a95bb09fa29ba14ed3cb000d0956add896a848f01740444201999e098c69d41fd83fa09541318d7083fb391c1268db083eb43043bb41b1800e06c41b041d1800e06c40dec265098e33fa0d8cfbb08250666003859d05b5065e123800681af111c24e80d7159d043e08781970b4213720cbcca508d64f2a09fc013143d043e1d88a2c806f05d41ff92630fb21f6c3ef87cb102a40bc80b83270e3e555c2f1803681ff0f241ff87d90fbe3fbc80b931f1fd903361ab907e818304040ab409f890613b41e580e70222070c8438551099d004e066895d0026276406e82b3077e03041b58b0b07560ea47d987b1138628b41a5883b104203fc04f8a2b2a1a264c0fd8a271dee28a42d091910eb6) (ReplayFast.packedGroup 6 0x75e0be8701147e0fac1bf9136826f04dc1de803f0ace0704aba85092aa20d5402b41c19d0e063c1a68012826f001c1de831d007e159c09b818f06960c4436d8d9d0a120ad4399864d0c3e17520c7c0070e7a0ef41d3813f0db61d642c785b1105a1f8480141658562015a09bd575134a0d5c81e40cd819a3bc201fc13712c6063c52c81d7007e28cc1e2926714b605941c041b3877e2c5201fc18f0366277c01f8a5f08121cf48f9867107d645ac52d813712c629642879605104e20ec8a18056836704dc4b1818f14b2143c0eb81b314b6059452e94cd1042270c06e92a70796062cad58a3300da3c4c4cc41b3831e04dc4b1849314b1063e2058fbb14b904de204813714b605960eb803f14be05944ef92f3146601e452c907114ae3bdc41690af0fc23a1caf9899882cb00fc0eb8a5f00f229648388a5703763bdc41089c328de4434857413783ae04dc4ef815daa7a015a09bc1d7081242bc7dd8a59007e297c39e88b3026e176412d85a707b104de7dd8a59007e075c52f873d02ba193484e8a571b9620b43f0813713320dc40eb82b5231504de0038fbb14b200fc52f873d02ba193484e8a571b96209440a88210f96345499f8a33026e015a0aecfbb14b2075c01f8a5f02ba266485d8d1514ae28cc2c883590df62a2c550415d83ae0ad401f8a5f006e2b3466d8a32807f102401f8fbb14b100fe163911103ae00fc0e08a55116610240d986db0ad6063c3b083091dee16c477984e904b6295c2c78963203a05742698165052e0f420e0c4f926fa3fc477841b383ae16ac0e08a5a807f075c150899913be42bc0eb85ab0382296c1e1873b1166102485d8b91070a1b6c1278a57245200fc4b185910abe143c9d892ed14661bd41be81b28543075c150842116e10a860038409027e266474782a088430d2c17a440b8756075a204c38103ad0cae1ff909318710c868888652858f42bc0ebc007148507060eb8a59038229741e18915074e164400982a1a176295a0ebc99914b25084a17886b102a1be4a27869d289907063448a58836729540e088210366297c413883b0bb20eac52e92f314b65904338925300ad070652c85d90702125c6e58a57116629549798a5f0bb61cec4438a53047a42ba0d9cfef26f9053e1b68056818f189c28691ae813f001c4b6902712a642ec25e4057893227fc263809f140a0f340a789d500ae2564a338b3d09aa037441089f91402031c77b95d10366280a02bc14f13aa1264263809f140a27fc44d93cf1f9619d44c788211fd6194c499805713f9053e0e089f3098e027c502903b029e21c44c787e12be50706003809f140a12644ff889b03822804204910b10de0cac80b8ef70ca627f411e89f88383131c0e0898f013e359c50241c18812075c50084c7013e281424c89ff1c260e9c2c881c083af001c204910d065507064fe90bb002506ce4fb95df13f9053e263849913fe027c502903b10de405c1d38ef7002627f485d89b8813f126426389ff11360ad40d9832113e60f140e089d507b6263c0a7855f0ace27f44fb9071140616541da91ef12b20c8c4fc85030ca6193c04f882713f620ec592414f800e06cc263849913fe0ad419089f3078a07044ea83db131e05e4380889b22ee56dc814895913f60d2c16382a10026280caab8821104e270c41d906f118215f406c81d7093227fca8589f7230614244fe83a5029e51244fc41d78e0219ec33e81d70e590f6e0bc856b06ae40a20e0c409000e06cc0e0832113e606cc26382b5093227fc44283ab0fbe280c80b85cf1dee27f2190c1b306424bcc2044321800e275424c81b3098e27fc1d483ab140641c429889f911d2140c41581c186563a1c4c741b3800e131c24c89ff14020f6c4ea83cb064214dc4ac842103660ea41d58a0303f627f42c88ef7200e20844118825065642b44e18f2d223a3f640e084a30aa203644fd840b035627e493089f68a6f0f6c4ea84991402124c4ff4321898e126419043db898e280424c89ff0a6e263c2aa89f31c1a1bec1e28b1512b20eac5019125093227fc44d90bb07ba27f41ed89f68aab14dc4c7800707d61c340be832b06ee44da29bc49913fe131c50082b506e20efc1d583ff162a280c3ef8959202e3bc432984f90752102c4fc44c7800e27d224ccfbb0811111e15a885680cb1d7c0324409800e186a16cc007149d0b3616c82cc87e73d4c9b343ed800e111a16cc2fb05f23302166cdc705fa3272164c00708110a9e00382c8853f001c5224297854e489c14f85791eb64eba12dc5030a12294a0fbc0070979078600383f2837b55cc2b483cb140a569caad90f682d3092c24c825e80470e1439840118e7a0784008802303b607c44658e870db641cc0b441b18cf619f413040cf83c61d6202fc00707d900862418d6e800f017c00380cf004104ee8998194800f06f409d800719fe001c26381b1037b0a5c90a805e8363001c132813b827606c416c805e8237096c609405f800e08ec08d81bd059a001c0fb8a8100be14dc9fc8dd2837b04ec08dc11b037a001a08dc57f02360b34540805f147e001c5018555040e53822bfc1f7000e0a5c24c8556806f1bec01b4579891256f22abc2390a7d107685d829d07150dce20e83728a9b2c44524453f880e088c06481f3000e0b3a29dc7290ead14d61ab83c9225113ee2398ccd11fa))))) (q (q (q (ReplayFast.packedGroup 6 0x240328a711e3200240328a7127aa001c167827f12da0acc004806514e2299c28380571a12145c31a809b1a15002653f806514e209fc46688c9077e0a5c05989e90752388c1d3810314f2157c77b84cb1042209451e89c3223a2c2c94f93271fb225b406c80e301ca268c2a8817709a606ac533803f04b6106c921845b00560022081c27f022e4a6c543873d07520efc85d86e71346103cae58102822f09fc1d483bf00ca29c42c8859314f2299c85d84d3134625b428781028167001c53f806514e210d40598a87221621bc80b865312663bdc533803f14f2101c0fc40b3800e09fc53f8e23086a0efc15a806514e2232c008873d016620b441387e110760ffc07381172c82383208bca7f14ce140c0328a7104fe0ad446586710cfa19ec35282612301039e39e91a90362103a059c65309be299a032c27f00ca02cc53f80e18796039c27c8677163a070c25190870aa215ec26740b38b7a01940598a670a3a0a6a059c0e112da0194059950681c316f403285230535019633b89e900ca038408b8a7f057e147c1848a66857f09fc14b84e914fe13244b685290b4e0f9426682bf150d03860328a7f04fe27a426484f91a7a0f8453f811705a6299c184896d01c2339a184c00704fe0efc15a830907be4e9c41687e107fe0dcc02b430984fe232c1ee8e2285a709fc2d384f9099a0afe223864d29110a5e54283ab04fd045e53f827f007e04dc2798567150e0f343188b750b6901964f482bf00ca13bc27a829680cb01942648d3d26760042032c4c904fe25b427e8309100e1ff41698799106a019409b8d3c80cb167c27e80e1056a132422386a70c3a045c326861f00da02c423e925b248e01942ac942c861325b427e80e12c6e4d4414b42bf89d20c2415f896d01c258dc9a8803f0a3a299a184c80310da1ff441a84e904fe27a415f896d05a6147401f8137087a2a1c275844711c21cd432690b915090b4e4b68a6704fe038454f8a85100621b43fe8835088e19347a0938a857f09fc4f485230a4200fc09b8a67253a2a1a088c0e702224a7a156c51908820ab438683b8855b020c86c42ab8a223502032c59f0a3a11f4639924700c90a6e7e1803e852f299c141cf1f007d09fe0038a4c84a7120c277843d0c4e469a127cd13043735040968be483cb495401f4059800e0162059c8070f6a2c2a00dc00700f2293401f86230022277400d8961049e293c2d08f411cba0c2405985130a6212cc97582bf04a631e46d38e788167001c01f824f149e168403c8e5d0036258452683092bf63d042fe86b70e7a188c4578a450a4e551452490731802086c0f28c2b01660dea127c007002201e400d89dd149a00fc12793d5148a193c00389610a1a188c99480dd0d52368441a424f800e50ec4b0401b800e00444ee8079149a006c4cb803f1e221ebc62080568023001c09b8011149e011403c8a4d007e41dc518824f148e1f3c4b0932916ba015a127c0071c6e19dc4b0942927e904de1d581370022449c51f413780220eac1418a7b049e1bec1ac83bd007e01143119061109221443e587f304fe25bc5fc8a7327aa04dc534427f807e1bec3e78a7304fe10f41db903f2ad90a0e7f18044847f0ebc16c4219800e26c410c423b8c52015a0e8c3bf216a015a022c007002200fc0e8824f075618242848623008a28fcb2086711266209c41d95750d4d0866518835f132d074600381d100220b6401f8609000e14242b3938d104e20ec412911d0b2a015c23595c70516075c327867106220a7c578923112c210ec06341d1800e004416c803f01b20744078896100ae1824824882d0f320a6a0e8c00701b2004416c803f0bb20c4430787fd1042319c30441378df6188c2b085512166015a022c6fb06c50046003873d007e43f400885cf0b4a41cc022813f26c20e9c0038a31149a0b4c3118e928023001c7dd873d0e92086409b801112c20adc0e8829f0a6208fc964948483a3001c156803f092a53a429681d11d75086639e90fd1f7608645458713008a00fc2b683a90a6253a476095132506214c80b823b14ca23a42d6423b8836511c53b42198e26011439e803f0c46086485c8407047e08ec7274219807e53a414f8ec103a3106c52440458e7a4b54a9a4011800e1cf47dd8749026e293400892390ce201141b380f10cf619f41a082ab03a209dc003873d21fa015c2f58383061d0746003873d0e9204dc7dd8a4d247219c402283670cf6004433e834101e20aac0b6903921fa0744343942318d6441402b93f104310746078829703a2031416841d1800e1cf487e803f00ae17ac1c181d105050aae39e92390cf619f40b689cd0682159429e8aed055608ec20986011c4e02746524045800e1cf42988045047e155a1b3c007062200fca74829f0a4a0e8c1b38b3486fb001c457436386b2432a188c007148d0c2628694c6858f0aa413e82a18c02199a14bc0f1017e1244795424f875604de09b824f0aa62a12127c079150201e49798a3b0b9e29dc39e803f03ee1b6c3ac80570bd6169c0ff8a6529d2106c70341d78cee13cc145957f106a15cc3fe88be826f04dc542803f229a0efc28482b51c1a554209bc03f026e075c12789a5077e55d4284814f2aa1093e003803f0ace173c979923b1472265499f86710b22142415a94bf2aa2187c1a592d706c5075e0eb8e8703ed) (ReplayFast.packedGroup 6 0x57d4b028d4113d6208409b91270a3e28fcaa38a6906b20ef41ee859309063c24193409385b2004403c80092bea27ac09b8f1f0a4604e46a040118022004c0d580b301262a02059c2d90f9e01e406e409383560044009823d13d602cc01f89330a12208441289c3223a024c9108a3e81270b6414d809313490a6e16c95f500123c4c03680570c4e3a247ec40b38a3202cc244946d14d108f616c813701e255ac792817d031229a41f289a481670b6405989eb203e04da059c2d9056a23441e595f5001208f451f80b301b203ac14d8ffd055a269401f95372b550a6e16c8a7b1dee20844e1954a81674704059423d85b20f6c4d283d91a8106ae008801305b22a24aba83cd03562a046998d13064229a428a84891a82142401f901f1e4a27ac09193cf2bea269414d8f13001106ae54482d90022004c3e789eb16e257d400481ab00ae0db40f08315134906ae544957713d503764f595f50011004606e8a8900222a0416c83cd063a06ac51f846d061e27aa0d5d3d514d2141c16c83cd058a443c3ec8793106a0ffc822861f069606ac0c08189134a27acb1c8b55047906ae8878835101206ac164431d80122c4c42a803e83574f54534931d0a0e29ec822861f0efe1adc36f81aa861f2a2433a82d9079a0b1418e853520762694436830f0f8a0364a5b805681bb004454082d901ba27ac09b8f1f0a2e29a41efc5071a81037603c800905b20b14a29950d01ba28fc4d2818127aa29a42838b0b1f661ec41a587971f6e06b2155c517007d0046155803f2ba220844e183df00222c2c4f543df855600fcae888211fde4cf2155c50f05560b6453483df134a053c329882d0fc20b6416283e107fd0f964498a3e87c30efc16c43df94d2194c41687990fc220844e1850f05b20b141ef89eb254e4adc8568a3f00da0d2c92c43df85b223440be9279077e0ffcaa3834b035a06a45a3808507f5074641687e103a10d266f583450692015a1ecc2d911a21424281803f14d2182c2658a7a87770efc27c82b5029e05ca1d8c0d915f906660cc80d286bb0e140d6405980b20d721d4c59123610dd608082ca86c711ec01f433d86ea29942778a6e854304ec147812484630c34242422f850e17f412a4131845e08c2084c1310212004a140c2f705420894140432382fa06fe549840280370b3c1538057054a0324191803f00360cf431382ed0ce219dc28485670622134c0df82d90876165463395c7104a193488e91c286470c8c338867723520c42191cf1f054e14c415382cf01920bb41b1805706fa0a9416c83b1062213e41d48a490c16406c19181f90d6e00249478fb505b90ec6167805706fa3c948d494730882048c19280f1057e0164004870124121574213818504ba33aa1d4c55f09f2372c41188271e5a20ec352864d0982106420a43638b2a14c416c433d807e006c17681d72afe0c442ca84d305b10a3618884f5051a13e401f8f1f05d90a5614a8bce85cf0d8c2ae4255850e52e413e423d80da07067ee803e835744ec60f803e82e741fc77840e782e615ac1b69028813f110401f401385ce12fc009404580f20022009c1ab05ce07dc00982e712d601144b489710e760f0c77b88211fde1d9c00992d0808b011400982e712e20f0c4b590bb0b4a254c2b5809f12ca164c9d8891512be00240c48705295e37442338d16813f004c17386e7008a25c439d83c310e6406c01f809f10423fbc8e3903b001208f44af409f926625aa022c01305ce25c44b5895725363f2c7478593104225a44b2809f067a24cc01f401387620b9c4b5801312ae01144af805701ce54f400440e7848210b2022d55900120eac265896f20e225a2009c1ab0e7a43f4173895f076206ac4b58873008a07041dd8255073e0e9c00983a901cd0706173907129ea07021ddc2e712be0024b0283bb10590ec61d882e687a33d0432695fb0d6e3d1c1ff86f50fba3f0441d86710d4a13a42db43b982c632ba193c3df00120eac5398a3f134a1bec0ba83270fa2405c77b949b14f6427c5344091889e04040484007800e10721b9c00706e50ede00384f082c3001c0b0425d800e09720b5c00702d50a36003828c871f001c1c7413f800e04fa140c007050104560038114875f001c9f34393800e1822114c00704510e460038ab28327001c0c9438d800e52421c5c00726910e2600392e48707001c99f4381800e366a1b3c00717350d8e00393ec86bf001c55f430f800e57c2184c00721a10bd6003838a859f001c16742f3800e0e22178c00707190bb60038a4a85d7001c51842e7800e2582169c00707250afe00389dc8567001c1c8429b800e0fc206bc0d704dd0a5e00392ee84ff07740ed826185ae015a0fcc007132d070e37c86bd0b321cdca0891e6832f2e14116819683634c4c76b41ab800e0bb20bbc4df0a7e09ac3af416795b6015a08bc0070b8d01ae1c28008804b0ac433b802500d62112081c00714a10396003919c81c7021c01f4049800e34ac0248cd905e204fa059cd410a1200fa024c00705e6001c0f88c9110821bac0248027028a347c173813e81370bd400380570712026c66c82e905f2347c6488145065a059c56d409b800e0e241c980570136324417e82eb1aa6347c3948723065a35245b7822119d5026e003838907261c14a7b8d1b0e55019623f803e805716042c3875a8013)) (q (ReplayFast.packedGroup 6 0x222133c09f09c104061d5801081170404045408d82020232131c101228907f608081fc81130404044413382020b3a009c133002504de09b8012826b04d400940838106004a03ec07d0025038e071801281930324009425f8a42004a12dc5150025093e28d8012824f049c009412d825a004a08fc11f002504be0978012825304a4009412b8256004a076c0ed002503be077801281e303c400940e981d2004a05fc0bf00250316062801280f701ec00940818102004a075c0eb0025048e0918012849b166c8fd4177842205da0cbc06d032d075e15881d68497157c1d442498b4e505a101c5d70405064e0c98460848f024c22f423f874e08fa034c5e700d1081604982048487024c1d6423d812616a211cc21117a5089604984d0843b17eca71420f8126083a10dc2112171045e0498116842f024c20b42118126101a100c09308210236227808c83fb113c29541dd889e10c20e9c44f086d06ae22784328347113c31a403f88fa00fa0cec477007d05a623c803e82af144401f415588de00fa09dc471007d04e6211803e826f147c01f41358a3200fa041c083007d04c6234803e824b119401f4121885200fa08dc62b007d0466316803e822b11cc01f410f88ea00fa03ec07d007d01fe03f803e810b021401f410b888a00fa083c443007d037606e838681fb024c20240558126015206dc09306f65222056c10f015a08b414c40a3814603f406d40fb8c4a015a07cc03f0c6e004a070c7490126195a06bc03f0a46004a068c0d101ae2df410e8d9e81af08441b0406780ce082205ed57b2a8a3bb400840b3812614c204ec51d007d00f60268607245e2b2401e82311eb9021e04980f8807b5034049883100ae00f49ce8019009a181c56481db01f648144e682a3017a495419e8e731d42085c707403d803248bc02686071592076c003803d0012015c3128ea3026239e2031c063009f04d4009403d81261b64202872e8033024c13b80d6800f010400c80070c0e48bc56490bb009d001e00c88fd0082024c04e8f310c06465c7b4808708e242ec85e805703e2038420b80070cde02cc01e8db481c3024c0438577010e0b3a04ec01911fa024c3ab841708221e949fd9047010e11c40d28057021619bc00480b3073600f6750822b1d990066020917b003200f447e875700b3015c36c82d300120454a6c403d808200f48bd404986620cba01ed20f0033038447e8041012610443d293fb159211c42348049007a006402b919100b2077445b88c30a06339202cc2b30dce024c07d4019a17e1b9c04991d9066e002402b801900fa189402c8155013a34e202cc057001218942e888b70232041c31b830100b2339208cc9030a0618dc461410784f24be426286371d9a3c8c19e4019812624840448019044900f63d293fb00921b9ca1b846908e2010404984111592105c07088fd1b52042c004803d0676048404e8d3f1a721c54691409d820e18dc04e41078b7202ca01ec6e700790126020809308222b243d280e111fa041c02486d905a5041e08383ed05a5041e9c08895027d038602080930c0e48bc6cb8ac901ae105c07081072861042e36c83f4820f004c13d827703b608c412394ad0502068a070c09301ae09c413d8277082e20c491780410c0e2b246cb81db11fa01f4a0686190a8608c40aa83f500ae002431294730c6e0cf469c40d7a81a1d5a04ec09d28e60cf2049c0df054e0654070809301ae561c06fc0e101be03840e9823881c30a9c0b440df8142067206ec1db03be155a06ac29f0a0a0bb2059c0130a0e0e7c5324093854e024c06a825e812716842d380b30b02024c30084e909760cf492a809c816704ec04984e90b42169c2c080b301ba0cf404e9255238212ec2858123153a11fa06ec01302ae32946d381068167024c2d085a70b02042c274833d013a49548e09473023e0d3a04ec03f04b6140453240938126099c6a7809301622ff404980b10b4e027441e824a813b180404980b10b4e4f8419f40938b4e024c2d280b3007e492c06e809d0542169c189828f0275037675d80dd01be0934124894926f20bbc5da40df84860376769947904c60a3c6da40b3812602cc06ac5a702760a3c0e981248167169c0ab85a5025a04a4059843908fe25242fa93e1049902ce0ab8129025a02cc23f8949040102ce0ab812d245e011c06a81fc812702cc06e80930b4216942d3858f0b0229241768dcb0abe208c41387f910760bb414f8013054a24e4a8f867109060c441d8947081bb086c059c11b0b4e092c41e89008127169c049801302ae0aec60982cb01270af41274045a4ea43aa008c01114e601148258a88808b01144f59127147e02cc00482d9008a27ac09b801114e6024c00984fd1bd619dc71787d9068a1ff454093512af102ce16c804513d600445398093002613f403c8a81224e0d2451f4045802229cc16c804500f2038454040458012004453982d90126004c16284fd008a28fc1e580df05b2458c3ec879307fe04641a5837100da49644d2404585b20f1c8b194bd0fb22a04ad1804481270b640088a7301262a0405980e113d502ce059809315020b640088a7301ba28fc6f983bb1349037616c83c505b204dc0088a7301262a0427c80dd14d2147c6a040dd85b2024c5408653105a1f848588056816700445398093150213e416c88d10012) (q (ReplayFast.packedGroup 6 0x74c0598ea280e700541504063a9ee0c1c8c3403182660c3a00cc0631a5a322c6798bdd1a6200c43a5801880c70fe41cb80a503f1016e1d082ff166d0116026860703b6018c039805b027204ec071807f008a538ca7b8159033e02141f182bb091a08e42618277084a044c17b83fd075d01160228275061d0116031807300b6015c08a80e3027604e4022808d019648fc13b875f0eba0382065c38524921272046c07300b6038c0318057058604ec4a58307010a1234261943904ee340a02ec45d0a92118a02dc607009a074c9398057001218a405d404580e601b40318607009a0acc02b80cb03a6023428686272176418c939805d00b6004435b80090dea15b402283ab0621032e03182d880e7032c02b82b30c0e013407b8caf0506074c039927301662eb4004836f02d503de06581630801032e065830d29ee06ba065c0f70272032c0be8181057a00441c983ab14920bac15f81610f55032e09c8419057a0524065814d2bee00220a4c01107260eac1258a48828f04dc0278277248d03de303804d03a642ec1dc92730166068c02b80110012242c1d582ea819700441c983ab1e5e2922031c5a70022181c02685a303a6167c25a84b7095a1614065814701c6018c13480f72b3203ac053c3ab0519018e15480a700c503de00882a501ed051e02b82c300220c5407bc1b11ce60c1c1348e9081c3004402b80090c4a0e4c2878ecd22a206c2065c5a70022013402b84b50b0a076c04295ff05fe0e140a58009004e189499c817f159502160bd8607009a076c013817f018602140e980b3122d030e0d394e3035902ee0d18d48816757fca71901c813b015c00880090c4a4ce200cc5e9002218e400c849501c21e4405d408b83e20152015cea710863a8200ec2c90007000c108809d0186071415e801d0056155c0598f9e803b0844001809d0186071430b801d0012022c15b93d1265e04e40ce402b8422000c04e80c3038a07c401585a7048e58a462e8086805707c4302802a818704cc045409d8116007410880930266138ca72809d0186091204ec0030422090c7ae82868117000c156401d834a04fc0018211012607c485e821b0eae1d043af818d0dae540c0b680c301960bdc9b3801d03a60272001c093028e000c13780f68007000c0a881e300ae04fc0048369057a1adc0a384e90422024ca9688511076450c33882030a26055c0a481a30115080e059813f074e0e2a0f1c003034b0af40a385a70db226d4107831e82a3000c15e8093026e032427682048007000c9b3813e8293169c10881fd09da4ad2048c1a50121051e10887570aae540c07bcf5d0409037671983991d0900ae0f1821a8007169c10882bd000603dc7a9800f04e200aca4a855680570af47a9814704361d042d393610006055c357821103e200ac3828341013b041c2ae402b81660844015820f0b4e024c377932f0bee2a7456c8f37011709ac255401d83e2051c0c28d6c8007083c15e80030b4e084404981f104361d0407b96131ea6051c09f801d049203240fe8aff01ba05b426e86050012188c65c82f91b79007615e8f53003a169c7ae831f0aad000e1088757013a097c2d3821103e20c5c0a886e301ee584c7a9842f27b6005c0a48147094e080cb06813f00120a74001862301162ef403883a703f10c5e04e83170c06074c0078f52862f084418b950304910c5e2d3831709161d0497f43178d5e0c5c2ab4085810a0c72198c2ab07bd0cbe2dc858101e213842ac9160863b01fc013431382fe01ec1ae42ef870a2e44013815f010206ba167c81f047b0534ab341ff977e1a5c5dc41778c2e113208fc107007d026e257825680ef33546a2821519d100a62ac819c803718341a3400180020c3c1ba85bd0002024c00883b5063a0c3c1898d41051a1944281809f1a9e0a7c1679193023e08f45fe4001861e026c2de82ed0002143c6a0400181360c4c2de8d4105da140c14f80c917ca0a3400d8001059e027c8c981030f1e048c07883250f162dbc15f8ceb00a600a49e780768137089418985bd1a820eac008830f02ee015c156833d013e0bbc08c9409023633ac04d83270a0607fc51a432783fe28ea04dd10d276e04fc0c0809a855b0ab42c3821a82ef143c27e850714de2994244823904ea05da190c0e31e250c4e2de8d410a1a142427a850114de299424482ad0022015c3138d4906260d1c308860d23250c761da82ec85270eac14f422580120c741129191012635041498211067a0c846a886951a263e340d18277013e015c272838f15b50c8611292d51ec50a4e11292d5052508960048011063a0c4c11282939ec6239a112c01100120c74189830f1f1a33aca728f63044a35441368292863b03ec6a443158a1e0e4a189c5f50bee0c02030c06109f50c3e91f805683530284718417b82b205ec0d4408f80ba023a180cd4f0e96354a17ac09f026a05a20c7c11b031d0bbe0ce8007007d0b6604e85b6859f122413342cb8b32480a15ec2110ead0aee02e855d011a04c2159c25f1e390ab604980c904710a8e07881be854303a40df429b8c06074a14cc0e3034d0a3e17a81a8850311241ff854b10c909ee04f819c831f041c0ce40ff820215ac1de8357056a03fc1ff87db0fbe40bc80b8ab11dee053401b8009217a063c53e42798a1e0b141de80cc84e304e42a0408980ba) (ReplayFast.packedGroup 6 0x84c5e240478c1a3192020c09309710076030801d11f900f614f831125b2040a017c04922e60c0c2ae872505e1003e33b83108007015c00181550276006400780ac803f07a45b981f51ae5003e00c8003027604940aa800e802b01ac09f400f823a0cdca684003807a00540208e63008201bc00780090c4615b400f802f09d2006420c84b1095a15d415280590006011c3108056808f0bb400487ed223a1fcc7f7883910a2012c3539283002228ec1c691270cea2a0a001c06f0012188c27480470ada106435b800324a20044412938c80b30024311812f024e015c0d18c7900b6025c0c84041801e0024311802f09d2106402084af008e1adc92888251816015c17686230ada13a4ab488510fe6188422c825b087a29ba025c2ed2912508454140478012188c3ab801103464ce2020c00f003e00bc27480190096068c0208757013901060d18047050e0a9400486230ada106435b860300c649440ee8825008200449c68bde80830104373830900b1012e01e826d009500f600780090ada005400f84e9003210640388047044609f432682a500c6188c35b86a9034620fc41c8af90fea205409f84590636153c1a59060801f005400c800f007a01c603781f3044604b42588e30807b007c00780190016011c02082230bfe12bc0ee90bd00ae52d4038400f802a007c01e800f048a170c12b81d32c3a42f4164403d807a010400580150032015c12285c30b9601c61a380908097011c00a801929660a1a01ec04b0c9600f2025c02f002a077c013806f0372096454a804b01da061c12282290b86172c0e9834715f6532c164404b84c607f407a95b8807b007c00c803d027e0fcc1664015803e006400a800d012a01bc02580bf050e04bc02b862700b617e487881a322f2074c0e68729203900f601e831b06320de405c82e30b1a1714256825680b72f846688d43191a0be40f6404b801a01bc099805a803f0234025806f09da053401784e90832007c3ab801107260b241d59049235620945248b3120c607e200fc08d00fe0064025806f003e15d400a84ed005e096c097805700e217e487881a3068e183404380850021021eb14853b264a0342038c2a5009601bc2588223002a023427680710eae015c008809d05b602ac3a3836b06f253440cb8b6a80e3015c3138f3d04122e2c1fb93252c5201c4008401f811a01fc00f8015009601bc276802f0032095c8bc85c104c63cfc05f849101d60a1c111812f0156015c10480870e7a317414b84e702de156415181e0810f02fc043828681230824056408d809612b429c81aa810f04bc02b809d0c4e019c5c2408580ae189c27693390bf20d1c3098ada80ff0064025806f005e01fc13184b10446077c12286870c9207f4851814311da009c07995b880b700642ba805a80ff012c037801900fe12c409682571c8207ca03fc04b00de13b40178019050e088c152812f03be091402b85c30b96174c3138347010e0274008806707ee01c61c9874b0e9a571a037c5ff0135000e301829b04ae1b9c001405f8cea040a017cfbb005d016e14381f3008e06a2017c05b005e04cc12f403d8dc20a6a017c05b054a00442748019083200bc0238041009601bc127812700ae189c01e864f0b361aa441b87f91fb612848fc84830d6e0c447c183b303ba2c0c2f085ff00bd01be099805a80c7188c5d18bc8805f00441d5802e80bf309c6db929918ed00be008829f0c9e00bc127831100ae19dc129402f80220a7c327801904ae17fc30181ab0b3a150c8bc805b054a13a420c805f128a04fc0b181f90ade01c439980090c4600ba02fc59d0a86024402f81f900e22edc313805680bf167483182c880b700642ba80450bfe17e414381f3008e0284718824f025609848b684aa808b095c0238254807b189c530958d0cee278429980a9133500ae14f8941062100667ae8607003248bc015830f04d2474c01e8d97044900f60b19567018606bc0be82ff00be0e82015c019245e00ac3708057008a016c01e923e809b1f4c081403d85da0a7c01e80110c0e013412b827700c6140c0128311026a3502031c1f9007a004406a806f1a82365c5b5405b803200f40804045803200ac917859d04620a42015c02b00ae0dcc695402b80ae0064026803d2bfe004491f82770601006601880c9008a0c3c13b826900560064031805700120dcc312805b06ce1ad467c8d2507320bfc68c4063809a181c000813703a602ccb0e8305074208a486a805e803301340ed8019030a123403180af024e0002031c057009a181c2c59247026e04bc0e98627213a004405d86e116d601d41d581f88033156c02b805f0742016c17f8307060a0dcc00c84fb0e5d00ae18782690062032402681db005609640db80e92b3100ae18782770062032402681db00e600ac0978123248e0b42015c031061e0114064827700561ad4134805700c601fc88f8f6d0392049c3af407f861a0c1c36d800906e6189406e406380620c3c02280c904ee00ac0ed804d00e6015c303807f29ee018c01380ed05a2051c0e986272c3a02ea03fc6b5009a181c0ed807f013a538c2d9961d004e15740e9810a80ff1cbc04e402b80ae01340ed855b00e601fc09380ed01e2491c01381cb0b6608a479d8373005501fe0ed804d0ab601cc02b8607030e0b44114924700120dcc56581370c4a)))) (q (q (ReplayFast.packedGroup 6 0x54176837903f2035c12e8236805302a41be8057054a022c35288350ffa01a43138065005201f40418123037e067415f809f2a0e0c42034c0911b5e01a405a408b811602a205ace45184236bc04bc0992695025627480a91492503c1768c67271a04d42a48f8f062102461d982fb01522fb46d7849b1b55023e17d8db28117140413d828c81130984095890280b30a2c02b404982ca1a9200ec0d101ba17d42eb863b0c7a18fc00e80c9006203541ce8089056a01641a380488113017c0b28e8080a700241c48a91281e0bb200ec0dd0c7e18ec32085d70bea002c06880df01aa0d1c1ce805304ee04cc00e8049264a394c6198dc51d8e02642f982fb2695012609a81e4803b015c001801d03ca0122029c0d101ba19042fa834700ae002c06f8127043a006401882b11826389c6558e6b0132107c3f280b48017015c011800b01ba0354320863b1dd2395427b8c248017059406f802300163b847418e1f04ee08546e34017802200e41d5839303f2218c28181ee8017032c06880230112014c389837f070a0054106800b002e52ec16f92fc811356fc004405381a2037c011805304ee081c1048379065a210455c813e80a7008c74140518d6e00e2011c0230d6e0d2c008800900ae1894027c719109600ee7ed80398e720eac054864f161900ce02b82af0022015c004802d0c4a1c64327850721d1008e164830d06f21ca4011805729a202b2011c2c90dbe1b84368830d0e521c940118091006600ec0478089025204ac08e81e7031e094401c4033825a00cc0978000806704cc096402f85560792016c0cf0151001e003802d044e015a016d43919b1001e06f943904da362c06f826d000e09cc5ec4007800e50e406f826d005a179c30f93a103d64d2c16b8b9905f20ba417d8b59172e2e7c0a2832d1ef9001e003802d812a52ca003c0df04da50e41398007025a1d4c2f381eb2696189c10a822b05ca038c6f2861f1cc20bcc1698705066a022c2ae40078bce50e406f826d000e025c94c81eb05ca189c10a822b01c60d6c17982fb05d2378c1968e58800f037c1368f4b1875001634e8033005e037c1368641000a001c7354005805e037c139943904da1a7434884e90136013c9b78c0f1b0e2e749d08005005900be34e86971cfe026c019811704d609a408d8697005e30746d685e700a2048c71f8c711c0a025c10a81ea80a31a5c274861f016e2eca017c117006609ac134811b0d2e00bc5f780bb16a200b402880531c722fda05dc11704d209ac34b802f17de00cc0a3811a805f045c019826b04d2046c34b80bb012e034c2f393a103d64a64313821504560bec17481491c7e04c40718df71c3200bc6f641498456066c5d48c971749034e08b82690d2e370a05dc117006609ac134811b0d2e187c05d8c4702460c9406980568177045c019826b04d2046c34b814905f20bec05d8123064a066c02b40bb986a02ec63e41498bce045c019826b04d2046c34b934b000a00b461f86970c3e048c192819900ad046e348869709d2187c7618c2d079e026c2f3811b25324d2c63d8005024600b40ff411b85f20bec65d80bb1dc502de22b8064806b099c08f40338d3a1a5c2748033006a046c170848718be02dc2288c0c82370a9c01ac0330c3e1064274845300ca17943488697006a046c1358269185a2fbc0a3ce3f17ee085402b411b813600cc34b869d0bca114c01a8c0d04de361427482e10c3e1064032807d00ae38e4206403381be09cc34e943904da17942298032806b026c24d8035252100ce6098d8b0066026c9bb4007800e17fc05c41198cea2902067c3ab00c501560a380550232046c067414781160d8a083c5ff095202fc0f2408ba37e041c36d86d70d9a022a0a1c1331cb5044e1e5898c819b42ec0fb406380c6044c06683c524ce0022066c0110226018c162809b028603841e480cd015e32c41d380f5217604fa0a1d071077a09e405980af03420506743813e822703dc052cfbb0021018e00880631f7603da031c1370022018c05780a50482002404d81fb03a2044a052c09b01c250bc00492dd028202ca031c0a5026e004488681f6807b018c01e402b80c600aa022c063008904ee0318f3e8183018c060413980c638c2003c063000d04de0318a34825b018c117412780c60952092c063058d047e031833c823b018c22a411580c62782089c063050903de0318a6481eb018c47440f380c622da075c0630a8d03a603187a481c3018c53540dd80c6534a06ac0630f99034603194b48197018ca5140c980c65292061c0631ab102fe0318d4a8177018c79840b980c6199a059c06314c502be031899a8157018c53040a980c60a7a052c00900c602940088a350b4202a48a68d6714d502a6031857106e20b14a278a6b0e7a064c1e840a580c600241b881b314c9026e03185070a1e299414f84e92322040202ad2d50d9a046c02a409180c637d2046c56900da038ca2384ff00ae20941b78629223a414c5504087a2de0a646be8008810b477c4d3407f80c60a4a038c20b241a0d8a037c2af00ad01ae73f874b1d05018e03182b71a2604cc031c00100c6024c10885a70192000ca0b40638022000412f825b026e015c1d5831103ae0bb2030c31305dd016691c805880b7045c00c4059a64a3a02025c03f023e2e2c085820880934c94a048dc51c3a) (ReplayFast.packedGroup 6 0x157c52485a50db2345c2ae812101f9010e00f81f902fa002c01e82ed007e0c44020809f0a06164c19c939700110106005803d05da164c88885ac807b3eec01bc00b002200dc01e8006806f002c020801f03f21cec2de8fe3149200dc42d88631fde54243f1903b06220bac15584db22dd00de00584e90022166c32780050e761d3c35b803705910106176800b0a0600442cd801f03f2194c658882305d63f6c0288fbc807f0d0c005403d8016193c3b080090b7a3f8c524957b03860aac1c54037a2063ee47eb810f06b900a601f800306c5008e3138234803f008c00f84e90b79007e0058761003e0afc02f80290022193c3c4886d10760122014cfbb0047007c15f93cf05d9007e005801f05da140c2b591112755007e00f8029004500b615585b90b02099a014c00b0652029200fc00b0e761d84188802905d6062414b801f005a03640e4858523c603e2016caab001500a60058311051a1d841c583d515c6009400583d50dfa123c39d876b10d21fe4052800b0906166c96c8105087d009606b8d408047093c197401f80de1d8401e80a4802704ec6a0400b815201fc031801f00fe0044079800b015e05f40068029002603b401190bb02b642f41474023803e004c07880ab004a047c014838301b204dc07b80b31b9620843e1835100ad004e00f8029026e002c057817d004a03dc079804100fe0044a3085850b12162c01180b3005a20844128fef102a40ec07080430646020406280370026002400187012472341caa7817700a9010e03d803700123a1c57340378abe00d6acf80568047002c01180ae8053007c00580af004a03dc079804100fe00441df914d01c2442c4379017005251842c4858b014600b607b80b301ea372c2d684e9006900a6079800d02fa036407680f10156021cb27815b0165002e00f802d01c2002c0048371004a03dc15a8037026e06241f58029077e05ca014c4e90052047c078931704cd002e01280f700fe004400f92f3001500b601280f70ad6053c016401f803e03dc012c07f0149007e01281150782007c02b402d856a19d41e6832a804b01fc0088115015e008c0598e8f01c20e9c09f8e8702ba0022011c07f019a004200fc2c101cd00760a78d2a803306b40718057005248fc0978d40801b00340be8072800f0eac17680090c9e140c2cd8a91104e20ec02b82b10c4a1aa2002c0230022001c0028019027e007caa38019820202a401282a50032001430f80070022008c016801d008613a4281866f05d9010e054864f1dce166c35481b1107e000c80b8052805b001c00880a90c9e001402b837909ee097470d4025800e0044011816500d5007e054864f1dce0bec17e8dc3043a32fa00ec0110012001430f834b0712013a00cc0070022008c02b82b9054e01aa002c019000a001c04d80110046007401680070022030432a40058032016c0118011000e009402b8019267246fc313801f0086000c0d8803f000a04a411140438ca233fc13280eb122100a6280850901ed009600380110046002407d9338803f00440f98195000a007600181b08033015c00c800700220404054864f0046027416491d906160fbc1c282eb149207e400f801d00520bb40ec8135004a0c42014c07901ae0aac157803c803b022c65a4019800e004408080a90c9e008c02b80190a5e00a400e813f0d8a370476d822d05f22f045d38cbc805302a432780090712189476d401d800e040405480110c9e015c00c801f070a0de40fc82eb003a0abc025401f8c4e3af200ec10106f20bac1c281f900ae004400e82ed00f2013200ec01900ae001c00881010152193c00e8311122224f409a9164803b02a401280108033001c08080a900460d2c524940f0a8a0bb404e814d0a0600640b1837903f20bac0ba83e6803304045248023000e0044054864f281e0bb4281854500ae166c00c82a52b8e04cc05480250622027c09a819c8033015c14381f30142010c09c835f0111002e07f8136800f00441d580070c02037c00c82770046002c52494e302ca2412005c00701be0064011854506160b22003c0df00ca05942ff8003000e0074008800b008a39b408380a6801701942ff80b90c82037c0148003000e007400580d10192334417d813300ae19c42f8801f17fe0a540918f61169e084c5fa401fa5324d2c04c82d502463d8400f406580ca001c00e81651cf1019602b8065006200a4005864d00220a943a683ab072602a400795c70a0604d40334065801600a4011940f02020192033c031000e007400580df0022008c736826d019201a2032c011071201e402f4007800e03ec0044007847e04fc0148691003a034406f837900ae001c001806719c9001e02b862701a201c40188006809707641768079007a0aac13d40078d22001c6a086910096022413e404b825e02b2014c01d0016037c01480030bfe02fc0328077011e037c2ff80bf0006015c31381070096047c33780e880ef0bec6dc4065805217fc05f830f0192037c136801d00160344008813f00ca002435d80770136015c3128e4d1b72025c614407781be17fc05f80031d9636cc7248c230c4a026401881ea80cb0de4103807700ad00a6018830f0192037c13682a5003a002c326801100460d2c02b81010152166c01484e90d4a20d441f88390ffa405c3df809500a61b1435e8dcb027e)) (q (ReplayFast.packedGroup 6 0x16b441688270fc220ec00e80230012021402d898e8047004400084e924761c04338867b0cfa008a00ec019134200c4000813509d2269c9438066803300640524005803a0012042c1130009002e002808500150226005808d0009021e1408004810705cc0024081837a0012008c019002101fe088800a80fb19fc002407b8b7e002a03cc171001501de2b0800a80e74a0c0024071800a211c005406f9bfe002a035cc39000901a6446800a80cf222c002406580161e1400240639b2a001202fd5510009016e85a800480b354f40024055a4a60012029d0ad00090146912800a809f5514005404d927e002a025d2430015012620d800a808f164c005404586da0012021c355000901061b78004807b1404005403b8a06002a01cc3a7000900de77f8004805f0d34002402d86ca0012015c3bf000900a61e58004804b0f0c002402187fe001200fc00b000a14041b2872080330eac002401781de522a007c0e32451001e329800a800b002c00b82ed00320afc0028311001e0432002c00b00320afc00b82ed0a06164c002801f0206008441581f9004a0024003802915220e54008813f104620946a081fb06ee3cb488e813512862922012c00b07ae164c91d8f13002201b4327818b0642075402b40218016006415f801705da140c2c98005005600940c080208057002c00b82ed0a06135c6a040298016005c0038011000a007c08181fb14920bb4281859300122a4441288150d8654fc02b4025803e040c002870d0ab9008641581f88033002c00b82ed000a007c08183eb2c8206240e780210ce203649a980370621005e052800b003e040c03c8009002e29242b1859700321d243278739071255ec01c82cb10b6106401283110cf60aac04f802d04f605a49b7838f0186037415440258016001400f8103126a493407c915302c1005e00580190ce2007c0818079001216747dd8011002e0c44015942901f10066005801f020601e400480051f76590400882bf00320c4424180250b3a00ac24f80f8804b002c008859b0c9e0ebc9384019803e040c7dd801100f2002400b800b003e040c7dd80110b36193c0029641057e01e40048a49075e02f49388481005d005e005864f022e19bc27482ab049e000c11d806f281e1aa435b803b106d001600582eb003e040c00b807900121bec002856d047602f4524859d1f76004408b80190b72000c0a94019851200e2002c017014a002c00b801f020601e40128749000a0064155832f0a0e01bc1db81428033005c00f810300f2002400c821900160a343a480050c9e00ac06b80451d3900663a48005004a48a401580e2802f002c012801f02060bb42818019002e00a40088005000e1c0401e82dd07d207e201ec00b05da208c413883b1fb6007c08180070e0200f4028872e807b002c30f800f160900a6005801905da140c2c982eb005201040058503003e040c380907122d636743ab813f0d6e0b9c1c0854c8053002c049801706220064176801f02060df43268201042e04f401e80092476003c023893507461cac01487310db6038c179403d80160bb42818593007a0baa00bc00b05da140c2c982eb002e0106004803d8ad200f200bc01f02060064012801702fa341a00bc01705da002c28181f90ad64eac413883b003e040c380867d0cf619c41be8023002200148a08b04804705b41a0872b0c9a187c34f40178016008c012801f0206006417685030b2610ac273864b0902161c2c48b2f00821c0491d82e7002200140fc864f05ba208c41380170ff220ec25280b1024a0a941d240418016006401184e7003e040c2c0837d000e036c0084023804600de26c80008047002c17582ed003e040c0128019004600dc91d80090ad2140c2c9803d9522209440a8034806f002c00f81030022001c380877b038e1572011c00b0e7a1d0c9908011000e341c0e3818329dd008600582ed0a06164c00f81030ffa20846e58a91274e2924004856b20e207e48e982c88033002c21d82ed0ca620843fe80190622003c9124019801600841768653104a447421d85590a06027c2b3803d003207e401180568033002c17685031a82010400280188043002c176865310421ff4010803706210086010800a806f002c1768653104a447421d809f0ace031c02b4033a47619c402c402585d60afc0bc801f020600dc03c80090df63eec0088033051a0c44021802b0049010e005801f020601e4004957b00862922022c0d100160c44146801f020601e4004800f18ca127c06b8e9e806700dc0198045049e19ba022c00b006e00cc2ce82bf1f7600442cd864f05d6007c081807900121bec0bc8507009215b411d92ad03f2011438b8849109621444e18fdb049a20ec3a786a90afa530a024c3310015011635b86bf20c604fa019c00b006e3eec008859b05d6007c0818079001229241d7957b0066007c081807900121bec022806d01c6473c0fc404585ea070420c844a8087002c241859b0c9e15b411d843d0fde1064a0786b70f021c5a019c3b700650106005801f0206024c8388003266e292201ec00b05da164c00482eb12f2015a01bc2ed057e0bac00583d32546194a00fc00b0ec21cec01e82ed0b26007c15f839102c23fd200fc00b007a0bb401f83110082027c2818593006e0df400f81f90ec205f402182eb19961bf40da93730012) (q (ReplayFast.packedGroup 5 0x21c5a1807500350016001803b05620114041400180620044000800906a6015a000c011247645ac01180110006045c6ce8001000a0c3c1998277025e059a001c0110006001c018898d003226840378047001a006c4ce800b1bd2003c97980091522209c41d805500ad003e0018019134201bc4ca8013001e0022009c011000600644d08031001a006c4ce8de900d20594005806f20e21c04a7e899f0b6a24ac410861f0f961ff439580510db6154401b813e801f05940238a91105a1f8403e400d800600644d089331042003488789a6801b00440068009000600644d08933104e20ec0378032801b000c00c89a11266209c41d8825102a159c003898d047601cc4ca800d134e59043388070801b000c00c806f00c5000e00380190062003c00e80031186003400a8a6f002601940044015802200c40be800101e2073c187812f002a00241148f132a9e48ec0724015802200c400180f128c20c3c02b8627054a00f42b6806300822a0c8a68a3b0df6515c01c864d027e447c85d86b7009e29da009c8c300620082001c117002205f40188013000203c400a9279000651845498589003e005c68b88bd004301840114017822e011c01880090112042406280470062015c0d182b12afe09fc3388017004d007e0088047054a015cae3864d15f5004e01e8012803b045c008800f13ce24cc4128001000600544f285a52176345c09f801f001100564998825223a011c01e80490096053402b862700f601742a7806d035e0d2ca8c80390029003e00880310036047c01190bb001e279c4f289e3003a157c6e58e87104a20b400488150fc200d44ed82cf02ca00ac49587150041003e17280310036047c071817d001e38a4ac882990696005402b815f0c4a5344014802d118622ac0238eee805b0034013402981c6042c0769442804700e409f401d93da00fc4f1401b826a0002003c01b0032001c4d0807f1339001e01481bb0046001c00e8056800f004485d813f00fe001c410882d1f961f8453a805303f641c4016802f1651008e02b8011005206ec00e807f000e29b4410882d1f961f8453a805300b633f40a08008803b05940188dc914de01e433b804d064e087c11086270c4a038c004837f1759006e08b801100620064000813509d2000c00e801b0046002468b802900ae010c5418a770cea0162021c02902ca13a4023823300be55fc53e804319fa0464025823d027d0166313828b106a20fc7f787f50ed2153c03b40238102018c541401b802200c4000813500460024743923b0e0207c433d867d02da0d0439582010035008e02c8056803b00c40008135003206ec4d0887f008e) (ReplayFast.packedGroup 1 0xc80030002015c14b8004800700045418057004a1cec001804505620004541803100d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34706 : (runProg 6 (evenMask 217) (s34706,get4 s34706 0) p34706).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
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
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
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
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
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
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h23 h29 h30 h56 h64 h78 h80 h84 h87 h93 h108 h120 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u41 := (R (R (R (R Z6289 u16 16) u64 64) u80 80) u128 128)
  have u105 := (R (R (R (R Z6290 u16 16) u64 64) u80 80) u128 128)
  have u47 := (R (R (R (R Z6291 u16 16) u64 64) u80 80) u128 128)
  have u111 := (R (R (R (R Z6292 u16 16) u64 64) u80 80) u128 128)
  have good : Claims4 f s34706 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3683,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z960,(R (R (R Z5085 u14 14) u78 78) u84 84),Z960,Z960⟩,⟨Z1656,Z6967,Z1656,Z1656⟩,⟨(R u113 Z2555 113),(R (R Z7545 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z178,(R (R Z4052 u14 14) u78 78),Z178,Z178⟩,⟨Z1144,(R (R Z5185 u14 14) u78 78),Z1144,Z1144⟩,⟨Z1890,(R (R Z7173 u16 16) u80 80),Z1890,Z1890⟩,⟨(R (R Z2835 u87 87) u120 120),(R (R Z7686 u64 64) u128 128),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨Z353,(R Z4304 u84 84),Z353,Z353⟩,⟨Z1336,Z5593,Z1336,Z1336⟩,⟨(R u56 Z2061 56),(R (R (R (R Z7331 u16 16) u64 64) u80 80) u128 128),(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R u107 Z3031 107)⟩,⟨⟨(R u107 Z548 107),Z4859,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1451,Z6793,Z1451,Z1451⟩,⟨(R u109 Z2315 109),Z7428,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3758,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z999,(R (R Z5118 u14 14) u78 78),Z999,Z999⟩,⟨Z1756,Z7022,Z1756,Z1756⟩,⟨(R u56 Z2633 56),Z7570,(R u56 Z2633 56),(R u56 Z2633 56)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4130 u14 14) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u23 Z1173 23),Z5240,(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z1964,Z7207,Z1964,Z1964⟩,⟨(R (R u56 Z2862 56) u64 64),(R (R Z7758 u64 64) u128 128),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨Z383,Z4424,Z383,Z383⟩,⟨Z1371,Z5675,Z1371,Z1371⟩,⟨Z2090,(R (R Z7354 u16 16) u80 80),Z2090,Z2090⟩,(R Z3078 u64 64)⟩,⟨⟨Z594,(R (R Z4916 u14 14) u78 78),Z594,Z594⟩,⟨(R u29 Z1477 29),(R (R Z6828 u64 64) u128 128),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2358 109),Z7451,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3842,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1091 u87 87),(R (R Z5137 u14 14) u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u107 Z1815 107),(R (R Z7065 u16 16) u80 80),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2714 113),(R (R Z7611 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z277,(R (R Z4169 u14 14) u78 78),Z277,Z277⟩,⟨(R u56 Z1219 56),Z5306,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z1992,(R (R Z7292 u64 64) u128 128),Z1992,Z1992⟩,⟨Z2960,(R (R Z7826 u64 64) u128 128),Z2960,Z2960⟩⟩,⟨⟨(R u65 Z434 65),Z4604,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1408,Z5840,Z1408,Z1408⟩,⟨(R (R Z2203 u105 105) u108 108),(R (R (R (R Z7387 u16 16) u64 64) u80 80) u128 128),(R (R Z2203 u105 105) u108 108),(R (R Z2203 u105 105) u108 108)⟩,(R u109 Z3139 109)⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z4988,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R u29 Z1575 29),Z6879,(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u113 Z2506 113),Z7484,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3876,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u30 Z1112 30),(R (R Z5165 u14 14) u78 78),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z1862,Z7115,Z1862,Z1862⟩,⟨Z2778,(R (R Z7651 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨(R u23 Z310 23),Z4220,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R Z1305 u93 93),(R Z5381 u84 84),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R Z2044 u111 111),(R (R Z7310 u16 16) u80 80),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2988,(R (R Z7848 u64 64) u128 128),Z2988,Z2988⟩⟩,⟨⟨Z500,(R (R Z4758 u14 14) u78 78),Z500,Z500⟩,⟨Z1424,(R (R Z6766 u16 16) u80 80),Z1424,Z1424⟩,⟨(R u43 Z2244 43),Z7406,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3211⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5065 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1591,(R (R Z6927 u16 16) u80 80),Z1591,Z1591⟩,⟨Z2522,Z7509,Z2522,Z2522⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3707,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z985 u84 84) u87 87),(R (R Z5090 u14 14) u78 78),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R (R (R Z1675 u80 80) u94 94) u128 128),Z6976,(R (R (R Z1675 u80 80) u94 94) u128 128),(R (R (R Z1675 u80 80) u94 94) u128 128)⟩,⟨(R u49 Z2579 49),Z7552,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z188 u84 84),Z4072,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u23 Z1149 23),(R (R Z5192 u14 14) u78 78),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u109 Z1918 109),(R (R Z7178 u16 16) u80 80),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2839 u87 87),Z7695,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z359,Z4336,Z359,Z359⟩,⟨Z1343,Z5615,Z1343,Z1343⟩,⟨(R u56 Z2066 56),(R (R Z7337 u16 16) u80 80),(R u56 Z2066 56),(R u56 Z2066 56)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u107 Z557 107),Z4873,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1460 u84 84),Z6800,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2326 109),Z7432,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3762,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1003,(R (R Z5122 u14 14) u78 78),Z1003,Z1003⟩,⟨Z1771,Z7028,Z1771,Z1771⟩,⟨Z2648,Z7583,Z2648,Z2648⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4140 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u23 Z1204 23),Z5250,(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z1975,Z7234,Z1975,Z1975⟩,⟨(R (R u56 Z2866 56) u64 64),(R (R Z7767 u64 64) u128 128),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z391,Z4476,Z391,Z391⟩,⟨Z1385,Z5690,Z1385,Z1385⟩,⟨(R Z2099 u120 120),(R (R Z7360 u16 16) u80 80),(R Z2099 u120 120),(R Z2099 u120 120)⟩,Z3093⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z4921 u84 84),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u30 (R u29 Z1521 29) 30),Z6844,(R u30 (R u29 Z1521 29) 30),(R u30 (R u29 Z1521 29) 30)⟩,⟨(R Z2381 u78 78),(R (R Z7467 u64 64) u128 128),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3858,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u30 Z1097 30),(R (R Z5151 u14 14) u78 78),(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨(R u107 Z1828 107),(R (R Z7081 u64 64) u128 128),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2725 113),Z7620,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z289,(R (R Z4177 u14 14) u78 78),Z289,Z289⟩,⟨(R (R (R Z1249 u84 84) u87 87) u120 120),(R Z5340 u84 84),(R (R (R Z1249 u84 84) u87 87) u120 120),(R (R (R Z1249 u84 84) u87 87) u120 120)⟩,⟨Z1996,(R (R Z7296 u16 16) u80 80),Z1996,Z1996⟩,⟨Z2971,Z7833,Z2971,Z2971⟩⟩,⟨⟨(R u65 Z449 65),Z4656,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1412,Z6713,Z1412,Z1412⟩,⟨(R u43 Z2212 43),(R (R (R (R Z7391 u16 16) u64 64) u80 80) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3158⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z5018,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1579,Z6889,Z1579,Z1579⟩,⟨(R u113 Z2510 113),Z7489,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3882,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1122,(R (R Z5170 u14 14) u78 78),Z1122,Z1122⟩,⟨Z1867,Z7131,Z1867,Z1867⟩,⟨(R Z2782 u120 120),Z7669,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z328,(R Z4262 u84 84),Z328,Z328⟩,⟨(R u30 Z1312 30),(R Z5396 u84 84),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2049,(R (R Z7317 u16 16) u80 80),Z2049,Z2049⟩,⟨Z2993,(R (R Z7852 u64 64) u128 128),Z2993,Z2993⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4762 u14 14) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1428,(R (R Z6774 u16 16) u80 80),Z1428,Z1428⟩,⟨(R u43 Z2248 43),(R (R Z7410 u64 64) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R (R Z3236 u47 47) u64 64)⟩,⟨⟨Z905,(R (R Z5070 u14 14) u78 78),Z905,Z905⟩,⟨Z1608,Z6934,Z1608,Z1608⟩,⟨(R u49 Z2527 49),Z7514,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3713,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z991,(R (R Z5095 u14 14) u78 78),Z991,Z991⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6980,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2604 113),Z7557,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z192 u84 84),Z4100,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u23 Z1160 23),(R Z5200 u84 84),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u109 Z1931 109),(R (R (R (R Z7187 u16 16) u64 64) u80 80) u128 128),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u56 Z2846 56),(R (R Z7722 u64 64) u128 128),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z366,Z4344,Z366,Z366⟩,⟨Z1353,Z5629,Z1353,Z1353⟩,⟨Z2076,(R (R Z7341 u16 16) u80 80),Z2076,Z2076⟩,Z3047⟩,⟨⟨Z579,(R (R Z4906 u14 14) u78 78),Z579,Z579⟩,⟨(R Z1464 u84 84),Z6804,(R Z1464 u84 84),(R Z1464 u84 84)⟩,⟨(R u45 Z2330 45),Z7440,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3816,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1007,(R (R Z5128 u14 14) u78 78),Z1007,Z1007⟩,⟨Z1778,(R (R Z7033 u64 64) u128 128),Z1778,Z1778⟩,⟨(R (R Z2676 u84 84) u120 120),Z7589,(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩⟩,⟨⟨Z247,(R (R Z4152 u14 14) u78 78),Z247,Z247⟩,⟨(R u56 (R u23 Z1208 23) 56),Z5256,(R u56 (R u23 Z1208 23) 56),(R u56 (R u23 Z1208 23) 56)⟩,⟨Z1982,Z7255,Z1982,Z1982⟩,⟨(R u113 Z2934 113),Z7809,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z400 u80 80),Z4496,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1390,Z5753,Z1390,Z1390⟩,⟨Z2175,(R (R Z7375 u16 16) u80 80),Z2175,Z2175⟩,(R (R Z3103 u108 108) u128 128)⟩,⟨⟨Z618,(R Z4940 u84 84),Z618,Z618⟩,⟨(R u30 (R u29 Z1528 29) 30),(R (R Z6862 u64 64) u128 128),(R u30 (R u29 Z1528 29) 30),(R u30 (R u29 Z1528 29) 30)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z7475,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,Z3464⟩⟩,⟨⟨⟨Z88,Z3862,Z88,Z88⟩,⟨Z1102,(R (R Z5156 u14 14) u78 78),Z1102,Z1102⟩,⟨Z1847,Z7101,Z1847,Z1847⟩,⟨(R u56 Z2749 56),(R (R Z7629 u64 64) u128 128),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z296,(R (R Z4182 u14 14) u78 78),Z296,Z296⟩,⟨Z1254,(R Z5349 u84 84),Z1254,Z1254⟩,⟨(R Z2020 u47 47),(R (R Z7302 u16 16) u80 80),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z2976,Z7838,Z2976,Z2976⟩⟩,⟨⟨Z475,Z4732,Z475,Z475⟩,⟨Z1416,Z6727,Z1416,Z1416⟩,⟨(R u43 Z2223 43),(R (R (R (R Z7396 u16 16) u64 64) u80 80) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3189⟩,⟨⟨(R Z776 u111 111),Z5048,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u29 (R u23 Z1583 23) 29),(R (R Z6901 u16 16) u80 80),(R u29 (R u23 Z1583 23) 29),(R u29 (R u23 Z1583 23) 29)⟩,⟨(R u113 Z2514 113),Z7498,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3578⟩⟩,⟨⟨⟨Z159,Z3886,Z159,Z159⟩,⟨Z1128,(R (R Z5175 u14 14) u78 78),Z1128,Z1128⟩,⟨Z1876,Z7154,Z1876,Z1876⟩,⟨Z2787,Z7675,Z2787,Z2787⟩⟩,⟨⟨Z335,(R Z4276 u84 84),Z335,Z335⟩,⟨(R u30 Z1318 30),Z5440,(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2053,(R (R Z7322 u16 16) u80 80),Z2053,Z2053⟩,Z2997⟩,⟨⟨Z512,(R (R Z4767 u14 14) u78 78),Z512,Z512⟩,⟨Z1432,Z6779,Z1432,Z1432⟩,⟨(R u43 Z2252 43),Z7417,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3255⟩,⟨⟨Z927,(R (R (R Z5075 u14 14) u78 78) u84 84),Z927,Z927⟩,⟨(R Z1621 u93 93),(R (R Z6945 u64 64) u128 128),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u49 Z2531 49),(R (R Z7521 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3722,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z995,(R (R Z5100 u14 14) u78 78),Z995,Z995⟩,⟨Z1731,Z6993,Z1731,Z1731⟩,⟨(R u113 Z2614 113),Z7562,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z200 1),(R (R (R Z4125 u14 14) u78 78) u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u23 Z1167 23),(R Z5206 u84 84),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1955,Z7197,Z1955,Z1955⟩,⟨(R u56 Z2853 56),(R (R Z7732 u64 64) u128 128),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R Z378 u16 16),Z4364,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1358 u94 94),Z5644,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2082,(R (R Z7348 u16 16) u80 80),Z2082,Z2082⟩,(R Z3074 u64 64)⟩,⟨⟨Z589,(R (R Z4912 u14 14) u78 78),Z589,Z589⟩,⟨(R u30 (R u29 Z1471 29) 30),Z6819,(R u30 (R u29 Z1471 29) 30),(R u30 (R u29 Z1471 29) 30)⟩,⟨(R u45 Z2335 45),Z7447,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3828,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1042,(R (R Z5132 u14 14) u78 78),Z1042,Z1042⟩,⟨Z1782,(R (R Z7055 u16 16) u80 80),Z1782,Z1782⟩,⟨(R u49 Z2688 49),Z7605,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z271 u14 14),(R (R Z4160 u14 14) u78 78),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u56 Z1214 56),Z5295,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z1988,(R (R Z7286 u64 64) u128 128),Z1988,Z1988⟩,⟨Z2947,Z7819,Z2947,Z2947⟩⟩,⟨⟨(R Z404 u80 80),Z4584,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1397,Z5789,Z1397,Z1397⟩,⟨Z2199,(R (R Z7383 u16 16) u80 80),Z2199,Z2199⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R Z4950 u84 84),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u30 (R Z1545 u14 14) 30),Z6875,(R u30 (R Z1545 u14 14) 30),(R u30 (R Z1545 u14 14) 30)⟩,⟨(R (R (R Z2483 u80 80) u108 108) u111 111),Z7480,(R (R (R Z2483 u80 80) u108 108) u111 111),(R (R (R Z2483 u80 80) u108 108) u111 111)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3868,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u30 Z1106 30),(R (R Z5160 u14 14) u78 78),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z1858,Z7110,Z1858,Z1858⟩,⟨Z2768,Z7641,Z2768,Z2768⟩⟩,⟨⟨Z300,Z4196,Z300,Z300⟩,⟨Z1284,(R Z5360 u84 84),Z1284,Z1284⟩,⟨Z2032,(R (R (R (R Z7306 u16 16) u64 64) u80 80) u128 128),Z2032,Z2032⟩,⟨Z2984,Z7843,Z2984,Z2984⟩⟩,⟨⟨Z488,(R (R (R Z4752 u14 14) u78 78) u84 84),Z488,Z488⟩,⟨Z1420,Z6752,Z1420,Z1420⟩,⟨(R u107 Z2239 107),Z7400,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R (R Z3207 u94 94) u128 128)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5060 u14 14) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 (R u23 Z1587 23) 29),(R (R Z6920 u16 16) u80 80),(R u29 (R u23 Z1587 23) 29),(R u29 (R u23 Z1587 23) 29)⟩,⟨(R u113 Z2518 113),Z7504,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3614⟩⟩,⟨⟨⟨Z164,Z4004,Z164,Z164⟩,⟨Z1137,(R (R Z5180 u14 14) u78 78),Z1137,Z1137⟩,⟨(R Z1885 u108 108),(R (R Z7166 u64 64) u128 128),(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨(R u23 Z2807 23),(R (R Z7681 u64 64) u128 128),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R Z349 u87 87),(R Z4292 u84 84),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u30 Z1324 30),Z5478,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u56 Z2057 56),(R (R Z7327 u16 16) u80 80),(R u56 Z2057 56),(R u56 Z2057 56)⟩,(R u43 Z3005 43)⟩,⟨⟨(R u43 Z531 43),(R Z4786 u84 84),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1443,Z6788,Z1443,Z1443⟩,⟨(R u45 Z2309 45),Z7423,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R (R Z3262 u111 111) u128 128)⟩,⟨⟨(R Z933 u84 84),(R (R (R Z5080 u14 14) u78 78) u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u30 Z1626 30),Z6959,(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u113 Z2551 113),Z7528,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3684,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z982,(R (R (R Z5086 u14 14) u78 78) u84 84),Z982,Z982⟩,⟨(R (R Z1672 u80 80) u94 94),(R (R Z6970 u64 64) u128 128),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u113 Z2556 113),Z7547,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z180,Z4056,Z180,Z180⟩,⟨(R Z1145 u94 94),(R (R Z5186 u14 14) u78 78),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u45 Z1892 45),(R (R Z7175 u16 16) u80 80),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R (R Z2836 u87 87) u120 120),(R (R Z7687 u64 64) u128 128),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨Z354,(R Z4312 u84 84),Z354,Z354⟩,⟨Z1337,Z5595,Z1337,Z1337⟩,⟨(R u56 Z2063 56),(R (R Z7332 u16 16) u80 80),(R u56 Z2063 56),(R u56 Z2063 56)⟩,(R u107 Z3033 107)⟩,⟨⟨(R u107 Z551 107),Z4863,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1452,Z6794,Z1452,Z1452⟩,⟨(R u109 Z2316 109),Z7429,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3759,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1000,(R (R Z5119 u14 14) u78 78),Z1000,Z1000⟩,⟨Z1768,Z7024,Z1768,Z1768⟩,⟨(R u56 Z2645 56),Z7573,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4131 u14 14) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u23 Z1174 23),Z5242,(R u23 Z1174 23),(R u23 Z1174 23)⟩,⟨Z1965,Z7210,Z1965,Z1965⟩,⟨(R u56 Z2863 56),(R (R Z7762 u64 64) u128 128),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z385,Z4450,Z385,Z385⟩,⟨Z1381,Z5682,Z1381,Z1381⟩,⟨Z2093,(R (R Z7356 u16 16) u80 80),Z2093,Z2093⟩,Z3080⟩,⟨⟨Z599,(R (R Z4918 u14 14) u78 78),Z599,Z599⟩,⟨(R u29 Z1484 29),Z6834,(R u29 Z1484 29),(R u29 Z1484 29)⟩,⟨(R u109 Z2360 109),(R (R Z7452 u64 64) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3847,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1093 u93 93),(R (R Z5148 u14 14) u78 78),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u107 Z1818 107),(R (R (R (R Z7067 u16 16) u64 64) u80 80) u128 128),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2718 113),(R (R Z7617 u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z283,(R (R Z4170 u14 14) u78 78),Z283,Z283⟩,⟨(R u56 Z1220 56),Z5310,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z1993,(R (R Z7293 u16 16) u80 80),Z1993,Z1993⟩,⟨Z2962,Z7827,Z2962,Z2962⟩⟩,⟨⟨(R u65 Z437 65),Z4620,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1409,Z5846,Z1409,Z1409⟩,⟨(R (R Z2204 u105 105) u108 108),(R (R Z7388 u16 16) u80 80),(R (R Z2204 u105 105) u108 108),(R (R Z2204 u105 105) u108 108)⟩,(R u109 Z3143 109)⟩,⟨⟨(R (R Z749 u16 16) u47 47),Z4992,(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨(R u29 Z1576 29),(R (R Z6880 u64 64) u128 128),(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u113 Z2507 113),(R (R Z7485 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3878,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u30 Z1113 30),(R (R Z5166 u14 14) u78 78),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z1863,(R (R Z7117 u64 64) u128 128),Z1863,Z1863⟩,⟨Z2779,Z7662,Z2779,Z2779⟩⟩,⟨⟨(R u23 Z314 23),Z4234,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R Z1306 u93 93),(R Z5385 u84 84),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R Z2046 u111 111),(R (R Z7312 u16 16) u80 80),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2989,Z7849,Z2989,Z2989⟩⟩,⟨⟨Z501,(R (R Z4759 u14 14) u78 78),Z501,Z501⟩,⟨Z1425,(R (R Z6767 u16 16) u80 80),Z1425,Z1425⟩,⟨(R u43 Z2245 43),Z7407,(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨Z883,(R (R Z5066 u14 14) u78 78),Z883,Z883⟩,⟨(R u23 Z1592 23),(R (R Z6930 u16 16) u80 80),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u49 Z2524 49),Z7510,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3708,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z986 u84 84),(R (R Z5092 u14 14) u78 78),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R (R Z1676 u80 80) u128 128),Z6977,(R (R Z1676 u80 80) u128 128),(R (R Z1676 u80 80) u128 128)⟩,⟨(R u49 Z2591 49),Z7553,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z189,Z4076,Z189,Z189⟩,⟨(R u23 Z1151 23),(R Z5195 u84 84),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u109 Z1924 109),(R (R Z7180 u16 16) u80 80),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u56 Z2841 56),Z7707,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z360,Z4338,Z360,Z360⟩,⟨Z1347,Z5616,Z1347,Z1347⟩,⟨Z2067,(R (R Z7338 u16 16) u80 80),Z2067,Z2067⟩,(R u107 Z3042 107)⟩,⟨⟨(R u107 Z558 107),Z4876,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1461 u84 84),Z6801,(R Z1461 u84 84),(R Z1461 u84 84)⟩,⟨(R u109 Z2327 109),(R (R Z7433 u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3763,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1004,(R (R Z5124 u14 14) u78 78),Z1004,Z1004⟩,⟨Z1772,(R (R Z7030 u64 64) u128 128),Z1772,Z1772⟩,⟨Z2662,Z7584,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4142 u14 14) u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u56 (R u23 Z1205 23) 56),Z5251,(R u56 (R u23 Z1205 23) 56),(R u56 (R u23 Z1205 23) 56)⟩,⟨Z1979,(R (R Z7237 u64 64) u128 128),Z1979,Z1979⟩,⟨(R u49 Z2902 49),(R (R Z7768 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z392,Z4480,Z392,Z392⟩,⟨Z1386,Z5699,Z1386,Z1386⟩,⟨(R Z2100 u120 120),(R (R (R (R Z7361 u16 16) u64 64) u80 80) u128 128),(R Z2100 u120 120),(R Z2100 u120 120)⟩,(R (R Z3099 u108 108) u128 128)⟩,⟨⟨(R Z615 u108 108),Z4924,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u30 (R u29 Z1523 29) 30),Z6845,(R u30 (R u29 Z1523 29) 30),(R u30 (R u29 Z1523 29) 30)⟩,⟨Z2435,Z7469,Z2435,Z2435⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3859,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1098,(R (R Z5152 u14 14) u78 78),Z1098,Z1098⟩,⟨(R u107 Z1830 107),Z7091,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2726 113),(R (R Z7622 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z292,(R (R Z4178 u14 14) u78 78),Z292,Z292⟩,⟨(R (R (R Z1250 u84 84) u87 87) u120 120),(R Z5342 u84 84),(R (R (R Z1250 u84 84) u87 87) u120 120),(R (R (R Z1250 u84 84) u87 87) u120 120)⟩,⟨Z2012,(R (R Z7297 u16 16) u80 80),Z2012,Z2012⟩,⟨Z2972,Z7834,Z2972,Z2972⟩⟩,⟨⟨(R Z455 u105 105),Z4692,(R Z455 u105 105),(R Z455 u105 105)⟩,⟨Z1413,(R (R Z6715 u16 16) u80 80),Z1413,Z1413⟩,⟨(R u43 Z2213 43),(R (R Z7392 u16 16) u80 80),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u30 Z3176 30)⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z5026,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u23 Z1580 23),Z6891,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u113 Z2511 113),Z7490,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3572⟩⟩,⟨⟨⟨Z139,Z3883,Z139,Z139⟩,⟨Z1124,(R (R Z5171 u14 14) u78 78),Z1124,Z1124⟩,⟨Z1869,Z7134,Z1869,Z1869⟩,⟨(R Z2783 u120 120),(R (R Z7672 u64 64) u128 128),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z330,(R Z4264 u84 84),Z330,Z330⟩,⟨(R u30 Z1313 30),(R Z5407 u84 84),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2050,(R (R (R (R Z7319 u16 16) u64 64) u80 80) u128 128),Z2050,Z2050⟩,Z2994⟩,⟨⟨(R Z508 u78 78),(R (R Z4763 u14 14) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1429,(R (R Z6775 u16 16) u80 80),Z1429,Z1429⟩,⟨(R u43 Z2249 43),Z7411,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R Z3237 u47 47)⟩,⟨⟨Z906,(R (R Z5071 u14 14) u78 78),Z906,Z906⟩,⟨Z1617,Z6935,Z1617,Z1617⟩,⟨(R u49 Z2528 49),Z7517,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3716,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z992,(R (R Z5096 u14 14) u78 78),Z992,Z992⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z6981 u64 64) u128 128),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2605 113),Z7558,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z193 u84 84),Z4116,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u23 Z1161 23),(R Z5201 u84 84),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1939,Z7190,Z1939,Z1939⟩,⟨(R u56 Z2847 56),(R (R Z7726 u64 64) u128 128),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z369,Z4350,Z369,Z369⟩,⟨(R Z1354 u94 94),Z5632,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2077,(R (R (R (R Z7342 u16 16) u64 64) u80 80) u128 128),Z2077,Z2077⟩,Z3052⟩,⟨⟨(R Z586 u16 16),(R (R Z4908 u14 14) u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1465 u84 84),(R (R Z6805 u64 64) u128 128),(R Z1465 u84 84),(R Z1465 u84 84)⟩,⟨(R u45 Z2331 45),Z7441,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3392⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3823,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1008,(R (R Z5129 u14 14) u78 78),Z1008,Z1008⟩,⟨Z1779,(R (R Z7035 u64 64) u128 128),Z1779,Z1779⟩,⟨(R (R Z2677 u84 84) u120 120),Z7592,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z263,(R (R Z4154 u14 14) u78 78),Z263,Z263⟩,⟨(R u23 Z1209 23),Z5276,(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z1985,(R (R Z7271 u64 64) u128 128),Z1985,Z1985⟩,⟨(R u113 Z2937 113),Z7810,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z401 u80 80),Z4512,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1391,Z5756,Z1391,Z1391⟩,⟨(R Z2176 u41 41),(R (R (R (R Z7376 u16 16) u64 64) u80 80) u128 128),(R Z2176 u41 41),(R Z2176 u41 41)⟩,(R (R Z3104 u108 108) u128 128)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4942 u84 84),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u30 Z1532 30),Z6865,(R u30 Z1532 30),(R u30 Z1532 30)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z7476,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3863,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u30 Z1103 30),(R (R Z5157 u14 14) u78 78),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z1849,Z7102,Z1849,Z1849⟩,⟨(R u56 Z2750 56),(R (R Z7631 u64 64) u128 128),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4184 u14 14) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u29 Z1255 29),(R Z5353 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2021 u47 47),(R (R Z7303 u16 16) u80 80),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z2978,(R (R Z7839 u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨(R Z480 u14 14),(R (R Z4733 u14 14) u78 78),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1417,(R (R Z6730 u64 64) u128 128),Z1417,Z1417⟩,⟨(R u43 Z2224 43),(R (R (R (R Z7397 u16 16) u64 64) u80 80) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3201⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5050,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1584 29),Z6905,(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u113 Z2515 113),(R (R Z7500 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3579⟩⟩,⟨⟨⟨Z160,(R (R Z3978 u14 14) u78 78),Z160,Z160⟩,⟨Z1131,(R (R Z5176 u14 14) u78 78),Z1131,Z1131⟩,⟨Z1879,Z7160,Z1879,Z1879⟩,⟨(R u56 Z2795 56),(R (R Z7677 u64 64) u128 128),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z341,(R Z4280 u84 84),Z341,Z341⟩,⟨(R u30 Z1319 30),Z5442,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2054,(R (R Z7324 u16 16) u80 80),Z2054,Z2054⟩,Z2998⟩,⟨⟨(R u43 Z519 43),Z4772,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1433,Z6780,Z1433,Z1433⟩,⟨(R u45 Z2299 45),Z7418,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R (R Z3258 u111 111) u128 128)⟩,⟨⟨(R Z930 u84 84),(R (R (R Z5076 u14 14) u78 78) u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R (R Z1622 u87 87) u93 93),Z6953,(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u49 Z2532 49),Z7525,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3733,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z996,(R (R Z5101 u14 14) u78 78),Z996,Z996⟩,⟨Z1742,Z6995,Z1742,Z1742⟩,⟨(R u113 Z2616 113),(R (R Z7563 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z206 1),(R (R (R Z4126 u14 14) u78 78) u84 84),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u23 Z1168 23),(R Z5207 u84 84),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z1956,Z7200,Z1956,Z1956⟩,⟨(R u56 Z2856 56),(R (R Z7747 u64 64) u128 128),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R Z379 u16 16),Z4366,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1359 u94 94),Z5645,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2084,(R (R Z7350 u16 16) u80 80),Z2084,Z2084⟩,(R Z3075 u64 64)⟩,⟨⟨(R Z590 u16 16),(R (R Z4913 u14 14) u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u30 (R u29 Z1472 29) 30),Z6824,(R u30 (R u29 Z1472 29) 30),(R u30 (R u29 Z1472 29) 30)⟩,⟨(R u45 Z2337 45),Z7448,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3829,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u29 (R u23 Z1044 23) 29),(R (R Z5133 u14 14) u78 78),(R u29 (R u23 Z1044 23) 29),(R u29 (R u23 Z1044 23) 29)⟩,⟨Z1784,(R (R Z7056 u16 16) u80 80),Z1784,Z1784⟩,⟨(R u113 Z2708 113),Z7607,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z272 u14 14),(R (R Z4164 u14 14) u78 78),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1215,Z5296,Z1215,Z1215⟩,⟨Z1989,Z7287,Z1989,Z1989⟩,⟨Z2957,(R (R Z7822 u64 64) u128 128),Z2957,Z2957⟩⟩,⟨⟨(R Z405 u80 80),Z4588,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1398,Z5796,Z1398,Z1398⟩,⟨Z2200,(R (R Z7384 u16 16) u80 80),Z2200,Z2200⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z724,Z4981,Z724,Z724⟩,⟨Z1572,Z6876,Z1572,Z1572⟩,⟨(R (R (R (R Z2484 u80 80) u108 108) u111 111) u128 128),Z7481,(R (R (R (R Z2484 u80 80) u108 108) u111 111) u128 128),(R (R (R (R Z2484 u80 80) u108 108) u111 111) u128 128)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3873,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u30 Z1109 30),(R (R Z5162 u14 14) u78 78),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z1859,Z7112,Z1859,Z1859⟩,⟨Z2769,Z7646,Z2769,Z2769⟩⟩,⟨⟨(R u23 Z306 23),Z4206,(R u23 Z306 23),(R u23 Z306 23)⟩,⟨(R Z1301 u93 93),(R Z5361 u84 84),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨Z2035,(R (R Z7307 u16 16) u80 80),Z2035,Z2035⟩,⟨Z2985,Z7844,Z2985,Z2985⟩⟩,⟨⟨Z489,(R (R Z4753 u14 14) u78 78),Z489,Z489⟩,⟨Z1421,Z6759,Z1421,Z1421⟩,⟨(R u107 Z2240 107),Z7401,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R (R Z3208 u94 94) u128 128)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5061 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1588 29),(R (R Z6922 u16 16) u80 80),(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u113 Z2519 113),Z7506,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3616⟩⟩,⟨⟨⟨Z172,Z4012,Z172,Z172⟩,⟨Z1140,(R (R Z5181 u14 14) u78 78),Z1140,Z1140⟩,⟨(R Z1887 u108 108),Z7167,(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨Z2827,Z7682,Z2827,Z2827⟩⟩,⟨⟨(R Z350 u87 87),(R Z4294 u84 84),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u30 Z1325 30),Z5480,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2058,(R (R Z7328 u16 16) u80 80),Z2058,Z2058⟩,(R u43 Z3009 43)⟩,⟨⟨(R u107 Z542 107),(R Z4787 u84 84),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1445,Z6789,Z1445,Z1445⟩,⟨(R u45 Z2310 45),Z7424,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3263 u111 111)⟩,⟨⟨Z934,(R (R (R Z5081 u14 14) u78 78) u84 84),Z934,Z934⟩,⟨(R u30 Z1627 30),Z6960,(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u113 Z2552 113),(R (R Z7530 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3686,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z983 u84 84) u87 87),(R (R (R Z5087 u14 14) u78 78) u84 84),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨(R (R Z1673 u94 94) u128 128),Z6972,(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨(R u113 Z2557 113),Z7548,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z182,(R Z4060 u84 84),Z182,Z182⟩,⟨(R Z1146 u94 94),(R (R Z5190 u14 14) u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u45 Z1898 45),(R (R Z7176 u16 16) u80 80),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R (R Z2837 u87 87) u120 120),Z7692,(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨Z356,Z4320,Z356,Z356⟩,⟨Z1341,Z5611,Z1341,Z1341⟩,⟨Z2064,(R (R Z7333 u16 16) u80 80),Z2064,Z2064⟩,(R u107 Z3035 107)⟩,⟨⟨(R u107 Z554 107),Z4868,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1455,Z6795,Z1455,Z1455⟩,⟨(R u109 Z2317 109),Z7430,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3760,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1001,(R (R Z5120 u14 14) u78 78),Z1001,Z1001⟩,⟨Z1769,(R (R Z7026 u64 64) u128 128),Z1769,Z1769⟩,⟨(R u56 Z2646 56),Z7574,(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z4132 u14 14) u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1201,Z5244,Z1201,Z1201⟩,⟨Z1967,Z7219,Z1967,Z1967⟩,⟨(R (R u56 Z2864 56) u64 64),Z7764,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z386,Z4458,Z386,Z386⟩,⟨Z1382,Z5684,Z1382,Z1382⟩,⟨(R Z2096 u120 120),(R (R Z7357 u16 16) u80 80),(R Z2096 u120 120),(R Z2096 u120 120)⟩,Z3082⟩,⟨⟨Z605,(R (R Z4919 u14 14) u78 78),Z605,Z605⟩,⟨(R u29 Z1492 29),Z6835,(R u29 Z1492 29),(R u29 Z1492 29)⟩,⟨(R u109 Z2361 109),Z7463,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3848,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1094 u87 87) u93 93),(R (R Z5149 u14 14) u78 78),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R u107 Z1819 107),Z7070,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2719 113),Z7618,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z285,(R (R Z4171 u14 14) u78 78),Z285,Z285⟩,⟨(R u56 Z1221 56),Z5311,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1994,(R (R Z7294 u16 16) u80 80),Z1994,Z1994⟩,⟨Z2965,(R (R Z7829 u64 64) u128 128),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z440 65),Z4644,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1410,Z5854,Z1410,Z1410⟩,⟨(R (R Z2205 u105 105) u108 108),(R (R Z7389 u16 16) u80 80),(R (R Z2205 u105 105) u108 108),(R (R Z2205 u105 105) u108 108)⟩,(R u109 Z3145 109)⟩,⟨⟨(R Z750 u47 47),Z4997,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u23 Z1577 23),(R (R Z6882 u64 64) u128 128),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u113 Z2508 113),(R (R Z7487 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3880,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1114,(R (R Z5167 u14 14) u78 78),Z1114,Z1114⟩,⟨Z1864,Z7125,Z1864,Z1864⟩,⟨Z2780,Z7664,Z2780,Z2780⟩⟩,⟨⟨(R u23 Z317 23),Z4236,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨Z1307,(R Z5388 u84 84),Z1307,Z1307⟩,⟨(R Z2047 u111 111),(R (R Z7314 u16 16) u80 80),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2990,(R (R Z7850 u64 64) u128 128),Z2990,Z2990⟩⟩,⟨⟨Z505,(R (R Z4760 u14 14) u78 78),Z505,Z505⟩,⟨Z1426,(R (R Z6769 u16 16) u80 80),Z1426,Z1426⟩,⟨(R u43 Z2246 43),Z7408,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨Z894,(R (R Z5067 u14 14) u78 78),Z894,Z894⟩,⟨Z1604,(R (R (R (R Z6931 u16 16) u64 64) u80 80) u128 128),Z1604,Z1604⟩,⟨(R u49 Z2525 49),(R (R Z7511 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3710,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z988 u87 87),(R (R Z5093 u14 14) u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R (R (R Z1677 u80 80) u94 94) u128 128),Z6978,(R (R (R Z1677 u80 80) u94 94) u128 128),(R (R (R Z1677 u80 80) u94 94) u128 128)⟩,⟨(R u113 Z2602 113),Z7554,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z190 u84 84),Z4084,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u23 Z1158 23),(R Z5196 u84 84),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u109 Z1925 109),(R (R Z7183 u16 16) u80 80),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u56 Z2843 56),(R (R Z7711 u64 64) u128 128),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z363,Z4340,Z363,Z363⟩,⟨Z1348,Z5622,Z1348,Z1348⟩,⟨(R u56 Z2068 56),(R (R Z7339 u16 16) u80 80),(R u56 Z2068 56),(R u56 Z2068 56)⟩,(R u107 Z3044 107)⟩,⟨⟨Z559,(R (R Z4904 u14 14) u78 78),Z559,Z559⟩,⟨Z1462,Z6802,Z1462,Z1462⟩,⟨(R (R u109 (R Z2328 u105 105) 109) u111 111),Z7434,(R (R u109 (R Z2328 u105 105) 109) u111 111),(R (R u109 (R Z2328 u105 105) 109) u111 111)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3764,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1005,(R (R Z5125 u14 14) u78 78),Z1005,Z1005⟩,⟨Z1774,Z7031,Z1774,Z1774⟩,⟨Z2668,Z7585,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4144 u14 14) u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u23 Z1206 23),Z5253,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z1980,Z7246,Z1980,Z1980⟩,⟨(R u113 Z2924 113),Z7798,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z395,Z4484,Z395,Z395⟩,⟨Z1388,Z5701,Z1388,Z1388⟩,⟨(R Z2101 u120 120),(R (R Z7373 u16 16) u80 80),(R Z2101 u120 120),(R Z2101 u120 120)⟩,(R (R Z3101 u108 108) u128 128)⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4932,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u30 (R u29 Z1524 29) 30),(R (R Z6847 u64 64) u128 128),(R u30 (R u29 Z1524 29) 30),(R u30 (R u29 Z1524 29) 30)⟩,⟨(R (R Z2456 u47 47) u64 64),Z7470,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3860,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u30 Z1100 30),(R (R Z5154 u14 14) u78 78),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z1833,Z7092,Z1833,Z1833⟩,⟨Z2734,Z7624,Z2734,Z2734⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4179 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R Z1251 u87 87) u120 120),(R Z5343 u84 84),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨(R Z2017 u47 47),(R (R Z7299 u16 16) u80 80),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z2973,(R (R Z7836 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨Z459,Z4700,Z459,Z459⟩,⟨Z1414,Z6719,Z1414,Z1414⟩,⟨(R u43 Z2214 43),(R (R Z7393 u16 16) u80 80),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u30 Z3177 30)⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z5042,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u23 Z1581 23),Z6895,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u113 Z2512 113),Z7493,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3574⟩⟩,⟨⟨⟨Z141,Z3884,Z141,Z141⟩,⟨Z1125,(R (R Z5172 u14 14) u78 78),Z1125,Z1125⟩,⟨Z1873,(R (R Z7136 u64 64) u128 128),Z1873,Z1873⟩,⟨(R Z2784 u120 120),Z7673,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z331,(R Z4266 u84 84),Z331,Z331⟩,⟨(R u30 Z1314 30),(R Z5409 u84 84),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2051,(R (R Z7320 u16 16) u80 80),Z2051,Z2051⟩,Z2995⟩,⟨⟨(R Z510 u78 78),(R (R Z4765 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1430,(R (R Z6777 u16 16) u80 80),Z1430,Z1430⟩,⟨(R u43 Z2250 43),Z7412,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3250⟩,⟨⟨Z908,(R (R Z5072 u14 14) u78 78),Z908,Z908⟩,⟨(R (R Z1619 u87 87) u93 93),Z6941,(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u49 Z2529 49),Z7518,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3718,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z993,(R (R Z5097 u14 14) u78 78),Z993,Z993⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6988,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2612 113),Z7559,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z194,Z4120,Z194,Z194⟩,⟨(R u23 Z1164 23),(R Z5203 u84 84),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1943,Z7191,Z1943,Z1943⟩,⟨(R u56 Z2850 56),(R (R Z7729 u64 64) u128 128),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z372,Z4352,Z372,Z372⟩,⟨(R Z1355 u94 94),Z5638,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2079,(R (R Z7343 u16 16) u80 80),Z2079,Z2079⟩,Z3067⟩,⟨⟨(R Z587 u16 16),(R (R Z4909 u14 14) u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u30 (R u29 Z1467 29) 30),Z6813,(R u30 (R u29 Z1467 29) 30),(R u30 (R u29 Z1467 29) 30)⟩,⟨(R u45 Z2332 45),Z7442,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3394⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3826,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1009,(R (R Z5130 u14 14) u78 78),Z1009,Z1009⟩,⟨Z1780,Z7049,Z1780,Z1780⟩,⟨(R (R Z2679 u84 84) u120 120),Z7594,(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4156 u14 14) u78 78),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u56 (R u23 Z1210 23) 56),Z5289,(R u56 (R u23 Z1210 23) 56),(R u56 (R u23 Z1210 23) 56)⟩,⟨Z1986,Z7279,Z1986,Z1986⟩,⟨(R Z2942 u105 105),(R (R Z7816 u64 64) u128 128),(R Z2942 u105 105),(R Z2942 u105 105)⟩⟩,⟨⟨Z402,Z4568,Z402,Z402⟩,⟨Z1394,Z5774,Z1394,Z1394⟩,⟨(R Z2177 u41 41),(R (R Z7379 u16 16) u80 80),(R Z2177 u41 41),(R Z2177 u41 41)⟩,Z3105⟩,⟨⟨(R u109 Z657 109),(R Z4943 u84 84),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u30 Z1534 30),(R (R Z6873 u64 64) u128 128),(R u30 Z1534 30),(R u30 Z1534 30)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R Z7478 u64 64) u128 128),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3864,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u30 Z1104 30),(R (R Z5158 u14 14) u78 78),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z1853,Z7104,Z1853,Z1853⟩,⟨Z2754,(R (R Z7632 u64 64) u128 128),Z2754,Z2754⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4186 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u29 Z1267 29),(R Z5354 u84 84),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z2022 u47 47),(R (R Z7304 u16 16) u80 80),(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨Z2979,(R (R Z7841 u64 64) u128 128),Z2979,Z2979⟩⟩,⟨⟨(R Z481 u14 14),Z4748,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1418,(R (R Z6732 u16 16) u80 80),Z1418,Z1418⟩,⟨(R (R u43 (R Z2225 u41 41) 43) u47 47),Z7398,(R (R u43 (R Z2225 u41 41) 43) u47 47),(R (R u43 (R Z2225 u41 41) 43) u47 47)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5057 u14 14) u78 78) u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1585 29),Z6913,(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u113 Z2516 113),Z7501,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3591⟩⟩,⟨⟨⟨Z161,(R (R Z3980 u14 14) u78 78),Z161,Z161⟩,⟨Z1133,(R (R Z5177 u14 14) u78 78),Z1133,Z1133⟩,⟨Z1882,(R (R Z7162 u64 64) u128 128),Z1882,Z1882⟩,⟨(R u56 (R u23 Z2796 23) 56),Z7678,(R u56 (R u23 Z2796 23) 56),(R u56 (R u23 Z2796 23) 56)⟩⟩,⟨⟨Z344,(R Z4282 u84 84),Z344,Z344⟩,⟨(R u30 Z1320 30),Z5451,(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨(R u56 Z2055 56),(R (R Z7325 u16 16) u80 80),(R u56 Z2055 56),(R u56 Z2055 56)⟩,Z2999⟩,⟨⟨(R u43 Z522 43),Z4779,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1440,Z6781,Z1440,Z1440⟩,⟨(R u45 Z2300 45),Z7419,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R (R Z3260 u111 111) u128 128)⟩,⟨⟨(R Z931 u84 84),(R (R (R Z5078 u14 14) u78 78) u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R (R Z1624 u87 87) u93 93),Z6954,(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u113 Z2549 113),Z7526,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3735,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z997,(R (R Z5115 u14 14) u78 78),Z997,Z997⟩,⟨Z1754,Z7018,Z1754,Z1754⟩,⟨(R u113 Z2617 113),(R (R Z7565 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4128 u14 14) u78 78) u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u23 Z1170 23),Z5219,(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨Z1959,(R (R Z7201 u64 64) u128 128),Z1959,Z1959⟩,⟨(R u56 Z2859 56),Z7755,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z380,Z4368,Z380,Z380⟩,⟨Z1360,Z5666,Z1360,Z1360⟩,⟨Z2086,(R (R Z7351 u16 16) u80 80),Z2086,Z2086⟩,Z3076⟩,⟨⟨(R Z591 u16 16),(R (R Z4914 u14 14) u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u30 (R u29 Z1473 29) 30),Z6826,(R u30 (R u29 Z1473 29) 30),(R u30 (R u29 Z1473 29) 30)⟩,⟨(R u109 Z2356 109),Z7449,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3830,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1089 u87 87) u93 93),(R (R Z5135 u14 14) u78 78),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨(R u43 Z1789 43),(R (R Z7058 u16 16) u80 80),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2712 113),Z7609,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z273 u14 14),(R (R Z4166 u14 14) u78 78),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u56 Z1216 56),Z5304,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1990,Z7288,Z1990,Z1990⟩,⟨Z2958,Z7823,Z2958,Z2958⟩⟩,⟨⟨Z406,Z4592,Z406,Z406⟩,⟨Z1399,Z5802,Z1399,Z1399⟩,⟨Z2201,(R (R Z7385 u16 16) u80 80),Z2201,Z2201⟩,(R u109 Z3134 109)⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z4982,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u29 Z1573 29),(R (R Z6877 u64 64) u128 128),(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R (R (R (R Z2486 u80 80) u108 108) u111 111) u128 128),(R (R Z7482 u64 64) u128 128),(R (R (R (R Z2486 u80 80) u108 108) u111 111) u128 128),(R (R (R (R Z2486 u80 80) u108 108) u111 111) u128 128)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3874,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u30 Z1110 30),(R (R Z5163 u14 14) u78 78),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z1860,Z7113,Z1860,Z1860⟩,⟨Z2770,Z7647,Z2770,Z2770⟩⟩,⟨⟨(R u23 Z308 23),Z4208,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R Z1302 u93 93),(R Z5362 u84 84),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨Z2041,(R (R Z7308 u16 16) u80 80),Z2041,Z2041⟩,⟨Z2986,(R (R Z7845 u64 64) u128 128),Z2986,Z2986⟩⟩,⟨⟨Z495,(R (R Z4755 u14 14) u78 78),Z495,Z495⟩,⟨Z1422,(R (R Z6764 u16 16) u80 80),Z1422,Z1422⟩,⟨(R (R (R u107 (R Z2241 u105 105) 107) u108 108) u111 111),Z7403,(R (R (R u107 (R Z2241 u105 105) 107) u108 108) u111 111),(R (R (R u107 (R Z2241 u105 105) 107) u108 108) u111 111)⟩,(R Z3209 u94 94)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5063 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u23 Z1589 23),(R (R Z6924 u16 16) u80 80),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u113 Z2520 113),Z7507,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3617⟩⟩,⟨⟨⟨Z174,Z4032,Z174,Z174⟩,⟨(R Z1142 u94 94),(R (R Z5182 u14 14) u78 78),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R Z1888 u108 108),Z7168,(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨Z2830,Z7683,Z2830,Z2830⟩⟩,⟨⟨(R Z351 u87 87),(R Z4296 u84 84),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u30 Z1326 30),Z5502,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u56 Z2059 56),(R (R Z7329 u16 16) u80 80),(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R u43 Z3018 43)⟩,⟨⟨(R u107 Z545 107),(R Z4798 u84 84),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1446,Z6790,Z1446,Z1446⟩,⟨(R u45 Z2311 45),Z7426,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3317⟩,⟨⟨Z936,(R (R (R Z5082 u14 14) u78 78) u84 84),Z936,Z936⟩,⟨(R u30 Z1636 30),Z6963,(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u113 Z2553 113),Z7541,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3688,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z984 u84 84) u87 87),(R (R Z5089 u14 14) u78 78),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨(R (R (R Z1674 u80 80) u94 94) u128 128),Z6975,(R (R (R Z1674 u80 80) u94 94) u128 128),(R (R (R Z1674 u80 80) u94 94) u128 128)⟩,⟨(R u113 Z2558 113),(R (R Z7551 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z185,Z4064,Z185,Z185⟩,⟨(R Z1147 u94 94),(R (R Z5191 u14 14) u78 78),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u45 Z1905 45),(R (R Z7177 u16 16) u80 80),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R (R Z2838 u87 87) u120 120),Z7694,(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨Z357,Z4334,Z357,Z357⟩,⟨Z1342,Z5614,Z1342,Z1342⟩,⟨(R u56 Z2065 56),(R (R Z7335 u16 16) u80 80),(R u56 Z2065 56),(R u56 Z2065 56)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u107 Z556 107),Z4869,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1458,Z6798,Z1458,Z1458⟩,⟨(R u109 Z2325 109),Z7431,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3761,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1002,(R (R Z5121 u14 14) u78 78),Z1002,Z1002⟩,⟨Z1770,Z7027,Z1770,Z1770⟩,⟨(R u56 Z2647 56),(R (R Z7577 u64 64) u128 128),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4138 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u23 Z1202 23),Z5248,(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z1970,(R (R Z7226 u64 64) u128 128),Z1970,Z1970⟩,⟨(R (R u56 Z2865 56) u64 64),(R (R Z7765 u64 64) u128 128),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z389,Z4460,Z389,Z389⟩,⟨Z1383,Z5688,Z1383,Z1383⟩,⟨(R Z2098 u120 120),(R (R Z7359 u16 16) u80 80),(R Z2098 u120 120),(R Z2098 u120 120)⟩,Z3087⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z4920 u14 14) u78 78),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u30 (R u29 Z1520 29) 30),Z6840,(R u30 (R u29 Z1520 29) 30),(R u30 (R u29 Z1520 29) 30)⟩,⟨(R u109 Z2363 109),Z7464,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3854,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1095,(R (R Z5150 u14 14) u78 78),Z1095,Z1095⟩,⟨(R u107 Z1827 107),Z7078,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2720 113),Z7619,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z286,(R (R Z4172 u14 14) u78 78),Z286,Z286⟩,⟨Z1241,(R Z5324 u84 84),Z1241,Z1241⟩,⟨Z1995,(R (R Z7295 u16 16) u80 80),Z1995,Z1995⟩,⟨Z2968,(R (R Z7831 u64 64) u128 128),Z2968,Z2968⟩⟩,⟨⟨(R u65 Z446 65),Z4648,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1411,Z5860,Z1411,Z1411⟩,⟨(R Z2206 u105 105),(R (R Z7390 u16 16) u80 80),(R Z2206 u105 105),(R Z2206 u105 105)⟩,(R Z3153 u93 93)⟩,⟨⟨Z767,Z4999,Z767,Z767⟩,⟨Z1578,(R (R Z6885 u16 16) u80 80),Z1578,Z1578⟩,⟨(R u113 Z2509 113),(R (R Z7488 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3881,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u30 Z1115 30),(R (R Z5169 u14 14) u78 78),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z1866,(R (R Z7127 u64 64) u128 128),Z1866,Z1866⟩,⟨(R Z2781 u120 120),Z7668,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u23 Z320 23),Z4252,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u30 Z1308 30),(R Z5389 u84 84),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨(R Z2048 u111 111),(R (R Z7315 u16 16) u80 80),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2991,(R (R Z7851 u64 64) u128 128),Z2991,Z2991⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4761 u14 14) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1427,(R (R Z6773 u16 16) u80 80),Z1427,Z1427⟩,⟨(R u43 Z2247 43),Z7409,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨Z904,(R (R Z5068 u14 14) u78 78),Z904,Z904⟩,⟨Z1605,Z6933,Z1605,Z1605⟩,⟨(R u49 Z2526 49),Z7512,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3712,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z990,(R (R Z5094 u14 14) u78 78),Z990,Z990⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6979,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2603 113),(R (R Z7556 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z191 u84 84),Z4088,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u23 Z1159 23),(R Z5199 u84 84),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u109 Z1930 109),(R (R Z7186 u16 16) u80 80),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u56 Z2844 56),(R (R Z7717 u64 64) u128 128),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z365,Z4342,Z365,Z365⟩,⟨Z1349,Z5627,Z1349,Z1349⟩,⟨(R u56 Z2069 56),(R (R Z7340 u16 16) u80 80),(R u56 Z2069 56),(R u56 Z2069 56)⟩,(R u107 Z3045 107)⟩,⟨⟨Z565,(R (R (R Z4905 u14 14) u78 78) u84 84),Z565,Z565⟩,⟨(R Z1463 u84 84),Z6803,(R Z1463 u84 84),(R Z1463 u84 84)⟩,⟨Z2329,Z7436,Z2329,Z2329⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3773,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1006,(R (R Z5126 u14 14) u78 78),Z1006,Z1006⟩,⟨Z1775,Z7032,Z1775,Z1775⟩,⟨(R Z2675 u120 120),(R (R Z7587 u64 64) u128 128),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z244,(R (R Z4150 u14 14) u78 78),Z244,Z244⟩,⟨(R u23 Z1207 23),Z5255,(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z1981,(R (R Z7247 u64 64) u128 128),Z1981,Z1981⟩,⟨(R u113 Z2928 113),Z7805,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z398,Z4494,Z398,Z398⟩,⟨Z1389,Z5705,Z1389,Z1389⟩,⟨Z2155,(R (R Z7374 u16 16) u80 80),Z2155,Z2155⟩,(R Z3102 u108 108)⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R Z4939 u84 84),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u30 (R u29 Z1526 29) 30),Z6858,(R u30 (R u29 Z1526 29) 30),(R u30 (R u29 Z1526 29) 30)⟩,⟨(R (R Z2457 u16 16) u47 47),Z7474,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,Z3463⟩⟩,⟨⟨⟨Z87,Z3861,Z87,Z87⟩,⟨Z1101,(R (R Z5155 u14 14) u78 78),Z1101,Z1101⟩,⟨Z1837,(R (R Z7094 u64 64) u128 128),Z1837,Z1837⟩,⟨(R u56 Z2748 56),(R (R Z7626 u64 64) u128 128),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4180 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R (R Z1252 u84 84) u87 87) u120 120),(R Z5347 u84 84),(R (R (R Z1252 u84 84) u87 87) u120 120),(R (R (R Z1252 u84 84) u87 87) u120 120)⟩,⟨(R Z2018 u47 47),(R (R Z7301 u16 16) u80 80),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2975,Z7837,Z2975,Z2975⟩⟩,⟨⟨Z463,Z4708,Z463,Z463⟩,⟨Z1415,Z6726,Z1415,Z1415⟩,⟨(R u43 Z2222 43),(R (R (R (R Z7394 u16 16) u64 64) u80 80) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R Z3179 u64 64)⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z5044,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1582,Z6896,Z1582,Z1582⟩,⟨(R u113 Z2513 113),Z7496,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3575⟩⟩,⟨⟨⟨Z158,Z3885,Z158,Z158⟩,⟨Z1127,(R (R Z5173 u14 14) u78 78),Z1127,Z1127⟩,⟨Z1875,Z7149,Z1875,Z1875⟩,⟨(R Z2786 u120 120),Z7674,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z333,(R Z4268 u84 84),Z333,Z333⟩,⟨Z1317,Z5434,Z1317,Z1317⟩,⟨(R u56 Z2052 56),(R (R Z7321 u16 16) u80 80),(R u56 Z2052 56),(R u56 Z2052 56)⟩,Z2996⟩,⟨⟨(R Z511 u78 78),(R (R Z4766 u14 14) u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1431,(R (R (R (R Z6778 u16 16) u64 64) u80 80) u128 128),Z1431,Z1431⟩,⟨(R u43 Z2251 43),Z7415,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3252⟩,⟨⟨Z926,(R (R (R Z5073 u14 14) u78 78) u84 84),Z926,Z926⟩,⟨(R (R Z1620 u87 87) u93 93),Z6942,(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u49 Z2530 49),Z7519,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3719,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z994,(R (R Z5099 u14 14) u78 78),Z994,Z994⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6991 u64 64) u128 128),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2613 113),(R (R Z7560 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4124 u14 14) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u23 Z1165 23),(R Z5205 u84 84),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z1949,Z7192,Z1949,Z1949⟩,⟨(R u56 Z2852 56),(R (R Z7731 u64 64) u128 128),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z377 u16 16),Z4360,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1356 u94 94),Z5640,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2080,(R (R Z7345 u16 16) u80 80),Z2080,Z2080⟩,(R Z3073 u64 64)⟩,⟨⟨(R Z588 u16 16),(R (R Z4911 u14 14) u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u30 (R u29 Z1468 29) 30),Z6818,(R u30 (R u29 Z1468 29) 30),(R u30 (R u29 Z1468 29) 30)⟩,⟨(R u45 Z2334 45),(R (R Z7443 u64 64) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3827,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1014,(R (R Z5131 u14 14) u78 78),Z1014,Z1014⟩,⟨Z1781,(R (R Z7054 u16 16) u80 80),Z1781,Z1781⟩,⟨(R (R Z2680 u84 84) u120 120),(R (R Z7596 u64 64) u128 128),(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4158 u14 14) u78 78),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u56 (R u23 Z1211 23) 56),Z5290,(R u56 (R u23 Z1211 23) 56),(R u56 (R u23 Z1211 23) 56)⟩,⟨Z1987,Z7285,Z1987,Z1987⟩,⟨Z2946,(R (R Z7817 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R Z403 u80 80),Z4572,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1395,Z5777,Z1395,Z1395⟩,⟨(R Z2178 u41 41),(R (R (R (R Z7382 u16 16) u64 64) u80 80) u128 128),(R Z2178 u41 41),(R Z2178 u41 41)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u109 Z659 109),(R Z4949 u84 84),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u30 Z1537 30),Z6874,(R u30 Z1537 30),(R u30 Z1537 30)⟩,⟨(R (R (R Z2482 u108 108) u111 111) u128 128),Z7479,(R (R (R Z2482 u108 108) u111 111) u128 128),(R (R (R Z2482 u108 108) u111 111) u128 128)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3866,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1105,(R (R Z5159 u14 14) u78 78),Z1105,Z1105⟩,⟨Z1856,Z7108,Z1856,Z1856⟩,⟨Z2759,Z7638,Z2759,Z2759⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4188 u14 14) u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1278,(R Z5358 u84 84),Z1278,Z1278⟩,⟨Z2028,(R (R Z7305 u16 16) u80 80),Z2028,Z2028⟩,⟨Z2983,(R (R Z7842 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨(R Z484 u14 14),(R (R Z4751 u14 14) u78 78),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1419,Z6736,Z1419,Z1419⟩,⟨(R u107 Z2238 107),Z7399,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R (R Z3206 u94 94) u128 128)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5058 u14 14) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 (R u23 Z1586 23) 29),(R (R Z6917 u16 16) u80 80),(R u29 (R u23 Z1586 23) 29),(R u29 (R u23 Z1586 23) 29)⟩,⟨(R u113 Z2517 113),Z7502,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3601⟩⟩,⟨⟨⟨Z163,Z3984,Z163,Z163⟩,⟨Z1134,(R (R Z5178 u14 14) u78 78),Z1134,Z1134⟩,⟨(R Z1884 u108 108),Z7163,(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨(R u56 (R u23 Z2797 23) 56),Z7679,(R u56 (R u23 Z2797 23) 56),(R u56 (R u23 Z2797 23) 56)⟩⟩,⟨⟨(R Z347 u87 87),(R Z4286 u84 84),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1321,Z5474,Z1321,Z1321⟩,⟨Z2056,(R (R Z7326 u16 16) u80 80),Z2056,Z2056⟩,(R u43 Z3002 43)⟩,⟨⟨(R u43 Z525 43),Z4781,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1442,Z6785,Z1442,Z1442⟩,⟨(R u45 Z2301 45),(R (R Z7422 u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R (R Z3261 u111 111) u128 128)⟩,⟨⟨(R Z932 u84 84),(R (R (R Z5079 u14 14) u78 78) u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1625,Z6955,Z1625,Z1625⟩,⟨(R u113 Z2550 113),Z7527,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3756,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z998,(R (R Z5117 u14 14) u78 78),Z998,Z998⟩,⟨Z1755,(R (R Z7021 u64 64) u128 128),Z1755,Z1755⟩,⟨Z2628,(R (R Z7566 u64 64) u128 128),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4129 u14 14) u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u23 Z1172 23),Z5239,(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨Z1962,Z7203,Z1962,Z1962⟩,⟨(R (R u56 Z2861 56) u64 64),Z7756,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z382,Z4422,Z382,Z382⟩,⟨Z1362,Z5671,Z1362,Z1362⟩,⟨Z2088,(R (R (R (R Z7352 u16 16) u64 64) u80 80) u128 128),Z2088,Z2088⟩,(R Z3077 u64 64)⟩,⟨⟨Z593,(R (R Z4915 u14 14) u78 78),Z593,Z593⟩,⟨(R u30 (R u29 Z1475 29) 30),Z6827,(R u30 (R u29 Z1475 29) 30),(R u30 (R u29 Z1475 29) 30)⟩,⟨(R u109 Z2357 109),Z7450,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3831,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1090 u87 87) u93 93),(R (R Z5136 u14 14) u78 78),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1807,(R (R Z7064 u16 16) u80 80),Z1807,Z1807⟩,⟨(R u113 Z2713 113),Z7610,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z276,(R (R Z4168 u14 14) u78 78),Z276,Z276⟩,⟨(R u56 Z1217 56),Z5305,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1991,(R (R Z7289 u64 64) u128 128),Z1991,Z1991⟩,⟨Z2959,Z7825,Z2959,Z2959⟩⟩,⟨⟨(R u1 Z414 1),Z4600,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1407,Z5825,Z1407,Z1407⟩,⟨(R (R Z2202 u105 105) u108 108),(R (R Z7386 u16 16) u80 80),(R (R Z2202 u105 105) u108 108),(R (R Z2202 u105 105) u108 108)⟩,(R u109 Z3137 109)⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z4986,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u29 (R u23 Z1574 23) 29),Z6878,(R u29 (R u23 Z1574 23) 29),(R u29 (R u23 Z1574 23) 29)⟩,⟨(R u49 Z2505 49),Z7483,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3875,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1111,(R (R Z5164 u14 14) u78 78),Z1111,Z1111⟩,⟨Z1861,Z7114,Z1861,Z1861⟩,⟨Z2777,Z7650,Z2777,Z2777⟩⟩,⟨⟨Z309,Z4216,Z309,Z309⟩,⟨Z1304,(R Z5379 u84 84),Z1304,Z1304⟩,⟨(R Z2043 u111 111),(R (R Z7309 u16 16) u80 80),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2987,(R (R Z7847 u64 64) u128 128),Z2987,Z2987⟩⟩,⟨⟨Z499,(R (R Z4756 u14 14) u78 78),Z499,Z499⟩,⟨Z1423,(R (R Z6765 u16 16) u80 80),Z1423,Z1423⟩,⟨(R u43 Z2243 43),Z7405,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R (R Z3210 u94 94) u128 128)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5064 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u23 Z1590 23),(R (R Z6925 u16 16) u80 80),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u113 Z2521 113),Z7508,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3618⟩⟩,⟨⟨⟨Z176,(R (R Z4050 u14 14) u78 78),Z176,Z176⟩,⟨(R Z1143 u94 94),(R (R Z5184 u14 14) u78 78),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R Z1889 u108 108),(R (R Z7172 u64 64) u128 128),(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨(R Z2834 u120 120),(R (R Z7684 u64 64) u128 128),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R Z352 u87 87),(R Z4302 u84 84),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1335,Z5588,Z1335,Z1335⟩,⟨Z2060,(R (R Z7330 u16 16) u80 80),Z2060,Z2060⟩,(R u107 Z3028 107)⟩,⟨⟨(R u107 Z547 107),Z4835,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1449,(R (R Z6792 u64 64) u128 128),Z1449,Z1449⟩,⟨(R (R u45 (R Z2312 u41 41) 45) u47 47),Z7427,(R (R u45 (R Z2312 u41 41) 45) u47 47),(R (R u45 (R Z2312 u41 41) 45) u47 47)⟩,Z3319⟩,⟨⟨(R u23 Z941 23),(R (R (R Z5083 u14 14) u78 78) u84 84),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R (R Z1650 u16 16) u64 64),Z6966,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2554 113),Z7543,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3682⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34706 ok34706)
