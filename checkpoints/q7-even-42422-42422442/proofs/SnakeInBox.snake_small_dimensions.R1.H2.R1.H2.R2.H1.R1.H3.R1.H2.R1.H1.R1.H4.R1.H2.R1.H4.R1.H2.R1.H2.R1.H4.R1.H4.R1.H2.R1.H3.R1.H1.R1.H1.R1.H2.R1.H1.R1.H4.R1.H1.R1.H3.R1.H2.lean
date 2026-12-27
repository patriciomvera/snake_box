import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s33680 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473729) (lf 57349) (lf 57349)) (node (lf 417827) (lf 7822239221555506102288) (lf 417827) (lf 417827)) (node (lf 57729259970569) (lf 123158187999296) (lf 57729259970569) (lf 57729259970569)) (node (lf 15503777959) (lf 134149546344456) (lf 15503777959) (lf 15503777959))) (node (node (lf 9731907719) (lf 3375481) (lf 9731907719) (lf 9731907719)) (node (lf 8633913990596238000266) (lf 1144013269854748700) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 100949364644900102929432590) (lf 8265069186607118663734) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1941737) (lf 11007164452) (lf 1941737) (lf 1941737))) (node (node (lf 113809185431687) (lf 1008913530189774888) (lf 113809185431687) (lf 113809185431687)) (node (lf 16443154611) (lf 138549069316126) (lf 16443154611) (lf 16443154611)) (node (lf 1777753) (lf 1062972116733624328) (lf 1777753) (lf 1777753)) (node (lf 16980599019) (lf 129753513033766) (lf 16980599019) (lf 16980599019))) (node (node (lf 12282159251) (lf 918841539252813888) (lf 12282159251) (lf 12282159251)) (node (lf 11732696719070832541726) (lf 9298023796645367906344) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 12986944728738600517712) (lf 1826864) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3375377))) (node (node (node (lf 1597579) (lf 3408207) (lf 1597579) (lf 1597579)) (node (lf 99517413499013) (lf 10603446300) (lf 99517413499013) (lf 99517413499013)) (node (lf 8560262138234951729288) (lf 138552693194836) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7315742795) (lf 7231862344203410636812) (lf 7315742795) (lf 7315742795))) (node (node (lf 1006739467) (lf 3383707) (lf 1006739467) (lf 1006739467)) (node (lf 130303739076749) (lf 1144016568389681180) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750395977) (lf 9298113878533520130106) (lf 53331750395977) (lf 53331750395977)) (node (lf 8389566517) (lf 11946688562) (lf 8389566517) (lf 8389566517))) (node (node (lf 44533509398543) (lf 12482797626) (lf 44533509398543) (lf 44533509398543)) (node (lf 12282388647) (lf 7379562407478526738462) (lf 12282388647) (lf 12282388647)) (node (lf 1007699) (lf 122605076611086) (lf 1007699) (lf 1007699)) (node (lf 16980599021) (lf 15838576688) (lf 16980599021) (lf 16980599021))) (node (node (lf 972865490509791368) (lf 1008922877850550356) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 175926223028272) (lf 102266124582956) (lf 175926223028272) (lf 175926223028272)) (node (lf 1925349) (lf 16376291444) (lf 1925349) (lf 1925349)) (lf 3408159))) (node (node (node (lf 10000343173) (lf 3391835) (lf 10000343173) (lf 10000343173)) (node (lf 1384489) (lf 918826688060915740) (lf 1384489) (lf 1384489)) (node (lf 59928551710789) (lf 7379562419573154644020) (lf 59928551710789) (lf 59928551710789)) (node (lf 13429720636300764741676) (lf 1044912086343876620) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 42333143965709) (lf 1008913528579162128) (lf 42333143965709) (lf 42333143965709)) (node (lf 1466419) (lf 1135020364117164060) (lf 1466419) (lf 1466419)) (node (lf 134705007206597) (lf 8265069192104676802624) (lf 134705007206597) (lf 134705007206597)) (node (lf 9298262528114529304756) (lf 1099005863165591656) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 87970662170760) (lf 15033172035) (lf 87970662170760) (lf 87970662170760)) (node (lf 1581237) (lf 112161460944936) (lf 1581237) (lf 1581237)) (node (lf 2056395) (lf 1310815) (lf 2056395) (lf 2056395)) (node (lf 17114718399) (lf 15570108496) (lf 17114718399) (lf 17114718399))) (node (node (lf 1279072873654468620) (lf 864770297587531792) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 46734412128261) (lf 9371900847131911159852) (lf 46734412128261) (lf 46734412128261)) (node (lf 7852597349) (lf 8559919828922833928200) (lf 7852597349) (lf 7852597349)) (lf 3244331))) (node (node (node (lf 10134560903) (lf 3211625) (lf 10134560903) (lf 10134560903)) (node (lf 128104447402121) (lf 13422362652) (lf 128104447402121) (lf 128104447402121)) (node (lf 130305886871693) (lf 7379535399074901999670) (lf 130305886871693) (lf 130305886871693)) (node (lf 69826438324303) (lf 129751902421006) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 918813498284261508) (lf 112163272884252) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 6863008549520194945170) (lf 9297915704756752678942) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 103367511432038938879508502) (lf 9298113889528636407886) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1693418338862825560) (lf 127554355527716) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 12147925139) (lf 1008906378532012067) (lf 12147925139) (lf 12147925139)) (node (lf 1126004372998078634) (lf 7822239234749645635624) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15101305037) (lf 1004410480049553444) (lf 15101305037) (lf 15101305037)) (lf 3285391)) (node (node (lf 8191210140627843104918) (lf 6862963493724590800912) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1630279) (lf 113261912113206) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 6567788562548890320904) (lf 16443547845) (lf 16443547845)) (lf 3359031)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1466531) (lf 8264979093723850162192) (lf 1466531) (lf 1466531)) (node (lf 99135754527523827993837576) (lf 123158724870216) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7047274537) (lf 720654015100207116) (lf 7047274537) (lf 7047274537))) (node (node (lf 110512261111943) (lf 3473785) (lf 110512261111943) (lf 110512261111943)) (node (lf 26941055131661) (lf 918834384642424860) (lf 26941055131661) (lf 26941055131661)) (node (lf 131405532717199) (lf 9298167919530025418806) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846332147) (lf 91270202916902) (lf 16846332147) (lf 16846332147))) (node (node (lf 711647915559436422) (lf 11544059948) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12148056213) (lf 7822230222052832739358) (lf 12148056213) (lf 12148056213)) (node (lf 6510288969) (lf 9395920908) (lf 6510288969) (lf 6510288969)) (node (lf 17114816699) (lf 11408900138) (lf 17114816699) (lf 17114816699))) (node (node (lf 1237141) (lf 1008911880586788928) (lf 1237141) (lf 1237141)) (node (lf 140200686117023) (lf 9298059825442386935848) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101304993) (lf 1004407182454145074) (lf 15101304993) (lf 15101304993)) (lf 3178773))) (node (node (node (lf 1089541) (lf 3211601) (lf 1089541) (lf 1089541)) (node (lf 8412490009117514285188) (lf 864777994168942620) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5302231115) (lf 139654889193596) (lf 5302231115) (lf 5302231115)) (node (lf 16846266603) (lf 93467883945996) (lf 16846266603) (lf 16846266603))) (node (node (lf 10403029131) (lf 3506559) (lf 10403029131) (lf 10403029131)) (node (lf 129753983303820) (lf 954868679756480540) (lf 129753983303820) (lf 129753983303820)) (node (lf 12396576851988690042896) (lf 7527172407557188288576) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 112434676543674628493180980) (lf 1310800) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 44533509398537) (lf 12885450816) (lf 44533509398537) (lf 44533509398537)) (node (lf 16577454263) (lf 9298023791147809767454) (lf 16577454263) (lf 16577454263)) (node (lf 104576584825608356753915930) (lf 1004396185324437524) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1139548161054703836) (lf 1044942872669356080) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 2080595987) (lf 1144030866671910996) (lf 2080595987) (lf 2080595987)) (node (lf 21475369008) (lf 116559775957036) (lf 21475369008) (lf 21475369008)) (node (lf 1925351) (lf 1099000917376532542) (lf 1925351) (lf 1925351)) (lf 3195173))) (node (node (node (lf 11074117765) (lf 3375457) (lf 11074117765) (lf 11074117765)) (node (lf 26940786663433) (lf 1144006672784883740) (lf 26940786663433) (lf 26940786663433)) (node (lf 59929625501773) (lf 8265006135112823734324) (lf 59929625501773) (lf 59929625501773)) (node (lf 139104127639725) (lf 1098966279539032078) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 81000833945388945089052676) (lf 107213658325020) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 92487031301390908245950482) (lf 1135030259721961500) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8117540287063797563540) (lf 9298113881832055013440) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1040503) (lf 747687703466000420) (lf 1040503) (lf 1040503))) (node (node (lf 12013707411) (lf 17046986878) (lf 12013707411) (lf 12013707411)) (node (lf 1531963) (lf 138549740404776) (lf 1531963) (lf 1531963)) (node (lf 1810525) (lf 10738098256) (lf 1810525) (lf 1810525)) (node (lf 2089185) (lf 129757942218856) (lf 2089185) (lf 2089185))) (node (node (lf 34636696838159) (lf 1143993478645252112) (lf 34636696838159) (lf 34636696838159)) (node (lf 117111747322053) (lf 105565196386356) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693637) (lf 738678308946083848) (lf 7315693637) (lf 7315693637)) (lf 3178801))) (node (node (node (lf 11208351879) (lf 3178861) (lf 11208351879) (lf 11208351879)) (node (lf 15637749897) (lf 15033171996) (lf 15637749897) (lf 15637749897)) (node (lf 130306960629901) (lf 9371783759039157452854) (lf 130306960629901) (lf 130306960629901)) (node (lf 1648378493627318350) (lf 1098956382189256718) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 918828891648401540) (lf 138551552344092) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8929061901273685835922) (lf 7822194193255813709854) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 2023641) (lf 9372081019704308629600) (lf 2023641) (lf 2023641)) (node (lf 206716105719896) (lf 882795692287361060) (lf 206716105719896) (lf 206716105719896))) (node (node (lf 14295670933) (lf 1135014320695902262) (lf 14295670933) (lf 14295670933)) (node (lf 9224227823600260169882) (lf 7084387486198430908456) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16980353229) (lf 1099000915631702052) (lf 16980353229) (lf 16980353229)) (lf 3178761)) (node (node (lf 10805829777) (lf 102264245534736) (lf 10805829777) (lf 10805829777)) (node (lf 15503794375) (lf 139650191573046) (lf 15503794375) (lf 15503794375)) (node (lf 1892455) (lf 9127198728) (lf 1892455) (lf 1892455)) (lf 3522871)))) (node (node (node (node (lf 1335429) (lf 3342661) (lf 1335429) (lf 1335429)) (node (lf 88255274414894044227608610) (lf 7822284257551779889168) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 110514274869385) (lf 116561923440716) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257865) (lf 738678309214519308) (lf 15638257865) (lf 15638257865))) (node (node (lf 11342520453) (lf 3219847) (lf 11342520453) (lf 11342520453)) (node (lf 59926403964941) (lf 1135007169977434140) (lf 59926403964941) (lf 59926403964941)) (node (lf 1071978770998050958) (lf 7527136375461634375738) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16846315699) (lf 1044926383753330726) (lf 16846315699) (lf 16846315699))) (node (node (lf 927828394321764486) (lf 12080930868) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1098977826827436180) (lf 7084369466302363254814) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14564368585) (lf 1004407179904008204) (lf 14564368585) (lf 14564368585)) (node (lf 2072701) (lf 127554758180906) (lf 2072701) (lf 2072701))) (node (node (lf 10805747849) (lf 1144019869408149568) (lf 10805747849) (lf 10805747849)) (node (lf 140200551833759) (lf 9371873823335123632168) (lf 140200551833759) (lf 140200551833759)) (node (lf 876645) (lf 14966882372) (lf 876645) (lf 876645)) (lf 3326229))) (node (node (node (lf 4630585349) (lf 3424597) (lf 4630585349) (lf 4630585349)) (node (lf 10847144912192706764834) (lf 1134993975837704220) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 15772262603) (lf 8264961099116549947444) (lf 15772262603) (lf 15772262603)) (node (lf 16040943819) (lf 107761535320076) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624270987) (lf 878288798419763216) (lf 13624270987) (lf 13624270987)) (node (lf 35737416605713) (lf 927851479636181020) (lf 35737416605713) (lf 35737416605713)) (node (lf 1990867) (lf 9298059838636526469184) (lf 1990867) (lf 1990867)) (node (lf 139104664461525) (lf 16375873652) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 79724190736521) (lf 13423370312) (lf 79724190736521) (lf 79724190736521)) (node (lf 135802505322663) (lf 9371900839435329765406) (lf 135802505322663) (lf 135802505322663)) (node (lf 2056413) (lf 1062972117538930708) (lf 2056413) (lf 2056413)) (node (lf 14093884496544365527102) (lf 134152364916786) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10671579275) (lf 1144037461594194016) (lf 10671579275) (lf 10671579275)) (node (lf 1597507) (lf 9371756731943835041836) (lf 1597507) (lf 1597507)) (node (lf 1990891) (lf 1099005866588143720) (lf 1990891) (lf 1990891)) (lf 3162407))) (node (node (node (lf 13221798021) (lf 3490145) (lf 13221798021) (lf 13221798021)) (node (lf 57727649128485) (lf 918828887084204060) (lf 57727649128485) (lf 57727649128485)) (node (lf 100344827939109294114947140) (lf 8265060178308352278580) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16980484301) (lf 93468018163726) (lf 16980484301) (lf 16980484301))) (node (node (lf 95117487743115) (lf 107214463729692) (lf 95117487743115) (lf 95117487743115)) (node (lf 100617462112403) (lf 6641584558137745408030) (lf 100617462112403) (lf 100617462112403)) (node (lf 729159) (lf 9372081002112122585152) (lf 729159) (lf 729159)) (node (lf 17114783987) (lf 11006246948) (lf 17114783987) (lf 17114783987))) (node (node (lf 1220629) (lf 1008905279020367907) (lf 1220629) (lf 1220629)) (node (lf 11585104749883086422042) (lf 7084360464600666636328) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6510321693) (lf 130856850292846) (lf 6510321693) (lf 6510321693)) (lf 2072769)) (node (node (lf 10551960982613777367054) (lf 92368640737296) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 117111478853765) (lf 116560312827956) (lf 117111478853765) (lf 117111478853765)) (node (lf 6778560549) (lf 855771899257929736) (lf 6778560549) (lf 6778560549)) (lf 3162419))) (node (node (node (lf 7305658333200028598407) (lf 3342701) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10994736873683535806474) (lf 837768490630152220) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1062970472097464460) (lf 7822284278442500816950) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040943823) (lf 9932505108) (lf 16040943823) (lf 16040943823))) (node (node (lf 43432789794827) (lf 918841536971112478) (lf 43432789794827) (lf 43432789794827)) (node (lf 64324987412501) (lf 100066161770526) (lf 64324987412501) (lf 64324987412501)) (node (lf 1728663) (lf 1004392885984198664) (lf 1728663) (lf 1728663)) (node (lf 8389615731) (lf 11140464678) (lf 8389615731) (lf 8389615731))) (node (node (lf 2080563207) (lf 954870335869190202) (lf 2080563207) (lf 2080563207)) (node (lf 69823350956091) (lf 8264979106917989695528) (lf 69823350956091) (lf 69823350956091)) (node (lf 778319) (lf 1004407181648838694) (lf 778319) (lf 778319)) (lf 3326217)) (node (node (lf 123705863954577) (lf 123154966773776) (lf 123705863954577) (lf 123705863954577)) (node (lf 15503777927) (lf 116560715481146) (lf 15503777927) (lf 15503777927)) (node (lf 16040927463) (lf 97865662087176) (lf 16040927463) (lf 16040927463)) (lf 3506491)))) (node (node (node (node (lf 1335431) (lf 3457353) (lf 1335431) (lf 1335431)) (node (lf 99517413531813) (lf 9298167898639304491024) (lf 99517413531813) (lf 99517413531813)) (node (lf 128106595131529) (lf 116562057658446) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638012073) (lf 87970326118412) (lf 15638012073) (lf 15638012073))) (node (node (lf 110512261177481) (lf 3441021) (lf 110512261177481) (lf 110512261177481)) (node (lf 59926403915789) (lf 918836583665713180) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535523155985) (lf 8265042167208377647162) (lf 44535523155985) (lf 44535523155985)) (node (lf 7852679253) (lf 1310768) (lf 7852679253) (lf 7852679253))) (node (node (lf 26939175854093) (lf 12214362166) (lf 26939175854093) (lf 26939175854093)) (node (lf 11437512784544503578646) (lf 7084387480700872769566) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1777865) (lf 14161133582) (lf 1777865) (lf 1777865)) (node (lf 1711436586065756252) (lf 12751192112) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 1319049) (lf 1135019269370642508) (lf 1319049) (lf 1319049)) (node (lf 1144019871287689374) (lf 9298167911833444024360) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 843843) (lf 15571083368) (lf 843843) (lf 843843)) (lf 3473693))) (node (node (node (lf 2483200005) (lf 3359063) (lf 2483200005) (lf 2483200005)) (node (lf 1035927981128999074) (lf 819747494782369820) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 15772246155) (lf 7527109350565335220276) (lf 15772246155) (lf 15772246155)) (node (lf 9224444023324234301610) (lf 130851279847436) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1155085) (lf 878301992559493136) (lf 1155085) (lf 1155085)) (node (lf 1369121227708629008) (lf 1008918473160097820) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 102762974726248130400632900) (lf 8265060184905422045248) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1135041812513980628) (lf 107762877595716) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 720655664502898824) (lf 13826023502) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1499317) (lf 98967321215016) (lf 1499317) (lf 1499317)) (node (lf 1826971) (lf 14161281072) (lf 1826971) (lf 1826971)) (node (lf 17114816751) (lf 13153992772) (lf 17114816751) (lf 17114816751))) (node (node (lf 837756402512576650) (lf 756683904920027152) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1663171) (lf 8264979109117012951084) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 6124949611188743929864) (lf 1990819) (lf 1990819)) (lf 3309863))) (node (node (node (lf 2617319431) (lf 3195235) (lf 2617319431) (lf 2617319431)) (node (lf 92919941079177) (lf 12080021532) (lf 92919941079177) (lf 92919941079177)) (node (lf 100344827939107644646129676) (lf 9298167918430513791028) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 130307497500845) (lf 104463134605326) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 112709673787525) (lf 105564055535644) (lf 112709673787525) (lf 112709673787525)) (node (lf 133602810945683) (lf 7527028273677414498334) (lf 133602810945683) (lf 133602810945683)) (node (lf 679959) (lf 9371954905720602493000) (lf 679959) (lf 679959)) (node (lf 16577781943) (lf 97867541135396) (lf 16577781943) (lf 16577781943))) (node (node (lf 46732801187861) (lf 1144021519816441908) (lf 46732801187861) (lf 46732801187861)) (node (lf 138001528610987) (lf 6863008542915004121128) (lf 138001528610987) (lf 138001528610987)) (node (lf 8389369933) (lf 122606552743972) (lf 8389369933) (lf 8389369933)) (lf 3187075)) (node (node (lf 105014166282395) (lf 8264898028930557345808) (lf 105014166282395) (lf 105014166282395)) (node (lf 7822338331541218279556) (lf 102266795671606) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241445) (lf 90169080578056) (lf 15638241445) (lf 15638241445)) (lf 3309875))) (node (node (node (lf 9740205138888510980100) (lf 3342703) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 129205167038635) (lf 927840484519739420) (lf 129205167038635) (lf 129205167038635)) (node (lf 61028331806735) (lf 7822320307239519846454) (lf 61028331806735) (lf 61028331806735)) (node (lf 1144045712696983758) (lf 129752305074196) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 9961593097067841052678) (lf 11274838056) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 11363716796102272647188) (lf 112160789856286) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 2023623) (lf 14966390792) (lf 2023623) (lf 2023623)) (node (lf 8523833451) (lf 104464745218086) (lf 8523833451) (lf 8523833451))) (node (node (lf 1302679) (lf 1144021520219095098) (lf 1302679) (lf 1302679)) (node (lf 34638576148511) (lf 7527136365566029725736) (lf 34638576148511) (lf 34638576148511)) (node (lf 1827023) (lf 14966669354) (lf 1827023) (lf 1827023)) (lf 3326221)) (node (node (lf 1008911880453079184) (lf 8264952072126085890064) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 57729259987013) (lf 109964048269376) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577847527) (lf 9127460872) (lf 16577847527) (lf 16577847527)) (lf 3350935))))) (node (node (node (node (node (lf 90117) (lf 3506497) (lf 90117) (lf 90117)) (node (lf 1351843) (lf 8264961079325340647440) (lf 1351843) (lf 1351843)) (node (lf 57729796874249) (lf 138551351017536) (lf 57729796874249) (lf 57729796874249)) (node (lf 9076870068535266164902) (lf 882780299124572168) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 92918464454791) (lf 3408249) (lf 92918464454791) (lf 92918464454791)) (node (lf 1053944578863022218) (lf 837769590141796380) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 100949364644899552838074382) (lf 8265096208204882935862) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15973843176) (lf 855774099891798052) (lf 15973843176) (lf 15973843176))) (node (node (lf 113810124972175) (lf 1134999476013858856) (lf 113810124972175) (lf 113810124972175)) (node (lf 99517816152213) (lf 139648580960286) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510288981) (lf 1004380791624548364) (lf 6510288981) (lf 6510288981)) (node (lf 16980598971) (lf 130853024677926) (lf 16980598971) (lf 16980598971))) (node (node (lf 10671546503) (lf 927847087293972544) (lf 10671546503) (lf 10671546503)) (node (lf 106115691405495) (lf 9371810772940340330536) (lf 106115691405495) (lf 106115691405495)) (node (lf 1585320401457348696) (lf 122608297689136) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3457297))) (node (node (node (lf 1335443) (lf 3440975) (lf 1335443) (lf 1335443)) (node (lf 125906229502117) (lf 810734797835190300) (lf 125906229502117) (lf 125906229502117)) (node (lf 1044953874296258696) (lf 139652204838996) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7315742763) (lf 747674507178983436) (lf 7315742763) (lf 7315742763))) (node (node (lf 2885787659) (lf 3408255) (lf 2885787659) (lf 2885787659)) (node (lf 95119165653132) (lf 900825483422728220) (lf 95119165653132) (lf 95119165653132)) (node (lf 44535388905489) (lf 9298167921729048674362) (lf 44535388905489) (lf 44535388905489)) (node (lf 7852564533) (lf 855781796473192498) (lf 7852564533) (lf 7852564533))) (node (node (lf 26939175837705) (lf 13087752250) (lf 26939175837705) (lf 26939175837705)) (node (lf 12282388631) (lf 7527136360068471586846) (lf 12282388631) (lf 12282388631)) (node (lf 1007691) (lf 1062972117136277518) (lf 1007691) (lf 1007691)) (node (lf 16980549869) (lf 15972810800) (lf 16980549869) (lf 16980549869))) (node (node (lf 1269787) (lf 1135023662652096547) (lf 1269787) (lf 1269787)) (node (lf 21475369022) (lf 105564659515436) (lf 21475369022) (lf 21475369022)) (node (lf 1990885) (lf 16376389748) (lf 1990885) (lf 1990885)) (lf 3490079))) (node (node (node (lf 11074084997) (lf 3490139) (lf 11074084997) (lf 11074084997)) (node (lf 26940786663461) (lf 927833887449874460) (lf 26940786663461) (lf 26940786663461)) (node (lf 59928551710733) (lf 7527136372163099492404) (lf 59928551710733) (lf 59928551710733)) (node (lf 16980484331) (lf 87970460073998) (lf 16980484331) (lf 16980484331))) (node (node (lf 42334217707533) (lf 1135014318145765392) (lf 42334217707533) (lf 42334217707533)) (node (lf 32439284441139) (lf 1008922871206674460) (lf 32439284441139) (lf 32439284441139)) (node (lf 121510330671253) (lf 9298086860234290741312) (lf 121510330671253) (lf 121510330671253)) (node (lf 1135041811574325428) (lf 1099008062188847212) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 87970662154376) (lf 15033983072) (lf 87970662154376) (lf 87970662154376)) (node (lf 1482921) (lf 113260972589096) (lf 1482921) (lf 1482921)) (node (lf 1663131) (lf 1826976) (lf 1663131) (lf 1663131)) (node (lf 9408965512754617893054) (lf 15838576720) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10478164980977407000588) (lf 900799095143366672) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 97926681079912863791333380) (lf 9371954890327439704108) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258181) (lf 720654014831771656) (lf 7047258181) (lf 7047258181)) (lf 3260715))) (node (node (node (lf 11208302727) (lf 3228009) (lf 11208302727) (lf 11208302727)) (node (lf 11342749833) (lf 13690830876) (lf 11342749833) (lf 11342749833)) (node (lf 130306960629957) (lf 7527109351664846848054) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826438291535) (lf 134149948997646) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 7527046280383705464964) (lf 116559171977244) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8929061901273753084066) (lf 9371702681051725103134) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1777875) (lf 9298167936022699835476) (lf 1777875) (lf 1777875)) (node (lf 206716105818216) (lf 129753378816036) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 14295408787) (lf 1008906383028650038) (lf 14295408787) (lf 14295408787)) (node (lf 1126004372998078618) (lf 8264961092519480180776) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16980386013) (lf 122606553006116) (lf 16980386013) (lf 16980386013)) (lf 3293443)) (node (node (lf 8191210140627843104910) (lf 9371720687753653223440) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 5302198343) (lf 116560447045686) (lf 5302198343) (lf 5302198343)) (node (lf 16443547813) (lf 91268592222216) (lf 16443547813) (lf 16443547813)) (lf 3408183)))) (node (node (node (node (lf 1106053) (lf 3195205) (lf 1106053) (lf 1106053)) (node (lf 1351717) (lf 7379562399781945344016) (lf 1351717) (lf 1351717)) (node (lf 99135754527527676485877768) (lf 138551887888456) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7047258185) (lf 78074720927756) (lf 7047258185) (lf 7047258185))) (node (node (lf 9731907717) (lf 3506553) (lf 9731907717) (lf 9731907717)) (node (lf 59926672416811) (lf 927841584031383580) (lf 59926672416811) (lf 59926672416811)) (node (lf 131405532684431) (lf 9371954895824997842998) (lf 131405532684431) (lf 131405532684431)) (node (lf 16443662515) (lf 11141382182) (lf 16443662515) (lf 16443662515))) (node (node (lf 7600770206283894702214) (lf 13087637548) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16443154597) (lf 9297969747952281223198) (lf 16443154597) (lf 16443154597)) (node (lf 794713) (lf 14161117196) (lf 794713) (lf 794713)) (node (lf 16846315707) (lf 104465013653546) (lf 16846315707) (lf 16846315707))) (node (node (lf 10805764233) (lf 1008913531800387648) (lf 10805764233) (lf 10805764233)) (node (lf 105015911309471) (lf 8265060171711282511912) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101272225) (lf 14161526846) (lf 15101272225) (lf 15101272225)) (lf 3227925))) (node (node (node (lf 872488965) (lf 3244369) (lf 872488965) (lf 872488965)) (node (lf 8412526037914533249156) (lf 918821190502694940) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7181279307) (lf 6863008549512073887796) (lf 7181279307) (lf 7181279307)) (node (lf 15906726091) (lf 9395634188) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476770955) (lf 3539327) (lf 11476770955) (lf 11476770955)) (node (lf 1062944631225090188) (lf 1008911876090232860) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 696403) (lf 7600959383852160712768) (lf 696403) (lf 696403)) (node (lf 139104664576213) (lf 15570567272) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10035389073414974177288) (lf 13087801408) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 12282290327) (lf 9371810767442782191646) (lf 12282290327) (lf 12282290327)) (node (lf 1827037) (lf 14161182740) (lf 1827037) (lf 1827037)) (node (lf 2089087) (lf 127550328799280) (lf 2089087) (lf 2089087))) (node (node (lf 2080595979) (lf 1135030259721961507) (lf 2080595979) (lf 2080595979)) (node (lf 1581247) (lf 123156845821996) (lf 1581247) (lf 1581247)) (node (lf 1990887) (lf 1062972120760156228) (lf 1990887) (lf 1990887)) (lf 3227941))) (node (node (node (lf 13221601413) (lf 3408225) (lf 13221601413) (lf 13221601413)) (node (lf 57727649128487) (lf 11543085084) (lf 57727649128487) (lf 57727649128487)) (node (lf 59928820162573) (lf 9298023803242437673012) (lf 59928820162573) (lf 59928820162573)) (node (lf 16980484325) (lf 738668407435853838) (lf 16980484325) (lf 16980484325))) (node (node (lf 81000834017446539126980612) (lf 94568939094044) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 92487031319405306755432466) (lf 1144037459110920220) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9003002018649834406036) (lf 9371900858127027437632) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 974951) (lf 8560036937906308562980) (lf 974951) (lf 974951))) (node (node (lf 12013723795) (lf 17047249022) (lf 12013723795) (lf 12013723795)) (node (lf 34638576115755) (lf 139649252048936) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510321749) (lf 14966587472) (lf 6510321749) (lf 6510321749)) (node (lf 2089153) (lf 130857722298476) (lf 2089153) (lf 2089153))) (node (node (lf 10551960965571011592206) (lf 6198817656675055681552) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 125907840344261) (lf 109963242962996) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315693605) (lf 747685508200841224) (lf 7315693605) (lf 7315693605)) (lf 3211569))) (node (node (node (lf 13355835527) (lf 3195245) (lf 13355835527) (lf 13355835527)) (node (lf 1044928033423917192) (lf 16912449564) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1062970472097464516) (lf 7379562420672666271798) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1648386740300103758) (lf 10738630676) (lf 1648386740300103758) (lf 1648386740300103758))) (node (node (lf 1171471) (lf 139651063988252) (lf 1171471) (lf 1171471)) (node (lf 1482805) (lf 8264916051025648255006) (lf 1482805) (lf 1482805)) (node (lf 1777815) (lf 122605076635662) (lf 1777815) (lf 1777815)) (node (lf 206715971502168) (lf 8560172045895129923620) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 954862087049461892) (lf 1144014371850010678) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564735) (lf 7527109343968265453608) (lf 1564735) (lf 1564735)) (node (lf 1135030266232471756) (lf 122606686961702) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3211529)) (node (node (lf 12953329823) (lf 105562780467216) (lf 12953329823) (lf 12953329823)) (node (lf 13490512007) (lf 105565599039546) (lf 13490512007) (lf 13490512007)) (node (lf 7449944167) (lf 855758700152225800) (lf 7449944167) (lf 7449944167)) (lf 3359035)))) (node (node (node (node (lf 1597573) (lf 3375433) (lf 1597573) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 8265006115321614434320) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128106595147913) (lf 123158993305676) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257833) (lf 765699906978791436) (lf 15638257833) (lf 15638257833))) (node (node (lf 13490004101) (lf 3375485) (lf 13490004101) (lf 13490004101)) (node (lf 26941055082509) (lf 1144014369366392860) (lf 26941055082509) (lf 26941055082509)) (node (lf 1071978770998018190) (lf 7822284280641524072506) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 9224480056519836713138) (lf 1098969579281874982) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 927828394254614662) (lf 13087703092) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1499191) (lf 7822239229252087496734) (lf 1499191) (lf 1499191)) (node (lf 1777877) (lf 122606285078542) (lf 1777877) (lf 1777877)) (node (lf 68727732084845) (lf 129753781469226) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1319061) (lf 1144024269602144328) (lf 1319061) (lf 1319061)) (node (lf 864796144299327646) (lf 8265096200508301541416) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 942181) (lf 1728592) (lf 942181) (lf 942181)) (lf 3375389))) (node (node (node (lf 1409392645) (lf 3473749) (lf 1409392645) (lf 1409392645)) (node (lf 10847144904496058220550) (lf 1144001175226662940) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13758980235) (lf 9297978767246163886132) (lf 13758980235) (lf 13758980235)) (node (lf 16040943787) (lf 9395896332) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476885643) (lf 9664225296) (lf 11476885643) (lf 11476885643)) (node (lf 35737416572945) (lf 954873077803057180) (lf 35737416572945) (lf 35737416572945)) (node (lf 1728659) (lf 9371846814931498893376) (lf 1728659) (lf 1728659)) (node (lf 139104664461493) (lf 104464342712382) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 88520417992845) (lf 13690830883) (lf 88520417992845) (lf 88520417992845)) (node (lf 9076653868811560468630) (lf 9298167906335885885470) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810587) (lf 122606553661476) (lf 1810587) (lf 1810587)) (node (lf 14093884494345342271550) (lf 12751339582) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 12550660251) (lf 1144037463741677664) (lf 12550660251) (lf 12550660251)) (node (lf 565315) (lf 7379517379178834346028) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 1071986468652433516) (lf 1925315) (lf 1925315)) (lf 3211559))) (node (node (node (lf 7231862348606289805445) (lf 3514795) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57727112224777) (lf 927836086473162780) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344237589254090412032012) (lf 8265096207105371308084) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16980484269) (lf 9529851918) (lf 16980484269) (lf 16980484269))) (node (node (lf 112709673787531) (lf 100066497314844) (lf 112709673787531) (lf 112709673787531)) (node (lf 133602945179827) (lf 6715371534432717832222) (lf 133602945179827) (lf 133602945179827)) (node (lf 974937) (lf 9298113886230101524552) (lf 974937) (lf 974937)) (node (lf 16577880247) (lf 855774093315014692) (lf 16577880247) (lf 16577880247))) (node (node (lf 29139004465171) (lf 1008905283517022260) (lf 29139004465171) (lf 29139004465171)) (node (lf 105015911276715) (lf 8264952085320225423400) (lf 105015911276715) (lf 105015911276715)) (node (lf 6241820749) (lf 134151156957267) (lf 6241820749) (lf 6241820749)) (lf 1843393)) (node (node (lf 86441664369572064459407374) (lf 6715371526736136437776) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 125908377247941) (lf 123157382692916) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906709733) (lf 1044923083607834632) (lf 15906709733) (lf 15906709733)) (lf 3195187))) (node (node (node (lf 1122313) (lf 3162479) (lf 1122313) (lf 1122313)) (node (lf 90068884532266470469812234) (lf 864790088797028380) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8707854107422429315212) (lf 8265006136212335362102) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718439) (lf 97866467393556) (lf 17114718439) (lf 17114718439))) (node (node (lf 9961376916589078724614) (lf 954870333990141982) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 64324987297813) (lf 102265185058846) (lf 64324987297813) (lf 64324987297813)) (node (lf 1827015) (lf 1004393985495842824) (lf 1827015) (lf 1827015)) (node (lf 8389615723) (lf 855775192826642470) (lf 8389615723) (lf 8389615723))) (node (node (lf 3691241495) (lf 1008908582051905594) (lf 3691241495) (lf 3691241495)) (node (lf 35738356211743) (lf 9297996775047603634216) (lf 35738356211743) (lf 35738356211743)) (node (lf 1040479) (lf 1044957720237375526) (lf 1040479) (lf 1040479)) (lf 3195149)) (node (node (lf 12953329809) (lf 138548129792016) (lf 12953329809) (lf 12953329809)) (node (lf 8486430125394151096454) (lf 123157785346106) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577798375) (lf 8560090965708674318344) (lf 16577798375) (lf 16577798375)) (lf 3522875)))) (node (node (node (node (lf 1597575) (lf 3391821) (lf 1597575) (lf 1597575)) (node (lf 95119098552453) (lf 9371954874934276915216) (lf 95119098552453) (lf 95119098552453)) (node (lf 1044953874296258756) (lf 123159127523406) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1049465172316979368) (lf 1098966279404814348) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 13490266249) (lf 3506557) (lf 13490266249) (lf 13490266249)) (node (lf 95119232770189) (lf 954865381221548060) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750412361) (lf 9371846811632964010042) (lf 53331750412361) (lf 53331750412361)) (node (lf 7852679221) (lf 10738073648) (lf 7852679221) (lf 7852679221))) (node (node (lf 44531361898509) (lf 13087719478) (lf 44531361898509) (lf 44531361898509)) (node (lf 11437512780695877238806) (lf 7822257243650597011486) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 761931) (lf 1004407180038225934) (lf 761931) (lf 761931)) (node (lf 1711436586065690716) (lf 13153894448) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 14563942537) (lf 1144026468625399884) (lf 14563942537) (lf 14563942537)) (node (lf 1144019871287656606) (lf 9371954888128416448552) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 942187) (lf 15839420524) (lf 942187) (lf 942187)) (lf 3490077))) (node (node (node (lf 4630683653) (lf 3408215) (lf 4630683653) (lf 4630683653)) (node (lf 1035920284480454790) (lf 837761893560287260) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8634004080183119200394) (lf 8264979113515059462196) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1941613) (lf 134149814779916) (lf 1941613) (lf 1941613))) (node (node (lf 15944059559947) (lf 864780748316999696) (lf 15944059559947) (lf 15944059559947)) (node (lf 1369129474381414416) (lf 1135019264605519900) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 102762089264516544363790356) (lf 9298077853035035983936) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1135041812513980596) (lf 1098986071956291652) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 720655664502898824) (lf 14228676692) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1581239) (lf 100066832859176) (lf 1581239) (lf 1581239)) (node (lf 1728715) (lf 14966587440) (lf 1728715) (lf 1728715)) (node (lf 17114816703) (lf 127556503011396) (lf 17114816703) (lf 17114816703))) (node (node (lf 1279038238836817932) (lf 9663905808) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1613893) (lf 9371783753541599313964) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 630578717843881992) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326247))) (node (node (node (lf 2617368583) (lf 3228003) (lf 2617368583) (lf 2617368583)) (node (lf 128104447402149) (lf 12214255644) (lf 128104447402149) (lf 128104447402149)) (node (lf 100344827939109294114897932) (lf 9371954894725486215220) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104127393965) (lf 107761669537806) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 112711552868493) (lf 105557613084700) (lf 112711552868493) (lf 112711552868493)) (node (lf 102816619585683) (lf 7600815249972386922526) (lf 102816619585683) (lf 102816619585683)) (node (lf 974919) (lf 9298167931624653324364) (lf 974919) (lf 974919)) (node (lf 1144050111280365750) (lf 104464611000356) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 10182836931262867980292) (lf 864791194952532022) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 102816351084699) (lf 7084369471799921393704) (lf 102816351084699) (lf 102816351084699)) (node (lf 6241755165) (lf 14161313828) (lf 6241755165) (lf 6241755165)) (lf 3195139)) (node (node (lf 105014166282383) (lf 9371702673355143708688) (lf 105014166282383) (lf 105014166282383)) (node (lf 8412634141899923931268) (lf 105565330604086) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443613413) (lf 7231862342004387381256) (lf 16443613413) (lf 16443613413)) (lf 3391797))) (node (node (node (lf 79791760605864921497911300) (lf 3482023) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 837764100167843978) (lf 954862082686615580) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 100949364644900102929465414) (lf 9371846809433940754486) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040960233) (lf 134150351650836) (lf 16040960233) (lf 16040960233))) (node (node (lf 87420906365067) (lf 864783498371137576) (lf 87420906365067) (lf 87420906365067)) (node (lf 1387172460461588500) (lf 113260301500446) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1630359) (lf 1004407179635572744) (lf 1630359) (lf 1630359)) (node (lf 8523833403) (lf 107763280150566) (lf 8523833403) (lf 8523833403))) (node (node (lf 1237127) (lf 900825489529700416) (lf 1237127) (lf 1237127)) (node (lf 69823216705591) (lf 7600923341861002149928) (lf 69823216705591) (lf 69823216705591)) (node (lf 2089183) (lf 1004410480452206634) (lf 2089183) (lf 2089183)) (lf 3162383)) (node (node (lf 303139) (lf 9371756716550672252944) (lf 303139) (lf 303139)) (node (lf 57729796874311) (lf 112163071557696) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911047) (lf 127552476479496) (lf 16040911047) (lf 16040911047)) (lf 3375425))))) (node (node (node (node (node (lf 90119) (lf 3522881) (lf 90119) (lf 90119)) (node (lf 1368227) (lf 9371765723749927010320) (lf 1368227) (lf 1368227)) (node (lf 99135754527527676485877828) (lf 139650862661696) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1908841) (lf 8560172030501967134728) (lf 1908841) (lf 1908841))) (node (node (lf 110510650499207) (lf 3424633) (lf 110510650499207) (lf 110510650499207)) (node (lf 1417261) (lf 864791188308672540) (lf 1417261) (lf 1417261)) (node (lf 131405532717255) (lf 9298113876334496874550) (lf 131405532717255) (lf 131405532717255)) (node (lf 7852679219) (lf 90170691551268) (lf 7852679219) (lf 7852679219))) (node (node (lf 113810124955787) (lf 1134999473396146216) (lf 113810124955787) (lf 113810124955787)) (node (lf 134702322573477) (lf 6715425577628246376478) (lf 134702322573477) (lf 134702322573477)) (node (lf 5973385289) (lf 87970326142988) (lf 5973385289) (lf 5973385289)) (node (lf 17114816755) (lf 134151559610406) (lf 17114816755) (lf 17114816755))) (node (node (lf 12282224791) (lf 954868685058244672) (lf 12282224791) (lf 12282224791)) (node (lf 106115691405471) (lf 7527172394363048755240) (lf 106115691405471) (lf 106115691405471)) (node (lf 1585320401457348688) (lf 127558314950704) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3490065))) (node (node (node (lf 1597587) (lf 3457359) (lf 1597587) (lf 1597587)) (node (lf 6641602578041397330052) (lf 819741997224149020) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1044953874296242312) (lf 138553498501216) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7449960491) (lf 91268860657676) (lf 7449960491) (lf 7449960491))) (node (node (lf 2885804043) (lf 3441023) (lf 2885804043) (lf 2885804043)) (node (lf 129753983303844) (lf 918839882200645660) (lf 129753983303844) (lf 129753983303844)) (node (lf 53331750395921) (lf 9371954898024021098554) (lf 53331750395921) (lf 53331750395921)) (node (lf 7852433461) (lf 12751994942) (lf 7852433461) (lf 7852433461))) (node (node (lf 44531361882121) (lf 12885426211) (lf 44531361882121) (lf 44531361882121)) (node (lf 16577388723) (lf 7822284265248361283614) (lf 16577388723) (lf 16577388723)) (node (lf 614427) (lf 950349691261059092) (lf 614427) (lf 614427)) (node (lf 16980549853) (lf 16375513136) (lf 16980549853) (lf 16980549853))) (node (node (lf 2080612379) (lf 1135023662652096579) (lf 2080612379) (lf 2080612379)) (node (lf 175926223028272) (lf 109962706092076) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876163) (lf 1004410481794383934) (lf 1876163) (lf 1876163)) (lf 3522847))) (node (node (node (lf 13221568645) (lf 3539291) (lf 13221568645) (lf 13221568645)) (node (lf 22542605918217) (lf 1008898681950502940) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928820162629) (lf 7600923348458071916596) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726093) (lf 10738581518) (lf 15906726093) (lf 15906726093))) (node (node (lf 42334217805837) (lf 1144021517400522768) (lf 42334217805837) (lf 42334217805837)) (node (lf 63225878454323) (lf 1135023662652096540) (lf 63225878454323) (lf 63225878454323)) (node (lf 134704470204565) (lf 9371873836529263165504) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023543) (lf 747687701318516772) (lf 2023543) (lf 2023543))) (node (node (lf 3422724115) (lf 16912769148) (lf 3422724115) (lf 3422724115)) (node (lf 1581225) (lf 116559507521576) (lf 1581225) (lf 1581225)) (node (lf 2056347) (lf 122608298491966) (lf 2056347) (lf 2056347)) (node (lf 2089213) (lf 15972810832) (lf 2089213) (lf 2089213))) (node (node (lf 1279072873654419468) (lf 1008885487810871312) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 97926681115941660810297348) (lf 100067638165556) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258149) (lf 78074452492296) (lf 7047258149) (lf 7047258149)) (lf 3309867))) (node (node (node (lf 13355786375) (lf 3309929) (lf 13355786375) (lf 13355786375)) (node (lf 15637749925) (lf 13825064988) (lf 15637749925) (lf 15637749925)) (node (lf 121509793800333) (lf 8264979114614571089974) (lf 121509793800333) (lf 121509793800333)) (node (lf 13503584176538450182222) (lf 855761999895183374) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 918828891648401546) (lf 116561319460892) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 8929043885775664726162) (lf 94568603549726) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1827033) (lf 9371954912317672259668) (lf 1827033) (lf 1827033)) (node (lf 206716105818200) (lf 130852890460196) (lf 206716105818200) (lf 206716105818200))) (node (node (lf 12147925125) (lf 1008906378532118582) (lf 12147925125) (lf 12147925125)) (node (lf 1126004372998013082) (lf 9297978760649094119464) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14832804045) (lf 1044951123033391140) (lf 14832804045) (lf 14832804045)) (lf 3318163)) (node (node (lf 8191210140627843072142) (lf 98965710602256) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 5302181895) (lf 123157516910646) (lf 5302181895) (lf 5302181895)) (node (lf 15369543845) (lf 8560036922513145774088) (lf 15369543845) (lf 15369543845)) (lf 3424567)))) (node (node (node (node (lf 1138821) (lf 3227973) (lf 1138821) (lf 1138821)) (node (lf 29140078370853) (lf 7527136352371890192400) (lf 29140078370853) (lf 29140078370853)) (node (lf 99135754527527676485861384) (lf 139651399532616) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047028777) (lf 639588118269378572) (lf 7047028777) (lf 7047028777))) (node (node (lf 92918464454789) (lf 3539321) (lf 92918464454789) (lf 92918464454789)) (node (lf 24741897609229) (lf 954863182198259740) (lf 24741897609229) (lf 24741897609229)) (node (lf 1071978770998051014) (lf 9372080996614564446262) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16846348531) (lf 855775199403425830) (lf 16846348531) (lf 16846348531))) (node (node (lf 927820697673220230) (lf 878301994438541356) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 16443154581) (lf 9371756724247253647390) (lf 16443154581) (lf 16443154581)) (node (lf 729161) (lf 14966423564) (lf 729161) (lf 729161)) (node (lf 16846250171) (lf 107763548586026) (lf 16846250171) (lf 16846250171))) (node (node (lf 1319063) (lf 1135012670153392192) (lf 1319063) (lf 1319063)) (node (lf 140200551866551) (lf 9371864816135868874792) (lf 140200551866551) (lf 140200551866551)) (node (lf 1013431976714764448) (lf 14966833214) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3277077))) (node (node (node (lf 1409359877) (lf 3375445) (lf 1409359877) (lf 1409359877)) (node (lf 8412526040113556504708) (lf 954849988058529820) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5167996939) (lf 7084369478396991160372) (lf 5167996939) (lf 5167996939)) (node (lf 15906726059) (lf 1044912086343614476) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624254603) (lf 139651063988259) (lf 13624254603) (lf 13624254603)) (node (lf 129753983254668) (lf 1135012667535654940) (lf 129753983254668) (lf 129753983254668)) (node (lf 1745107) (lf 7822320312737077985344) (lf 1745107) (lf 1745107)) (node (lf 139104664576181) (lf 15839002732) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10035389090457605750796) (lf 13422362659) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 16577388711) (lf 9298077834343338311710) (lf 16577388711) (lf 16577388711)) (node (lf 1810643) (lf 14966489108) (lf 1810643) (lf 1810643)) (node (lf 14093884496544902529118) (lf 104465550524466) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 3959676955) (lf 1135030259721961539) (lf 3959676955) (lf 3959676955)) (node (lf 12953575585) (lf 138550008840236) (lf 12953575585) (lf 12953575585)) (node (lf 1892547) (lf 1099000917779185732) (lf 1892547) (lf 1892547)) (lf 3309861))) (node (node (node (lf 11074183301) (lf 3440993) (lf 11074183301) (lf 11074183301)) (node (lf 57727112241161) (lf 819749693805658140) (lf 57727112241161) (lf 57727112241161)) (node (lf 51132458639373) (lf 9371810779537410097204) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906676941) (lf 90169483231246) (lf 15906676941) (lf 15906676941))) (node (node (lf 81000834017453136398098442) (lf 1335324) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 92487031319406406267060242) (lf 1144052852273938460) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 9002984002601856041108) (lf 9298167925027583557696) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 974903) (lf 765702099828031524) (lf 974903) (lf 974903))) (node (node (lf 12013756563) (lf 864790095440904244) (lf 12013756563) (lf 12013756563)) (node (lf 11585104751532957909018) (lf 6715425583125804515368) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6510321741) (lf 127558315409512) (lf 6510321741) (lf 6510321741)) (node (lf 17114603713) (lf 134156257230956) (lf 17114603713) (lf 17114603713))) (node (node (lf 10551960982613777399830) (lf 86871082516496) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 112713432342661) (lf 112162266251316) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852564549) (lf 87970057420808) (lf 7852564549) (lf 7852564549)) (lf 3244337))) (node (node (node (lf 11208417415) (lf 3244397) (lf 11208417415) (lf 11208417415)) (node (lf 1400875) (lf 17046683676) (lf 1400875) (lf 1400875)) (node (lf 990904631520952460) (lf 7527136373262611120182) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1648386740300070990) (lf 90169885884436) (lf 1648386740300070990) (lf 1648386740300070990))) (node (node (lf 43431850270731) (lf 13087522846) (lf 43431850270731) (lf 43431850270731)) (node (lf 29140480991253) (lf 9371720695450234617886) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728711) (lf 950337595827666952) (lf 1728711) (lf 1728711)) (node (lf 2056315) (lf 1044925280483409956) (lf 2056315) (lf 2056315))) (node (node (lf 1237015) (lf 1144021519950659638) (lf 1237015) (lf 1237015)) (node (lf 35738356244535) (lf 7600896320263237877800) (lf 35738356244535) (lf 35738356244535)) (node (lf 1826911) (lf 14161330214) (lf 1826911) (lf 1826911)) (lf 3227913)) (node (node (lf 15100813471) (lf 113259361976336) (lf 15100813471) (lf 15100813471)) (node (lf 15503843527) (lf 112162668904506) (lf 15503843527) (lf 15503843527)) (node (lf 7047274535) (lf 882780298319101960) (lf 7047274535) (lf 7047274535)) (lf 3391803)))) (node (node (node (node (lf 1138823) (lf 3408201) (lf 1138823) (lf 1138823)) (node (lf 88255274414891845003001860) (lf 9298023783451228373008) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 128107668906181) (lf 138552156323916) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638241481) (lf 87970325856268) (lf 15638241481) (lf 15638241481))) (node (node (lf 11342585993) (lf 3391869) (lf 11342585993) (lf 11342585993)) (node (lf 59926672416805) (lf 864793387331960860) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535523156041) (lf 8265006138411358617658) (lf 44535523156041) (lf 44535523156041)) (node (lf 2007157) (lf 93469226172458) (lf 2007157) (lf 2007157))) (node (node (lf 1187857) (lf 12214255651) (lf 1187857) (lf 1187857)) (node (lf 34638307680295) (lf 8264961087021922041886) (lf 34638307680295) (lf 34638307680295)) (node (lf 15101272265) (lf 1004392886386851854) (lf 15101272265) (lf 15101272265)) (node (lf 14020088513050675347548) (lf 130853293113386) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1220745) (lf 954875284275494988) (lf 1220745) (lf 1220745)) (node (lf 1144019871287689398) (lf 9298113868637915480104) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 827459) (lf 1826896) (lf 827459) (lf 827459)) (lf 3391773))) (node (node (node (lf 2483134469) (lf 3490133) (lf 2483134469) (lf 2483134469)) (node (lf 127004935774343) (lf 11274616860) (lf 127004935774343) (lf 127004935774343)) (node (lf 15772278987) (lf 9371765743541136310324) (lf 15772278987) (lf 15772278987)) (node (lf 16846250155) (lf 127552744914956) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624500363) (lf 13087408144) (lf 13624500363) (lf 13624500363)) (node (lf 11215908654132547092496) (lf 1135017065582231580) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1744981) (lf 7600977398250670227520) (lf 1744981) (lf 1744981)) (node (lf 139104664330421) (lf 1044939577892864062) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 88520417992841) (lf 13690830915) (lf 88520417992841) (lf 88520417992841)) (node (lf 12953510069) (lf 9372080983420424912926) (lf 12953510069) (lf 12953510069)) (node (lf 1827019) (lf 122606687879206) (lf 1827019) (lf 1827019)) (node (lf 115457101795695841518534718) (lf 127556100358206) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12550627475) (lf 1144052856904466556) (lf 12550627475) (lf 12550627475)) (node (lf 1614019) (lf 9371765739143089799212) (lf 1614019) (lf 1614019)) (node (lf 1925283) (lf 1099008066416705644) (lf 1925283) (lf 1925283)) (lf 3227943))) (node (node (node (lf 1105927) (lf 3539297) (lf 1105927) (lf 1105927)) (node (lf 57727649128457) (lf 1008900880973791260) (lf 57727649128457) (lf 57727649128457)) (node (lf 100344827885064449117683724) (lf 9298113875234985246772) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906480301) (lf 78070694674446) (lf 15906480301) (lf 15906480301))) (node (node (lf 112711552835723) (lf 107214597963804) (lf 112711552835723) (lf 112711552835723)) (node (lf 102816485367955) (lf 6862945487022662680606) (lf 102816485367955) (lf 102816485367955)) (node (lf 729111) (lf 9371900862525073948744) (lf 729111) (lf 729111)) (node (lf 17114783975) (lf 1044925280483147812) (lf 17114783975) (lf 17114783975))) (node (node (lf 46731190509587) (lf 1008905279020490804) (lf 46731190509587) (lf 46731190509587)) (node (lf 105015911276699) (lf 9297969753449839362088) (lf 105015911276699) (lf 105015911276699)) (node (lf 8389369941) (lf 134154579869812) (lf 8389369941) (lf 8389369941)) (lf 139654889996480)) (node (node (lf 88521357615255) (lf 6862945479326081286160) (lf 88521357615255) (lf 88521357615255)) (node (lf 117111747289221) (lf 138550545711156) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443580645) (lf 6125057697579801018376) (lf 16443580645) (lf 16443580645)) (lf 3227955))) (node (node (node (lf 40134926016521) (lf 3211631) (lf 40134926016521) (lf 40134926016521)) (node (lf 10994736881380117200906) (lf 900818886352863260) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1062970472097415308) (lf 9298023804341949300790) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16040911055) (lf 104463537258516) (lf 16040911055) (lf 16040911055))) (node (node (lf 9961593089371192508422) (lf 1008913529518686238) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1387172460461703204) (lf 105563719991326) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 2023647) (lf 122604673695752) (lf 2023647) (lf 2023647)) (node (lf 8389615675) (lf 1044926379994775590) (lf 8389615675) (lf 8389615675))) (node (node (lf 3691175943) (lf 1008913531397734458) (lf 3691175943) (lf 3691175943)) (node (lf 69823350956087) (lf 9371783751342576058408) (lf 69823350956087) (lf 69823350956087)) (node (lf 778271) (lf 1062972118746890278) (lf 778271) (lf 778271)) (lf 3244301)) (node (node (lf 15100813457) (lf 139647641436176) (lf 15100813457) (lf 15100813457)) (node (lf 1646665) (lf 138550948364346) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 104462731952136) (lf 15638257863) (lf 15638257863)) (lf 3211583)))) (node (node (node (node (lf 1204363) (lf 3457357) (lf 1204363) (lf 1204363)) (node (lf 125905692598437) (lf 756691601501437980) (lf 125905692598437) (lf 125905692598437)) (node (lf 972888033719779464) (lf 138552290541646) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1925227) (lf 738667307924226060) (lf 1925227) (lf 1925227))) (node (node (lf 7379454313395251101828) (lf 3539325) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 130303739125925) (lf 1008908577555300380) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535523123217) (lf 8265060181606887161914) (lf 44535523123217) (lf 44535523123217)) (node (lf 8389566565) (lf 127554087092272) (lf 8389566565) (lf 8389566565))) (node (node (lf 26939175854089) (lf 12482723875) (lf 26939175854089) (lf 26939175854089)) (node (lf 11437512784544503480342) (lf 8264979101420431556638) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1007709) (lf 950367283044712462) (lf 1007709) (lf 1007709)) (node (lf 1711436585663037532) (lf 655408) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 1777825) (lf 1008922871206674467) (lf 1777825) (lf 1777825)) (node (lf 1581121) (lf 9372080988917983051816) (lf 1581121) (lf 1581121)) (node (lf 106994141370981130044981282) (lf 15839518828) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522845))) (node (node (node (lf 4630814725) (lf 3424599) (lf 4630814725) (lf 4630814725)) (node (lf 8486322021408760414342) (lf 864783491727163420) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1679437) (lf 9297996781644673400884) (lf 1679437) (lf 1679437)) (node (lf 68726792233005) (lf 882782498147827724) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 42333143932939) (lf 878307490117713936) (lf 42333143932939) (lf 42333143932939)) (node (lf 1369129474381381648) (lf 1144026463994478620) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 102762974726248130400632852) (lf 9371864829330008408128) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1135041812513849524) (lf 127554087092304) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 79724123619464) (lf 15033172003) (lf 79724123619464) (lf 79724123619464)) (node (lf 1499305) (lf 102265856147496) (lf 1499305) (lf 1499305)) (node (lf 2056403) (lf 1310803) (lf 2056403) (lf 2056403)) (node (lf 17114783983) (lf 129755526299716) (lf 17114783983) (lf 17114783983))) (node (node (lf 10478164980977407000588) (lf 819734300642738192) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 46734412161093) (lf 8265042159511796252716) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876069) (lf 76974940848136) (lf 1876069) (lf 1876069)) (lf 3162411))) (node (node (node (lf 4764852231) (lf 3309923) (lf 4764852231) (lf 4764852231)) (node (lf 11342766217) (lf 12482723868) (lf 11342766217) (lf 11342766217)) (node (lf 130305886871749) (lf 9372080995515052818484) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298226494919463764140) (lf 9530114062) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 112711552835717) (lf 109964249595932) (lf 112711552835717) (lf 112711552835717)) (node (lf 133603213631667) (lf 7822176178857304195102) (lf 133603213631667) (lf 133603213631667)) (node (lf 581655) (lf 9371954907919625748556) (lf 581655) (lf 581655)) (node (lf 7986913385) (lf 107763145932836) (lf 7986913385) (lf 7986913385))) (node (node (lf 10182981059645083369476) (lf 918841538581725238) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 138001260109995) (lf 7527091329569755938856) (lf 138001260109995) (lf 138001260109995)) (node (lf 8389369885) (lf 14966620196) (lf 8389369885) (lf 8389369885)) (lf 3252619)) (node (node (lf 105014032031887) (lf 94567664025616) (lf 105014032031887) (lf 105014032031887)) (node (lf 8412670170696942895236) (lf 109963377180726) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676933) (lf 8560027915313891016712) (lf 15906676933) (lf 15906676933)) (lf 3506485))) (node (node (node (lf 9740205152083120300038) (lf 3309941) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1053944578930204834) (lf 1008905279020367900) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 100948774286038799349235726) (lf 8265060179407863906358) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1958125) (lf 765702107344224292) (lf 1958125) (lf 1958125))) (node (node (lf 113809185431691) (lf 954855485616971816) (lf 113809185431691) (lf 113809185431691)) (node (lf 12148170917) (lf 116558836432926) (lf 12148170917) (lf 12148170917)) (node (lf 2023575) (lf 1004410478170505224) (lf 2023575) (lf 2023575)) (node (lf 17114833147) (lf 11140726822) (lf 17114833147) (lf 17114833147))) (node (node (lf 1499287) (lf 900827140743299136) (lf 1499287) (lf 1499287)) (node (lf 69823216705567) (lf 7822284270745919422504) (lf 69823216705567) (lf 69823216705567)) (node (lf 1826975) (lf 1099000916034355242) (lf 1826975) (lf 1826975)) (lf 3293455)) (node (node (lf 319523) (lf 6863008529720864587792) (lf 319523) (lf 319523)) (node (lf 57729796874309) (lf 113262583201856) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911015) (lf 129751499767816) (lf 16040911015) (lf 16040911015)) (lf 3408193))))) (node (node (node (node (node (lf 155655) (lf 3547567) (lf 155655) (lf 155655)) (node (lf 1400995) (lf 7084387473004291375120) (lf 1400995) (lf 1400995)) (node (lf 99135164195684672269221896) (lf 116561655005256) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047274569) (lf 1044909887320621064) (lf 7047274569) (lf 7047274569))) (node (node (lf 13490004103) (lf 3449251) (lf 13490004103) (lf 13490004103)) (node (lf 26941055131685) (lf 900819985864507420) (lf 26941055131685) (lf 26941055131685)) (node (lf 113813078204559) (lf 9371900852629469298742) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577896691) (lf 1044925284241702948) (lf 16577896691) (lf 16577896691))) (node (node (lf 113810124955783) (lf 1144021519011135528) (lf 113810124955783) (lf 113810124955783)) (node (lf 134702322573461) (lf 7084360459103108497438) (lf 134702322573461) (lf 134702322573461)) (node (lf 729173) (lf 116009215295500) (lf 729173) (lf 729173)) (node (lf 17114816747) (lf 1044926379995037734) (lf 17114816747) (lf 17114816747))) (node (node (lf 12282159239) (lf 954870336271843392) (lf 12282159239) (lf 12282159239)) (node (lf 106115691372703) (lf 7822320299542938452008) (lf 106115691372703) (lf 106115691372703)) (node (lf 1585320401457315920) (lf 14161428530) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3522833))) (node (node (node (lf 7158066364012550996100) (lf 3539279) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8412526040113757855906) (lf 837756396002066460) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1663051) (lf 139653010145376) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 8560036924712169029644) (lf 16040960235) (lf 16040960235))) (node (node (lf 9597722763) (lf 3473791) (lf 9597722763) (lf 9597722763)) (node (lf 1062944631225090188) (lf 927847081589604380) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750363153) (lf 9372080998813587701818) (lf 53331750363153) (lf 53331750363153)) (node (lf 68727329169461) (lf 13154648132) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 44533509398541) (lf 12886237248) (lf 44533509398541) (lf 44533509398541)) (node (lf 12819292327) (lf 8265006123018195828766) (lf 12819292327) (lf 12819292327)) (node (lf 1007643) (lf 1004392886789505044) (lf 1007643) (lf 1007643)) (node (lf 16980484317) (lf 107757508788272) (lf 16980484317) (lf 16980484317))) (node (node (lf 3959660571) (lf 1135023667417153620) (lf 3959660571) (lf 3959660571)) (node (lf 175926223028272) (lf 112161729380396) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876131) (lf 1044957721847988286) (lf 1876131) (lf 1876131)) (lf 3178789))) (node (node (node (lf 10000375941) (lf 3318163) (lf 10000375941) (lf 10000375941)) (node (lf 57727112241189) (lf 1134999473395925020) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535388872717) (lf 7822284277342989189172) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726061) (lf 87970460336142) (lf 15906726061) (lf 15906726061))) (node (node (lf 80999653353768227677749252) (lf 107212987154460) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 92484965266054652776169490) (lf 1144030862041055260) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 9003002018649834406084) (lf 8265096213702441074752) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 974963) (lf 91270471270436) (lf 974963) (lf 974963))) (node (node (lf 10403094675) (lf 16913031292) (lf 10403094675) (lf 10403094675)) (node (lf 105565331554472) (lf 123156577386536) (lf 105565331554472) (lf 105565331554472)) (node (lf 9224371956932425629850) (lf 122608701145156) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17114833089) (lf 16375513168) (lf 17114833089) (lf 17114833089))) (node (node (lf 1302559) (lf 1134986279256293392) (lf 1302559) (lf 1302559)) (node (lf 97926681115943859833552900) (lf 102266661453876) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852630117) (lf 81372987424776) (lf 7852630117) (lf 7852630117)) (lf 3326251))) (node (node (node (lf 10134610055) (lf 3342697) (lf 10134610055) (lf 10134610055)) (node (lf 128104447385737) (lf 14227767324) (lf 128104447385737) (lf 128104447385737)) (node (lf 130305886822541) (lf 9297996782744185028662) (lf 130305886822541) (lf 130305886822541)) (node (lf 1648386740300103782) (lf 882783597659455502) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 918828891447050372) (lf 123158389325852) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8929061900174174208146) (lf 6862963501421172195358) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1777863) (lf 9372081013107238862932) (lf 1777863) (lf 1777863)) (node (lf 1693418338862825560) (lf 134151425392676) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 14295408773) (lf 1008913531129298998) (lf 14295408773) (lf 14295408773)) (node (lf 1126002723126591642) (lf 9371765736944066543656) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16980353237) (lf 1044957720103157796) (lf 16980353237) (lf 16980353237)) (lf 3350935)) (node (node (lf 8191210140077751713934) (lf 100065222246416) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13893181639) (lf 138550679928886) (lf 13893181639) (lf 13893181639)) (node (lf 9003074085041038983332) (lf 93467615510536) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3506487)))) (node (node (node (node (lf 1204357) (lf 3293509) (lf 1204357) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 7600923328666862616592) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 128106595147973) (lf 113263388508236) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282128667113555558440) (lf 81373255860236) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 110510650499205) (lf 3187075) (lf 110510650499205) (lf 110510650499205)) (node (lf 59926403964965) (lf 1008906378532012060) (lf 59926403964965) (lf 59926403964965)) (node (lf 999912930287337614) (lf 7379562422871689527354) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577880243) (lf 91270203179046) (lf 16577880243) (lf 16577880243))) (node (node (lf 927828394321764490) (lf 1008913530458210348) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 134702322458773) (lf 6863008537417445982238) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101272277) (lf 950363984375562252) (lf 15101272277) (lf 15101272277)) (node (lf 9372081034555501134010) (lf 11409162282) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 1237129) (lf 1135014321366990912) (lf 1237129) (lf 1237129)) (node (lf 140200551866527) (lf 9298086847040151207976) (lf 140200551866527) (lf 140200551866527)) (node (lf 843877) (lf 14161576004) (lf 843877) (lf 843877)) (lf 3293461))) (node (node (node (lf 2483101701) (lf 3391829) (lf 2483101701) (lf 2483101701)) (node (lf 10846928731713944436742) (lf 1008893184392282140) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 13893214411) (lf 7822239241346715402292) (lf 13893214411) (lf 13893214411)) (node (lf 16846282987) (lf 104463000387596) (lf 16846282987) (lf 16846282987))) (node (node (lf 11476787339) (lf 107212047613968) (lf 11476787339) (lf 11476787339)) (node (lf 35737416605737) (lf 1144019866924613660) (lf 35737416605737) (lf 35737416605737)) (node (lf 1728707) (lf 8265042170506912530496) (lf 1728707) (lf 1728707)) (node (lf 134706483601589) (lf 15973220462) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10035389090457605734408) (lf 13422362691) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 105015642742935) (lf 9298113863140357341214) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810635) (lf 1004407180440879124) (lf 1810635) (lf 1810635)) (node (lf 14093884496544902398014) (lf 11946033202) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10671579283) (lf 1135030264486920288) (lf 10671579283) (lf 10671579283)) (node (lf 1581217) (lf 139649520484396) (lf 1581217) (lf 1581217)) (node (lf 1892515) (lf 1062977070374420584) (lf 1892515) (lf 1892515)) (lf 3326245))) (node (node (node (lf 13221666949) (lf 3473761) (lf 13221666949) (lf 13221666949)) (node (lf 26940786647049) (lf 900814488306286620) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928551661581) (lf 9371846808334429126708) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906676909) (lf 91268994875406) (lf 15906676909) (lf 15906676909))) (node (node (lf 81000834017453136398098436) (lf 1597468) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 102816619602099) (lf 92369580261406) (lf 102816619602099) (lf 102816619602099)) (node (lf 9003002017000365523092) (lf 9371954901322555981888) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523800631) (lf 93469494558756) (lf 8523800631) (lf 8523800631))) (node (node (lf 7748434236364146507923) (lf 878307492533633076) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104751532957843482) (lf 6862999535715749363752) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 8389402717) (lf 129757338665068) (lf 8389402717) (lf 8389402717)) (node (lf 2072801) (lf 8781695121958818873412) (lf 2072801) (lf 2072801))) (node (node (lf 10551960982613777399822) (lf 7084261372214724771856) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 125908377215173) (lf 113261777895476) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852564517) (lf 10738532360) (lf 7852564517) (lf 7852564517)) (lf 3309873))) (node (node (node (lf 13356032135) (lf 3309933) (lf 13356032135) (lf 13356032135)) (node (lf 10994520700901422022666) (lf 819754091852234780) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1062962225558880396) (lf 7600923349557583544374) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17114718443) (lf 93468420816916) (lf 17114718443) (lf 17114718443))) (node (node (lf 43432789811215) (lf 900827138461597726) (lf 43432789811215) (lf 43432789811215)) (node (lf 64324987412517) (lf 98966650126366) (lf 64324987412517) (lf 64324987412517)) (node (lf 2023635) (lf 122606285029384) (lf 2023635) (lf 2023635)) (node (lf 8523849851) (lf 93469628776486) (lf 8523849851) (lf 8523849851))) (node (node (lf 2080563219) (lf 864793393975787578) (lf 2080563219) (lf 2080563219)) (node (lf 35738356244511) (lf 7822257249148155150376) (lf 35738356244511) (lf 35738356244511)) (node (lf 794719) (lf 14966636582) (lf 794719) (lf 794719)) (lf 3293449)) (node (node (lf 106113677910161) (lf 116557896908816) (lf 106113677910161) (lf 106113677910161)) (node (lf 13893165191) (lf 113262180548666) (lf 13893165191) (lf 13893165191)) (node (lf 7449927719) (lf 1044909887320358920) (lf 7449927719) (lf 7449927719)) (lf 3440955)))) (node (node (node (node (lf 1204359) (lf 3424585) (lf 1204359) (lf 1204359)) (node (lf 88255274414894044026257412) (lf 9371810759746200797200) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 119310502109321) (lf 139651667968076) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638241449) (lf 10738565132) (lf 15638241449) (lf 15638241449))) (node (node (lf 13490069641) (lf 3416479) (lf 13490069641) (lf 13490069641)) (node (lf 59926672416781) (lf 900822184887795740) (lf 59926672416781) (lf 59926672416781)) (node (lf 53331750412365) (lf 9371810782835944980538) (lf 53331750412365) (lf 53331750412365)) (node (lf 8389566579) (lf 11409817642) (lf 8389566579) (lf 8389566579))) (node (node (lf 9346855575561) (lf 12215148598) (lf 9346855575561) (lf 9346855575561)) (node (lf 11437512784544503578662) (lf 9371765731446508404766) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1843417) (lf 122605076348942) (lf 1843417) (lf 1843417)) (node (lf 1711436586065756268) (lf 134151828045866) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1777813) (lf 1008918479804039244) (lf 1777813) (lf 1777813)) (node (lf 9371810785588751548574) (lf 9371900844932887904296) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 876647) (lf 15570985064) (lf 876647) (lf 876647)) (lf 3440925))) (node (node (node (lf 4630618117) (lf 3539285) (lf 4630618117) (lf 4630618117)) (node (lf 819747502366670982) (lf 810740295393411100) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 13893197963) (lf 7084387492795500675124) (lf 13893197963) (lf 13893197963)) (node (lf 15772246187) (lf 129751768203276) (lf 15772246187) (lf 15772246187))) (node (node (lf 7453250302387237781643) (lf 878300893047848976) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1369129474381414440) (lf 1144024264971190300) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 64327135043605) (lf 7822338327135587500096) (lf 64327135043605) (lf 64327135043605)) (node (lf 134705544077493) (lf 1098982773421408318) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 88520417976457) (lf 13691805772) (lf 88520417976457) (lf 88520417976457)) (node (lf 12282405033) (lf 94569274638376) (lf 12282405033) (lf 12282405033)) (node (lf 2056415) (lf 122606956314666) (lf 2056415) (lf 2056415)) (node (lf 17114816759) (lf 129755123646526) (lf 17114816759) (lf 17114816759))) (node (node (lf 12550627467) (lf 711647907975233552) (lf 12550627467) (lf 12550627467)) (node (lf 1630403) (lf 7379535393577343860780) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 720652915320127496) (lf 1990851) (lf 1990851)) (lf 3260711))) (node (node (node (lf 1006706695) (lf 3162467) (lf 1006706695) (lf 1006706695)) (node (lf 11342766245) (lf 1144008871808172060) (lf 11342766245) (lf 11342766245)) (node (lf 100344827939109294114947084) (lf 9371900851529957670964) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127590573) (lf 97866064740366) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 95117487743109) (lf 105557411520540) (lf 95117487743109) (lf 95117487743109)) (node (lf 133603213615283) (lf 7084306415907579953182) (lf 133603213615283) (lf 133603213615283)) (node (lf 974931) (lf 9298167929425630068808) (lf 974931) (lf 974931)) (node (lf 17114783927) (lf 1071946878650023972) (lf 17114783927) (lf 17114783927))) (node (node (lf 29139004465157) (lf 1008913530995081268) (lf 29139004465157) (lf 29139004465157)) (node (lf 105015911211163) (lf 9371756729744811786280) (lf 105015911211163) (lf 105015911211163)) (node (lf 6241820701) (lf 1004393987374891044) (lf 6241820701) (lf 6241820701)) (lf 3162371)) (node (node (lf 88521357615247) (lf 7084306408210998558736) (lf 88521357615247) (lf 88521357615247)) (node (lf 8412670172896167502018) (lf 139650057355316) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241477) (lf 738665108900970504) (lf 15638241477) (lf 15638241477)) (lf 3277107))) (node (node (node (lf 9740061023700435124228) (lf 3285391) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 102815948431499) (lf 918833285130780700) (lf 102815948431499) (lf 102815948431499)) (node (lf 1695823) (lf 9371810780636921724982) (lf 1695823) (lf 1695823)) (node (lf 17114718415) (lf 9932767252) (lf 17114718415) (lf 17114718415))) (node (node (lf 9961593097067841052682) (lf 1135014319085289502) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 1387172460461703188) (lf 109961766567966) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1826967) (lf 14161084424) (lf 1826967) (lf 1826967)) (node (lf 8523833459) (lf 8560090982201348735014) (lf 8523833459) (lf 8523833459))) (node (node (lf 1237139) (lf 1135014320964337722) (lf 1237139) (lf 1237139)) (node (lf 69823350956063) (lf 7379562412976084877352) (lf 69823350956063) (lf 69823350956063)) (node (lf 1843423) (lf 14161362986) (lf 1843423) (lf 1843423)) (lf 3293453)) (node (node (lf 15101075617) (lf 7084360451406527102992) (lf 15101075617) (lf 15101075617)) (node (lf 44535120453701) (lf 139650460008506) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257831) (lf 107761266884616) (lf 15638257831) (lf 15638257831)) (lf 3244351)))) (node (node (node (node (lf 1335435) (lf 3359055) (lf 1335435) (lf 1335435)) (node (lf 99517145063557) (lf 774706000279355420) (lf 99517145063557) (lf 99517145063557)) (node (lf 1044945627757707400) (lf 123159530176596) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449976939) (lf 90169349013516) (lf 7449976939) (lf 7449976939))) (node (node (lf 1138699) (lf 3359103) (lf 1138699) (lf 1138699)) (node (lf 130303739125901) (lf 1135009369000722460) (lf 130303739125901) (lf 130303739125901)) (node (lf 53331750412305) (lf 8265096210403906191418) (lf 53331750412305) (lf 53331750412305)) (node (lf 8389566549) (lf 134151156957232) (lf 8389566549) (lf 8389566549))) (node (node (lf 44531361898505) (lf 12483584058) (lf 44531361898505) (lf 44531361898505)) (node (lf 12819292339) (lf 9371783745845017919518) (lf 12819292339) (lf 12819292339)) (node (lf 761883) (lf 1004410478573158414) (lf 761883) (lf 761883)) (node (lf 16980599029) (lf 15570108464) (lf 16980599029) (lf 16980599029))) (node (node (lf 1777801) (lf 1008922871206674499) (lf 1777801) (lf 1777801)) (node (lf 175926223028272) (lf 100067101294636) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892581) (lf 15973638254) (lf 1892581) (lf 1892581)) (lf 3359007))) (node (node (node (lf 9463472261) (lf 3359067) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981061849222) (lf 900812289282998300) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59928820162635) (lf 9371783757939645825076) (lf 59928820162635) (lf 59928820162635)) (node (lf 13429788191944845590572) (lf 8560172032700990390284) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 24740957921293) (lf 900827137522073616) (lf 24740957921293) (lf 24740957921293)) (node (lf 11215908654132547092496) (lf 1008919572671741980) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 134704738771141) (lf 7822347334334842257472) (lf 134704738771141) (lf 134704738771141)) (node (lf 1103514964915290292) (lf 134151156957264) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 87970662170764) (lf 15033720928) (lf 87970662170764) (lf 87970662170764)) (node (lf 12953493673) (lf 105564391079976) (lf 12953493673) (lf 12953493673)) (node (lf 1728667) (lf 1728672) (lf 1728667) (lf 1728667)) (node (lf 17114783935) (lf 130855037943876) (lf 17114783935) (lf 17114783935))) (node (node (lf 1279072873654468628) (lf 837748699420655632) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 55531042086981) (lf 9371846803936382615596) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315726437) (lf 7231754255613330292744) (lf 7315726437) (lf 7315726437)) (lf 3195179))) (node (node (node (lf 9597689991) (lf 3342691) (lf 9597689991) (lf 9597689991)) (node (lf 15637749927) (lf 12885426204) (lf 15637749927) (lf 15637749927)) (node (lf 112713566560397) (lf 7084387493895012302902) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 127552879132686) (lf 1957999) (lf 1957999))) (node (node (lf 774698310208405636) (lf 112155286855708) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 133603213598867) (lf 8264898036627138740254) (lf 133603213598867) (lf 133603213598867)) (node (lf 974871) (lf 8265096221399022469198) (lf 974871) (lf 974871)) (node (lf 7852597337) (lf 11006509092) (lf 7852597337) (lf 7852597337))) (node (node (lf 83418980840616371454885892) (lf 954870335600754742) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 855786745484361882) (lf 7600878305864728363048) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101305045) (lf 1004407181514620964) (lf 15101305045) (lf 15101305045)) (lf 3260675)) (node (node (lf 8191075032088930599054) (lf 6715389541134645952528) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8412670172895966150788) (lf 112162400469046) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676901) (lf 747672308155727880) (lf 15906676901) (lf 15906676901)) (lf 3522869))) (node (node (node (lf 9740205152083120300036) (lf 3252619) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1053936882281627786) (lf 1135006070465789980) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 100949364644900102929465358) (lf 9371864823832450269238) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1958121) (lf 90170691289124) (lf 1958121) (lf 1958121))) (node (node (lf 87420906365063) (lf 1008898686447255592) (lf 87420906365063) (lf 87420906365063)) (node (lf 12148170901) (lf 123155906297886) (lf 12148170901) (lf 12148170901)) (node (lf 9076798002143725928598) (lf 1044957718224109576) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16980599027) (lf 127554489745446) (lf 16980599027) (lf 16980599027))) (node (node (lf 10671546515) (lf 918839888039215168) (lf 10671546515) (lf 10671546515)) (node (lf 69823216672799) (lf 8265006128515753967656) (lf 69823216672799) (lf 69823216672799)) (node (lf 1843297) (lf 1728560) (lf 1843297) (lf 1843297)) (lf 3326223)) (node (node (lf 352291) (lf 7084369458605781860368) (lf 352291) (lf 352291)) (node (lf 44535120437257) (lf 116561118134336) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781927) (lf 130851011411976) (lf 16577781927) (lf 16577781927)) (lf 3440961))))))
set_option maxRecDepth 524288 in
private def p33680 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1764113503b837e40ec82a50cd8afa43327b8c6ef1ee23d5a867c509094e1602866c3851ecd42863fd88031142214c3cf88512142073280cc4ad20311e9640387a4a19715842c647e5910e1f927b8cf7120fd432682081cca18f1bbc83c50c58ff6200c45088530f3e21440e6851f0b0541e61ba9079210140fe81f889ea18719dc2465097a12e1e7a860c7070e0a16ea843c4b10e0a1a4a3d1c7a3210e0e9285fc57b0e120e3c3a150bd8206123a85cc4ad217142ee1f084fea173159426550b7895a132a85ac3c9098d42ce0b9906aa16302e40e050af838242b605c8138a15712b426350a990a62142853d08b0b0542960d381bea1470fac27f50a189aa160a829c4ab20a5427e37a8718a13b0b0c796509b859e0d8a84cc66f0ce616ea848c5732121425e4508848a0ab15cc82a50958afa0e1c849c18503c142462c18849114241563cf889f20a9415e2ae9056a11f214c3cd81bea11b06c407d81de8fd3201c3f4508b87464226428908790a6200a82cd059105d421642490839142227a840c5730d9e0dd4397506382b2418a83fc5730d9e0dfc397507d871606147b3505786ee415a83dc72f20f3227c45087fb074541de0d686f520eb15d40b982c306f20d343f688970f420732839c6cf20b941c61f38422a0df3e3c38c506d912e2252835c57506de06b40e65069913220c425e506790963d6240ac82f112e2052832c7191f1e3d62418c8871061418e2ab90618956140c25e905f9f323d6282ec5730dde40f4397905b912a416644b88a2a0af15cc377903d112a225c3d088a320ab073426f872ea0a712f441888870f2e06fa828c7190b063e3e7c78894a09f149c38c504d8d2a1c62825c8530f45412644b8794a08f1b94822c85110a6222a821c3731ed241061d1879f207f22843fd503d8dde1c6281dc8a10f2540e60bc8f66887310e42a34fb98aee3ee281bc1b103c1084e01e8212a06b15941e484c89efb10dc7be503381563ef23d8c07b0f62223c3b445ff8c0217fc27f4ffd840a18047fe5017840a0d1c19684ff0c02405a818c5b10b6a0534173502f8b6a16a4031823aa05b011c073502b8156037a814c7d10f4d34462eb8d110c35409e31680ab053e0a02812c2b51fc33f843d440e98166151a072c0e5001a03a223ac5fd0c6611d411f50238c5a09f2183c209060d40862f086baa03f189480d501d82123f1603384fe86ab0d540ee8392860f05241838fc4a037029413850198abe132a80bc06f04754056057827e878f0ecc22783c6a027151c056845f01cd40467e887a6a01f0824180868b05c9203e423880ea01b11842348546a0170fa4211500988ca151a803c5f30b7540161f58026a0070ecc25b83c4818f028408c80c6a003144427f4fff8c8e16ea7fec06f04793e760278f9c90c721fc4314ffb836e06d4013477391221dca7fcc7c10eba3eda3abc75700113fde034827f0b5208fa7fac1b506c51d6e3ad80089fe718d42a34ff190fe21b27f7cfdd05790f7e1da846707bd3fb628884ca88bb118c22e85468fa3223c3e8487d8a8211c2354c6a902be1d9443e4feb8faa21fc3e0463f8c3e17ac31f859d10d2223c42b4fe9876a0f7a7f3c06f09fd3f967f0886a9fc701a411d4fe191221f2a438c237047200542d482828ecf1d9c4384fdf911e1ec23dac20300a21794115475d8eba1ed242fc59d0ece217a3dec3b700d6122c2fd83f28eb31ef43ac87c9056d18ae314862b0a8d3f763d8888f0f913f6e3e482b89fb31a2c35d47bf91221efa7ebc00b001a08ec2d4827e8faf18b413f42c7828a0b1a3b0c7610fad3f561da80510bca0f6a7e9c3b500a217941ee478f82ba1d963b2878e9fa3223c3de4fcf8f661f4e44887d2800f0804003805505920c4c11e4475802a09fa237c4750a5e11ba7e6c43308e13f2e1f5851908453f264378777908e1dda3bac7751f8f21fc4064fc58d160b9a7e1c20300a217941144fc190da1eae43f87aa90b71d7442d859c9f7f02bc7dec63304fd3eee3de888f10d13ee62af850f0b193ede0ff805b04650446450879e821f043c00a81109f6b0bcc6e34fb380b217b41194fb1816a151a7d7c0af0c5a0a0a7d6c6c90dd23eae1d38889910a221c3ff4819911221ec40c4fa98aee14542c64fa78aee12b428784fe9bbb092c1218ddc9f0715dc7c14f7f8af23dfa688c415081e13fa687cd0f1a2213fa7d2c63504fd3e8e386870b0b753e867b581e71f3f06c4013442587d20fac11f441f884a139c20f4f9d876a13142f083de9f3718c431785469f33212c7cbc897105d3e560de8831110e1e5a7c9c551037a16047c8c7951f1f225c4254f8d8852114a39bc57b09fe1cdc2a34f8b8a2a3e261f38f878c32108a7c2c57907ce3e0e217848e9f0315dc7bfc3e709253df61f38577091d3dee38187289ef310bc2354f778c660a0a7bac575035a1bec0e78f738e5e3dc63d18853115120a636c85ba9017069c1a6436190162244414435f86c215141af4f6f8c4618fa7b6c5eb0c4a19a27b5c17f035e079a7b4c575034a3d7a324c6490cae16ea7b3c1b303c13d9616183189ec713e42748f61813610827afc3731ead3d760d08f5b812a0d1a7acc56f0a06152c2c14f5782e607327aac54d094a114a056c0a9015a151a7a9c1fb042538867108035005e36fa710ce210056376a7a8c04701c1) (ReplayFast.packedGroup 6 0x45962f9861aa2c715e41f384fea11b15f484650cb8c7611ba834c6a720d13fc62bb90ca901b19047f8880ca2c3157485251578d4e455a8afc1a51ee141a6255855d20d1457641a889aa0d31c640ac90688dcf43fc373515981f603fc01351578aba2ec28aac17921b5160e2b78582a2a7025c0d084fb0845415636686e497871bd48284bbf912a1c625dec56108d52eee0f6907c977315dc0f69038976f1b24377855d0d42444438c4aed91061b82573c20320a91f862b787e093c7054485b46ff8e021bfc2dd49e18a6615143944817910e205a3cac64b13c10c5e59b831717461e543a2851913c51e76403879c93c7140428b8ae722ae278a573d15d1779278e8a98bb693c3190c2dd4795862e2e8c5df87450f2921460bc81e9012e06823cacb370e9e1e544f0856f0a16439442888531006278c5dd8bb315cd1e563a7879493c745541d1836f15d91e563ca89e19772440c5e147958ade142c872884b10a2225c429879510060ea42a882b322b2278c8aa89e0a2b305e40f48097034205448528ba0977f1d1459b8317174645648af8bbf176e440e2b99102a2bf2e8c18b8b370e9e45768ae8bb8a2071bec881515d9786183428686c90df60dc48adc6e91102227e4508573113e1cba8acc74522b22efc5db850b22a94566284915322af2ebc8aac551214f15bc1b890a68fab21fc3ea51538a1215bc5dd90e50c1a1b248a8d0450dd1453e37d857306f61b3c397514d8aa21bec0d3837d2123424426a84d31ee5452e37d837b21b945260608e18a28f142c37d837d212142f62be83e72179446636686e8881b183403a83bd081920be289882e902710a424b850b0ade18341de83e3080a11f440f8812a1df036401344bb895612ea829c0c103810c5e3a783168f4715d43d14fbda0921ff25e0c55b22312ed62ab9052976305648294ba582b206fa484c2f1037d0c5e18b8baa8ec700244238762905f1ad4484479f840e3ef2265c4ad0ace43ba18bc317174615d4872885110a6222c401884b112e20bc3ca850b0aa206940e387450f3e07e45e08bb306722cdc5d884ad0ace144c1d481bf02a2132c26486951f861bac306825504a22efc04b8dd88f3f1d1418b8b370f3e2e9419c8bb4a28b1a043944bb58aea439442888531116200c4258897105e1e5459b850b0aa206945d98bb1095a144c1d481bf056605444f184cb227e1a5404b86eb0c1a2efa5d9c3771b952e9659b87450f3e159c19c857521ca214442988031096225c417850b0aa22ec44efc37707451e7e2ba90e5109222843cf8f6910a2214c445850b034a2ed436483770dd2073c5d2860d01d60acc5d989df2287025c0a0513b817204f25e0c57521ca2124450879f22852ec65d8913b1781450e7b48b9ea28305440df4f578aea0dfc7ab513f834205f41a3513d817206f289dc4ab02b21a9425e50c387ce430a89cc519012e050c0a080a701ce012c0239137883a44d627d81a0862f1d3c18b483590a620d23c3c8070f0d207e450881ea2671c0c84d5131807e037a3ebc2070fad44be293851d037d1e0624f85510ade10a486c87810f06228443d881f109e11f42688580a1e712ac28381590d4a155c25e50b5895a42d286cc0c1093204b281ac4ad2069102e306850d00ea0f8c24e840a9fdb0dd41d14dcb8ade372a7dfc2b313b93bce1e5846e862f1d1418b4ba58ade2e92263c3cf098d3b4e25685670d6a3fb26f5c6d71f7e42fa575cdeb1de609147694909895a159c86c4317975e2e8c4848ae5166e15cc38181b306c60b0418b907d03d227745d582b30fc34394428885310060ea218bc31706ea2e7a18bcb370afa1b242b9903903d22eac28590e51092214445088530fc2200c44583a70dd20acc125831713bd2426484838b15c924261b5857312122bac6e5d08b21c924260d9836b0ae62cdc48481e91b9524260bc8573166e15f40ef89091b9727745d582b3174b43cc87249098ae61b2407f8b3712122eac11b850b21ca2144429880311160e9c374860d04aa092c5d280971b9544b632885690e5143262ba90c8a25712b486c5129822e0702888c6e5112b444444a512787464434892d06d0ff93efe384838d03663efc88f4f738ae63dca891d0ff0dc941ee2b9907aa2431bbc88e511f8afa06140d981e6a23b1a84828511b8ace1ca288cc0c10379445e2178546a22b142c7ac86a5208d43862b7854f0dde4382889c1590aae1a948295111912e220a887c79b10a6226a886c6f522171a8438c50d3a1a61b827b9cf7303994426298853306c5441e255869f0979441625686b5099541f62be907ca2071b241b8907a8f471e8c0e6503fa07e0e92880c513217142b607590aca12714cc2959092a1ff3e5c44150fd8116020401350fb8d4a1b9287cc6c920b941462b7850b0a9e41423f1c319069a1f8c3f6c8970fd943de45087e0a1eb420c4404839914220e427050b38da21b542dd504186e6410485950f3a1120e9a878c52720fd43be28984caa1db1a543724805900e2012875c8a7104b21ec41250e98ca211c27b8c57506fe3dc2873c6a10dc93d963668f64a1cb142c2a88582a1c715bc36686fb06f6438639790850b053efe7df8364a1bf0db41d150dd8586202a86dc57d071e3d9a86cc1690995435e2588546a1ab02b401350d389b6102a868c6ef20fd3ae61de8eb8a0ab)) (q (ReplayFast.packedGroup 6 0x48e6024822ca46f1b2437252358b4209fa919c5db2463189c2dd522f9086203c1e1522d859e48ae3848362a4531dd41e1522781de072a912c8110f5d488e2ee83daa44306c408281dea43f06940e6521d87e613fa90dc0ef234d20ce2a98f8d106612e2373c6e7097148663c98111103e477e8ef81caa42f16ac35d47f3869a1fcc44e5215a3fe484e7c88582a423222c8548582a41f1a2435d520d81de391a905c6510c960f6a904c0a701bd481e42b86e4a40b1c243a1520389f2108a900c3e70919461e824906d230d115e2918456a3ff06940df51fd885220f28fdc04b07b147e62a18470a3ef012c2f083dca3eb0f8c85044bb8a96140c25083bd097547ce034823ea3e3183488c51ef8c4220f2869c0750c1a434a8f6c4011bf147a62be84f909da47a28f5c2dd0d2547a63a181d90a8d479e367918ca3cb05b40e551e38bca3fa28f0c6cd22293a3e75e8e8f048e3a12427c825109d477e26e847ca3bb125c85051db86f206b48b951d987761a5485551d7908a199a8eac39103c1474e2a08728a3a3448c25e51cf80960f6a071c0a701c547367cb84bc880f205c20351cb8dae0e443a150a380ce428a8e4c6ef20fd471e37f8546a38b137c37251c38ab6412440d81bd0a4a114a8e0c04701bd46fe87986a5224546f6218846a85a71b4c1698692a1e304448418f57a1e23d5a8ddc695216d46e621a8671091946de451906d22a546d6320885910c146ce37786c90e590fe61fc86e08ebf12ac211841f07c20eec3af8f97097120560d981e685a3205425c418183020b428d0c0af0f3d41fe1bf91a120fd46c637d8f9b8d921cba4f1c69513c512267cd8489087546be1f3848ea35b0ef48cf51ab886611b28d4c6c921c1469e1f1847ca34b01141ec4fb3814e039a0c3c1871f65468e31d8682a34322a482581d0a33f152c34f8f59233b3e6425c519b8aa2160c0d288490222072a8ccc5450e8520ce40e8832a32f43dc7b2517b8a961a948bd519581d611fa25dc4bb1f2e464e4258580a30b46143a1519182fe009a8c7c6c9231b1bbc397518b83ca46260ef81b30729461e8978718a30b197c240518386d61cca168c2d1029d46062f083daa2ff43fc25c46c3885e123235ec6c30b461af2812d0251ea545f62e28f52a2f716047cc84bca2f305fc0a751778bfa08fa8bac7631085454e2ae909ea28f04d40468ddca1cb02ac07350cf80a2179411650c5822221242c350a1885211ea832c04f07b54186213863b08e1408e0a890b88083010402284c8a037061c7fbc06509fd3f5e0a884cc9f7f01342664fb38302009a5d8c55717613e862a790649f2715bc8624f758ade4282003c205000d37762be8fa0914315bc7c948978a32454a448c1ad228d1036282840c911f152c83048878a16438a442c37d1ee921fe2b790ce90f70abc7df42138ba2084a43cc55d207921de2b790e490e3081c4384873840e3fda435c2072045219e0fe901a878f17241e34475840e11d242ec2491bb90b1e10082c690a709347d94807840e3f5a0e7c575039d08be0fe822e8b0f15bc2c342cd84020b32164c20105910b2e10082ca846707f4119423183fa08c2138c1ff04e109be0ff826e84e707fc139427583fe09d21e1c3b307850f161d983c4842307ec108421783f6085a23ec57108f912f625584bc897312ac25c45858ade1612397c5730e5d074e2ba81d2839715d40e541d18aea0742398c5730e611cb62b9872c8e6b15cc39a44838ae2120a240c571090111ee2b8847a88ff15c423f421583f60852107c1fb041d1fce40387f28fbf201c3ef483f90a620fa3c2c8530f091e6e429879a8f1721fc3c5476d90fe1db2420c89110811d6e448875a8f5322443d44859912221aa40ec87b10391e0e43d878289c3221c2704857910e221241dc8971075206e44b881a8fb7225c3ed483d914220f23f5c8a10fd51fe63fc8878908f1fe443348118ff220423bec8470ef91dbe423876e8f1b21dc3c6459d911e16723abc88f0ead211644788728ef7223c3bd459d90ae1672421c85d0b39210642c859c8a532114294483f908614a241ec83f0a5120ee420852889c320f4270475f90761382004c75f001145ce0b981cd8aea07322c0c56f0b0142d62888565216945c60bc81e08e6715cc3994f5f8aea3d7a263c567098d214628c8850a06f15f481b50398afa40e280fc1ff203d405610390149fc708147f15033840e40ca7d7c2071f5d109610284249f4b081c7d24f77840e3dda116c203045908ae101822a87af0ed41eb43dd876a0f72349c4b10d25053e259814e844f080c1134229840608a2112c203044908f6102823c847f081411f427b840e09ea2c6c5770b1908ee102823a8473081411c4237840a08da267c4ad099d132625684c8899b12b4266443b877210ea1ecc3b507b10f6e1da83da891f15e424743f3876e0fca141c207050509f6103827c8503081c140427f840e09fa248c579092112362bc848c892715e424947438af61d0a173c20905cd0ba610482e885cb082417242e184120b82171c20905c507962be81e483bf15f40ef4f678afa3d9a0f0c57d03c1078e2be81e2a2df14547f8511f8716447a843c6d1210d409e10390269ed715f47b5516d82ee0682206c4a30819079e2be81e6a2d70fa427f5169885e11c28b3d0f50dc9131e25686b1098d) (ReplayFast.packedGroup 6 0x7440888849171e2db45af8db3859e0d9a5c7c4d3093e161a5b7c579171e2db424f8b6f16e6153c377925d0b092dbe2bc8b6d093e14dc29587290d6a2dbc285854b218a149c9444b8f8af214e429b852b09ca0d9c1678303060a1ca485b8db3171e2d945ca849f02e648fe281923f212e07426d9c6ef21c21354281907f16c135d62be8219159d0ad66a18219056a04dc4e887598af215f456780ef16850ad66bc80a505420a142bc857b26fa0e743ac811526ca0ad430e85970c4618943e68db30eba3edc6ba937f8bfa19e23accd7926fa0e7405282a104320a144e8811d1a02188c3ac8270a6fb0a8429b857b0aee14ac185937b8e521d529bcc8470f754dde2bd85770afa4dda9b2d36505694dde5a58acf168e453451a53758bfa3f8a9b9c035041d1dd62bc857d015e01a408940c9806e0f0c3ba80c8a6e300bc7a9536f80de01a4247536d8ea219729b5cfc10c814da605193678c4a0ae49b2c7bf04e14d8e02d85ed1fbb0ae47ee8232a6c3163c2cb8640a6bf20443b8535d814609c29adc51703ea3fc2862c0ef093e43140e7535987c6126c23e53578d160b929aac03f02624c0a9a9c67507da12329a8c565085e19341e9846aa38f15a48e3534f8832175c02283dca69b13ec20981a0a697142424d8580a5e3142497853498a12161a31fc5bf0c7d4d1e03492f6a68b213c23d53438a26022c0b381a0a11715448458582a68338ac76882991e414cfe13e828301560ab299ec0450bae10641ed533b8536012407352d18ace15a47f44ec58022007c06f4ddf89424b426ebcdd71bab094412582551ba9375e6eb8253048e377a6ebcec51bad4ce62f1830b0d7d4c8600780e09def3c4477082871e3d3a467708e3505263c7a6f9cdd31d2209147434de19be6094c1238de09be73bdc1228df2851f4ce49908e29051e387a990c29126414ce671b8ee3051a3c4a99bc10f00e14cd6123824b1da14cce00c801b21654c3e2ef930f04514cc678c8edb052a3cda997c043265b177c114532b8f0e2152994c1eb03c14c9e2f18226a64b08343efc6a50fbd4c8e76f8e3305263c72990c2991d9d4c7e0248224a63b0de4577531b9f2207028c9d04923251f7e8798159106e1f7c17d53198c6609f2762c24d1d894c5e8a88582a11f0bdc84787dca62b02b496d80dea227141c88953138bbe089a988c04702d54c3e008801321654c362ad80c5038507162fe91f2837706ec28f81c4a617142c2c153098a9a1602983c3891f3d04160838105004d4c160259303814e0382980c0ab01c14bfe102820304d54bf602684ce960b1b3458252fb809a014426452f9a2a2160297bc23f0daa17f43a152f587924a9a93cc1730d9a142c1bf9279248b49142c1431b83fa080418d52f38a2241c2978c54f0b014bbe2ed86baa5db1bbc37290f50e594bae00580e0a5d317fc11f52e78182128c09552e589f6060c24792e3886e009a970c6db0be6108a81ac51120694b7e288842287f70fec41c52dd8c0a1ba296dc047009613227cfd2c722b2078e96381e503c6060c7cf52d9811a020c013528780924a1a96bc0a702194b56867826aa5a702640a052d1877a152c7c6881b23254b3e2a0846a870b0e140d98362a59b06cc0f152cb87de040424752c98b621afa953c099254d474636491d0a4e33a8473582ed1d011fa68a787e924e14b1e0d7817f03c1223e353888ea56348941e15179835e45e20e9c37902e64ac40d687e72096074a239c65b08e52196307807b0ede2192962c1af0a8d4b0e01f80e088ff10a423f51bf8a0e46fa960d0f318454ad695892b523b54afe28a8f86a57b1a441725191830646428a5d14b0fda228c8a752bb8d9a1b2454952b98d3e448a95bc8570dd1448e89184b8a56305cc95852b5a0961f9a959c6a117854ac61bc8f64a55f153c93752ad8d9a49d2383c7070e854aae31e871aa5530a8c7d782aca54f186420f526f8d4249ba952c6a10d3e314a951c65305594a7694e92a525463c22952c287052638a2951c28d1c554a76768929d1d9d4a8614382951e254a7e1478f20a53b0a2470f529b8b561afa94cc04d252f178c1165295a52a2bc41be8bd8a52b0dec1bf8af2a527194c1525291809e3fa2947c51d0b054a368428580a51717d42f984fea4fb49f47585289a4ba1602943c5df054208b28e8c54b23a14a16352855323a14a0e8ae903ca2cf1a8437791670e5d411637290450b014a061b18fa506bd49fe006827e90670ef4419527d9d420bbc740527b853e1f5a91ac0ab246949e628f851d1ee549de13c85ba8fd31fa445552758a0e1a7c2aa91d0a4e71f7c446527186f63d92937d11122191efe3df87caa4db069c2ae81c09b8738246e181231c8549ae28588a0a4d315442859212a3ff15448ff526786e605cc7c983a2a4cb154443b8f9123fd490e921841aa4c71d9c3204fbb8c46171c3208fbb04e149863288f78a0b71bbc1be915320b61cba92fc6770d85497644f88489f333e648795067a092419a92dc56924b319442355257894a030445052558d3e1b92929c69f0e31494679981211e31493e8368718a49b012406f524b815e009a439c0af10e5492616b85baa48f02ac13f5245a1e22122921c0451fd149061dc8546a47f152c2c0523d8cee12327abc637016a09fa3f2c7e70fca412c4528f56a26706cc899523b8bbe))) (q (q (ReplayFast.packedGroup 6 0x36b46da804b07bd340e055827a99f71764679c04904512db609b81f896d70e745b54a1f88d6039a3bacda926fa4dfc3ba8d1b1a2a340c19c8b6d073a00e42bd85770afa0d0c50f83170ea92db61498d168eeb00e49be937f0eea0cdc6798d6f16d933ce27984f509ee13946a28d0f1abe066467d8cf31b5e360a679c24f1b051dd69bf937d0a7214dc6d583650eea350c01c8199068636046798d0d1b4e2cda6d5d37d1b554dfe9be839d0a7214dc17e83631ae30ce46b8537d873a15ec2be833907354dde193839aa6d317dc11c53678d0a0b2a808c39b06c5377e6868da79b4e35726d7c293166d36a66a1839d01d615dc2be81f9033204f26b8cd711b19369e1498d809b4b17dc19382389b13175430d48ff920223fc87e4d858a1a377a6acc5d904ce2766021822884c309844ec4d4d859e0e6a526c07b0ede1eb250fca1f06e6293267fc28926d133e667c824f1ab933c66788cff049e359a678c25119e126f61208d330486094469a89d91a9926de4db89bd139249e44e24cf59ab233d41298d849afb17dc11e4d758ca61ca2590cb25077a2c826b8c57b0afa35f46b88d7b1a47348c5954d719afa15ec2be8b1118ee35ae1be8c5e9a5f404410b49d98bee018c11e49d38c4609c2354cb6d1ae900e601c8daf1b02274c19c8d6b05d614e429b857b0aee15f429584e505fa0c2c18490b726ce0d8c4ec8d711b5234bc6c4824904961a140a28cfb1b4e4d3c6d2803b096e173457e8bf11846307c8a686a8a6cf15ec2be91049ad709042bd857d047208dc2fb806305fa35ac882c3ab073535ae29c85372209274e6c080391a6e09046b58239046e17dc03189d31ace33c612a8cf093a70904128824f13a535ae1208335064e35bc6b58d5f04a2093c6d3875919f54d962fe8238a52b0bf41b1529180d208da882c36313b233ec12a8da69ad72db48824d5799e635ac67a82451ab133ce6798243049233c2679ccf3049e355a882c57b0afa30146ba8d6f2209497657a8bfd01de27aa91fc61f0c8144167b68af506ea2bc27b6c37706fe2f6a5b6c57b0afa2db45fb837715e52db62bd857d06de0dc458149d98af615f44ec8b0316da2fa26d9c4791ed936be388857b0aee1d546b9c3af1a8535be29c8537213534de6ae8d81048635ba56cc0630475274e11c82370bee018c67f47a180c608da15dc7bf05751d6603183ad8bee08ea04fc09f075a355c1288d72875b092c1218d66813f35646c282471ad500e601c89d30f4236bc3ac89d1013e0eb415ac0b9027d027e01c80b90f42274c1d68daf0eb2274404f82b50285027e69d8285013e02bc1548d370cfa4d9c6a847598af215f408a8759021e2b626d7c33f13a52b661d68d128f43274c19f85390a6e2b641b182cf1b1a15f43d08acf06fe2cea5b5cb6b1a892b6e2848cac93a700e405c89d315b535f62be8d7d161f0ddc1ba8371161d35f62bd857d1af936ae2bd857d1b1a27646becb0306e62fa25b5c5770afa07e256dc57b0aee4a8c3aa49d396d614e429b8adb13a60d925c6c50924892b6e29b852b06160a743948ada96d708645b58b8d1b192dae2bd857d16d615ec2be8d7d15ae0df45c14d7d8af615f41b7837115c535ee1bf837b163135d62bd857d1a632fac57a837d180934a602c89da9a470de464b4d1f8b420a0a680c06319d717f411d4b918f521f2c15c4b8f814a09c25c6c57b0afa0e625b7c4030c1d1f362bc857d16dd0ade08a810e856b15e42be805f022500e614282b51b02343417580390f9a0a1415a8d811a1a0bac01c82b7073a15dc2be81f91a852d7e31282708f9b045415c44c5814e044a108c11501c100e60fd82850f9a1f243d58fd10426083c1088003005e00e42de85910b8a173c2e58b5f053e09c46bd8d291afa119c262929096bf2d7c6d74b8b80b6276a4e9c57b0afa274c1cd4b6f8262043a5b6c37917ed2dae5b48ad506ee2dd25afcd011a6236d46d584c5269d2d7602d823295b715ec2bb875495b34ddc59e49db8bde08ca4e9c9d3073127662be9294856b0ad46ae49d580b617b411949cb8af215ec442c63326fd1e862bd8b4a8adb02bc7bb42b5856a0a6c68642b5856a3432224c1a50aa206f221fc12113a10ad66c08d43043215e415a8b6f087e1e8422489cb0ada1b2444289d313aa036c0998b6b1a42125c5b649d38a7214dc6d949cb889249e43d044498af215ec5c889db01b604cc2248b8c8f4315e42be8adb1396036c099844915b115b62bc89d316be036c0998b5d0893125c690443f96de0ad41508d430432088c110856d0af615dc2be852b09ca2e6c56f89d901b604cc5c58a451a4633ac6908445087e11240d28d1f1fd21b245c78b6306fe45cc3d09049107606f43778151220a2e625c7c57d0aee2b7c2bd8b9b0a7214dc4428db316e12dbe15a82191aea2dbc5c791c98d9222125c7c1ad0af215ec2bb8b9b1722127c5c78b672392212408881cf06de0cd45c151c98af615dc5cd90c58a16161a5c7c57b0aee2e6c0d683790a1615ec2bb8b9b0af243145c84b6f843215e429c85370af615dc29584e516de2e6c5c88b75093e0d9c1b282cf06060c141b58b67216e05cc91f8b9696df0a8410c85390a6e15dc2958b6f16e20d9c167830516c61ca40b991c917312dbe15082190a7214dc5b7836b06ca2cf25b7c5790a7214dc5b784df0d9e) (ReplayFast.packedGroup 6 0x1aeaa09cc0128230dbc5f9540f80924f2290bc59f242d1fce3f9909ea81b16942db86baa81717fc11e54098b5a16dc36d93989a6f16dc2d983b91a6d501e34f8c56a80b029ca01c05f0211500604b8142a3c701448f153ff8d921bec1be915aa7fb0c249fdc04d04554fe602693d08293052417353f78d0e1aec2cf86daa7eb1a3c36d53f3846e08e403685fea7e3143c80c91810e394fbe0c384fea7db02d414153eb87d640029f4c203040e0a8a22dc37f17c9115622a851b08b54f9e9f3837d06f2322a9f3cca506fe31929f2c21905590bfe0a482ff05c94f8e2839106a7c31a2438753df8b4216c435d4da38dde368a9eec5a10b621ae29edc6f50dde2dd26d1cda3231d4f6634593b2a78f4f1c86853d7a0ee2dc29eac3eb08454f4e24b9308a7a3177c11653cf820205029e6c27706c94f2e31d82a8a793178c11553c78882228a8b3c6c922cd4f163068553077a45fa9e1d0f5231d4f06285854d0d4a46729dfcf8f213d4ef634f86a1185d4eee37a92aaa773088415653b786fa46c29dac3e7271511068368f970ab2141c34f84b9088220ea8cec4a1077a46742c053b38bc61aea220c4410e294b262d092c8a763178c394533b912a1b8a58fc37306de31a2587cb0f26762c7a9d7c3a321921ff4293906d22154eb6005800d02114eae28a9070a75344941d453a785620ea29d2c3772192149c83d44578a3a115a44fc6d907da3e9a3d1c6c906ee0e9c3d187fb0a4e227a9d1c371207e455a9d0c1112106073c2938f9aa73f184c30b90c0a73b1b343648c76a7374e6c350869f188d4e6e62586a519914e661db84af09fd4e5e2bd84ad0ace1bf4056539581a2035c013516d8a26058c8b6517f8a0e45fa9c9c2d5271d4e462d085a90c354e3e0bb814ea71b05ec0384e719e363c9425b8e70a26b139c89a4da987d601c26c8c0971b52364299dc36f26754e2e211841d2713175c7f4538780be00fc04e50fb8a32068404d834691c7141c87d48d591461fb41a6483b8956154c41d48d391c6239401342d191aa234c013407f85a2101203ec07d000201fa371c6e309a61baa9c2c6c90ab21a8482e517fa2fe1baa9c1c17b010e0682891c50d0aa60ef43529122a6ff0dc49bf53818d920ddc82e46d18dae1b44172537f8d92154c34f905c9dab1a8476a537d8ab20ef495c537786e20db454953638ae6420c41c85211f354d762c684e709d6123c9a6c54303bd4cee1b68371162d4cb61259362a653154492252ed8d924bb28e8c50b23a141d60d69074a0a7156c82951ad8a1246b2244c52f091141fe0b9907ea2f7142c8bd4fa18d4e3e826bdc3751af54b8e144935ca53f139c9a65299850e4a7a8cfc503233d48b61c6922ca0af069482b527b8dde4202924c179265148f6055933aa3ab02bc13d5133830a4752861c38b2265084e2bd90c283f707ec10943c7806e0f1a814c17920511c76287871ca46b0c3c94c44c78a22131a8abc6fb06e23e6a8a2c2d7210d44462838eca9b6b05646da50918dde0ddc8484d83869a1fc43f6904b1146360a866c49309220fbc971502983d64332800c4ad20013d8624d83e308f53bd608885750dea41ac0d684d91079122605884889dab1b24888903c9d97455c29390689bcb06cc2be87030ad2151a6ebc1b303bd36d62a58daf8a0648526d6c42926b136ae1b6891a9b5316b42d28d610c35368e451906d0e293666287855f21552ef61da83b9177936561da85b70b4a144c26490ab02d21aea69bc70f0a8d21766eb8d3710ba3b2c1278de49b230ed41db85190841360e0d68d7986fa1cbc0e6c4df039935ce1ab85469ae34cfc1524d6f8a320ed41db8d698c323d826b3c57b095e0edc696c6d71a59358e1da83b924b535861da83b71abf025c28c841c9abb0ee41db923c9a6f375c6f78ed5048a3bd2696c17d09fd349e4cd8993077a26a2687c6c92229343607e8437091d1c762af84c88e2f1c5c28e871c99fb377c3ba8cf19b02357c6bc44e59ae600e21efc04b0bba0f7a01ccd8109ca357401c8029174613946ef82871a2e1dd46bc44e58686139401c8fc30a560c24264830b00520ce46788d2d1b4612dc6c84cf596b618346354cf18af615dc2be8b879996331c592927918e126f6005800d0225214e4a289470b751ebe104820706cd1dd6055927a80530d0c014464b80b63f7227ac1fd10a5085681482ca805313d410a80291a1e0e743218301059e192c0cc89bd1a75192e1ce864b0a6e15ec2bb852b228a1d52325ccf119e9190e29c85370af615f49bb8362842b343c3ba80390a7214dc02482fd045248d41b3402980722cdc27a8d0f0eea0e7417584f30af615dc29584e50eaa35bc005802925b600fc02580471a2e1a04391842306220b3c11e85e90c86343410a87af108e36546cc860f08060ff467e46439ad2359c6938d611ac612dc1fe8b8689eb343c3ba839d007213cc27a857b0aee34dc0088013007e01240238d57166e1d5468b86430cfa1a04391864b0c0649241884d379a6e35be1ce857b0aee1d546b78d811a2e1dd401c86511aba0a1c8728d789a6f00e459b839d0af615dc3aa8d371adf0bf4184830b1add343e1ce857b0afa0e646874d6f807214dc29587290622192c1144d5f850e357268dc01101cd345e6ce8d81052a357268ac0492659343e1ce8d709a1b16f42e885cf0b96)) (q (ReplayFast.packedGroup 6 0x55e351902102ae29c2810c5590aea069469e90a30dea42ec28585831092212c824906d2042070285dc7490d462f4a851c1570d462f1a810c5591d8720f4221871a94ff137c95b46a38d4603c6078839d1f721d52351c1570e921a8c53f8ac90a1615342c18855100a51bc54f4a7f8d42511452e46a38e92055c2ad8a7f0d46372c75dc36f17e9334e2649021216d1a8e82181a5194632241b7944507461a8c7524a7f8e92055c2ad81a50d4229fca08850b0b06212c824906d03821c5c2258ea88f4b0944755415799a603c47dc87a502ae156475d8a7d0a16160c424908310462a0275dccd301e23ee43d281570ab2069475d909117ad3aeea438c5a99ab1b341b98173063a1ba41d3932d03a1334e3d28a590f4a055c2ac81a520861d245e9850b0b0621244258111103e41240e080b9018227945e2838d0dae481432f8677027e03ac0e584dd23ba2f3a629d10f03811e963d2839d18a631562bf875498a7055c53f87a501e23ee4a1047a582ae1a842ac87a50a16160c8288a7f1092212c426852706d6044440f904920da215c38b86e50d8a137c26d92050396197c33b80eb18a647745324c53838202e4060844b027e4762262c57b0e7a450ca0090a309891e960ab8a7f0f4a1d24a0e4b9781de10a490c81c08f4b055c07887490f492b1651a82b3137529fe350941b134a0e8a3d2c38d0dae481432f857b0d4212b433b867314d20694a238a7f0752144c0be8ac509fe30241f987bd0f4a01940a089f0958b250c49f817d067a4fac5a3823b05660abc19989f117560b6ca3f4a7f8ab212b43fd87fd103e412483681c10e2e112c289817d217642824d2c7ff13471354a1d415782ae1534285858310964124078926714d606946e581c106d60ddc05c80c118522f9c2bd84ad0dae48144f9851302fa500409f882d8f7a13fa0abc0f11f723092078c0f102ae1af46708bd081e303c40ab8ca118aa0dbc0d68ac50ab6410ca3894451d4a3214351c7fd063e41244848ea08d3705440d041578d7a055c34f8eb082af03c45ea85070d4a5104a3c8a9e81e303c40ab869b28ee2f44a288be28d3730840abc0f10d7a055c34f919f0a9a142c2c1884b20da519a0abd47b14fe03c435e86a5222a1b34a398a9081e320b40ab8c530d7a03c441681570d36410c0d285590d42521c60f8749190e335419e8b970c1a3afc3718ec111061a048248ec30896070234dc55915862acc53d850d1daa1d245634157905a03c46718cd3134a268c62a8ac50a1a1e3405ec55b034a1b241bb944d24860e8c83d869b0d4605bc0b887fb0ffa1ffc37c90832092215c39981bf03821ba42f58157017920b628380f10d7a448c34f882d034a3b2c82b9043176a05445e985170e9210f46278c35077a05f475d91a5034120b6891869f01e251f453a8a7d077a5184416908310461d24540547d8d3e154c28394511daa29a43a48a93156e0cf49e28a48a24703c4a3d9122817b02f48ba547b97aa51e628386a528f1448e55a8a7f1592448c364947a81e303c4a3e948118a7314ca43874918ad521e364837729071bbc83d548181e21af4670c6a11d6103c6a3e8ce318aa2b142ad80f10f1b1d2467340f1834a268c4d286c906ee51349d283a320f61a6c351816f02e21fec3fe86f921061e349d090490e6633840df866301e2055c8ba547da8fa52045e98749290552161bb8bd6a9071a7c52c905717ad5206a3e85071d9629a42a985071daa3b2c3a48a6ca8ff4e54a00547da8ea2f54283947915925134a3dc749159951e60d28bb0a8ef1af4a18839d0afe1d5436b838d1d7e481424b8677183151d63528bd4a8e70e742bf87550dae0e3475f9205092e19dc60e5471994251be1b783a2a8db0acc1d3546b8afe1a7c8cf8ebf088a1d5476186d7071a51a633e9204a8cf3afc2228716a4cf142c93354658cee51626b5c37f1ad5518e1de94608f470ddc3d15433885250caa30c5070aa612e2a2fc88d100a0e8aa2ec17b27d5511e33b8c1a8f471b243d184d5287d4a96a2392a518b145ae36c916aa8b70acc5a354598dae0e3490243d78bba0f5aa2bc69f27895156902903306c9514e15783a0a8a30dcc0b9941aa89f44d4246544d86ee1b249d283a309aa481c3ff544b8ab24aaaa24c60d0dcd511e17592a50d4a338a356c6b30d5a16eaa22c1ad06de510426a90c8a88710a40779432a8830dbc0d683a3219250ec3ff46e78a0e1b9a3c6c6c921064e843c68732a8533f54a1483daa87f3eac372543d89323e3290dcfa30a8d208e1bb918e8f4b14342ac80ef2436208c3d2943b90ae4712a1cc26d069d50de1dd8404a86b1a7c6d15433893211f20d5c1ab08b1486e251842924350c8e19184fea8631a8434f8bd0a033143c80c542f8a2a0f9c20e542d84460a92802c3b7200950ae1588baea853177415254078d42501aa13c50f25b64fc2921c6c92749476685089ec9f030f9c28a92432755209e42b88170dd6476420247a59042209c83687a52216149c0e5478d81d6197c7c041ab8776056e34a8d9880bb1864341400980ba06a40d580090f1a056a9ddc559277550961bb83731915508e27a80590f6150861bb8c269a9b0d9c6a683648dab1b543a1541f8d6242daa0ec37317c9506e2ac93ae8caf1ac432b8728a833506464a8377194950661b7837d199d505e2d394158b72) (q (ReplayFast.packedGroup 6 0xa6019804705d612d42568513058e0d0c0148b3b27e63a8474582fd04863a02163c2c70f1f05143c741a98c42142c4998855100a213442b884921ee04440d44319808e0bac310850b12662154402884d10ae212487b811114b606a6366837302e60c644908f5f063a1ba41d381d10d2e06a402d85ed04960b2c7e782329deb011c1758ef50c43410431050478672011a7f5c5a5004d3bd69338bd89d8300245344ebd8d6e0f4c2674ebb8d5e1a4a310c50b12662154402884b20da21243f581110a9e06b43104c7f86de422a63dc5c5042d0026a438008976b141c92a462186de1bd484f8ef520d60d3c0e783a5069a1c6c34b862102de0294164828b1fd5002602382eb1d762ed4004831b8672296a004c69f0aaa141c25585750d9a0dcc0b99055257249d444083b30076044487b88391ebe074418d8008976b145c7f880470a2e3aec283869f034a2ed40a88339208615543a48c7f18f6281406081c10f2e1e74418889d09721c5c2228ea898f70ce41a18b67278a31ec44b80970c0a4a7c20e83bb22fd3aee7dc8a671f72011c821833917c53ade1658593042d1e3e3c787d89d670ac41d24e9383821c5c05c90ca9c9302fc0e04d4980d2042266bc33704750f4696d80e080a70f4402092db25f6014a5f7c49523e92fb62858932979f15549f14b43838203c685681ca808f011c1ce80f10ea92b0630686e2953f0f2404b841e934b0acc1d440f1923a2694078891d8ac21202078c0f1008e521c60b486189da151a36fc555213d072606d8142808f07245ea874903921b7c02386f5286241445e946df808e1bd407881c90e922f342b28bd320a2144c52c8695216e1b760a89264808f011c0e48bc688f70dbc5e34047808e072436e40478e9211ec1c686d7240a19fc75a80470d7a3adc36f92a50fcf0e8c8448932808f0e3423d87490dae481475980f103922f3433f867d0cee2f4c5e7849b008e2f2a36ecbc520862962240c5170b1911ee0e480f106d60dcc3a48481178a1a5438486d7240a47ac5e98911122650c45e6865f0cee19f484c850b126642d42b28bcf07a621245e5846b07c6207c24d842708f512061b981c9178a1d241b581c901e21b5c9028bd3179a197c33b850b12662f3c424881f0dba12045e546dd9ec2148c828448186d61b5c902867f0cfa011c21fc6bd1d61011e4888511079240d42b2846b08de106c0238433080f058c80241c98e9210fc0e484070fce12042858dcb10c21b7454f81ad28de43243ff84df067a215c374860d148d12060788ca3168612040d6946f0a1a43243ff84df10ae1ba419e860d17311f9e21f81c91d75101e0e4843f288a2fd217bc4071099072621f874901e20bdc0e484812042372c36e43198d9a05cc18c46dda4ce2a42240cc8920862b2218cc3190fce42a4825891c83931a9434a838d0dae481432f86770cfe2fb461281c91b962b020e4c50d0aea30741f1849b1a924d2475e88490dba207c41c81c909012fb66058c15216a30825a1c69519b6335c85a92a485ef10fc3a4886105ee14345f68c8920422d0a5f6c37328be4152560ceb309362b0217bc74910c210fc07882f718492d0e1d187ff13463e4a17bc6d7071a481433b8c15183a126c75f82f70d79248682a888111160444854891d9ebe147c2c14861887e1d240788c0b184a30544308c2128f229aa430d03502a24994535443f8e921a84351944506e610fc48e88610a1a0daca0890511266148c37688490e86207c32f86771ec22fba3eec6bd0a8214c490783d30fb9247636286d718ca142c823893290c310fc07887490d425114351839d2826142c82889330de61bc4425884d10aa41b442b8805123a2484430492f8a8214c485a83c9241e1f762ed846a887f1d2435086a3087e14343ee892f0d8a1b9444590a91266507249ac5230a36442a499c54f0b0524be286837306d64814a0e865f0cee153c8288be10b06148c1f1849b26891f7607887490d425114351836b06e624cc36b92050cee19fc17b86bd1d7e3b0419e860d1686126c5a342f782fa1b5c902867d0ce619dc1fa857b095a144c27f8d6707e6006480d806f03420ccc19e815105820b7417b90990fba1f6c1e9879b110611bc37180b90c1a06ec51a443f81e21d2435094450d460dac1b98933073a071c21f8bdd125e4814a0e86770a16153c8288be10b06149c424884d0222215c21681cb01d603bc8a189e6925f146427e84f921f60d1c0ca8f86925b153c822443f8af60e7436b817d240a19dc33f892d0a320cf449786bd1aaa3afc74f8ec1098a405c0878e931c92092c21f492fa06a0f240ca841e925b24b44978c090a16153c82885830de61bc4425884d10aa41b442b880510c124ce5f68bdf0dae481449a89331826197c33b850b0a9e414460785830a461bcc37888491096213442a881f20da215c4028f6110c31c5c37186e5075216fc36588410b3a218443490bb8b7e183c1578640a08b142c82250a390ae1b8a810c37317cd26960788c148d471a841d187ff10ae10b49d7851f219110b626a91c48857269486441578af61b5c0be920509fe17ec1f9901b00de44d419981510582423a078c0f10d462f543a486a30ab2408453e850b0b06212442581110fd641b40ab81ad06de1bd477a906b23b6427c9dd834d069e10ac216816f0d2e0b247f5cfeb04e1) (ReplayFast.packedGroup 6 0x11062a881a5012e45040d040f1801203c4220921910724d6c6004839834a1a7c2aa892f1eb10fde28384ab0dc21b9c440888b107242a41fb8580925f467c42583bb209241b47494441801203c49ad844115520694663854f0a1624cc42590492162213442b8849022224bc6568d5518e205cc7af81cb16fa03ac04a813a9aab110400480f126b6331c554850b126624bc656884d10ae0ce49cd8ac1067a2df2497c84b209214640ab91e48dd71a84290c85720a91106078935b001215d43758441243215745fc850d125e35546248c730d422edc0b986cd20aa333c440888320da1c64290883907c20f8c92f8cc09aab24bc00480f10dd6110490c8bf90a1a15740d2893310960d1c82480952162050a497c00901e24d6c2208bf90aca144c1a18169216e300434a850d001224cc42690a30c1a2cfa220d03502ce05a422046eb81e24d6c0048c01001203c49ad851306720cf4497817d268611046aa850d215a1574499884b109a41b442b86eb0dc6183481e8b828dd70ce4375892ea15b1a5435090b918920544499884b209247fa80dc6550559110685a8a9f08821754a0a4d55925e0ce4078935b001232bc28586eb203524be0be9343067a0ce407885651b2a12b49ad8009272623645398a3d0a9e1a842208aa31582220c445906d2152427c9a58a95154e15e4217935126a63e8c2a3875fa5963fea220c5130aca12b481a83c9012e24bc0b1841d09e6401405683f9886642b2078c00917f603c46aa80090e92441c9ce8bff0a0e0fe49be90ae87f3141c34f939d0a2e15642ba80970ebe0694372888308821bbc283869f09564e742ba8c7720aa05cc44083f925711d7e283869f273a15d45428aaf02e643443af88a50c0a4762857caa3196631ac0d290aea20f03c428b87490ab23554004817d067a44dc19c9107235a14348bf913d0a1a4f1494f513d99962edc62351078ab2025c0d08151227a141c8839275106e1b243ce8aaf034a49560e1920f8172500289ec5591552332c0d2903d113650043cd913ca35b2a8c6568507203545fe5548a3d155e0ef430691638d921b9a89bcd5500120ce49cd50af8aea1bbc9e34d559f7203c265fc50d17f103c607893ba87f30eec41c83e1083903c628580f1001215d465f8d55154a31b465b81730d9a12ac34f919f1266212442690af1072215c1fc8ca89aab142c6aa8933226e42be4258f972092212408881a50a9e142c04b8519215e479407581510396441c0b98c70a26f142c499884d10ae153c5ff869f233a41546354d559552483c54280970d9a44da65fc50b01e2002465f8aa5196e3b2c19c8c42997f05f42a7850b00120ce435e939b126635545e1884b0eaa3e5c36b917f012e146475f81a122c6125c0a89107197d45fe8d6946b22fe3afa8d6cc93235a323a44bd16d004d176e2ee85db2155055e0a891fe81e3495444b800902ae03c46004b43834a2204441811120922d0a078c0090a1624cc424884b109a04448248857068e02545e4855d034a1a840e0842d01e11316350905482af495444b855d034a12b400481c728363124289817d0d420cf49a1943b0eaa1b5c1c692050cee13140ab543b96fe3124350855d192a3ac488693c911323a0442b86e304a23a62a0dd255112e1bac3aa529f97062edc5a8501b99662edc62046eb8a260cf40be84ad0012071c2bd86d709fe0f84375838d240a19dc33984c50f7a0fcc80d81408dd7144c2858933109a205c42b884b20da41242ae91ff02a247940d0941b00e61bac3068b51221a2da2375c6eb253e1022a0dcc8f221a310292ac0091802225c19c81a50012142c499884910962134088904910ae49540b986cd03961ba4075941b17f21834a1bc343167d506e2ae8097215d49562858933109a205c42b800918da144c1a1816916b6479463584a10c1a1bac374869509b650dc26651e59096412442481110aba069404b91dda15e068407591e4912f00249c98aa50a1624cc424884b109a207c83688570a9e142c44b8a730d42443482a8a95150a1b9492a84db0d8a0e34902865f0cee4774553489786860ce40b48a3d150a44647af8605112e2a8a9d7c55d275d4f8e2b28546a777002460053af8c7a1884887871aa727002455553458012300a95bd015027d4a7e1dd928f8d2a133292ac6c9155d490e1e7841ea3eb1b5c1c691f4a433002452f520f955246b455151f5a1324812891d123111544de28c854f0a1649d495c8151077644da8f8c8a523b3215c37051c5812a050a8bfc4a11959448e8548beca1971a7c5e150ad879211b27e2c06b1f8941ae868924f1145411e35782d2a0830fac0894fbd80be009a7afc50d23e13bd634f905486330e947de81c0856b0ad40e04009a08e0c640048be70d9205cc9d24ec1a51e3e6a63cc1b527252d863958a01873a1d5218cc319001224863a48c288c43156c06281c08633002418c8c24885700246124319a08e0c6443b884902223da40048be68633002453542c78aaa011e34f909e805310ac1d14009801200a482380470353410c5f240479d8200a6004839d208e1d542a78319034a142c499884b2092070405c92651dea011c17581a90c422154402884d10ae41b41d183a906d600a4163920517c61a7c8cf867d0e2e0eec237844f17bd0b1e36286e50dd20d0c34f8b6105661834500940118f1))))) (q (q (q (ReplayFast.packedGroup 6 0x142c6218c47094215341de8581109a0cf442b881716a218348e68404904f142c0b680f1104e24bc6368aa50e8a4ca465e492f904e15fc7e5850b02da12842a68581109621348248857125e4864078816d273a144c2858157a1da159c0ab52198a162abc9228a84a42305b42bf91ad1791209e078857f1f96142c0b6833d0e8a209c65e8b79154a1b2430691e58aa24c5a413c54d02da15fc7e580f10ace144c19e8745104e1b24250850b0b02213442b884b2092159c37490450c1a1a540ab8a3c904f142c2a684a10b02213442b8b830c1a1ba426d8826a3b3183437448278a1612842a68581109a144c4134fcb82da300449791ad23b2071c8d691e50a32025c1a392d30c323e248e280a71f96044a907caa9155e29cc35291d0a3cb1464285816d02fa4794552920b8aa2160c4259049088147962a680970a3205f40d081510a1606a42c1884b2092483c22451d982da476465951dda6522a8a8ecc6c902da32a4620850b01e247643648ca90a9a142c2b385131546160c425884d2092215c372869502af055c85b51d9995a4a140ac8aa2a133421c84c51d78c1a1bec26351cd89b61ba28d6c16d180205b40d4892f0a1646b49948c04a35b05b48bfc33917b5456e28585510b062124088915b2652476c64b515b98ee453462f513f82da300289ec17702c2068289bc16d17f1446e34a92369f2702640e44ce5a16e133c2888fd499171fb41a7469b8bba3fa21b9c497198906a652f816d9f260dcc0d480f1125e446c3a79043012a069489b90c9074605b426f8803215221dc6728c8b0a261a6c8835137a08606941bb9425186a154443b926528f221244258151190e0444824851323b9446e19e81a8a20f41ec64ecc9d07453e4e1a181a887f315a41fc4ec18eea1a0a741c5670d921c0c9b188810dca1a5485590b7009e482c394437381e23a0c07881a90e8a0cf41b94e8d8dca2a664408a9911153a0e3a78a689ba3475c4344d558ff21eea66ec4b30a8d0ad60a890a483530ad4078874f03522d1a15ac0f103520ad43a28bb3169533562649181216d0ad651a81a9835214343068cd5034a29fc1bb80f10e9e24bc6138cd5034a06a4306850d0aa221dc424884b109a044482488570dd2137c0e580eb056929fe53f83a299ab03c449781a90e9e29a466e860d0a1a2a1c5364a7fa19229fc3ff4a878d92131c374851d2421131e364915a87f7013411243f98ca23dea0d4c1a90e9e03c20d4c3f9150e0fec49784c703523352645d0431915131e6e88a69098e3552632c7fd0751131e1a380f1098e159c029822b012e45b428c913f02a23644381817d284231947ba8b9a98cb50842568c65064e0ca46ab93eb127e009c7fd80ad0a8e02c409d4dd1838e0ce4a12839b1d4931e60b08c7883530cf40d44d55983e51e45e94ce5990651e46184cd594d20fee543892f19aa21dc424811119ca355443b88490222069404b83fb039d35567b4837717d1339628c809702fa1b740d04cd599aa0dce1b98ce51a8b2f2c1d14ce5a4ce2a4a1b9c37306ee2a4a66accd50a32025c0be81a102a233946a286c91aa92f2e2858bca9aab296488a8a669a8b142c6aa8a81158e212c2a586a52399339666a8cdd1a8a0e9c66e833d01e2131c0be93430456364451a809722da12b40be833d0a32319467283270652355c9f54d458a161fec3ff88031f26420c42b90a909be1b942c186950a3a153485a8f9b157933961579401149623349ca4c659a8a31946e84cdd86ee29b266ac33901e220bc1a1811514b6142c0b9837324f23e4c6aa8a49074e212442682af022243dc42b8cd480a714640b3805298cb3a0c80b82451d192a1e5438c08981b450485b4a87950e29846068dca97971fec4018a99a10642a47604a87950e020404583f901e2319419c8a9902fa1b5c1c68a97240a15ec38184ad0ace144c6b384ff1ff617ec1f984850a8d2a1e4978cdd17962a1c93c8ab699bb0ce454c817d0a2606840a8926514c131965308bcb90ee21240888f6917b92a666038a6128f22f2a54bc209040a0cca1fcca9715320fe44978097220e31941b78519012e05f419c81a102a2440c1d18c5b0ffa5114a3c90490d2a339485290b50ab63372883d10315953196821836f035a146486483a302da1ff43ff81a12092215c0a890a5085a155c2ad8695190642d463e43f98a32025c54e8c6502fa0fe40d09419194a05447bac3a30d9241ec64ec7fd209244ba632ca9d208631921fcc57b034a25cc28c809701e205f436b8339034230ec0a89479193e159c8b69343200240149cb8f750ffa41240df855b07f232727bad41307452a6654b892f1532142c63f8c990a961534a2291030d2a2b1c85a8abc99330dbc0d68f7528dd2a6654c8c9910ee21240888f6917b13266550927915052a662858519012e05f464c81a102a2499455086c906ee445454d91070a3a15347cd8a99114a2a7c42b92dca20f0ddc285858310920fec9d04cd986e62f6264dcf69212e21da64cc339178d2c7e1bb8b1e952f03c43a28a971932142c63f9103156d32668818cd8952f326c64c8dcb152d326e1b78377193530361bb8c0ca1a31a5480c50af866e0712856c6ab23d5428e1248d289d270824103835e9aab21dc7ac8ac6925f1d1407848398d6a446a1fdc0eb02810fde1fb904507f62202078c0f12689) (ReplayFast.packedGroup 6 0x4d1c0c181e6a257144c895520b97562e7c9058ae4a53f18d4140528585863cba93dd0c5210a455a868c55d209241b48b090d1213d49d63c9889322c2454c868c15121a13e3e7c79152a49f123424883ef021149063cf80150475486e18593c885330a649a082931c6d0a6614c82951c5543a677190e9268148662ff921c863b1b3c18e52158c6a09f20b6c81f022205b2909c54d094a16128fec5710a9a47f28f0c1ed02f2462490950eb8dae1d0a39ac10323c207c42978533091e137627d81de83a307440e784dd09be1494293848321d61cd2909c17903da079287ac29d27a12ec60d38bb0974f2e9c3a790f51f722ea287ad0f50ea62e8a87acbad0d3e141c004937f15ca2e8483e90f5173d3d9e1b583711ece2e82908c62d2029483e28592aea41749e49055097a3b6425c5f6520b8e962eba903c551110d47ae2a88582a3cb1a7c82850f5a0aa43d493d4b1f86ee4e82587cb1f161d47860f8935c8913150c24442db836a0b6a25cc5030971477e36991eaa3bb04c49c351cd8a324e0a31bc63727d946b62569314a1a7143486950918a9e424247fc09511fd456e0bf92e4a27f153c43f5137886218e2844c54f277e24ca6bcc1ad2106044437d8d788fbf10bc38187af0ca242243ef87290bc210127b9c1731ee535260578d48a22f129c9a450ff8d0211ba398c527249e1ff20e6c11121061cc4399852703991b062f186c0a1d30a5c70f4e559c1a048c72a50d7896612c41724f738d9e3dca844c70d0ce221862bc842f10c21b0a2c3d0890b0d2a662858a98a1ab17e436d4fcb8c2a3f2a858c54f22193f2e30885ba816f10cc05b4f078caa11c421893ed05513a1625792409d0719dc4c44e078caa11c26f9ca0b093e32aa6d7cf4d1e2e0a2c7924cd9894e126c5074cb789621afa16dc2db271d284650a882f1421322e24d8bfc988f03ac09e4c338cb61ca2554cf8f0e352a9e1b786a295474ef464286a5186512e62a584b894e70dbc66c4a3d85620acc59b4989885e124217bc4ad0af210bc9a982f691b315e488b4829893e03bc40f81110a4e148c8ef481987aa13223efc579085e4d4c7bc864d0c8a074a3b2c765108515d6218827e881310bc90044058af24d4c0e941cb893e15342c088490222207c0e542f7a6a2486a0e9c5bb1f46435a0e5c42902db03bc8ef415787da124a078c0f102da10149ad856902ae322c0e58073012a074c62482f7032a4d6c5bf860d1556102466386a521e643fc3714409a6b62dfc30685690a2642e42648695077610241f18cc1085e0fda17bc09526b62dfc3068989131601cc06d80d302622aac5d190fd041a1f7c663851302c642e426486950776117c20483e107c6311a0e9c1d305ee072c0ab83f501e2101404585690ca20fdc237854107ba178439442f783960254645834703960654078816d080a055c0e580950a2601cc2b490b909921a5417b81d307ef15a487442f78776143421783f70812183451e8b7b0aa2126c17b934a88131434371881908110fde218842f0a6a0ed425683e107c6260c41441d3839602540ab850d01720fdc65b41cb880a4d6c89f81570a1a072c8e280b903a60fde0d285512636160a0e9cc8b03960cf40ab850d02da15d45428a7302e61b340e98aa90956152c35283f711c5074e0b68405028203ac0788c8b067a2a1453981d3152a05cc46c91c501b2034c6b181570a1a0fd4289916d0e8a009c557810106fe2a9c1f18e828397322c1a380f1080a19440ab850d0ad205b46d781a50aa2160c424884d0222207c42b8aa3027611c40758427085e072c9ac84df23b22dea551cdaf0aa2055c2868aa29b5f03c42028d630ca2322c0ab83f50ad205b40e38cb7027611bc23887b50a7614d421784330862044c005801900d601a441483dd0bae28f43068df299bb381c77682451e0d20a60be851307a613fc3698828996f03c42028d631916055c286856902da036c06980d90e8a29cc46c8a3d17460894557860d041a4ffc54a8703196e2a9c2bc842f2596009c7fd8cdc996f126c7424c8b880a4d6c8d64c47891e3302551c583109641240d290b08893154490a44419916228a0d4c551242611220abc15701e21014328935b02da06a43a28c0102da4e7407884050ad2142c2a8915b0b063dec4268695240d055e0ab840526b605b4078817d226e025c28c833d067206840a8844115462e8c3a28c47196e2dfc9928cc6996f1464285920a988f483c5554aa381b65002220c51902fa025c0d08151067210149ad816d1892311c2a58daf14e5055e078882f080a055c22092f5068d1106078816d080a055c3a2935b195e32cc635850b23b9055e0b6840501e215a4328817d26861d1465b86c90a264d6c2208605153e32bc2858aa30aa2160c425884d2092215c0ab444182da101407885690ca205f49a1851326b63f2c04b90b5079245b434a841d08d61b8c2198883200a41244c4844111b13f2e0b6840501e215a4328817d26861d1465b86c926b632bc28591e5154532de28989911966025c1e4916d083a11ac2199004880b10140b680f10e9e3002497c4f102f64352413c3ed09fd10160b68827080a48444978c6d23c232da497d211104e15fc7e5816d125d1016413857f1f9646b40b68405239a32dc5528f999f323d628e6c16d0afe46b47e58827080a24be9e08bfe880b)) (q (ReplayFast.packedGroup 6 0x514614280e4a89b07d4078544582d240620e6c377039948962a881a7017e4c6c2c243c58ba20f1491281faa5fb014497e544183f205e440a543da32213fa28dc50b0936146c9ac881f104a212445385810a3a3e6aa1dc49f24f5146e28586c90a46146c944543185662ce2955c55d255506ae3cc879d103a227438d87170a4606aa310c6210a4e512aa10c01501c1506e24e91a6a833156c060943ca82b159c2a35091834a4242887d10f10f1504e0d9817903d207826ebc17903d2375a419c50d0d3e20ca41fc6f509561a7c41f889b0dbd2e5e0d280c109322e5a21dc63108751e163c28802a80315a423952f78bc64bda764c1b30e120e3c1b248679fbe3f447db859710cd3376a008ec9049a3372a00c20b04a633729e1c6c90e654a8630686c914ed4a660188e208dab08e49b286d4a32f15941e4846aa07f155434f90f89fef1bbc81f8f9a96174a741518ba296133d9c58449a38412081c1b447ef82f2077a3f1c6f50d420b0c36687e30a3e442c937889309aa465a3f1c6cd069a1f8c4d187ee96132c2458540b1816204327b3c6a10d4a2cba70ace15022e3732408ca7315e20db4579407990221dc403c4b098d3e2c22696c57b1a593a560bd8ff6851b39fc74a828d1c292eaea18947518410de65f58af506f22f6a497c177125d238e36488e297532eac0fbc1f70e922eba5d3c377034a1bbc83d84df219107de5d381f7174607b457283770d921d3ca418bac974f2e9c7f887530e9213ac287874f17462ebc5d48bad00121b245728bb51ece4f0a5d3c749174e2eba767cecf25424a647844ecf9da23b8c1458ecea2bb1a7c8a9915d179d4ffe0d881dea7f71b248f893b6a7e3021c04993cd804e3fec9e653ed8ce2480290ec081012e063c90e4ba58aae2e929f5c1e922a94f3e0ce818d09fd405e80b93f2a78f05e40f68dd69b071bec0d6837d1b054f16306849b14ed235637d837b058623548a7480b8dea202a8d4c50b235108ee037823a8fe71bd43f950a78a16429a9dfc7630f894ef632685ba8083010466a53bb8abe01049f853b581aa037401351fd892e4c248fe8848a45f43ac36b937506653fe61d9922e8b373fe443342158b22166c10a8216a72f17dc7f14b8f8c462e3a9c9c44507fe0f0a9c6c47909514e1e275832b04794626752834b1d2d3ade3e087ab0faa3ada80bc32b202d3ff63e893149f831954237423d9ffa08f403684fe9e633f0410b49ed824211e44f64ee7a3120e6a76cc015001a0272739c29d1ab139b67408e9904863a2a179c2f31cda3b9c1788ed885e70bcc73982ef1cf50bce17982ed1e614e0e08d8e14a6fb05140ae53158d0a0b2297cc0a5203e1df607a877d0f894b763dd87c70466001413851cda60a4d5420e51ab830a43ac2a281e6a28707cc0d491389f1b175c30d4d918a32401401380870839357e027846c9903040c98a4c5180be4b5a5a1c1af03bd2c160bd81e901fe077a496c0970a3215941e4903500a610740b1900501a646aa450c017003a04320d4c34503e622846c881a902f605dca3f41a98352035c9c141a983e60d0404b81c90a3206840d4816b003a005c9da914307564b1c08948a1835207cc04b81c90a32169c00880231fd20d04450816b0341228604b851909f610723cbc6cd241d06a60f981a9068224442dc82070406169c10482a50ca61aec93e41a99ac207cc04b916d039214649c180d701a24e5480291cd02d20d149be81a90ace357c7ce8653037b0a943948f7b0e020a0a0d4c09703e645b49c19395067647340b4815101ae034480280b91f72072458281a9114229a40f98097039245b49c180b901ae03448029395239a05440b4833b160a06a44508fb9037a156c2ae8cda837b07cc04b9383017245b49ca91cd02a22c140d281c30f26207c0de84d103e6025c0e4916d270602e406b80d1200a4e548e6815102d20cec9e78b05035222847dc8c13183610a423e80eb228506f60f9809703924e0c05c916d272a47340a8816906762c1406b80d1200a06a445081f3067647340b48fb9012e07240de8c7d18a2336c0b986a10aba2d0c82a41bd834a025c0f993cf239a054405c8fb90ab606f43cb879910ae207460d81f31f7202e419d8097279e24b436685191f1a0eec96e8420925b025c28c8c811f1a0eec20e48a18a1624b40d288a0925b24b452d854d012e146436684231513181453bc50b25f124b655d8a7715121a84366892c83532c1404b81f322da4e0c9ca93cf0a3247340b480d701a240141a2815101723ee40e48141083a01a47ce93870a1606a4532849714c54e1e6128b4717a61a847828e0104923c92582c09703e645b49c19395279e14648e6816901ae0344802834506763ee425681c9270e2c1457f8afb092e2be2582c0970a32108c3028aff1602142c2a78581109a215c37486e30d422c129c3c57d01fe4fcc9c6538383e650029bec7b504561764210532b8a16466a096d213265604b2826d04d20314d8e5a382af17554d762e1840100fa4d7c1e153459f2245827f5c2031fd608aa9a0c043264b17641155317896612b40b5531582f242340ef8141035e43f28c9c5590182464c93652f7861e4fea5b7c5bf0bda2dba972c0af050520de8798159106e1e740dd50e9801a043214cc29921d14b4e03a84a31bf14abe0d98709217e46841b24183a5ee) (q (ReplayFast.packedGroup 6 0x15c4012801b0a164f4c42590492996231c2be847309ae14cc0d1883b11a620fc6ca44d789ae0e261c4924888e71bec37a88eb0e8e23a2226c9390b0e056c0f594b7118e23d4285948b27a505b62c3815b1272008400d847303d652dc085816d118e22c447788f50182126428691931b0a23dc41f88f282db004c010843d01c210a41da8529093203bc0b68e0d1cce212422680c111ba21fc4734529915e23042a888910e962312239c58712720ed4010801b0a5611cc0e3810b11ca230445f84971d7111ce295858702b624e428384ab0ea21d2ca5a8473115e23040d391fc88e752d425a843d0ad6154c28384ab08520d242b884af093211cc2be8d37034614a48fe879d11ce26bc060926c8a57161c0ad8939002600844708513120e1d443a58d95296a14ac29984d7296e231c68288b0920f24e4010801b038e042c47288af1182154428584971122160446288492992240608891db1171239624c920c91c3004c010843d01c2268447289ef092e452241fc58712720ed428985670992054446488b1093220fa464c15b0afa05e43a39409070e52e241fd4b7118e23d4060926a8b0f1d4c0ad44d7a12a1cba239c8c7116223bc90c88f685a309949fe415b89ae24ac49c815b0a3220fc16881a710ee15444258855209220140df90df02a2161c4af8d6108e5161e1da84c9099a159c34a8bc312d10b462858013004a008400d82d106da35bc6b088c9115e127c2c3946c907f056c28c83b5002600941db8021003620fc47382d10e9e52bc366841b11d2234c3028555120d20fe0ad83b5034e23842ab883f12ce0db46b78d6112022304159839f0ffa412482981c1132e02e405f846f0caa243a483c5070dea1a7c57648e191c220fe3a4883e91c3069c1da83b912ce26841b68d6f1ac2240446082b3073e1ff48249053132e159492c94cc82b712bc1db85191ade35846968907107e239c475874f18fe23a40ad88e0907f069c8818d6f1ac2241c2b889b30e9e31fca5789b5182e20fc4d449079216154485388c5120e243615987e0921722bca1d88ea912b10a44cb454b912a2ed2239c54b095e0edc0d38877214e432c4258855209220140e090df08e6231484f88b888e702e443b8855100a437c25783b7093e4894060890d2356242c239909f182d11ce1da83b91b5611ca8d5c4af076e26d484fc5191a5936ae2b48946921b0ed41dc896912ba500448647998aba45843ce889d213d1cbe0bc940889af24ac49c84d70e5e1e64467483f8aa610a441f415ba2ae228c83683b500260094010801b26fe156481e815b11a51e663cc8749235636aaa67c371207d36ae2db83490b661d3c3878577076a36ac2b08bbd28f61a040f894bd9d4e3aac1fe8ea8a3571d243a7855b085252d40d38571295e46ac4d4883f136946ae214857122ae228c41d893a8f331d243cc481d877a50623cccc7f0f32440c4cd479998fe22d40d390530f261e64841881d22ae5064693874f295d36ae8818c1698ff0ed400983b9004252f2397c4d71256440c3a4899289af24c4495893912861424a6788cf034e135c4a5850927a6212440f8dad01d62fbc32f872f235636ac284908a8e5f23b42848c7e89af4f4c42490830df60dc439784d723f9533e49c89430936533c49b85b30b6e16b42d28d6310a5533e37a854f25e2212c824906d0e3618ec46783b524da02e423789369f83036c7e047858f0a0e9aa66c5651b29532e0d39052a99312bc1db85131a59531e28985670991531632a9196a9871a7c5da889522a553060f88fb8a97f1c7491a8d98a3570e448d54aed8e3241b457654bd8ac211ac236865501bd52ee08681e6a63702fc98d519d8a064672a5cc021003607ac0bc810d03c952de0d681a7118d341608a8571087a10a42ad9053018203843c98d05107952d637d86f5136952ce3818e848dbf2ed434f888320da1b7aa58c51309913a162be81b31d0952be2af8d948fcb144c3f2534184ce4d02a56c53d0a6e13fa336c52b0a5a4a2a047c08f028519ae33585970cd952ae2b390aa9fff193c7ff54a98ff21f1a07ac61f01e9400e2e084012005529e131921aa94b05a481a54a38a16141c60f4db7823236da975c0a725d64b5a874c00b21d146de8c7869f236d4c2e37d8f9b210a4c2aa50c75317a5527e2868bb6a93b1834263549b9262126c49c54999bb209247635497a50209fc2d882e4a17b077c2a190bca92b108c20f83cd2009524e2a1846aa923478c135548fa916484a7c8c0c124263e440dd47e582d2133218ec1730fca0c72864c1a5219152360bc839503c1486606088328a0b4bec94b43e39fce486203fc505077a12541f1807ea58b12cc962548b9f22414aa44c0a7249d49862b49260a90f14c431c54838136107aa40c32726c951fe02783d885ef159417b4189832e062427f547d84724a4411b85ad0016078aa3dc021004a06e474254778b56186aa3ac55b172d42761b6909ca8e7493c0875013891e19e27dbc04b20251df62eb91ce84eb029423c877d04e91dfe2f6860f26f23eda07ac5ef08f203d433487f90efd01e602b80310b920ffc9c9811f00f151c64228668a8d7144c85554679d2e0a2c74c50038076400a97ec56525f94d9e0a29366a8c35144709d4611d313846a338e13050e3842a33c293051239f2a30ce1705123a5aa2fc5b10cb9) (ReplayFast.packedGroup 6 0x46cc45490a923d6233a4a3c8c91296004c1db83b9091a197c4988943116a142c4a784a5126e358c4a38933210a46ca4a7c931128623244a58013076e0ee4246865f127343143a88849128e420c8d949318e9e004c3a4894b0d920edc1dc848d0cbe16944a386ef2366228c4528f9720da215ca57893b0d3e155438a863b177a141c37089370c0a243c7c08930921f1a7ca31490b89fa4e1a1bcc81106f1241e1c792ae920307bc98348f780624d7247ac4a523251f7e2b487de9187142c543472f8aaa230a2a9c03d0e5d01fe2a9807e878b00f41e248f38a1e4eea478c5c9272523be2a6919c91d70a2c5c748e985e24d9a473c07325312396098940491c310d49f648dd84be369245bc70b116d00263888008891314ec24448d38086529a468c2a11a2923266ae8012918f3f8c2d49014918b1c24a2a47df9ac61f7a461c5072571230628691d8917f036c80d48b981323e1a45bc6d3215922c62af9426915f0ddc6b548ad833209aa096c4a5025922560608559209241b482981bb0a4e0544826484f834a392241dc17926863e7a414c03f2411206638591de8f13099490d472f8ba24ac40fd4713833a405a35cc04d061208922b8c3ab072914a602583df08ce4b7c91143b58b963d4a1a8c565103109c611382250b42003414041cb8b964dc20cdc519012606820b6cb290d3e2c920add0db09fa42fa012c7131096412442487eb034e42949369053006602ec05f80250c460d449be81451ffa1e22012c64110d221b47e8878b04e24df41a84021a23a30ba00dd2c705c23a8a009c5a50b5a16dc2d9815b10a600940b68173123600940ad88cf0396004c43b884b1f2e41242a8857f038e008400d8113033624ac848894a833706940e384af076e34b4294800903f2066c89d81c082db24e4012815b119e06940e5801310ee2124088884b209215442bf81c7095e0edc995922701d605b40fc892b2122070405c83b5129634b40cd813c855f0abc3f043b59256410c48d416d81e2002445e4013804a056c46781cb076a004c4c589af2086259c39789b306ee415c351869502da1f944ab4013927200940ad88cf0396071c2db80210b4a006ca5786b9289a042c009898f130e22f434f80ef1cd2126463f898080275134a57801313de51e482188b7067222e2009d44d295e145c00990430aba2e5c2b8899512ba1a7c6b39057182d15c6a268c7e802731fc0778013004203844cc8499018238320e5c025119e056c49c87530e960d040e585b30b6e16b42d28853034a07cc2b8940d122621dc4259049076a3e6488e86ef225e213c4d44571a81a15c44d789b312ae157437791110d42268481e8d53299a224c44a883c8397056c1a0874b0ea6233c01281c71272008400d810b039626bc460895701de20ea0e5c877109222b40e588c3224222da0e5c1a510ee212428581cb1052244c7cc911d133253344d348ad936a256446288292239213e2898fd690770bac350940d1cc505b60b689ae82b7056c3a8892a82b71d3c0128745128620ec012833902b520ee4a183b5107625644758f9924ca26a40a894c690770ddc6a2472f867253244ab9479134114a619c94c9129e43cc4c3415b923649e44a5402591da15f40bc815b0a52009428b8bbb2811009601289428a5323b441d815b91da00940ad89750e92056c0bc857d0a2e4e640f685b70b5a25e436d874f12ee52bc4b8858d21260dac81f402591da00940ad902912451146855830f0991009647685290afe20ec01287550763159ca594025804a3a1437694b3128e479449d40259076315449583b9095e37940128549107624e41d889370a1624e49e98849103e114448d911f01d636b428c893088a324e428593d310aa20147f643b1877212bc6f287110a160ec445689a9133623ac214849727a62124425884d103e206c7cb885721e62564861896d0d9a415437486990a32349c4c9845308a22fbc062863e804b20ec285857f0afa24e442780251352266c9e9884b1f2e15ac47590f3115e2562012c84f10761b242bf857d00260094010801b0ad622c4469872f2186445446848b1927621dc4258f9721e622c48618912916315f439748afa1861cba427c83b0afe0ee42578de50ea920fea2092cc90770e3c0d98021003605e49f594ba8e8f1a7c38b454b8d3e1b242a588788b0f0b94884452b9ac224c2269c4970a9a134c26d8581109e4282294c15b1245135e25b8e78889b05447c8438782a21a543cc416d8d3e26820adc8cf089a056c3a5816d12964534476416d82b605b422681f31ac216cc2db85ad0b4a135c1c390930ea23654a4d89311276214c978869f1f1d135e0ad874b09ae1b34364896c89af24e40b68d6102b611342a8874b1262126c285894b123611ce37d837b251111362c3894282db161c4a1816d02b61134467874b08e61d4447888f7299a432c47944738aa222444a5444d889a0eac0ad444da972056a0b6c587127205b428c844d035a11cc285854d1122072c9e988c51092359c480447391ce51d4460444d82da14642c3815b1272113445788b11182069c2be81eb1192142c26b88c30a661bd46ca91fd095627ba226c44d02da14640098021087a03842c3815b0b6e169423988e711ea03042be84d70a6623246ca86b9135e268434f8e1a88e711340b685190026008449c842902b6)))) (q (q (ReplayFast.packedGroup 6 0x1bf45f34315a13a2f9a164c6fd0e122fd2139c5450e7645c2136c7eb0ff508be37e8a6a841f093478f40cb9df23c64121824b04923b6c79a93411be9028e2e58f310c8100d65a5837f159d001e11780a305d6001c01a80cb041e1ea43e585cd05710856093902484030d247d740cb800e356a051c215000f032c05180071aee13b4277834304020a14136826e84030d0c11780071aee2cdc14e8d9b000e35dc1178343166e0a7429680cb01460bac29e82fd06161ca46958da11b3e361c6cb86850402187c2e38033095a17ac139869f11fa217c3c8937c84e7241431f426f852e366a136c5df04de08a440386028197255c05c826d04e608bc0518d9b19ee367c6c78297024600ac2e4844f059221b4437876d0eee032c002807684db08bc0038d77040e02e429d84b1095e14b4316826f053a39cc3098fcb1f8611b467b8d8f1b260ffc2238b84845f001c6bb824104da09241a5822f053a0c52117c34b04da1a04117434b84da090c6ad826d03fa028c05c8d2b1b36367c17e830b0c3e17bc1398d871b42363c34285c7096e0ecc421880f078d0c569978cf684db09b46b642c98c3e113c320426d84da0b242fb8d5b04a2365a164c26d04822b646ad824f19ed09b6136823119ee0c2c0038d7704da09bc695824104aa00cc05c8d9b1b42365c17e939704e6361c68c8d8f040205140508057076612dc3ab8809078d09ce29d84ad0a5a253a137c207096212bc31685df0b7509b62fb826d04aa365a136ccf70482001c6bb859f008608a425784b3040e018c0138277067221c2051cd2b04da001c6bb80b90146468433e82ac845f090c2cb40c784962752051c26d006a031c0518d5b050a0bac121820f0f521f2c68c81190571028e063826d006a001c6bb80b9014503ce006828281470a14319820705d612c42578d5b1ada0ab42fe85d30b7617a46cb80a30bba0c446d087ad1b1e0c8440790030472097467b40c7800e35dc0638d6d0bfa1e7c23a801519ad031e1368035018e090c6ad40c785d6356c68c805b02320284149820f166e1e9c3d683451fbe1dec3bb8ba3045e03cc82180c684db001c6bb8633040e09bc17e830b04e60b246c38da11a56365c6b68201028a00cc12585ed062a3464050805b16ba1ecc3e9875b11d223e41a4826c862b00cc103863304de365c25784ad096602bc8d0856d04420d2401388e900aa017c3ec8cf7101e1dbc091900300f624ec6c742c984ae5202139c30b05fa001c6bb82070c6609bc175853f0a7a0d8c2b682c91b0e36846958d971b1634641398d6c859318cc10384b1095e17f42dd8223263109ce0a28315049627547e7931484df12c425785f10bb216ea136c2192631085e08c932c842b0a4c6ad40a398f6085c2e78db0806b00d40198d24800f34ac0038289014600cc10a8d931b36049c311844b01961de433f87671b2e16fc32042158cfa001e69580070512028c17580331b0e0bf41808d9f1ab636845af85cf1a5d001e6958007006a0a2405181ff05d6051410a8b5f0f821f143d587d5041e085c12082510486164c2ca82c90ec60c4c02a8d6d1afa365a10ac007042a09cc1a58349051219ec105826d01720a8c59b833704dd19ee1218d6c84e708541a58d8b028a001c01a828905d6367c3ae93730cf61eb43b787770512028c0ff84ad064e5204139825d22ee33b4005805502461d8c03d80cb07660fd421e83d91a391d7612094808cf704641448b9126e517a625884af246508c612c8ad8800f0a2405182311ab619ec3128b5f0f821f143bb8289014607fc17584ad0616095c6958da1006605140038d8f23c610f406585cd824e364a003c6850faa0ecc2e6876310b617a4003467b842a0d2c12b8d8b2902367a118c2311ab5165e1258d64846308541a583490512028c175830b1a5635b46d081450eba0c4c98a87610f6e1f0c4e98b5f25c6366c6cf85970cf608c41258d968ebb35b414480a304de2d7c3e0875d214633dc4abc1991a7d09be6cf8d8b0e8215c210ac289014608546ad830b1a5609bc6d042158512028c1758035042a051469542738bfa42bc7f14215842a3adc139426f91d21d843e1826e929f11c48f1494b9fbe428a4a3c2652649250e27684e3084524ee1fa8fd28d37011434d49398b8a091c2f6860e8ba717c42e94937864e1e822e9c4b1095e174c91844a980ae047403d43c3807e12bc25980a71f790d861e18361095116de08f84450b6d24c62f78b8b1257355433442919e4238ac1488f0892473f5497b90aa923733746fc491389463ce2476c96522e9233e28c809b20e122d62bc84ed090e151a429c0af021120ae9598cba86b30d646b945b791e20ffc7e3882b271916ce3699006851b384414645a5836648aa295c8cf1262250c2d985b70b5a16944a788531ac624dc25284a10a5622d2467c8c9129624c44a189391256004c1db83b9091a197c24780eb0b6616dc2d685a5128e214c6b189370a9a142c36485811092420c58f93c322ae1cb447683751246149c081891b0762430c45a88cf1276244c0ac9256928f23244a589311286004c1db83b9091a197c4ab49399192252c00983b70772123432f89311286251c49c49578a9e142c94691b2928f251c49889430b6616dc2d685a5129e214c6b18937094214aa4a7c931128623244a5801307720edc246865f0a16) (ReplayFast.packedGroup 6 0x1f162a8926903811f0e28590548f7f2cec59e837b16951ede2b38f7a806b00d459d46eb8dd62b3a136c36d21ba09b41d146eb967a2cec38881c70f6e2914375904306822dfa3dbd09716751e4632087670f211bae3df86eb0f6d1efe3df8a3716aa2d345688b4f035a1f0c7b88b568f872d3456890430e9a2d423dfc7c30f7e2d6456a8a3b20862da42ae86a10e9a4f6c8358b748f7f1efc51c8ad30aba44344499083276e2d9c3a68aa716b51efe83b8a1d20ee1a8416181a70aba452c3f98ae306da1d3456b47b78f6e2d4a375c7bf0dd61f0e5b98ae1256a2d92375c50b0d4224cc844884d0dd62d623dfcad116aa2d3c84b8b4c8f6f2d8c5cc93d715bd1ece1ed84cc8f5b146483847a981e22bd23d3c6f323de1c6a3ccc619119d1e3e2aa86ef0d921a7c5df8bb48ef309fc7ab827d036e151a3bbc567283d136e36284db23091db62ae91868ec7366483290188b4b0e3c2d24761815e04323aec1db022517162e282531ea51d5e12687568eb715a423847578056508a16cc2d90d251c4e2b288d88e0b15948b446dd80b213d4201802d0f6119ee145811d11d61efc15c45e98d6e42da2e6d31d178914060d3855d18a6454a1c4d1891d4109ce904800b25ad00863a58020845f195406d8470808f4cec8a940218a02011c13981a7004217a42e68513045e212c3a483888b9b1bf437687490b9917a62ae87050dfa14c4886911111361e6c8b0815105e22ffa2e6d39b0b9a2f0c62445cd8b9a141c5d845cda23a331a1c4cbed189109ce02385010aba008438286fd0e121bb42988389186e1a8438c889b0f3620d48798c930b9a2c64139911d192909ce0f682728b9b15740d285e887131c245e380470a02157438286fd0e12151437685310b9a0e243a68b1d0d42069438c889b0f3620d48798c9f0bd3450417845cd8dda4472280c5010b99174e28586a122464152280ca59008e14049598a688b9f064c17945cd8e122972280c74d0042297a023c6fd14d6151402383890a01011e37e85cf0042011c2e68c0286970d2c19945cd8dfa1c24376874d067617322e7c6fd1602011c2e7833b24d21c1437e87090dda14c40d291ff174a05441788ca120ea32122e7c6fd0042011c38285311b6a332436e82f08b9b328c59990751911140601086fd180511ee007809c832f154443f40478dfa2f52010c6fd00422f5401087090a8a011c0cb873b22e207b452c8bd3178e2f14164c36d1b95065e02380210e92065c57786fd0dda06948218c3120a221dc55182c91095065e023802114de29f49338a22808f151402391330e12008437e87050a6207b40c982f117a62f1c8658bd0808f011c0108a58808f11ec2ae819706260084376850120921fb4836880b008e1c64852926d0b2f0514019878f26291406010884b10ee1d245e9447b8e1200845e341978e1200840cb42c98a2608ba0cbc47b15dd00861648021032e1bf438286ed0a621a8c35083a30ffa41b488585550aba064c0ce8cd30b9911d687e81a08593008439d8ea4804300840cb86fd0e121c1437685310592064c23a86a105e21af473d833d0a02173457e855d03da07a44f7911d193e165c5c945cd945a07b48288ac28a031c2437685551f42056428085cd0e9228ba2e6c1ed03d22a744e28597a21a0acc9d44501943a07b45224475832e1a841b787090e0a0b240c986fd0a620bc435e8e7b0a02056452e42c9832e002401082c90a8a44cc0cb8709144e15742a291330e121bb4885889b215221dc3a48b1c8593151401091330dfa1c24382853106de0b240a482f10d7a3d9c75842f18a26334a164c36f0a8a0084899817d0dae0dac37e839d0a7a14c42bd8333067a0b2475886bd0a26405a164c6951ece49f428987b5215500861b581970dfa1c2438285450dda14c417182c905e242740109171144a1a8482891110f322c5458981510a2e334a010c709032e1c14171836b05e24274376859708ea1734350802102b21e62010c021190511d637e87050a6211d22cbc7090b2d17365478fa11519165e0f688108b2b05e40f681e08b2705e40f344af80d24ba2178c4af0b2616542cb86fd0e0a14c4178459786d615148b845958e1220422c9c2c9032e1c242c98a2716361bb428390688b270dac2a29171032e1c2437681ed0a023e845f945018e122fc2257c4eb0a8a0dac25781e10e12065c28986ed0b16140454e8fa1153514062808ecb17e112be38481970592144c28086ed144e41a458d42c98e1229ca117c55d0dda14c4824906d037e278c38c4197832e1c241ce82c9045e0cf41c9422f859208bc38486fd0e0a14c45808bf506de3a94a3c8c2108eb0674178c19319a5065e164822f0dfa065c0ce819316021c1437e853128f211d20cbc57b0a7a1bf411782f10dfa065c38285311d323a2c25781951b9e09245a444af9cd6056423accd31841065e0cf8513032e3a646e78e6b1d1605641248b9485e30e7480b87130a26065c1a386bd06423a8473582f11d610c56151929d17590b26164831504e608bc0f4833d0dfa21dc42a880507520f1e4f983b385662d221a5c33d202d0c5637e874918490b2613986fd059207b461242c984e607a411785510e121bf413982c906d60d2c0ed870505c61bb45fa89f3034e0b0c86e8e570fe206643cd91291be10b26384870505c60b2437e83148697)) (q (ReplayFast.packedGroup 6 0x11d60bc81e9211a11d26bec17d069535d60bc81e91eb935ce0fa8fb89ad735ac4f74d6f8d2a408a6b5d48f0049359e8218be89acb12548d34d5d82ce0d426a9c8a11ed53516824906d209e414a69bc20d1c3932766938c1484db0db464e826c9a5f484c7c8948f1a4e212c0a88527077641b494787189a4f0304909948f1096149440d8f549a4b1a5485c4d1d80d6122c3b04c0d8a66068c60648cb9a1a232a68dc37117e13456028841e9a0b1ff41d14cfda19e3efa676c3cf0999339e1ce839518a63a921c3d035070e42d262ecc3f22a631725bfcb7f0b1929ce7e0916f14e533762b08e0699af03fc669c1f502f2423439a801319a52e4e04a88b9254e18645c94cd3a1fa009c0b288b499472d0c4654c9f8a6615146ba439fa6c60e7a629cc5317d1326e1ba8be498cb0acc5a54a1d834e1fb4a1c8a1c8d4f1a9c6324c878a56009a642d42b13e9320e0818dd698f727e4501914b1411315e1ce83751eda2bc211dc4ff0bfe08ea353c1590d4d31561b88bf298a70db45fb4c49872a3e7a25ed28309791a9e353876c986f19dc7bf4459896e1162619c1ed22a930be4678e969833039492f8272980f15848b44bd1a17e0e3c27e8814977f0e3c0d98368977b3a2474e824d1b992ece01f8ed901c121fe7bb856d10fd2ec615989cc972f0a944da82a8972b0a94a0782a897271094a484b8fa0de24ca5c5c36d13d12e1629f81de96ff14cc0ef4b758dd62e62447c159111d2dce9108107004d2da632a868296cf03fc0384b5f834e070241fc38f107d2d768818bf096af28945ff4b4da0c21c6a561c4350c7128965338ac3144a2d32599c25522312b0e599833b0e962b0a5a9d30105492d365f8875116660cec3a58341169a2f8c8a58bd0969f14ac7cf4b4d99ce321c3cb8c5696671d4c60f4b1380165082096c0c1025927562a0854306c5188683690490c41137633b84dc804b2d5c1898b4f02f22c4c4ea8c1116a62d341c886d7152e2a1c01289ee950f232454340258aa22ccc0128c20854f036c0f48143032a0a9a5adc0bf05620c625abc9d517c60b245898bfe8f230d3c1a686230f224df2153c6551f8207a442882a6969f27545898b4d169e1d1419c8b5696b314c42a0846c96af2f44599d2b31841009643b86f51786212c34e906d004a1c6a153cb33054d2d565d58eb096a71d145a64b4f97c62d343a282c9164a425c6644b4d8aa2308c8538bfe9667050c09f934f0ada1a0a589c74b13aa2c4c19d8b3296271d445898ce720a20d04a034b33a40e2f8a153cfd3054d2c7e0d38e488b2f212442587eb209241b42cb4b138df61bd46734aed875e3a924eac9d514cd2a9e0f4907c93ab27545f84a8783d23e7c04580d90285275660889d5154e2a1a56fc64527792b5e06e93b8950f2a1c5ff8afd20fa07a44f787e105660cf45a247d38d2a1f4a543ca8717fe2b5c56f8afd18424fac5f689ef10aa20141d482b306862d1256fcc2318422b448d44ad78ad219443a28f7b0d2a2f8c6118ad115321f0a543cad7150e2f8a56bcbff0e8a308c5688dca95ab2f8c8638c2095a72cc458990c7165d2b461ba8be2954f27546088ad102fa2ffc5698339034a154435e8819154e1b5ca2c838d152e197c46491f50cee19f443b88491096207c824906d17a2308460c893503823d8405c8ef3180d2b4e5ff87451766308a568cbff19362f8a561cbe324f2308a553cc2321223082551cfc10f6a22fa4eac33b13a92876824906d03821c6c05c93ca93ab28744ea4a879842174c5e84a1da052287457e4a739fa622fa512d02915f9287693c8be28cb316ec32c942c93c7034c87749d58e96308a491c3af1d31242605f81ba8f5b025c3d64597834e202c2ae915322c249b4484859688a3114449149d39a060a62228cfd508a1248e97d89232792339245ac51703da05e40d040b180d613b42a388b50161271694e82a3166d055e33a8156936b012499249b38412080c17949a989424d22465c10312b21cd40f481791bae13740ef81e50a86123c4d989a90756150c24789b325963ddc33b8ee7067a3fac46592930ea9232e3aa867d1d9e0c5c46549b381164d0c09d9311226926be4ac92d90281137608184910926150c26e49a98206009c8ad934d2595269e299836693431b3453b499b99fa2cda4ccc513032a01024bbc9771dbd265e34386da932b067c90e49938b4651da4c7c01312b215e4081947a9317234419f9286930f092c7f789d49303002c00a80e690cb01642f6886492f3139c274860292b30ee44ac49779e1e0a1c78e49759d0225c674b82871d310ede1db83b9091a004a4b6c26519f525a616a8ff492cf18cc33c49658e06485247ec0ab11f9257e8d08f57091d257693f82288c4b3bbc1438ef084eb016c312827492b30edc247801292af007c68d494f9e4a38ec1448f16927724ec12582491b8124ee6dc82551c4d24166dd8e23049a38b2148c291120a24ec1448e3692773c4c482c297051638a247ec03f01cd05ae256941480470044011816a91f305642ab8f9521e523a62898504919f09ec8ea887f8166077a438c42f26a514162b390cf0a0a52aa437c5052155217e5e3837b1789210e945861a9023007400780de901f178c91c480980860892403c129023a39523f9c30b264d1fc600e93208fb30d7c95e83648fa71c0c3e5c5691865) (q (ReplayFast.packedGroup 6 0x24fc29581b3237e307c3a28c250aba1a8426888811106207c8368d450eda24d46098c0905ee506c60d44d18d42054c8df8c1f0a26439c268850d1812026c7c4876d183620840c99433123927ee1d4896ba8b627c23c1c78302a62f940a98c2713e225ac3a28c2492d7054c36687ff10ae2ed460f8921128b0d0c5e949218ffe215c3fe81530d4213143b6850d1811226685c8fd48f072ea40a9878310031d14613478382a62f940bc8899102a03ac40087830ffe215c3fe81b302a61b3461387091346309429589f1168e2ed4a2d8f5f183e3024289876d0d2a1a8485a8bd318263b248a28c7921b209e40d58c1b1f9641c23b6c55d0eda35140a8891da06a304a44cc153071e309a41bc6510d051e4686187548f1b194c3db4785a2c249b48a9871b00661a743c8469982a6280231fc09b1f1511568d2947f1169054e3a78152863312dc22a41538632054c31f8ba70f1a0ce45ea463f8632054c5d38be72086054a22cc0c106ea155c28386c9287e3eb41d386990ff61ff48419049103642049e185270a4618fc22c8bc08a9707b448e44bd8a0e1a7c25e415386321cac3c6839d0a96054c0fa8b01128a2f5419c91e101fe334c41b92c682a7152c3c689f316022f5419c851703da3fc460a817902a63084283852b0f1a2f544a283190e560e745f391e106ea03ac8818bf518f20d0c1d98b491f5a1e143068605183a302c5b9809320e11e163c290d8906f31e41ca454b863220dc2a5815316b920de41b8bbb02a6152c57e48378dde054c41b907917c6533c5ec48378dde054c83c8be315e220c681f836b17711cc67d58f5e8633248439883190e920e746dd47318e920c64418878d0e6222644b5883726b6305c418878d13f6226c41a8bcf121e054419c8851189d27ee34f833918b925ae19c89fa91331e341ce839511321b3436f8bf69133281458b8c3512d607d48f092c719ad1cc6418869f0632141c3c688990e624154446880515a70e8c4fa8b0306d6504a44cc78d177620de19c8b0c8e63281458b8c3512d6375c63c8cd686331d2418c878d17ae410c19c8be886331d2461488310aae1a7c581851703da3fc460b80c10a022fdc3c68bb906d62f5c18c83a58686319218cc3190e620e92418c74902a6308a3c6c74f02a61e34a3c8831174e3082418c74902a61e34a3c8c228f1b1e3441b81530d9246fc4f7874f15fa145c0fa858d0a664d6c608859506d64e14610478d8e9e054c3c682eb0d7a20c40f68eb08f1b1a94350878c9063054c569855721e6444c41885271132442c59a4ad38e922cc241bc74f02a620dc36491bf22060bac35e8ad303da2b546708ca095a71b248df872b05d62c245978ad310f2227440283a905660cf456e4ad582a61b248df8bbb15a920de574874f05d6054c35e883702b21a9473d81931d6120de175883702a630440608b2d16362c242808b2e965b054c17586bd03da2d5241bcdc30aae43cc88988371062149c0608899182e442c6198b2c9b87054c57e81531866308a574c2eb02a615846e186c9237e145c2c6874f03da2c2459786ef10f2224c44c889d2106215c402872d0dc64e9c32f860516d22ba26e1c1531b86155c87991131062149c44c910b0e9e145c59a81ed1fe12cd63a48b349b87145c7f8874903da2cc2136d0df0ff61ffc87b885706da09b47b28151237610b26e0c7451605006e161801a9b7751344fa4db7a4ee0d920a9c74f02a520ee0f4883a9b630b245f1431d86fe0c72334c5ef0cd10ede1db90cc9b5b034c7e645b7806216da6cfc1332411242e278890a96df09345b74bbf8e122efa2e2c02f0b8920a609888289abb0c149ec48f1806223c2682c5131ab9122629a848895c719cc3378677002616ea0d5ce9327e103d62ac81aa80b7016c07a492f89ee24ba4e6cc55184d2256102947c90671254419484f8aba213a3f1c36d0fc51f466e18e15023a36da0a9c1531f710d462af850f055a0a9405583d082a7054c682835087c74014211435186a207b4580435182a60d440f686c90aba157c895869520ba0ce462b435182a6367c0f68d73139a054c6cf81ed0e921b24377907b0aba315c6d686a1207a227440283a905660cf456741538e9230a40f681530e920d421b7c68b05e10d465fb836f1605054e6d883391b6235cc3a489f502a60b361d4833d18c906de05683d082a71ffc42b87fd20da1f6c8248db102fa0c4c1a4855d03da52bc3a4855f0a1e15dc256839d17ae2254350910b182e1db438b86e30a4e1bc4379815102a618ec2df86051c920704320871d20320bc481a80b910d20f4ca0b921727be1a2c34391690fa206dc6be835107c60b341b58e95067a0bd43518de115c536c63a481ed1b622fa26dcd10317e936c68218b028e171c2c8234dada90a2bba498c479126106de0db843303a534161bb8f75074643240a887ff09aa406442b911a86df43441b78d049b57433ca5f4da585aa45e21a8c4ad206a0d441f993ee9b3f15740d2837720ae1bbc34a901902a240ea6cbc16305b536563288d919b0a465a6c5d17908e90c062898169225611d41809178958719c413c8ac2904f15e436c88269b0f0b746be4d85886640d41e481631b211ece3a2838f0a26169476489070da246847ab80af04fe003c0b18d530b424f7c90087b289070f842414d6588523592241c65f0905) (ReplayFast.packedGroup 6 0xb1e0a9910317e60b1c166815319362ea4364907b0a4e14741d187fd2092070405c87fb21064f0c32f9053103e148c0a983a525463c6413181231be90e9638181b30ca60e9408c8127182615a4430805d1836469c60443a59d3206640ed81179bd2045c72942c782a6326c1d18153193606c63fd9083231e309200dc01b058e06c40f483a502f21e0c19c8179074a06c40f48783055e0d0c59d82c9167906c62038339074a101c409828502f2216c010839123964c6433b867d1d9e0a4492682730362079a203c3a510ee21544028407102721dc42a8805274d101e1d18b8b13cd0e9643b8855100a071c1d2811527d62b4a1d2c813068621dc42a8805050a054c1ce84070749204e43b8855100a0abc1d482b113a11ede02c82338bde08cc6aa86668f674d0c44b42c780361db4163817927d607a43c1834303d2054c14293631d311e0e14288cf28ce30bc756856b9d320a1414382891d0248ec70b42c780360b1c2b5833902a627c43c181530e6e1ecc417815317ca2fcc60f836d034e155c5ad47b382a60ea43fe904917e649b4612456b8eda15ac00d478382a61e0a2b5c39d02a620fc39b828513e202fc4838e2b09f23062163c76d003615ac1634783817e27c22b5c1530e6e0a141ce8407067a15aa39bc2b113e115ae3a281530ad602fc1d487fd20921cdc61d926d18b11cde0a9856b10422f92378c0e50aca46b22b5c9f90f06280a203c02102f206cc3a2838f107e0d9448385a51eae13a427784f90da21cdc6a9925f0f6615aa163c76d0036054c1428021058e0b348e5867f263219f448e8ece859b0e741a342c780420e740d9838f134637ac1a34183880e214200dc01b03060b3416386f10f6e0ce429586d702f20e4454b855110ee212c8248b5f0172204c0f48f9f0116050a409c877109641b44f290b10e8a27ca3dbc877109641242a886f1214a054416482c71f2e142c0bc852b122e279c0f4885117ba1edc1a18b3b21160dac640883b03ca2a1c5f08db101d6204c5ef47b7873a2f146ba90f30a262f8a378c2c70f6e27a419c86f1178d1ede163887710aa2014426885713d22f6436687450f6d1bc648f852b10ee212c7cb8dcb21e61bc23dbc91f0a562fd41d18bb50de30dac41d8bf0858f22b437881a7291e0ce41648bdf124221dc42590490aa242940a882c920da0b1c5e187b717c51bc6378833911591bc6456874510ee213442b8bd90a161b3482a869510aa20145fa89a5176a0d0c37848ad90ee212c8248551115a2d7c3f08123024e25266fc894583323aa2490c74517cd22b645687e105660cf459e48ad8e8a2f645e384d18ba62fd2166c18300361344166833910b721dc4258f9713ea372c1b5852b12922f5c41d92c0859b0b3426847b78d2a4402268cc531b95060e00d81830f6e06cc1c587091346516436b8339154e41f488f887710aa20144258f9702f2519433f8013115a0ccc42d819d03320b748fa826d09a227ba456d459223e0cf49ba485b8716519400981b30e12268ca2c867f0dae0ce483e911f02f20ccc19e819d03320b748fa826d07520acca1890f316891ede1668aa713e90e9664283a8859b21dc42a88050599060e00d81830749134687989e483071d14268885b0e120e3c0d9818322aa4fac43b8855100a213442b850b13ba279c36686e9075218143db89d11666092c0cc8de290b7134442d87e105660d0c59d485b90ee2154402884d10ae142c3669055134a1a541a18b49176a1bc23dbc21911591bc65a2851302d21f9485c83bb1a4e2d02268d3eb22aa21dc42688570a1613444f3905513ca1a844f944d1869221dc4268857109641b42a8850b038e134448c8be7178a24548858dcb21ce1a8437986f107021b2c37187170fee16fc42d44d190ee213442b850b20aa1a545d585130326133485c84d10776174c64e44d1899a42e41dd8d2717990e9600d84d110ee215440281c715a60e943f044d189a21b7ea09836b1b95134643b8855100a0ea434c884d10ae142c642865317d22f5c3669055222a1a543db8c2280371a9c00d833902a6006c26881790dbe00841c886d723962a5c33b8013124207a441d92a5087d24860a98021239619f433f866f175235c419e891d8f6a25ac74c819d0332107c7908d7f1e3a3c6c6f48d2d00f21ef472946df82a632944e68c5b19d2157489344d189a21a9e0a9880089a30ce419e8153073a1d54a2c867f154e447ca32801303660e2c38489a320fa05e491782dd23ea06740cc826d13e22f4c6128c1f28b61a9a136c4ad1a5a490c3de401b82a62f9413681e909a2006c6738745123a437c3fe906d20921fec1b6815305d61b340f486df184a157437a8a1c8dbf1fac0d38bad1a8234f42ae86f524da3b0c36f491d82a62fca00dc1e902a624743a2839d072a32944e6801b18b524760a98bd3184a1f8c5f9426d89a209b43b648838d2a1f2c609426d84da1e160a98be484db1d14366826d05d6054c4f88c2517e6437c0d3836d0ff61ff43f5904920da414c36fc1a70aba1bd436f878484db054c5f2815311062f4c3668153237e2fcc60f85130ace09b2441c15317a6054c3c188218d9a46fc0a98c2517e6307c49090de8f0728243f18a1889a3054c26893eb184d1db60a98c2689a31e0c0a98be502f20e8c1b5881501d640e40a989fb0d9a309c4f8894502a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d0a0e6c343016105c600d8af0817b006c57980b1067202f4014887710aa201400d8c57074502f60588339005221dc42a8805109a215c285801b16061c241d183a906d61b545788acf1ebe44645998bb115ee092c04b8de2816302c419e81cd034a05c405e80b1005221dc42a8805109641242a8839d1b9651bc0e0836b06ee02e45fb8b3d004243ac15782b3174227a4337867d01e2066415492e50279073605e801b15de006c0148877109641b4424908315e6455c8588dc1160105c63f08028817b00a405e81cd02e21d14a428dca839b02c419e81710e8a00a443b884b2092154405e81a5038202e493281511b960ddca3c8c231696144c2b382af09922ebc3da92a282e302c419e80291b960dac058817d0d321b5c54b94590cfe054c1ce802110ee212c8248551017a06940e080b910aa20141d4884d10ae006c0b880f1033a066409e80eb245e4cac16e842d15c609b45d54171873a07e400483c6817b02f40b8874502e200a443b884b1f2e43cc426885720922124841850b00362c0c57e86c9246e144c2b386e90d2a42dc30282c702a22b940dd912f018a1cb457c865f106d05c600d8aef00360d240588313005221dc42a8805109a215c425906d1092207c2858dcb075205c439594590cbe5194580838115f624d488e90e70d421fdc3fa84d31ec21bcc36587170dc6218c42c90ba82e300a4285801b02e22edc580417180362c0a05ec01b15dd02c6014887710aa201405889df017a00a40588877109204447b48bc5005221dc42590490aa202c40d281c101720b3442688570a16006c0a9839d1b96408400490e703f2137c04a8c47233502c6014887710aa201400d83a318ae02c205ec0b10e8a359a058c01b1b82006c0148aef1602174c578402981620e7c05e904306ee0694364815320f60e8c9d291070052147437c86f70ff61ff426a816f02e207349d0904914fe07042e085eb0066028419c83a0817b0e7c05880bd06ee0694364815320f60e8c9d291070052147437c86f70ff61ff426a816f02e2054434a81cd2742412453f85eb0382170401980a109960e94a3c895512a245d21d2c99d133e45d21d0c96111d902f61bb8ba7034a054c4d589ad18b251e48648f750052338c26a81510d2a144c05e90b919b502c635380b106720e841cf40b181620e943b643b3812e108a1d2c01b02a60e941cf83b302a62324612815308b2504421544598aba069436b817d0af6054c1ce838d28b2519454b86730cfe2f4ca3c86a1183e12b42898d7d05820b7484791f502a20cf41908b47132a21743da85e3099910ae3518bd287670e740fc800914310e961cf8153283a410c61886a319110e868218784873f054c00d8afe836318147b140b182a6200400d8153073a04540fc842b15fd006e00d81b101610ca62b4865124c210248b491f70e5106c60d883290aa2429c6e5837506722f620d8c3290e56054c1ce81b11b960dac1ba94130f22279a0d8c7e106520acc6e583a521860d0c0d843298aa2429c1948bc7065221dc42688570a1648dc34a86c9109641242a88dcb237e2edc1b58d1b1b72144c2b38c0d216e064c8b8432986522a9c19e839f167224344f2439f90ee213442b850b246e1a5442a88050d9246fc5db83a9073e27444f789f30ace0b1c43d439f921a0ecc51e878d16890ca6194887710aa20142a890a71fda2f62194c87710aa201436f83291fda0ea415889e6865321dc42688570a1648dc34a86c91b960dd45cf8bc5237e2edc568878d17cd0b1e3298f7a83630dd459d40b18036054c058828503620b1c5538c5517e6455c455880507420cf49b142c783621cac2be8153073a1cdc9d18bf30f22054c39b89f127462fcc05f82850d922f4c8df83a9183e1ff4289906d058e0cf438185670a0a2d1c8d68d3683630a140a98c9b03622f945f9914b22ae2f4c4558343100a0e7a0d8c15319360a140bc81b3036231e419481e9211a101c582893f17ca009c0b2834303364d8c5a38731181106c60d981530d9205e41ce832903d242342038b05127e2f4c8df81b08653054c64d873707421fec8418f9b0a4e14745ad89f08163006c19483390161101e009810312b102c619480b10e5605e40a9839d1936101c1ca852b175224fc5f989f110761bec8ab81e9211a307c45581e5258e3e7c87e8507100a0d0c11084c707422d1c9488dd4880f0ca4058817902a606cc63c852b175224fc4f881e9211a375c5828343004e2d1c94882211cd90ca605886c902f215f40a9840708b214ac49f8bd317e627c48df915703d2423460f88a5095a144c9a1883b10ae0cf41948b4709fe23040c18c0888b3054c20380b10e560e741ca8c7b03d245c40d18be517a623545f944078162054c2038aa713e1101e0d980b10d9205e40a9839d0a5624fc5e989f1237e07a48468b050363307c7ad87b2816306c4058815322060e948618bf2816306c419e91030362054c2038bf302a6045436481790afa06cc88f870307160d8c5e991bf183e12b4289856701620c9427f440782a604544b583a90ffa41b4163c15317a63094350887883630b1c1a181b0874b054c5b041b1858e054c08a896b036220bc0a9811512d606c464d8be5073a0c5c0a9811512d60e9c3fd90831f361bb48c787ff10ae054c4a0893d183e141c22c8883246d06c664d81b1074d) (ReplayFast.packedGroup 6 0x49c6fc4737900e36f408c8dc48e63187c498472d8496378a38ccda11b1e12dc69546f9823a373a379c6f31bb2095477046f384a2093c6fd46eda932093c1218de28dbf3a0414a8eac8dab0d6468141cb8b964dac0e546cf87ea0f6a365c129023a3972363c11502111a9e2f7892b1a5116567f085948d3b0a6c81946998c46498c96e43b58242192c15c8fe526c1000612182950b9648fc434886d1fbe1eac4ed800107691a5e27a937916dd19a603487608c6b0cb427f4553888a154a304c5ed0c1e211c96e45eba14635543344595823a0ae2064c32d27e5028605080c8806f00dc09384472452033a064c11b07fa03222b9c0cf1f9248fa064c4470b8603222abc5dd239d141612093968a030264953861925a90dfea128ccf06fe31ca26fcfdf1fb50dd626f937715420dd454144df952a2abc1bd8a84897b297c52e836d14b5116e52f845994ba0dc453643a98c6a4b92077c9bb01de29921c0cabd077a2ada18ac62d0c6e03a414143138d3e4cea17dc6371fe508360788b28839b2c8459140e5850a3dec394929f1d9d02fea338eac817b0a4c7404033817e2f4c072833b017a00cc07280bf08b20e0414281cd0d920d148df8313144a0834289839f07560c5476d93e705f50e7e9938cfd04490c56289857d02f2502441d431396e2452c5b140bd81ca1d44072833b01ca02fc22c8381050a40a418a839f144a0c4c1d5834508b638bc98f8edb041a02f45cc43a58b46517a1cfc55702b20e7c36791be873f12f4644431388b202fc072803320520c541c080c5062602e414284ad0aca06ec1cf8e93050a15940dd94cd1a0a07cc0a1929d027e063c040819510e602bc7fd836f029e39b447f439f81720a146d3929d1eae0d62189ccdb062631f2019c0e50ea200ca18ac0bf15fd0bee58e914b162900ce05f803313e1057610682fa806702fc6128381017e11640ae80328377144c867886e82bb0c545e940f5885e1d7c46c40e582ba02fe3a98459070206ec3a7944d003602fc072939b0d7a1402072c285017e03940e0801b1b563ee41cf8e1f1c660e946258c4301ea213a1d2c01b041a0c5465d8b8128ea128c661879919610c5635083a4817f069400d831527361af405f83a9222627ba05fc285003602fc71d8811262239ec1d28c4b02b233221d2d10f109d0c5628b8ff10ac20a142bb8dab1a0a0e7c18a86f101be02ac3ee8d9908ce3b3a18ac0bf050a006c6848e1f1c660e9418a8c4b041a2e0218ac3151986127465886190792520a18ad169085e19f418a921109210e960d285730aba1bbc42787930f3a20f444e8b4c873f069400d83a9142a3dc41d0839f074a281a0ddc45907021d3c0dd41c18036137a0ddc1bb00364e6c35e81c11d611406142801b01ca38ec26fc0bf018a28320e0c01b03da2c1c5949111164906ee7dc801b03da07d44e780bf0e9e006c583855f1652157437780bd0d42140438c836b1632226c3cd81bb038205440d1836f05e24064344836281eb18f407a4459984e1d4c058438188b200cc1c0833b184e116c26cc3ab15d90dbe289836f216d11661c0815c8857036c09f43818e9e0e021e3c37f1ee50ea6a2689f6836f12b40db43a380362ff21c0c0330ea605c400d83810162300c00d83a307524e6c43c889311361e6c0d2801b174a35e464943a9803635cc1d48a0706fa02f21d4c1a500360e84350887911361e6c7dc90531922006c36486a1293e416c0c99035191d0e8e00d83a307524e6c43c889b106a43cca2689ee8753006c6b989ea8747069400d83a307524e6c43c889b0f36414c5d28c1087533ee41d2c4ad0a2e15dc2af80bd06d6064c17890190d0e361a1d1c01b034a0e8c9cd887911361e6c5d28bfe8747006c5d18655022a31fc68283a3216a505c6c843a3803632fc5db40478c1a011a1d0cd7924e90e7ea2689fe870302c400d8c03034a006c7b88bda86270dfc05e42cd9f4636da164c01b17fd0abe00d8c02806700cc3a880330e9e05720e6c97312c626c48a5895282df1b248df4033806605bc19d815c82df05bc19d817180362f220b7c33b00362bd400d8c03016207b428b80bd06d6424c2c64033806605bc5f28c2717a6452c5f9416f82de00cc8148afe82df00cc0aec01b180100ce019875302b902f635080bc82bb006c0ae8b1116322cac8a58b0682bb0e5400d8595034630145ed8beb11aa2f220a9c6a115dd02f62ae90f88163006c60240338ea600cc00d8d731792300c8888bfe80671d4c019801b15e900ce00d854b17720dac0198c2d13fe31b463a8c770ab61a8437780bd1f3500ce5dc836b0a9602c400d8bfb1792300c602855b0d4200ca05ecd45114502c600d8a1513ee285c2ae86a120e500ce6a288a323cd00a6298912a803702c41a1801b067202c200dc02910ee212408880bd1ed22154402801b17ce1d144ef8be8803700a443b8849022202f47b48b3b122a06944268857109641b482485510ade49940e08033003612ac5da869f0e8e467c3d386cb0d8e1b8c2df844f0c1a3fe200dc02910ee212408880bd1ed22cec0d2850b109641242a881c10162499401980b90036054c1ce800903f2246448a82eb109a215c836856f033204f4075932b09b2137c0b7842d0f4e1ba40ae86970d3a18243b240bd81620ce401480bd059205c205ec1cd017909b69cf861715c6)) (q (ReplayFast.packedGroup 6 0x15442bf8343226a1c6c46a849526122124841831918e2453c66543198afe006c24a850b2612212c40d9049273a15448228695034e0c4c64f89e1174618ec98680c5063123566548c6d196a32f424d84728e37040c2474407867207a41a484d1003610f4012840709ba1d1426883430627154400d831318ea32c45c08cc30e271b349e2431380361bd4a6183130d9a33d2203c1e902f228cc1ca84070a863e7c06c83f70e3623520c1c83b030628f445c83270e25058604b88510a3205e40f4908d068605940b0833914e52aa64bd84bb12fd2a8601181e914660e542998543035e3e7c9888d5e952f13440b842b5a0920ad481a4a87803631144d58c6e9507006c2688bf894ff16044258f9721e62f22539c7131479293662690e3185910860d384d1003610846b58159179110965a982ac884315440df90671ad5013e12f842525d210840279316947b009c8028b66946707a4a464955820642f2268c74b09a1217e0ac917a8df71bbc4aa44d1867640a43a883410df6217c3a884d08df70d0419d87512052221c3a886fa90bf30fc63485d3194d134651984d1187a217c8d44a3398ce4484615488797ae30a42e98be88df7154437d88872616217c88e8be68e2715f49488b8527e5198602480e089c308742dd43e5895a1c4a0bac66122ea05d41f284e092ab255443b48cb946613ec0bf88ca9467040c8468ca28fb3525c3ec4a3186123392517c407117928b63288729242a0a4250ec5a10446193c6b849bf8e9630a2096c0c1094a142c0968b33025525564aa884a907b157441e493b8a9e26fa020c51300811b0e2b086c28aeb10cc2ba43b9877224ea482cd63120911462af84508e1b1c3456143b38a320eca504c753289925ae512896a91d320bc474490b89ee242a2abc4670aad281e19e8b92940b020c8a3493b9a0a3612482cd051b292196126886490f33ee453947ed92762412312c6251d8d1b7612686dc8e372f6c5f58395180a07941bd80eb0206146c5fe434f8caa036c3fa40bb834e15741bd86ef229e228c82487ed20da414c936834f10f21c6c05d8fba940731cc00d8a8e940328cc00d8b2a93bb05a428990890d2a42e44ee49d193a20dec870408f81ae023a4fdc49f196927e633c868293eb334400d8acc93e74d1449949e78a161bd44f390cb0d2a27424f4c50315b525be1048207177e25ba4f3c54f171d279629590c0833705e48bc819b16e5277e3a0868293bb2fec47a881293b70eb434149d1950a27fc63888f502d2144c85c8c6c939f129c2528ca88c7b28b49338a8c88af2aac0048a2e81872fb4425881b0a9e18f406184a508ae26fa03fc60d00fd273631e80c50aba1604425881b20da115c95549ad82d226b24e1c55d26362fb24dfcaa917d926c62888cec935b159475e49ab8d9a46fa4d2c59f253520f637a81a7107907060e08ba29347006c5fd4041832201023fec7fd274d267e0d68a9492432ca400d8a30915f2c3c457406580ca3e0a1a7c6fb069d1b0e8b4867d0d851ff649087fc933b05849c7497380362972479c5770e3a23cc208900092d72c9400d8a2c92c7281c00d89be92c3282c00d89c292b3278c2374915834a2c62189c3131229094e6e68e9d04a639fa220c6fb088122be4578d2318ed254e4f786a513ed22be457895292ab41b448a49539af62c424a8d459223e197c8ca4459803611624a0c01b14c524fe21980d519b924f6a2591251d6524d63c78a6692630024495c01b14412486836944a923f1d3c48c491d803629b248cc01b14d5245e1bb8a20922b1554929490d8036296a47fc4930922139c297858c8ae7112c2b948ed803628d246cc01b14c123566568cb30f1e32c2456c403149a1712452c44b247d1e6e1fa861a87071e6c1c14635853a4842195c32b0c69125624a84a1092e32aa1b0c47906c1227624c84a51981226e0988c5091073c3473784b71e2d0dfe1bf8b2687073d046fc84011e71046e44183830235225e021822a912705fc5a148839106382a08dce5302363c723b2c62d0eca21aa441ce2b024238ca1c1c1270232397213ec38304f921f66ad8d7f0526342a3b2c7030ef11d1e3b28d7e8ddb383c71884b71c7504963a38de91c56049478e43c587fe0f1224accaf092a3302122c2450dda3bc243dc687276521ce14d8d0290df11e497c46f38de63b446f482531e3d047e365811f1bd121b600d8a0c90c717f4920475fa436014497b875e8e6f52a46d9427f850a09fa08bc737022d08ce30f823290b739841458e50909f3fbc85148378b7e2dbc31191b4906b02ac14d924c9043172422286408aa73c6c1ff8552823f047c78e46f98df23a62409c9eb100f006c4dd4801826e3ab206fc28501bd1ffe2999492848b1bb41228ed08edb01643b647f78a6221f23fac53323f11f8622f90088f57300400d8a688f4f1e3480e479d885e4dba3cdc79b1e76100c6fb479b87fa0ffc6fd44518a1e1142122c2451bd1045e08b8e2a823f047c72940f3a79203cc5ca469385fa1a4a3c8cfd50e0a3f4a3c2cac514bd1d1e3c287468f1b15f4a1e41e7a322079a3c2c129024638ca2f8c5f10bb2186a3c1c56d0c6618dc80946cb8d9637e40908dc48df31be472240cf81de2882066c6eb148d000e0668003019d1db6015807a8ecb001c685475fa98e4ce2227ce331e86113c79c47479b7a) (q (ReplayFast.packedGroup 6 0xd1c503857d02f22a9c04b81b3160a214428c84d1068e013c0f48f930a010586268801b02c227bc4fb804710bd0586268801b1bae504c55380eb06d6065c543851b188226ac635415d89a2006c047815d011e0c4c26880130632058440943198036154426890c317f22ff49a58bdb109a215c1a18f5f167d0c4e2bf84d10ea904ae2a8801b17fa2fec59f849f01821e04095825514ed0c3600d852b17f2009c682834317f62cfc03a92e686031814a4a8cba856b0ad450b4183a94a060a164c9eb056b06cc0bc81e9211a2a9c9a18b050f66009c04a8c79068d070e64b8c83142d06fe2a88d2e832f1344164416f89a20e8a0aecc8313d502c626880b08277006c5ff8bc9111e300a047c01b09a22fac00cc1a709a2154400d8019011e04ec0ae88bb10ee523c42582b512fd057609d808f09a205742be80190306070c0b78877109a215c42590490a16069c2a88745291e305c85281512236132a0b7c1a70036523c415816e830714644828565079242d41dc846d0fba5314378415d82ba04ec0478169206a20bc28584d100362fec47a82ae82bb134400d813b105e006450a850b13b904ee09d84d10672060c00d874502b9060e00c81a709a235ac86582ae82df006c62583871885023e04784d1032e0c340b7851303061d1443b884d10ae212c824850b034e154400d948f037e054418092b318ea32ec6929054830705bc00d84d10aa221dc4259049109a215c0cb850b011e4e7452692b3214a060c0a890ed09950c360cb808f0032134400d89f713fe452c3cb8a170e8a28520cbc01b09a2070c2a8887710964124426881710ae05bc54184a7032e4acc8528151055e132c34a90d3067a2cfa180c1a70036312ca478bc31a4a310a0cbc4d1011e05c20b7c08f02770064210408f8032134400d808f117625ec0cb884d10ae0ce41a1895b1ebe23ea047c1a709a2006c0b7882f011e04ec180948f19750c0600d84d10276006443b884d10ae023c19c850b11ea279c6548f5f06862de209dc08f0672134400c850b0aa2006c4b089ff141a12842c0884d0686215c7af89d6811f05bc047833909a20064289882f02d2142c25a8551003626b485c86950d5e2b8c09d88771786212c4268c752092215c3668b1f0dc22e8c3028b688277134400d8bc31421023e26880190a2620bc0b4850b096a154400d8339273a0c3434a90b9060204ec0c184a713a2023a186c4d11786060a180c5510036258450b89ff141a1284239416f89a20b240e1801b09a215444f48583109a205c0b78bf9054f1034a1b416f803613440b78bfa8387006c268801913d505be268801b13d2154421e80250b06213442b816f0e8a0ce48658cb118ea3d7c1a18b8082df0ce4268816e8307006c63a920719a105be00d815d980a481c5ed413b803632cc9038c6a811f0d0c53b860d1705011e66c8df28033069c26881790aa2006c0f4850b011e0064428895502a2011c4c1813b12fe4f4c425904924a904ee4288169008e25340a8809703d24bd454f90b5039223ec302869517461b8c939815c808f21440b180971ac205e40f493430a2642340c1401983d2011c465808f0a2612b426881790afa154400d813b003208242d7894d12f6260c1f9934b093613fc42686c510ae230447d833d250a256a09dc1e9008e232c009808f02f24234268883b02760e441a380950f6603fc0a0413b811e07a402388cb002620ec1b58179211a144c28581a7069213442a8801b072a0c7c6c58151032a1ecc07f813b0172070c3c990492106212c8d885811966126c662404782f207a404793430a2612b4285908d069213442be85510afe006c1a18339105e05a40d080812816011c66a8533146645c40ef88c909ba0dac0988713092a160442487eb02de45e487e8203040e2c2a0b7c01b05820bf44058e6d1701011e0b4882f0686144c00d8565299a42e4180869512f623ec023898c811f07a426881790626358428c885112aa05441868023054e281c1a3816f07223e7c047913882df006c5ff801b02de2f24352917b23a20dca0b7c01b188605bc65e42a786262144186815109a215fc00d843d004a4574153874518050a9e1a481e910a205e415388cf00362e8c6b087551542194419e83fb1d9d0c36189817903d2255404b88510a324234268855100360ce489e8165061a4e2c80285a71306256c4bf8fe90d9a125c544841e861b0c4c428830d067205441a484d1003610f4012915d06322634328874513c228ca18ccd6102c10c4e18c831309a20b240f488cb09a2006c5fd850b0aa215fc00d849514fd0c660f483131196134400d83190e8a4e6c35e8f4719162fe218cc34903d205e415388cf09a2006c5d1843d004a0c4c0d3857f0eaa2a5c47c80b9238a15a43288a2d264e0a3a189c4d100360ce418982090b4e0044101895b130a25ec1ee86cd080e0c64554897f02a223bc34a831086331d1418c440780362614a61898c8633006c4ad834914662644299854306f646dc235865113190c4e0f4831909ba101c19c850b09a215442bf801b06861c4c24a9309109a215c1898c71195a3d7c5be431383d20d0c18c84dd067213443a283128e2732a46368b790e2632d218cc407067205e40f4908d0692134451985330a8a06bc4c790fd06320594624431989a20d2419c8a330a86006c9ce850b03d2) (ReplayFast.packedGroup 6 0xe3c41f80eb02de127c2c288491096213442a881f1036215c3c384db0a1604ac4a8847d01da0f840c184ff02aa31d465d812d28321ba45c083bb03610556060857d0a261544009816f093e1614424881f09a2023c2bf8115008e20fc075812b0032006c4b7804f0e8a03b40c18951027706fc62185d318d904ae0b7808f0182011c3a2804f004206cc25684d10afa006c29184270852151c2b28c43223a32ea076c95126b2310463585d31961004e009808f009e030428984ad008213442bf801b01da1d149f5883f142a27dc50780eb17da174c88e884913fe148c40f9459090634b2076c9910569013e0608513003213442bf801b105e05a4189896f011e31e49f5883f1d9203ac057804f0cee041c85f80ed10ee21543c3830d11c2084c46490b30a5e17a2076c0c1011e06cc41783130e12013c1f284d127d60e3c19c8c790036144c50a88bd13fe283428588770686212c42689d70c42215c7af91191746282c30281ab20e1013e26880c1105e0c4c2bf808f27d620fc0758709067206cc00d857d0aa2013c43b8849103e0d0c076813b025612b45bb941b1aca109c9f1871282770304417831309a215fc04793eb107e03ac43b804f01da0d0c4268817067205a4289840b027604ae2be80c1105e0c4c04793eb0032006c268896f030615fc41f80eb10ee212440f8709071e013c076849f09b60d0c42a8787025504ee43b88550f0e213442b850b0aa2006c6359055025a1a5485c871281db006c268834316f6006c060882f0626023c19c84d118de21dc42a8787109a215c027857f27d620fc075801912de15f47af812d1956060c65a404f89a2030441783130afe023c9f5883f01d63b2438483390366006400d896f02d215f450a89ff141e142c43b8849109a207c42b804f1416060c5069055092e273423f86951746197c4d8876104f24ccc85f40c181821d1402340c189a204ec06084d1011e15fc18993eb107e03ac00d8339068621dc426885510ae1e1c076802518e204b45be40ed811e0c4c268857f27d620fc07580c101da19dc85f84f924be006c1a18877109a215c362833902ba21dc42a8787109a215c00d8bb518ea04b465d40ed89a2006c5ff84d1011e15fc18993eb107e3b243b0834309a2023c2bf831327d620fc02f815510ee213442b8849103e142c76480af067231e406080eb0e120e3c00d80ed09b605640aecbb51701056643b88550f0e213440b88570a16006400d84d1062625bc2058bb518ea32c409691190a320c020aac877109a215c28583390182134400d84a5093e0094076cc6f1dea330a060c4d1011e0c4c9f5801b13de058450a850b10ee0ce434f884d0a4227fa058c5d313fd013e25693591aca109c9f18a0c808f02c4020c57d0aa2023c0d980410a32011c02782f70e06159c0b5842701da484c25280c11096206c22983bb089a1322076c08f0366010402382f702aa1c0c3d78904809f011c047872b09a2006c18983b1124e0b22023c4d100362ffc02080ed0f32013c0238f5910aa1e1c426885710963e5c4249083011e0bdc0bc84d100362cfc36490f31792430c5ed812d01d63dfc40a865f2305013e027815589a2268a076c4d100362ffc0238f5910963e5c40d88492106213428184ab05ee013c020808f02f213442b7801b17fa2fec492892928321b2487983bf07822f248618bdb02b203ac076881506d63e6c39985270dee495c0aa817482b3134400d8bfb1096206c5fe9419077621543c38849103e1464a19812b07c235a2027c08f087a00947ac884b1f2e0bdc42688570a06134400d90f31792430c1fc8bdb0d2a4152023c72b09a2006c493804e80831cac047815d0082011c0ac801b09a2273c0cb85090aa2161442688571096144c25681b302f213442be801b124e14ac5fd831301820c6438186950d621aac0b5843520aa16ec4138bda832f154400d84d1139e161442688571096144c25681b302f215f44be897b19520c4c06083190e061a5435886ab02d610d428585bb20aa209c6354159895a1cac2178de50625011e00d84d102ba011c2a889e90b06213440b8a8309a2006c5ff8bfb054e006c5ff8bfb1792056425d4047811e010417b81b30fbd010604781b302ba134408a801b008e0bdc381857d06e605ac21385510b0a213442b8849103e212c0cb804117f22fec2849359038203ac34a911f20aa2f6a020c57d06e6057408a808f09a2006c02382f70e06159c28981b7036605ac21385510b0a213442b884b103632ac65a8509018207042298e190d2a1b2402091ed0dc1065e04781b302ba134408a801b008e0bdc381857d06e605ac21385510b0a213442b884b2092212440f816f17f214249ac86c901d6065c88f815117b6242482a87d317450dce268801b13d215440ae8115008e1614425881b17fe0dcc0b7801b17f220745fd437382ba134408a801b008e0bdc2a88585109a215c047911b07f10bde395831282bb023c39584d100360dcc6418a2f11760c4c02786c90aa2134400d8c83141614240d988bb05ee28342508581109605740e0c56700360c6416381c086e7134400d8927011e004c39584d100360b2402741758cc605d218cc513099652ac0a883bb2385065e28990b902bb1a54822404f82ba023c0b08c83009d0586268801b13de27dc4a99062809f058428c84d1154e)))) (q (q (ReplayFast.packedGroup 6 0xdf422091b08773292c00d833b17450ed62a78c98869b147c28e834c876319dc3aa43a380262ea21c3c411082e13fa1b9ccb900362ae21a5c6d70af605f428984ad06950cd62b38656863301bc1954317840e49da02dc0a500b50c4e3d5830380262962153d25d0036033a0b0c0d308661d6a04fc8ed167d009e0be8513095a0cec01385ff064e0c8429b853906c61aa46c64027867a0cec01388e90a2612b40be88270b5e16b42d585a90ace058418182a70626355c04f819508321322189c5a90b5616b42d78513095a05f4413802711d20cec19e816113360c0a153c8e90ace0c4c59b8ddf0aae0a9a189c5671aae19444cc43038aee345c18b8b371aae027c0cc8fcb149e2954529849b1a9505860b084ad0a2605f494586d909fe17ec34141618606009c19e84ad0a2605f48b5928b0db213fc1f8872311d2167c2b384ad099651ac0b1819520ca217459b816108ce1d944e241618b5e16b414c89e30599009e36c85af0b5a167c0be85130ace12b43298027099651ac39481630a6e52b48b583f120ca4ed419e93fd0559009e3298513095a05f441385ab0b3e0c0c4178567062613cc19e875f055a0c6419080270f9a355c0b084230669058628984ad02fa209c2d785ad0b5616a42cf83031f960cd2013c31906420ab419e8b95015613cc28984ad02fa209c36c85af0b5a16ac2d480270c063f2c0668d9702c1009e15680ab09e6144c256817d104e16bc2d68f771b2e009c1b9808700e10c66156833d172a02ac29c84f30afa144c256817d104e16bc2d6831901e6009c1b986110766021c99b43738b5e16b401382ad09e60a142cf81610cfe027c19a80710332266421e8d4b1a9e34d469d83b51a250cd62be8285096a1f3419a810e82c316bc2d680270afa0a142cf84b502c21f340878d57066b04cc06d83db1a96351c69983c519dd0586279807121fa06640b08d4a8633011c2d4864301990c4e18184ad0a2605f436c84ff07e2194c2d785ad0b520c4c15682a50156009c6cb933e862720bc2b3833d046d0c3600987aa8607144c2b392db25f64a8c0b3856700a6144c19e84cb06764bec96d8d050e461d3c3a28299062e2cdc52a8a5114ae293c2a684a125410c06404822526262b9c024830085ef0ebc17b4301852204e44638bbd0fda0a5c75642fb815e3d5c7d2854685ef1b7c49142ed852e385a166c29920563b3a0aac30502a90b264e98ece856b3a446818ef6854f1c8ca3542538aca51aa11bc5130f6a4bec9e4946a83d74bec96d82ac83871b243668be8838327240768a1a837f0bec141408981124f520d4cfa31ff6009c1b182df0599032e28380ca81e7058c0a740cd81e635c2020cb75008203320cbcf7d2585032e364869f23e2463a05dc53d0dfe17ec3c640478ea61d441a0804701761d2c020803281770d040e180bb008e0cec0d4874b032e2a3c53780cb1521065e19d8197038207ac5648a7d037e2b2a0f5c50b03d62b348eb8ab483d7142c37a87971502527453a41c3808e297205dc1c304a602ec023823703d60cd43df84d883d707ac0e14253867e07ae0f5874d02a508de3a681c283d70d1405d8a3483871d4405d8047068a070c0208b4683870d0419d81c1868a28ec5238a37148a1e5c51c40bb8ea202ea008c01f0022080c10393e901c2195415240bb8ea602ea0dfc37b0fd213548b34197837e296a065d2bb241d02ee02380bb0382032c19a81968383011c05d8a6901970cd40208a5d14d64acc52c40bb808e032c53482850e962fcc61289f117ca02ec61341978e9600ca065c3ab008e1d2c1a0804114b606fc1208197019607ac44a41bf94ba0dec53641b78a8614cc23682a108d505d612981751b92095474341b1946e291452093c1147d011e3a8804682a715fc01940478ea6011a047c239046e16ac00b82e4808f40a43a583410676011c0198a68808f142c0cb8877109a215c0238b0102a648dc82a8b16808f21dc42688570aa2142c04780470d92221a023c50b0dca1a842858046832f296451092bb0a16065c42688570dca1a8453541978a16160c5f6851f0a3a2a441e38acc82eb094c128824f1ba505be76d82ed1e5905866898d3b13da35420aec88526de33aa0acce93279905561818899099904b63579144809f11ac3ba846c808304b40208155025a013a0aacbf5025b05640ae812d17da212c824926d0ade212437a893b02aa110c41e83af1a7905760ac834101da12d4009833b17da4acc84b85cd0b2d05660768513068204b4009833b17da05644268857178e174c0ae81bf13f90576350857f2286318456083450dd5056661c85d318c505560098af8825b04b45fa812d0a1647ac426885706820cec5e384c522421d2c634412d81da144c2858155229a47ac09688490222476c19d874b191905560098b0101da144c09dc50b025b42246b789f282570a5c78e40ed8ea202c2060c01708f502c651280b11b6a2894058888f008102c61a08bd50e9628941a086fb17ad023e5f392451851013e8a689be808f2f5c9948bc480832c04009c4d10036011c3a28013180500667ff870d09c1004e023808f0026013c01081b328ca134406083e50032006c02080b10a2604ea058cc83038627dc3a2946501622852009c08f009e030428984ad02f20064268857d0aa215fc00d8013022a011c4b780210e8a) (ReplayFast.packedGroup 6 0xa1614287f28f5f0a144b243e5850a0f9219ac285263d0bee14282fa83ef0cd40fb41eb83d607da066c0cd03ed0c5e18b81f6859b0a1416647a79c0e07da0d4c1a903ed06de0db81f6802300440fb479fa55207da00cc01903ed11ee23d81f68f2b2b5c0fb447588ea07da117c22f03ed109621281f682b305640fb4047808e07da071c28501c51e4e50e81f68f1b4f940fb434f869e07da3c0c28522611de649f81f68ecb0a14431475f850a23f23adc2851d891d36142876484fb0a1413e4733850a276238dc28519e515d614285748a030a1428041bb850a06ea389c28523811b5614286d48e1b1c340fb442b885607da0e4c1c903ed1bfe5b481f6858f0b1c0fb435186a207da37dc87903ed1bde14287d68de30a144ae46ed99ba07da375cb9703ed1ba65ca81f68dcb0a147d946df850a202235cc28512ad1ab655181f68d530a144c046a5850a25b2331c28512bd1976142880e8cb70a149264659850a1de232bc2851051195614288108ca70a14681464f850a367a139c28504e5192614288c68c8f0a1435c43bf877e07da321c285242118ae7e081f68c4b0a147db4621850a433a2ffc285247106ae0d581f68b9b0a1448345bb850a4a7a2dcc285242906f60de81f68b670a147ab45af917e07da2d6c285252d169e14292808b2f0a1446245879e0e07da2c0cf9303ed15bea1481f68ad70a149e84555850a4fe2295c28510d50bc617881f68a4f0a146ac4523850a33ea290c2852631147e14291a08a3b0a143cf451b850a4c3a284c28524111386142931289bb0a148ea44db850a48d226cc285206513561428fc289a30a147d240f381e607da150c2a103ed086e10d81f6844308840fb422d850a08b214dc29b03ed0a7e14f81f681bb03740fb429d853a07da13cc27903ed035606a81f6843308640fb4227850a089a114c28504510896142822484f70a1413d44cf8c8e07da266c65503ed1326142865c81cf0a140734281850a0a02156c2ad03ed087610e81f6898b193c0fb4223844607da151c2a303ed034606881f681af035c0fb427784ee07da25dc7cb03ed12de32d81f681b7036c0fb44b58e823962255d3ff190d0a1e6bb8d7f050e356a24fce7111060a2c26b8f3c892b253c73886ed051239bc25b8f0c890703645a7447f9ce21bb414b8e791e7a12dc7a6437d9e863b7c14a8f1c835b06b41be447d9d5a3a0414a8e98862f14ac18b41a98a5606a205dc52b01750066295801888f714ac9da44758a561962082c52b020905662958158833714ac0cd44738a561e9a229c52b0f19079e29581e684db14ac136444d8a56278a221c52b213110a62958ade880b14ac50243c18a5616ca1dfc52b1ffd0eae2958794874b14ac356439f8a5646420d5c52b03550da6295892e868314ac48043078a563f2a0e9c52b03a50c06295840485ff14ac9cf42f18a564e520c3c52b030d0b2629591c6856b14ac7fd41e38a56078a154c52b0dfd091e29590fc83e714ac85941b18a563e8a07ac52b1bb903ce2958648816314ac2dd40418c0a1a0a01ac5552869008e1a2874b05521d4c3a88247004628943c78a4901622e6a011c0350682008a01ac52b0362341428987530ea2091c0f9804703ee03d4069834106760e7c079916d0282278c8ac817b00d6010401a82b507561f6215ac513095a14e427f93f704a6119c7678357266103ce295833b068206c42b287530ea2091c0ca818f21fa0dbc0799179036a010207ac52b036215946828513095a1d4c3a8824703e6011c0fb814306820cec0ca839f21720dbc9fb87dd242e362c02080f51bbe2652154c1b10ea61d441238b9912062e7452380b10aa2004c4968ae106762e245c68b6483630ad43a9824703e6011c89c8a2506821d2c15481b0856b14ac0f980472272144c3a98751048e0d0419d83f3056a0b2491183ab074a20ec9778041099a51ac0ca82ff0a6214cc1b483a3060d0b2629582b50a260d041f9833b0ea61d4412381f3001e022c0b384750082144c21483bf05e10ad6289804706820e7c3a881f71d9e0a6405580e7205a012c26693df008e491a13ac52b12b109c66758682848f0cec1a0824103e6113416482b504e20d2402381f7054a4a744bb862504820454340867d1dee21741258247012e47747668e4b04ea3b5a164c2b50482011c1e042b5848207cc02381f7060207cc02381f70886011c0fb82b50d020bda15ad0331d8109c61208047056a09c41e042b5848207cc02381f7089a0b24340886b056a4cd431242c9808e0b240fb444da5221e840a04443853218b495b444185d600ca214c5b10b46011c9b644279646006c5154421824e33fa206c56525de133a205c65303ed101e36b820504120e440c2833287e70fcc1fdc01b11990fce011892687e3081c10193e9253a07da152c2a51d9e07da011c2070406011c0fb929d1d9e169c2da87510cba119c48885b925de26cc129802287cb4a1c2a18533219e287a1e3c531259d0f162958207249505c60b88a5887834c4c112804905210c1e908813882930c1c0a486910e510efe0d081770756161a1dcd1b320b2243a154c0ed00650a4614882a903ed0e8e14f90e48557519c756856b1d2d0a3e155828f03ed0d36218862b08d50b0e1b690df05861fec40187eb21520d342c141f794960e8c52583b903ee006c9058ba286fb)) (q (ReplayFast.packedGroup 6 0x2ffc2838ecb067205c23ebc75317f21d4c08a925d17fa043c24e8e5c8e5f18ac7e985ae8df701842d744e1826e11f20a9c74902a50cd63da833509c211ba21fc8a10a350e866ad8d9b052a35fa1c0c11b102505f63a7806503da00240be8753273610fa093ce1b1d7e049c74f417d80ca07b47dc414f891a124c0ed89d480cb00242bb817d085e4d4c3a98381095a143c7dc93510df6053c00a806507de1e7428e924f1eee1b0c27f83170cfe20d4343868f04d62174a2285cf16a1053e21786fb0ac2013c1ea935126a6081c42984910c6619f40588c070156321c7bb8163036a053a1c0c74f0012300c0be8561085e013c1dd80090e922ffc1c08c0482fb00243a9872f17fe00243a98a5f00121d4c57a855f0e9200243a9874f17f6145c2bf81a5180630148af83a10dde2f6c5f593af02fa227c01981690e1617a418b47d38d0e4352397c7530e9e0024601875300121d246028af50a0e297c765915f22fe05c237dc4fb02f6214c24745ff80be0f120f3c1e70bfe38240938e428bff04849c1451d8b66147492743818d921cba060cf7f01820eda0a7c2df029d066e33f84088013006c3a48a6d0e9e1d240cd845500360e745358a21231e002435188ab02e207d4402838088ab006c48b8a6c889f086c1564381937651b41a1809e83371d3c39a801b0e92246428b81ed02f2152c5bf858d1f724884297853322e20dac0cd887f1f5e48042ff8455089e40fc4e48c17156e0e04489444f803627bc6088ab30946113a0cdc36b03da006c1038bbb06a6299c00d92bb207e2a4c956872f02a2066c1c044c792c226e44e489c70a1a183437784c68d2337f46f482951bb102f674c80bd1c2d18c635794448bff145c7f8858d26aa3d44297944e8b4f02bc2d384dc8b0312dc237451b814e01a4643449980b21ec48514483856a0d9a230cc7300262a12226ca1300262702215c51f027d0f96321813e872b1754421406580be01921a6cc0517b62bd48af8c02868307cca3443338d221c3a187c18507160cca01bc3fd0b8600da11acc1113de129424c8cde83e319f48e58754811f0c8404741ef8a261af2012c01b004a331a0f3ce9b1c32046472341e382c6321a0c0c047013d058664a801b1539040e79b8f0b05163c6207fc01314b903ee6d281810729020e2d484310591018607d806103d210aa030c0fb00c21944041813d08de1fdc31084d510720c3a041c061040619440b080fb03921d4404181030c421d1407f85450e06079c19b839481ff0184328856901fd040e03086510ad20f1c07fc72906161972041c56909aa08a41e393b080c303ec101808303de224c09f814100c203fa041c103010607c47f884eb03c503fe07d81c9040603fc0ef84d50b0e1ffa0f1c0fb03e253048b7856103be19f47e9949280c30184226410381f6080c0e4810301fe07bc0f8808381061d5207fc13f01a603fa0e4c049008604f2081c5870452176434140ff912626ba041c0fb01fe020c08186830a46099c0f48140820703fc041820301f603641a080d30cde09fc76487410e92078c0f381370a66150c1f2846b09aa09041868337097a3cdc25a8df51e1619ec78c408381b2034c23484610cfa080c2ef864503e6161c1cf80fb0206072439d80fb04061fac00b808300e247a44d741c981f6080c2be82590282076439d87eb0a8e08d42588428820746640f340ff81f604f42be80ff0206072423784d5061f02647e941c98a5619f45e841038b6612b42b284710c8a14ac384865881ff03ec09e80430522098c2c340fb81f6040c29885330ac203fc266864508d21bdc0e481ef03b60d9418788030a361fea187c7e901fd072607f810308d2072413181428393040c07f8469099a177c0bfc733028503fe0818565040607241a6830f01fe135423784830a46277a07fc0ff02fe03ec3f9434d826611bc14884d51fa6147c02e430f820615a42b087ec84eb006c0098ccc82ff072408185330c4211bc2ff85a10bb205fc34141c9820615943158fd3039207a42c041c981f603fc101862b00a2321c3e687b48207072413a800f0b0e040c023822f0c56036c2a084310f6a0a4497289691b4a0e3c0ed830f0df64dea081c1c904ea003c2c381af0966040c101857d09aa08a4237834d0b3e1764099868310162d3a2c3c5df0452133213ac1c9040603fc22680fb190e0144021862b08de194433e87d708621f640a181f103de076c3aa851b0e85072607d80ff04061fa40e48c8700a209d20e4c2030fd218c434186130bb21f4c13380fb01fe003c11680db0392076c2c347d381fe03ec3f48219043e080c64381af0afa12cc17d8219052204cc05f463181f603fc10187d30c621fa407d80ff040620242a1817f0436321c40781e9258d203e06d81db2389161e0d4858682ff040c07f82030c4211bc13a85ff026605fc2cf81e110171d0433c4809845e1884235463181f603fc318862f0fd5200e186845b05111fee33e87428fe7080c3e9c21f0fa50a2678c8e2f05123c2a3f4c2630fd11fb601187548fd303fc3f480fb0fe61fac23087ec8fe711a43f6c1e902851fae2be92c50faf080c643844d0fad1fa626685df0fb20d0c11647d98a8214c402487d780a211b23e9cc870f9b0c2417e91788f97170c20088648bb7176c26444b9a0be12e23dfc0eb23911ece364850b1d19) (q (ReplayFast.packedGroup 6 0x1607b800501f100d635586b10161008e01a80ed0eea00d4076804708fa011c05580230cb503b601a8047017e25c44c58e80806b011c70980471a7e350c0bf82ed05ee02f42ef828d0c7618b41ce833f07ca1d2c3a9840d0a6244242b2838506d60d4413e8a25015e079c4db81c101da00d450c440d88da01442a543e5808e1c9c3a6433f808e14ac176417f808e0bb41f28047017a0bb42ef817f008e0cfc15542ed9d5a0bb474c435da3c645bc7e942f786ba262c17b435d86ba0bf417b435d851a0bdc023835d0ad64bf42aa8621092a131c023435d89b61a2c18287230d8218842064345a04e0d7480642f785ee0a3428d8469075e0d1228dc0470a36014c3df835d0b711efe17b851b00a618b40238ddf10fa196228dc51b05ef0bdc023442b88561a0a3d3c0430ad51c1e1418f770e0d1e8e39e882c87a70f4c315479987de0ad2334c66904d51b7e04a86de8f1f30043bcc01314bd069e3bc81a712291de64cf8a2883c7059c0f14751849e40923a3c0490bb208b238ed03105051c665428a95256a28a238ac1090df2204a386c1472621113e06b844e8def002c4e446ef815e029c147465d8cba0a42376cc8701663ec2365c6b10d56009c05846c586d643ac1bc42ef9bb237c41778e008d87080c10382a487570eac39446bf80863452351ce61088a396a071c04901c51a666d480710bea3e3231ec0270d7d16ee38185ba8c631c7c3874627913a0dca304c4e909f210748b245e98a5e521a271c0ab01cd0f0e1f083958c66189c15240efa4ba006c07742f180be321a042c08505e21354131826512850bc6271830b010a01442f2854b095a478c21e82030a7612cc29682190b0e1e9c6bf829b1aee366c3118da10b8e19044348fd111d634641e1839505e233da271c08500a21ed44a3826312850bc66b68249013d09be2df85ed039d02162f48309010907fe685826f1afd02162f4830b010902960ff80a511d6015c9df40859afe182438c82f1040612cc27684e3083a106c293808485e3080c25684ed09c627bc20e8d930786048468c4085810a0bc2304c7470bd313b427185e909c613b420e45e9a682106a2bac4ad196d0a361d7851b008e0a3431687510992177c1a2c0bd008d0a361468047068a177c399851b02865184023428d851a011a2a5c047045a0cfc1144495892a2892146c28d0a371dd4023898b075e25d2188c31105e605c2283cbd10c863b2213dc04d045103a62d985b901d209ea1a8c62d06a1131e37b800d21e90cee055827e8607060ca28417182e2528419d830315dd0cee19d874b17ad0cee93c833b178910160468405169d10fe102843e8107168404140cf822a033a21cc45514bd0f8699f82a487a300c43e5439d8aea011a1cac2050a3509f613e804686e3133c386435184fe011a104c2090d1602c2156c0490542119c07342a38abe25aa14cc01b0c79073e1458698837b092c30440e581ca06f20c5c3d723c647ec00fc2990559002e2a58d73039e511434a8fb903da060c28b855f003e002c1a1801b073a1e143d193a3144d007e00f8203040e0f44029d29d0545002e292891f0dde073c2a58fb903da1cac19c8c570016463c0c6855f0a2e4bec0298559288a1a546b984ad0e9e006c1ce81830aee0d0c1ca84c7127a0dc433e83508017073c2a5857703061cac28b855f0c6231e40058339123e3ee40b485e9095a335415a8c8708720fa4308842303160f8221cc1b1087202c21f0c54b039e3ee40f68c570a4a156437781690e3a511434a86310e56060c479933d0d8a43548c68371914641b48d18714801705a4005801519aa4014043945d06724b820f5c531134d073e292801b123e15641b881cf03d61a7c2838ed514e220c49c08a2283d7156400d8a7b15361a849c2938106d62ee44b541cf8a2e157c2c6855f0d46149448f85590a2e07b41f0819320321c7434a86c306ee4e146d1863b03d6073a361c72b0036288c22a938487c31bbc3fe41cf83da1a8c08a891f0a4a006c0c18a2306ee208c45388ab104a2014a368a37084a3f543cc81cf14f20f84a2143718d921a8c292891f0ab2006c9bf8371270a417453d869520323ee40f681911fee288c3df86ca8d47247c00d839d0f1e299c6b988128a97006c49a891e8a4b006c53181838ea6060c9ad88128307152c0c1448b9956006c558447380662aba1b7cd771afe0a2c6cd41d189aa161c23741bb822a43a20cdc2910cb60a920c1c7530306066c21781150e9215843a785171fe201940dd84cd0ef21bb406e80111ef20a94351924f1fa608dc0e88f8307de11ec0b1901906de1f742418399067a22bc9288e5883a312b428b8577091611cc43d8193203106ee032819b085e4d4c2b081d122d211b494e8fd3037618c41f8842883a310bc0cd806503a210bc9a985610ce219f47bc8471054a1d6c2f28fd30a4a06ea351c19b085e4d4c2b084cd0ef23de4152924f0bca3f4c33885258c6202c20cdc5151f0a0f9c0cd842311ca1b0a0e8d4891311073e04d92be8307073c3a781830ea6300a0e7c74f1232060e3a48183123a1d2408a8183003611540678a21231e22ac402946d1d6622a482588a7104a1bbc00d86a320fe073c53c83391515073e0e78525099a0744a0d865f14c2017451a41838ea61f5c57a8a5f0ea61d2460281150aee457c4938bdb0306) (ReplayFast.packedGroup 6 0x19dc3618477003e09043958003020a10940d7843d10c211943418269032200040e5c1cb1d8e1edc77241919bf23d1477e85eb1e39031e2a98ed0800337fc6f18dd91bd237dc22280008143007c03784dd054901be0539465004a4eb406f40258af63b242d281b307ca1d2c0124003804601bc001407b8092037428f82a480df3c847a181291bfa066475640598046204a01bc5b3240100c602585088007000c409402f8a460a6a002c5d50411000e001802f000a0eb41384003806200bc034813d1e423d0c730806f00aa00dc6fe8005022a000c02380590cfe3d2c249847900f60d3a02ccdfd1e7a3d0c1ff8f49083e09541554003806200bc034813d00061aa201bc059005e0014138803100b200dc0178003022a0154037806d1bfa3d2479082551b3a3d0c03b8ee3054a0d4c17b40779faa478c16a900080b301dc2078415005e001402c407b849e3b8c352829b25f23c4a02ccd9b1b3a0cac9b44037806200bc00280371e924e5c09e40378c0a00bc00280371cc24dd43414037988e00c6018802f00c600144ed4031805e018c0028cea805f3c040178dfd1002000c780802f1bfa00c479e933d1e923c8412585ed000a045400f84d50c960dda018cf0100623d240178dfd000a000c790824b00b2398409881351c6e0a442158f43006e111c023801b16f1016612585c30bda031c3dd88470c1e0ff47a140319e0200bc6fe8003022a00c47718f21054a007c121875f172207ea018cf01005e37f40018031100238da018d3411e860eec22388d300621f94608403191a60c2426b8f4c805f00bc1248f20805f0014017805907ea00c479e80771e92100c7a1407780063f543be801e80630ffc7a1402f806200bc0168f3d1dc639e42f293fc80b30164002811500f61dc442380771e920f4449c88651e7a3b8c2e087b506163d3203bc1151e42126415e40058006090479080051dc6007c03b8f490c2e18648e78f431e7a00f40508dfd07fe3ab40998e6109521da47ef825f1e02428c15e40a1800a064203bc005003e20043028005003e0a946fe835300ee39840028ee3005e3c84120859522f901de0028077003d00160018115042e02846fe8005014237f410b8335052238dc79082410006045430c825b1faa3c0479e8f43027a0ffc28f876d1e96252c3b440a1842e0cd41488e371e42000c08a809904b2099c7ea8f011e923cf405089871cc2147c34140a180363ab409a8e6101423d0a10bc3351c6e3c8411c8dfd04b2099c7808f49042e0dde73081351d5908e619a8e37043a113c001811504ca095c7a48f0104721d5a19acf21022a0cd44008dfd0482099412b8f491e0217b402c8fdc866b0cd44008dfc866b0cd40018115000b00147a482410bda0f4427a8f3d0f763f54310884707ea0c2c30785c11e990cd679082410006045430c852704b61df46fe8f011e7a0164018867f1e963d0c85183ff0f610af633f8f4a84730fd420083db1e79001612b8f00800704547a180031dc616bc11c8dfd005e0cd479082a5049e0d4c33f840d0c32001403bc1331d5900167a580231b363674730898900ae11e403b848b0ed21dbc1ff877b108a1f3c79e80050cd60af4232845f06ee1b5479b440d80063b8c2d782391bfa0cd415283530cfe3d2c790824f00463d0c75681331cc2262423c834f96f6006c52143358006007a11cc0030323200400f4003847206440018f2084733d0c08a834f1bfa103419a84d51e7a11bc01883ff0a461c6c7a4859f0b7a2194780833904711036790834300050d3e04a8043100207420c8c20301b618ac1a782190fee06442068f49269e159441c8dad225635740b4938f048d103603081911e42036c148862b022a1814341840d1cc24cb46808f00881b017c05781130f5a1e420c8cf2101b638dc7a181151bfa04f40c88f490d06100c9ba87571e0106460c8867f272e3d2c78084df2145064612482551e024e5c7a440039e8610f408a819101b61ab471b8241012a37f41328f49080601f43b5876f0ee61f3c001801b057d064621e81150c421b7c19a8f3d08de37f412088f703210d161a48520804b1954a288345201e00921f2c38f09e213bc2e68814855728fc00d8b76845b216c72941918e8e188479d92871e92012411282411e3e3d041168191026604dc72f83831bf600c4478935f095108b694387471e923c7c14588351e210646024822d0b420cec155402584da196c05480490a121fbc0128191075f047c409402584da0094129c62106861352012c26d28a2060c21e883504a636bc24f802514cd09b613682a4850307e423e426d803e514405584d1225a09fc2d087130622194c1ad84d90caa0a0406f804b0f02060c011826d0d061d54304859684db007ca2880ab09a244b413f85b10e260c4426c86550502060c3ad80230d061d5413683430da10e76a39842f021d008e1d7802286a7136434142e9840e12341db83ef07890a0618f835305d216c414043858a264b6c1b4437b8bf24fd2178c03f014e0bc21bac737203d0aee15d88ea86a3098c44b40b381661c72026c04d128d0cfe2d585a3055212ea17bc02f11590b562749202851b27d40058c0284fb206405841c1803a16cc07484d1036a151a0bfc41d027a01441e2416186f2040a07cc8af06ea006c0098461199e0dec0b040f785aa321a076c2630e65))))) (q (q (q (ReplayFast.packedGroup 6 0x1d1412c801b03e2027c155860d0a1a00041b691191116223485488051352445ca29824315761bec4e3424385560964286800106da1f9a0f8c023030a1d1400082ab06860c4c28681f104861184366879724de157455541f180460d0c1898185055614343a28001003607c495982c3152107c6011801b15921f8c5014185867206120f7d391132617dc2ec80b0830b008c0c280010e8a0d24189802123960a140f8867f00060f0c7a080611faa3cec22281ef06e64acc48c418580460aac0008745080e0e440c283490c0a183404f83370042472c14281f1080a0f0c1c180611fa90a7e88c890c8473446444490de80030004119c0230e921eaa07fc02317d5011e011897317d500060098a5d0002008c3bc400181fe000433e804680030e3c00040ffa7d603fa000c9731d922f440008023040e08cc316829f098a08e41a080af0236258a15ec7411e310aae46c802317f10a9e96582b4850b008c8e581f1008d09d648d809f8046027a12fcf1d1bd20ffc78d425980461e3a126c03f0086007a121c02304ea2ab2119c5070a5508c601187090e061d52116c0230ea9085e0118b6c841f008c31384a513f507f631b829083f7008c5ed41ef80462a940098372839f008c60141cb82f63f9a0cdc0230f5506460118a5e8303008c1c9416f89aa191c142847e82b7234405f412b852e000a090c003025638ca087c6510549042622c8d30818f05bc73a406f905e1b2c1a340558b3e16ac31e402b8ea61d244f5801b0ded009615489e50ea90006000874b03010006023815b015e000408793ad280601bc090802500061cac23b80471e463bc412f887510b238ac000921b0a3a3c9406385c711490096023815b015e500c090810900aa0004087806f08ee4eb43958003004a37fc6f18233049637ec992921b05fa0642012c04702b602bc090810900aa0004087806f000600ac395819b04660094712419b9c7200963a58123004900ae124810f015e0424035925f000201bc23b9403275a011c0ad80031e0638946f1874b052e048c015812124363c142e380c7089621b42b9419183fa187c2f7825f0bd621d47008df10b8e1a1409288b31081060600080470242085c8e581810b4a0bf41a34181842e011c8e581210e9202843c7801b0f0a3c640ed8e9882b7085c0348d49239607ec11f85a925c904860008265024101be14d806f10e50486023868281430c3425e40478002080c2bd866f0cee056c39e80470142043c28f80af25ca347410e821904360e7c2d290db15c60b7486b93ce814300043a580470d3a0e02023c67f0e96056c33b80010e92000c148804901423c7c78e85bf024210fc0238ef10d2e37a2090cf091e3a09047298813023e0964778877f093a129ca2340a18e96000c0c08121051608b40508f0e8243060433f815b0002095c0c88f111ca23bbc78781212659064614880490482000c0c8819b0cf6393a0cdc2631bc506460c88f411cbe04844338fda8323000c31185bf0bda06f40e7859b07ea10f472e856f0d45060633b829125ae01ac000815b014e2284087873d0e8a066c76480490406087410c8ae30962114c19e82e103de110a0adc74b0cee027c0ad9375008e06040c882550e5906460c882490cfe3bfa0c8c67f1bf506067788de90cfe083a0adc09f0ce6000433f815b1e3e0604778824d1bd2066474c41818ce608c41d7415b82b6204c125811f030208c472741818242251408f415b9cbe3d04050c1211025011e02f889b0ec20a42000c74903961d2c0508000804b275c00d878480031d2400080470e96007c01282a502b61bcc04f415b81560604122936911ba1b5ca2c8706808f0004023806319d6056a023c191008e072c7638e4f1de2094477f867f05563c0c4f68efc82b71e84817945907c1011e0008749008e056c00f40a18cee02841e14047854e19fc1538749003e00940e5872b00060aac1218ed11e463c742e58047087a111499e8f1a8487090c7268ee513da3b7a155c749003e009401f81cb1d061092153d3351e3e090c77041cb832200040e5867726ea007c44d824483970644000801f054a1bbc0e58245272e1bca138c5412395097e30f825e84d3226c02f8761051d097e2f78664842f1c241d441cb8d86226ca0191dd0d06238430a82388323007c000874902b700940c040c79e8a187c0c840478c3e17bc6e886408003007c3a48001054a009402380c70786028433f815a814320fc05040c7818e1a0a0adc89b0cd1031e1528749003e009436180ab0c2e000402380c7047209e430e85b105fe472c0ad82410e56000c10b843d068605c4171826904be072c1774239850607cc85f4217818e4bac961811f042d056e3a4801f004a000434186170e8a0a940558047018e0d0c9ef8fd90b4a0a0a063c10f014307e41538e44804b0a9426c865328b21d2c012828080031d2400f800101420a9433b84930cee02ac063874b17a20fbc0fc8714818f19dc31b849081430a940558e832585000633b801f014e028436182a50002031ca01819902b5031ea3281fb018e09aa0fdc709268e0e3c6a440c786e2029c33b861703e642fc9d6839d01c10006152801f014e19dc31b947301420a94972861d0b520ea433b801f08ee041c8e5823f03f6012c01f8191008e19dc1208749000600040638129042f201c22641fb8c3a) (ReplayFast.packedGroup 6 0x15dc032817d03ae041c0ed81750a8216cc31b822112d205620bac5d926a6123430d84ed05f608620aac155001a0a420aac0f103060406024930281e3008c0a786050e92060c39a874f020204cc7dc80f1084e28044958a2902da25ac0e6855b22c5048e02480e6820300340a78577052204049a08122820304042ec81550c364e4437893530442150c00783c482ab1e3410f81ff0b660704174414f8bb200340c1861907ce14547d4867f091a124c2a1843702aa0a440a781350202003c0bf414f8cfe0f9c246800d0306238410183071f52124c21b8155052218dc032817d05ae053a0aac049026603820a3c25b03dd0036340800c8207081410181608023008c1b3836505ba0e6a006c183001a4eac15581550021003e9fe800f04560bf49c74011801a0044029810302fa048e0fa8142820700340b081230a5e15dc29d801100a6150418a867d02060fb4249814706864a420a3c3ed0926150429d874903e20b3c03289d50286162c0a3416190ba09ac04f414780460fb40ed839b0db2209c19786028207048c29785770a7600440298541062a10dc0c1800d2756058413f83f10cfa0efc16b89d50206139c2c58493028e09ac19b91f28207008c29787490aee163408181db02ea1b4c1cd410380a604f40814175804614ec24381b503b613fc04f839b065e09aa091c01107e200349d582ab03064d4c0ba84c5077e048c344876307ae0e0a091c00d27560aac0c18155004619f42488175098a123427684fb09ce4d4c008800d27560aac3a481830aee15fc0298faf036a027c13584af06420c9c19b836302e206cc10a812320ca031c22084388247014c00493ab0556048c0d1421587760e0a0dac2411fc621720d1ce211c0a36fc6f68e031bb6183430582148247014c00493ab0556239c0d181b50c1a182c2018f271c7a3ba40919024836b4eac15580530012239c0d184771c7e3bac7948f4f0246093c15f90250f92163c2c8947083470ffc2008f2b1c823bb409185d10ea105d60c1800d275600440b0874f099217741704161855618b402981559faa0e0a0a3c175013d004600693ab0556155c1c1400d8306003401f867d0182051c9aa87f100220eda0a3c303018304c409b88fe80bb039c2738d0c801b00340cc8fb8801b051c33e800d098a01740c18f8107e2010c131809d00be03020a3c3f10cfa01742bb8053028e23fc02f8faf10a641f40be851702f2120463c852d020a12bc0488e6d013d051e029805d020707b4032400d8cfa0fc4050800d253902862ef80ec80bb01742ef80ed00ba177c33e8749014203a6005891c81431d3c50480230e6a1d240c1857f140228a436480330432027c0508fb908a204d47bf40a18046248459185591f0225ac0e6816d28920aaa02ec0230e6a014c0048039026a1ea201cc1f5027d0036316827f0c86003400e83b6804b008c01286510072060c3aa4025804a1fd4129807104a6012c02e864f08f901c626c82a480bb094c0128039059a017403885330a8a012c1b480a90142051c12381930281028634182a50a7214fc05081b5056a0d6c123831102821a640ce85f70632265c11e40a1854a14e429f853301d1017601180250a860b3412982a5007214e429f853300ba07a40508359067a0e5a050c02304a64cc4166805d0306009401c81e90172068c19e845508721f141bf405d84a611f201cc745004a14e429f853300e200e426a80a1054a08c4337868327220f249ee80e906b60172050c0710072135401284670c8a08c402940718d86119c1f84039804a15142a185390a7e14cc01c86450cde18e407480390c8a19bc01285450a8618e42d885a10e8a0d6c189805d06861aea02ec311032611f201cc0250a8a14e429f8533007219342f28659054900e601282310e8a060c01c8467054a188402e867f15c61d04081833700e20b5c1af4071804602840b0405d80460094118803908ce0a9431080a9009607cc2a2868300ba1d0c133825b0c263f4c05886af1d76411c16c8155190e139c275835500e108c62a285390a7e14cc32c40398522014c340867d0c420094299830901da095c17e830b210e10a44bc836d216e3f4a012c0230306009417b83530ca208c431080390eaa1c2439d837105120cdc050837886e31c242954231804a0d4c0c1834d04624a7201cc0230c420bfc01c845c86db25e4805435386a618841a182f686a7009400f42f789aa009417b834d9bbe007c43e845c85ef135401280530fee060c118c2310a550096232846705ee0b346d6802509aa0d321a7c20527e6061c11d402588ce00942f285d706a60a92012c2cd08ca119c6d682f7004a0d3626882a4804b008c23382cd08ca36b417b818300c2009434187390eaa1c0c2dd83418732042408140258d86009219ac0230e3e1d52195c2a913ca08b2012c0230c260092166c25305990c4e1a18620861b008c5fe42cd88ce012c16642f788ce0bdc1d082ff895a02147e942f78046119c22f84650a8e00e43108d1685df008c8c542e3812e0aaa170c38305ab107c155416180461a0c3aa874102c10b0e011834c850b061c1cd424381360aaa11cc219013d07c60d9838b2135061601180f080031d240118001055606140f8809f04b2143430682430472280a121c0230e8a096400d82ab0a1a0614000834904862a4405087e68487)) (q (ReplayFast.packedGroup 6 0x1454155402b9e1a3c3c1ff83fd1bce3c442938681054900465f782aa801b25040f7400983061d2400680110066017401582a50012007c09880c1026e197c3a7806d091e14bc071406d9f721cd41f382ab041a061418c830112d605b4037946280bb01741558115006600440068183003e14541f391cd032d01761fa811500660044006818300ba01945d9801e80cb0244212405d80220034181801e80830d241f040338a2e010403683ef09da13e427d80650556197c02e8033001200443a485770afe1d3c33f81610a1a4ba411d833706820afc976828c80db0034008801f008200cc33180f101ae1cd407087490cea1e0c3a782770ce2017410385770cfe058403680fd0d7a179c13e40fd866e0b3c0ae853b13aa0cc41a7406da20a071411f848f00da14ec4ea837b09fd03c60068011003e010433a8033030605f4589867f02c208fc19b8cea81c3019402e81830315019602e8011001a060c1f38515285e4e2c025801e808300cc020806501fa00cc020806502fa081c297848d0922139c1f780af0b1222d489e8165190d01060e08589038214bc90085630a921cd402e8033001200343a48183030a0c0415181cd02da1b2402086e680bb004400681831f72143c02e942f20e219fc7bf801f02664c1202ec011001a007c0198183015622c46b98f508067004400682a48023038401980110b12050c008858901c2017415580330a5e4d4c006818300560a440be82ed0432088c04f861b0c1a05d2070c033002214cc297800d01c2123c27d858903be0a4409f806481c3010c01980110a5e4d4c2af8563040600343a4805f01c2099c3418039052219c410e8219015e15b4058817d0d7a06a439a881922090386008804300ba0aac2af85630a921d240c1809f013a18340da8a090e6a05b40e6830122c60a8a02ec1830022157c8f1852f07ce1454900867f083500ce0c180110abe478c2978033235e4d54a1740338306004429785630e920aac01993550922197c02e8735026e061418c830105ee0ee4151405d830600cc1318bb280670aac00881830092158c2a487490afe017439a80e10dca04cc0c2831906020bdc15183bd00161b2434f81a30dce00cc306823881c301740088589028101760c1804901c2029c008802b0b121be2008c1830022048c08080f1001a017434140fd83da120202ec123002200340a781070522060c00884890cea19c4091805d0aee15b407e817c829f00340bf412381e200343a481830d061d3c32f81f501c503f6101822304420ad40e940e38e6a3ee47d4818505560c6418082f7077225aa037d05923650176008818300ba03f4091801101e2003401c405d802203c4006818301c600e6341851f052100460088039060600e4015801101e20034341814f040615dc148811703fe198c2d98359008613ec1f780f500c900e601c801101e2060c02e8095027901760e4805d275601ba02ec13700ba1632037cfd507060aaa01cc01101e20034341814f0e92060c2bb84d500de1cd40e480390d3a05541b782ab02ae150424784e70b1a04dc1c1406f802203c400686830ce200ac0378291022e198c13f83e71db101be1818011829e4f1c0084023804601ba084c023021103e601180f88503008c140435380461c620d3c023034d0a36011828c8697008c5c3434780461b12157c023055d03be01180ee8683008c239432f80460d2a07dc02301f50c660118426862b008c1b9431380460ec2183c02308710c060118a0085f7008c22b42f780462482106c02304190ba601184bc85bf008c22d41cd804607320b6c02302d90b66011837885af008c80842cd8046353215fc02327350a9e01190fa8513008c1a341f9804607e2142c023124d091e0118c76847b008c660423180462a52115c02318bd08960118a84843f008c552421b80462aba10ac02311b5081601188d683e3008c1cc41ef80462fea0d8c0231801068e0118a28824f008c57a401980463012008c0f1001a1a0c338814f0406068c10e821b0022123c3cc83008023008c0f7814f01e2003434186750406068c00c84b1043a06c410d82190ce21d3c3a481830aee150c21b84850022002434e81f10d7a4e6c40c839b06c606a416f868f02f613fc2c589af024e00aa0f8c02304061d8c43d82091f4e0a144ea41ef8c7e068e01180f1001a1a0c33a8671029e080c3a4818303460f9c28a91af0836478c2f287b501621c2c16b839b13a9068e0d181c183ea12020dac0230e9e006c005852513ea515c56341a3855603c40d181b50c1a027a0dac02b0556060c0ba809e834700340c180431db203840bfc065052105d601180751bde4b4c1598bfa82af008c1018229044a168432c8d4d0a860a9a0a7c0f1001a1d243418675029e0a443c184e70b1a07b4006829103ea01920a7c023001a1d240c18873029e514439a8340829f008c07887490306053c0aa82ab1faa027c306838317661cd409b839902123ad20aac04927563ea47be813701c1053e01182190e9215fc0198a5f001629b2078c183029e03c40aa843702ae00ac0ba82670cc2045a0bac5d90c3617c42fa849282af008c0788155086a150c2a08183029e3f5415585d9040600343a4873502ae186c1208267027a48f405880110732042412f80031bea3c2c33d8e5882ab19fc24840f18cfe12040aa80f1029e) (q (ReplayFast.packedGroup 6 0x1c9c02b4109855e29aa000c1090001048e0fa8058821319dc1388212820f19cc3c98ae313ca19f4169830b078503f61a381088193146415540a984c62342044c25d126d01ee74981a880e7007c15280730d2202ac270878080e701cc0154071854a0cec00f4067804a2d6201bce991b9e0954755403194ca006c186402d9a7e1d32015c037005600c402584670aae17741ef84ad0a22514435c86a901ce02a403384f307d2103c07e86250abe1304261802d0192095c1888321047d019e01b802b0062119ca28855707be144445c802c80c308f400d8abe806300ac34082e0805700ac02c8037023e00c4a28850900f610241394031806e00ac02c811f014e0aac018865b06f900c6015803100b200dc08f80a70252196c348403180b2047c01b803104bd015e0018f1d06fa0a2c91e8f0e8057015c0128037005a4a9c0154057806e015c03086830c3200b2030c03700e2015c01b806109aa090430c825700b5018617092a70a45015e01b802b00963f54083402b855600dc00180570306097c14a828b0056019c030923d1db9019e91e8dd880af0aac01b802d0482000c170825f0cfe0a5402b8003052a0aac03383ff0d4a0df2033c2ab0482045479c8f3f1dba187c12d8efb109e1a9c00d849b14d1018601b83ff247a0df202bcdd904b6015c0998dce806f00dc155812300ce000c030812104be0ffc14b8e30806f019c00f812305c217640448291027a00dc30c8143044e08a4148801f137a075c0ed82fd0b4d00de28f80368247048c033801f09aa022409e86190071048e033801f004a3f52080c6110555019e340806700a6094c17040fd8a6218a415485da81831c9c04840678d02019c04440a38ad216ec3944089824a0162042c6fd0e5101f66f480fd1e3d01866f482971b79016e170805b01820324030806704a6014a033c13d0c8600e2030c2e100b603040648061027a050c1f8809f04d617940288fd523c64bcc288900b0112019c3418291015e15b43ae81a880cf0b8402d80c10192018404f826b1faa0fd410c8051022a19f487a808500fa1dbc0514061813e009437f84cd052204f405785af00c2050c033872f07661eb48204067804a16bc03082ff099a4bd42b28705045e044c29a80670f7a064c19e819d22024f3c3d187d281930b84064802501b50326016826b01920d0c94340c985c200b413591e31faa179497f86830202140406880c882030c2c18482fd1da6110c11640c9805a09ac91e80c902821a0c1708fd523c6144421184fb0112402c97985e525fe012c08a83e30876039c08086790e8203d40d4833d05b20af477c8f35265a12d2080c26b05c23f548f18511084613cc04492ff0c5e19bc0808483067a064c07c85711df23cd46fa8f330dba39d2080c62f029a05ac11640c98d06000c016826b05c23f548f185110112402c97983f525fe012c09980a7247a039c0898b4f0e8219e430e8e991d563a2c74b85bf037903061708059023e049402580a702c2080c0608fd523c64bcc28888a107c503061708125023e029c1568003087a009414d80c101923c7c7788f1d106e3c22064c1291dfa3d041378f0e818337a46f18dfb04de379a02dc2e100b605840fa80c0814b0c2c51840a38f9e028c15c8f2281471ee43e78d2905723bc2042cde91bf237fc6f384211b79016e1708059023e04940c1930480af378c6ff8df90e623712024c13f03ce016201ec1390fa2016201dc15b12e900b601e8049013e048c09b81310d86486c01682e109aa1ed42f280db06120bf43418fd523c6110c80c8ed3045900b601e80492436027c0918137026204cc08a85d9136a148c01793fd05fa036c01d867f05d61b0c001809f005a015c6ff81011e45015e2ec800300b6015c7ea91e3082a184480c90b7010a0cac2f484fd1d7602c202dcdc51bce016c6f1403b85fa0bac2ec93fd0d86000c2fb8147121619fc1fa802d010a00ec6ff8f3f1e2a188c052403b80ae37dc6e28dc70b92111401d836080af187c05180a51cb6015c43740a58b92111440688f081473c342db8e50810b021427285d923c6344420a9019216e3b4c2f4807983e608b2016cf1d1cba3c3c7a28df91e8e39dc797862311d60aec2e38685005a05143e087c7003602943ea878b0ece1fe42cc88df0596057c7b7937f0ccd00f604f8123026e032467c813302620914379867f0bee242c001803d1efe4da4196807919ee37146fc86911bfe344406d84791bee11146074079849e3b7c7268d5b1dca34442db8edc807b1bcc12285f70262000c6c48f8d007a093c76f8e4d00f23b7201ec0031bb237e43488dff1c0237dc30f8445007a028c0c98fb48193048c099809f026e04c412286f30cfe17dc48580031b0235fc78e8de91ca63c8c2db8f1b1f1a344420a80c88263234434086f28247027c74c812311a21a0407841239d32027c0918dcf02621a0c755824b1a023a2a098c1231b9e027c33f8eaf026200bc3ac8e6c8263000c30f8ea90262391405f8e9701b6407c99e87c71d4e1d9c41041239d32027c039825504923aac74585f71fc60502070c17901c1041e27182a48203092478140fd88023c6a056ccf1050e1c8405640f18f4a3a02071cf1d1e3e0ff478d40e1912612aa060cfb906b902460298ddf10fa1d32037c3e7055501b601284cc80bb159c01383aa8067) (ReplayFast.packedGroup 6 0x46608c813882930e241af8046822b1e7c011406d8d0601b416a40678fee019c26640d9885e045204ece9509fe027406c41078722041c875414781b601620a2c5e101e5050e05084fe8283032409a81a0827f03bc9c480e6822b01bc247409d822a0272085c1150215043608a810c827b04540fc40598286016209cc13f00b104de0a080588133026402c413585c6016206dc0db00b10236046805881a3034402c40d781ae0162098c13700b102060408058825b07a402c4129826604a207dc1af01f500ee01d8e128257002c116405580aa485a041c6890c61004e2da80828023004c00840b386b602ca090c02d067d045e016858081ff00b416340f98bb20b4207ac02d096d02761fa809c81e70fd41ee40ef88460aaa075c41b0555039e20e82aa81c30f2415540df879a0aaa06cc4110555034e20782aa818b1864155409981320aaa060c3cb055502fe30a82aa817b104c15540ad88320aaa054c4170555021e04382aa8127024c15540a38a220aaa050c3eb0555026e1f482aa812f0fcc058409587f60a12008c097003607ec093801102e249e42e9801901171d140844011802220bc08440118036049c0d2809703f605cc1428711058604b40b4808b0a162fb49958849109a044440f885722e60dac04a92050cbe19dc571803101de0f4c35b800d1362004204ac0eb09f20d0c04f8f5f22320aac3028c37076603ba045c1090056006c14281a50a16270c3e2844900b202e406281510102025404581ef056a15940e88067069a52c204bc085003615fc00140858036049a03ec3bf0d0501c604a8058804f1a5434f8109005a15a425b808480070ce40b88071045a000c013822524f2086a013c027005a071c43b8f99109a0d2c42b8567058e1a543e181fa804f071c0d380f906a621dc424811122e6091c6bc822a800705c400181911f322d5a001c071045a00b42058567004e000c38188b7058e07dc18b833d0dd1000e038822d004e144c2b3802d081605c41f9807d00061a54a5584cb0e52052415485e50b9e49f203ec881111642a443b82311af2086a001c1c7034e01c4116802d08161c440b883f30a16000c03e8231042a081410d93fb035a360c44885bf0c463dbc162854d10d2087c2ce89050c0e0aaa03ec0270a26159c016840b07e6142c0e3887708921f1442481510172044419e8777099608dc1958035051e18cc21680fd243d01c60b8874502124acc07f874502122fb4426885710961f6c0b886a1038e01f4a2c867f0cfa01c40848b5722220642038d4590cde19cc1c694650dae00842bd83f3095a144c6cb832f05820b74571809702a2059c04d807102b2072c74a81608137082c17c40979b2e12b419e809f15820aac1e789b1083e35744ca8281035501f63a2810902e2174c0fd4065805a0aa40798728809b045c011c13d00b1005601180510bca478c9688015105e08dc12b8ce50f120116120805a802b064c8f18163105e01447ea85110406008c0228015009a0f8a022d1e30406008c01681e3008a034498286f900b10116016803d015e102c1484023808a008c2f291e31faa4b44417809b046d008e99e804500ca3e742f0918125a23fa420b84110e3e1c8c04b882f07e6026c04f8059095a021c3a7819901420a9c0118d2d00aa46e40b8826915b203847479271041e0c7c03e845516d5028625684f7070a05dc376828e80cb0194417869b014214b429e87288143063c0228065105e0f647f485a30b3e13941c3874506721b6a032c02d08160fcc02280650142025c04392c3190e0a3c25980a30e524b4404d8d1f0512065416d40a393c214c429b8703037d02868d2856713310196016806501a2007a032c02d0142019476c40a1832a00b4022801d09963fa42d1817105e60b9c172831f0e0606aa048c039003d01f619283228073102c016c039005a007c01580ed007200b400f85e3007202a4016c07d015600ac016878080fb00ac01c824d005a0a94a2880df04a610cc92d403980560284060865128a200b60168131007101ce20f807d0555015e7188edd05263c6a01cc07300ae024401c40738072177c076802a807f075407a4039807e007c05685e300e6028c01c86bf027a026411440a3807e04e400f4073807e007c03982ab1faa04ac0518139026902b601f80a9828a0a42051c3fd024101ce01f802508dd00fe098802d807e02fc01f802d00e648f423e4073815a00fc01680a900e6034c18580a2815b00fc05f40a9805a036401f80d3015a02a405140ad807e015c152865d0c420f1c39440a98b5a11f201fc651005a00ac01f80e7074602a402b80ac805b0bb405e8057028e00b4709414789ca1e9c01540f583ae076407a414580ae1ebc39441338406081c08741298b5612c416440578e4e159c2b4812923c6015c0a2814702660aac09a83fd025738c40958f1a826b3c7c0958e34826704a43938145005604cc297814705da04d404c87330b3e16848d7874513f1051e3938569025200ac099923d026e02fa0a2c1290273149c01541338e4e159c2b4812923c6015c2b1805928a204cc15587250a3204e429385d9083a0f9c11a861904f611fa09cc05902660aaca2891e30a32107c20d809b07ce05bc11a4133894e128c18a41298e4e1c941368129003e04c609b802a82531c9c23e40578ad2015c393812080af)))) (q (q (ReplayFast.packedGroup 6 0x139417f813d03661f840cc808103b60132040c1b3252901d603a8de880d7086404680db010201442c38291016a09e43fa84e50bca0bfc1018135006631e406583c5025a01ac7e280ef03e604041e080b10d1e0b5a05ac0510bca03cc059c0330153486c9fe90b88103036c10c80510046161c3fa80db011a139402885e505fe080c09a8c79010203cc0ac8c870152159405a83588153120c05b80f6811b1c24381808c812f0acc00d4093a6ea18d49cb868280130024183408580120bea03fc00905d1019600482de80b7002452d405580122a3201ac00914d9005e0048aca80270024533401180122882002c00500260044309807e8023004c08b80f507ee022c00289a5097e0f5421985350a761d141f982910d063ddc2fc85fb08a613fc0088187220a2752009c00510e215a407a802d01aa004c080809b0d0617f400b846b01c2269407287b5048200d413180ee806b02a402d4017800a21c4009809b020203d4045845f134a028c0754013800a03d401680dd01b6167c0c185690e8a0fcc0308013134a15d419a805506d2144c00b86830c260a2200bc5f90bf6024c27f4013830600b406d806101ba0354002859f0e8a03d41f983f9225a0f1c07980130f6a184c34185f9002e00cc05d401780120b7c15b80cf03e23992009d12d0a6e14f41fc802d01aa001407a810f1eee1a0c2fa85f303124402002c56901ea0fcc002812107f244b40328701078e17941f0400581ea0fcc0028013022e0fdc2188035028a014400f4013801200140c1874501ea00b406d80170d0602142d08431072a19c42ba80610126004c05e8de505be3ccc46981dd023d024e004857d056e033c690408581ea005c341802d01ba00143a283f3006a0514930867880c3127403040178306001401680db0c0a1a54371888b2152445c0cd4005830603d40168017017e03142ba8085000a025c03f868701b6035406e80c9019a00dc09e857d069e0c3c14440178ad21d1407a802d07e61a0c04280350cf215e49309169085e036406f80c10412025c06a81290e1a02cc06d8093002d02ce8bc80f0802f06e400b86c6812703d404286830ad21d1433c809322d102162b480f5010a4b22049c0f50d06024ca078241005a03741f987df01b20ad43ce805f00b5024e004874502e203d41f9810f003e0e544b380350fbe02cc1ab870d03660c1c063408581c246f203fc0f5022e1ed400f40338192144c079401b80120642008c3f30296061c9ab40098012054c00840098022060c0044019812603b2004c011001200cc00c801b03de51d401840338022048c019401980320212019c01100363ee407c81ef16ae039c084803300220024018869f00e204d403f809e8067006c00c80f903de039c08480111f722d5c02c80b90056034406b8009006204dc4198113006601ac09f40f983060042078c10501b103b60438c86803300440f68fb90672006c0fd8b570022006c3a781090d9a1d24a6180191062011a073c74f0021032e09a8146812304f409a408b8a5e474a013c17b0285004600d81b104b2049c04881ef004e2d5c0088513008e453400c808b002204ec0234027803609640d88f5910963e5c424809103de049c013801921e207ec19c90f302e1009e7ac884d10ae140c00d8f99004e05c419c905503f5024600d8259024e06c421e80ed094a128424b8135019200c403780e7077621dc0658b57027e478c8cf804b01220422076c01b04b2049c0d885510b0a212408880ed013e03c45ab8011008e476c19e81fa81e3006c0d880ed013e3e641a1817081db006c0d8855104b2161442688571096412409381a51292032c5ab8503174a05c419c81fb16663c72065c84b20da2124088801b0022011c6bc91db003207ec3a28339039e42c40b840bd827a3aa2055c5df0e6501862538060811f026c077408d830608b2044c4a7033500ee36780d70075010e152846700a500ee02c8099011a1b3a01bc09f003b3a6400e803704923a2a00ec0031b9d001e361832b226e11d40f98687024208b2001c043000e00743408291017219fc120803b0dd618140cd850b011204243a2882f011e064400c8259024e4ca400181fa811f142c00d8a6d14ce1b248a88f588113066c2858711126608b4425884d2092215c88c808900360c6a044c19103f649b4024d459008d010e003801d0cfe1a04148824100761bac30287490e9e3ee40c185170b1a14c429993550212010c5ab801901961fbc16680fc8087006c0958a6c800f001c6e780371d16092474c4007800e00dc736402f81560842003c01d2682010c120802f0bb203e4003819f011202f4024805f0bfe02bc3e6800f026a31e42a1810b0ada1232044c18f268213942ec928b0f35001e69c80071a0d00de01b80630a0a0072031c6f9026d00f6340847c806f09043ac801d9d3203c4120808f0272007446885df006e00ec32480ed007900de120829d02920c9c08e401d829a04e40478037003a0a6c0448148803b00dc09c8e9904820a4456c859f00c6010c1018119003a053c15a800e829f40bc14141199c2e010c2ff81191c89053609c824100761d94341413982723a62047c2fd1d32090404781399d16092c755411da522391474c81391b9e047409b413984c23aac128826126ca00ec09c814d1d5e0dd4754414d9cfa234434141399c2e) (ReplayFast.packedGroup 6 0x16ac2d180cb01ae000c020816105c20f7c29486cf014613ec27c84f3014208ec19e823e8033003c00382e0800b1d1408487490009005e08182e1001e008426783bf002e02dc00c4021818e1a0a00bc2e1001e058402986010a51001e0038131052218ec01c81090dea006c01081090dea440c49d80e9002d00863a4893b0335001e0cc80070d06080400cc7750045001e04880b501a2008a002d2b30335000e002800300d900160c18007004a000c26686c30042001406a803d005a0054030822d0e82090c00c809f1ed601f2016c00506260082003c021008a000c016800f099a0084021800702c2031c2fe89cb072a117c23280250d86035406e803d0cf201843a080c100f602ac034808700c501160028312805b0094003803d01120b52012c021000a00943a0822c804b00f405e8005045a000c06a80dd099a1b0c1cf80210cee1ce4012800301aa001c01e80af010e020c00a810d0536012a012c0210cde19dc00184cd000e010400781b705c2226c2c94021800e1a0c2668003800e009401082d503320084012800705aa090c0014021804a001c07180570079001e0038199008a000e001809e800f01140c18005045a19fc01680210d021b0c04f803d012e013c0038075017d008619c8391004243aa003c093000e1822027c04526d200b404f803d00fe047c01b81db016101160c180050212181401e834302e21a84371888b2152031489f819a805b00140848183007a02f409e801d013e03142538084800f060c0028025001e010c035822d00f2024a002c005007a001c04b8343013d001e01680f5000a1e542b48045000e0864235921b01150116039802d01ea01140c1874501aa02e42b48133000a00f4072867f0d2a1ad438f8329009e01041d2810100c202f404e8054809f00b407a8045000a1e5403980d50ad20394066809f00ce043c3a285a9086201ac3cd804f00ca02b419c936901022baa066c067000a1ad407a85690266184c06283a501e646f2039c0050686060c01680f5008a027c34187450266001419c9365019a01cc003885c819b0ce403e8199032a063c17782f101f64b1a02ad4a30386066c88b884d10aa215c3c386e120aa04bc20084b900a9009e1a4802681970d2408a4047a8ca011a063c349078502ee07f804680f701ec023407f869201fa032c34900c902de1a492e4816b0d242b640b39032011a057c815008d02ae0e9804681530d2429540a5a45a011a04ed0c3008d026e8aa8046812742fc023409186923dda047c703008d02363848046810f06cc023408386ca011a040c3490ae101f610b801c80cf1acc00240578562006a01ec067007a01b4012846f21fe015c015807780e202aa033c03d00ce01b6266804480d709e40234067807a00942378681026a0b5201ec0db007a04c4015403d80ce036c03581370a4e00f2035c0db0cae00aa033c0db004a00ac098806b00ce00aa035d4bd01310116022846e80cf04c401b4057a646015c1fe8e9080c704f4031405f8bba175c3414051a0fa011a025c06902c10116007801e805f007c152804b005d005602f810c801f011400780150f69011600785e506a1005613282570089003e00391e3001e157c052400f800e005400786050672042400d819b0a162fb44268857053d003e10c803700ce001c8f185e500a21b3c051821909ca080c048813d014a06342988533001e01dc04784f9014202dc64383bf01a202ba033c30b000e478c10c809f02f2179402886cf0146005427282ff225614cc033806b015a19b4688833900d9019e0bc800723c605a42f280510d9e028c10c84e505fe080c19c81a10fde07840a0809d010e1f3417883c500ce0a442b884cf03e501b69f982fd045a1cfc2d280b480d7001c8f1912b0a6205e42f280510d9e028c00a821909ca0bfc035806d09f20664077406d80a202da035c20300d613fc116809b15c601f2035c203045a01e439e84cf0d05019e17e81eb014901361c78046807f1694023403381d2006a013c1070459001e1018007004e021c05681350306086401f82a108f61794028803309ca0bfc0bb809d0d0617e42f2820306561cf4116912d0672265a01fc007004e04d40c180930bca0144019821909ca0bfc101858700ce11c43fa8431086600644ce8177060a02748968078804f179402880f3043202ca003c1830bca01440198219011a009c10c80510b0e1794019806b09ca0bfc10180070cfe0134077829109f6028406d87e1010200fc09e4007804e08640288587012601ac27285e505fe080c036810101061fd414d8369000e3442041c4e505fe1f840fe8546804f01442f28033040602a4079802700da04041954027843201442c387f705361794019806b04061ce433f862f004e023c041812108e902a610c80a8804f151410c80510b0e024c2f2803300d6139417f82030c5e1ce419993e10e1e2674895868d01e6009c23d87f6809b0a6c2b6804c816f486c3494093843201ac23284630ac215942b48093052204949a786830ada046a049c5e500a203cc04f803305fe04d414880cb009a15b4049812d00da034c1168d2d030202d603f80b19df23c641248df4815f0a44057804c80d731e410c80510b0e01ac05880d504ee0a42058c5e500a200cc1018c8702f6020400c808d815203ca040d3fd034101ae0c1806b011a)) (q (ReplayFast.packedGroup 4 0x84409240118e8a003c04d807f00360424119850b0fcd003e00d80070e921d14084813d1261001e003800f00e200da007c0070022003c0628036801f00ac008800705aa003c00e8e991b9e3aac7408b910b8900460158011000e008400e809f00460094007801702c1009601080071d4d008e0038ea70006175c02c80d70d9d005e0018007001e00ec00b813700b213140e28677018e029c0348051022500860038ea9000e0ffc6e740178006017c01d4011802200cc0cd4011800600340088007003a3aa404f84a100de026406280c901dd00460188497000e3aa2004c5670175001e00d8017025a00840048023004a001c1a18bcb013e0e9c461824b00220c7402d4007804a005c011812d004200248d481091532001c0b888e30f661a5405d85670531009619c8171025a00840048023002e46a408480390d86001c0478d0f0f661a54059805d0025008e01a8021800604b400b850b000e004400692670a9a016c2c183390e8a011c024884d02e20424018865f10ae134c87340198006003200bc01b0017066c00582330069001e003802b0262005c00f80a900a5005e003802b0262149c00b80770521005e05483450d05001e00386050246005c3a280650336230c01a4017825a048c00d810900220ed40cd4007800e006400b85b10962) (q (ReplayFast.packedGroup 3 0x147f6805a800300040018007000a0034252927b00120ce40b840098d2a238c350801300120422000c50b000248dc01a4005806a00060018007001e05e43a28109000a00fc02680af058200040b886a10466142c499884b109a1f6c836885705ea1c5c371820b0c761814017801f26aa0b82000c7490336000c00680010e8a04240078005009a05e4057808d010e02949a3803f000e12942a7805b134218141a1819905fa09d2002c0030e8a04243a4801b001e001c37a800502e208cc285893320a2215434a869f100a437c04a800d00b6004c0618029004d0006001800f02f2001c00883910002079481b81bb002a) (ReplayFast.packedGroup 0 0xd800b000e000444590a924260062000c001000e00649098855100a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33680 : (runProg 6 (evenMask 217) (s33680,get4 s33680 0) p33680).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1957 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [40, 46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6259 := (m.poolC false [15, 29] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6285 := (m.poolC false [15, 57] [40] 0 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  intro h16 h23 h30 h60 h64 h76 h78 h87 h88 h92 h94 h104 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s33680 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3617,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4843,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1853,(R (R Z5546 u23 23) u87 87),Z1853,Z1853⟩,⟨(R u113 Z2617 113),(R (R Z6854 u30 30) u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u76 Z172 76),Z3858,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1093,(R Z5126 u78 78),Z1093,Z1093⟩,⟨Z2021,Z5688,Z2021,Z2021⟩,⟨(R u128 (R u120 Z2877 120) 128),(R (R (R Z7298 u16 16) u30 30) u94 94),(R u128 (R u120 Z2877 120) 128),(R u128 (R u120 Z2877 120) 128)⟩⟩,⟨⟨Z333,Z4296,Z333,Z333⟩,⟨(R u92 Z1337 92),(R (R Z5233 u23 23) u87 87),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2242,Z6016,Z2242,Z2242⟩,⟨(R u109 Z3139 109),(R (R Z7535 u30 30) u94 94),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u107 Z554 107),Z4560,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1598 u23 23),Z5380,(R Z1598 u23 23),(R Z1598 u23 23)⟩,⟨(R Z2457 u16 16),(R (R (R Z6460 u30 30) u88 88) u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3682,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z926,(R (R (R Z5059 u23 23) u78 78) u87 87),Z926,Z926⟩,⟨Z1887,(R (R Z5575 u23 23) u87 87),Z1887,Z1887⟩,⟨(R u49 Z2687 49),Z6939,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3881,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1140,(R Z5147 u78 78),Z1140,Z1140⟩,⟨Z2060,Z5741,Z2060,Z2060⟩,⟨(R u60 Z2959 60),(R (R (R Z7344 u16 16) u30 30) u94 94),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z363,(R (R Z4379 u23 23) u87 87),Z363,Z363⟩,⟨(R u92 Z1388 92),Z5268,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u45 Z2307 45),(R Z6148 u104 104),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u128 Z3186 128),(R (R (R Z7656 u30 30) u88 88) u94 94),(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩,⟨⟨(R u76 Z613 76),Z4676,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R Z5420 u23 23) u87 87),(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2507 113),(R (R Z6594 u30 30) u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3735,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z989,(R Z5080 u78 78),Z989,Z989⟩,⟨Z1949,Z5608,Z1949,Z1949⟩,⟨(R Z2757 u56 56),(R Z7022 u104 104),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z262,Z4032,Z262,Z262⟩,⟨Z1254,(R Z5176 u78 78),Z1254,Z1254⟩,⟨Z2198,Z5769,Z2198,Z2198⟩,⟨Z2997,(R Z7390 u16 16),Z2997,Z2997⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z4403 u23 23) u87 87),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u92 (R u76 Z1451 76) 92),(R (R Z5332 u23 23) u87 87),(R u92 (R u76 Z1451 76) 92),(R u92 (R u76 Z1451 76) 92)⟩,⟨(R u109 Z2325 109),(R (R (R Z6259 u16 16) u30 30) u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u128 Z3246 128),(R (R (R Z7782 u30 30) u94 94) u104 104),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z4758 u78 78),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1749,Z5498,Z1749,Z1749⟩,⟨(R u49 Z2524 49),Z6726,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3794,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1025,(R (R (R Z5106 u23 23) u78 78) u87 87),Z1025,Z1025⟩,⟨Z1979,Z5654,Z1979,Z1979⟩,⟨Z2801,(R (R Z7141 u30 30) u94 94),Z2801,Z2801⟩⟩,⟨⟨(R Z295 u78 78),(R Z4160 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1301,Z5206,Z1301,Z1301⟩,⟨(R u43 Z2225 43),Z5841,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7456 u30 30) u94 94),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u76 Z488 76),Z4493,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R Z1514 u94 94),Z5357,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2357 109),Z6324,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3324⟩,⟨⟨Z773,Z4802,Z773,Z773⟩,⟨Z1784,(R (R Z5525 u23 23) u87 87),Z1784,Z1784⟩,⟨(R u113 Z2556 113),Z6795,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3632,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4854,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1861,(R (R Z5554 u23 23) u87 87),Z1861,Z1861⟩,⟨(R u60 Z2637 60),(R Z6885 u16 16),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z177,Z3862,Z177,Z177⟩,⟨Z1098,(R Z5130 u78 78),Z1098,Z1098⟩,⟨Z2038,Z5700,Z2038,Z2038⟩,⟨(R u113 Z2924 113),(R (R Z7308 u16 16) u88 88),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z347 u87 87),(R (R Z4314 u23 23) u87 87),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u92 Z1347 92),Z5241,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u43 Z2247 43),(R (R Z6065 u30 30) u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u109 Z3147 109),(R (R (R Z7569 u30 30) u88 88) u94 94),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u92 (R u76 Z594 76) 92),Z4570,(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,⟨Z1608,Z5388,Z1608,Z1608⟩,⟨(R u128 Z2477 128),Z6504,(R u128 Z2477 128),(R u128 Z2477 128)⟩,Z3412⟩⟩,⟨⟨⟨Z35,Z3690,Z35,Z35⟩,⟨Z932,(R Z5063 u78 78),Z932,Z932⟩,⟨(R u45 Z1892 45),(R (R Z5586 u23 23) u87 87),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2712 113),(R (R Z6962 u30 30) u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3885,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1145 u88 88) u94 94),(R Z5151 u78 78),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R Z2072 u56 56),Z5753,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨Z2971,(R (R (R (R Z7364 u16 16) u30 30) u94 94) u104 104),Z2971,Z2971⟩⟩,⟨⟨Z372,(R (R Z4383 u23 23) u87 87),Z372,Z372⟩,⟨(R u92 Z1393 92),Z5275,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u45 Z2312 45),Z6184,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3209 u94 94),(R Z7668 u88 88),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u45 Z631 45),Z4692,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R Z5425 u23 23) u87 87),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2511 113),Z6624,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3758,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z995,(R Z5087 u78 78),Z995,Z995⟩,⟨Z1957,Z5612,Z1957,Z1957⟩,⟨Z2769,(R Z7066 u16 16),Z2769,Z2769⟩⟩,⟨⟨Z269,(R Z4128 u78 78),Z269,Z269⟩,⟨Z1278,(R Z5185 u78 78),Z1278,Z1278⟩,⟨Z2203,Z5777,Z2203,Z2203⟩,⟨(R u60 (R u43 Z3005 43) 60),(R Z7405 u104 104),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4418 u23 23) u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1466,(R (R Z5338 u23 23) u87 87),Z1466,Z1466⟩,⟨Z2329,(R (R Z6269 u16 16) u104 104),Z2329,Z2329⟩,⟨(R u128 (R u120 Z3298 120) 128),(R (R Z7787 u30 30) u94 94),(R u128 (R u120 Z3298 120) 128),(R u128 (R u120 Z3298 120) 128)⟩⟩,⟨⟨Z741,(R Z4767 u78 78),Z741,Z741⟩,⟨Z1768,(R (R Z5511 u23 23) u87 87),Z1768,Z1768⟩,⟨(R u49 Z2528 49),(R Z6764 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3810,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u92 Z1035 92),(R (R (R Z5110 u23 23) u78 78) u87 87),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1989,Z5662,Z1989,Z1989⟩,⟨(R (R Z2810 u23 23) u56 56),(R Z7161 u104 104),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨(R Z299 u78 78),(R Z4184 u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1306,Z5216,Z1306,Z1306⟩,⟨(R u107 Z2229 107),Z5868,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R u60 (R Z3077 u28 28) 60) u64 64),(R Z7468 u104 104),(R (R u60 (R Z3077 u28 28) 60) u64 64),(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩⟩,⟨⟨(R u76 Z501 76),Z4508,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1518,Z5363,Z1518,Z1518⟩,⟨(R u109 Z2363 109),Z6344,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3351⟩,⟨⟨(R u76 Z808 76),(R (R Z4815 u23 23) u87 87),(R u76 Z808 76),(R u76 Z808 76)⟩,⟨(R u107 Z1818 107),(R (R Z5531 u23 23) u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2575,(R (R (R Z6820 u30 30) u88 88) u94 94),Z2575,Z2575⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3641,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z905,Z4862,Z905,Z905⟩,⟨Z1867,(R (R Z5560 u23 23) u87 87),Z1867,Z1867⟩,⟨(R u120 Z2660 120),(R Z6917 u16 16),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u76 Z181 76),Z3868,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1105,(R Z5136 u78 78),Z1105,Z1105⟩,⟨(R Z2046 u104 104),Z5709,(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨(R u113 Z2937 113),(R Z7315 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z351 u87 87),(R (R Z4370 u23 23) u87 87),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R Z1358 u94 94),Z5248,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u107 Z2270 107),Z6072,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3158,(R (R Z7600 u30 30) u94 94),Z3158,Z3158⟩⟩,⟨⟨(R u76 Z602 76),Z4586,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1617,Z5402,Z1617,Z1617⟩,⟨(R u49 Z2491 49),(R (R Z6576 u30 30) u94 94),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3420⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3710,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z958 u23 23),(R Z5071 u78 78),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u109 Z1924 109),Z5593,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2719 113),(R (R Z7002 u30 30) u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3984,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1215,(R Z5158 u78 78),Z1215,Z1215⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5759,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2989,(R (R (R Z7368 u16 16) u30 30) u94 94),Z2989,Z2989⟩⟩,⟨⟨Z380,(R (R Z4388 u23 23) u87 87),Z380,Z380⟩,⟨Z1404,Z5302,Z1404,Z1404⟩,⟨(R u109 Z2316 109),Z6220,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3235 u64 64),(R (R Z7703 u30 30) u94 94),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u109 Z659 109),Z4706,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1678,Z5442,Z1678,Z1678⟩,⟨(R u113 Z2515 113),Z6682,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3762,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1002,(R Z5094 u78 78),Z1002,Z1002⟩,⟨Z1964,Z5627,Z1964,Z1964⟩,⟨(R u120 Z2774 120),(R (R Z7098 u30 30) u94 94),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z276,(R Z4140 u78 78),Z276,Z276⟩,⟨Z1283,Z5195,Z1283,Z1283⟩,⟨(R u43 Z2212 43),Z5788,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 Z3037 107),(R (R (R Z7425 u30 30) u88 88) u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z459,Z4449,Z459,Z459⟩,⟨(R Z1491 u30 30),Z5342,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u45 Z2333 45),(R Z6284 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u128 (R u120 Z3305 120) 128)⟩,⟨⟨(R Z749 u16 16),(R (R Z4785 u23 23) u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1772,(R (R Z5515 u23 23) u87 87),Z1772,Z1772⟩,⟨(R u49 Z2532 49),(R Z6771 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3553⟩⟩,⟨⟨⟨Z139,Z3817,Z139,Z139⟩,⟨(R Z1065 u23 23),(R Z5116 u78 78),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R Z1993 u104 104),Z5666,(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨(R u120 Z2816 120),(R (R (R Z7229 u30 30) u88 88) u94 94),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z315,Z4224,Z315,Z315⟩,⟨Z1317,(R (R Z5223 u23 23) u87 87),Z1317,Z1317⟩,⟨(R u107 Z2234 107),Z5972,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u45 Z3111 45),(R (R (R Z7503 u30 30) u88 88) u94 94),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u43 Z530 43),Z4532,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1576,Z5368,Z1576,Z1576⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6372,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3359⟩,⟨⟨Z812,(R (R Z4821 u23 23) u87 87),Z812,Z812⟩,⟨(R u107 Z1830 107),(R (R Z5536 u23 23) u87 87),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2602 113),(R (R Z6830 u30 30) u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3656,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z920,Z4896,Z920,Z920⟩,⟨Z1879,(R (R Z5566 u23 23) u87 87),Z1879,Z1879⟩,⟨(R u120 Z2673 120),(R (R Z6926 u16 16) u104 104),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z186,Z3876,Z186,Z186⟩,⟨Z1114,(R Z5140 u78 78),Z1114,Z1114⟩,⟨Z2053,Z5720,Z2053,Z2053⟩,⟨(R u60 Z2949 60),(R (R (R (R Z7334 u16 16) u30 30) u88 88) u94 94),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z356,(R (R Z4375 u23 23) u87 87),Z356,Z356⟩,⟨(R Z1383 u28 28),Z5258,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 (R u76 Z2277 76) 107),(R (R Z6134 u30 30) u94 94),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R (R Z7652 u30 30) u88 88) u94 94),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u92 (R u76 Z608 76) 92),Z4644,(R u92 (R u76 Z608 76) 92),(R u92 (R u76 Z608 76) 92)⟩,⟨(R Z1622 u87 87),Z5410,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u49 Z2497 49),(R (R Z6584 u30 30) u94 94),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3716,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z984 u87 87),(R Z5076 u78 78),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u109 Z1936 109),Z5600,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2731,(R (R Z7006 u30 30) u94 94),Z2731,Z2731⟩⟩,⟨⟨Z247,Z4004,Z247,Z247⟩,⟨(R (R Z1224 u23 23) u56 56),(R Z5167 u78 78),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨Z2176,Z5763,Z2176,Z2176⟩,⟨(R Z2993 u124 124),(R (R Z7377 u16 16) u104 104),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4396 u23 23) u87 87),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u92 (R u76 Z1442 76) 92),(R (R Z5327 u23 23) u87 87),(R u92 (R u76 Z1442 76) 92),(R u92 (R u76 Z1442 76) 92)⟩,⟨(R u109 Z2321 109),(R (R Z6246 u16 16) u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u128 Z3239 128),(R (R (R Z7776 u30 30) u94 94) u104 104),(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩,⟨⟨(R Z665 u78 78),(R Z4752 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5459,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2519 113),Z6717,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3767,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1018,(R (R (R Z5102 u23 23) u78 78) u87 87),Z1018,Z1018⟩,⟨Z1968,Z5645,Z1968,Z1968⟩,⟨Z2779,(R (R Z7137 u30 30) u94 94),Z2779,Z2779⟩⟩,⟨⟨Z286,(R Z4150 u78 78),Z286,Z286⟩,⟨Z1290,Z5200,Z1290,Z1290⟩,⟨(R u43 Z2218 43),Z5810,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u107 Z3045 107),(R (R Z7435 u30 30) u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z478,Z4468,Z478,Z478⟩,⟨Z1507,Z5352,Z1507,Z1507⟩,⟨(R u45 Z2337 45),(R Z6304 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3318⟩,⟨⟨Z753,Z4794,Z753,Z753⟩,⟨Z1779,(R (R Z5521 u23 23) u87 87),Z1779,Z1779⟩,⟨(R u113 Z2552 113),(R (R Z6784 u30 30) u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3560⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3825,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1077,(R Z5120 u78 78),Z1077,Z1077⟩,⟨Z2006,Z5674,Z2006,Z2006⟩,⟨(R Z2839 u87 87),(R (R Z7261 u30 30) u94 94),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z325 u23 23),(R (R Z4259 u23 23) u87 87),(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R Z1332 u30 30),(R (R Z5227 u23 23) u87 87),(R Z1332 u30 30),(R Z1332 u30 30)⟩,⟨(R u107 Z2238 107),(R (R Z5996 u30 30) u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u45 Z3119 45),(R (R Z7531 u30 30) u94 94),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),Z4552,(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨Z1584,Z5374,Z1584,Z1584⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6416 u30 30) u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3380⟩,⟨⟨(R Z827 u78 78),Z4833,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1840,(R (R Z5542 u23 23) u87 87),Z1840,Z1840⟩,⟨(R u113 Z2612 113),(R (R (R Z6850 u30 30) u94 94) u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3618,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4844,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1856,(R (R Z5549 u23 23) u87 87),Z1856,Z1856⟩,⟨Z2626,(R Z6863 u104 104),Z2626,Z2626⟩⟩,⟨⟨Z173,Z3859,Z173,Z173⟩,⟨(R Z1094 u87 87),(R Z5127 u78 78),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2022,Z5693,Z2022,Z2022⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),(R Z7299 u16 16),(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨Z335,Z4306,Z335,Z335⟩,⟨Z1341,(R (R Z5234 u23 23) u87 87),Z1341,Z1341⟩,⟨(R u43 Z2243 43),Z6032,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u109 Z3141 109),(R (R Z7536 u30 30) u94 94),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R u107 Z556 107),Z4562,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1599,Z5381,Z1599,Z1599⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6464 u88 88),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3683,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z927,(R Z5060 u78 78),Z927,Z927⟩,⟨(R Z1888 u104 104),(R (R Z5576 u23 23) u87 87),(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨(R u49 Z2688 49),(R Z6947 u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3882,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1142 u88 88) u94 94),(R Z5148 u78 78),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2062,Z5745,Z2062,Z2062⟩,⟨(R u60 Z2961 60),(R Z7345 u16 16),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z365,(R (R Z4380 u23 23) u87 87),Z365,Z365⟩,⟨(R u92 Z1389 92),Z5269,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u45 Z2309 45),Z6156,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u128 Z3195 128),(R (R (R Z7657 u30 30) u88 88) u94 94),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨Z618,Z4685,Z618,Z618⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R Z5421 u23 23) u87 87),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2508 113),(R (R Z6596 u30 30) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3739,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z990,(R Z5081 u78 78),Z990,Z990⟩,⟨Z1953,Z5609,Z1953,Z1953⟩,⟨(R u120 Z2762 120),(R (R Z7056 u16 16) u88 88),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z263,Z4044,Z263,Z263⟩,⟨Z1255,(R Z5178 u78 78),Z1255,Z1255⟩,⟨Z2199,Z5772,Z2199,Z2199⟩,⟨(R Z2998 u124 124),(R Z7393 u16 16),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z4404 u23 23) u87 87),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u92 (R u76 Z1453 76) 92),(R (R Z5333 u23 23) u87 87),(R u92 (R u76 Z1453 76) 92),(R u92 (R u76 Z1453 76) 92)⟩,⟨(R u109 Z2326 109),(R (R (R Z6260 u16 16) u30 30) u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3263,(R (R (R Z7783 u30 30) u94 94) u104 104),Z3263,Z3263⟩⟩,⟨⟨(R Z696 u30 30),(R Z4759 u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1754,Z5502,Z1754,Z1754⟩,⟨(R u49 Z2525 49),(R Z6732 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3795,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u92 Z1029 92),(R (R (R Z5107 u23 23) u78 78) u87 87),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1986,Z5655,Z1986,Z1986⟩,⟨Z2804,(R (R Z7143 u30 30) u94 94),Z2804,Z2804⟩⟩,⟨⟨Z296,(R Z4166 u78 78),Z296,Z296⟩,⟨Z1302,Z5207,Z1302,Z1302⟩,⟨(R u107 Z2226 107),Z5855,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R Z7457 u30 30) u94 94),(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩⟩,⟨⟨(R u76 Z489 76),Z4494,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R Z1515 u94 94),Z5358,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2358 109),(R Z6328 u104 104),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3325⟩,⟨⟨Z774,Z4812,Z774,Z774⟩,⟨(R u43 Z1789 43),(R (R Z5526 u23 23) u87 87),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2557 113),(R (R Z6797 u30 30) u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3633,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z883,Z4859,Z883,Z883⟩,⟨Z1862,(R (R Z5557 u23 23) u87 87),Z1862,Z1862⟩,⟨(R u60 Z2642 60),(R (R Z6892 u30 30) u94 94),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨(R u76 Z178 76),Z3863,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1099,(R Z5131 u78 78),Z1099,Z1099⟩,⟨Z2041,Z5701,Z2041,Z2041⟩,⟨(R u113 Z2928 113),(R (R (R Z7311 u16 16) u30 30) u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z348,(R (R Z4316 u23 23) u87 87),Z348,Z348⟩,⟨(R u92 Z1348 92),Z5245,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R (R Z6066 u30 30) u94 94),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨(R u109 Z3150 109),(R (R Z7597 u30 30) u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u76 Z596 76),Z4572,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1610,Z5392,Z1610,Z1610⟩,⟨(R u128 Z2480 128),(R (R Z6570 u30 30) u94 94),(R u128 Z2480 128),(R u128 Z2480 128)⟩,Z3415⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3691,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z933,(R Z5065 u78 78),Z933,Z933⟩,⟨(R u45 Z1898 45),Z5587,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2713 113),(R (R (R Z6973 u30 30) u88 88) u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3886,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1146 u94 94),(R Z5152 u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5754,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2978,(R (R (R Z7365 u16 16) u30 30) u94 94),Z2978,Z2978⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4384 u23 23) u87 87),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u92 Z1394 92),Z5276,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u109 Z2313 109),(R (R Z6198 u30 30) u94 94),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3211,(R (R Z7673 u88 88) u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u45 Z633 45),Z4701,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u128 (R u92 Z1658 92) 128),(R (R Z5426 u23 23) u87 87),(R u128 (R u92 Z1658 92) 128),(R u128 (R u92 Z1658 92) 128)⟩,⟨(R u113 Z2512 113),Z6640,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3759,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z996,(R (R (R Z5088 u23 23) u78 78) u87 87),Z996,Z996⟩,⟨Z1959,Z5615,Z1959,Z1959⟩,⟨(R u120 Z2771 120),(R Z7070 u88 88),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z270,(R Z4130 u78 78),Z270,Z270⟩,⟨Z1279,(R Z5186 u78 78),Z1279,Z1279⟩,⟨Z2204,Z5778,Z2204,Z2204⟩,⟨(R u60 (R u43 Z3007 43) 60),Z7406,(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4420 u23 23) u87 87),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1477,(R (R Z5339 u23 23) u87 87),Z1477,Z1477⟩,⟨(R u45 Z2330 45),(R (R Z6272 u16 16) u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u128 (R u120 Z3299 120) 128),(R (R Z7791 u30 30) u94 94),(R u128 (R u120 Z3299 120) 128),(R u128 (R u120 Z3299 120) 128)⟩⟩,⟨⟨(R Z746 u16 16),Z4768,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1769,(R (R Z5512 u23 23) u87 87),Z1769,Z1769⟩,⟨(R u49 Z2529 49),(R Z6765 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3811,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1038 u88 88),(R (R (R Z5113 u23 23) u78 78) u87 87),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1990 u104 104),Z5663,(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨(R (R Z2811 u23 23) u56 56),(R (R (R Z7179 u16 16) u30 30) u94 94),(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩⟩,⟨⟨Z300,(R Z4188 u78 78),Z300,Z300⟩,⟨Z1307,Z5217,Z1307,Z1307⟩,⟨(R u107 Z2230 107),Z5882,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R u60 (R Z3078 u28 28) 60) u64 64),Z7469,(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩⟩,⟨⟨(R Z510 u78 78),Z4510,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1572,Z5365,Z1572,Z1572⟩,⟨(R Z2381 u78 78),(R Z6356 u88 88),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3352⟩,⟨⟨(R u76 Z809 76),(R (R Z4816 u23 23) u87 87),(R u76 Z809 76),(R u76 Z809 76)⟩,⟨(R u107 Z1819 107),(R (R Z5532 u23 23) u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2576 49),(R Z6821 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3652,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z906,Z4863,Z906,Z906⟩,⟨Z1873,(R (R Z5561 u23 23) u87 87),Z1873,Z1873⟩,⟨(R u120 Z2661 120),(R Z6919 u16 16),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u76 Z182 76),Z3873,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1107,(R Z5137 u78 78),Z1107,Z1107⟩,⟨(R Z2047 u104 104),Z5711,(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨Z2942,(R Z7318 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4372 u23 23) u87 87),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1360,Z5252,Z1360,Z1360⟩,⟨(R u107 (R u76 Z2272 76) 107),(R Z6108 u16 16),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨Z3163,(R (R Z7601 u30 30) u94 94),Z3163,Z3163⟩⟩,⟨⟨(R u92 (R u76 Z603 76) 92),Z4620,(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,⟨(R Z1619 u87 87),Z5403,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u49 Z2492 49),(R (R (R Z6578 u30 30) u94 94) u104 104),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3712,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z959 u23 23),(R Z5072 u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u109 Z1925 109),Z5596,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2720 113),(R (R (R Z7003 u30 30) u94 94) u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z3995 u23 23) u87 87),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1218,(R Z5159 u78 78),Z1218,Z1218⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5760,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2990,(R (R Z7371 u16 16) u104 104),Z2990,Z2990⟩⟩,⟨⟨Z381,(R (R Z4389 u23 23) u87 87),Z381,Z381⟩,⟨Z1412,Z5305,Z1412,Z1412⟩,⟨(R u109 Z2317 109),(R Z6236 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3236 u64 64),(R (R (R Z7770 u30 30) u94 94) u104 104),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u109 Z660 109),Z4708,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5445,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2516 113),Z6692,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3500⟩⟩,⟨⟨⟨Z87,Z3763,Z87,Z87⟩,⟨Z1005,(R Z5095 u78 78),Z1005,Z1005⟩,⟨Z1965,Z5638,Z1965,Z1965⟩,⟨(R u120 Z2775 120),(R (R (R Z7109 u30 30) u88 88) u94 94),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z277,(R Z4142 u78 78),Z277,Z277⟩,⟨Z1284,Z5196,Z1284,Z1284⟩,⟨(R u43 Z2213 43),Z5805,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3041 107),(R Z7426 u88 88),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z465,Z4450,Z465,Z465⟩,⟨Z1503,Z5347,Z1503,Z1503⟩,⟨(R u45 Z2334 45),(R Z6285 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u128 (R u120 Z3310 120) 128)⟩,⟨⟨Z750,Z4787,Z750,Z750⟩,⟨Z1774,(R (R Z5516 u23 23) u87 87),Z1774,Z1774⟩,⟨(R u113 Z2549 113),(R Z6774 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3555⟩⟩,⟨⟨⟨Z141,Z3818,Z141,Z141⟩,⟨Z1067,(R Z5117 u78 78),Z1067,Z1067⟩,⟨Z1994,Z5667,Z1994,Z1994⟩,⟨(R u120 Z2818 120),(R (R Z7239 u30 30) u94 94),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R Z321 u23 23),Z4232,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1327,(R (R Z5224 u23 23) u87 87),Z1327,Z1327⟩,⟨(R u107 Z2235 107),Z5976,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u45 Z3113 45),(R Z7504 u88 88),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u43 Z531 43),Z4534,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1578,Z5371,Z1578,Z1578⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6384,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3373⟩,⟨⟨(R u76 Z820 76),(R (R Z4824 u23 23) u87 87),(R u76 Z820 76),(R u76 Z820 76)⟩,⟨Z1833,(R (R Z5537 u23 23) u87 87),Z1833,Z1833⟩,⟨(R u113 Z2603 113),Z6834,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3672,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z921,Z4897,Z921,Z921⟩,⟨(R Z1884 u104 104),(R (R Z5567 u23 23) u87 87),(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨(R Z2678 u124 124),(R Z6930 u16 16),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u76 Z187 76),Z3878,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1127,(R Z5142 u78 78),Z1127,Z1127⟩,⟨Z2054,Z5724,Z2054,Z2054⟩,⟨(R u60 Z2950 60),(R (R (R Z7337 u16 16) u88 88) u104 104),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z357,(R (R Z4376 u23 23) u87 87),Z357,Z357⟩,⟨(R Z1384 u28 28),Z5262,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 Z2299 45),Z6140,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R (R Z7653 u30 30) u88 88) u94 94),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u76 Z609 76),Z4648,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R Z1623 u87 87),Z5411,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u49 Z2499 49),(R (R Z6586 u30 30) u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3718,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z985 u87 87),(R Z5077 u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1939,Z5603,Z1939,Z1939⟩,⟨Z2734,(R (R Z7007 u30 30) u94 94),Z2734,Z2734⟩⟩,⟨⟨Z249,Z4010,Z249,Z249⟩,⟨(R (R Z1225 u23 23) u56 56),(R Z5170 u78 78),(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨Z2177,Z5766,Z2177,Z2177⟩,⟨(R Z2994 u124 124),(R Z7381 u16 16),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4400 u23 23) u87 87),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u92 (R u76 Z1445 76) 92),(R (R Z5328 u23 23) u87 87),(R u92 (R u76 Z1445 76) 92),(R u92 (R u76 Z1445 76) 92)⟩,⟨(R u109 Z2322 109),(R (R Z6248 u16 16) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u128 Z3241 128),(R (R Z7777 u30 30) u94 94),(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R (R Z4754 u23 23) u78 78) u87 87),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1731,Z5463,Z1731,Z1731⟩,⟨(R u113 Z2521 113),(R Z6719 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3769,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1019,(R (R (R Z5103 u23 23) u78 78) u87 87),Z1019,Z1019⟩,⟨Z1969,Z5646,Z1969,Z1969⟩,⟨Z2780,(R (R Z7138 u30 30) u94 94),Z2780,Z2780⟩⟩,⟨⟨Z289,(R Z4151 u78 78),Z289,Z289⟩,⟨Z1292,Z5201,Z1292,Z1292⟩,⟨(R u43 Z2222 43),Z5830,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z3047 u124 124),(R (R Z7453 u30 30) u94 94),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z480 u12 12),Z4474,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1509,Z5353,Z1509,Z1509⟩,⟨(R u45 Z2338 45),(R (R Z6314 u30 30) u94 94),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3319⟩,⟨⟨Z758,Z4798,Z758,Z758⟩,⟨Z1780,(R (R Z5522 u23 23) u87 87),Z1780,Z1780⟩,⟨(R u113 Z2553 113),Z6786,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3564⟩⟩,⟨⟨⟨Z164,Z3830,Z164,Z164⟩,⟨(R Z1089 u87 87),(R Z5121 u78 78),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z2017,Z5679,Z2017,Z2017⟩,⟨(R u120 Z2867 120),(R (R Z7263 u30 30) u94 94),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z328,Z4274,Z328,Z328⟩,⟨(R (R Z1333 u28 28) u30 30),(R (R Z5228 u23 23) u87 87),(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨(R u107 Z2239 107),Z6000,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u45 Z3121 45),(R (R Z7532 u30 30) u94 94),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z4554,(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨Z1585,Z5375,Z1585,Z1585⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6424,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3382⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4837,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1843,(R (R Z5543 u23 23) u87 87),Z1843,Z1843⟩,⟨(R u113 Z2613 113),(R (R Z6851 u30 30) u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3619,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4848,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1858,(R (R Z5550 u23 23) u87 87),Z1858,Z1858⟩,⟨Z2628,Z6864,Z2628,Z2628⟩⟩,⟨⟨Z174,Z3860,Z174,Z174⟩,⟨Z1095,(R Z5128 u78 78),Z1095,Z1095⟩,⟨Z2034,Z5696,Z2034,Z2034⟩,⟨(R u49 Z2902 49),(R (R Z7301 u16 16) u104 104),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z341,Z4307,Z341,Z341⟩,⟨Z1342,Z5235,Z1342,Z1342⟩,⟨(R u43 Z2244 43),(R Z6037 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u109 Z3143 109),(R (R Z7537 u30 30) u94 94),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u107 Z557 107),Z4566,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1601,Z5382,Z1601,Z1601⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6476 u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3684,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z930,(R Z5061 u78 78),Z930,Z930⟩,⟨(R Z1889 u104 104),(R (R Z5579 u23 23) u87 87),(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨(R u49 Z2694 49),(R (R Z6950 u30 30) u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3883,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1143 u88 88) u94 94),(R Z5149 u78 78),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2064,Z5746,Z2064,Z2064⟩,⟨(R u60 Z2962 60),(R (R (R Z7362 u16 16) u30 30) u94 94),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z366,(R (R Z4381 u23 23) u87 87),Z366,Z366⟩,⟨(R u92 Z1390 92),Z5271,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u45 Z2310 45),Z6174,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u128 Z3196 128),(R (R (R Z7658 u30 30) u88 88) u94 94),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R u45 Z622 45),Z4687,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5422 u23 23) u87 87),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2509 113),Z6604,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3741,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z992,(R Z5083 u78 78),Z992,Z992⟩,⟨Z1955,Z5610,Z1955,Z1955⟩,⟨(R u120 Z2763 120),(R (R (R Z7059 u16 16) u30 30) u94 94),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z267,Z4048,Z267,Z267⟩,⟨Z1261,(R Z5181 u78 78),Z1261,Z1261⟩,⟨Z2201,Z5773,Z2201,Z2201⟩,⟨Z2999,(R Z7399 u88 88),Z2999,Z2999⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4414 u23 23) u87 87),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u92 (R u76 Z1456 76) 92),(R (R Z5334 u23 23) u87 87),(R u92 (R u76 Z1456 76) 92),(R u92 (R u76 Z1456 76) 92)⟩,⟨(R u109 Z2327 109),(R Z6264 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u128 (R u120 Z3292 120) 128),(R (R (R Z7784 u30 30) u94 94) u104 104),(R u128 (R u120 Z3292 120) 128),(R u128 (R u120 Z3292 120) 128)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z4763 u78 78),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1755,(R (R Z5509 u23 23) u87 87),Z1755,Z1755⟩,⟨(R u49 Z2526 49),(R (R Z6739 u30 30) u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3799,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u92 Z1030 92),(R (R (R Z5108 u23 23) u78 78) u87 87),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1987,Z5658,Z1987,Z1987⟩,⟨(R Z2808 u56 56),(R Z7146 u104 104),(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4168 u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1304,(R (R Z5208 u23 23) u87 87),Z1304,Z1304⟩,⟨(R u107 Z2227 107),Z5856,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R u60 (R Z3075 u28 28) 60) u64 64),(R (R Z7458 u30 30) u94 94),(R (R u60 (R Z3075 u28 28) 60) u64 64),(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩⟩,⟨⟨(R u76 Z499 76),Z4495,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R Z1516 u94 94),Z5361,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2360 109),Z6330,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3326⟩,⟨⟨Z775,(R (R Z4813 u23 23) u87 87),Z775,Z775⟩,⟨(R u43 Z1802 43),(R (R Z5527 u23 23) u87 87),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2558 113),Z6801,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3635,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z894,Z4860,Z894,Z894⟩,⟨Z1863,(R (R Z5558 u23 23) u87 87),Z1863,Z1863⟩,⟨(R u60 Z2648 60),(R Z6895 u104 104),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z179,Z3864,Z179,Z179⟩,⟨Z1101,(R Z5132 u78 78),Z1101,Z1101⟩,⟨(R Z2043 u104 104),Z5707,(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨(R u113 Z2930 113),(R Z7312 u16 16),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z349 u87 87),Z4324,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u92 Z1349 92),Z5246,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R Z6068 u30 30) u94 94),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨(R u109 Z3151 109),(R (R Z7598 u30 30) u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u92 (R u76 Z597 76) 92),Z4582,(R u92 (R u76 Z597 76) 92),(R u92 (R u76 Z597 76) 92)⟩,⟨Z1611,Z5396,Z1611,Z1611⟩,⟨(R Z2483 u104 104),(R (R Z6572 u30 30) u94 94),(R Z2483 u104 104),(R Z2483 u104 104)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3707,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z934,(R Z5067 u78 78),Z934,Z934⟩,⟨(R u45 Z1899 45),Z5588,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2714 113),(R Z6977 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3970,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1147 u88 88) u94 94),(R Z5155 u78 78),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5755,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2979,(R (R (R Z7366 u16 16) u30 30) u94 94),Z2979,Z2979⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4385 u23 23) u87 87),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u92 Z1395 92),Z5290,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u109 Z2314 109),(R (R Z6200 u30 30) u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3232 u64 64),(R (R Z7697 u30 30) u94 94),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u45 Z634 45),Z4703,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u128 Z1661 128),(R (R Z5429 u23 23) u87 87),(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u113 Z2513 113),Z6648,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3760,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z999,(R Z5090 u78 78),Z999,Z999⟩,⟨Z1961,Z5616,Z1961,Z1961⟩,⟨(R u120 Z2772 120),(R (R Z7073 u30 30) u94 94),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z271,(R (R (R Z4134 u23 23) u78 78) u87 87),Z271,Z271⟩,⟨Z1280,(R Z5192 u78 78),Z1280,Z1280⟩,⟨Z2205,Z5781,Z2205,Z2205⟩,⟨(R u60 (R u43 Z3009 43) 60),(R Z7411 u88 88),(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩,⟨⟨(R u65 Z449 65),Z4430,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1489 u30 30),Z5340,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2331 45),(R Z6276 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u128 Z3300 128),(R (R Z7792 u30 30) u94 94),(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4770 u23 23) u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1770,(R (R Z5513 u23 23) u87 87),Z1770,Z1770⟩,⟨(R u49 Z2530 49),(R (R Z6767 u16 16) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3813,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1042,(R (R (R Z5114 u23 23) u78 78) u87 87),Z1042,Z1042⟩,⟨(R Z1991 u104 104),Z5664,(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨(R (R Z2812 u23 23) u56 56),(R (R Z7193 u30 30) u94 94),(R (R Z2812 u23 23) u56 56),(R (R Z2812 u23 23) u56 56)⟩⟩,⟨⟨Z304,(R (R Z4200 u23 23) u87 87),Z304,Z304⟩,⟨Z1315,Z5221,Z1315,Z1315⟩,⟨(R u107 Z2232 107),Z5958,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3105,(R Z7474 u104 104),Z3105,Z3105⟩⟩,⟨⟨Z512,Z4512,Z512,Z512⟩,⟨Z1573,Z5366,Z1573,Z1573⟩,⟨Z2382,(R (R Z6366 u30 30) u94 94),Z2382,Z2382⟩,Z3353⟩,⟨⟨(R u76 Z810 76),(R (R Z4819 u23 23) u87 87),(R u76 Z810 76),(R u76 Z810 76)⟩,⟨(R u107 Z1827 107),(R (R Z5534 u23 23) u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2579 49),(R Z6822 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3653,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z907,Z4866,Z907,Z907⟩,⟨Z1877,(R (R Z5564 u23 23) u87 87),Z1877,Z1877⟩,⟨(R u120 Z2666 120),(R (R Z6920 u16 16) u88 88),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u76 Z184 76),Z3874,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1108,(R Z5138 u78 78),Z1108,Z1108⟩,⟨Z2050,Z5712,Z2050,Z2050⟩,⟨Z2946,(R (R Z7320 u16 16) u88 88),Z2946,Z2946⟩⟩,⟨⟨Z353,(R (R Z4373 u23 23) u87 87),Z353,Z353⟩,⟨Z1371,Z5253,Z1371,Z1371⟩,⟨(R u107 Z2273 107),Z6112,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3179 u64 64),(R (R Z7602 u30 30) u94 94),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u92 (R u76 Z605 76) 92),Z4628,(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,⟨(R Z1620 u87 87),Z5406,(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u49 Z2493 49),(R (R (R Z6580 u30 30) u94 94) u104 104),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3713,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z972,(R (R (R Z5074 u23 23) u78 78) u87 87),Z972,Z972⟩,⟨(R u109 Z1930 109),Z5597,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2725 113),(R (R Z7004 u30 30) u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z3996 u23 23) u87 87),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1222 u23 23),(R Z5163 u78 78),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2155,Z5761,Z2155,Z2155⟩,⟨Z2991,(R Z7372 u16 16),Z2991,Z2991⟩⟩,⟨⟨Z384,(R (R Z4391 u23 23) u87 87),Z384,Z384⟩,⟨(R u92 Z1440 92),Z5312,(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u109 Z2319 109),(R Z6240 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3237,(R (R Z7771 u30 30) u94 94),Z3237,Z3237⟩⟩,⟨⟨(R u109 Z663 109),Z4732,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5453,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2517 113),Z6696,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3501⟩⟩,⟨⟨⟨Z88,Z3764,Z88,Z88⟩,⟨Z1008,(R Z5097 u78 78),Z1008,Z1008⟩,⟨Z1966,Z5641,Z1966,Z1966⟩,⟨(R u120 Z2776 120),(R (R Z7112 u88 88) u104 104),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z283,(R Z4144 u78 78),Z283,Z283⟩,⟨Z1286,Z5197,Z1286,Z1286⟩,⟨(R u43 Z2214 43),Z5806,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3042 107),(R Z7429 u88 88),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z466,Z4451,Z466,Z466⟩,⟨Z1504,Z5350,Z1504,Z1504⟩,⟨(R u45 Z2335 45),(R Z6286 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u128 (R Z3313 u124 124) 128)⟩,⟨⟨Z751,Z4788,Z751,Z751⟩,⟨Z1775,(R (R Z5519 u23 23) u87 87),Z1775,Z1775⟩,⟨(R u113 Z2550 113),Z6779,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3557⟩⟩,⟨⟨⟨Z160,Z3820,Z160,Z160⟩,⟨(R Z1068 u23 23),(R Z5118 u78 78),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R Z1995 u104 104),Z5670,(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨(R u120 Z2819 120),(R (R Z7257 u30 30) u94 94),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R Z323 u23 23),Z4236,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R (R Z1329 u28 28) u30 30),(R (R Z5225 u23 23) u87 87),(R (R Z1329 u28 28) u30 30),(R (R Z1329 u28 28) u30 30)⟩,⟨(R u107 Z2236 107),(R Z5984 u88 88),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u45 Z3115 45),(R Z7507 u88 88),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u43 Z532 43),Z4536,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1579,Z5372,Z1579,Z1579⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6388,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3375⟩,⟨⟨(R u76 Z821 76),(R (R Z4825 u23 23) u87 87),(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z1837,(R (R Z5540 u23 23) u87 87),Z1837,Z1837⟩,⟨(R u113 Z2604 113),(R (R Z6848 u30 30) u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3675,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z922,(R Z5057 u78 78),Z922,Z922⟩,⟨(R Z1885 u104 104),(R (R Z5570 u23 23) u87 87),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨Z2681,(R Z6934 u88 88),Z2681,Z2681⟩⟩,⟨⟨Z190,Z3879,Z190,Z190⟩,⟨Z1128,(R Z5143 u78 78),Z1128,Z1128⟩,⟨Z2056,Z5727,Z2056,Z2056⟩,⟨(R u60 Z2957 60),(R (R Z7338 u16 16) u88 88),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z359,(R (R Z4377 u23 23) u87 87),Z359,Z359⟩,⟨(R Z1385 u28 28),Z5263,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2300 45),Z6142,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R (R (R Z7654 u30 30) u88 88) u94 94) u104 104),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u92 (R u76 Z610 76) 92),Z4673,(R u92 (R u76 Z610 76) 92),(R u92 (R u76 Z610 76) 92)⟩,⟨Z1625,Z5417,Z1625,Z1625⟩,⟨(R u49 Z2505 49),(R (R Z6588 u30 30) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3719,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z986,(R Z5078 u78 78),Z986,Z986⟩,⟨Z1943,Z5606,Z1943,Z1943⟩,⟨Z2754,(R Z7016 u104 104),Z2754,Z2754⟩⟩,⟨⟨Z256,Z4012,Z256,Z256⟩,⟨(R (R Z1226 u23 23) u56 56),(R Z5171 u78 78),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨Z2178,Z5767,Z2178,Z2178⟩,⟨(R Z2995 u124 124),(R (R Z7383 u16 16) u104 104),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4401 u23 23) u87 87),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u92 (R u76 Z1447 76) 92),(R (R Z5329 u23 23) u87 87),(R u92 (R u76 Z1447 76) 92),(R u92 (R u76 Z1447 76) 92)⟩,⟨(R u109 Z2323 109),(R (R (R Z6257 u16 16) u30 30) u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u128 Z3242 128),(R (R Z7778 u30 30) u94 94),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4756 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1742,Z5476,Z1742,Z1742⟩,⟨Z2522,(R (R Z6722 u30 30) u94 94),Z2522,Z2522⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3773,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u92 Z1023 92),(R (R (R Z5104 u23 23) u78 78) u87 87),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1975,Z5652,Z1975,Z1975⟩,⟨Z2785,(R (R (R Z7139 u30 30) u94 94) u104 104),Z2785,Z2785⟩⟩,⟨⟨Z292,(R Z4156 u78 78),Z292,Z292⟩,⟨Z1293,Z5202,Z1293,Z1293⟩,⟨(R u43 Z2223 43),Z5831,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u60 Z3054 60),(R (R Z7454 u30 30) u94 94),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z483 u12 12),Z4484,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1510,Z5355,Z1510,Z1510⟩,⟨(R u45 Z2339 45),(R (R Z6316 u30 30) u94 94),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3322⟩,⟨⟨Z764,(R (R Z4799 u23 23) u87 87),Z764,Z764⟩,⟨Z1781,(R (R Z5523 u23 23) u87 87),Z1781,Z1781⟩,⟨(R u113 Z2554 113),Z6788,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3569⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3848,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1090 u87 87),(R Z5122 u78 78),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2018,Z5682,Z2018,Z2018⟩,⟨(R u128 (R u120 Z2868 120) 128),(R Z7294 u16 16),(R u128 (R u120 Z2868 120) 128),(R u128 (R u120 Z2868 120) 128)⟩⟩,⟨⟨Z330,Z4291,Z330,Z330⟩,⟨(R u92 Z1335 92),(R (R Z5229 u23 23) u87 87),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u107 Z2240 107),Z6004,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u109 Z3134 109),(R (R (R Z7533 u30 30) u94 94) u104 104),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u107 (R u76 Z548 76) 107),Z4556,(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨Z1588,Z5376,Z1588,Z1588⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6444,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3388⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4838,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1849,(R (R Z5544 u23 23) u87 87),Z1849,Z1849⟩,⟨(R u113 Z2614 113),(R (R Z6852 u30 30) u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3620,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4849,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1859,(R (R Z5553 u23 23) u87 87),Z1859,Z1859⟩,⟨(R u60 Z2636 60),(R Z6869 u104 104),(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨(R u76 Z176 76),Z3861,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1096,(R Z5129 u78 78),Z1096,Z1096⟩,⟨Z2035,Z5697,Z2035,Z2035⟩,⟨(R u113 Z2921 113),(R Z7302 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z344,Z4312,Z344,Z344⟩,⟨Z1343,Z5237,Z1343,Z1343⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z6038 u16 16),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨(R u109 Z3145 109),(R Z7552 u104 104),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u107 Z558 107),Z4568,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1604,Z5384,Z1604,Z1604⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6498 u30 30) u94 94),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3688,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z931,(R Z5062 u78 78),Z931,Z931⟩,⟨Z1890,(R (R Z5580 u23 23) u87 87),Z1890,Z1890⟩,⟨(R u113 Z2708 113),Z6954,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3884,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1144 u88 88),(R Z5150 u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2067,Z5752,Z2067,Z2067⟩,⟨Z2965,(R (R (R Z7363 u16 16) u30 30) u94 94),Z2965,Z2965⟩⟩,⟨⟨Z369,(R (R Z4382 u23 23) u87 87),Z369,Z369⟩,⟨(R u92 Z1391 92),Z5272,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u45 Z2311 45),Z6176,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u128 Z3198 128),(R (R Z7667 u88 88) u104 104),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R u45 Z628 45),Z4688,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R Z5423 u23 23) u87 87),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2510 113),Z6612,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3756,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z993,(R Z5086 u78 78),Z993,Z993⟩,⟨Z1956,Z5611,Z1956,Z1956⟩,⟨(R u120 Z2764 120),(R (R Z7062 u16 16) u104 104),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z268,(R Z4124 u78 78),Z268,Z268⟩,⟨Z1275,(R Z5182 u78 78),Z1275,Z1275⟩,⟨Z2202,Z5774,Z2202,Z2202⟩,⟨(R u60 (R u43 Z3002 43) 60),(R (R Z7402 u30 30) u94 94),(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4416 u23 23) u87 87),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R u92 Z1461 92) u124 124),(R (R Z5335 u23 23) u87 87),(R (R u92 Z1461 92) u124 124),(R (R u92 Z1461 92) u124 124)⟩,⟨(R u109 Z2328 109),(R Z6268 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u128 Z3294 128),(R (R (R Z7785 u30 30) u94 94) u104 104),(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩,⟨⟨Z724,(R Z4766 u78 78),Z724,Z724⟩,⟨Z1756,(R (R Z5510 u23 23) u87 87),Z1756,Z1756⟩,⟨(R u49 Z2527 49),(R (R Z6755 u30 30) u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3800,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1031,(R (R (R Z5109 u23 23) u78 78) u87 87),Z1031,Z1031⟩,⟨Z1988,Z5661,Z1988,Z1988⟩,⟨(R (R Z2809 u23 23) u56 56),(R Z7152 u104 104),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4172 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1305,Z5211,Z1305,Z1305⟩,⟨(R u107 Z2228 107),Z5862,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u60 (R Z3076 u28 28) 60),(R (R Z7459 u30 30) u94 94),(R u60 (R Z3076 u28 28) 60),(R u60 (R Z3076 u28 28) 60)⟩⟩,⟨⟨(R u76 Z500 76),Z4496,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R Z1517 u94 94),Z5362,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2361 109),Z6332,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3328⟩,⟨⟨Z776,(R (R Z4814 u23 23) u87 87),Z776,Z776⟩,⟨(R u107 Z1815 107),(R (R Z5530 u23 23) u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2574,(R (R Z6809 u30 30) u94 94),Z2574,Z2574⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3639,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z904,Z4861,Z904,Z904⟩,⟨Z1866,(R (R Z5559 u23 23) u87 87),Z1866,Z1866⟩,⟨(R Z2651 u56 56),(R (R Z6908 u30 30) u94 94),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z180,Z3866,Z180,Z180⟩,⟨Z1102,(R Z5133 u78 78),Z1102,Z1102⟩,⟨(R Z2044 u104 104),Z5708,(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨(R u113 Z2934 113),(R (R Z7314 u16 16) u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z350 u87 87),Z4352,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1353,Z5247,Z1353,Z1353⟩,⟨(R u107 Z2269 107),Z6070,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3153,(R (R (R Z7599 u30 30) u94 94) u104 104),Z3153,Z3153⟩⟩,⟨⟨(R u92 (R u76 Z599 76) 92),Z4584,(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,⟨Z1614,Z5401,Z1614,Z1614⟩,⟨(R u49 Z2490 49),(R (R Z6574 u30 30) u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3708,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z957 u23 23),(R Z5068 u78 78),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u109 Z1918 109),Z5592,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2718 113),(R (R Z7001 u30 30) u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z3980 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1212,(R Z5156 u78 78),Z1212,Z1212⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5756,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2982,(R (R (R Z7367 u16 16) u30 30) u94 94),Z2982,Z2982⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4387 u23 23) u87 87),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1403,Z5301,Z1403,Z1403⟩,⟨(R u109 Z2315 109),Z6204,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3234 u64 64),(R (R (R Z7699 u30 30) u94 94) u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u109 Z657 109),Z4704,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u128 (R u92 Z1670 92) 128),(R (R Z5430 u23 23) u87 87),(R u128 (R u92 Z1670 92) 128),(R u128 (R u92 Z1670 92) 128)⟩,⟨(R u113 Z2514 113),Z6676,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3761,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1001,(R Z5093 u78 78),Z1001,Z1001⟩,⟨Z1962,Z5624,Z1962,Z1962⟩,⟨(R u120 Z2773 120),(R (R Z7086 u30 30) u94 94),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z273,(R (R (R Z4136 u23 23) u78 78) u87 87),Z273,Z273⟩,⟨Z1281,(R (R Z5194 u23 23) u87 87),Z1281,Z1281⟩,⟨Z2206,Z5782,Z2206,Z2206⟩,⟨(R u43 Z3018 43),(R (R Z7414 u30 30) u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z455,Z4432,Z455,Z455⟩,⟨(R Z1490 u30 30),Z5341,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2332 45),(R Z6280 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u128 (R u120 Z3304 120) 128),Z7824,(R u128 (R u120 Z3304 120) 128),(R u128 (R u120 Z3304 120) 128)⟩⟩,⟨⟨(R Z748 u16 16),Z4774,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1771,(R (R Z5514 u23 23) u87 87),Z1771,Z1771⟩,⟨(R u49 Z2531 49),(R (R (R Z6770 u16 16) u30 30) u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3816,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1063 u23 23),(R Z5115 u78 78),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R Z1992 u104 104),Z5665,(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨(R u120 Z2815 120),(R (R Z7218 u30 30) u94 94),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z309,Z4220,Z309,Z309⟩,⟨Z1316,(R (R Z5222 u23 23) u87 87),Z1316,Z1316⟩,⟨(R u107 Z2233 107),(R Z5968 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u45 Z3108 45),(R (R Z7492 u30 30) u94 94),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u43 Z525 43),Z4514,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1575,Z5367,Z1575,Z1575⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6368 u30 30) u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3357⟩,⟨⟨Z811,(R (R Z4820 u23 23) u87 87),Z811,Z811⟩,⟨(R u107 Z1828 107),(R (R Z5535 u23 23) u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2588 49),(R Z6824 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3654,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z908,Z4867,Z908,Z908⟩,⟨Z1878,(R (R Z5565 u23 23) u87 87),Z1878,Z1878⟩,⟨(R u120 Z2667 120),(R (R (R Z6923 u16 16) u30 30) u94 94),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u76 Z185 76),Z3875,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1111,(R Z5139 u78 78),Z1111,Z1111⟩,⟨Z2051,Z5716,Z2051,Z2051⟩,⟨(R u60 Z2947 60),(R (R (R Z7323 u16 16) u30 30) u94 94),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z354,(R (R Z4374 u23 23) u87 87),Z354,Z354⟩,⟨(R Z1382 u28 28),Z5257,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u107 (R u76 Z2275 76) 107),(R Z6124 u88 88),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7603 u30 30) u94 94),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u92 (R u76 Z607 76) 92),Z4632,(R u92 (R u76 Z607 76) 92),(R u92 (R u76 Z607 76) 92)⟩,⟨Z1621,Z5407,Z1621,Z1621⟩,⟨(R u49 Z2495 49),(R (R Z6582 u30 30) u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3715,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z983 u87 87),(R Z5075 u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u109 Z1931 109),Z5598,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2726 113),(R (R Z7005 u30 30) u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z244,Z4000,Z244,Z244⟩,⟨(R (R Z1223 u23 23) u56 56),(R Z5164 u78 78),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨Z2175,Z5762,Z2175,Z2175⟩,⟨Z2992,(R Z7375 u16 16),Z2992,Z2992⟩⟩,⟨⟨Z390,(R (R Z4392 u23 23) u87 87),Z390,Z390⟩,⟨(R u92 Z1441 92),(R (R Z5313 u23 23) u87 87),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u109 Z2320 109),(R Z6244 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u128 Z3238 128),(R (R Z7772 u30 30) u94 94),(R u128 Z3238 128),(R u128 Z3238 128)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4751 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5455,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2518 113),(R Z6715 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3765,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u92 Z1017 92),(R Z5101 u78 78),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1967,Z5642,Z1967,Z1967⟩,⟨Z2778,(R (R Z7119 u30 30) u94 94),Z2778,Z2778⟩⟩,⟨⟨Z285,(R Z4149 u78 78),Z285,Z285⟩,⟨Z1287,Z5198,Z1287,Z1287⟩,⟨(R u43 Z2217 43),Z5809,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u107 Z3044 107),(R Z7431 u88 88),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z476,Z4452,Z476,Z476⟩,⟨Z1506,Z5351,Z1506,Z1506⟩,⟨(R u45 Z2336 45),Z6296,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3317⟩,⟨⟨Z752,Z4789,Z752,Z752⟩,⟨Z1778,(R (R Z5520 u23 23) u87 87),Z1778,Z1778⟩,⟨(R u113 Z2551 113),(R Z6781 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3559⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3823,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1076,(R Z5119 u78 78),Z1076,Z1076⟩,⟨Z1996,Z5671,Z1996,Z1996⟩,⟨(R u120 Z2821 120),(R (R (R Z7259 u30 30) u94 94) u104 104),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R Z324 u23 23),Z4248,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R (R Z1330 u28 28) u30 30),(R (R Z5226 u23 23) u87 87),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨(R u107 Z2237 107),(R (R Z5994 u30 30) u94 94),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u45 Z3117 45),Z7517,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),Z4548,(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨Z1582,Z5373,Z1582,Z1582⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6414 u30 30) u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3378⟩,⟨⟨(R u76 Z822 76),Z4828,(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1838,(R (R Z5541 u23 23) u87 87),Z1838,Z1838⟩,⟨(R u113 Z2605 113),(R (R Z6849 u30 30) u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3680,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z923,(R Z5058 u78 78),Z923,Z923⟩,⟨(R Z1886 u104 104),(R (R Z5572 u23 23) u87 87),(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨(R u49 Z2682 49),(R (R Z6937 u30 30) u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z194,Z3880,Z194,Z194⟩,⟨Z1131,(R Z5146 u78 78),Z1131,Z1131⟩,⟨Z2058,Z5738,Z2058,Z2058⟩,⟨(R u60 Z2958 60),(R (R Z7341 u16 16) u88 88),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z360,(R (R Z4378 u23 23) u87 87),Z360,Z360⟩,⟨(R u92 Z1387 92),Z5267,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u45 Z2301 45),Z6144,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u128 Z3185 128),(R (R (R Z7655 u30 30) u88 88) u94 94),(R u128 Z3185 128),(R u128 Z3185 128)⟩⟩,⟨⟨(R u92 (R u76 Z611 76) 92),Z4675,(R u92 (R u76 Z611 76) 92),(R u92 (R u76 Z611 76) 92)⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R Z5419 u23 23) u87 87),(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R u113 Z2506 113),(R (R Z6590 u30 30) u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3733,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z988 u87 87),(R Z5079 u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1946,Z5607,Z1946,Z1946⟩,⟨(R Z2756 u56 56),Z7017,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z261,Z4016,Z261,Z261⟩,⟨(R Z1227 u56 56),(R Z5173 u78 78),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2195,Z5768,Z2195,Z2195⟩,⟨(R Z2996 u124 124),(R (R Z7386 u16 16) u104 104),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z4402 u23 23) u87 87),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u92 Z1450 92),(R (R Z5330 u23 23) u87 87),(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨(R u109 Z2324 109),(R (R (R Z6258 u16 16) u30 30) u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u128 Z3244 128),(R (R Z7779 u30 30) u94 94),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z4757 u78 78),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1748,Z5480,Z1748,Z1748⟩,⟨(R u49 Z2523 49),Z6724,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3774,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u92 Z1024 92),(R (R (R Z5105 u23 23) u78 78) u87 87),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1976,Z5653,Z1976,Z1976⟩,⟨Z2787,(R (R Z7140 u30 30) u94 94),Z2787,Z2787⟩⟩,⟨⟨(R Z294 u78 78),(R Z4159 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1299,Z5203,Z1299,Z1299⟩,⟨(R u43 Z2224 43),Z5838,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u60 Z3066 60),(R (R (R Z7455 u30 30) u94 94) u104 104),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z484,Z4492,Z484,Z484⟩,⟨(R Z1513 u94 94),Z5356,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2356 109),Z6320,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3323⟩,⟨⟨Z772,Z4801,Z772,Z772⟩,⟨Z1782,(R (R Z5524 u23 23) u87 87),Z1782,Z1782⟩,⟨(R u113 Z2555 113),(R Z6794 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3570⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3854,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R Z1091 u87 87),(R Z5125 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2020,Z5686,Z2020,Z2020⟩,⟨(R u128 (R u120 Z2871 120) 128),(R (R Z7295 u16 16) u88 88),(R u128 (R u120 Z2871 120) 128),(R u128 (R u120 Z2871 120) 128)⟩⟩,⟨⟨Z331,Z4294,Z331,Z331⟩,⟨(R u92 Z1336 92),(R (R Z5230 u23 23) u87 87),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u107 Z2241 107),Z6012,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u109 Z3137 109),(R (R Z7534 u30 30) u94 94),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u107 Z551 107),Z4558,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1591,Z5377,Z1591,Z1591⟩,⟨Z2435,(R (R (R Z6458 u30 30) u88 88) u94 94),Z2435,Z2435⟩,Z3390⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4839,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1850,(R (R Z5545 u23 23) u87 87),Z1850,Z1850⟩,⟨(R u113 Z2616 113),(R (R Z6853 u30 30) u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3616⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33680 ok33680)
