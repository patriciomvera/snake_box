import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s29392 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408249) (lf 57349) (lf 57349)) (node (lf 34637770711055) (lf 819749700785061918) (lf 34637770711055) (lf 34637770711055)) (node (lf 123709085573325) (lf 104462731952136) (lf 123709085573325) (lf 123709085573325)) (lf 1974385)) (node (node (lf 1138699) (lf 100066497314856) (lf 1138699) (lf 1138699)) (node (lf 66524816023607) (lf 1008922871206674472) (lf 66524816023607) (lf 66524816023607)) (node (lf 16711885001) (lf 96768030408740) (lf 16711885001) (lf 16711885001)) (lf 66528306077753)) (node (node (lf 3691175955) (lf 1008922877850550356) (lf 3691175955) (lf 3691175955)) (node (lf 175926223011896) (lf 9150503897146556252218) (lf 175926223011896) (lf 175926223011896)) (node (lf 1925351) (lf 129753378816036) (lf 1925351) (lf 1925351)) (lf 3178765)) (node (node (lf 1315073083908046852) (lf 112162400469046) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 128107132035209) (lf 1062965522482430002) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835899593) (lf 129756332163180) (lf 136904835899593) (lf 136904835899593)) (lf 3293511))) (node (node (node (lf 1335443) (lf 13087522846) (lf 1335443) (lf 1335443)) (node (lf 12550856883) (lf 7527109338470707314718) (lf 12550856883) (lf 12550856883)) (node (lf 1745107) (lf 11812306956) (lf 1745107) (lf 1745107)) (lf 132507057660081)) (node (node (lf 1207006482449645572) (lf 102266125443130) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 67624059232299) (lf 1117015864433901664) (lf 67624059232299) (lf 67624059232299)) (node (lf 1728715) (lf 855781796473192498) (lf 1728715) (lf 1728715)) (lf 1121530463204868280)) (node (node (lf 1269907) (lf 102265185058846) (lf 1269907) (lf 1269907)) (node (lf 1663171) (lf 9298276011418640646208) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 1098975077242667046) (lf 7315693637) (lf 7315693637)) (lf 3473695)) (node (node (lf 126455045701766) (lf 109964048269376) (lf 126455045701766) (lf 126455045701766)) (node (lf 13893197963) (lf 14161526846) (lf 13893197963) (lf 13893197963)) (node (lf 16040943819) (lf 130853829984306) (lf 16040943819) (lf 16040943819)) (lf 3490127))) (node (node (node (lf 10000375941) (lf 12482797626) (lf 10000375941) (lf 10000375941)) (node (lf 101167016476820) (lf 9150512888952648220702) (lf 101167016476820) (lf 101167016476820)) (node (lf 974937) (lf 91268994875406) (lf 974937) (lf 974937)) (lf 68727597867123)) (node (node (lf 43433863667727) (lf 954870335600754742) (lf 43433863667727) (lf 43433863667727)) (node (lf 173727132655674) (lf 1117004865827602478) (lf 173727132655674) (lf 173727132655674)) (node (lf 1843421) (lf 1704096) (lf 1843421) (lf 1843421)) (lf 68727329366077)) (node (node (lf 120957017735316) (lf 13690830888) (lf 120957017735316) (lf 120957017735316)) (node (lf 8412670172896167502018) (lf 950360685840629772) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449944167) (lf 130853024677926) (lf 7449944167) (lf 7449944167)) (lf 3244331)) (node (node (lf 58827831894059) (lf 116561923440716) (lf 58827831894059) (lf 58827831894059)) (node (lf 130305886871693) (lf 6272532570977943535624) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127639725) (lf 130854232637496) (lf 139104127639725) (lf 139104127639725)) (lf 3408225))) (node (node (node (lf 11208351879) (lf 16107044931) (lf 11208351879) (lf 11208351879)) (node (lf 101717107859607) (lf 1135007169977434152) (lf 101717107859607) (lf 101717107859607)) (node (lf 2023623) (lf 936856484162600974) (lf 2023623) (lf 2023623)) (lf 16443547861)) (node (node (lf 3422724115) (lf 918841539252813888) (lf 3422724115) (lf 3422724115)) (node (lf 106115691405471) (lf 8265006136212335362102) (lf 106115691405471) (lf 106115691405471)) (node (lf 123709622460577) (lf 93469494558756) (lf 123709622460577) (lf 123709622460577)) (lf 16577847487)) (node (node (lf 855771900802187414) (lf 16644407416) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 12101532535098123534404) (lf 116010289250342) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 66527500755017) (lf 11946819634) (lf 66527500755017) (lf 66527500755017)) (lf 3350935)) (node (node (lf 130303739125901) (lf 138553498501216) (lf 130303739125901) (lf 130303739125901)) (node (lf 61028197556239) (lf 91268592222216) (lf 61028197556239) (lf 61028197556239)) (node (lf 9298240007367613317292) (lf 13960249412) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3244397)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506553) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11142328842320922066958) (lf 864777994169073694) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 132506252353743) (lf 13959757832) (lf 132506252353743) (lf 132506252353743)) (lf 1657386792662171752)) (node (node (lf 9597722763) (lf 109964249595944) (lf 9597722763) (lf 9597722763)) (node (lf 12953526455) (lf 112161729380398) (lf 12953526455) (lf 12953526455)) (node (lf 761883) (lf 96768433061930) (lf 761883) (lf 761883)) (lf 13872496543862660726840)) (node (node (lf 10671546515) (lf 1080987068958376032) (lf 10671546515) (lf 10671546515)) (node (lf 106115288670369) (lf 8855446063959214129210) (lf 106115288670369) (lf 106115288670369)) (node (lf 1990891) (lf 765703200144965670) (lf 1990891) (lf 1990891)) (lf 3375377)) (node (node (lf 15369347237) (lf 131953610063926) (lf 15369347237) (lf 15369347237)) (node (lf 8560262138234951729288) (lf 950367285863284792) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1080992019110461640) (lf 15570698344) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3490121))) (node (node (node (lf 872488965) (lf 1409187) (lf 872488965) (lf 872488965)) (node (lf 16308986035) (lf 9297996769550045495326) (lf 16308986035) (lf 16308986035)) (node (lf 1744981) (lf 9395732492) (lf 1744981) (lf 1744981)) (lf 8892402629997261095088)) (node (node (lf 11610988677) (lf 123158389948512) (lf 11610988677) (lf 11610988677)) (node (lf 105015911276715) (lf 1116992771199516718) (lf 105015911276715) (lf 105015911276715)) (node (lf 1663131) (lf 1098979474886524984) (lf 1663131) (lf 1663131)) (lf 8389615675)) (node (node (lf 10671579275) (lf 113260301500446) (lf 10671579275) (lf 10671579275)) (node (lf 46734143692805) (lf 9298276015816687157320) (lf 46734143692805) (lf 46734143692805)) (node (lf 6778560549) (lf 828753594928267302) (lf 6778560549) (lf 6778560549)) (lf 3195173)) (node (node (lf 22542605918217) (lf 123158187999296) (lf 22542605918217) (lf 22542605918217)) (node (lf 42336231399437) (lf 14161576004) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224444023324234301610) (lf 114361557811256) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3424597))) (node (node (node (lf 13221666949) (lf 12885450816) (lf 13221666949) (lf 13221666949)) (node (lf 1499191) (lf 9150593953745941037086) (lf 1499191) (lf 1499191)) (node (lf 679959) (lf 882802293517877262) (lf 679959) (lf 679959)) (lf 139104933028083)) (node (node (lf 927828394254614662) (lf 1116999922186387510) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1564735) (lf 1117009263874179118) (lf 1564735) (lf 1564735)) (node (lf 16980353229) (lf 1099008062188847212) (lf 16980353229) (lf 16980353229)) (lf 14020088513050675216444)) (node (node (lf 1302559) (lf 16643981352) (lf 1302559) (lf 1302559)) (node (lf 8412670172895966150788) (lf 1062965519932293132) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040927463) (lf 7010591503803715354666) (lf 16040927463) (lf 16040927463)) (lf 3457327)) (node (node (lf 102815948431499) (lf 138552156323916) (lf 102815948431499) (lf 102815948431499)) (node (lf 130306960662733) (lf 8781289765007005958152) (lf 130306960662733) (lf 130306960662733)) (node (lf 132507057823917) (lf 12751192124) (lf 132507057823917) (lf 132507057823917)) (lf 3514795))) (node (node (node (lf 7305658333200028598407) (lf 16912769148) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 135802505322675) (lf 1116994970222805032) (lf 135802505322675) (lf 135802505322675)) (node (lf 1777753) (lf 1062963870799069198) (lf 1777753) (lf 1777753)) (lf 8121147495)) (node (node (lf 7748434236364146507923) (lf 1135014321366990912) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953575583) (lf 8265060179407863906358) (lf 12953575583) (lf 12953575583)) (node (lf 123709823778976) (lf 114361021792292) (lf 123709823778976) (lf 123709823778976)) (lf 16510730430)) (node (node (lf 15100813471) (lf 12885426222) (lf 15100813471) (lf 15100813471)) (node (lf 114912455614661) (lf 1062965521677123622) (lf 114912455614661) (lf 114912455614661)) (node (lf 66528037642281) (lf 12349472824) (lf 66528037642281) (lf 66528037642281)) (lf 3473729)) (node (node (lf 130303739076749) (lf 86864505929758) (lf 130303739076749) (lf 130303739076749)) (node (lf 12322920488879339913230) (lf 855780695350951944) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 62129856700463) (lf 134153572876356) (lf 62129856700463) (lf 62129856700463)) (lf 3244399)))) (node (node (node (node (lf 1597573) (lf 3375485) (lf 1597573) (lf 1597573)) (node (lf 16107577516) (lf 1116979577059917854) (lf 16107577516) (lf 16107577516)) (node (lf 132506252353737) (lf 134149546344456) (lf 132506252353737) (lf 132506252353737)) (lf 132507192107241)) (node (node (lf 11476787339) (lf 123156241842216) (lf 11476787339) (lf 11476787339)) (node (lf 136352328261814) (lf 1116992774689718326) (lf 136352328261814) (lf 136352328261814)) (node (lf 1007691) (lf 11409817642) (lf 1007691) (lf 1007691)) (lf 136905641238713)) (node (node (lf 12282159239) (lf 1135030264486920288) (lf 12282159239) (lf 12282159239)) (node (lf 106115624206496) (lf 8265060184905422045248) (lf 106115624206496) (lf 106115624206496)) (node (lf 1990819) (lf 93469628776486) (lf 1990819) (lf 1990819)) (lf 3522833)) (node (node (lf 56628540203047) (lf 109963645616186) (lf 56628540203047) (lf 56628540203047)) (node (lf 5302231115) (lf 14161674300) (lf 5302231115) (lf 5302231115)) (node (lf 7449976939) (lf 828760191998033970) (lf 7449976939) (lf 7449976939)) (lf 3391821))) (node (node (node (lf 4630618117) (lf 1335342) (lf 4630618117) (lf 4630618117)) (node (lf 16443187379) (lf 8265006123018195828766) (lf 16443187379) (lf 16443187379)) (node (lf 102762974726248130400632852) (lf 127552744914956) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1990771)) (node (node (lf 1171471) (lf 107214866432046) (lf 1171471) (lf 1171471)) (node (lf 138001260109995) (lf 1116994970222805038) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510321741) (lf 13959954492) (lf 6510321741) (lf 6510321741)) (lf 16980598971)) (node (node (lf 10805797013) (lf 136350046027806) (lf 10805797013) (lf 10805797013)) (node (lf 97926681115943859833552900) (lf 9150666047623862812768) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241445) (lf 855775192826740774) (lf 15638241445) (lf 15638241445)) (lf 3326245)) (node (node (lf 57727112241161) (lf 112163608428616) (lf 57727112241161) (lf 57727112241161)) (node (lf 12249124496039062568972) (lf 1062977069569114216) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 68727060930661) (lf 7231979461982978293816) (lf 68727060930661) (lf 68727060930661)) (lf 3424599))) (node (node (node (lf 2617319431) (lf 13691805772) (lf 2617319431) (lf 2617319431)) (node (lf 93696104730989123407855638) (lf 105557411610664) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038938879508502) (lf 6789203537927871021070) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16443662549)) (node (node (lf 927828394254614662) (lf 900827140340645946) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 35738356211759) (lf 7084387493895012302902) (lf 35738356211759) (lf 35738356211759)) (node (lf 778319) (lf 6272640672762163413028) (lf 778319) (lf 778319)) (lf 1139548161054703836)) (node (node (lf 10551960982613777367054) (lf 12483657786) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 13893181639) (lf 14161133582) (lf 13893181639) (lf 13893181639)) (node (lf 16577847527) (lf 11408998442) (lf 16577847527) (lf 16577847527)) (lf 3424567)) (node (node (lf 1053936882281627786) (lf 136353267253326) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 130306960629901) (lf 792723703497785352) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127590605) (lf 15838576700) (lf 139104127590605) (lf 139104127590605)) (lf 3228003))) (node (node (node (lf 4899282953) (lf 878304192522305566) (lf 4899282953) (lf 4899282953)) (node (lf 7010591510958326464662) (lf 1008911876090232872) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288969) (lf 129751902421006) (lf 6510288969) (lf 6510288969)) (lf 16712130791)) (node (node (lf 1220755) (lf 1117002671837872200) (lf 1220755) (lf 1220755)) (node (lf 12819292319) (lf 9298167919530025418806) (lf 12819292319) (lf 12819292319)) (node (lf 942183) (lf 7010564478907416199204) (lf 942183) (lf 942183)) (lf 3260675)) (node (node (lf 303139) (lf 14227767342) (lf 303139) (lf 303139)) (node (lf 119311039013061) (lf 14161412156) (lf 119311039013061) (lf 119311039013061)) (node (lf 108807751456828358694338600) (lf 1441852) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3178821)) (node (node (lf 1062944631225090188) (lf 918821190502776862) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 131405666967695) (lf 11812274184) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175194347) (lf 129757942218856) (lf 16175194347) (lf 16175194347)) (lf 3408241)))) (node (node (node (node (lf 1597575) (lf 3473789) (lf 1597575) (lf 1597575)) (node (lf 11289668611578869858322) (lf 8264961087021922041886) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1080987069898670280) (lf 90169349013516) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 132507192074417)) (node (node (lf 7453250302387237781643) (lf 136352529055784) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33539064487979) (lf 1008908582655885370) (lf 33539064487979) (lf 33539064487979)) (node (lf 1810643) (lf 134152231059572) (lf 1810643) (lf 1810643)) (lf 1121531563521933496)) (node (node (lf 2080595979) (lf 10603528222) (lf 2080595979) (lf 2080595979)) (node (lf 581699) (lf 9150539929242110165056) (lf 581699) (lf 581699)) (node (lf 7852597349) (lf 882802295128490022) (lf 7852597349) (lf 7852597349)) (lf 3277079)) (node (node (lf 88859811120682653817520134) (lf 123157785346106) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13893214411) (lf 134154579509308) (lf 13893214411) (lf 13893214411)) (node (lf 16846266603) (lf 104465550524466) (lf 16846266603) (lf 16846266603)) (lf 3359055))) (node (node (node (lf 9463472261) (lf 12215148598) (lf 9463472261) (lf 9463472261)) (node (lf 12416491669) (lf 8265042151815214858270) (lf 12416491669) (lf 12416491669)) (node (lf 8117540287063797563540) (lf 1062937482520002574) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16577880243)) (node (node (lf 5301723143) (lf 837769597188259894) (lf 5301723143) (lf 5301723143)) (node (lf 1126004372998013082) (lf 1135012667535654958) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 8389369933) (lf 13154648132) (lf 8389369933) (lf 8389369933)) (lf 16846315707)) (node (node (lf 14832377997) (lf 12214255656) (lf 14832377997) (lf 14832377997)) (node (lf 125907571875973) (lf 1098994316682887176) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443547845) (lf 8560145025396877279270) (lf 16443547845) (lf 16443547845)) (lf 3326247)) (node (node (lf 57728185999369) (lf 131954818023496) (lf 57728185999369) (lf 57728185999369)) (node (lf 130306155323595) (lf 15839420524) (lf 130306155323595) (lf 130306155323595)) (node (lf 13429734148749317144652) (lf 1044949475108126776) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3440987))) (node (node (node (lf 10134560903) (lf 15033720928) (lf 10134560903) (lf 10134560903)) (node (lf 101717107957927) (lf 138546786975784) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777815) (lf 9002839848374808018958) (lf 1777815) (lf 1777815)) (lf 16712114389)) (node (node (lf 18253725708) (lf 1080971125435793466) (lf 18253725708) (lf 18253725708)) (node (lf 34638576148511) (lf 9150422830154240180278) (lf 34638576148511) (lf 34638576148511)) (node (lf 1585320401457348696) (lf 8560036937906308562980) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 1139548161054703836)) (node (node (lf 105014166282383) (lf 13825835086) (lf 105014166282383) (lf 105014166282383)) (node (lf 8486430125394151096454) (lf 1310803) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15503777959) (lf 13960036394) (lf 15503777959) (lf 15503777959)) (lf 3359035)) (node (node (lf 97318390292621) (lf 136353669906516) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898132620) (lf 792724803009429512) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9298240007368016167116) (lf 13960200254) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3228009))) (node (node (node (lf 109960357789828) (lf 1008913529518686238) (lf 109960357789828) (lf 109960357789828)) (node (lf 9076653869361651826838) (lf 1008918473160097832) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564368585) (lf 96766955847700) (lf 14564368585) (lf 14564368585)) (lf 2023655)) (node (node (lf 1745045) (lf 1008918479804039244) (lf 1745045) (lf 1745045)) (node (lf 1441187619047702584) (lf 8855337977568157040698) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925349) (lf 11006345252) (lf 1925349) (lf 1925349)) (lf 3350935)) (node (node (lf 1351843) (lf 16912449582) (lf 1351843) (lf 1351843)) (node (lf 119310502109321) (lf 1728688) (lf 119310502109321) (lf 119310502109321)) (node (lf 132506789404873) (lf 114362364067908) (lf 132506789404873) (lf 132506789404873)) (lf 3293509)) (node (node (lf 61026049810471) (lf 1080950779504033822) (lf 61026049810471) (lf 61026049810471)) (node (lf 1071971074416656526) (lf 8560117987306438590472) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16175194319) (lf 134156257230956) (lf 16175194319) (lf 16175194319)) (lf 3506545))))) (node (node (node (node (node (lf 90117) (lf 3424633) (lf 90117) (lf 90117)) (node (lf 61027123585063) (lf 927836091842150430) (lf 61027123585063) (lf 61027123585063)) (node (lf 132505178595533) (lf 8560172030501967134728) (lf 132505178595533) (lf 132505178595533)) (lf 62129856946281)) (node (node (lf 1006739467) (lf 107214597963816) (lf 1006739467) (lf 1006739467)) (node (lf 66524279136297) (lf 1135023662652096552) (lf 66524279136297) (lf 66524279136297)) (node (lf 1117015867454554312) (lf 11007164452) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 13872496543863466164312)) (node (node (lf 2080563207) (lf 1080980471888609364) (lf 2080563207) (lf 2080563207)) (node (lf 106115691389105) (lf 9298077849736501100602) (lf 106115691389105) (lf 106115691389105)) (node (lf 1990887) (lf 130852890460196) (lf 1990887) (lf 1990887)) (lf 3244301)) (node (node (lf 1315106069458231330) (lf 113261912113206) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 8560262142083443769540) (lf 1098994319501459506) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136905372803273) (lf 130855843790958) (lf 136905372803273) (lf 136905372803273)) (lf 3408201))) (node (node (node (lf 1597587) (lf 1335336) (lf 1597587) (lf 1597587)) (node (lf 12282388627) (lf 7822257243650597011486) (lf 12282388627) (lf 12282388627)) (node (lf 1728707) (lf 6789203536828359393292) (lf 1728707) (lf 1728707)) (lf 132506789224625)) (node (node (lf 11610988683) (lf 107214867365946) (lf 11610988683) (lf 11610988683)) (node (lf 34638576115755) (lf 837769590141796398) (lf 34638576115755) (lf 34638576115755)) (node (lf 2056403) (lf 11946688562) (lf 2056403) (lf 2056403)) (lf 2056315)) (node (node (lf 1269899) (lf 105563719991326) (lf 1269899) (lf 1269899)) (node (lf 1613893) (lf 9150503904843137646664) (lf 1613893) (lf 1613893)) (node (lf 7315693605) (lf 11812519974) (lf 7315693605) (lf 7315693605)) (lf 3490079)) (node (node (lf 1035927981061849222) (lf 112163071557696) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8634004080183119200394) (lf 116012436979780) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943787) (lf 134152364916786) (lf 16040943787) (lf 16040943787)) (lf 3539279))) (node (node (node (lf 11074117765) (lf 13087752250) (lf 11074117765) (lf 11074117765)) (node (lf 134152768077988) (lf 8265096195010743402526) (lf 134152768077988) (lf 134152768077988)) (node (lf 729111) (lf 792727002435371022) (lf 729111) (lf 729111)) (lf 68727329415253)) (node (node (lf 113810124955787) (lf 1008913531129298998) (lf 113810124955787) (lf 113810124955787)) (node (lf 1423205656265465914) (lf 954876376337989678) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 14832804045) (lf 1062977066146562152) (lf 14832804045) (lf 14832804045)) (lf 68727329235005)) (node (node (lf 120957017735308) (lf 14227767336) (lf 120957017735308) (lf 120957017735308)) (node (lf 7822338331541218279556) (lf 116007872462860) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047274567) (lf 1062946280492073002) (lf 7047274567) (lf 7047274567)) (lf 3260715)) (node (node (lf 10994736881380318601250) (lf 123158993305676) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 121510062301381) (lf 792711608869699592) (lf 121510062301381) (lf 121510062301381)) (node (lf 130307900154029) (lf 134152767569976) (lf 130307900154029) (lf 130307900154029)) (lf 3440993))) (node (node (node (lf 13355835527) (lf 16107724912) (lf 13355835527) (lf 13355835527)) (node (lf 135802102669479) (lf 900822184887795752) (lf 135802102669479) (lf 135802102669479)) (node (lf 1630359) (lf 8781532962685419290638) (lf 1630359) (lf 1630359)) (lf 9298276040563618513108)) (node (node (lf 3422740499) (lf 954870336271843392) (lf 3422740499) (lf 3422740499)) (node (lf 12953575611) (lf 9150449851752004452406) (lf 12953575611) (lf 12953575611)) (node (lf 123709823844560) (lf 828759099465728036) (lf 123709823844560) (lf 123709823844560)) (lf 16779231470)) (node (node (lf 855771900802187406) (lf 16912842876) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 12101460469257547055112) (lf 96768164093990) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 66528037642341) (lf 101166881407032) (lf 66528037642341) (lf 66528037642341)) (lf 3375425)) (node (node (lf 97318390243469) (lf 136355548954736) (lf 97318390243469) (lf 97318390243469)) (node (lf 12322920488879339946054) (lf 93467615510536) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1957999) (lf 127556503011396) (lf 1957999) (lf 1957999)) (lf 3309933)))) (node (node (node (node (lf 1106053) (lf 3539321) (lf 1106053) (lf 1106053)) (node (lf 11142328850567594819598) (lf 900806791724908574) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 123709085556937) (lf 127552476479496) (lf 123709085556937) (lf 123709085556937)) (lf 202317723713644)) (node (node (lf 10403029131) (lf 112163272884264) (lf 10403029131) (lf 10403029131)) (node (lf 16711622839) (lf 113261241024558) (lf 16711622839) (lf 16711622839)) (node (lf 680011) (lf 801734202898137130) (lf 680011) (lf 680011)) (lf 13872496542763149099064)) (node (node (lf 12282159251) (lf 1117015863829921888) (lf 12282159251) (lf 12282159251)) (node (lf 869299194036617376) (lf 9150593969139103825978) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1925315) (lf 7010528451209908797478) (lf 1925315) (lf 1925315)) (lf 3408145)) (node (node (lf 1026915284114751620) (lf 136351656640566) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8560262142083443769480) (lf 1062965522885083192) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1117020816129425608) (lf 15839133804) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3244363))) (node (node (node (lf 2483101701) (lf 1409091) (lf 2483101701) (lf 2483101701)) (node (lf 8929061901273685835922) (lf 7527136360068471586846) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327135043605) (lf 104463000387596) (lf 64327135043605) (lf 64327135043605)) (lf 1085498367919390896)) (node (node (lf 13758472325) (lf 131954482970736) (lf 13758472325) (lf 13758472325)) (node (lf 105015911211163) (lf 1135007169977434158) (lf 105015911211163) (lf 105015911211163)) (node (lf 2056347) (lf 12349341752) (lf 2056347) (lf 2056347)) (lf 2072827)) (node (node (lf 12550660251) (lf 116558836432926) (lf 12550660251) (lf 12550660251)) (node (lf 46734412128261) (lf 9298167931624653324364) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906709733) (lf 936849888703348774) (lf 15906709733) (lf 15906709733)) (lf 3227941)) (node (node (lf 57727112241189) (lf 131954281152576) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928551661581) (lf 129756533751916) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 1062950674377441336) (lf 1941613) (lf 1941613)) (lf 3473749))) (node (node (node (lf 13221798021) (lf 13087801408) (lf 13221798021) (lf 13221798021)) (node (lf 31339772796967) (lf 9298167906335885885470) (lf 31339772796967) (lf 31339772796967)) (node (lf 974919) (lf 114361021612046) (lf 974919) (lf 974919)) (lf 16712114419)) (node (node (lf 113259295359110) (lf 1135014320695902262) (lf 113259295359110) (lf 113259295359110)) (node (lf 35738356244535) (lf 1080987063388209198) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810637) (lf 15839002732) (lf 1810637) (lf 1810637)) (lf 14020088513050138345532)) (node (node (lf 10551960965571011592206) (lf 16912449576) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1630279) (lf 1098994316951322636) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 8707691958588081111082) (lf 16577798375) (lf 16577798375)) (lf 3162419)) (node (node (lf 129205167038635) (lf 116562057658446) (lf 129205167038635) (lf 129205167038635)) (node (lf 130306155323533) (lf 78074452492296) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104396091597) (lf 13153894460) (lf 139104396091597) (lf 139104396091597)) (lf 3539297))) (node (node (node (lf 1122313) (lf 16913031292) (lf 1122313) (lf 1122313)) (node (lf 135801968418983) (lf 1135009369000722472) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510288981) (lf 13959806990) (lf 6510288981) (lf 6510288981)) (lf 8121147447)) (node (node (lf 1220629) (lf 954873085252239432) (lf 1220629) (lf 1220629)) (node (lf 105015911309471) (lf 9298077847537477845046) (lf 105015911309471) (lf 105015911309471)) (node (lf 843877) (lf 1044931881579905060) (lf 843877) (lf 843877)) (lf 137455464202430)) (node (node (lf 123708011454623) (lf 13422362670) (lf 123708011454623) (lf 123708011454623)) (node (lf 128106595147973) (lf 1098994318696153126) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129453998121) (lf 107763951239228) (lf 62129453998121) (lf 62129453998121)) (lf 3506497)) (node (node (lf 792728653582860428) (lf 837756396002148382) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 100949364644899552838074382) (lf 114361021562888) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13503521126143666995278) (lf 15570960488) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 3285391)))) (node (node (node (node (lf 1138823) (lf 3391869) (lf 1138823) (lf 1138823)) (node (lf 131954281685164) (lf 6863008537417445982238) (lf 131954281685164) (lf 131954281685164)) (node (lf 1008921229322191048) (lf 78074720927756) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 132507192107217)) (node (node (lf 13624270987) (lf 123151745310760) (lf 13624270987) (lf 13624270987)) (node (lf 1531963) (lf 1135007173199233078) (lf 1531963) (lf 1531963)) (node (lf 614427) (lf 97868347342898) (lf 614427) (lf 614427)) (lf 136905641107641)) (node (node (lf 819742003734659206) (lf 1117024662070427760) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115221553312) (lf 8265069192104676802624) (lf 106115221553312) (lf 106115221553312)) (node (lf 8929278100447367282850) (lf 828759099599945766) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178773)) (node (node (lf 88858040197222780681601030) (lf 112162668904506) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7181295691) (lf 127557509644348) (lf 7181295691) (lf 7181295691)) (node (lf 7315742763) (lf 7010591508201761865778) (lf 7315742763) (lf 7315742763)) (lf 3440973))) (node (node (node (lf 2483200005) (lf 548910) (lf 2483200005) (lf 2483200005)) (node (lf 12013838485) (lf 9150449838557864919070) (lf 12013838485) (lf 12013838485)) (node (lf 134704738771141) (lf 129751768203276) (lf 134704738771141) (lf 134704738771141)) (lf 7852679219)) (node (node (lf 2080497675) (lf 123158389325870) (lf 2080497675) (lf 2080497675)) (node (lf 855786745484361882) (lf 954868679756480558) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8389402717) (lf 1310780) (lf 8389402717) (lf 8389402717)) (lf 2056435)) (node (node (lf 10805797005) (lf 138549069316126) (lf 10805797005) (lf 10805797005)) (node (lf 117111747322053) (lf 9298276029010826690656) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443613413) (lf 1044926379994873894) (lf 16443613413) (lf 16443613413)) (lf 3162407)) (node (node (lf 31338833158153) (lf 113263120072776) (lf 31338833158153) (lf 31338833158153)) (node (lf 12249124504285601153036) (lf 1099005866588143720) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 68727060930637) (lf 9002866893062316474424) (lf 68727060930637) (lf 68727060930637)) (lf 3473751))) (node (node (node (lf 2617368583) (lf 13826023502) (lf 2617368583) (lf 2617368583)) (node (lf 93696104703966975552176150) (lf 109955994992680) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1777875) (lf 97866064740366) (lf 1777875) (lf 1777875)) (lf 139104933028053)) (node (node (lf 1006739465) (lf 918841538850160698) (lf 1006739465) (lf 1006739465)) (node (lf 35738356211743) (lf 7527109351664846848054) (lf 35738356211743) (lf 35738356211743)) (node (lf 778271) (lf 792724804888477732) (lf 778271) (lf 778271)) (lf 139105000128748)) (node (node (lf 86441664369572064459407374) (lf 12886310976) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 13490512007) (lf 14161182740) (lf 13490512007) (lf 13490512007)) (node (lf 16040911047) (lf 8560145027595900534826) (lf 16040911047) (lf 16040911047)) (lf 3506487)) (node (node (lf 8633913990596238000266) (lf 138552290541646) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8707854109071898132676) (lf 6789140484234552836104) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127590573) (lf 15972810812) (lf 139104127590573) (lf 139104127590573)) (lf 3309923))) (node (node (node (lf 9740205152082650513412) (lf 900827138461597726) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 9076653869361651925158) (lf 1135012667535654952) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120967257) (lf 130851414065166) (lf 8120967257) (lf 8120967257)) (lf 16712130743)) (node (node (lf 14295408787) (lf 1135017070347386952) (lf 14295408787) (lf 14295408787)) (node (lf 864796144299327646) (lf 9298276005921082507318) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 942187) (lf 97867541135396) (lf 942187) (lf 942187)) (lf 3293443)) (node (node (lf 319523) (lf 15033172014) (lf 319523) (lf 319523)) (node (lf 128107132035269) (lf 14161674416) (lf 128107132035269) (lf 128107132035269)) (node (lf 108807751488355205487591464) (lf 114361961414718) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3195205)) (node (node (lf 1062946280693858444) (lf 927828389891735582) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 131405532717199) (lf 8560090965708674318344) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507192090831) (lf 130857453863016) (lf 132507192090831) (lf 132507192090831)) (lf 3441009)))) (node (node (node (node (lf 1204363) (lf 3506557) (lf 1204363) (lf 1204363)) (node (lf 11289920815357227327522) (lf 9150404802561591132190) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1080987069898653896) (lf 91268860657676) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 132507191877809)) (node (node (lf 1155085) (lf 138551552344104) (lf 1155085) (lf 1155085)) (node (lf 33539064487963) (lf 1080966176693944378) (lf 33539064487963) (lf 33539064487963)) (node (lf 1810635) (lf 1441952) (lf 1810635) (lf 1810635)) (lf 1121531563521802424)) (node (node (lf 3959676955) (lf 11544018974) (lf 3959676955) (lf 3959676955)) (node (lf 614467) (lf 9298113881832055013440) (lf 614467) (lf 614467)) (node (lf 7047258181) (lf 114361021808678) (lf 7047258181) (lf 7047258181)) (lf 3359007)) (node (node (lf 127005875298439) (lf 131953878499386) (lf 127005875298439) (lf 127005875298439)) (node (lf 15772262603) (lf 1728572) (lf 15772262603) (lf 15772262603)) (node (lf 15906726091) (lf 107764085456946) (lf 15906726091) (lf 15906726091)) (lf 3408207))) (node (node (node (lf 10000343173) (lf 13087719478) (lf 10000343173) (lf 10000343173)) (node (lf 16443187365) (lf 8855337962174994251806) (lf 16443187365) (lf 16443187365)) (node (lf 9003002018649834406036) (lf 10738581518) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16846315699)) (node (node (lf 3154370575) (lf 878304194132918326) (lf 3154370575) (lf 3154370575)) (node (lf 1126002723126591642) (lf 1117002666804314158) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101305045) (lf 127557308776552) (lf 15101305045) (lf 15101305045)) (lf 16846250171)) (node (node (lf 14832279693) (lf 12482723880) (lf 14832279693) (lf 14832279693)) (node (lf 125908377247941) (lf 14161084424) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547813) (lf 104464745218086) (lf 16443547813) (lf 16443547813)) (lf 3457321)) (node (node (lf 10920940896786378440712) (lf 136352864600136) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 114912724082829) (lf 15973638254) (lf 114912724082829) (lf 114912724082829)) (node (lf 13429788191944845590604) (lf 13960151096) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3539291))) (node (node (node (lf 11208302727) (lf 15033983072) (lf 11208302727) (lf 11208302727)) (node (lf 105015777091751) (lf 837769590141796392) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728711) (lf 101164599672846) (lf 1728711) (lf 1728711)) (lf 139104664461525)) (node (node (lf 18253725704) (lf 1116999922454822970) (lf 18253725704) (lf 18253725704)) (node (lf 34638576082975) (lf 9297996782744185028662) (lf 34638576082975) (lf 34638576082975)) (node (lf 193520556818524) (lf 91270471270436) (lf 193520556818524) (lf 193520556818524)) (lf 139104597410012)) (node (node (lf 105014032031887) (lf 14228488276) (lf 105014032031887) (lf 105014032031887)) (node (lf 1646665) (lf 1728672) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266164902) (lf 127554758180906) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3178813)) (node (node (lf 130304007577771) (lf 138552693194836) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707854107422429315212) (lf 6567788562548890320904) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298240007368016167084) (lf 127556100358206) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3342697))) (node (node (node (lf 109960357789828) (lf 1080971123556745246) (lf 109960357789828) (lf 109960357789828)) (node (lf 9076653868811560468630) (lf 1117004865827602472) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711885013) (lf 11812372500) (lf 16711885013) (lf 16711885013)) (lf 2023607)) (node (node (lf 14295408773) (lf 1080976073842098252) (lf 14295408773) (lf 14295408773)) (node (lf 1441187619047702584) (lf 9298059835337991585850) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990885) (lf 8560145024297365651492) (lf 1990885) (lf 1990885)) (lf 3514795)) (node (node (lf 1368227) (lf 102266795671606) (lf 1368227) (lf 1368227)) (node (lf 128106595131529) (lf 1441887) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835915977) (lf 1062957276011003972) (lf 136904835915977) (lf 136904835915977)) (lf 3342661)) (node (node (lf 34637770743823) (lf 1116979577059868702) (lf 34637770743823) (lf 34637770743823)) (node (lf 1071971074416623758) (lf 101164197019656) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 16040943823) (lf 3539313))))) (node (node (node (node (node (lf 155653) (lf 3449251) (lf 155653) (lf 155653)) (node (lf 61026049777679) (lf 819741997224280094) (lf 61026049777679) (lf 61026049777679)) (node (lf 123709085573321) (lf 107761266884616) (lf 123709085573321) (lf 123709085573321)) (lf 1657386792662171752)) (node (node (lf 2885787659) (lf 102265520603176) (lf 2885787659) (lf 2885787659)) (node (lf 66524816023593) (lf 1135030259721961512) (lf 66524816023593) (lf 66524816023593)) (node (lf 761931) (lf 1098969579281874982) (lf 761931) (lf 761931)) (lf 13872496543863466164280)) (node (node (lf 3691241495) (lf 1117009268907638868) (lf 3691241495) (lf 3691241495)) (node (lf 106115691389089) (lf 8855392020763685584954) (lf 106115691389089) (lf 106115691389089)) (node (lf 1892547) (lf 134151425392676) (lf 1892547) (lf 1892547)) (lf 3293453)) (node (node (lf 10773348921001831055364) (lf 116560447045686) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7969930299079227113608) (lf 14161428530) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9150666052579048063176) (lf 1704112) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3424585))) (node (node (node (lf 7158066364012550996100) (lf 1597480) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16308953267) (lf 8264979101420431556638) (lf 16308953267) (lf 16308953267)) (node (lf 1990867) (lf 97865930522636) (lf 1990867) (lf 1990867)) (lf 1085498367919587536)) (node (node (lf 13758472331) (lf 112161730093132) (lf 13758472331) (lf 13758472331)) (node (lf 94905178124558541550665754) (lf 864791188308672558) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1728667) (lf 101165807665208) (lf 1728667) (lf 1728667)) (lf 8389615731)) (node (node (lf 1532059) (lf 109961766567966) (lf 1532059) (lf 1532059)) (node (lf 46734412161093) (lf 9150512912042392404040) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564549) (lf 8560090982201348735014) (lf 7852564549) (lf 7852564549)) (lf 3522847)) (node (node (lf 1035927981061849222) (lf 113262583201856) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1679437) (lf 1044951125180874820) (lf 1679437) (lf 1679437)) (node (lf 16846250155) (lf 855785088431390776) (lf 16846250155) (lf 16846250155)) (lf 3375445))) (node (node (node (lf 13221601413) (lf 12885426211) (lf 13221601413) (lf 13221601413)) (node (lf 134152365310100) (lf 9150539910550412492830) (lf 134152365310100) (lf 134152365310100)) (node (lf 680007) (lf 936842190511226894) (lf 680007) (lf 680007)) (lf 68727597867093)) (node (node (lf 113810124955783) (lf 1080963977066709046) (lf 113810124955783) (lf 113810124955783)) (node (lf 173731159187514) (lf 1008919572671741998) (lf 173731159187514) (lf 173731159187514)) (node (lf 16980353237) (lf 1099005863165591656) (lf 16980353237) (lf 16980353237)) (lf 14020088513050675347548)) (node (node (lf 120956615032972) (lf 15033172008) (lf 120956615032972) (lf 120956615032972)) (node (lf 8412634141899923931268) (lf 950367282910494732) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274535) (lf 11812552746) (lf 7047274535) (lf 7047274535)) (lf 3309867)) (node (node (lf 10994736874783047434250) (lf 131955086458956) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 130306155323589) (lf 7231763262812585050120) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104396091621) (lf 114361960480828) (lf 139104396091621) (lf 139104396091621)) (lf 3473761))) (node (node (node (lf 11208417415) (lf 16644333688) (lf 11208417415) (lf 11208417415)) (node (lf 105015642841255) (lf 954865381221548072) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023575) (lf 107761669537806) (lf 2023575) (lf 2023575)) (lf 2023543)) (node (node (lf 10134659219) (lf 1080971125838446656) (lf 10134659219) (lf 10134659219)) (node (lf 106115691372703) (lf 9298023804341949300790) (lf 106115691372703) (lf 106115691372703)) (node (lf 1013430876934635680) (lf 96768029589540) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 16779231422)) (node (node (lf 855771350710796430) (lf 12214255662) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12101532535098123534344) (lf 116009617293350) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 62129454227529) (lf 1044936280431722552) (lf 62129454227529) (lf 62129454227529)) (lf 3408193)) (node (node (lf 130304007577765) (lf 138554572243056) (lf 130304007577765) (lf 130304007577765)) (node (lf 12322848423038629232654) (lf 828759097586679816) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 62129856929839) (lf 129755526299716) (lf 62129856929839) (lf 62129856929839)) (lf 3342701)))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 1138821) (lf 1138821)) (node (lf 132504104607917) (lf 954849988058660894) (lf 132504104607917) (lf 132504104607917)) (node (lf 132505178579145) (lf 129751499767816) (lf 132505178579145) (lf 132505178579145)) (lf 202317723713640)) (node (node (lf 11476770955) (lf 116561319460904) (lf 11476770955) (lf 11476770955)) (node (lf 136902151184567) (lf 837769597792239670) (lf 136902151184567) (lf 136902151184567)) (node (lf 1007699) (lf 93469226270762) (lf 1007699) (lf 1007699)) (lf 136905775554745)) (node (node (lf 10671546503) (lf 1117015865977405536) (lf 10671546503) (lf 10671546503)) (node (lf 106115624272048) (lf 9298239979323086733370) (lf 106115624272048) (lf 106115624272048)) (node (lf 1925283) (lf 7231889380094826070054) (lf 1925283) (lf 1925283)) (lf 3440913)) (node (node (lf 1368103) (lf 138550679928886) (lf 1368103) (lf 1368103)) (node (lf 8560262142083443753096) (lf 14161477688) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1117024664621465800) (lf 15973351534) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3342667))) (node (node (node (lf 4630585349) (lf 1597612) (lf 4630585349) (lf 4630585349)) (node (lf 12416606373) (lf 7600923336363444011038) (lf 12416606373) (lf 12416606373)) (node (lf 102762974726248130400632900) (lf 107761535320076) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1085498367650955440)) (node (node (lf 13758734477) (lf 136352529481848) (lf 13758734477) (lf 13758734477)) (node (lf 138001528610987) (lf 864793387331960878) (lf 138001528610987) (lf 138001528610987)) (node (lf 1126020867216195738) (lf 104464342564924) (lf 1126020867216195738) (lf 1126020867216195738)) (lf 16980599027)) (node (node (lf 12550627475) (lf 123155906297886) (lf 12550627475) (lf 12550627475)) (node (lf 97926681079912863791333380) (lf 9150593980134220103758) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443580645) (lf 8560118003799113007142) (lf 16443580645) (lf 16443580645)) (lf 3260709)) (node (node (lf 31338833174537) (lf 136352327729216) (lf 31338833174537) (lf 31338833174537)) (node (lf 12249124504285601153092) (lf 1704019) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 68727060930667) (lf 1098979471933276216) (lf 68727060930667) (lf 68727060930667)) (lf 3490133))) (node (node (node (lf 1105927) (lf 13423108168) (lf 1105927) (lf 1105927)) (node (lf 34638441930791) (lf 100059182383144) (lf 34638441930791) (lf 34638441930791)) (node (lf 581655) (lf 1062946278613024782) (lf 581655) (lf 581655)) (lf 139104664576213)) (node (node (lf 113260302033034) (lf 878307492936286266) (lf 113260302033034) (lf 113260302033034)) (node (lf 35738356244527) (lf 1117015860944044078) (lf 35738356244527) (lf 35738356244527)) (node (lf 2072797) (lf 15973220462) (lf 2072797) (lf 2072797)) (lf 14020088509751603462204)) (node (node (lf 10551960982613777399830) (lf 1409070) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 5302198343) (lf 14161117196) (lf 5302198343) (lf 5302198343)) (node (lf 15638257863) (lf 101166478721066) (lf 15638257863) (lf 15638257863)) (lf 3227955)) (node (node (lf 837764100167843978) (lf 123159127523406) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 130306960629957) (lf 10738532360) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104396091565) (lf 1703996) (lf 139104396091565) (lf 139104396091565)) (lf 3162467))) (node (node (node (lf 2751537159) (lf 107213927727134) (lf 2751537159) (lf 2751537159)) (node (lf 105015642742935) (lf 900825483422728232) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973385289) (lf 8781695092272004923406) (lf 5973385289) (lf 5973385289)) (lf 16712130803)) (node (node (lf 151734014066692) (lf 1008916280780783688) (lf 151734014066692) (lf 151734014066692)) (node (lf 12819325111) (lf 9150539923744552026166) (lf 12819325111) (lf 12819325111)) (node (lf 876645) (lf 11812503588) (lf 876645) (lf 876645)) (lf 3162371)) (node (node (lf 15101075617) (lf 13690830894) (lf 15101075617) (lf 15101075617)) (node (lf 114912455614601) (lf 14161330214) (lf 114912455614601) (lf 114912455614601)) (node (lf 66527500509225) (lf 127555160834108) (lf 66527500509225) (lf 66527500509225)) (lf 3522881)) (node (node (lf 1062946280693907620) (lf 864777994169024542) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 131405666967755) (lf 1044931879700856840) (lf 131405666967755) (lf 131405666967755)) (node (lf 110620845065368920025317422) (lf 15839395948) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3309935)))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 1204359) (lf 1204359)) (node (lf 16107700401) (lf 7084369466302363254814) (lf 16107700401) (lf 16107700401)) (node (lf 1080978823360118984) (lf 792714907673067532) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 132507192107185)) (node (node (lf 11476885643) (lf 123158389325864) (lf 11476885643) (lf 11476885643)) (node (lf 34638710399027) (lf 918836590108311610) (lf 34638710399027) (lf 34638710399027)) (node (lf 1007643) (lf 11812470844) (lf 1007643) (lf 1007643)) (lf 136904835801273)) (node (node (lf 1269787) (lf 1135039060579942512) (lf 1269787) (lf 1269787)) (node (lf 1597507) (lf 9150512907644345892928) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 96768163807270) (lf 1876069) (lf 1876069)) (lf 3277077)) (node (node (lf 88859811120685952419553314) (lf 113262180548666) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 5302214667) (lf 129756532932668) (lf 5302214667) (lf 5302214667)) (node (lf 7449960491) (lf 8707691962986127622194) (lf 7449960491) (lf 7449960491)) (lf 3457357))) (node (node (node (lf 4630683653) (lf 1597486) (lf 4630683653) (lf 4630683653)) (node (lf 16443138213) (lf 9298023791147809767454) (lf 16443138213) (lf 16443138213)) (node (lf 134704470204565) (lf 130851279847436) (lf 134704470204565) (lf 134704470204565)) (lf 16443662515)) (node (node (lf 5301723147) (lf 136352529055790) (lf 5301723147) (lf 5301723147)) (node (lf 1126004372998078634) (lf 1008911876090232878) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6241820749) (lf 1098982773421408318) (lf 6241820749) (lf 6241820749)) (lf 2056427)) (node (node (lf 10805747853) (lf 1409064) (lf 10805747853) (lf 10805747853)) (node (lf 125908377215173) (lf 116007604027400) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676933) (lf 11140562982) (lf 15906676933) (lf 15906676933)) (lf 3211559)) (node (node (lf 57728185999397) (lf 116561655005256) (lf 57728185999397) (lf 57728185999397)) (node (lf 12249124504285601103884) (lf 15570985064) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 68726792429645) (lf 104465953177656) (lf 68726792429645) (lf 68726792429645)) (lf 3359067))) (node (node (node (lf 4764852231) (lf 14228414548) (lf 4764852231) (lf 4764852231)) (node (lf 93696104730989123407757334) (lf 123151745138728) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777863) (lf 828740400788733966) (lf 1777863) (lf 1777863)) (lf 16980582645)) (node (node (lf 149534520999944) (lf 954870335869190202) (lf 149534520999944) (lf 149534520999944)) (node (lf 35738356146207) (lf 8264979114614571089974) (lf 35738356146207) (lf 35738356146207)) (node (lf 1843297) (lf 6567788577942053109796) (lf 1843297) (lf 1843297)) (lf 139105000128732)) (node (node (lf 88521357582479) (lf 13423181896) (lf 88521357582479) (lf 88521357582479)) (node (lf 15503843527) (lf 14161412256) (lf 15503843527) (lf 15503843527)) (node (lf 16040911015) (lf 104465013653546) (lf 16040911015) (lf 16040911015)) (lf 3211577)) (node (node (lf 1053944578863022218) (lf 123159530176596) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8117504253868195217548) (lf 8560027915313891016712) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 130307497500845) (lf 16375513148) (lf 130307497500845) (lf 130307497500845)) (lf 3178857))) (node (node (node (lf 9195012228) (lf 918841536971112478) (lf 9195012228) (lf 9195012228)) (node (lf 9076653869361651925142) (lf 1008916274136809512) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120901705) (lf 134149948997646) (lf 8120901705) (lf 8120901705)) (lf 2023667)) (node (node (lf 1220741) (lf 927853686511222860) (lf 1220741) (lf 1220741)) (node (lf 1581121) (lf 7527172404258653405242) (lf 1581121) (lf 1581121)) (node (lf 106994141370981130044981282) (lf 8560118002699601379364) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3318163)) (node (node (lf 352291) (lf 16107044910) (lf 352291) (lf 352291)) (node (lf 114912455598217) (lf 129756533489772) (lf 114912455598217) (lf 114912455598217)) (node (lf 108807751488355205353373736) (lf 1044939578966605886) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3227973)) (node (node (lf 34637770743847) (lf 954849988058611742) (lf 34637770743847) (lf 34637770743847)) (node (lf 1071971074416656582) (lf 97865662087176) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16175194343) (lf 134155988795496) (lf 16175194343) (lf 16175194343)) (lf 3457393)))) (node (node (node (node (lf 1335435) (lf 3383707) (lf 1335435) (lf 1335435)) (node (lf 11289920813158002606098) (lf 7084387480700872769566) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 696403) (lf 936842190377009164) (lf 696403) (lf 696403)) (lf 132507057856721)) (node (node (lf 5167489035) (lf 13087637550) (lf 5167489035) (lf 5167489035)) (node (lf 67624059232307) (lf 1116994973712973882) (lf 67624059232307) (lf 67624059232307)) (node (lf 2056413) (lf 828760198708920370) (lf 2056413) (lf 2056413)) (lf 9187586568371679461560)) (node (node (lf 3959644171) (lf 10603577374) (lf 3959644171) (lf 3959644171)) (node (lf 1614019) (lf 9150593972437638709312) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 1044931881714122790) (lf 7047258149) (lf 7047258149)) (lf 3408159)) (node (node (lf 100066766635142) (lf 136351925076026) (lf 100066766635142) (lf 100066766635142)) (node (lf 13758980235) (lf 116012436930622) (lf 13758980235) (lf 13758980235)) (node (lf 15906726059) (lf 13960101938) (lf 15906726059) (lf 15906726059)) (lf 3440975))) (node (node (node (lf 11074084997) (lf 12482723875) (lf 11074084997) (lf 11074084997)) (node (lf 16443187349) (lf 9298059819944828796958) (lf 16443187349) (lf 16443187349)) (node (lf 9003002017000365523092) (lf 90169483231246) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 9224480056519836713138)) (node (node (lf 5301854223) (lf 900827140072210486) (lf 5301854223) (lf 5301854223)) (node (lf 9224227823600260169882) (lf 1135017065582231598) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101305037) (lf 129756332032108) (lf 15101305037) (lf 15101305037)) (lf 2072701)) (node (node (lf 87971266199692) (lf 12885426216) (lf 87971266199692) (lf 87971266199692)) (node (lf 117111747289221) (lf 950350790235832332) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369543845) (lf 8560172046994641551398) (lf 15369543845) (lf 15369543845)) (lf 3162411)) (node (node (lf 1400875) (lf 138551887888456) (lf 1400875) (lf 1400875)) (node (lf 130305886871749) (lf 76974940848136) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104396091627) (lf 127555697705016) (lf 139104396091627) (lf 139104396091627)) (lf 3318163))) (node (node (node (lf 13355786375) (lf 16107044899) (lf 13355786375) (lf 13355786375)) (node (lf 105015777091735) (lf 1008906378532012072) (lf 105015777091735) (lf 105015777091735)) (node (lf 2023635) (lf 9529950222) (lf 2023635) (lf 2023635)) (lf 16980549861)) (node (node (lf 18253709320) (lf 1135014320964337722) (lf 18253709320) (lf 18253709320)) (node (lf 34638307647519) (lf 7527136373262611120182) (lf 34638307647519) (lf 34638307647519)) (node (lf 193520556818520) (lf 6567806592340562624548) (lf 193520556818520) (lf 193520556818520)) (lf 16846348479)) (node (node (lf 105014031999119) (lf 15033794656) (lf 105014031999119) (lf 105014031999119)) (node (lf 57729259987013) (lf 1310815) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 114361156108338) (lf 1908841) (lf 1908841)) (lf 3244349)) (node (node (lf 95119232770189) (lf 131956428636256) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898083468) (lf 6789149491433807593480) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8855504637150434525356) (lf 129755123646526) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3178861))) (node (node (node (lf 13422895238) (lf 1135014319085289502) (lf 13422895238) (lf 13422895238)) (node (lf 1515577) (lf 1135019264605519912) (lf 1515577) (lf 1515577)) (node (lf 15101272265) (lf 9932603412) (lf 15101272265) (lf 15101272265)) (lf 16577781943)) (node (node (lf 1237015) (lf 1117004870861127756) (lf 1237015) (lf 1237015)) (node (lf 175926223028284) (lf 8265060181606887161914) (lf 175926223028284) (lf 175926223028284)) (node (lf 1876163) (lf 104464611000356) (lf 1876163) (lf 1876163)) (lf 3178761)) (node (node (lf 1400995) (lf 105565330604086) (lf 1400995) (lf 1400995)) (node (lf 128107668971721) (lf 116010422599730) (lf 128107668971721) (lf 128107668971721)) (node (lf 136905372803301) (lf 13154779204) (lf 136905372803301) (lf 136905372803301)) (lf 3162439)) (node (node (lf 61027123585067) (lf 1134993975837786142) (lf 61027123585067) (lf 61027123585067)) (node (lf 1071970524325265550) (lf 9127297032) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 16040911055) (lf 3252619))))) (node (node (node (node (node (lf 90119) (lf 3473785) (lf 90119) (lf 90119)) (node (lf 11142112669538808283150) (lf 837756396002197534) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 132505178595529) (lf 1044949471886901256) (lf 132505178595529) (lf 132505178595529)) (lf 1657386792662171752)) (node (node (lf 2885804043) (lf 107214866432040) (lf 2885804043) (lf 2885804043)) (node (lf 1405158271937331240) (lf 1135043453861691432) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 1007709) (lf 11141382182) (lf 1007709) (lf 1007709)) (lf 13872496543863466033208)) (node (node (lf 10256632915856606773254) (lf 1135023667417153620) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115691323553) (lf 9298113878533520130106) (lf 106115691323553) (lf 106115691323553)) (node (lf 1892515) (lf 792727004045983782) (lf 1892515) (lf 1892515)) (lf 3326221)) (node (node (lf 1315106069256880132) (lf 123157516910646) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8560226109437932765320) (lf 116010825252920) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1117024664621465828) (lf 1062977067220303976) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3457353))) (node (node (node (lf 1089541) (lf 1409059) (lf 1089541) (lf 1089541)) (node (lf 12550824083) (lf 8855274911780210950174) (lf 12550824083) (lf 12550824083)) (node (lf 1728659) (lf 828739301277106188) (lf 1728659) (lf 1728659)) (lf 1085498367919587504)) (node (node (lf 112711552835723) (lf 112163273670732) (lf 112711552835723) (lf 112711552835723)) (node (lf 94905178124558541550600218) (lf 1008906378532012078) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2056395) (lf 882806692772347960) (lf 2056395) (lf 2056395)) (lf 8389615723)) (node (node (lf 10671579283) (lf 112160789856286) (lf 10671579283) (lf 10671579283)) (node (lf 42336097181701) (lf 9298113886230101524552) (lf 42336097181701) (lf 42336097181701)) (node (lf 7852564517) (lf 97867675353126) (lf 7852564517) (lf 7852564517)) (lf 3178789)) (node (node (lf 31338833174565) (lf 116561118134336) (lf 31338833174565) (lf 31338833174565)) (node (lf 59928551710789) (lf 1098994320709419076) (lf 59928551710789) (lf 59928551710789)) (node (lf 15772246187) (lf 882806686598266936) (lf 15772246187) (lf 15772246187)) (lf 3391829))) (node (node (node (lf 11074183301) (lf 12886237248) (lf 11074183301) (lf 11074183301)) (node (lf 134152767963284) (lf 8855446048566051340318) (lf 134152767963284) (lf 134152767963284)) (node (lf 974931) (lf 855780695753605134) (lf 974931) (lf 974931)) (lf 68727329300565)) (node (node (lf 86871016292486) (lf 1080971125167358006) (lf 86871016292486) (lf 86871016292486)) (node (lf 173731159212093) (lf 1117005965339246638) (lf 173731159212093) (lf 173731159212093)) (node (lf 1810645) (lf 15570567272) (lf 1810645) (lf 1810645)) (lf 14020088513050675347516)) (node (node (lf 120957017686156) (lf 16107044904) (lf 120957017686156) (lf 120957017686156)) (node (lf 8412670170696942895236) (lf 1044951121422778380) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927719) (lf 97867943788586) (lf 7449927719) (lf 7449927719)) (lf 3359023)) (node (node (lf 10994736881380117200906) (lf 136353133035596) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 114912724033677) (lf 936826796945555464) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057823949) (lf 1044939574134423612) (lf 132507057823949) (lf 132507057823949)) (lf 3490145))) (node (node (node (lf 13356032135) (lf 16644595832) (lf 13356032135) (lf 13356032135)) (node (lf 105015642841239) (lf 1008908577555300392) (lf 105015642841239) (lf 105015642841239)) (node (lf 1108004269683425430) (lf 1044949472289554446) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 8121147507)) (node (node (lf 12013707411) (lf 1116999922857476160) (lf 12013707411) (lf 12013707411)) (node (lf 12953575607) (lf 9298059833138968330294) (lf 12953575607) (lf 12953575607)) (node (lf 123709823844512) (lf 855780697230000164) (lf 123709823844512) (lf 123709823844512)) (lf 16779165886)) (node (node (lf 12953329823) (lf 12482723886) (lf 12953329823) (lf 12953329823)) (node (lf 12101532535098123517960) (lf 950367284655325222) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 66528037642313) (lf 1062950678941237304) (lf 66528037642313) (lf 66528037642313)) (lf 3440961)) (node (node (lf 130304007577741) (lf 138555109113976) (lf 130304007577741) (lf 130304007577741)) (node (lf 12322920488879339945998) (lf 96766150541320) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 62129856897103) (lf 130855037943876) (lf 62129856897103) (lf 62129856897103)) (lf 3162479)))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (node (lf 12886352044) (lf 1008893184392413214) (lf 12886352044) (lf 12886352044)) (node (lf 132506252353741) (lf 130851011411976) (lf 132506252353741) (lf 132506252353741)) (lf 202317723697256)) (node (node (lf 13624254603) (lf 123151745089571) (lf 13624254603) (lf 13624254603)) (node (lf 16711688377) (lf 1080963977670688822) (lf 16711688377) (lf 16711688377)) (node (lf 679963) (lf 855777398426681386) (lf 679963) (lf 679963)) (lf 136905775456441)) (node (node (lf 12282224791) (lf 1135030262339436640) (lf 12282224791) (lf 12282224791)) (node (lf 106115624272032) (lf 9298276008120105762874) (lf 106115624272032) (lf 106115624272032)) (node (lf 1990851) (lf 8560054953404329705510) (lf 1990851) (lf 1990851)) (lf 3457297)) (node (node (lf 30239724216359) (lf 105565599039546) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663051) (lf 116011630624828) (lf 1663051) (lf 1663051)) (node (lf 1117024664621449416) (lf 16376004724) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3375437))) (node (node (node (lf 2483134469) (lf 376867) (lf 2483134469) (lf 2483134469)) (node (lf 12416606357) (lf 7822284265248361283614) (lf 12416606357) (lf 12416606357)) (node (lf 102762089264516544363790356) (lf 13959790604) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1085497268139327664)) (node (node (lf 918828891447050372) (lf 102265520603182) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 102816351084699) (lf 1008908577555300398) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510321749) (lf 107762877497404) (lf 6510321749) (lf 6510321749)) (lf 16980599019)) (node (node (lf 12550627467) (lf 131951999451166) (lf 12550627467) (lf 12550627467)) (node (lf 97926681115941660810297348) (lf 9298276022413756923988) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241477) (lf 101166210285606) (lf 15638241477) (lf 15638241477)) (lf 3309861)) (node (node (lf 57728185999399) (lf 138551351017536) (lf 57728185999399) (lf 57728185999399)) (node (lf 12249052438445024641036) (lf 1728720) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 68726792478797) (lf 12348522552) (lf 68726792478797) (lf 68726792478797)) (lf 3359063))) (node (node (node (lf 1006706695) (lf 13423370312) (lf 1006706695) (lf 1006706695)) (node (lf 34638307680295) (lf 102258474074152) (lf 34638307680295) (lf 34638307680295)) (node (lf 974871) (lf 11812323342) (lf 974871) (lf 974871)) (lf 16980549875)) (node (node (lf 113260302033030) (lf 900822190994817082) (lf 113260302033030) (lf 113260302033030)) (node (lf 35738356244511) (lf 1135030259721961518) (lf 35738356244511) (lf 35738356244511)) (node (lf 794719) (lf 16375873652) (lf 794719) (lf 794719)) (lf 139105067245805)) (node (node (lf 10551960982613777399822) (lf 12215222326) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 98531217785703672605851654) (lf 9530138638) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257831) (lf 1044928579018129450) (lf 15638257831) (lf 15638257831)) (lf 3359031)) (node (node (lf 1053944578930204834) (lf 131955220676686) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 130305886822541) (lf 6125057697579801018376) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057627309) (lf 15570108476) (lf 132507057627309) (lf 132507057627309)) (lf 3195235))) (node (node (node (lf 4899020805) (lf 107212987285534) (lf 4899020805) (lf 4899020805)) (node (lf 135802505322663) (lf 954868679756480552) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120901717) (lf 127552879132686) (lf 8120901717) (lf 8120901717)) (lf 2040055)) (node (node (lf 151738241949700) (lf 1080973874818842696) (lf 151738241949700) (lf 151738241949700)) (node (lf 12819325087) (lf 9150593966940080570422) (lf 12819325087) (lf 12819325087)) (node (lf 876647) (lf 801730897652367396) (lf 876647) (lf 876647)) (lf 3252619)) (node (node (lf 123158188531870) (lf 13825065006) (lf 123158188531870) (lf 123158188531870)) (node (lf 128106595147913) (lf 14161362986) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807456308923179341512744) (lf 134152230699068) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3547567)) (node (node (lf 1062946280693907596) (lf 900806791724859422) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 114912858300559) (lf 1062946278210371592) (lf 114912858300559) (lf 114912858300559)) (node (lf 13503516619794991923246) (lf 16376266868) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3375473)))) (node (node (node (node (lf 1335431) (lf 3441021) (lf 1335431) (lf 1335431)) (node (lf 1466419) (lf 7379517371482252951582) (lf 1466419) (lf 1466419)) (node (lf 1080987069898670284) (lf 10738565132) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 132507192074449)) (node (node (lf 13624500363) (lf 131954482479144) (lf 13624500363) (lf 13624500363)) (node (lf 34638710399019) (lf 954865387127341114) (lf 34638710399019) (lf 34638710399019)) (node (lf 104576584825608356753915930) (lf 104465417109566) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1121531563521933528)) (node (node (lf 2080595987) (lf 1135043458626453624) (lf 2080595987) (lf 2080595987)) (node (lf 565315) (lf 8265096213702441074752) (lf 565315) (lf 565315)) (node (lf 7315726437) (lf 855780697364217894) (lf 7315726437) (lf 7315726437)) (lf 3293461)) (node (node (lf 88859811084653856798556166) (lf 116560715481146) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291179273090748661770) (lf 130856044576828) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040960235) (lf 11945869362) (lf 16040960235) (lf 16040960235)) (lf 3490125))) (node (node (node (lf 4630814725) (lf 12214255651) (lf 4630814725) (lf 4630814725)) (node (lf 16443138197) (lf 7822320294045380313118) (lf 16443138197) (lf 16443138197)) (node (lf 9003002018649834406084) (lf 134149814779916) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16846348531)) (node (node (lf 2080497671) (lf 138551552344110) (lf 2080497671) (lf 2080497671)) (node (lf 1126004372998078618) (lf 1116998268757737518) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8389369941) (lf 12751994942) (lf 8389369941) (lf 8389369941)) (lf 2056379)) (node (node (lf 14832378005) (lf 376872) (lf 14832378005) (lf 14832378005)) (node (lf 117111478853765) (lf 1062965519663857672) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676901) (lf 936853187238281254) (lf 15906676901) (lf 15906676901)) (lf 3227943)) (node (node (lf 57727112224777) (lf 123158724870216) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912724082885) (lf 1099008065611399276) (lf 114912724082885) (lf 114912724082885)) (node (lf 13429788193594314408036) (lf 107764488110136) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3391835))) (node (node (node (lf 9597689991) (lf 14228676692) (lf 9597689991) (lf 9597689991)) (node (lf 105015777091763) (lf 136347495284776) (lf 105015777091763) (lf 105015777091763)) (node (lf 2023641) (lf 7231952417295469838350) (lf 2023641) (lf 2023641)) (lf 16712114405)) (node (node (lf 149534520999944) (lf 1008913531397734458) (lf 149534520999944) (lf 149534520999944)) (node (lf 34638576148527) (lf 8855274924974350483510) (lf 34638576148527) (lf 34638576148527)) (node (lf 1585320401457348696) (lf 6789149506826970382372) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 139105000063196)) (node (node (lf 105014166282391) (lf 13691617356) (lf 105014166282391) (lf 105014166282391)) (node (lf 13893165191) (lf 10738098236) (lf 13893165191) (lf 13893165191)) (node (lf 16577781927) (lf 107763548586026) (lf 16577781927) (lf 16577781927)) (lf 3326265)) (node (node (lf 97318390292645) (lf 131955623329876) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707800064226900869260) (lf 90169080578056) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127393965) (lf 8560172060188781084734) (lf 139104127393965) (lf 139104127393965)) (lf 3211625))) (node (node (node (lf 109960357789828) (lf 954870333990141982) (lf 109960357789828) (lf 109960357789828)) (node (lf 9076626847213796245654) (lf 1135017065582231592) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101272277) (lf 792724803814735892) (lf 15101272277) (lf 15101272277)) (lf 16577880247)) (node (node (lf 14295408773) (lf 954875284275494988) (lf 14295408773) (lf 14295408773)) (node (lf 35738356260921) (lf 7822320309438543102010) (lf 35738356260921) (lf 35738356260921)) (node (lf 1892581) (lf 101166076067876) (lf 1892581) (lf 1892581)) (lf 3326211)) (node (node (lf 417827) (lf 16643981358) (lf 417827) (lf 417827)) (node (lf 128107668906181) (lf 1441875) (lf 128107668906181) (lf 128107668906181)) (node (lf 136905372803303) (lf 12752126014) (lf 136905372803303) (lf 136905372803303)) (lf 3260741)) (node (node (lf 25841409253391) (lf 1008893184392364062) (lf 25841409253391) (lf 25841409253391)) (node (lf 936862535504150670) (lf 936849886690082824) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 132507192058063) (lf 130857722298476) (lf 132507192058063) (lf 132507192058063)) (lf 3482023)))) (node (node (node (node (lf 1597579) (lf 10940039198) (lf 1597579) (lf 1597579)) (node (lf 11289920815357025861650) (lf 7379535385880762466334) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 942163) (lf 114361021595660) (lf 942163) (lf 942163)) (lf 132507057856689)) (node (node (lf 5167489029) (lf 107214598930486) (lf 5167489029) (lf 5167489029)) (node (lf 33539064422427) (lf 927853684967718988) (lf 33539064422427) (lf 33539064422427)) (node (lf 1810587) (lf 97867272781874) (lf 1810587) (lf 1810587)) (lf 1121531562716496056)) (node (node (lf 1302683) (lf 100066161770526) (lf 1302683) (lf 1302683)) (node (lf 1630403) (lf 9298167925027583557696) (lf 1630403) (lf 1630403)) (node (lf 7852630117) (lf 1062946280223637542) (lf 7852630117) (lf 7852630117)) (lf 3440927)) (node (node (lf 126456052375714) (lf 138550948364346) (lf 126456052375714) (lf 126456052375714)) (node (lf 15772278987) (lf 12751364158) (lf 15772278987) (lf 15772278987)) (node (lf 16846282987) (lf 129754318340146) (lf 16846282987) (lf 16846282987)) (lf 3457359))) (node (node (node (lf 13221568645) (lf 12483584058) (lf 13221568645) (lf 13221568645)) (node (lf 16443023509) (lf 8265060166213724373022) (lf 16443023509) (lf 16443023509)) (node (lf 729159) (lf 7010510423617259749390) (lf 729159) (lf 729159)) (lf 2007157)) (node (node (lf 5301985295) (lf 918841538581725238) (lf 5301985295) (lf 5301985295)) (node (lf 68723839311931) (lf 1008918473160097838) (lf 68723839311931) (lf 68723839311931)) (node (lf 16980386013) (lf 134154378543220) (lf 16980386013) (lf 16980386013)) (lf 68727732084797)) (node (node (lf 990879889287708812) (lf 13422362664) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 125908377182341) (lf 950357387305697292) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892455) (lf 127554489745446) (lf 1892455) (lf 1892455)) (lf 3195179)) (node (node (lf 32438747488267) (lf 113263388508236) (lf 32438747488267) (lf 32438747488267)) (node (lf 112713566560397) (lf 6124958618387998687240) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057873069) (lf 129754720993336) (lf 132507057873069) (lf 132507057873069)) (lf 3375457))) (node (node (node (lf 10134610055) (lf 16107462768) (lf 10134610055) (lf 10134610055)) (node (lf 135802505339063) (lf 1116992771199516712) (lf 135802505339063) (lf 135802505339063)) (node (lf 1728663) (lf 104463134605326) (lf 1728663) (lf 1728663)) (lf 16980549845)) (node (node (lf 1812111379) (lf 900827140743299136) (lf 1812111379) (lf 1812111379)) (node (lf 106115691405495) (lf 7822284278442500816950) (lf 106115691405495) (lf 106115691405495)) (node (lf 123709890896033) (lf 765702100633337892) (lf 123709890896033) (lf 123709890896033)) (lf 16846282943)) (node (node (lf 720663361889681550) (lf 16107536496) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 57729259970569) (lf 14161313828) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642343) (lf 1062947380406353970) (lf 66528037642343) (lf 66528037642343)) (lf 3277117)) (node (node (lf 130303739125925) (lf 136354475212896) (lf 130303739125925) (lf 130303739125925)) (node (lf 1695823) (lf 8560036922513145774088) (lf 1695823) (lf 1695823)) (node (lf 9298240007368015970476) (lf 130854635290686) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3195245))) (node (node (node (lf 13422895236) (lf 10939121704) (lf 13422895236) (lf 13422895236)) (node (lf 35737953558569) (lf 1008919572671741992) (lf 35737953558569) (lf 35737953558569)) (node (lf 16711950553) (lf 129752305074196) (lf 16711950553) (lf 16711950553)) (lf 2039929)) (node (node (lf 2080563219) (lf 1135019269370642508) (lf 2080563219) (lf 2080563219)) (node (lf 175926223028280) (lf 8855355991966666555450) (lf 175926223028280) (lf 175926223028280)) (node (lf 1876131) (lf 127554355527716) (lf 1876131) (lf 1876131)) (lf 3293449)) (node (node (lf 1466531) (lf 109963377180726) (lf 1466531) (lf 1466531)) (node (lf 119311039013001) (lf 950367285460631602) (lf 119311039013001) (lf 119311039013001)) (node (lf 132506789388489) (lf 127557308907624) (lf 132506789388489) (lf 132506789388489)) (lf 3211591)) (node (node (lf 61026049810447) (lf 94568603566110) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912858317001) (lf 8560145008904202862600) (lf 114912858317001) (lf 114912858317001)) (lf 1080995317913796814) (lf 3375481))))))
set_option maxRecDepth 524288 in
private def p29392 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43c1788e009eef053476cced905fd3dd61f880cc9ee7180c3624f718ae62002772c4cf08e612cc7724e69884239a279bc4c11e6e11642734f6f883a0c942164f6d9eda09423a7c81d0e9d3db6746874e9ed704947af47af903a1ebc2284f698cea19e42894f6782ce3cdc1748f6588ca1b927b1cf0b05fd399e2108e669ec3104423e84e28edb1dbc3b64f5f899a05023cfc7f70f3d3d7635586e49eb7197c26286d49eb30e641fa4e599cb20ae2703c2ef1c0d3d5e23a85670d110b9608f82e49eab10942564f538a9e16227a8c44b06c93d3e339869a9e9b12f420784e289af11c426b4f4b88ca3d261708e069e3b131421d47c78ec61dac40e87c90e361f1c78e814c8e4b1dbc3924f4789561b523a8c8050ea13d162d98df88cdb19c433685129e8713047984f4181e6009279fc4cd0d621b5276dcedb02993cf61cc8f3b8bf20fd279cc1671e6f0ba47004f0d9e1a1c6a784c6b50d66144a73ec4251cf91c8e3918f0905f93cd635b82ef0dd53cce21084c308753cc6210843a9e5f0ccc21b4f2d8966133c3df84da9e571dac770814e9e53108421b4f278f921f1a792c4cd0da13c8e145869a80ff047c0b2407d80fa002c03f4ee38afa3b8a748c5490a563a42790c5e30c193c7e24b83e50f6e20543cd4f1d8886136278dc64b0cae144a78cc22105653c5e35482bf0d913c5626686d69e27088415b4f118dc63c3e2f885f50a253c3640e87be85cb0b9408781609e171f1c784c7c90ed53c1e24085830d3d3c1623f8efc9e0713242e586d69e0301d41c44eff85d6043c7034efd82da3bca77dc35107153be640a88129def134c167811b02993bd63e08e029de7130427347a786ce1e0e3d388150f051ea640287a89de3107423584311ddf15d47014eed8d6e19bc17186e49dd71e9c40a871c9dd311fc76f4ee78a921b8a772c6c909b2389e71388129dc719bc2bb85130d6a17c43714ee18f921c8a76fc4bf09cd3b763e387c910113b6e17d8ed98e3620743b14ed78cde196423d869a830b00dc0c24ed588f2131c21c4ed389860ccc21c4ed1874238722acc08d1cad155e2ac855708cd3b3e35b8ecd8cf61b920d1c17b0ab2068a765c50d0a02016c0d04ec98e961c9a763c52b0b0d3b1629585dc83a7167404681e103a5025604a84ac9d13002c057472b9d121caa761c48108cd3b062ce81ce9d7f19bc34e4ebd8b2a07fc04381c49d77153c72d4eb980be119a3c3c45508ae1e1a3afc7eb0ebd3ade35586d49d6b021c0fb81c49d6705fc132819e9d6302440e84eaf899a1b52756c73d0e4d1de63de877887a31ccc393418782e2061a1e0c3c107a212b2755c3bf09593aa62a285709d4f164c2dd4ea58606085274cc6031d313a8e1a980249d430c5c215832e9d3f05fc2808509034a00541154e9d82fe004c00d81a50a0608aa74dc1710a4e060a74cc5910b6d3a5e39587fd0eba0b0274ac6010bb13a4e23c84669d2318442c44e8f805e38ce0b8851d030d068e03381a28d43012471946998d32115c35047d98ffa1f62096c12f025a0092746c81d0ffd3a2e3a086ef1ca51bb637680089d131ff43ae4e8782ba031a742c5a509590d2618e83cf06913a0e18b852508560cc21e6c3cd077a12b23a5c80d0e953a0625383d88da71b4c24e86da9cff0c741a44e7d8d6618f272ac5490b111f960ce819f002614040ea46f98df21f92399c80d0e651cde04283ab1caa071a377c6ef0e6d39ee2ec873f8b32166c25647358a2600940cd8513004a19f4088827887bb1cd4407873e831705e473d818b09ee13e41ee4e7b801600340d0850103a139e62ce81d08433038410c4e77824a0ada73ac73d0eb539ce0bc818a9ce30c74025853d06891c5e18e804b0a7a0d1a37ac6f50e2d1cf6406873c87bb068400981d087af0f7424d83d69cdf38ac0a24e6d8b7639ae05087e30e0b1ef43824e6988f2399e263843a9ccb1c0c3bac7fd0ee9398e04280a09cc305e4025853d0315397e3f08e5d8ffa1caa72dc06103411f4637787d109e939660488e578b46074272ac5b90e7a20343ee45e1897611dc27245df8bbe13e42f04e5382ea014c0fb81969ca31c24067c81d0e3503360668013019d393e142828112713936141897c9c9701442a281969c93048c723c0970959391631a852d0cc5390e048859d03a9390617f8e3f900620143b3478789c21b8c25383f48b1f1fdc3c3458d8b1e13dc2c64e3d88fe139a71dc40107320fda71cc11f02bd0dde1bb836b08cd38de2d185fe9c6b16940e8438d8d761ae428941299c1a05940948024870f0e3422a83869c670c7421a8539069138c605d8e2c8b3f16842cf84ac9c5f0e7c256859f07f938b648e80bf125138ae0908123004915d63e08573902a1e9a275c57509d615ca714c1290131389e40a87c09c4b0e441d74e2387420ff23d0c4670dba12b237dc6fb0f41388623e84051c3a126c2714e1f86a20e641ff83f687f70d441fd4e1d86a210141fb4e1b8d6e1b9a70cc40b1c2f12f42714e158d621b62709cbd917ca06bc5f64e118b46075215ac1cd03a204942d285a709590ace15a84ab0565383e2c985b69c1b042409381649c1714b42c245d18ba2144a704c5c10ba6144a703c12b02c138161698dfc9c07133c23584af09b1380608f81609bff12c426d4dfd820a0532045c08b011e12b26fdc1710309) (ReplayFast.packedGroup 6 0x163c1b2480588ee201281ac51320670e7c2f983f4a0630adc15986bb1d611ee63dc87d6a05f0ac4256502d807601da815c52d1c161e0e281866282171e0c21640e9821603a280cc0a5203140a60488e56a04f1c7c3ce87e6a04b16ac30543f38b3e0fcc1d15023821e0bc433d8278a04311e47bf501f8bc61baa80ec325201d406e337869ea0330e741ea5017869a0f9280ac03f0685200e0888802a02711fc2715011819e1efc26c500f895e19142bace030aea10b2806c7950f55402e21785730f82136237dc6fb0ff140260848024a00f16cc305500585b20532111c55d0d3903a611180e8a00714e41a24f719ee210b2800c5e907d13ffe1c883e49ffb124c1f24ffb8a3a37ea7f5c4af0c8a13642ba84309fbf04240744fb9887a39c4123429d853a1df2778c6ab0dcd3b0637987b29d6b14bc1a2444b88961a0a726c7911c9a3ad4191863f0879112e22583609d6b159c3454e99819e1efc26e4e4d8f0a1e442b3836108961a22725c6ab0dc537fe7ef86e2903b0e441f1481580920d12407c52f0681203601d803f0871017602e8466900b12ec2714803821600923fbc3ad07c61fae7d6878e8fcf13447f54437884210da39bc5210e6d1f962678dfe8f8f133c3e342b582fa0ad23efc46d1f711f6e2578ef08f5b101c3d641858a5206123e9c17d0fc91f3e28b8e988f9b05f476047c982e63ad23dec2851c9908660bb82188f7706c4725414f89a6053a0c9c1730325137626784dc843b05dc10e421b82ee086a10fc177043d065e0b98196832b05cc0ca41c582ea07120e3c175038d070e0ba81c2865b0c5c196432f862e0cba198c3170661060e0b8818287cb13441f24431883a10c2216c41d0859136e26784da82a7134c0a9414b89a6052a0a8c4d302a10fae26883ea87d313441f443e389a20f8a1f3c4d107cd06060b881808f131f243c447b1901e1ec23b9c80f0ee51ca640787288f73203c3ef47958fee1e52387c7f70e1d1cee3fb873a8eff20143bf4791900a200a3c0c8150f011e2e40a87908efb20743c54759903a1d623a3c81d0e8d1d863b0877c8f6f1d843ed477b8ec21dea38cc7bd0e311bfe3de86fe820f1fac08347158fd61c5227ac80d09e90d3e406834e8ddb203437647b5901a1f9a27ac7cd09e91ece3e984f48f631f3c27a44978f76125a3c6c7b9092d1e2e3da84968f031edc24b44518f6611423bfc7b108a10e5e3c583968efb1e341cb434f8efa0d3a38cc781069d1bde3bf834e820f1c6408340098dee0022378c6f100113fe62a2819982e6066226bc4cf09ad3fde082814d89a60532797c47909863cba702c4d31c093b562108ed49d0700d47414ebd82ea3af2758c17d1d61396e0bd8e5a8ab305f42ac4e4382fa390a71ac17d1c6938460be8e1086830c741a04347863a0d1a31ec4250c7903a621380e8834b05ec0d241cd82fa07320d0c17b0341067e0bd819e833b05ec0ce443d884210f221cc42108710e8e19083a286870c741a14345863a0d121acc31f06b107560be81d4839f05f40e741d182fa0742115c17f04553f4e23e8fd29f270bac7c942e582ce0b927fac6ab1f353fce1738f849cfb19d473e41d382fa074a75dc17b1d75062e0eb818a9c3311f470c4ff189823d827f7c6b50d6617d47718f1b0d313fb608f82f1021e059221dc47b098e108407c843a9fd7052c24983e48877196421d4fe987320f627f3c5830d2d3f9626686551d6d3f8e01c80749fc314b433185030b0d3b9e33c8ee69fbf196c3268f0e9fbb1aac7d44fdb8db63f5c36b4fd98c9e3c3a7bfc4c7084203e47bf4fd78b7a3da236dc5c50cba1b6a7eac35108cd0dbe1b784669fa712f420584e48f2f1f243cb4fd18ede206a7e7c5310b113f360c78d349f971a6c34f864b1dc5136626784d89f930a0c33586869f8f12f420083d28feb1d9c3b488050fee200c3fa86890c1a3f1633285e30dc53ede2218fb69d1b15b434447999d1a1e62356c6af0d5a144a7e1c49f1f8312ac36c4785900a1e123fec4bf1ec11d363fe874c9f7f3b743444f238ce61954791470d80e21c327dec67b05e53eee141866b0d113ee62b68071064a0d9a7d4c2f11d9910be20e842e886f10dc79783350bb91c6e7d4871a9eef134c7bb4fb789a60bfc3b18767103a201438d8803029a113c3444fb58b2e3da2386cfa501b61e14402870c9f670c946f147099f5a1c2278ec47b1e393ec6337869a9f5f1c7c3a882548de700243de86f29caf05f472b4f3b83722f5a6fec4d305ba37f23d6c3511e751dbe3e487ac8e231dbc3884fad903a1e627d5c03b00e93ea640e87ee9cf305f473c4f1d88423c727d3c44308820952797c4211e5d3b4e2108ed29f4b15b423a8071069a0d927d1c76d06013e863fb87f49f3f1164232869a9f3b06a45f24f9b8cde1b9272cc67b1cb23cd278ec6531e393e665f48d170352339a709cd1d0372384a76dc18f04a90fee20383fa8e931fdc3a4481389a63b6a139c27310253cae26980bb1e560bf27cbcef90ec9396635b82ed025639647c94f959ee21a1a7a0c0fb1e813e4e0878f91825605927c7c46308c209d27c6c4c50db13e2e1cc84ac9f13091c12c824484e72054400427184e211941394f878ace3d467a886829f0b19ec7ae4f83893a127c15b4f81883a19142184f7f8cbe10ea7bec2bf05f53dee1768ece9ef3)) (q (ReplayFast.packedGroup 6 0x1bdc4bc513182ce44ba7efd0b90659049e0938fdea25f1334895512d82123802895c11f028117462cb85d0a2531324893c5d70dad44962eb83daa2471adc7a586e4a2430fc420b511f87220f9a88ec5cd0dad40260869008a23711bc23a89b4a0b7127c24e82e920b60ba43724ee18c8a3b82877c4bd21dd40de268834d206d44662d986a90d95445e19286451bd13e561928cb89dc33e5421647539dc21d4a869d0d302a544560928140a22719ac87851118d6a1baa887ce5d0e0544360f58e4303e5442e0728112a20b11cc8825109809239fa883c1051261441623789d4a20712d4218454b8a9a152c2335101895e10c286bc52d21ad43fe1ff83d4885f0c9421750fd8d0e43ee76e84d8a0d319148344e35856e38d415950f9801a0742857c325215d43de20484e8a1eb078473c50f38396144a878c46f0c8a12dc83450ef881e13a2876c47d09cd43ae09290c8a1d30cdc07b8ed4a1cf43341c150e5819a0b7405d8c5ea1c7191434350e18902160c1c14fef8cde1b947f786e8a1bf003403b50dd92ae38644aa40098ef600223aac7730ea9436e0488024a1b31f441cb50d78a561b4a27ac4f50ee1435614a82c2831b254c0b6818ca1a741041f450d1811a0742867c05b1fc53f667ec86e29e233f5c78850cd807e39fa862d005099a1aac36b8533024a0b8c70d82b91eba165c0be845d1ed2430e19084ac831b254c0b3818d21860b9c33d895f12363dec37489510bf225644a680cd017a0b6c62f50c382ce256c4ae891b203b253c0828e03203a1efa85ec07101b53c1e7868e0295270a3c783418d92a605b44ae818d12a63fcc549895b129e12bc0b384d912361efc082901d819e1bdc4a6482ba02241ba0c6c18d12b91d5e146882a831b06343ab848308b2115c4a9816712b6246c70187bf0f8a033c7d0901d129e0a34416882905ce1b9437482790d6a178c2aa8f1b0d321574306501da0de3bb44a84ecf819e41ba415c6731f620b9c34f86e50dd2195c404c5491e111d8623281648eaf133c0c68a9312a6059c404882b12aa256c4b1891b203a159c20e84af1c0619143df87c10f86033c7d68ef90f221e1434586831ea2113c33587e7129e3b3c4a8811b0d520a1c0a586c50efa1d5c05985ad0ec13b3e1738ece9013254c0b3895b1236258470187bf019e20b4414866f1dda2544837894f05ce0a343d8c6e50dd23ec434f86b50d66152429685128def0b7405d8150831b254c3d8818d12ba059c22b895b1236380c3df80cf0dee3fcc4a746f79eba0b241718ff702362542104c5a7012e07420c6c95d12a62a4c40487b112a6059c240845908ae0d6c4ad89631236258470187bf019e1d1c37b82e704f206344a680bb0412254408d882785b6053a37bc82b104e1bdc4a74209824a1adc15c86eb037a178c10447b18f62254c4ae8ff3105220b44ad894f1f6a380c0b382e30f7e246c4a68951019e046c6fe4fb5a00a1aac26686d70a663d747da86e6a00b1aac7574f4f8a66165c28947b192b6258c25b841d12a62a4c404835b105625740b384cf1c06246c3e087cb0ae61c443d8894f1e9e43142168431006a03ac77c82e70cf61b9424e86a3095605143628781013616cc2d885ad01b20cb405980bd0eea0e5a7a7c63f0c8a3d3c4b047b19c061efc06787c11056209c4a981050dee2584337869b1dda18fc4a890c520091bde0828e030f861e443df80cf0f82133c20e8645201e19ac86290c30d061ebc0a680bd016e146c2af82d90dee42f435286a70f61431e00690c6a1970884864c6b7056d431e26580a51cdd41ae05e906b07cd431624a811b2179430e0a882d90296125485e50c1817a052a85fc4cb095942f677c8573096e10b421886c90d8a00d416085b30b621d743ba832c9527256c235895c9013256c85e8a9310123c9c701895c952709f414489350ad21a2c7dd8645152542f61478960a177061c85cc77b0e6142de6be842b18f542d62fe85fb0a2542ae37186e50bc60b2485583e8a167205c36250b1817a405a857c4b51c4a403421650ad8d521df2855c7a30e4a053a838d071029542a6067814ea14f02ec62750a5873a0f6a851c7251015428679384d8a13f1adc375509da0ca051279ec4031e79426e1a883f4a13312441d950978f221e1422550959036424e79384daa12317e43714fd78b8a3f5a847c0450685423625483d8a1170d3440e5089895e11ac192900aa10f0d1c29a83d8a10b01840d24f5f9f823d7a841c56d1f75420671581408fcf0d343f3507f85da1baa7a8c0710ada3d427e5c66f1f9541f6355907b8cde1b8a83cc14b1e4302c479083fca0ef14f473f50758482391412350738f3e1f12838c44d07c941be16c811b1fed41b61f483e7089a41ae249814a8f4f0c9425a87a7085d41a67ca8430a0cf1bcc2af87b2a0cb01141a25063885a41867e886c4a0bf0224057505d8982050a82dc46502c1416616486e8a0af1044260847d09c941561d984910d89414e31f842ca0a3129c1ed504f8b56189a826c03f00ed412e33d82f10dd540fe09286b1207d412602b80768fcf02f43f3504785de411635b86e4a0871b9437182c90bc605441f390418f3e1c8281fc6d70daa12b4299859b0bb940f622786868b97172c78186db094e0f641e98045068d089633b82250c7940ee04580aea07311dc7bf503788a2) (ReplayFast.packedGroup 6 0x16c2aa81a083f707ec04381c4833301440cc4d0b8a8215ba684c053040a33ee2a3819699e318045ea4cef8b86144a673c0911c21339611c81448e731edc39c4cdf8aaa396a0c0c02f0301337616d811b17b533661218435048133560158dfa99a316740ed8eb0982b397c2dc4bf98a82147489e8bf3805e37ea5efc3751ce12f6e05e8e99029d2f662f483e697ab165c2ec43f588360fd25e8c47b098a194c79445f78bee0d541fa4ad7818638a254ec52b0a661a5a54dc47109b92a6626580ad028929d623a8567212d22060e781d5011a07ca308c5690ace29d2001c6ab00063c52279c909121a230c44a88b30ad20a0c0c78d2c858f08ac122400380061aac1638fb51eba19e423084571fea220446484f30dce3d9c30844f38d561b9c30a85cd09e5184618e80110642142c00f80190c2201d42ff80c70712106c1fb48c98d563d6a457c8af19ea33640d68bd4915f22bc0d381b317bd22be5fc81a91a59000e1638fb50a16007c2eb81d10bae000a386c8251042214c42780bd0e192216239888509b9228e7d087c480070b1c7da8f5d004619d47f98003218a08aa442d1570f89000e1638fb500060acc4518d471b2e0a5c6cc488182da3b7a163c17d02f23d7433c86ab0dce3fd4163861122f61b5c30c84c503da13ca43fc35b0b090b1e001817d02fe0acc0bc817b10fe232466e8cef19e233540fa82c7115d21fe0be817f05663fcc440888510fe05fc0018d9890ff0b5c43f48c9801e05ec0bf801700ea232254bc5350a721b4a54aca95036e06ac5ec4a95a2e22f42546c5f9082618ba464c8c9036e06ac5ed48c99a4a06a45f948b9848e1746073822a858f33c414b8cdc858706ac0c141e183ea070a001c6ab0dce1d6c2cb81e10006085c7ae86791fe60b1c2e8819f0585174610b86ab0dce000c3ad85971eb613cc16382b30c2a3d7433c86750cca3fd42e88a9d152a2a5c54d85dd096a197429b86d5048612fc13e8a9922de24d2450c47321f90b0e6988d0b052a34220f0c6ab1e2a3d7433c86ab0dce3fd43088f5d00061aac373859703c2093c10b8ff51fe60b1c15982c31a9e2a32161c24f23060b0c52d488383563392161c8b911762b647eb856915ad07860f082c30eb518463088ec685871aac37385971eb6000c10b86bd05ea13cc163888321ae14dc29a82c31aa5220e7ae86ab0dce165c10b82b3000619e433a8ff50c2a17742e88ec71a9d174645088a30ba11d6e3558f1489e70bd40c6831083c31aac78a86ab0dce078430a8003042113b6486856711d90b1e8a99176843f005c00c8f6883c33d7400182f50d560c440f086e70b2e087c29b916b1ce5087e163893483c31b5c262818c800b14dc73940039eba19e433a866508c2115c35586e71fea3fcc26686d70daa165c2e985d70b9a197c8b58e7f230e3b1c001817d03b63824188830d04fa00140f0824f1aea087c163c1ab19cd087e00c88971132159c780888883c3230445f84b5119205b446140059fe63d7433a86790d56133436b821f1fea173476386d5230e174c2eb865f0dce165c8b58e7f0d7a0bd40028d391a7a34cc66c80370a52462c86a40058d56133436a86d70006076c186823d1eba19e433a81e11fe6087c8c386bd05ea336c002872d0ebe0b1c69a40058a3a061c019802f1829000e7f98f5d0cea19e435584cd0dae087c7fa85cd1d8e1b548c385d30bae197c373859722d639fc35e82f5000600146878d0b1a1233448c68d0c800b085c15986d7000a355412784ed052a337c0d5888111063822002c2170566354c6a784f28007085c1598ff31eba19d433c86ab099a1b5c10f8ff50b9a3b1c36a91870ba6175c32f86e70b2e45ac73f86bd05ea00148c7800305870b0c67d40038d7a1d6c14c800322ea13b23add18f1b9100163ad80049a630a641518d308eb734d466d80038a3a000a002cd3d1a66001466c42c39b8e375c002c52900070a6416180050eba1d6c72e873d030e000c0e3518f854613ce12784ed917222ec704421f82f6069400c8e08800b13cc276829905861d7472e874d030e001410f518d852a0b0c28e803723171d748c4ce5d030d461e0f2823b0619461614c8d549193220c463916f1191460e15182951aa1353e8c182a3052a353a8c1cdc70532354a8c0c7110f9545fe141916ea2fb1004271517ba1ae161a8bcc17902fa33828bbc5a3039d45d667e824f19b545ce1278d2ea2e306c4669516f88e615a48b6cfbf09b145ae00780111ed142162aa9084a2d312ec23b84e6a06304ac818514582ce45128b3c47309b137fe6ff86d6a2cb0f9c24284d8a2c71b9c37486791e11458625884d8a2bf03140618024a2bb141428585fea2b713e42ff5159898e3ca2129c17302ee094a8abcfa10c1545562639114a2a70acc15b812f03a1454625984d889171c843cf871f09a602f41a6877f09160f928a7c125028540c68188162a29b127424f82b8a297155c0d24e0d9c1a452c0b2812909520d5c1fb514b88c604341fb83a100493b4e23c8ed2a2930ba418851478082011421c5145823e050a6ffc6ab1fae37fa8a1c3e50f3e11420a3cf690dd104f609e849f028d450635486c8a27f0224065513d8ade324e3db87309913324c64a8299191144ee38e906ea27304ac0b1513788b2118c1c44ff79e0e3fda89ac51d1bf60f440cb5133820a))) (q (q (ReplayFast.packedGroup 6 0x44c64c2913123ef20e441d898d1e23133480286ab0db6193c78886d6a26344c489bc97b240a247a898c4b108e613643e187910c8a1a1c13e818d225f0834463c2e3061923168fb89ab118a2774463912f151d231e8978167023e231c0a0512fa25e03ac84489b8a25f11cc2588167225e26e42ba864513c923164ee9131151e44c4462863f1cd2275a898c8c50c8a18fc80289e49e2b047c8988e00918b23144638f14a263058c044917e9e2b059c08f8141151f03e44eb48c7898e275a462c4730962231489880eb086215cc3e09160918b279423984b105ca059c26c83970f820c8c2b98f8101d63ce40868109096211cc26c87c30f2204f423988c50cd61a0c42f88630aba44dc4af80391e29231646288c7151e478c78a5213817a42aa8fbd1f71355484622b9044a41f14d488452079df215cc25c846f0c8a10b490391d48aeb0c942ba51f7925e47dc4ee43f987f20ff41a8841aa41b14cc905cbd522221762900c6b71c8e0ae28fbd20123ee11cc25c84d90f8215cc90580eb01f23e044eb520b874a12e423984d90f861e143c887bf019e0a24269867b1ef6266c08d86a9240a275c21084c71e6218fc4a38f51137211e490580fd08923f543be8391139d482e08d814d05b625d2902c4b908e6136420e83970c8a4822798d2051e6148263e08ef90f7e134c25c811b0d521df4903c3a70d89480690091f6a40b11e47dc5203a16a427a900c4b908e613643df80cf23ff262437b8974a3ef47dc4f251fd9ce210f28fdc179048147e608d91f4a3ef24bc7f989dd09622774239898909b243143df8ecf133510de36c8479086d47d605d814ea3e7133407c865f1f7142068f19080a3c33e843b4508f818247c23a3d08f23c20d0a37ec11b057e3caa2f2c63f0c8a47044c2420781760b548f282ff0886113c08281030ec61d9c3b480cf0e8e1e44387814f0d123d5c06c80db023215a42af809f00e61bf4399873d0332082c10385e5038d47c62f491ed0df6182a8f7c5e923da1bec80351ed8bd2447a8f5c4b9057e468c8f4cf9705f9479e005800d018d407e2d984b90fe6205c803901f0d893bee23e84051df5479605d82d51db205427dbc11b059e3edc6d551a9872202f40a59099a0820f926d5c11b059e3dda243c487213136562608477235109ce13986c49a9736ac6a582991b29478e05491e181ea04f28efc1230146050a7b8c31f0846119a6f1c46f1ee135be192856d1bc535ae0bf817b04ed31e66b58d6f085631e28eec38b070a14bc73f51db80ae00e403c51d99ab2367414c8dcca3af04840bf822b0a1e38aa8eac41d096a1e02085c47509720c94322810b06c11a1634284410d153dc67b8868aa15b046c856506188de41828e9c247048218d4115519d9df21e2c3228feb01d646728e8c4c7024a473e07c8140a39b18fc75751cb872216cc2b38792a3933dec4c651c789720c9477051c58c7e47023c9c4750972191419290970f260eb280fc6a3203d470626091c09fa312e432283251e2e3f4421651c388aa13928e0c47701f23cc2217c4b5085d45fe08680e5004945f62b48567127d34c60bd8d30a2e319ac8bf511989724462049c49b01251e9e23687a69e570b5479551238b3a45c2161c51d0585432e1779122a01f44144ec46f7820a1bda1cbc46b201d0d3e17690ca86370c6c1cb431986320d3a38cc3190e311ec629c87b095af12f48be43a187422b5a8dfc4cd229d46f604881cca033132c80c51bb88fe3ec20c2c171030945ae0ed87cca01711ac257900a9e6f11dc8b5416b82d63cda809c4bf202546e6391814ea36f135c3e291b59f42183a8d9c6790cea3c2478786e69d27108474951b1819e134c3548ef7023611243be51af8842131c1f9c4ad0127024c1f947f787221fda3f5c7eb075946b612382410c6a198a675c3b519d6380a8d5c31d098e46a607c8438a34f0e4480b51a58cde119a8d1c2bf2231309e6d58c270756369a8d0c6550da5467e2668142a33b12e436284910766466e04d813c915711ec8ac48a7914e16cc4555199824a0b8c8645197899602b41ed51958b6619146fc4fc7863a0c847e3519388ee12ec794511789fa143c331831d122623ec4778915222e240a830c64520c13d7e26680f90cbe3d7a8c8c0c707f9463e25586d6a31b219c2b3884ea30f12c445044ed89da2422155c2ab0959460e2668321084645de09286b10959347635583210846133408f84ac99d71e543e24a95952a2fb467581a91a39438618e831f21c145d626384389e0f3c1c0a6517183b617728b7cbd50bb216643715061896e4184218516b897610e23d8c435068d1b3623f866f0f611b1e36384870d992a2e05e80bb15153fae2398fea8ba317441214349808a14d41a4515784660ada8a9c17f02fa0aea87ac08d21e944f631e85128b5316a428947bb82e61eea002c043000943f627c8e72a1af14c486ac0431ce5070e2ca81c29f6b153c0cf4f5b8a9e096c0cf475d807a39ca3a6c6ff0e5d086e3ae874d04353c5605180249d5b3ab40c34f018b260712758c05b00e9375e14c81c71cea0b126e3c555033d35d6030819c8b7316442dc4d53848207740a24d318a9e34c26a7c05b034134f602d819c9a73016c14ec54f03410a6e14d829c9a67026c0a14d31834200642894d2d833609da692c05119f5343e27c81d49a1b) (ReplayFast.packedGroup 6 0x47de32289d4a09f1af433f861119953e0e0ec8f829fb714e40228e7e8c2332f482743f587ea09a60b6916884cf09a4133846687eb131c2f282f502920e941b385b307ea47dc30891150612362a308c2f502920d9c2d983a50bca0fd48fb8dd10cfe332c1828ddd1b3e39a4308858d1be1367e1188fdb1b3d47de35e84c71daa17642cc859d0b36177c21084ad215a47dc184813303d547de09e906b193542b6263823b23f90fd617a814906ce16cc26384210bca0e94798863f0cc20fd485691f7024a362c183921b0d6e43ac822859f095a05fc1908f68a3ef16cc25c90e522ab26646ee82db12e544ee33d86e8a1cb0b9c4cc86a90d8a2044067906f130d42b635e8bd50bb2166485683070dcd42b61868d6905ce3ee2835c1e70bbd3f6e14a89989f733ee44c34ed58a6614d421e4cbd89f614242ec43f585ea05241b385b3098e179425c86bd074a455409e8141013612a4798863f0cc2194465e91e310b621644cc8e2b0d521b1440d879707660ed41c88323139a3b5485a835707e932f62638141024604f42ef80af21d2106c65e47518bc6401a2f2c2f50292180412a816d0982415c87b911509d245a4273911b08aa115c22c81410956048c3a8827d051201f42f2866b1fb608343718e110c26371c06681ed00d205e4840884f238e215a7edc2f50292180412a816d20ae45a426084e909ce115c09e81410956048c3a8827d0bca19ac03e8fdb05120e9405780430dca1b8c18186171b8e2a527edd11b1286471c49f45e585ea0524300825502da415c26084e922d2139c22b813d028212ac3a882890136446c87b85e5130a25fc857898290572a5449a47518626186c37143eb89a642b212ac8c504aa0d9c49683eb1266133423984b109b21efc7d68fda87d703ac7f580f912550d9e12a88c506ce0fac3a8882b218a0b8c90d85f921ca25e2415c36723f20faa3a8c75101f20b8c90d906b0bf2191487289708ea303ac23980f91fd612c441543eb86ce095446283eb13c213343a886b10dae17344ae4751820a03ac4cc82d90236133442c885b1bfe401490a910513aa18fc4e68973220603043d280cf02a50fae3a884d31332046c35480f913aa481c89d436784aa23141b383eb23ee03ac7f580f913090fae46283eb04a909ce13986869f07023405743eb85120faa5cfc1c905710fae07c8f8286cf134c46289871ef60b9c33d8ff313321ba437289e1023625cc2f185f90d4612e416d89cd173e0e4406087810e3a1e6c0a9844d07d509561b382551259231e3228c7484ab231c1b388c504aa1d4617187512435487626391fd9cd247f290cc0cf0ded413e29986628ea317e4872897284ab095442d88591e22278212ac10509a619ac1d284b910b621644cc82d902361aa44ae820d12e602ec0a9871d0e3e3be490387910ea2275426382551e6218fc33086510d8a3c3c2d586270aba1a147dcc2831289095613e8255031e25126ffc4cd1bfe4012746c6ab0dad2b0e26384ac918f0d9c4c388c505121c34106895c86cf0d9c4628ac3209e11cc25884d90f7e3eb490c866b124a1f0c3c88e8d074a231c31f86451256131c7dc4e8d84fa3a321d7c78b075d44c6263843ca09f11cc258904f2261482637b8966a09f0414335847324120b8c70d921720d619142fc84570c7e399c4da89711396122c37b4ac386ce23145618473096213643df8fad209e486649984cd1fb7207c41092191fb5413e335921d118f246c10687c30f221a1c13e87bf1f5a4864463904f0d52248290ec63f0c8a39a4495504f8f861e443e08ef90d061b142ae904ea4370b8c70d52198bc617e448e89291c62447a561cac323f2482623984b120d618fc79f84d90f7e033c899482b9056265a561cac323f311cc258913189b21efc06790978dee41bc4b34ac3820a11cc258906b0c7e191473484d90f7e033c7d682e30dee2b0a835c47322c21efc3e180cf0f223f2437b89369587386c2f185f920d62b0a746ce8d123137fe3558dfe86cf23141b3891f0512246c82cc20d0e1b0b9c1864367918a44c482c836705ce0e9426382891f72198484b820d0cf61b9437485f50bf21c344148f08a12f0a241864a8d8b7e144a1b3d1f908e612c426c87c30f0a131c1d291f712f620e441d897f129e08345469097087a0c8c49c856d00e20d9a84bc6a908e612c426c87c30f221f0477c863f0ca21b1478785ab0c4e157484b8683088e4822546c6610b9210f42978a8d0c4d47e62638421074a049417186b71c36480425685f10bf20e8a82cd13108f239a476a91ab0cc219448fc905881d3048407451f985120b9c90d5059a2623b5473486510cc211e48d584c7084212c423984d90f861e443df80cf0c7e48648fc827d0d0e1994227897b1072046c7879059029947e690d82c912ca47e44bd521b861a0834730824102fe3c3c8d986e8a433049417190eb04620b8c35b88c72402386c15c820d1cad44de24e82e30dce0c448a6820d0ab144c689882891f0744dc6a9c2e7061d0b7e14482df1aa60a2416f92189aa704941108f831aa60aca90cc12504423e0c1598241028a0234902c043015d44de14482e7061a08340c65131a40a44c44c28473096213643e1879123ee1914343827d061e0b8c89b5131a26248164c2866523ee247c902897b242f0b8c82252158bf23f6e3558fdb0dc5)) (q (ReplayFast.packedGroup 6 0x25cc91a8285128948d612a89a91332046c91a82ff0ec6033c8fa50678ac6419a925c4cd0dae3f5c36d524981f24912919c49d246546b612385332359491e33c86ea9fb312a40a246db8d56133436d8fd91d5d49163308e66a4870b541698aa68cb7196c2e986d8a483159c306511d8d56447291fc0c123d948f60608153208247b2326c6d70daa1934704523b9c22428c91cc123095948de3cf87aa8efb0e447d6877d088a207291ac9a9059e2662919c4ab02890d560d283550aaa0ff2918c4fd0a0a161a1fac4f707e9473627e85050b09316e27f85070b0d1f7e0f190d68c0b134c08d86a9240d0ed60ed85de8753015c0634255874a19fc12a83b5075205b426087df0c02473476f845708d211f47b68ff3200a1aac31f86d70dc616ac2f1917d0b1a18143f987910d0a1a0c62d866b1f6625fa917c0711285473612a83b507521f7c30084c102da0e9433f89db21da26f43a3858d1f6541de02590769f67159c7d94d6f80e2302a3efc4c102da0e9433f87df1dbe115c23e8f6d239a275c6b789b8a39b13a435586d722f7184c371516b864a265a3efc4c102da27944ed905721ee26f44e98391017a0d341f2879d0f0a1f7c4a54d6f928e16346b7478d8efe1e327b6ca9706810ea612a82f502920d9c1d489e100060c0c4a285690c0219fc3558d891dce45ea1d4c3b5075248bc2669105218a3fcc00186ab1332473436b8987059245ac0828fb90cd636bc6a6868705323db21d4c3b513aa12d491784cd220a134c8628ff30d56266436b91cd130e25cc08d906f017635c438e8721189e15cc3878e43085a03646a283a90542475284ec3810b190486090822a917322e41214ed5898e10f47348ed521394196263843d1cd204f476a9064a45f09544f05225898e03e479843b584d20ed290ac19d033e01942ab500388ee3d0c8018f36a42303e409e480d86ea20341a250a3812e0752464c17902fa07aa1dac255119227821d8c3b1090a0ed280fd0a320dd0b1e22b845904ed0956163901f242a48bc0b684c104aa1746171921109cd095612a85d10b6605b426086010cfe4894876858c8ba313040b6864504aa180435e83a50cfe174411c828909ce43b422b858d00fa45bc27b89430ad233fc60581a9033e34fa2e8c2550c020e9435e8cbd02da18fc189830f1c8a0b9c2e8522fa42a47dc80f522d85c60c2a914d21f0a6a12b435d85d89d6b0dcc75a501f858e485480f92292455462e16080370a52462a915c16d199d48a6260816d04aa16cc30086bd074a19fc3088fe1244b43b48be8df0a44711bc7c0501fa42a0b1c12a85b301d6407c09892230d461aa44cc9225060a08bc15b522581d616cc91186a913321a8c09886bd074a48946e18f7b1f714896300867f0c2208dc15b83071b15407e16380eb04aa48542d992230d52266480f82e3045e43aa80fd225203e0b9c7dc8dc2a03f0b1c12a9225242a03ac80f5227824a1adc15c501fa20a12e46548fb90cf627547c087a9203d489690a82c704aa16cc30086bd074a19fc308823d244a0b9c7dc8dbea44b0b1c12a85b3242a08dc07590eb13321aa4911d06113a9488605d80d8a43f14d42cd85d8a42b03e41634f8788ea3e1a8fcc0370a520cbc3bc872f1bf545562ce85d89ea314ac2c283f58a02176212ac0f904aa3d441fa50818b3a075212ac2f5029209540b69081222f083464d508181f20fd4322895a87eb0bd40a4825502da0fd46674f518c8a275a74bc20d06252be63608df087eb0bd40a48255098205b407586bd074a19fc31f86a101f2455411b823d21da0c3c17183f512be477c0ea8fe100fa328c6488cb91966331c5e6829906be2be21fac16d061e0b9c26084e708d20c4c87684b921ee08341fa8c5b1f021eac2b9858f100224d47a8895498b7250c14189848bcb115c22c827487eb05240668a8b18b50b7e05e83e4858f1af41d285e505be05b426091151d2e0fd42d9813d028204848fc82892102332c65e81e9058d42060b686bd0bbe332a664c05700e920ae2d98cc887eb3a5c16f816d098244541fa85e50d7a0e9433f9215027a0504255828909d2139c876911708aa115c22c858d0dca1b8c1818dc71056478c20a807d07e201a484091d7240b05e4122482b82461af41d285df240a20aa766c2e71d99485674b82df23f313040b68141024604f41d28247008631fc0f180aea1cb07a42ef4e9785be05b4260911507ea179435e83a50cfe18440a084ab02463a5c144823b1fc243928aac4f90a12198a872c4c102da139c87684570dc620ac18186e4905738446e381ed00fa20aa86ac46f13ad3a5e16f816d07ea04f463f8e97209f14ec0f190d49d2f13040b6867f0d7a05040909115235a090427d822b1b3f0b9c0b6830e98ff05b418942df87ea413c63f82df061247dc6c742df98fe0bd40a483670b660fd42f284b90d7a0e9416f82471b3e39160f285de85bf0c3412382df1b3f47dc6fc42df8d7a19fc29b85d90a023b1c6b48fb905be43943408d8898ff413c17a814906ce16cc1fa85e50d7a0e9433f861118fe0c141188dd11bba43ac6cf4c7f8cfe0fd435e83a50bca184482782f502920d9c2d98c7f1ba2362c1839155052643ac11a8e45235a34046f88515006615a474b8dfaa2ab19fc1d286bd0c2216cc8aa504f85ea05241b385b307ea17941d2904f199e) (ReplayFast.packedGroup 6 0x1b8c192868707e202ec7b68c648f3711d4355841f0f12159c3fa82ff05a61e3a3c4c99b13123cfc36dc66b05a618fc70e441f9ef6107a222c10b101e1aac26087870db619ac1408eaf223a18fc222895887c70d6c35583a50cfe378c14086db07c626244c28eaf1eda19743cd43e39bc60a0436d82cf023611d4355867b0dc6178c1f192410fde1fc43fc80cf0ae61e2477b814f089a02ec7e8897087c7178c355886310be0f8c75790398bfa17ec7dec65d0c9e144a36dc6ab098205243c390390cf61b6c06686e3017631ac30d8c4e9bc71aac7de905313ae3abc25a83250c7e378c2b68946a0a70b3c08d8f77169e041405d86db20731aac41c883b24951b6e33d883510621b6a7f8c35b074a265c1928f6d1bc13f4623a84b5064a10b434083609f7b159c7db4fa5817a25ba723c39105bd390605d896a901f042c26086ab1c82268423e8f61101e138a720c27302161aac423884b0982492c4d3835b0d560e9433f89ab0daa1b5c7b685330f371e6c7d9480f880a26ac4d2925920f11e6e77385848d0f0e941ad8567064a10546f5880f1bc1121e35586d70b56423c4b543e3939e275c1c8834d096a0c941f187f70f3616ac2b990531e4909ce81c810b821609cc24389e50d0e0a144a546878d0e16be2d78b4f82360b3c76c814e8f3b16bc0a74799931a04148f289788d0f081c4bc45b588fa391a2d7c0bb12f1121e13984c10f0e3d844e989bd21621e743c28fa51295112e84c8150888b11d485887990d0d0ebe7958978854f10b43d585730b1e20042254273821609cc1d782a70c8a3fc44eb85af0b690a9e1d7810b090e0a9c2228281169e3ef2222c4451c823ef62228995133602f48f789669f0f15a434242a7821609cc25c82a71f0e0a1449d8f7b1c9d3e1e2438273021612e415383af083e39067bd879708de1e3c33582d31c3b3904343478f9312081c4b2441f9336081c4b343afa38a107c210810b0982121c6ca80f906460ebc14084450f1e2d3e7bd8983131202f48f78964888b0b3c22291eb139d0ebe25c83a5169e1e3c09286b7028a12b404d838f0fd60b2417f83af0ec91e3e25c899513360e4405e85b3075a1e3c3ca80cf1f5a20641f286c5089a494a5a7c2bf059e3c5c430cf9705f51fae35b920105721e4e2d383a2890f3fc4139441f8f2609ca153c11b059e3c5c40880cf23620e3c70e814e84e7042c153911b083e26d413989b3088a26447bd896b0d8e25fa139c4c1090e2644092878713723dec4bf866b050209ca243c2cf057e18143b282fc883f107c2438645139611142dac997024a0d3c3cb4487a23612e424385b51ef61e5c192842d0f4a033c7d690b112de1bdc4c1479792e22614363c2810d1704148f245b5932e265419290b1246e10b2243c4b90d8e3c5a20fd11b083e21742438645132e275c2d985670c1e1fcc7bd87910b6a2612243c48713ae266c7bd89890cd60a048e3441f8dfa3f444b842a782160e9423b91ab054e107c4d9868b088b02f41c884b909a6046c16786a9029e111438e84490f01107e25c8797083e16cc2d787ea883f0e9420f47978f2e11dc0a483a5238203e49228f1f0ca220fc87384ab1f791fae1d28d951e3e0c8c4ca83910fd642c23cbc4b9169e1b1e15f82cf23d10a9e08584c1054e1b1c3c389b88d8f0e942d7868b9e3e26422d7c2cf23d50a9e08582a7238a121e2d985670c1e1fcc3c887f90f121fc477c878b0fde033c23a84b90d8e1b147c3868b092a121c06982f7029d0a9e1d282a710ba16ba153c4b909820e9408d82cf057e1aa43cb85ab10ba47144af8f171b2a03e44088e7120061d640f881bd054d217626087868f2f1aa415f82cf097247a4365477d8eda0bf22dac66b05023d5a20fc9cf083e16be78f899a8ac3178c84f441fa38a0e44430885d0f2e16bc2da86a9057e0b3c08d834d072211d425c84d31e2e204440b87591f5a0fac3be8791054e0f94223841f1d7a1a0c3a085610fa11e5e35482bf09721b2c40d8797075a0c8c6ca4b4fa38a3c5a085c9af169e26ac2d9810b134a41e605e91f112d1042e085879388fa48d2085c9af169e26ac2d989a10ace450c4d391cb064a19140858793134a29d41a5844d09260e3c38f87f320f1450e1d291431e3e263a8a1c9af169e26ac4d085670b6612e492f91b510312d3e2608f61169e26ba858c39121613c7e09290e6969f268423a8f1f131e1304269814912d202ec3c38f7b134a03344be8391069a2d3c335810522853c7e2608f6109822684354811b0972134c0a4896901761e1c4d280cd07220d345a78f1ea4bf1aa48e286c4a4bb3cfc35b84c10dae14cc2ee903f0b2e496e22e86e29e8711dc7a1506988fa0d4420283849d470c7c75150558f163be482a4273896a16cc32290690d0e09cc0758801028a1e2c04d8486a1cf03e42608145200711dc8a390028c9b1ab43264efb880a0d4423e90e71df549662d586d6960f0c9458352578ace183a92ac0a31005494e24a814a9ca3394406c47878bf2102487b878709c5494685a86e2888b134c22251a98cf61b8a222c391017a46a40a584450f021c727decf0f0dc63ef437352358982391e20284e29c3b02c470e4119a46a09544d48f7b130e0a0408291e512e5045e72382b480ab015408b81190de21c54076524f8cd60a04343524d8a56161291ac2551352)))) (q (q (q (ReplayFast.packedGroup 6 0x266c23984dd0f7e033c781c975104f046c4134a9f87320ffc84d45c588e63fcc00182c909ba1efc06785c50bef48244bd438d8bee0e3247ad2190f7d229625383d9081a12ac25390a1028916f600182c91fe611cc2e280cf0f7e45842de45c5823641bc0a780bb12c916f6001911d0d563c0c36b81490b7a424454f45bd8b7a171488e84610dc2087c4528fd7003e0c848c888f4a3931b8c37285e3059245940a784890926136483983e69eab12c426c87bf019e3eb48e4438d8a260e347aa51cb8cf60b9c37451c9872202f483851c789960ccc769813507a918b679e84610c5a42428b2c721019e1e7c3df91648c5b100c25385f90bee1eb437483070c5618b42e3858aa38b267c16c899f13b6046c78348278176209a8e1c0f9040d10c6265842d08620c8c0758fd99fb20f528dcc567236d46d62a585869f7715a47dd51b38d563c0a8b5d1b30dc9454e29a8e7ea1fb04948a950e38056148c6fd507f8cf641fa850c3db0f6301243d847c78f8e0bf2843c34d15361efc7d6881ca10742843b55065a2d6264a81ec10505a60542551c2d3154526c608c89b0a05715a4306500182fe05f41594f8d8cbe3e327d7c0f90cbe41947af4363869a0d8a76dc10505ba3b6a794c5350a663ca26fec10505ba37f40c78fae9eef1e8c392814a9e573b4c11e8f2e9db312cc239814906ce16cc26c90550f813ae625481429ca30d348004e0580c63ae265dc65104492c1e2d583eb071e0f6257dc46f21c509ce3228272955711d4841479988de19147e443af820a263217bcafb160e2c0a085d08707a9015617b805505ea25e408589e500aa0ebc167811b05ee135408c89c91fa626f42b380bb029e1c847d0860d0bc617a481e89d2821743bc08589c885870b0c1e88ff8875f0ebc14080552392267a2d7c2d3020a3dda1d7c3af00aa1e621d7cf7b075d0bde02a89e105ee16ba3face9920dd1e76021808d03ba43f40e845af80aa1fd42d78ed908e601543ce80550fea3d8a3cec4d9091238144c645af80aa2aaa17bcf7b05ee01544cf89db02360b3c70187bf019e1e721d7c055133d0bde07c8055075e16bc17b899f027a046c04d897901761fc6728814e8b5f01544cf80550b5d0ebe02a899f02360eba327c4b709cb191478b40559976139432787f1130e01548e889d48fe311cc8a887c30f22193c65d91d10fe2393c79547f188e645443e5876d00aa1fc2795d1d1130a191442691e512c932fe26391ce95470b54551433b8cc20cec21e4cbb9ef6193e2728cbb08e645443e5876d197e259c16a864f05fd32fe23991510f961db416782bf05f932ee4cc86fd12e51ffe056813c8fe32614129c28105a60bfa02ac645096e11bc20e84d30cd60a041698105249e3b8487887ff062e00d4067874f0f5e38140a8825300a913963f890ef09ca1fc25a7c0cd187513965a791b5205612dc32291b91fa612f479584e508aa32ec08d82cf057e3c5c65f881107320fdc06780b1029d32ee33f8cbb13213cae25b864523723f4c20091c302360afc79551c393221bee4ca8567017a0d3437d85e912cd46e64cd86fd12e940ae4cb86fd12e12d3e8da8b4e9fa314a40c34b4f8d6e12f47bd902b09ca114c5a783991fa12d3e7e984bd169d40ae7e984bd08022d3e5a781252056050c14080ad129d40ae09284bd0282050c07580ad21e219ac4a74b4f930a26d45a789ca997f32fc3228f2a997f265c82989ca9977159c65f902b197546d62f08d9501f20f1c09e5053817a0b3c8dc4f2b9e56259c1679052a287130488a50e781160e8a409c6fd12d91fc640788130fe20a044c047f1898226043f8866b23a204944e0814101d643c2409c80f10260a144a048139ef6203c3f8c99302360b3c15f87f110261d9c3c8884d0c7e19148e089c08e470184063414d8e460532858c47322a142a625b9222a133116c256508f896e3c5a83cc2bf20a71aa48f486c8a07b12f420091c31eb140e605e91b89fe33c2c8a84fd1824a12b27dbc76b1e4e2a6a7d9c48909b13e962658fa3815a050a7b6c5cf015a0f62710c4b31141378e854876295570b541698aaa8df7183437d83e8969f02f423a866b05a604142458150958b3e8c405484d888640f2407c4d502311fd6140898c8fe30b3c7be47eb82360b3c5ed47978bf2107a3c7c34d08891e2619286da84e712d4192856704e51b6e23784b508591a1e3f584ac890f2b2c2fc8ac4889730845f880d3189d111605e83910895107e33d82ed213d0f8e2b482851f6d0a9e266820684e711d4153425589723c5a103c1250289046612a81190982042c40782730d560f8c2228487083e081c1408686840f1e2410389670f2e1e3c79f846f0db51e2686a8788883f11147bd841f0c9f0a1449d4487888a1aac260864f0502121c343c97f131211f427186d7080a16ac4c180bd23e22592243c2cf0236111435584c10cf61b8c2f18687090e11f427184050dae16ac30587ef019e053c3cdc0bb1f49121e355884f109a121c757903913651a1e4dc897508fa02ec271814f080a1c844e7879f223d193e5a780b1017602f44b58e2112dd111635587fd109e213492543e382161aac139880f09820e941ad83e3088a1e6c140868712f620e441d8989130a497479f8f6d0dae174c2e0864f1f663b9c289468786b61aac1d28f7b0cf6265c7f8899b12ce) (ReplayFast.packedGroup 6 0x11d47264ad1899a40fa2e5c4cd0b951cde0ba8736958f12e48d14aa3817a02ec56347e7817a1f9c26e8489090a10fc0a7904105bd293622183e692e3122426d43e7817a3ddc1f348f5817a1f9c26d82c90f7e1bac0678fad1083178c836483d8dca0b2405e91c9088610fc821849321a520de0c78c408efb1df43e548338b9e0f6a3f3c7e709b520be2e7840d07b11fb60928a988fd3380c3f3c6830f7d1ece06091c88f5f15ac8db47858dee3c3426d4773819a31723aac57b0d3d1c66190831d07b51c3613f82fe8deb3c9c8a843e5a0e60f9235dc8f51c0519a60a484d502de3bb4862809d1ef6262c4bb88f50cd1190625984af165d17ce35d85f30c811a9e00c801f063e031c1fb46839f5a033c05e8151029e11347fe466989b612cc4f346418732100c84c8f588c5b209c526460581a630022acc2db15a1045e35b81250572045c2ac845d213d17de14282fe8bdf12c480888268bcf02c480b4099873a02622e2c5d703e116f621190c28b6312cc36545ad8b9e0f622b1c2851f0d157e1ed83d7073210622a1c0b7028912460bf91fa891b05fc902444f8bae1b6207fc65f01fd0f4e25991511c4e1b2a1cac4af08590d9e1678aa28207109c212822a813b052426a816f0206133426a82f5029202743008367218a46cc1ca89928207135417a8149013a18041b38473020627248a887bf019e16b47bd83af9326209c4b6433d817a0a1e7d680cf092a1244838414b867a10e2081c09d0996040c09286b705c60a1a081c103013a19fc3168473029603e476983af22a21efc0678fad089e26544bd8991020a1f9a1d7c473131a267c4e983af137a19ac1cbc48b20dd052e081809d0292135417a860106ce11cc269839722a21efc3e087c3019e15cc3c883d30c8a12344bd81050cd63f240a58682891b11cc8a887bf019e113e837882712c90f4e4c2906f132d0e5e4c683af2389040e04e82e70cf61ba42fa86e505121c3410686150c36040a1cac003059211cc08d8bdb0b790d7652d86f7149d0a1e90b90eb0572117408b85cf041a02b454c823303e5040e253849d07a60f6418e8e61026a091c120853902fe3c2205bc4cb016d03fe26585d71f822a6205bc4a902660f6a04ec09d0d6e135405b810308e60e548a887c30f223dec4c480ff1f92251a0a5c4b308e610747c083970f5e00d428d854306ba15bc19687730fad03fe31f86450166275a05bc473072a45443df80cf013a0bd426a8f7b0b620a1c05b84c72386026c76c85ac816f11cc8a887c30f221f0477c85730f7e12cc171844f0bc6427c33286831d82159c2af8563092a1a9c35280ff091a261408280b681ff12cc239841d1f020e5c18b8035016e03fc08280ed106e1bd43d940b7819e134c3d780b70295113e23991510f7e033c22785ad93021bdc4b6428785c63dec09286b70572132c1438421238602b408b428788e645443df80cf024a16b423991510f8215cc25982f5050d16c604e8f7b08e60e548a887c30f7e033c35b82e321d619fc31f86450b6216b4263922501f209f4184822d1c9a39a43738dc700fa163454a893e8b63191431f8f7b0d6e02cc2d6c9850dee25c2227c47308934544223c7c51f42401a05bc0bb017a02dc2f787190fd90a1e1438f80872b0274862847313ca13743df87c5019e3e841ca86b7218a41fc2f1860d0ad2252a1cad13313190cc605e906c850f03ac54c818c81d3131c8e140b38996049421091c301f23aac21e409d88e602cc04e84dd0f7e033c8378827050e000c0748978850f0b9c4b240e989aa11cc26e87c10f7e033c41384b3020641bc074410385ea052422340e992ca3be4354896d0c0a16cc4b886c50c7e0e4a04fc0f101d1027614383df016611cc26a833109ba1efc067809d133e3fcc2fb409d88e613743e28fa10f861e443e08ef90f7e033c4c984b1108220f417a84d50b660e5476c86c5013a027c24a86a70d4a040c0a580bb0c1e401c2af85630fa21fa42f74103889e040c07f90670d050e56239863f0c8a265c26380f9244a39a413e8e4d13210cc617a814906610a1e05982f509aa05241438395088f0d9c4e24395823611cc26e87bf019e41bc1ca84471eaa26047f989c8888f260c7f989d2872b11cc26e87bf019e41bc3e187910f823be47d6811b09661aa41ca86c50b6626fc05e814b089a113c76083e8872b11cc31f8645072a3d544e0839313010e564c189cb07270a24912428785ea13540a4828706630d9c57f428788e613743df8fad12ce264c91f899481670bd423983a50b8a3f5c26e87bf0f821f0c3e587c5019e15cc77c87910f0a1c447d08447023641bc4138979105e20cc25986a9072625bc1ca896b0ace0a1c0a580b308921b1434185ad0b620cc2224c567073218fc322897101f23ccc22a8f20872b0e641ff91c712e219144a680ad08610e4e0678827106620bc08d8fad017a052c224844d089e040c07f83eb07d20e4c1ca85e70c8224da223c47309ba1f147d087cb0e221efc7d680cf0996259c05d80d901b6026c1b28995088e199e4c880711275111e1cc83ff153e0f642f1902486cb02ec2f4906c86c3132c05685d503e614f41ed4331888e19a433390d907d50a1e226844f06ca0d84341868900e201bc2928645050e1d541984ec19ee61a0a320c56901b2036c3078683005216c43208ec09faf)) (q (ReplayFast.packedGroup 6 0x280e0448e89227d1ff649b807112d51e3e0bc817f19e605e467c829922f10e5e4b183970f1e05ac4a9478f82d21e3c877917e8f1f0bd494f4787850225822e5d1e10c150e5e1cb816d12361e1c2e589628ca7194c36a45cb92a6280c4a782d3020a13544af87fd12aa172c4ab811912c2404c204878f12b1172e3fe8f4d081e11dc2e54a0392a62a444a784d50232254c50190dc9523382c7f28a909c17382c13f89349c1704148f2894c940719ac1408f571c7e094a1cbc9630f0e246c4a7928f09aa3ba44b0811912ae19ac94e8475097e13a45ad8401238e25641cb89508f0f258c35591a91f523fcc8eb894d097e382c3c38a030c2a1b5a501c0cd1405382e109895f129a12fc705895508fa138c7ba84051407280c6274e0b8d5619fc1ad85671b123b9c9268e0b1e49475e8eb8960851b0b9c33d828d15161b92952c0b124d54a8e26085d08887110c77b52a188f6399a15ec41f05da1adc0958f932052088415e529f8426326a94ec9552183130487643d187a23352247c47d1df9122e245877f091e430294dc2f12275433629c90cca5330e0420d519b81d6466a4b8c4b112e1146e016851aa52f006401181131ee12a2e33784811e421a7a404c66f238620243724a03951602fc50152959b8e4854251907aa52701241a14edb82ce0c423a9cedb0ea61bda948c19f1b8e19e4725509b880e426a947c94f020a246a601c32518054a3618280029bc7378c17c528b8b2e18542ee4eb5878e3ad281dc5410ade1f5439981f90f753aae0228eab20754a26149822aa50f1ed42f54ea1806a3a8210ec0e104394a1602c80749d8b187c76246af998e1a0465545df86b601da045c5df0bba1334357808aa3f71af48fd528388de19147bb8e3f249d40b623c807c827f40b403b8039027d4a068048466a23b133488e527f8cde487c34b527d85023ede7db82fe9fe30afc7f882fca4f70a047bb52799c72006400f80ca9f8b19cc13b481d899e20747e2877ea4ef19bc822502f851e3ec2157c2af205d49d636083b0a4e712f420083d4a4e319bc823526f898a12b2857c4750c8a42ba936c54b0b1149ae27884daa3eb0b548fa45a181f2399a1d1c5a1074549a62219150a4a30a3c240866f1f621a7c32b864b1e4249428dac16d06213f562408fd4a203132c880512589924492503c4cb140d3e062658eb907b531b629891b498cf05fc0bd82708a37146c7c04c6382561adc17782b8800f151c2ca81f9000d13be399873d1ca613bc3e44bc99792186c9348c66979331b4631835f1791379e6078df306be379a934cbc706be3182923c19f1b8e491a933c09d0231499629585d8a4c7374c6a881f91a69498615f9208914b02b4452525f85a2284292ec01d01953e8e2b990a89427284c04d84b50b662bec32290551001284e87880eb0279281e0928fa286cf0d9c5038a13059a2812503c2cb05a2281a732ce6501412ab687384ac954b2ab450482d91549496632a90249d8716242c386731d852e7e6d78cf9034e34d257ccaf91be904b6012812d173d434e1a680bd21a5494e26485d71c29492e30b921ea48b0564066419980560664920c3d11bf548fe2918bf2a2ff1aac266811f02d23b7c229845708b21b8c1f98e389e2b04ac0b0903f01ea3c548bf81430122453291ac2e102ce0c3a37ac6f51035468607a8f148b9b17348d0522f88e2420e84182fca44b019c0d05223898205a427351eb85e247aa90fcee30d6641ea904c2cd05f948162128466a40341bc796c0cf1e5947ee04e8054a3d7043c7eb51c78d6204948e391bea3af11fc79151cf88e2472630787f91e4e13728e3c3c120214716341867b19be09ea745ce8b0f91470e33786e88b53108c21284a1094616a28d1d22f13694646297834683f7164c0fd516d88b209848b64c8d991e32b414a82a31919323e14a8299191d460604281c78b26071a8b6c1a3034a019423350df8026437a8b2c013001a01d28a2c69506fa1632899c527006637ea10ec24b0439001e0cb80070389442e087868309560592880c0ad228943ae1748002a1b303d40548144a187038407650a38352348a850c48108fe106a1cfc39f07f9427e00a801b01953b1e1fa8ec693f327f44fc85b313e129962b48a64a13311cc8b6474b8fca13c68c080d8843b1ccc3a5819909e208720a9c11b020a0b640a94f6d89960e642018f6c9e2b04d478a50918122075283fc2ef02561a1e35b86868ec30fcc3b0507182ce047c65f506d823e16f2833c47309b9082e0c7820aa08311fc26084e2a07f047c0b150258d5612fc36a5011899a1ac436b4ffd85a20bfa4b8d0110ded1a0e33d86ea8b4b3dec33d81d50b4a1b8a242c16920ad0cc619887bf12e212121f4c68307d21efc5264fd782d238027e0c6b70dc53ece014851707563e061af832c9efb0aa47084f7785963df27b9c11104e938d609280a5015a38d27aac11b059e053a227c4cb089d3cce16787e69e4316042bd8f08949b05440a784431f650cc67d680cf06610fa639091650f3e10fc1f4448589b613742428a4c9db312cc26d4841817a033c7d686830592210437447e78d061efc3f34ec1802e00740634e9f80be442a74ec12523ad024e25480929c9b11ac880439588d60e521dec3bd243d10be236842e97b7169c8514b2f84ca0aa474e8e9f03a913ce91884f295ff) (ReplayFast.packedGroup 6 0x12041c4429b817a0a6a18ac17705bf008c4214275863a3b6470188dd17a223520bbc6b70642108c09290be81fb04ac00f801905de3282011c02302ed01ee32289008047008c13a885300f60c5407e84c102da139c22b84e921de004400f82df041a186c05786e3064f12ac0a142df803214140b6832705ce069428784fd1066198c16f90ef0626162c2728239027a026c3648857109e15b4435864519891b26444888d111642bc44d44e58022006403b8a9510490c9e260816d09ce115c27486e90c3646d207ec32701fa01ec08c88a8862b0c9c03d80fd0046046418a91b311f10c560b690ef10a101ee03d80fd00460c5407e814910a6007c00c84e50b1f027406480bd1875139603d84e501fa09d4488814910a6143c00f850509fa006406480bd18de31ac2c2837d2356198c463890089cb01ec4318569112a0c9e07e90670f7e033c837883b01fa419c3df88530cf6210218ac85b20ce1efc067906f1fe620ea05ac3150ace02d218ac8ef0ad2222203dc02304ea20cc28784fd064e198c03d831489a3215c322886a887b240c322891480f720cc0b684c1063a004400c8cb921da4734663807b179a468c1af83858c8a23ca193c02302da142c2828edf08ae10f218ad22b00450a6e05f886e81fb208445b8023862a05dc01180fd10b6046470c885081fb0a6c07e8177004609d4193847d070a163c7e98edf10ea21ec285850f09fa20cc43e86630bb221dc322882a870b008c193829b01fa05dc13a81690cf6142c2828e19070a10f62ff8e4a870b21d443d850b0a1e13f4419887d0cc617648ca8876864f0a6c18a91c710f10a6e18a81771096214c19380bd1eaa033c3b1811b059e40e408c82bf0fe2094c04d829a864f20ec425802302ee0c5416582810cd60bfc3b3879110420c9c68e8911070a2bec2348bc2864f11f49114315862a212c2688852862b05dc42580fd004612cc15f86a9063a42c477287c10c7e191477c83270d96240c2d5919681fb214c425802302ee0c5421e847309ba1efc3e080cf1df203f423c8857095e1394268cf33054910f621e8022862b008c18a843d85be216a1c2c66b063a49ec3b38791249e2bec31f832712010c560bb884b062a20ea152c2a510410c9e23c9158862b0bec3b58f2720cd0bee14082cb05fd03f633d8f71202603f477b882085bf0c74008831f003211f4208838485370c7419088cb117e449444f417784ea219a083c879023223e2071c0f9098a0c7432f843c816b15b444b4023804602d44318275239a463420c8dea816b008c00f8019016a006413a8853003e03248e6882110c602f48c68c6e804709d4429801f0032008c07180c9020e1af488e8396820f143c27e88330cc621ac43388571042191405e8c7481c7007c00c80b582d2488c22c91e08047212c13a8853004623c447680b510e609d44788d1d11e60afc354831d1dca18fc3228bc911d502d623987ea80472f1c4368853074a212c13a841308e245843df8fad2116178c8d387cb0eda1f0477c84b107220d3401187590d520afc36480b50c7e1d6432280b105be49ec18e80b9177e2f2443b40b9863a2f24460402388e245843df8fad234e008c05ac0bf1169008e18e83150a1e008c23891610f7e3eb48d380b9016a0d341c882df2116178c3e5876d0f8612c414984d10d562eb46f086e72352207419382c9045636740bb829b01c60bec3788281020d21b64298bc7109609d400f801910da104c54d87c11df2227447f8d1d10ea032405e8c6a913b1aa415f84b311ee1b22436cbc71096179c429847104ea22b444e82cd19ba49f4951886c91ef18fc18e88fd0c8a23dc5e4c0f922612f1e5e388a991f2179c4544bc784ea0e94209890d0022141427e80190b16225403c856d00e2301a5e1d1ab12010e1603a8384978319144714bbf85e2442a419c4772355179e265831d064202b4419427584ea212c42985e705260c74008850b003e141400c8cad00ee213c412807103aa032c0d08835017e2f1c5e08bbf178610640fc8623179122de1748019003e22da656c66f09023dc465680230032472c37482e9022532b633784811ee24574240831d00220c7c2c192850711328606581648aeb11ac2ba4c8f995a323c65048b782ce032c81f47b3a2ba41f23acc0bf116d179e13a8f05109509d613a847f0eb2179c4358f231075179e13a85e7049211fc33792968eb3179c4108853057e046c829427584ea216a2f3c275253e216a13ac27510a620842f384b309b6046c16787bf019e053c06088348bcf09d44108853063a21ac5e8885708d619bc35587b3106909d64298275054b347443542758cde0afc93c883b021e437417891d70902215c4278e030f7e1d647d6828b04ea085c15282cd10690a9635482a50926179c03f527985960afc21d88570efa380a8cbc31d06422b1c416919710a1163e087927886c7163c1b152a988fe3d327fbc11b1fed4a9e1788ff4a547227c8e3c2f1003e006408791c6a53f11fc911524d8d6e130409285bca3c3032c71c51d788f619cc7b851c7819601fa847cafb0c8a200477c908ea31f05b4951517985d20c3a86ec6732027043c7b84e5f8946119a2dbc5910a4616dc72f8cd489e313c426c4f57893e463a546c5c915193ba628c835f1d413a2623f86969c7f075c3ae4e0b8996050a548c4c109d1))) (q (q (ReplayFast.packedGroup 6 0x13a23d9c12b05de1d8682387611c351e0e0d58bdc8d871e4c15546bf82da43ba318cbfd19f206dc6e7462f893e0aea316c66b2131156e22a84570ab5181e87c8e728a3312d445445098c5615243174497884249ba137c26f04ca18f469843b1864a0ec21aec4f70f050c6e0c8893483830b8c65b41bf824a0ae20a7c2db029d064610687b306ba0c3c171894716b232ac6598b5d05ce0ba4316889114ba223c449889514aa27dc53386f70176046c390872518763e840668d7511160f7c643824b0322328c11584fb0a06142431886b30c7218d484886ad0dc6333c6488a850bc61afc36086c3037e07048038607092e0c6c28c87d08c5b430478284c10b1a331c8be8e4e86bb08344a387b309aa0c3c17182e705d20b244f5835d019e1efc76c90671d0e27e21aec35d20de18b24fcca5914c229ac0a7810502362a1c7838ed7150527ae10687b3195632cc18782e305d227ac64789fd1db21aa43e28fa113f218fc360860f0aba1a0434c89fa93f327f476c87c11df212cc36289f90ffe03ac07c87db13e9323e3d991e3061e0b8c17382e9200a323c2668faf0c7e3a344fa87db03ca03ac00a4e879fca323c7d78bd114be295c4fd897114f5393e71e8948978f09c42aa8bc69c87178c4424e3380ae459406540158482474c0a080151d39323e7d284ab093e449a646c0c31c45322e0ec914e978f067c0d0867b1ee528766478c8d178e0a5c645414f8176046c0a78f0d20cd21c6117813c8f670a241818cb7126e24e416b82dd1276432c48c4559894e1b7c1fe4209845218f20e8c4b3212a2b1a0e7c7b31c0504be0e88209039e04bc256436786ce21c42ac82d705ba28722acc5591429389e6628e139c9e09fc4c5476188ba1d826b2c3f302c933d6240866f1fcd33ae2668e148d5b3ef43568eae90f30bbc43c45b98c0616e266ec52100620cb266bc0910195331649e8e4f129132b628e81b71bf532863818e5d1c65327e2ca81f903890ab604281a9055931d626483d898d311ec1a34c6182fa3df489e4c3f88f6119a603c25d08cd2f9602f8e868b0f14c42c34bd1a01e441423589de978f323464f4bc39b922f0c6cb41478d661ad4787814697870a8c6a847cf863e1f3c0114bbf9c4e1b125d5c15705e514b6337847f237614b434f48b5916a2eaa5dbc2931c852ece251925a975b0dd480a4b35966a2ec25d1c787129d2cd65db86811715149e3608bb2830f149c0c34ac3884a108c7a74aa5835a0ab2521c6c1166923ee30090e491ef475477a48f58a3a06ac2a2856e91df0e0403e48eb86b601f246ec52b0c3a162246bc4a509320512463c6151187165c2ff48bb8c02085245bc619042922d61d58ba29167022439148b188422b0a456c019003e031a454c46d1edd227e7b18ed8912f097412f8e5e91134914444885d112d22768d482f2912f0564183816e911b132c1ec488b802a006c0634889860e085200ec013003a007c0448e6e8333151c0cc48879e7e1a84153487d8dbe12b21eec4bd097e2f52156c59503f234941ee81c485570ab415548798256432243bd0b520f91f3e00f8019018e17e41fe4409881241023c4c6450f111ee628b85410f9e1ee42b748758c364482439c46522d921c61b38aa48fe312dc3f84685806e1a12437c16d1d2d21b61708eda90a740848f94575896215d23e3c01f0f8d1a9e3378e888a4b149475041e986421a9a02ac6bd00a9024e2508092800b07a40024793812e1e4a420cfc700451cd66338734886f131421b482b8b4648ea412c0bf23dd20762588cea8fe311bc77047eb817e47c23e3c01d218d1cde2c987368d4f1a9c01140ff81f203fa3acc4bb20051bc607c90ac8c1b18344518e028b5f046c25982bf0f8d12262d782ff0912424c3b546c98996131c73f46858a523f7c0c2458f99ea06c466b414b8986052a1f4d0b71b1d0e161c28e131a260e161c28be5036235921c2c1af035a2fb20b0c4ad08be058218aca431496191452442df946a28bc3228a328537381c2328f3480f701ec48840c98c8a1a12011c29b05be008c0648315023205dc47c4315a49a0b7a176c41719810a6e06480230292214c00f80190b1d03f679b823d2325008e410802301fa210a13ac38511d503f607e80d188ca411a064c0c90d922082064c0c9249a034443380c900463c1446640d18046210c7bd80c90046034492688ba81a3034401182751161034600c8505034a007c36480d105a60bd40118853018209d41798c3f031e221a13ad24d01931b2406488670046214c46b827505da22cc43c88c3020a030435b866f02ee23e41c8904284eb032401188d724ee219a064c31510ce008c42986c901920a6c13a85e307d20cc443843e98bc6214c337904505920fa443a887d223e41cc76c427584ea1584438427584ea15863378fc084eb19bc42087bf04e903262b08019003e032426a802310a60c7418f86f1082612042c1838900d60a6c3ac47b38f961c4406a4759863a2f448c188d51c061f2c38880da8de30c745e890e10de202f4630918311a6235419288d08de3460c43845618f66135420b8019003e032442980230a1613f42ec86f10cde1adc14d8c690ac221ec47d84b111e915863ac87e706620b242b0475990ea16cc43e46f189fa142c2ec88d311ba21c446c80bd0b6631a2364c8670046162e938884289cb) (ReplayFast.packedGroup 6 0x1cdc5fe8cf90c6206a40d98d351b5e3ed47ad8f189527075c55f863083c337442608f6100fa2ff43008293159a35440f0873783c639c461487371b9507866e88d510b2608342608f6100fa2ff41498cf903e2438c05187270e7a071c0438c5d03c238f427490f7155e033477f8a9283c305a444487231b92078469a4acd9ba213047b0812503ae076467c8c29028a438c3978779157e373c7d98dcb1e3e4a4a55fc6231b992a9e55382111ae12a9e6b884c1042a3c14247816d032201f42c6914f03c618c2501cdd113f318846e6490b93622492436cae1156a063c5384355851a3dec1aa43fb86b6104a1aac90b06aa0a341fd82e102ce48d4436903f041a2c2c818822f222a04f424d914d1406022472b909a87f7242c4fc8ae1156a2c245388c5d031e02fc5858d351626371c1fd49f986aa0a349388a9292170a34485835493ef034c614490b9b9a1f3c890857c890f334462e4355851a0d546b889f91966242c4448f7b18ba27dc05d8486948f17e42b044878c022afc08c84870ac22b324fcccb313f225cc7bd892d05ba3bb45234a1987e238da507c889196527de4fb8a0f173628640c78d351b8e485422b8fc086ab0a341aa8d70921737245538f7b248649dc4854aa7941e28c41688f7b14310d5610a8d7115d22c2c1a88aa723ce33241aa4aa799660c1c1848daf13f231747bd86b7248e34d4100824d154d0d56092921724361adc22b8f75012622c48ee428d851a2bf41aa4aaf841a188c0f186311279172e01c8cc886ab172c146835525363c246b843558b960a34659816713520d540ac8dc9155e2b54553435598ba25cc05f89cd18ba17e46e981ff040a354469a8bdb07fa0d5c1aa4b0b80fa251440c8bfc96132b8455a8d751f9a29c257ec1691965172e14685cb20292ba620b8dcc8b97059c659428d851a172c57449b1936226ea578c92500e22462574cfe709823d8442e80cd18ba2ba403e8bfd01761ff2574c0cd1c5a3172565c99d0232264a549ce27052236ba523cae902322bba485cb1102322c722e5c5cb1e0a0a342e58cb31216291c2098dcc948f17e48e182c913f1242e3378a92903301c44db45cba0263f7a146c28d1fca172a0a6c11b0299172e14688191fce172c659890b148e3e1405d8d7111123172550c9a3023226b22e5c4bf0d561b5c2d5892f1242248c485891d0b9646a2542cfc71385291e4b6811912ed28fe6868d349033404c40c490f8b3a2f6c04ac09503a92066146892d1fca401400182c91fe6270c08c890d10322a82485c3671eb1172e90485e30b95206635584cd0dae1704299811916622c2c4858aef159a046c6638105247a2cb42fe8fbc851b32cc146901502da292c5128a47147e403c80188191ba23e845078d7113f2401c1da81fd1aa10a3680a8cb302da2b2c4878911165604645998dcd083642841468acf15e22a1494a8fcc95972bf45848acb05b627e257ed07315fa04642d98b0b20a63742839c9c3023216cc88c8dd11022033c82988271599414e337916f153a42846e6503b8836373281cc92712560c9449250358a3a490280ac2151ae1404e0b68cb2a01f292c88c8a3e9d0b2f6c7424b9f9b5e33e45cf81b31a1a2ff2801ca470b6628fa7f3c16f19653f7e4e1892d1f8f04644ef4fa7861232ca7b9c0bf234d3dc63f5899495ab2abc1668ad4890f02ec05e84868e9b00ac039874d19592abe16582d1155d3dbe904894c91170a044454f6392fe0c944c04f5985e6372270ec66b050238727a7c2d112cd2b162948dfa8ac70a1456285628b5f0b3c2d747b98c061ee2452c5cf11493cfe8c18f108b73145c2dc4e2785ea389a00ec00d003921ce22f8872995b00ac6564cdd87563372104c6b904111f1e00987c69d6b011475a4f338bea17c42fc80230a25022e051808a9e2b400478a4f29836240ea452c49d114908760d6821c8cef19f4230867720692a8e09586b71f260fcc20f4a419546284405f8a408297089c09340fb81f6052a449c31f0642224a0a6c2cf02993c8e12e926c87bb19bc23f8a9d07b9122616984889e1f01f45fe4f0d859a41e2784c61b1b993c1e2fc907a9def10847948e7a9deb0fdc01145ad897a16b2696c1cb0392144c012867d1a593b6e76d82789dcb0b4417e4ee188b2119434b4edd88023d6276dc4670aae4892111c2230c1d3b5e25e81f107b60f6420587169d5f266c750d20912e93a76297858899df17546774e9985a21c32744c46b21053a1e08782f10cf6408c117827a91230bc44484e07a08e381c3e74e4f897a10047f44891821e22447c94e078cf238da698c6e71a531ad48484cc79c9617047b447cf85de386a2bed04705de11947c8457786421f3a112c28b0d3215dc2be8ee31e120892651cf0920f5323e85a80cc97bb3644694824f1b492f6677384a30a952d7605f8bd896b30e4406090ab089a410a368c4bf20fa1aac32a86a71d221b422d6c40f0b592c161408ffc950719bc54e916e94cb29945824a5d894e12a415b4a55817a0d3485549fd8a921a7a0a3c14722d527e66b883071b9106360c6830e911711cc445477d8efa136a264c4c90bae3a324f5ce990ded22a676e924e912b0b440c7827f0e1a1d8c3b5874f1e4e3e9c26c489387fa008a448c2210d6e4712447c3c703e5222e7b184dc81a3034470347b38d6e1eca3e8c4c102d2)) (q (ReplayFast.packedGroup 6 0x3172043c1731ba6001c1d285b90fc61c143f087750fba1ccc6b88b9b0a36372c0ba8d3503621eec6848dcd24c6080c62e83b70786075c0438dc882eb35c400383a5031639846a881e31852021401480a082e7374c00383a50b721f8c38287e11cba1f7439e8cf9195a2ff40b98d511d7a31740cb81751851065e0178e6282eb015c89f8a9f23b505ce00383a50b721f8472e8cf9195a2ff43ec87dd0e66180c0b98d35035623d4684818506b631746e58057209905ce67c8cad17fa35c476580e11d1e30a2070c1d921a100ae6e88dd31ae2001c1d2802b0fbe14c461480e117fa38fc6a880851a7234d464f87450e0a02840188dcb06f601f2070cd710fbe30a46e98007074a00a407085310b22062c0eb8d351ce624d473081730a8e011c0d68dcb18fa36bc18b8521047608b46ea8d971d0618cc27a40e19aa2021405087010e7a3af47808c5d1d76498a015cdd100562ff44778dcc805733e42918dd3005630a45498d710352335439387331a4a34241018c5d141e3722015c5231ba603846a8802b1a6a498c02881a90a8e0f440cb402b8056148c75d8aa681c335c40ec80e11a6a06a449a40e1811a35c40ec8007126a07347da81b31b5e096c12c8e34811f00f4758400987020022045ce1f0bfd021e15591bc80f30f2c6e6402d86e639c2004c6171405001e0f08007001200b40028cf8805b37346b881e7010e00e4057808918ba023c7c18d5109aa2e6c310802d00f2022c83584171b9e2a5c1fc8dcb1a1a00dc69a8545206a394a000c51d0a8a23d43ea87d70e661ca40cb80011bf5021e5cd8d71010e010c29b8dcd0117079c310808b015d021e6e68cf91ae2079c26a8621043a105c83584cd010e4a2c2998eb6810f2ff483584cd01c2373c0f380870a662a5c6ea86d51b96129c1fc8089015e010463e913321723ba2043d06b099a079c5cd80870bb903860f38b9b1d8a021e39f81331965013e12d8dc88013001c0f08009007235c402781e322ca02ba027ccf9009e135467c8dcd00f300b46e781ab219e34d2039c26308cd013e6e884d51b9a00e47c18d510a46164c0168dcf009e0d6c1ba8dcb151206146e987310f6e0d52027c02d1b9e00e47c18d510836186c6e9854123b601e462e805b1d1634d2016c623253100260038bfd00e6010c6b881e30fbe373c0fd81b10372413c7308e731a6a36bc6ea8dcb09ee062c1168239062e00b472d8d511b2e31f462e8175010e0384774804f001107ee0f1893480e7001c0f08d711ba233e42918bfd09aa2e6c6e6821d21c601cc39387311d6a011439e87b50f6e373c7c18d510aae0d6c1b483551ba6186c43a841718ba0fb40fd8dc9196604e409985590959155e2c98dcd09aa106c20986010c360f7c6e985410bd5087667c8bfd173618c40d481b30c4634d46d784170836153c8a2887306a2087423343558c06342a039cdcb1b9a13545fe8523030a1cc43db835508360d6c8fc872f0dfe00ac6e68e030f961c4426a841b06b6026c06c804f00e50d5630086230c36373c6e9835f1a1508761319214800f1dc40038dcb0aae35c40038dcb06aa012c10e853503ca39ca1aac21d1ae233e4614835517f91c8e0698c5c843b001c6e58771043a155e1ba8dcc856b06ac47a8c93247d08766e88d71000e372c6148771043a14f402586c920ee05e45fe831d06b6078426a8b9b1b9a0dcc6e7851713ee317443a8dd30c060ad46a88f291a6a018407c8e6e856b075c04882b4843b35c467c8bfd06b6078426a8dcd06e6373c31880d318ba21d46e9860317f1001e6b88007043a155c6e8853703ca1d722abc21d0ee20d6c61489f91b9a0e046e78cdd0ef21f8c29081e109aa0cb42dc80831ba621d462e426d83ae40a2003cd7118521dc410e87231ba2121c67c81e109aa2e6c6e6862107020dfc6e7877b1aa22a246e98aaf1736015c00381b5035636bc69a8e5b033a09842ab40078b2a2e6c0c287270e661cf400381c51a6a07f472d8d751b9209b42ab4aaf9ba614a46148031154f31747568ebc951321d46868c5d1a6a06ac277872703091dee0ed8abf07690cb6018832c8e4733e4294803106b642ec66e421d9ae22ff4614803103c213545cd8aaf0ef6079429b928b1b9a188472285dd154e13342cc859b0e7e1b5420b81230262047c11d823507f231f43918daf1b2e34d410e871321851dee5578bfd185200c43b8835b1ba20eac66e877b0e0e078426a80d3014231740428dcd1966354443a88890316075c6e98dc91a6a080c5444aaf97fa30a43b8835b19f22abc6e8835586aa373255fcad10f990d5624381e109aa0d546e78cad0e4e1cf40698c5d10ea33446598dd31aa222242ca8dc903fa07121aac62103c2135429591231aa2034c20b8c5d07e23aec1aa4aaf99f22ff41d586850c6206a4549cd3501a63aec62e47718ee235c2501c5491f9d0cb6732832c8ee301f46148a93140618040f084d51b9a188c30d8dd30ee20f7c20947718b22373c2a08bfd0ee2372c7388cf90c62438c94387268ee316442a08fb3250e1dc2553c13d1c8a08fc2668f47233d121e0428083090e3542549c1e109aa40ea4fcc3ab1b9a1cde1ba8dca86ab374c1568d34851b2ff467c8631035214ac7a98d3483c30d540f08d712026083a0f0c28d06aa2a9c6b889f909823d8403e8601052637440f08a931aa2) (ReplayFast.packedGroup 6 0x6a40cc419d9aea06740868f9087c32ecc2564153820a107408d846d069a1dfc3c6871f07c2054a306c2cb059a2592215c42b1a4117a60be90db0251130e25984c2844b0a2c33d82251f3e35aa2b6c5e90c19130e37a914083770a0c555856d00e2201c39d81ba8677130c19d4741851e0b9c63387568e733c0c4cd46ef98421bbc6c5468f864a12d43474737978e472a391cba917720eac5a646ff980a2ef41d58c0c8ddf0eac6be469583562f82347c34d0fed122e565892088eb0d3423a84d3020a19ac24590268c6318c492b463b8dfa25aa2e5c4b70b9517ae2f589e68c0f181c4f2413f823e18ec00c813e8c77047c09f90df0016005c02b81e08c6719142b1463194ea1fca30bd0292271185637e89768bdb17b44f14607925e01544f1425f84be301a2f6c92f023227120b0c4b51c49024e08f86b705de0a6c0b08093207d17ae4e481191265029e1ce80a70b59172e25c89c08b2b1ef466245899542248a2c3c0711375098660e80d3188901ce13080728ab311cc4b845578dbe07da2a3c4cb1fb1148e18f83211de90fbe1f787928a3713348bb44f5899a0d161a2813c89df059c09e449f823e467a243c5d3198d0d160a2811f02dd0a762988fb500cf153c14e806706890fe639c8ff880bb0d6c20d405980b201721b7c68f0d2a4a141b7807c87bf0c2410a43d1893a3a021e4c49d20a10dde24f908c868b0194761431b8aaa371c0d080131ef63842158c16722f10a365b28b8704962df2136ce6b0b71098e70d8d3084b3108461f421d8266167c0e2421187560cb204ac7930d8602520fdc7c70fda07520fbc2ab105507d621d907683c3402471c41cda01205920e2c13921ce00220c9c1350eb10616158863b045505d61b9834682e702b486b415d81222f920add07706e62012097c48f00f9022e0ac816e80f30d6c20a404f8a463054871402b86b60d12004c139026612b2003cd710056002400381e500f1001e0158d710012001c67c804f01162ff46868d350356373c74883811b99022e67c85970c2a01ac0d48631051a34d42a48ebb0115013e67c8dcd001200ac6b88007074a2e6c1e283cb0792372c614804f1aa2065c8878184809f165c0ed87cd0d6e04ba004cdcd005635c40ad8bfd1a1a34d40ae80071ba200246e7804f18520e9430d817302ea31746a8808303ee3c043a287051cc600c439b807c82eb075c108417387e238ca0adcdcd0012373c0b98d35000e35c40158dd1009e30a43918d710056001c6e880091b9e013c614802902ba0e945cd8f7504da354473187030dde1dd43dd851b03ea372c6e483b70786056c43e4173800e35c40158dd10012373c0278c2919be1c8a0aec0091b9e00ac67c815d0c6206ac51f415d800e35c40158dd10012373c0278c29005e0e9491f872f0e0a065c0508d510102020c7088c5d1b9a186c7ba8a190aa2411a027c04f19f2078c03ccf090421013e0278bfd1a1a34d40d58d0d1a6a151403c8d510b263a2c62e8057032644fa027c3a5195a1cbc3bc851b1b960f1c6e640099ba200ac6b880070c3215240278d3502ea30a40e281731f9e00246b8802b0a6207846a880850b26152430c8fcf06b6161c00383a5173600a40d68e631b5e1c0c380868f0eea1cf466e87c9038e3c046e58c5d052607d41bb8dc9051e0a2c0ae82f282e735c4015804f1a6a05d430c817303e208420b9c04f1a6a071467c81a917fa001c6b8802b02ea30a40178b9f0a9218641d28e37039a317470f80830b120284297870302e6372a0e6ce370732015c50c8091042a031c1ec830920b507160038d710056013c69a81751852152430c8dd1038a33e42988fcf03c235440e6800997fa00241bd83d6839b001c1d28029039a1c0c73141e183ae168c30341cd86b61dd466e8dcb06e637320e2c0071ae200ac0278d3502ea30a42a486191ba20e94017923f0e5e1c140cb80a11aa2020c71b8c5d03270fc46e641758a9218646e887df19f201e46a8859302ea06a45fe85cb18ba1f243a0819302e700dc0b941758fbe33e403c8d510a46152430c817518ba13bc39390e3030a2ff40c9cdcb06f63a720bac0791aa21f7c67c8619032636bc0ba85cb17f905d666a87270e6605d20c9c21506120c6a0bac051196622246e481f5049a064a03cc5a301c1013e01585491ae218640038b9b1b8e0684009806700ca3b0c2988f7b1c22084405681f0805735c4015804f03ca37343108210809f33e40158007074a05d46e7851d039a35440278d35035601e46148087832e443c5f9404f805607845fe8dd30b2a021c6b88007074a24d40da8daf219e30a424381970e021cf475e81c518ba07f40278d7483c3001c1d28cad0e5e1c143bc81970a3607820e6ccf902ea021c0e6802a83c3372c1e78c28839b33e46e78007074a43d473c8c29010200bc65080a082eb33e4043802b1ae2187c10841739cba3f42043c02b1ba635c400383a503ce076c2e78c291aa2121c2ca81970e061c0472e873d038a3af493181fd18ba372475d8dcf0a3a2fcc0da8ea51b5d00f62658f8a8057374c6e885911ae2001c1d2802b1b9e150430185b90fba1f8439e87b50eea05cc0438bfd007a34d40ba8d5124c63af464f85ed18ba02141ef8057227e30a20bace3f03ae14ec29e89351baa372c0d78e831b5e08e463e403d807a062c6a88ebd1992))))) (q (q (q (q (ReplayFast.packedGroup 6 0x58c8f1830b08b2117c0c892150ada059c064830b0322047c0b191e3225a44044c5886712ee063c170915f133a0b5c20b8d368adb0a242b6898d22e227922b6c7c90f9a15a441d8965130a15b48af898286130c24498830917a2190426c87bf019e1f544c5430986120274499830917a245443e18791013a247c49586451f922462184c309126626344ed86bb12f10c265e891510f961c443df80cf0966445c184891f125e0cc68b8891886130c244b289852442466c7f54309a12e0bd4503833106121f340c84755959229143c28aec8ea716cc5df91608d133a140ea462d904e25ca094c62d08c60d5c094462d9c460ff425481cc8c2f19c424087548bcf179c81142838506261a2f3c41f19be3e4a0d9ccff1b7a06cc60544419e5a209a186c0c9041a0c32198c0c9225d0c26064922c834f321c64181a719550c0e6b082991a890a2625884af138103864e389d9137615ac60140c98192000c181928d19350326064820d01c2059c8a440e1851e0384184894a81c30c2406480e109aa05b426090f720ae1afc09782690e8e033414489f313de2bc44f889f513d202fc1928bc485131f644a440e192320a240708331128a0a244a490b10f7e3b3c49c433194b629a453390b10f7e48645274309851e185c064862d1262032418486170c5a179c0b6827d02363f7c22091cb0bc617e419889d08c5b179c0b6820d01c218b414481fe8c5b02747ef45e7860a083407080ad0bce173c46481ef028e2f6c1b04441938e25dc4c5877b088225c20a9c15321a5185e88b80c883ff247448f818f03fd06ee0c781ba86130a24070827d061117ae4ce809d12410c264ce892112f619ac3a9896681930a3c064816b01920c24174910101c226740b38e0108ca40fc89682e51ece1ba43598d29224208ac8ec4309819205ac2f580c902ce0b940708309032229845358a5905ae0ba464b45eb819205ac06490710bd60b9413e8939128a1f7c4a145eb819205ac184c0c922020bd43e480c9220241c40b391e30ad217ac0359149060640fc700845908c6119418488750dd10c261848dea8bd7059c2f58303207e3804664845908be118c2328c091816105c9188c5b01864a022f5cd851b1242745f84309a3ba1632064c2890612262c064826906120384247c9e7133a24c490089de861303241348309131209f44c6898708e613743e187c512721e447d085691f0e183c360861686130324134827d061224b44978919126615a43164309819203e4070827d05ea123c79587ff00fa0c14184809d1332251440c82d917d1123e7ef866b08e6042c2598e210f9a426431f89471cd245f2085c4730fea267a064c0c91316032449880c913c6038434480c913be267416c848f129201f42c3858d0fee26ea064c10b123e042c3448119131209f44c689850fa6260406487ff100203ac7d1410b8d12042c335827d125a24cc3e9892b0fe2444c07587ff218240e2085c119100a0b64082866b04fa1f4c8f1880701d61fcc20e846f222617ac4f0894b13ca132c0568fd31f4a15a44de84a900e240dc085840113a51fce4eb89d5128627042b48fd300fa16348d187f28fa705b418489d513ba25143e989e0900f0464402866b04fa1ffc2f589c1203e2bea402c66b01c209f44028a25144e28a4511816d21e203ac3ff8a131441201608c80e104fa267c4cb89991326444c0b680eb0ffd1a2607086890c8213545e884d90f7e033c4ce898b20de24c2344c0e104fa13545e88689131226348a887c30f2203244c246898cd61a2440287f5126520163fa892b0fbf12cc335864511411a263ef91510f861e4457d8a650d111f7e53587df16191fde2b587f397fe0c0c5f647e1a30a36623efc4730ad23efc26e47d38c8a15a46c78fe11b1107fe69187d31b8e35d46a28d8d03fe313a316c4b30c59038686280e08fb304644a040e1a31e03822accbf1214633b223ac3c5111d0c4605e847485733da482240e181c2156442d82e081c30b8c14485590572038418842b9861225144b9892d0572261a3e3ca4b1656046459945598f8e1562277cc330d8230da170c16723c63d24231845f08b23d2c17090011e2a4a0405184ee8f8f059c068455985121f1c4c687c712663bb433487d9150e29642ac8a7c8fb33bb413e897913ce19ac3a947c7851e1f1a15cc18f05ba02ec68b8d75188d03861848303024a1adc8cc82b910e2072c07047cd896643ec3e647c78fb2252448c8937127202743e347d9824a46641178a990fb2259448f898b130202ec04e874b013621c23ecd19904620b8c259827d0fbe411422b86650b422f448a887bf0f86033c3c887d9013a2bec49547dfa33208bc17a91d1222a21c45e8913709b21efc3e180cf0f221f343ecc9310fab1bdc4bb47cd9f761f2646289c48f8f0b740e046698cd2281a096d00102591ef61448d528f772ac4580897115b11ed672f86ea8f1b0a0c6b4477f904e25e23bdc977129237f44c540c9927226342b480c88eeb15a41418dbc849b093445044f1817e13c23b8c0bf01b51d766ec82971ab11d663018d828a0705fc27f81790a22198c121435d8a060d7445c430d85d20c3230bcfa71ae10a6e14d861718c500060d580008eaf20345d645238a4638321aac51706a9056e0ad8e708e7705f469646f58b46318200ad115002909be1378fb48333) (ReplayFast.packedGroup 6 0x25843228c850cd6093465a418d84463dec0c689611236088c0a6809d051e254c0e0894f05ba2532147c30b129d088e4a8818d123605344b0814f129906360a6843b12b6380c3e5876d031a088c1478a0113fe3a6449a428f829a10ec80e895a831b088c4a98eed029a10ec147895b123606344a8894f05923fda111c28b0446254c173818c8447088c0a6843b12b6380c3e5876d1fca258c134c2bf1edd088e7bd895084271aac329416b88d612bc3a94153902e193a0a6c15312a625741cb816b123605347bd8308829b25740a9895302d6246c1cb928f0426254415f814c842725740a9895302d6246c11190410cde11fc9478829105a3f044a68f7523ca02ec13e8c4f1f96084a111c15312a6253c185896082d713041cb830723d605a44a8894f22d238f44ad896117464a0a0a9c95d072e088c354826912b612dc0b68a91253a05ac78287bd12364a3c4b0894f09a6046408d82d90cd6255c200815312b1088e4ae84c102da17444a8418d92a610ec0c642118c7e1b04111420f821e254c08f84c7084203e404f8145061a18fc5e48e691cce123418e8eab008a115c15e86ab04220bc435a896300fe0074824905f004a0cec030873504f608b449a820f1f32254415f82cd0ffa2f9a186c95306262f2408f80f9098e051415e84211d561aac18689628627254c32f8963057a0c36186895c861f43a47518e92861b12cc85887c11df23c5c4a8430b8d8e2532184c9510dfa2532183c16905de0a6a17ac0ad0b890b8e262865a85c305f487942b1981606a469f42659afe1d646c0422989363ae2108c6b3197507fe33889fc834f148410840e1898a1932064c0c91fca03820c8c8ad112504be1328242819303847f9812f02da038426490eb0192133474685ab223a20847ef8931103e24bc72184868193064409780e10192000c264830718fe2a120c8c12f013a262c097809d01c20324862800309920b24429814909aa2f4414487bb1fee1d52097c0e11fe6032418992910322133474681e5034d042e76088ad191d0386064810b1b3e0382085c12f01c20b94499810b04520382085c12f01c20b94496812f0216038417282e7238607fc2f18927125e111c3f2410b82160384172812f12610a0e054925483ff132c07080c905ce470c7cd8bc7095607fa097c12f05063bb407080c905ce319c7cd885b133225cc545894500fa0b6c40c8c00850704bc08589de825f042c09780e10192279c77682e70452470c7cd897910d6267c24e84ab0e6e0b6c3a08dd903fe4282097c0e101920b9c114812f23863e6c24e84ab0e6e07fc17391c30bc63bb476c87bf0f8a033c7d083af200e1ce20ffd0d9087603240568a99046e3ec434c848123223a442af412f81c2042c7bd899d1db21efc067882712ed042e09789e101c20b94085812f013a24ca097c12f0cfe03841728fdf01c208a4097810b08e612cc04e91510f823be40ff82e505ea1f2449389210b661aa4362863f0c8a0e4c49541ff9ef60382097c0e1050603840ff82e5125a038408581ff1ef619fc5e880ad13322754354812f0e3a18b2097c645096e132c2b98ef9025d07fe07081ff050703e405692331d9907fe0708f7b03fd08a6064905883ff0384172810b015a02740ff86a9125611cc8a887c11df215cc25984cb0c8a04be09790a883ff042c33f80e105ca17aa097c42d0d8a03ac19185ab0a85042e07080c91aa5038608580e1019221bc4c48f0502da262c8608191025e25fc2b4858d1add0386085816b021607fc070421f8762466c21740e1819221bc782816d09aa09a48608191025e1d1c2c685ed0eea161c07041ff821605b47d284ab0952129450380ad09823c140648269061e0c4c5488efd0802115c37185571dae07941ae88c6821707fc4c3810b03fe0324158892d12e602ec4b980c90562087c4db894500e2063c03e8bcb1aea2f8210fc97310b621642409251252a2514066883683ff07fc4c680c902160ac40ff891f096610ec7768985107225ec41d896505b6209c3f480cf13061efc92884d712fd07fe0ff80c9056224cc085843b03fe276c257821e83ff042c2598eed08760324158821f123a248416b82830452246403e8af103fe0c1c6004229923a08a40c78918850724740648e97032224bc0c78229124a01f4578856b17c23ed460542299042207c2409251252a03347168c40843f3bb410f82d91fee41bc3f3885710aa033c4e587bf24a22a6c4da421f8f0a259a0c8c0c903220c4a085c28320e2042a106c0ad06122a62085c283041a042c247898a841b03e40648491098e108409291990d6e0b8c91387ed21b208a411385bd03963cc4343812d0cc2087c901410b850641c4085898702160a0c4968fdf015a03e40748ed3133226dc837871f0f222aac4a2410b821611cc14184c70192247c4c6809d22a225943df80cf104e25ec1719227191648b2085c0c9021624cc2598331125e08343c68918821711cc14182f5013a03e48e891170ffe042c3e684b30f0a24da141c2e113be0b8406485030ada059c88082e9061a3ce48f1903f061644b422c845f08c604340c8921500ea13cc8af841723ba16341418d2b1b7206c45fb456d85c22f444f089d5130e24b432289730dee1c7c3c88fc912890c262e7837685c303242818bd105ea0c240b39101023e0ba41868f39225a)) (q (ReplayFast.packedGroup 6 0x5b609a80e391920422064c1ed021102e635890fc816b000c0d2801300c20782056d1df021101ee929810880ef13040b4912a804713dc8ad40198ec61dac0678f2724d20542008c00302fa436a001c01110d6000c419885b0032000c263906d235611a418e80230d6e2f24421863f057e130a011c1c1109500660e0884b0382000c419801902de0154410401f815a042200cc1770022245c001831d064246ac4198469121a12cc5e4863f0382239c8a887c11df23c5c46d81250d6e22c2008c0e300070044001817709a2219a008c02300f6004400c84c10b6a01dc27e8505016a05dc2c2801f0a1e000c331831d1bea30446f48dd506be23cc15f924d11a1007e001801f038223a200fc1c1003e05dc5e088e6803f01ec05c801f01922104085c5cf021103260e088e0803f007c05c850f02ee13f400186630a1623842ec80c9114e37e200fc07b0046007c20087d0817313f41d280b500f605dc01181c1017248c477d40b982ee239c47188df04e6239205ac07b10ba008a03dc00302ee008c19081c100f602d405c88e911ce238c47086450aea237c3d68003038202e4474817711ce238c32280b511c2143c27e86630a1617647a288e4817320d4001886b0172064405a807b0216270432284730046454408b87c1117e3be4327879711a5042e05c81910006008c190810b2136134403d821308e613643e187910f823be412a924f02da15d446a841f118105b6468841f1179042e0b680b983d202e42f18177000613f405a807b032211cc109850f0cc6008c8fd820f1206042c43d84d91bde1f041f88ef90afa193c46c420f88e645443e587c50eda3e849308b05200e234c7bd88be83d302e42f1807b032211cc05a8003122a23fc8b087c51f4240ac44d40b980f6064423982130006224c26c87cb0eda02e4456929b160a232a05cc177000601ec109819108e613643e5876d0f823be427e80b50a161764287866303d2240c4e08ac7160a23547bd80b883d3224c456847309b21f0477c831d0c8a193c6f48df903d21f3c46941e9912602c41d5926a832302d403d81770006241448b88fd08d607a448991610f821f1477c8fa1158e401c46d85e30f9e06420f4c07b02ee24142358003122e008c19091510f961c440b68893213602c447890bd113105b62fc8022816b008c18f8f3d0a1613f4001820f0bb616ac0bb824d02da02d40f48912816b143c0bb84fd0006198c2828585016a37d20b6c00300f6084c08581e902da46dc13a4213800612bc259890683d301ec0bb80030c8223c43d7889880f707a403d820f8426042203dc1770006083c486807b0a1e13f433181e90a16176c126858d09da37d2107c20f03d107f67b6810883d305dc0018901121a01ec28784fd0cc623e40f48023063a37a41928def080e23b20f4c8f902ee2434001807b1222143c27e86630a1624242ec8f4482db000c2b382748217000c0bb843d1225041e6a28d8d03fa35da057c11f02d24172001c6ab08460c8426684ad022a34748c180af000604240858269020d042e410883502161efc067882723ea2332085c17720ce380c482410782ee041c48640af8006008c42e8d1d02da22b405782150022006403b844a815f008c42e84bf0d561b5c28584fd1a3a007c2ee84230642079c0048c9a803f008c287831f09fa3b740858e3a800702bc00f8003015e43ac7f980c902ee008c190850b063e13f43ad85dd03d222b41ff83fd0dc2120c94b416d897e16d2057d0eb0aed007e01180110a16007c27e80c902da2a4420085dd015e3d5c82e428997de0d7c6bd42238b9a0422107c023063e3cf20bbc1770aee0704425802302ee102442d8321106a347443584b30b161eb416682bf245e213a0bbc20f029205dc35e82a482ef083c0e0884b10c621ac94f885b1db21f2c3e2876d1f4219bc0bb8223108505de0bb8f350ea22142107c1c11096218c084850b09fa20847f2886b041e21442ec85b30512374415f924d10850a2643588631096208410788510b6613f428585d902de20d445680bb1871083e056820f10b616bc334884284d3175c109c0ad04250936011831d0642132c05690fe8447498441a421389961c620f7c1ef0211083e011831d064249ca0f8c28909b507760ee82b283830324084418d8796385a0a6c1f10211045e23988a92161042641481c112c604244a9818d029a045c4ad846b1c061f043e18ef90f22083c4b086450c9e493c4a88e59129d083e0a6811712b6380c3e5876d0382258c0848953031a083c4a78213057e49c44a842138212254c772894c841f053408b895b1c061f2c3b688290382258c0848953031a39641348950822f045c21d8960822f131c0e089630212254c0a6867f21621f2c3b6820f129e2e8c93d82ff12a20b2408b80e8841f04240c6814d09aa083a0e0c18d023e053426686ab1a3a20a40e0895b0842084c6ff896112be11cc26e87c51f42088c36c85ab0e7e183c21b856712a9088e0e0865f12b507060c682230382257a111c8291a3a3c420e0c14d031a04242668e030f8a3e843e5876d12a63a3435585ab0c163ea42f1894f129a41f43c38ffc82cf1aac26680eb0fb618fc36a4109831a0424875896282130534259818d02ce0b9479c82e9129e11642328109207e0a6c8de8951143a08ac359863520e21bac817895b210a) (ReplayFast.packedGroup 6 0x1b0465945bf938e10bc3d28fad234e27422d6c4c102d238f44d680a7134616b42df885d134916fe2df80af0136121485789a08b7f05a408f8cbf134d16f608f8169197d16b64d780a722fd16562ca8e271359162e04f80248aef38c43cd891c881f07044d640a79e9a11f423b84570d7e4aa4207801f0aee042c053820d094e0e6c1eb80490f621c5c8c8814d0c4a07547bd86e505223df4121457594c629dc15f8a6c858706ac161452796d22dac3608b64887f128c250843f0a4e2e4a02bc32524ea1462008c05700210b8e1718c0884130b94104452d818a125a269c0f501e20092257c09f0521127e110829086270e642e38312892f03c407a801088e302240308024887f2ec425642838a920a0a1d1c3ed074510d606787bf0e421e7c8b0843f1ffd108e2cf907a881338442d2425d84ae097473e8bd908790c3e33d827a81ef03dc21082dd03c2018c24741bf8d6206fa17cc5170a8a06c42b742e39896034c60f42598a423a9a105c33b02bd04b6204825881ff08fc11a812681e73bbc1ca406781fe07044d580f313ca019c26089dd025a266c2c58ed8825b019c26380f304162792033c067025a2772033c0f313ca07044d58067125e05a403b8e3d1ef203ac4f189890502444c547412d85c60be44c48f7b133607044d58975059a04b217cc0f3038226ac4f280ff12ea3b943b58f271db104b60e089ab01e6279425980ff210604b483c42e3938a07044d580ff0fca1f2c3b682e313123b944ba42e3838226ac4e287e50f961db4033892f01fe0b8c5518eae85c7019c49782f1021e01fc26a80ff09460b8c82540f381e61d6a171d121172103ce07f8067125e059c4ee81c1135603cc4e287e50f961db426682e31336318c0ed897516e23b94551898885c703fc033892f02ce27740e089ab01e616b44e240f380ce24bc0b389dd099a1aac08f885f089e007c28584d70c7e03ac3ed89d7092e0b8c07b80f3086a0e6c1ce82bd0abe0cec1874167899245fa096c63f08d611c44eb8f2f137102ae08f80ab1c1503fe033892f023e04b40b386ab01f2197c07f8ed51f19059e0e0812d098e019c497811f1356279415f899b01f21adc177850f0ec104b64eb8067125e0be44f2842302d2277470187cb0eda1aac24f81670026006c096899b03823f944f189ab12ea0b342fb8946825b0bbc096449f80ce24bc266811f0ad9059e033892f038226ac211816913ba380c3e5876d095e047c42f897502ce13d404d926b016207341788989160a3f944f1416780ce24bc211816902ce2772211c067125e133408f885f015a150c24f8141138a45fc04d8041096a277495281e085f307044d582bf1336082e0e089ab1ef626244ba82d113ae082c4f190d50c8a3872105c06724e224ba033c1c1084627944d5897505aa02ec03382bf13363dec4c486f70e421d2436389e30cde3f042f1820b128d019e4ba80bb13560b5421189e505f2019c4f182810dfa16f217cc2f91bc61d8c08d80cf133640f426940678aea2774820847f0cde26ac13e852d0d3e251c10a88ef04fe2dc45f3898900ce06b468a45bd89a6266a00cc2d50176006417e45758382108c4f284d5029226ac0b786070876275c70187bf019e16bc4cd8f7b23fd108e35584cd0846197427686d88847217c2de875b0b2e0af435584230bfa25d44e7879b0aea27141c8904316b2041408a811b13120d3c4cd45bd90be10dc3ad45ad8fca162e3e5876d1d41077626686551c2904260ee810885c70b8c084400380060422070c0e102110b8617081088b0f20bc084420d841a04222c2d10d021111d623a8108825b04b408440a7814e0422264c4c9021107ee0fd8108888f111c084443d887a042221bc437021115de2d681088aeb44a4084456da1b204222a1cfa502110e4e1c981088a272294084450f8fda042207fc0ff02110d861b081088a172a64084428f851e0422282c5c30211140e2e0810883cb079408441e383c604220f3c1e7021102a6054810883bf077c08441d783ae04220edc1db021107660ec81088397072c08440a38146042227ec5bf021107ce0f9810889e7175408444ed8ba6042226ec5c9021106260c4810883d707ac08441c983920422227c44f0211135e2eb810885eb0bd408444d39ef62622141c5a304e9000e001828281c3000c07042e180060b82094c00302511346001915e8573000c15c412d800604b2112c0030449131600185e88987000c8b1448f80064a020f0c00303c1073600181cc891b000c6514487800619da223c0030e7510f60018cee886f000c243442380061ab2204c0030cd90ebe00186f4828f000c0a34397800621da1c9c00315190e36001880886bb000c7de433b80064022198c00324fd0c86001921e863f000c925431d80063c82189c00307190c3600191a08617000c401430980061b32183c0031fdd0ba600190b485cf000c7e542e580063c6a16ec0031e810b660018ee2857b000c7b442a5800639ba14dc0031c550a3e0018e0884eb000c28940258006009210fc78b0ae6087a0d9c1b304ea06d40db8bfa84eb3cec67b42699ace361c0d78d1e84ab262457285b315b9093600184672502055471440ab814a02ac109c00320123802107d11d021107b60bd817f10ca20e40878fc483d319ec0bd817f05e2043c13d41918d6e43f20bbc6210299))) (q (q (ReplayFast.packedGroup 6 0x44c184847f0cde1a7c70c831d0f2607dc83d421d8086087411f9232843b087423f866f0d3e008483d8ee7118509de010849d07ba41ea10ec23b008507fe23f804302262ecc56181ff04762ecc23f804302262b0c0ff85970042087412ec655150508760f581fb847a07ea104c5c10277168c2cb80c88087082402186a7004208747cd907b05b23a4450181f301920aa4122813b026a38f210ec20900861a9c01086b70d6a087423f849d09c638f435a86b70946082402191bb0d4e409408980210dbe0c1412e8277051909761828a8311ba09745d5854a85b3008483d8e551d22280c27c85c0851b170417985311e4509de0ab85c10a9614c4246421da3863a4450185c0841346ec0108209093a0f7c71e42099d4a3e6a0adc01f07b5010e8dd86a7022600842c0838d1d4a19bc01086a70b0215ec089831d071a12340ad847f204a386454181ef008643020adce37075e0244768404380421a9c089831d237616041c68305042a15ec246847f204a3864541866f041203240ad8043011e0dbc834821c841302341d74113804211fc0bf817902fa044c70c92591506053410490c1026a0912104cf05108e49640898e190cb2064431f883f02fa05fc43485cb057e35446cb82a320f1044e0be8179004211fc368811301c603240c68a82822700847828214804319bc23f885d0982488c8208e3d1ec2082400b850700420d6413b861b0c4641ec374901b1cbe225c089427782fa05e401080170cde03240b6917b0922397c14581128413082423f8f052082488c13b831f0d4e195c179814684131adc87e866f0ac217d42f882e504120b64353427785160b9a12cc435015d092e00f80ae838f03e428541ad814e019a0d3c11b099e12cc1f586a90f7e1e048a8871d0885062e0f18421011e1c5c0c581e50842128424c83db0e4627020c5c1e5031608cc2e9418b9772128424c8421011e1c5c0f183db094a128c0d3818b16de0aec46b823f0db206b404281c70b262e3c5bf85cd1bad071e11f818b16de00c41d581c7173506b6210808f0e2e06b20d3c24b0ba6128424c8421011e1c5c0f183db094a128c0eb8b6f057608fc36c81a7035b2d145a18b3f0b920a6417b41a7894612940eb82bb16de117422f858704ee128424c8421011e1c5c1ed86d9034e06b45c785f3171106b622e845f04ee00c41d581c7051a2baa0d3c4a3094a075c15d8421011e1c5c2c38b6f09321b640d380850b9e149c0d680290b9a071c12c8aa5170d09660148499094a075c5b7808f06be071c21f8b91172e188c501424b8ba6128424c8421011e1c5c0f183db094608fc36c85870b5208fc210808f0e2e129425181d716de0aec0d38329064a092c0e38b3f0b920a64581424b88ba117c13b808f170e2df45b2824b1ec5071e0428e630e021c1c39e86f9038e096414c86c1170516a611f806b01d6117422f82770842023c38b8b8f16fe2e9c5b38b890bba1b04125855d13921e9c573458783c6129424c8ce48a9f129424c8142811f070424c808f084241dc2508b7903c6161c10a41ad94862ce2047cb79031207042ea8233047e08e4047835b02f21294251845d08be12640f181d703ca2dbc15d86d90b86153c13b81a7172a2e2c5c08b4916d20a641258ad314b622d40d68381166d153e2a788b70b51069e2ed8b8f034e2d0a2edc45d08be09dc2ed85eb0d8217cc0d38b3f0bda2cf22f9cb7f16ce17b614c824b15b517ae5d381a71695176e5a081a71711170e2ea823f094612640f286d9094a08cc0eb82bb16de078c11c808f06b617ac2ed85c28bd7116c22983890baa17a602d8faa8bb71174229869d0bb617740d38b4b167e2d045a385c905321a0458745dd88ba117c13b84530d3a2e9c5c48b7f16ce2e94360824b0d022bca2edc45d08a61a745c78b99170e2e4c5a18b6507561a040d78a7a8b87175411c8b8b04662e045b4824b08ba117c13b823f08a61a7459a8bb10b86297a2ebc1c1127917565bc85d383c6235a2e8c0a30049173e2e483ab0b9b2e9c3608b8e8b932d0c3608b4a834f02140d3408f82f21294250842508b6117422f849908a6070400f83db087a142c11c823f046617341c4869d011e17222e6c45d08be153c2bd85c984ee16545c645c799ee34143408cfe8b8b016403a45c3971606bc5b44435861a01da0bbc17703d50f96311861d03e50ec60db8b5e86273fa42f9831282a310bc80683b081830e4416a80c1086a0544526844d07c914468588f0b16090826288820888471ad421145c19102032201bc0371fa111c60bd8470850705f414145bf81723cfa236c17f0c6a09d210ec13904390d8e192846d0f121eac1b187ab0f2a1e947d68325096a389406991a68b5b2bc478744e78f260aba242c49d0c5d024e0b4916901261304242813f23462f32049c5bf012605a426084e708b238e405880af013601dc07585ad21521eac38780d88b5b1214053917f1379024e2df8169014e01dc0578041090a45a41a181c10b5a3e540b484c100ee03ac05385c121521ea440b80930c9e264a2e0c0a722fe27222dfc0a700ee05a426084e708b238e405890f722d203ac71e89d90b7e029c24284c102d238f487b85c122fe2ca22e0c0af013605a48b484c109ce116471c80b113b211a403b80eb0b9616fc5918b250722170438580d88b831e2c2b983b32206) (ReplayFast.packedGroup 6 0x369208bc1c1156d02ce0f781eb0a6e176203dc0b300f6264205ac2f105160c1a03dc96b09760b3408b807b016a024c4db84b31fe241e4234846b0a41045e03d820f137902d605a892480f701ec03340b580f6019c1078117016a26f208bc0b3132102d625d80b50b5e26da05ac009014e13544d840b3816a01ec05984d500ce0024053890a816701ec03384bb016626ec08b84ba816b0bbc35b900104b201ec25d806701663e6c4dd407b816a04fc24482ef04b2122405a82ef00f613d425d896b05a2180420d8dd880f713d425d80b5091225ac43c8125072e142c0b48237136e01ec4de84b3112a24fa05ac0b513210a46058844e827f02d40c888ce816b13d420a89b7001204fc2448167097602d415f89bc827f12ec14089ba816b02d42448415136e02bc03b80a30982047c149813f035f070445d413f96e2358c3448239019102d60e0853b091210544db8167098205a409f80af00ee01040048293035e180425d8f5107ea079c00281f7016a2a541488e270aea358a29dc489082a092c4db4415882a12ec27a82cb111626ea20acfe5137a12ec27a82cb09661052244c925097613d424489b7001226ec363896a891313d429d854d09121e1435d84b30abd122625d84f5091209fc529455f88762c9a2a6c53b097613d4169888b165212cc3c28aba8a7712ec27a82d31116153227ac97f035f12ec29d84f50c7606ba27ac55f124a05a427a455f9ef2249229dc9bd0ac213d42af853a8ac33f7400484d50992242a2afce41124914ee4db853b0f96419c4de854d9fca26ea29dc4f50e4a1c4406c809b038212ec0b78925137a3d548df899089eb07044db8601023e3fb4058853b137a1aac95384cd209626ec2f19067110a1f2c2d587111e4a036431f809b09ea03ac3d887db0abe46bc4da453b92d626dc25d8ed90f961db493081ae8a4f0afc003435d8a060d72286c14303ce326a218c4b70c8a10c225dc1c11341045e7bd89b724e2045c49282d30fce291c4d94117942e1adc33785611e0e178c41e89b2816716fc4de850d097626dc0598f7b0bf23cd422b866512fe42c43e187910502045c57d85218c7e16844da450d8b7e12ec4db8a3d1ef6285c2888a0a897726dc8fd85bf09763dec57344bba3f61b1c55e4413857e218456343bf894e3c921acc0a90ba1064e0e084d502dd02ce0c980b306b228dc3228a392162045c3e08a171df2193c7bd8a1e86b307042638193016603e40b78345003e44542098a1f057e32c2059c193016625fc0d789b721621f2c3b682bf241225aa0d7cf7b132102ce4db811f136612cc85881170f821f2c31f86450f161db493d80b315ee131c07c8bc9028a0c8c04d801f1c4a2bd2059c9b50d6e0bbc08f8421098e02cc34341938326446c4da89250c8a01dc0b480eb215215cc7bc8801249e25fa0c9c359024a1adc45880f9024a12ec0d78f3702820efc0c943598b7a287c2de80f91e8618fc15f83591476158c4f74507823e412c8d78fec894b070443c849f0bcd0dbe1b78d1482430494090447f85ca1a62227c11f0399110e0e08a4f14b20afc528443f99ea17d42f882e4886b1aac227442383820a4220ac2bf0ef90fae0d689c887bf0b547db43dd97661b8c39f82bc86bb17f41ae43058f9e0bbc1828c6285e707041794327893a0c9a1e5c39116b905d600f85431f020ddc29781748783049409a83c922ad0eee6198c7101a630320dcc6b70371040e22e827902050e761ce9238875f07ac1e580c88133048c04c4397823e150a160c51d03563aa205bc13d016e142a10dc21b0581071600f81c4871b07cc0648209011a16921b7c8831ad90d6642e800901260d640668a4118b90d66049885d06b20dbc05d877286df135408c80a712d90d662608f61012616b2194c4bf1d190c7e0178ffa842b070410a431d86b61ec2187c6c11a09008601088af061e1e0c5e9430f836e163a185c35f1ab50c261ad881485ef0bdc6c443058b460ae217bcd8b0c0636320fbc4ff0a1a17640fb42dda022076c0df41b1815a0b740d842e783aa384488842d9805e09b2010c8af036a0082141cf971e2d09de4cc89a9059a25ca12ec2bd0dd508760188521075639b20adc4cb02b507fe185830e83f70b24341836683ef05e40be80c88373386c3728597057906c609e8141228e0a6a0d7c4c1040d063609c873f078207120b9d2331ced057615e86e282770f1c0228f82822704d464140dd8d3e08f434b409581ba1c3c3e287e4808733fc66d81b117ad00860d781b9179d0026782800900420852004c4c1012a010c089847f09c62de4004815d027603240f9864b0cae0ba42e092770d860eec155415d812a002406481f3011a19bc7e0907b0d6a0752004c47f008619bc004823b0d3d0026021853b02260e343488b7908fe138c71e809500421964325800904ea3b9c2a4854d0a96185c2538717031a05741fe841502e60f6a0c6c0430d22044c29d864b012a38f45bc800904ea185c77386b7046a01f46b88bf10606199a004c5010d6a108c24684a9050600240f740958086008423f81f7012a063412e41f788fe19bc54e80430226008456b8a830c920e5a04ac47f0042010c13b81ff043a07ac04a81f70b3a07ea04ac59d15061aac04a8ff483ef08740f581ff04ee38f40898309248a07dc03e844a851b338c7ce8d1283ef)) (q (ReplayFast.packedGroup 6 0x178c94d41c78b9203ec4c980f3133e26643f287bf019e0a6c4cc85c923f6267421d899708d603ec4c987e50f8a3e843e0878b0e0225ec14586730b6612c42498495075a05ac1e9906509020842079c5c9038e24844cc80f3132e380c3e587110f7e033c0b7896723ea488408a809b233d071e4cc80fb13261724380897b107e1aac087811f099a3fb4332904b016202a41f983f10bfa1d2c0a28425051e012445a40f382be03cc0e3892101f203ec4c98f1d133a499c1e740f3838e24844cc80fb13262a6c3e0899720ca422407980eb0c7e092c7e185ab043e499c7f2899c849713340b78140838f266407d8993099a047c35581c7132e419484480f301d618fc0a28f2501361aea0e3c5c90e0225ec355850701f7092c49084c9133e007c17a8009133a0cb419180fb1c9e26541438997038e10d41bb4287896e1914237842d0f4a033c7d6836512cd03ee19685c905ea092c49084c9133e00244ce801f0c0220fc2d5850509e60ef41e282bd050e265407d8997096e191420187a50f52033c40b86c5092a0a6e8fa896681f710840e391c108ee03ec14d86511c0a0d5c1744287865a0f142d5832305ea092c49084c9133e00244ce801f017a0a1c4cb91c1066618fc3184287896e191420187a50f520a1c859432d85ea092c49084c9133e00244ce801f099636544cb832d0b5610d41ea84030a8e0e643d280eb132a0cf4830443585ea092c4908009133a102c20086fa865b007c2658e4f016e0f6c1eb899501d60e3c20580bd215248dc80b42f592ce092c2e48999124213244cf91fb133a10ec4cb8e030f7e033c0b791f5022a150a125c2f50496266217ac5c9023e132c1d2883f09aa1c044bd8fed01620bd44cf84b31db2027c93587bf01363eb40a280eb01f21a5407a89970d4a13443ed900b0102259c4ca86471ca20cb217acfed023e1aac21a850b2096339c11f82f48917135400481670992122a39ac50b0e4704f4390c11f02dd1c7e1af83888e33042c0334717841e019a380c701133212cc49d889512cd1c064cf89991fca26747a7888a8deb007c01546d7880e0d441c146d189020d4403d46bf86a20ff234ace8705e209da218c4b920a9104e1668412880711bc218418d82660632189c4030625196e35f85cc871b3dec1c641b7836e1d32181c3031ae113be2778c2888133dec204439d89960e720dcd00103710ae680082b88b1b064432d40b5808a1b42052c1e90169026605280988833135c63a435b86b61062241c35b09050d061ad8340868f0d6c1a3434386b60d0a1c5c35b0b1901ee1c5807a87070e0c03d4337866e01ea1ffc3ff00f5101e203807a86e70dcc03d437586ea01ea199c33300f50db61b6807a86d70dac03d436986d201ea2c1c58300f515e62bc807a866b0cd403d4339867201ea2bfc57f00f50df61be807a86f70dec03d4381870201ea1b8c37100f50dfe1bf807a86f30de403d447988f201ea1a9c35300f51206240807a8beb10dc74645f18dae3022021c04305630ac40db869485cb17d42f882e504491046208807a8817102c03d46059856181462f42a58222000c15246eb8cf2119a341c2330d610e1e1c3807b0d062faa36cc3c522a51b5e6f5835f1bc11b461e38e7e8d9b37c4606835f1bc913a626684e8880b101403d46bf93c20afc4cc46bb8b56207235ac18903e502de00f80b68a9b129c2fa845505d205bc2a68326891b1a6432b847f0be21232359c11f0a151ac609282ba84b70aa4122412f833e096c09746ad821e3b8421146558caa3b82272c4e500f50a261448d868d4f2f2c632835f18dd1a9626982a48d0735e41af8d7e87130e2403d46779ce2408483b440d881a01ea2dac5b500f511f60f985330c850ba617483fc80fb11f403e46718a8a06ac89a466d891e05ba334c0171fc5199e24e84ab0281199608f82f11fda412c26884271ac9198e5b78b9d052e2e420afd02100f503de08f80f702bd190e0f9915503d5169e0f283d6887f1a94321816a883741ec2f1843f083511ee08f86b718c622c42d3904708ae492415e40f7823e131c23d81410286022407b435186a201ea1e7c65f1ebe48445e483cf1f5d19867ea807a8cbb11f403d465b85de096213bc17b0016004c03081cc844f089c12241c1838209da0fdc1c103f516560e08594895f0704257449f8382127a12ac1c104a90d160e083448b1307042c44653838221b2045c1c101150b7e0e082de86cf07041b3464d83822272324c1c114e119060e088488c77070442246358382211a317c1c115c918b60e08a2a8c4b0704588461783822c52303c1c1134917e60e08a2c8bef07044d345f383822b7a2f6c1c1162d17ae0e08b188bcf070458f45dd83822c6a2edc1c1164117660e089ec8bab070453745d3838229ca2e8c1c11345173e0e089ae8b9b07044d445cb838225f22e4c1c1131d170e0e08ab88b7f070452845ad83822aca2d4c1c1156916960e089688b470704519458f838228c22c3c1c1142916060e08a2e8af707045044575838228d22b1c1c1124515860e08ae28abf070458e454d9166156a29dc10b014e007c1bb814d111a382c5ed830502df07040b74521847e051227ac48118d1023e210808f0e2d06c626381b089770e1c03d44899c0e318a095c12b05d63c4a20dd08700f504fe165813e882b14c413a413f8502) (ReplayFast.packedGroup 6 0x51e0aa8011021a125c14981b902aa05f4186814703e608cc0e44147823e004422f8463021a051c0aa817d061a0a4c0b1813704860852126c279000d090e0be82430896093c30d824c849f2f6c1fb424d9c461a22121c03b0bbe101c29141b9802205542ce9091023e058c09b817d061a06e20e4c48b1ae106e62ce9091021e0394232846308be116448781db030a06e20aac147002204340b6830d0742134a0a3c1c9049e090c0aa814d09ba05b40a34155823e05540b1824f03920044232846308be11640bc8047049a129c7b240c381862f0a0aac24f002211940aa83270dc9090e10a8242849f072409a830d02fe0a3a121c011021a047c1218135061a49740b14243839207ac11980c31ae10726008810d19ae05f412c830d01561e4c008810d021e0394232846308be116408f8163026e12b40c281b903923eac0eb82430c321ba2121c46308b2093c3508242849f0f3c1c441c982fa105c6e68dd9185e3674635829501a60304604803b0392123a0dcc17d1ae2112c6b08d7700760a54127848e81570044086810f01ca117c0dc817f01560554269839d030a02620dcc007002205b40558155023e132c1868263013206e46b08d77052a093e0e480c08373004422c922302da02ac0aa811f09960c3412782630132117c1ce81c903b603040dc83c906b60dd413cc605052a314c61280d317e9098e0b6845f0676012401d844b000e098c061c0c3050d098e34481db07920ada127c01102da02ac0aa830d021a093c26984cb001a429480c8621081a177c225424f802211640b680ab02aa0c34086846508c6117c024810b091e06e41ce8099081a144c2ef844b03ae188c121c6ad048506e6265801108ca118c22f8459023e0f5c1e88049073a0adc247868902f205320d4cd5d052a35ca095c583080e1b42081c5f10975030e13c87e0802303d400840639aae33845f18d1103521a12008c01100fe380409a811f026e018c07880c3018205b426884888023098c0dc807f1c0204d40b6811f026e03e403180c30182040c0488313213e032c008804d00c204ac206824f078207cc1f2861b1bcd093e20683b7068e06241b0852f0c3637cc5dd8ddf1a06350416182af049e3682095c1cb02da0f5c1ec83d114ba455c095822f0a7613dc297847f0b2a36ea131c07f0206178c13141b980fe380409a811f026e018c06180c109e606e2081c063023e01fc7008135026e030c073cc630181030e14980c31736039c1588bc281870a4c06181031aaa0a641588d9882072e84073c0910d11030e14982e10122039c061868881cf024407384c5045e0184081868885c30a5414b8d47056308cc0f5814d021608520b6c17f02fa40040608bc302da09e614b82951a8d05b60bf817d200203043f08bc281872e1414a8ba080c709e403f8063018603147008137026a33243528e01026a05ec0bc816d2002053410a80c10f1e208c30f82b084f301fc2968062830336fc6de86031b81018e07c8e01026e04d47eb807f023e107c031822f046e08cc0c0849707a60184229845d171a09e434d8594830307ac0a6817722a6187c66483d480c703e420f8e01026a3f5c03f806303020acc06091d9056603045e183fb0c4605dc11c9077047e332434c82e10b2a3e3c2f2838885c336d414b8d4c8303018c03f8e01083e10b43008137026a3f5c08f84970022075c668804d00c20b841fd861b0c46010c21a82f90302306c6188c350406000217cc04319fe33cc6808cdb17ae0be412783f8830306043938733088e37cc6fb82b51a81111e5fc8d3f040633ea21acc2b19fa377c5fc8dda85c302445d787b30d11018e03f8e01083e10b407c8137026a3f5c08f816d086a0adc15986b9092e004403080631aee0b840f99153072636141fd861d0c26156c1c442e19ac2062411c823f03be0b84223850907f615e41c28699127216548b94435818210d45e1848b9aee0a546b04435818202443448d771ac20a545cd442da13e01fa20fcfd7082e0fce10a8d8487ab0f3c25d43d38122139c34443cf87f617c21dec60d05fd0eb6206821486cb1014660435790ba019a19ec35300d1013e038804e865b07ec32686048643017420b848106a2123a17bc2f70c4e019a17ac35300b201ea172d22701810a6e20f80c0852301642ef426584ca18a4033428f943a0a1e15980c08497160c0334225813602a4051829124d5083e26380f90289071e25b906281f747d491081151a6503ce10a8c9a818308944ce85c901f603044c9899901e6019c107899f038e47ec3598920844b03044c985c901f61c044bd80f300ce20fc17282250a2641ea060c0c1133e03cc38b40c181f61724380897b018224847d485c901f62664060892101e6019c380897b014a26740e38fed016248cc04d874a838f03ec4cc80eb01f23fac4cb40c181f626642e491fb133a172407d870112f619cc0a4899901e6019c41f82e5044a259c190907b0c96195c14580c1091a1a7c2a6899481f703cc03384d50126029c0e3892081e720fc07d899301e61304245899f0b66092c490811f00ee02bc0b4856d01e2028c1ac81e112ce03147b8424b81e6135407d81c793260464004899c81e703ec4c980f3132a0e444cc84b109b61efc7d68b5d12cd03ce2e4870112f603ec4c98999096203cc4cf81c71242136c3e28fa1200e)))) (q (q (q (ReplayFast.packedGroup 6 0x13e419f81d5212202b4094816e8187078c47584c7030a0304042808102da186c03783fb0052011409d80a302aa030c27d851501f2091c9508121095e07240b7412182da084c0a08667024207ec1248f8919fa377c69d81991801072626881c8830b078c30d80811c35050e09284c7040e07d40a1408183c6188403780290102131c047834306820534006804909f214e412d81d4810302140f1806f0c3602040148185011e055429c843b197e04d4444816f048e3fb42114185828a012407c834280df078c0428029003e0f141e183b708ea0f9430d818500de02062558125023e1932037c01f02862224475801f028a0c74014814d074a06f409182ab0d1202040fe806f046601c410e423398e631c41368c12843b1b4c06984ef129507f65de8bd7181a0b646074185803e07f40c28143028a07d6121816e830b12ac092811f11d606120f1c0850052017410a8474837b2d3459d80d316a1021601484c1010a14d41e2815500560d04057800d001e01241039233210205dc03c80e117aa193437340e181c217f42fa4123986231bc0698c0a810b13040428539063a05541038085063a14e40aa84c1028a048c91988d70052053403b882b03f619340ea8501037a002c01f81c7818e0cb20dec539068e00ac05380670cb221fc0cdcddd1bbe180c6ed4155808a1bd2042c0292382023c0a680850982055409281cb0d6e15b41a3834309ee0edc05384010bfe0f820aac14d02aa05d61a18341001a343a047c045003e0d0a042c02908ea07cc022802b068614e48e0402d880e019a014c02903ea00b202cc4850181012e17780c0807b21e4060402d805241dc29e804b005611e404786c90b4203e411a8059010a00b45ef840508220da40ba9211228600f20bac0f900ee168432886f102ea0854066844a82eb05e400281e302660bdc0848467054a03fe2ca8d68810b016429e804b0d9200a483b802b08f2138a02cc02920ee14f4025802b08f2168432886c9011e05e402c811f01fe083c00281e306b2028c0868353091e021408482f70c5631b2084c59f0aa209d2042c02920ee14f4025802b08f2016404781790b4203fc08f820f06b20d4c051848f021a078c00280f90d92050411a86f10cee3ad45ef808500fe1b8417b408583c61e740ac8471021209c41c280c10b2a24e45ee8443010a0b5c6a44059805241dc29e804b005611e42d0823502de48448e8803d8f3a078c64480c0805300a402c803d003e102c26b84bd08320ddc29083be807b00a402c8333007a0304191801f02ea02bc25e840b0bee173c2b1841d096e1aa4004840f0806191423787a5160e071a0bac01f015e029c03380c102ea252c49983e30012279a0bac01f015e12f420580c1057e05d44a1819b05fa0b3c48c419b8eca3be43b182bf0d52007c25b86cb0b560f641c791b1123105d6053801f015e002415f806702ea18cc30a893082eb24ac1f189d880b300a4053853d00960d1c02c843b0715016629e804b068e016432c865f005200f406088eb02aa05d45f680711296175c15f8d7082eb029c033856b0ace25220aac0a70429051e4a582bf0bad016629e804b068e4704014c1bd009614f401484f5007a0304047815502de10ec08f83470a1608e411f814702ae19bc02c4155809614f401484f5003e079421d8175027a08e411f8ebe80b31a741b584668053007c01e80c100b206f40f281d7009614f436483450a7a012c364808f02f208e411f823301f20d1c10e83d106ee22341ce814307361a940b7835302aa055c444806904de01ec22b863d04ea066c2ca8bfb1b52352c13080290532308a10ec53d009603e41a383ac837b007c02c8c9b02de047c285824302b2112a02cc8eb06ea012c03a808f06f2016429e81790d9206f41ec839b057906f60bc850505790616066832c807b06f40c286b7009614f4047801f0d92143c0928e0b007a455c25683b7248a0b8a0dec6b703ae1a0c28741858d6e23ac1ba818503c607940eb8377057608cc287418591d60dd40258075011e0de41bd82f50d6e023c287812522ae0f343708264814308542254085837a0612014c1bd17f600a404280a1030b0acc0608299052e364a050c0d3037a16ac04d81ef04c6096464e888918a1021601485ab037a026c0f78bfb010a087414340859b2206f41598da505460302014c5ab037a026c0a681ef010a2fec01481850182460406987450e0a02841d2824f18aa3294613888920ee453411991fc849f06148c087430ebe0b143608dc2830b16ac0de809b03de2fec0c28daf052e1b0413c421d911232920c2c5ab037a026c0a6808517f600a42c9821d030a36b46d3851f051e093c050428f8b5606f404d81ef0e0e1be40d78e0e850f034c62a4185852e16ac0de809b03de2fec0c282799b66098e0698c59111232a20c2c085052e164c10e85ab037a026c0a68bfb0a3e098c2dd83a5030a16ac0de809b03de2fec6d88ca71112034c62b4263852e164c042821d037a16ac04d81ef01a6098c62b8db11112329a131c08500521f8c38280a1074a16ac0de809b030a053212cc6c105320b1473a9180849f0e940c2d077046648720b1c51b0181039620880668023047c0dc8163026e05540be8011021a043c072845f030a392426942438372051c2be80c08393148c30d812883730554008810d092d) (ReplayFast.packedGroup 6 0x3e04084861b0c4605bc47582431bce1b340ac859102461a9c2dc87dd0e7a3af407481d701fe013c0fe808317790426000810b016e3e040ad81ef17b605bc177824281d3355c1858be2818735f45f8835f1b1102e616d82cf0b49017e085805e816b00a42d340ab83960302037c5491185017e02f83d680cb12cc3d785d680bf00a40f9404981d2030201fc59508460a32015c57900cd008e77886ab02ba02e43264001805600042088067080a0dcc1ba803f02d2033402f804908422ee40de8bb5016a180c0118bba8093017c0248001007e05a401584110052019417982150719019600080290056102c20884050982012402f86c3042a032202fc02b0002101401f8169019a1304208840b06ea0dc402f8065014101260158001080a00fc0b480cd09821044205837306ea0dc401480490a6a017c0328605089601bc1b3867b1eba482a037c2dd024a48a2032c349026a04cc0c68e670d9e3bda02fc421069206f2024c04908ba128c372404982d21304033804900be0494343405f842a0822024c19b1c3644ec1b340458af618b441285f8807f00ac1b88ef30001005677f80c0800300ac1b483710002108419b85a10876009c00a8231007e108c12f816d014607fa00ac00100560dc41ba836900920cdc19980270b42194421d80f91efe131c19a84210052124466c80450362005408882670cf63b6a022c491014605bc099848f0676042433d813302de124405192150b2a01140a5835900d2031483f40458d1236bc6e08d2f1a9a07e42214027a4221c84107400180de05bc00080b50a2a13e4051812900de0114024802b06d20dc401480271996320c5ad8ccf1966060c360872d0ebe0b1414981d519220a5c65b826705e5009e09481128003011401481f30002009c10a4001805201140f9812900de0124015837306d20dd41b884f700be180420380c30c3602ac06680ff077606f400081a11d6600fc0cf806504d63b6a094c539016a009c02fc029008a017a089c0c3042a011401481f302520912061c06f008a0124015837306ea00a42038027019a13e428a8539048a030c096811301fd04b6122812f025a186c0c1873102de1edc1aa8ccc825f0eec09a8cca825b07cc094c1351935030e05581f30b8204d41498c951932320474d872d0ebe0b143608cc281571804094406f808a0124015837306ea00a4037802709f2145429c80ab018504a630d8cff1b9e2be46f88c0b0b6e37ca061ccff0c02060c396875f1b9e2be46f88c0b058a16dc1498df30c361702055c02b00de009c19c85390a2a13e427b8601008a01241b9837506e200a405580c303e605dc30d90911cb604a41548243048e127c33f84eb0fae1ca40c18d0119f20c3c09641298c0209140dc81591906305c66582b5190d030e014802b06e20dd4024804500de009c29c83390156101c04d80b1081a0c8c06c870b0e1e1e2c3e281f114fe29e40b08a80815713fc27c811f0156028c10581cd026a091412380c30197032415485c08187095c30d8331084502ae27b860103e6186c07f83bb000206840978276800302ac60d8c351826081400040ab856a2fe46a040278056101c2068601008a01241b98375005202d473f81f300160034013861b0196048c07f8ffb0e621edc47a80ab0a3a15bc2a08df68157145c2b783550a7e06846a0406f823e00ac1b4837506e201bc20b83c707860edc1cb850b015605640ab81bd0f4101be022802b06d200a41ff80c3221202d473f806f027a0034007812907e204ee0ac84c2825b33fc68087b91a0504a60a683fd060a384207fcc3d17ae034c60c40c3818608545bc40c380560ce427f84fb06ea047c022837306d20dc406180ff1fda15f406081210036028c115824d0dc2119c0ab8bcd1876034c60b4121891e1b840e640ff80560dcc022808881870fc4044c21505ed017e10a81f2808b00ac022840706ea017c1a486d90016003404480c70141022602f83c5241e0d240158045080e14d4014811f028a133410a864280ff165c1cf405f80be00ac02284070429017e0158045080e0f1429a837100be131c2108c9b02663dfc73d405f8056011420383c50a6a0dd4014844b0b0a221c3214045878a00ac1ba84170c42011436c842100560dd41e284170c42011436c853506d20dc4014807f019a017c2c28c9b02b2050a02fc02b06e20dd41b48535078a105c31080450db201fc06684fd0112131c08f80cb155a005c02f8e05025a18dc1c9867d0103108c07f407f8896028c64d844b026a063403f866d092210ec211825f02d901fe27e82bd0dba05b2022c00b001a0114065844a80df12a424d9109016a0512024c02b06e60dd4014804300560dcc1b4837506e200a40d9803f176a0ec459d403f80e64852015c0850052078c03783fb009200fc263802b024a0204022815509fe137429c80c901f205047338245044e05bc22c82a909a201fa040c02903e6081c29a8308807f00a4047834109ba07ca015c04903c600a4015815509f213742e0402b809201bc0f1802903e605dc29a84fd005600fc848844a809301bc0f186210c36061404084c7009214e418e843302aa00ac0a292330eae002c006811f038d0206014808f02ea0532024c18503c60214040816d0c36188403783fb0052108426380c3029a0484015800d00921c8c3444121898e)) (q (ReplayFast.packedGroup 6 0xac0ad804f130e05d44b981fd128a063c69a8d3d252a2ff40388480809f00ac0528018805700ac04f804f010a216400c801d800e131c210867b05e2141c7f68e05048648cc00e91470b1500ae0038019013e043c027808513be270c2e6885913aa1c5c4f086450176193c408881b0cf60bc47f68fad0ede02c436d8789064600ac4e68fff223e0d2c2f187b48177027c0cb8018813f021405d8019013e012c0038085138612e44ef89870cd63ee402785cd211e275407285a0813f001c04289c30972277c4c3866b1f72013c2e680190486027c84789d51cce039631f82831eed027e00c808513be261c3358fb90b9a216410389d5027e2bea027c08513be173400c8457009e11e44ea809f130e3ee4335871713c2423c0fb409f810a02ec0038019023e03941218147028a11640b280851386013c23c89d5096a115c4ef85cd0c8a027c2b6897308e209ec7868062828f039422b849d0dc904fe405876d160a25ca072c0e505e20062072c019009602144ef89870cd63ee4027847913aa173484780bb8e2e2782027c08513be006402782f112e6261c0dd8944809f02142e6871713c2006408f8483098e013c0a280bb057e02a422c89df02ca03944c38423027d0396003808510b2006404f84d103820fec6e240bb88ae07da027c085009d024e3868a56805b028492f8a1a8057084c0168351042a00ac0a3819b029900660038019012602ec2b185d10b4a1f943df80cf0dee02842e540bb800e024c00c80bb124e24743f287cb0eda03940f880a112622c1448f40e5810a05bc0668577187502ee0038093003202640c88717017625b44bc91fb12ee071c107896e8177024c00c808502de02ec0f880a1198200b42ca83de817702ec042816f169d024e0038019013202140b7892d1fbe25cc0e380bb169d006638b8085003224b42e689730dfa278200cc0190ac6173c22085a4803300643f287bf019e024c3bf8932812702140b78cc10fca1f2c3b680010f823be435482bf24c216c45ab8caf123a0e9c0d34019800e17444e4892712da0afc00c4085810a024c1ab80cd048d0216049835709aa02140728929023200244e840e5800e02141ab89be810b001c04981ad124e06b40728093001224c438b893306c624ac07c8084835b03941a681ad09aa02f40de8e4702321e8c3928f55207a0024115c0a1131506f600381ad01ca002438b80b507d6260440980a0835b001c04984d5001216220a6d20504e904ae11b80c0810b11dc2608085087102d6003834d06220b4c0828445138d022608c8574803f007c2c7405f8256181a021c0890d69007e00386250232157a003c01f000e08ac38c805f016a05340d681bd111a010c12141ad84561c6400f800706ee06b40b78542848f15dc635422b800e08aa122c099010e06441ee423f9b1e35c43608d8a84670564121406f8cba0e0a003c01f000d019e300806e80bf017c033422b8c020fca113c6012241088e300832080bb180402e40798c0201e2095c12b00cd08863008416843b180417642158afe019a109c6d700cd030635880c0841f106c033420d8c0211f2104c2932101081e23d80c083ff163406041fd8526196a0fdc6010c8502ce30080b283ef411c06041f5894a0302052c0a500cd07c60338a47018107be149868883c70a4c17341c1852607020eec60103ed075614981fa81a30344060417382e60302049c09300cd074e70d80c0839b180446141cb83ba03020dfc1bf018106460c880c08393180412a41c79e0e019a0dec20d00cd06e615c80c0833b067406041b38c020a720d8c293121d068679980668337121c03341998f9e03020cbc891018106363d980c08317453c060418585260d9a0c1cceb018105fe300920c82ef0a4c8484175a4e203020b6c29319cd05863008e7a82bb1804932415b8446019a0aace150181052e3008ec6828f40cc0334143a00203020a0c601076904be30083f4825b0a9c06041298c02482a092c0c10c0248a2091c6011979048630086108227180483541118c023f82085d1bf01810426183806681ff0d3c06040f39ed60302074cf93018102de79a80c0814f0a4c0e940a19ef6030204cc6b70181022e30085fe811313740334087824a0302031c2210181011e17580c080630a4c1794007800e102c4758007015e10040668007014e028200bc071028d003e05f80bb0bf1001e000800f000e3e040f28c9a800f00c42068007002e003c39a804702de04c4121815701160264031837f06da0e0404384670dd6048433a843d0111021e0c58b7880c71034050400f801e005e39a803109960004043816f0262090c0ab808b002e018a043c4cb0002021a00bc3b903b6005a043cf81229e02b4840406382b6010e1778bda802f112c1bf836d16f21e82007c3af00620eb2003c017001e01d40bc817d02f605fc0188001074a021c003806300860644060878f05321a146cd4087806205e40be814d02f60ffc2068001074a001c0318191018201bc0bd817f0f1e0a646938bf5184a0ab46d0404f81f2120a018c8eb0062013c079403182de047c285824302b2132c000804f06b60e641ed85ab00ce0e9422581e503b603fc043855d239e02dc5de8be3180a00c40cb852923121c0a05bc0711289021e1d2812301d215942b58087185a0d7c5de404f80020e94300810b016e) (ReplayFast.packedGroup 6 0x71c627844b01d205bc4758052802b076c6c68209049215040ef8ced21ea30840178b7902c607f46c781870e4e1ccc00a8d23035634241618195189e013410180c7008e35da00ac1db21ea08245bc8163025e00546a7844a802b43d40488061176e0054063405b83b636145bc805b038e01845db81a502c604ba039c07900a6083a02dc1db21ea34f42254053810643d40ed805b1a46014c6108d8d005e0814338405b89c2137c058800121ea077c0ed855d16f2112c610836d005e02fc0fe86cf0d7a3924039805b1ad101ce28e81b502b61cac6fd405b80b601cc8a58655084502fe6be851d1b1e061c3978779065e17a41f440838302020c0ed831b1a45020e041802f0bc6000428e817103b616ac2a281ab00a637ec33887270e5e1cc410080bf0e661edc7fc8c9b16f235f45bd8b7701ba35dc18b8fa10de604040c184df00ba15c418c91f90cd611bc22841838dbe155c72481b8830343d40ed8c2082b70824162406f86a201ba087c20f00020d44272403d86a2083a008c011014a059c01e82fb0ed23e8442c814281b3043c06c4143899a1d6c2fa85ab025b178c06e410f8162082a008c0a50022059c4b94011802200f60b389de80230b441408b050ec61d9c3a787910cd600f4073804b042e0044128812d109a43d431f8182814b01c425880a5021e0b2416580678286090c033410f8fca1f2c3b6888b0e1a2522052c071014a0b2416582d305a22844140866b230e18fc0a186ab037e3c9405585ab09da09742f1815a814b01c43f287cb0eda12c4445870d13f61e144bb4071821e01c4052808505a2222c07240a59fca0292038c10900e2027c0b380a480e3043c05280090302130419484ed020a36ac038418185020392038c5ab048a178c06e87ef0ff6033c3b686f704a601c2087c0a5021e038c08481811fba027a0c0c67b0652028472585ab010a178c413871b01b9043e07180a509aa0284087809f1fca03940a78084821f1aac266810f023e4a6c7f682f1038205b4109866280cf0894096401980ce0062032c065003101160c08018800f006400380448427001c113801884230064003822280bb001c02e801880f300640038078841f00640038220841b0f2c00c42078032001c10e41fd8032001c10641fb887e00620fbc019000e07ea059c007016600620fac4130031077600c800703b907c68e48018839b073400c416b82d600620e4c019000e07220f6c449003107a600387c683af084400c41d1800e3f7a0e7c0070b11071e00383ee836706cc00c41af835e00620e0c0071ac90636003818c837b074400c417f8032001c0bf41618032001c0b041bb84e600620aec00702ba00620dcc0070745052e00c8007029506b67dd8018834f46e400c41418032001c0a0412f8032001c09741a18fd60062094c019000e04a20cec0071fb5049600381250031048e00381230031066e0038ed48243001c0908018832f006400388fa8227001c089801882f7209400c4179a3da0062088c111003105de803801882e72b1c00c41658032001c678415b910a00620a6caff0031051e2b48018827f16cc00c411d800e3a5400c4109800e270a076c0071381039600389c681c7001c4c0408b8116006206fc60900310376305801881ab159c00c40bb800e1742052c0071391027e0038926812b183c00c4085800e25b2038c007158101b623c917480bf001c866404f9b9a05dc3ae404380960892015c16f1935009e63d82191ac1005600a806301d2011c11981728043116c59d8ba90e3e2ed200ec0a3091e109c1ac4019803a006401086350056120412580268057001c01580210ba2006421d85f71c061efc7d685a521123dcc07586072466071a013c66f0d2e037432586572466068483d401d8042175c04d8007004200642d2802b087617dc23585d109620254278806b00e2017a00cc007004200ac2e884b10c6a0064042840f08e613643e587110086009c04d804f1fda0074058847901aa01c42eb404f800e010c07c84c70042172c027863f08463cc2027c0070042103c01585d1096211cc26c87c30f223f242eb4043800e00ac01085d10962103c23984d90f861e4438b85cf0bee010c2e587990bad010e00380210ba200ac258847309b21f042b987170b9e19141ca832b1fd63be431d8641099e00640508fed0d5202c490386c501be04741d580ed039e1c4c376806d0bad0086010800700561c5c43489c912f212c4021898d112a252a021c02b01760062010c0210056006401f87e50f961db4027804302e9013e015803f0fca013c05089371292144449c404f8f961db4021d261126d00fe00389408043001c01584b30032008401f843b014a05d44e0809f0c1a3a2201fc007005600644e390b1050a1f2c3b68301057e07d44c0851112d9008601580190fca1f2c3b68711009e00fc021802b0966006401080bb8cf60bc405d86e4804300ac25986bd0032047c709842306020bfc15f82c905ca02641218225033a075c372804920ea1194010816500d602c406d404390ca07a44188b05107100fe0278019008605ec0bc81e901c619a401f4043805612cc00c8d71057e012c07382250156010c0dc40bb84860894919404f80561f943e5876d0cfe006404f8301009e09f413f81ec813f006415f8174809f0bf418082c904fa0422015c019010a))) (q (q (ReplayFast.packedGroup 6 0x642f185ab0d56409426080a100ae138c0008079071201ac303805b0af6003c3b8870902f1016e013839102360f9c226921280af01540b484c108a611dc32e81c500ae051408a8607004e1a3c52a858080b3015476f84e900f2197202bc237047a0b1a02ac5cd004e181c3f287bf1f5a08342d2403d80ba00f2029c8f7004d0136660804980ba1984107403f80f600041c4403580ba3302013c0bb00e2009c08480bb0966136c3e5876d006a038c0428e99007d00d601a80a0804f0024072802702d2027c01a80bb0142038c3638084806b00d405d82bf004e027c0b4810909661df41668084806b02ec37e8084805b06bc64d4027805a0424004802d0212039401380350b7a03b201ac07701d602ec85487a902a607fa016c0bb005a027c2d780350142038a01ac4b30f0a0212016c0bb0966136c3e5876d010a498406840278176027c02a80e4802f178c05b40038006009c35e80171b5e0afc655813f1b7e35a40f28113009246b409b818d02dd005e00b89df004e0a1400b8944804f173400bc017037a005c013802d0fca1efc0678827022d00b600b86a9004e000c25c813f22ce1f0477c86c524ce04fc35e8ccb02961aba00bc027005a00d409f86bd010e499c0298cc1199600042fb84c7002e0132029c4b922ce1f0409f919c806b00b401a80a10ac100d6016802709721e1408b402d804e1f943e5876d005a00d402982d30125014e0508035005a2aa201ac02d004e08ac25c8784805b47ec013c03500a6009c239805b03d9009e02984b9006a459c3e08ef9005a04fc35481730d8a191431f811f004e16b2029c4b9006a459c3e187910f823be4239802d027e15ec0f685e300a61b1492786a323522812029c03508e6000c09f81f10aba05bc3574035805a28443f287c10f8a3be47d0803502e6045a01ac13f00bd00b60168035027e1f943e28fa101ba178c20781bd0331011609f87e50f8a3e8406e85e30f8215cc3c584b90e960ecc02b80b1071e1afa01ac4b90b4606f40508a1b112a27ea016c13f0972459c3e28fa1005a000c01a8177012a069c2f181990aba12e48b387c11df204fc35486c50c7e191434080451ad236ec0f280010b8e47e46db4035827e12e48b387c51f4200b43e08ef90bb205cc28880a1127100b60a38094800712e413e803500c600b4001916708e61f2c0f6876d0bc60bfc16481d2800700b435e803500a6021c001813f0232009c18a81af1b1d00b635e806300b200d4029808704fa00b452480ff0d162bba016c0630d7a016401a805304fa04fc030806d148a380c3e5876d005a0bfa036c2d5113d018e35e803500a604fc00f806100da045c35e800304fa018c2d6406d827e1af401a8053003e0184043800304fa12e403680630b0203fc3c285f280c712e48b387c30f221f0409f81fb0c8a3fac57d8dd5086203ac335809b043604f46d1809d00c6161a036c6bd006a014c00f80870972168c07f87850ac1018635e80870006009a01ac061081e1af4030806d006a01f400f800300e611cc2f7858080fb007c354807d0c8a05aa03ec4290d521af42af816b08d617bc16f40358d7a06bc01a406d8d7a0184001806d00fa191408b407d8d7a000c03081170b5a01ce25c813f04fa168426380f908f201cc00f811f004d01ce8b3814d0f8501b635484b9027e1b1440d8f270b524584701916708d216842f5406184fa07d402c4053800604fc08f8027097209f4030806d00e6136c3e587c50eda3e8417f805301b901ce8fb89de80db000c0364061800604fc08f802700c2157c2f6864500db37e46c7814101cd018609f87e50f8a3e8402fc0dd00b7178c0cc403583ba000c11f8d85000201741078351006a08e407880f5045e33b42688303189e01fc104815d191a020c6c440359afa363c63d83e90a4a00d43bb871501dd009e07c8027033637b202cc4b904fa25cc0de84db0f961f143b68fa105fe05dc029c2c90bc6074a026d1592326017423c4033826204dc0b04021845e0162001c1af047a00cc00180271b09000e0018021022100ce00180210222130411d81fd0006008421080fd1d6a178409980170192028c0f780a10845009e02e800100d9005e299812108420582001c021095e108c11e8231047600cc0298003035e0c0c06480c10a66166408e4003849207646b88bf11b1233b40018cad1d92009a001c1d902fa029c17b835900060c6c0b68017067900ce010804d006619ec211404d804240b403e848306fe00e60d78d84806700cc01c823b0042108c2e280750842004c09081af08120322019c23b00a5008632c823b0d2200840d781fd033a0132010c0210d1a1a4c11d803300a706bc0fe403380721712010c65904760a2c348823d0d2619fc5af8bb516a600cc010805f1752014c56288d70e62433c3db8b6d11d60b02029cbb516be06ac69e8b6c804300840ce88d6809b040c0618009021d011e02e810e805f14cc08e401583b615746c280011afa077c676851d1b1a150487a8c21005e35c45bc801500b6348c0d5831f0e4e1cb439787310e661d7c3bc87b71a12313c0e38091176e058c0fe8d8f058a011c02e80c3015e0ea2023c32f0c8a15c200ac1db1ae2077c6768d8516f243d400a800d0122025c6278c9b089601cc1fe845508c20a441a8401583b635c40ef8ced1b0a43d410480150452) (ReplayFast.packedGroup 6 0x13040078087000600046c08b730249000e0d78d85004e00340bd80030026033449481af214e0032009c027001e021c00384c1035e04fc35e84051b162de439f815d11d6030a007c52700090036013813f001a06bc6c5400d804e1af40978007001a05940e685330a6a14ac00491930026003c20281bb12ed003e00380092326004c007806e8027009c00384d50006283408c8ac8801f009c1928de0801b06bc002800d0a5614d429b8d71057e003c393873d1b1a070c6a280151b11003e6be803719d9003635e811d0b32003400384c10d7a0474043873f035e2de2006c027000a000c15f817303aa47a2003c02d02de000e013813f023e000c26081690a1a332a001c0050a4e009c0ba8002800b06bc0038fe50b9e0034003800f000a19cc35480190036004c00b401b804e04fc0038065090100661458006802f1f940134013804e04fc25887c10f8a3be47d086c503ae16c2006c00700121732002c00f000e001400b80090cde00647fa801f0046048c0bf852b0a6a22ac019802103d6078c009800d00364a24014824300ea31e402381a88053326c00380170012064c3294021800e005c0048653001e00647fa81dd004206140c98c968043009c2588224803f07cc064808d03c5006600b8007001219bc002800f006200640ee802f003e07cc0648d8116ea02340548210803f003c0038009000a007c0f581f7041214ac29a8013001a01d40238386803f009c0ee85ab001e00c400b80070012194c33780050136028c054833b003e078407b80b10066380c3e087cb0f8a087c3888fa101ae02540358051036e15740238ce8803f009c87a85ab002e001c00486530fca1f147d08020802f005c6914005804e003c0038017000a00a47fa803d039204fc00f85c2807b005c00280070cde00a47fa8d1f0a6e04a2014c007002e001433780091936003c01881571a362d8402440238cde00a2002cc9b0046001c01980090cde194c70187c51f4200142d581df0a6e0084014cff502510086007803102b203742d281f9040a310a002c027000a00a43774005800e0014010875b001200bc0108653004600cc70187c51f420014007879d002e37446a180dd012a0a640fc855d1abe16fc1168268806716b42ea818f0be500be013813f0392170c0c785d2804710ec0034021800a1e7400b8029000e1d6c004843b004e003c68c8d071a3e2d8c68a82a1053e04fc1d385dd00a6179a00fc2d71a2d005e0038fb51a7a36140048046801f009c003800f0876006404c80090142179c2f6813f035e194c64d80170052062400f8fb5033e34f40d1812f0512139200fcd1f1a322d840ef8033018231dc11a842a802f005c0038009001e19240508653035e00640fb81f309ee14ac29a819f06de34648c58cd2802f009c0038009001e19240508653035e00642f3813f087617b433780a9002e120400f812f032e067c5b085c50ab1007e5ba92151a3d005e0138325011e01746bc400f8142003c26a802100aa05bc0078021002e0064011815d000e007c04c84d5031643d40608cc1045e01742408ebe8043005c00c800f00460574003866f003e135424c81371936076c0108ebf08b20132011c00f002e001c3378597016e008c24c813709aa001c1038cc1007a012474f839e8047003c00b8087000e19bc2cb80b70e7e008c0f3813516a9008e26a816f0315007e04c802f015604aa00ccfe5000d005e0038fe5001e001c26a8023005e4a8400b90f501ce006400f4017804e003c003866f0b56135409e87e50f8a3e840b7801701b9008e013800f000e19bc2cb80b705361f943df80cf0046170c31786f70ae9008e26a800f000e19bc2cb80b70132021c2cd88b1003305bc013800f09aa04f4660809b03ce083c00c80451929003e016800f0b9e009c00384d50cde1f943e28fa102ee178c05b816e803f009c04d81910fca1f2c38884b10b86488402185748033009c003866f0fca1f147d087cb0e2217742d692210b02005c0bb400f8396001e013800f081e001c00c8473013a45843e087cb0ae61c4400f8057099a042c0798155013603ac02c863f244239340af85ac803f009c207801908e61354001800f000e007c050862f13d6170a00fc0270b56103c00c847322c21f043c5800f013a12c4003810b01360ecc1c78b5b02c5001e007814900ae008c0038329003d001e003840f001e027402cc4d50069008e02b800f0292001c27685030b56103c06a80230bc6037c3f780cf104e1692003c057081e003c003814f0b49001e266800f0292001c2da801e80af009c207800f101e009c00185ce8033003c0a481ce801f103c0078563004e000c00c85e708e612c48b387c30f22001c027862f035a174a027c0a125360bc47f685fb07e2013a00cc019000d015608f804b01ce090c87a81448033133408f818d0eb618d428184ed0d561b542fa85fd158611b425681b107da4762007c563000e01dc057816702d203ac04d836501f2009c00785db0bd604fc0a8400f804e173c0dd85f6800f00640078007004e003c09f805509aa046430b81a1022d003e0138019001e015426a80890bb5006602a922302d2197403c8a90801f015402c816906521aac27685030046022c33c800f0c0e009c1c88563017a410c08285ca801f009c02a805902d20ca427685030046022c2aa85530cf2)) (q (ReplayFast.packedGroup 5 0x40028003103e1334355875b0bea0d7436a40038002059c0048001000e000c4c3801b09b61f2c3b6800b0b2a009a005c0010036012c03340079fba0002002c001000a001c004802d001602844b2400b800e002400280170f961db405c800b12ee005449b40099fca0002002c001000e001400b87cb0e221efc06784cd029205bc0144007800200140a48fe503a1001600084bf09aa008c8128009065218fc43284ed0a0610dc15e8005000e00042f188650d56016c4e880e112ee27644138eeb0049001e0008005065213b426a802300122194812863f097e02844bb898b0dee00ac38e89d10ae6038401289d8800b000419484d50046002443284370bc6140c27682bd0d56052400689d1003a02f4821805b220e08aa000c001000a001c0b4800e800f001408f8cbf000e00140008011098201dc0578041013603ac08f80210f5602b400c870f01b1004601a8000800b0004002800f80ba00e2000c00f00021974911400f8002001626a8013004600240074001835e00041078d848007000c0088004805b000c0528004805702d4002402981f60012013c3bd0009009628c8026804704640134021885e009a00fd11f004d00761c88026803712c40134019800621a200ac2850009004e0018932801f000c4f3400b85fe0012000c0270072000400781af0dde16ac0058d8903ba004c1a88c9b003602cc00c8014803713e42cb813b00fd00660138003007210142f180dd0ff23c9c3f289e08027003c01c840502de153c01c800b080a004c023800f02de04f401d866f09021712009c027000600e41a884050016003c0098019000207a43f287cb0f8a1c447d080db016205bc013822919720ff41d5812c803301ac069803f08ae05bc1938c3b04261b8a009c039001e10140b78c16801f00e420281af005606bc007804f0101003e05181af03ba02a419d848106a22de48d2400b835e006461080a303ba003c01c838106a2006c005810d018a113c034801f1eb60084009801c80430d4401c8381001e0314086806903ba14c40d9842509420ba200ec1dd001e113c0648b2f0481006e054800f03ba00e41a8840506fa006400d80b1003e047c012833b089e00740f08427024e152c09c8e2f0c72057420a80ca803f010409a81e08037009c001874b13c10066007803906e61574202809b035e0064109801f0b56006c4518094803f1bbc013401b804e000c0ae859d193605643f28107159d006601381af003200e41b9835118920eac0098c4c8033009c04d803906e60e041a880b101a61bfc009c07f02b9003e0d78039080a00aa006c4c10b69001e4ed8003804e1af409f8007035e) (ReplayFast.packedGroup 1 0xe000400280031252207c26685f50bc600243f78fad0aee007a004c001000a000c40f8142800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29392 : (runProg 6 (evenMask 217) (s29392,get4 s29392 0) p29392).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [40] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6355 := (m.poolC false [18, 23] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h22 h24 h40 h64 h76 h78 h84 h87 h90 h94 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s29392 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3859,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1165,(R Z5210 u22 22),Z1165,Z1165⟩,⟨Z2077,(R (R Z6862 u64 64) u128 128),Z2077,Z2077⟩,Z2840⟩,⟨⟨Z194,(R Z4266 u84 84),Z194,Z194⟩,⟨Z1420,(R Z5403 u84 84),Z1420,Z1420⟩,⟨(R u107 Z2276 107),(R (R Z7295 u16 16) u24 24),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3067⟩,⟨⟨(R u43 Z528 43),Z4676,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),Z5729,(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2511 113),(R (R Z7485 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3372⟩,⟨⟨(R (R Z904 u22 22) u26 26),(R (R Z4994 u12 12) u76 76),(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨Z1882,Z6518,Z1882,Z1882⟩,⟨Z2668,(R (R Z7674 u24 24) u40 40),Z2668,Z2668⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4056 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u90 Z1281 90),Z5260,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R (R Z6981 u24 24) u64 64) u128 128),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2882⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R Z4326 u22 22),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1475,(R Z5500 u22 22),Z1475,Z1475⟩,⟨(R u109 Z2322 109),(R Z7345 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3104 u128 128)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4926 u12 12) u76 76),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5786,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2528 49),(R Z7510 u24 24),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3464⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R (R Z5012 u12 12) u76 76),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R u109 Z1931 109),(R (R Z6626 u64 64) u128 128),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2719 113),(R (R Z7731 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4079 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u90 Z1354 90) u94 94),Z5295,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u43 Z2213 43),(R (R Z7094 u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2947⟩,⟨⟨Z320,Z4492,Z320,Z320⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(R Z5563 u87 87),(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R (R (R Z7387 u16 16) u40 40) u64 64) u128 128),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3176⟩,⟨⟨(R (R u78 Z720 78) u94 94),(R (R (R Z4944 u12 12) u76 76) u84 84),(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨Z1778,Z6062,Z1778,Z1778⟩,⟨(R u49 Z2576 49),(R (R Z7565 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3521⟩,⟨⟨Z1057,(R (R Z5030 u12 12) u76 76),Z1057,Z1057⟩,⟨Z1979,Z6735,Z1979,Z1979⟩,⟨Z2769,(R (R Z7767 u64 64) u128 128),Z2769,Z2769⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4107 u12 12) u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1394,(R Z5361 u84 84),Z1394,Z1394⟩,⟨(R u107 Z2238 107),(R Z7152 u40 40),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u90 Z2992 90)⟩,⟨⟨(R u1 Z414 1),Z4560,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1601,Z5667,Z1601,Z1601⟩,⟨Z2479,(R (R Z7422 u64 64) u128 128),Z2479,Z2479⟩,(R u127 Z3255 127)⟩,⟨⟨(R Z773 u111 111),(R (R (R Z4963 u12 12) u22 22) u76 76),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R Z1858 u40 40),(R Z6354 u24 24),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨Z2636,(R (R (R Z7642 u24 24) u64 64) u128 128),Z2636,Z2636⟩,Z3613⟩,⟨⟨Z1131,(R (R Z5049 u12 12) u76 76),Z1131,Z1131⟩,⟨Z2012,(R (R Z6805 u64 64) u128 128),Z2012,Z2012⟩,⟨Z2786,(R (R (R Z7822 u40 40) u64 64) u128 128),Z2786,Z2786⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3863,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1171 u24 24),(R Z5225 u87 87),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2083,(R (R (R Z6873 u40 40) u64 64) u128 128),Z2083,Z2083⟩,(R (R Z2863 u24 24) u40 40)⟩,⟨⟨(R u65 Z221 65),(R Z4280 u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1440 90),(R (R Z5423 u22 22) u87 87),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u45 Z2301 45),(R (R Z7320 u16 16) u24 24),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u107 Z551 107),Z4696,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1668,Z5743,Z1668,Z1668⟩,⟨(R u113 Z2515 113),(R Z7492 u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3392⟩,⟨⟨(R u90 Z927 90),(R (R Z4998 u12 12) u76 76),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1887,Z6542,Z1887,Z1887⟩,⟨(R Z2677 u84 84),(R (R (R Z7681 u24 24) u64 64) u128 128),(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3658⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4062 u12 12) u22 22) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u90 Z1287 90),Z5266,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2155,(R (R (R Z7008 u64 64) u94 94) u128 128),Z2155,Z2155⟩,Z2889⟩,⟨⟨(R u78 Z290 78),(R Z4352 u22 22),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1503,(R Z5529 u87 87),Z1503,Z1503⟩,⟨(R u109 Z2326 109),(R Z7360 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u109 Z659 109),(R (R Z4930 u12 12) u76 76),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1746,Z5814,Z1746,Z1746⟩,⟨(R u49 Z2532 49),(R Z7522 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3489⟩,⟨⟨Z992,(R (R Z5016 u12 12) u76 76),Z992,Z992⟩,⟨Z1950,(R (R Z6650 u64 64) u128 128),Z1950,Z1950⟩,⟨Z2731,(R (R Z7735 u40 40) u94 94),Z2731,Z2731⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4083 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1360,Z5304,Z1360,Z1360⟩,⟨(R u43 Z2218 43),(R Z7111 u24 24),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z2973⟩,⟨⟨(R Z348 u72 72),Z4504,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1572,(R Z5574 u87 87),Z1572,Z1572⟩,⟨(R u109 Z2363 109),(R Z7393 u16 16),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R Z3181 u64 64)⟩,⟨⟨Z724,(R (R (R Z4949 u12 12) u76 76) u84 84),Z724,Z724⟩,⟨Z1782,Z6086,Z1782,Z1782⟩,⟨(R u113 Z2602 113),Z7589,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3540⟩,⟨⟨Z1076,(R (R Z5034 u12 12) u76 76),Z1076,Z1076⟩,⟨Z1983,Z6745,Z1983,Z1983⟩,⟨Z2773,(R (R (R Z7775 u64 64) u94 94) u128 128),Z2773,Z2773⟩,Z3763⟩⟩,⟨⟨⟨Z139,(R (R Z4114 u12 12) u76 76),Z139,Z139⟩,⟨Z1399,(R Z5370 u84 84),Z1399,Z1399⟩,⟨Z2242,(R Z7159 u40 40),Z2242,Z2242⟩,(R u43 Z3007 43)⟩,⟨⟨Z455,Z4584,Z455,Z455⟩,⟨(R u127 Z1608 127),Z5682,(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R (R Z2485 u111 111) u128 128),(R (R Z7428 u24 24) u40 40),(R (R Z2485 u111 111) u128 128),(R (R Z2485 u111 111) u128 128)⟩,(R (R u127 (R Z3262 u111 111) 127) u128 128)⟩,⟨⟨(R u78 Z807 78),(R (R (R Z4969 u12 12) u76 76) u87 87),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1864,Z6386,Z1864,Z1864⟩,⟨Z2646,(R (R (R Z7651 u24 24) u64 64) u128 128),Z2646,Z2646⟩,Z3617⟩,⟨⟨Z1140,(R (R Z5194 u84 84) u87 87),Z1140,Z1140⟩,⟨(R Z2021 u40 40),(R Z6821 u24 24),(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z2797,(R (R Z7832 u64 64) u128 128),Z2797,Z2797⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3873,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u87 87),(R Z5232 u87 87),(R (R (R Z1250 u72 72) u84 84) u87 87),(R (R (R Z1250 u72 72) u84 84) u87 87)⟩,⟨Z2092,(R (R Z6883 u64 64) u128 128),Z2092,Z2092⟩,Z2867⟩,⟨⟨(R u65 Z232 65),(R Z4294 u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1464 u76 76) u84 84),(R Z5451 u22 22),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u45 Z2309 45),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3093⟩,⟨⟨(R u107 Z558 107),Z4704,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R Z1675 u94 94) u128 128),Z5763,(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R u113 Z2519 113),(R (R Z7500 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3399⟩,⟨⟨Z954,(R (R Z5003 u12 12) u76 76),Z954,Z954⟩,⟨(R u45 Z1892 45),(R (R Z6578 u40 40) u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2682 49),(R Z7688 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4066 u12 12) u76 76) u87 87),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u90 Z1337 90),Z5272,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2178,(R (R Z7030 u64 64) u128 128),Z2178,Z2178⟩,Z2893⟩,⟨⟨Z300,(R Z4380 u87 87),Z300,Z300⟩,⟨Z1510,(R Z5539 u87 87),Z1510,Z1510⟩,⟨(R u45 Z2331 45),(R (R (R Z7364 u16 16) u40 40) u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u109 Z3141 109)⟩,⟨⟨(R u78 Z698 78),(R (R Z4934 u12 12) u76 76),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1756,Z5863,Z1756,Z1756⟩,⟨(R u113 Z2552 113),(R Z7531 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3496⟩,⟨⟨Z999,(R (R Z5021 u12 12) u76 76),Z999,Z999⟩,⟨(R Z1966 u40 40),Z6674,(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨Z2745,Z7741,Z2745,Z2745⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4092 u12 12) u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1383,(R (R Z5330 u84 84) u87 87),Z1383,Z1383⟩,⟨(R u43 Z2225 43),Z7118,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u90 Z2982 90)⟩,⟨⟨(R Z352 u87 87),Z4520,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1577,Z5653,Z1577,Z1577⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7398,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R Z3205 u128 128)⟩,⟨⟨(R Z749 u16 16),(R (R (R Z4955 u12 12) u22 22) u76 76),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u107 Z1815 107),(R (R Z6166 u64 64) u128 128),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2612 113),(R (R (R Z7604 u64 64) u94 94) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3575⟩,⟨⟨(R Z1091 u87 87),(R (R Z5039 u12 12) u76 76),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1989,(R Z6781 u24 24),Z1989,Z1989⟩,⟨Z2777,(R (R (R Z7793 u64 64) u94 94) u128 128),Z2777,Z2777⟩,Z3769⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4212,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1407,(R Z5377 u84 84),Z1407,Z1407⟩,⟨(R u43 Z2247 43),(R (R Z7169 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u107 Z3033 107)⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4612,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u127 Z1617 127),Z5700,(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u49 Z2496 49),Z7436,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3323⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4973 u12 12) u76 76) u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1874,(R (R Z6458 u24 24) u94 94),Z1874,Z1874⟩,⟨Z2652,(R (R (R (R Z7659 u24 24) u64 64) u94 94) u128 128),Z2652,Z2652⟩,Z3632⟩,⟨⟨(R Z1146 u94 94),(R Z5200 u84 84),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2032,(R (R (R Z6828 u24 24) u64 64) u128 128),Z2032,Z2032⟩,⟨(R u127 Z2815 127),(R (R Z7845 u64 64) u128 128),(R u127 Z2815 127),(R u127 Z2815 127)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3877,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1275 u26 26),Z5253,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R Z2100 u72 72),(R (R Z6945 u64 64) u128 128),(R Z2100 u72 72),(R Z2100 u72 72)⟩,Z2873⟩,⟨⟨Z244,(R Z4304 u84 84),Z244,Z244⟩,⟨Z1471,(R Z5459 u22 22),Z1471,Z1471⟩,⟨(R u109 Z2314 109),(R (R Z7341 u16 16) u24 24),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3100 u128 128)⟩,⟨⟨(R u45 Z633 45),(R (R (R Z4921 u12 12) u76 76) u84 84),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5776,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2524 49),(R Z7505 u24 24),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3427⟩,⟨⟨Z960,(R (R Z5007 u12 12) u76 76),Z960,Z960⟩,⟨(R u109 Z1918 109),(R Z6594 u94 94),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2712 113),(R (R Z7711 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4074 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u90 Z1347 90),Z5280,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2203,(R Z7064 u16 16),Z2203,Z2203⟩,(R u113 Z2934 113)⟩,⟨⟨(R u8 Z307 8),Z4470,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨(R Z1516 u94 94),(R Z5549 u87 87),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2337 45),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u78 Z712 78),(R (R (R Z4940 u12 12) u76 76) u84 84),(R u78 Z712 78),(R u78 Z712 78)⟩,⟨Z1773,Z6022,Z1773,Z1773⟩,⟨(R u113 Z2556 113),Z7541,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3506⟩,⟨⟨Z1009,(R (R Z5025 u12 12) u76 76),Z1009,Z1009⟩,⟨Z1972,(R (R Z6698 u64 64) u128 128),Z1972,Z1972⟩,⟨(R Z2757 u22 22),(R Z7754 u40 40),(R Z2757 u22 22),(R Z2757 u22 22)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4102 u12 12) u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1388,(R (R Z5338 u84 84) u87 87),Z1388,Z1388⟩,⟨(R u107 Z2230 107),Z7135,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u90 Z2988 90)⟩,⟨⟨(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),Z4540,(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40)⟩,⟨Z1584,Z5660,Z1584,Z1584⟩,⟨(R (R Z2458 u16 16) u64 64),Z7406,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R Z3209 u94 94)⟩,⟨⟨Z758,(R (R (R Z4959 u12 12) u22 22) u76 76),Z758,Z758⟩,⟨Z1833,(R (R (R Z6289 u16 16) u64 64) u128 128),Z1833,Z1833⟩,⟨(R u113 Z2617 113),(R (R (R Z7622 u40 40) u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3589⟩,⟨⟨Z1124,(R (R Z5044 u12 12) u76 76),Z1124,Z1124⟩,⟨Z1993,(R Z6794 u24 24),Z1993,Z1993⟩,⟨Z2781,(R (R (R Z7807 u40 40) u64 64) u128 128),Z2781,Z2781⟩,Z3795⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z4236,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1411,(R Z5392 u84 84),Z1411,Z1411⟩,⟨(R u107 Z2270 107),(R (R Z7229 u24 24) u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u127 (R u107 Z3042 107) 127)⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4632,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R (R Z1646 u16 16) u24 24),Z5721,(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,⟨(R u113 Z2507 113),(R (R (R Z7460 u64 64) u94 94) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3328⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4977 u12 12) u76 76) u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1878,(R (R (R Z6490 u24 24) u64 64) u128 128),Z1878,Z1878⟩,⟨Z2660,(R (R Z7667 u24 24) u40 40),Z2660,Z2660⟩,Z3639⟩,⟨⟨Z1161,(R Z5204 u84 84),Z1161,Z1161⟩,⟨(R Z2046 u111 111),Z6843,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u127 Z2821 127),(R (R Z7851 u64 64) u128 128),(R u127 Z2821 127),(R u127 Z2821 127)⟩,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3860,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1166,(R Z5215 u22 22),Z1166,Z1166⟩,⟨Z2078,Z6864,Z2078,Z2078⟩,Z2841⟩,⟨⟨(R u1 Z195 1),(R Z4268 u84 84),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1422,(R Z5406 u84 84),Z1422,Z1422⟩,⟨(R Z2294 u76 76),(R (R (R Z7306 u16 16) u64 64) u128 128),(R Z2294 u76 76),(R Z2294 u76 76)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u43 Z530 43),Z4680,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1656,Z5730,Z1656,Z1656⟩,⟨(R u113 Z2512 113),(R (R Z7487 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3375⟩,⟨⟨(R (R Z905 u22 22) u26 26),(R (R Z4995 u12 12) u76 76),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨Z1884,Z6526,Z1884,Z1884⟩,⟨Z2671,(R (R Z7675 u24 24) u40 40),Z2671,Z2671⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4058 u12 12) u76 76) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u90 Z1283 90),Z5262,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6982,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2885⟩,⟨⟨(R u78 Z281 78),(R Z4328 u22 22),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1477,(R Z5521 u87 87),Z1477,Z1477⟩,⟨(R u109 Z2323 109),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3105⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4927 u12 12) u76 76),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1731,Z5793,Z1731,Z1731⟩,⟨(R u49 Z2529 49),(R (R (R Z7511 u24 24) u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3465⟩,⟨⟨(R Z986 u84 84),(R (R Z5013 u12 12) u76 76),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1939,(R Z6630 u40 40),Z1939,Z1939⟩,⟨(R u113 Z2720 113),(R (R Z7732 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4080 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u90 Z1355 90) u94 94),Z5298,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u43 Z2214 43),(R Z7095 u24 24),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2952⟩,⟨⟨Z341,Z4496,Z341,Z341⟩,⟨(R (R Z1541 u22 22) u26 26),(R Z5566 u87 87),(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R u109 Z2360 109),(R Z7388 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3177⟩,⟨⟨(R (R u78 Z721 78) u94 94),(R (R (R Z4946 u12 12) u76 76) u84 84),(R (R u78 Z721 78) u94 94),(R (R u78 Z721 78) u94 94)⟩,⟨Z1779,(R Z6066 u94 94),Z1779,Z1779⟩,⟨(R u49 Z2578 49),(R Z7574 u24 24),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3522⟩,⟨⟨(R Z1064 u22 22),(R (R Z5031 u12 12) u76 76),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1980,(R Z6736 u24 24),Z1980,Z1980⟩,⟨Z2770,(R (R Z7768 u64 64) u128 128),Z2770,Z2770⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4108 u12 12) u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1395,(R Z5364 u84 84),Z1395,Z1395⟩,⟨(R u107 Z2239 107),Z7155,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z2993⟩,⟨⟨(R u1 Z420 1),Z4568,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u127 Z1602 127),Z5669,(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R (R Z2482 u111 111) u128 128),(R Z7424 u24 24),(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩,(R (R u127 (R Z3258 u111 111) 127) u128 128)⟩,⟨⟨(R Z774 u111 111),(R (R (R Z4964 u12 12) u22 22) u76 76),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R Z1859 u40 40),(R Z6355 u24 24),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨Z2639,(R (R Z7643 u24 24) u94 94),Z2639,Z2639⟩,Z3614⟩,⟨⟨Z1133,(R (R Z5051 u12 12) u76 76),Z1133,Z1133⟩,⟨(R Z2017 u40 40),(R (R Z6817 u64 64) u128 128),(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2787,(R (R Z7826 u64 64) u128 128),Z2787,Z2787⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3864,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1173 u24 24),(R Z5226 u87 87),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2086,(R (R Z6877 u64 64) u128 128),Z2086,Z2086⟩,(R (R (R Z2864 u24 24) u40 40) u64 64)⟩,⟨⟨(R u65 Z225 65),(R Z4284 u84 84),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1443 90),(R (R Z5424 u22 22) u87 87),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u45 Z2306 45),(R Z7321 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u107 Z554 107),Z4698,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1672 u94 94),Z5744,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u113 Z2516 113),Z7493,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3393⟩,⟨⟨(R Z932 u84 84),(R (R Z4999 u12 12) u76 76),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1888,Z6554,Z1888,Z1888⟩,⟨(R Z2678 u84 84),(R (R (R Z7684 u24 24) u64 64) u128 128),(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4063 u12 12) u22 22) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1306,Z5269,Z1306,Z1306⟩,⟨Z2175,(R (R Z7015 u64 64) u128 128),Z2175,Z2175⟩,(R Z2890 u128 128)⟩,⟨⟨(R u78 Z291 78),(R Z4356 u22 22),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1506,(R Z5530 u87 87),Z1506,Z1506⟩,⟨(R u109 Z2327 109),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u127 (R u109 Z3134 109) 127)⟩,⟨⟨(R u109 Z660 109),(R (R Z4931 u12 12) u76 76),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1749,Z5830,Z1749,Z1749⟩,⟨(R u113 Z2549 113),(R Z7525 u40 40),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3491⟩,⟨⟨Z993,(R (R Z5017 u12 12) u76 76),Z993,Z993⟩,⟨Z1962,(R Z6658 u40 40),Z1962,Z1962⟩,⟨Z2734,(R Z7737 u94 94),Z2734,Z2734⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4084 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1362,Z5305,Z1362,Z1362⟩,⟨(R u43 Z2222 43),(R (R Z7112 u24 24) u40 40),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u90 Z2976 90)⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4508,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1573,(R Z5577 u87 87),Z1573,Z1573⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(R Z3182 u64 64)⟩,⟨⟨(R Z746 u16 16),(R (R (R Z4950 u12 12) u76 76) u84 84),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1784,Z6094,Z1784,Z1784⟩,⟨(R u113 Z2603 113),Z7593,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3553⟩,⟨⟨Z1077,(R (R Z5036 u12 12) u76 76),Z1077,Z1077⟩,⟨Z1985,(R (R Z6747 u64 64) u128 128),Z1985,Z1985⟩,⟨Z2774,(R (R (R Z7781 u64 64) u94 94) u128 128),Z2774,Z2774⟩,Z3764⟩⟩,⟨⟨⟨Z141,(R (R Z4116 u12 12) u76 76),Z141,Z141⟩,⟨Z1401,(R Z5371 u84 84),Z1401,Z1401⟩,⟨(R u43 Z2243 43),(R (R (R Z7162 u40 40) u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u43 Z3009 43)⟩,⟨⟨Z459,Z4600,Z459,Z459⟩,⟨Z1610,Z5685,Z1610,Z1610⟩,⟨(R u49 Z2490 49),(R Z7429 u24 24),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨Z813,(R (R (R Z4970 u12 12) u76 76) u87 87),Z813,Z813⟩,⟨Z1866,Z6394,Z1866,Z1866⟩,⟨Z2647,(R (R Z7653 u24 24) u94 94),Z2647,Z2647⟩,Z3618⟩,⟨⟨(R Z1142 u94 94),(R Z5197 u84 84),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2022,(R (R Z6823 u24 24) u40 40),Z2022,Z2022⟩,⟨(R Z2808 u63 63),(R (R (R Z7836 u40 40) u64 64) u128 128),(R Z2808 u63 63),(R Z2808 u63 63)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3874,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1251 u72 72) u87 87),Z5247,(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨(R Z2097 u72 72),(R (R Z6900 u64 64) u128 128),(R Z2097 u72 72),(R Z2097 u72 72)⟩,Z2869⟩,⟨⟨(R u65 Z233 65),(R Z4295 u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1466,(R Z5452 u22 22),Z1466,Z1466⟩,⟨(R u45 Z2310 45),(R (R Z7332 u16 16) u24 24),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3094⟩,⟨⟨(R Z559 u76 76),Z4712,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R (R Z1677 u94 94) u128 128),Z5769,(R (R Z1677 u94 94) u128 128),(R (R Z1677 u94 94) u128 128)⟩,⟨(R u113 Z2521 113),(R Z7502 u24 24),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3412⟩,⟨⟨Z957,(R (R Z5004 u12 12) u76 76),Z957,Z957⟩,⟨(R u45 Z1904 45),(R Z6582 u94 94),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u49 Z2688 49),Z7689,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3674⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4067 u12 12) u76 76) u87 87),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u90 Z1341 90),Z5274,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2195,(R (R Z7033 u64 64) u128 128),Z2195,Z2195⟩,(R u49 Z2902 49)⟩,⟨⟨(R u8 Z302 8),(R Z4404 u87 87),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R Z1513 u94 94),(R Z5545 u87 87),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2332 45),(R (R (R (R Z7369 u16 16) u64 64) u94 94) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u127 (R u109 Z3143 109) 127)⟩,⟨⟨(R u78 Z699 78),(R (R Z4935 u12 12) u76 76),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1768,Z5866,Z1768,Z1768⟩,⟨(R u113 Z2553 113),(R Z7534 u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3498⟩,⟨⟨Z1003,(R (R Z5022 u12 12) u76 76),Z1003,Z1003⟩,⟨(R Z1967 u40 40),Z6682,(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨Z2748,Z7746,Z2748,Z2748⟩,Z3721⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4096 u12 12) u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1384,(R (R Z5331 u84 84) u87 87),Z1384,Z1384⟩,⟨(R u107 Z2226 107),(R (R Z7127 u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2984⟩,⟨⟨(R u8 Z354 8),Z4524,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1578,Z5655,Z1578,Z1578⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7399 u24 24),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R (R Z3206 u94 94) u128 128)⟩,⟨⟨Z750,(R (R (R Z4956 u12 12) u22 22) u76 76),Z750,Z750⟩,⟨(R u107 Z1819 107),(R (R Z6230 u64 64) u128 128),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2613 113),Z7607,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3578⟩,⟨⟨Z1093,(R (R Z5040 u12 12) u76 76),Z1093,Z1093⟩,⟨Z1990,Z6783,Z1990,Z1990⟩,⟨Z2778,(R (R (R Z7795 u64 64) u94 94) u128 128),Z2778,Z2778⟩,Z3773⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4220,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1408,(R Z5380 u84 84),Z1408,Z1408⟩,⟨(R u43 Z2248 43),(R (R Z7171 u64 64) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u107 Z3035 107)⟩,⟨⟨(R u78 Z492 78),Z4616,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R Z1619 u87 87),Z5705,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u49 Z2499 49),(R (R Z7443 u64 64) u128 128),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3325⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4974 u12 12) u76 76) u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1875,(R (R Z6470 u24 24) u40 40),Z1875,Z1875⟩,⟨Z2653,(R (R Z7661 u24 24) u40 40),Z2653,Z2653⟩,Z3633⟩,⟨⟨(R Z1147 u94 94),(R Z5201 u84 84),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2038,Z6834,Z2038,Z2038⟩,⟨Z2816,(R (R Z7847 u64 64) u128 128),Z2816,Z2816⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3878,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1276 u26 26),Z5255,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R Z2101 u72 72),(R (R Z6958 u64 64) u128 128),(R Z2101 u72 72),(R Z2101 u72 72)⟩,Z2876⟩,⟨⟨Z247,(R Z4308 u84 84),Z247,Z247⟩,⟨Z1472,(R Z5460 u22 22),Z1472,Z1472⟩,⟨(R u109 Z2315 109),(R (R (R (R Z7342 u16 16) u24 24) u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3101 u128 128)⟩,⟨⟨(R u45 Z634 45),(R (R (R Z4922 u12 12) u22 22) u76 76),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5777,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2525 49),(R (R Z7506 u24 24) u40 40),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3460⟩,⟨⟨Z982,(R (R Z5008 u12 12) u76 76),Z982,Z982⟩,⟨(R u109 Z1924 109),(R (R (R Z6598 u64 64) u94 94) u128 128),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2713 113),(R (R Z7717 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4076 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u90 Z1348 90),Z5281,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2204,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2204,Z2204⟩,(R u113 Z2937 113)⟩,⟨⟨(R u8 Z308 8),Z4472,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R Z1517 u94 94),(R Z5556 u87 87),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2356 109),(R (R Z7383 u16 16) u40 40),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u78 Z715 78),(R (R (R Z4941 u12 12) u76 76) u84 84),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1774,(R (R Z6026 u64 64) u128 128),Z1774,Z1774⟩,⟨(R u113 Z2557 113),(R (R Z7545 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3512⟩,⟨⟨(R Z1014 u24 24),(R (R Z5026 u12 12) u76 76),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1973,(R (R Z6706 u64 64) u128 128),Z1973,Z1973⟩,⟨(R Z2759 u22 22),(R (R (R Z7758 u40 40) u64 64) u128 128),(R Z2759 u22 22),(R Z2759 u22 22)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4104 u12 12) u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1391,(R Z5352 u84 84),Z1391,Z1391⟩,⟨(R u107 Z2232 107),(R (R Z7136 u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2989⟩,⟨⟨(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),Z4544,(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40)⟩,⟨Z1586,Z5661,Z1586,Z1586⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R Z7410 u64 64) u128 128),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,(R (R Z3210 u94 94) u128 128)⟩,⟨⟨Z764,(R (R (R Z4960 u12 12) u22 22) u76 76),Z764,Z764⟩,⟨Z1837,(R (R (R Z6290 u16 16) u64 64) u128 128),Z1837,Z1837⟩,⟨Z2626,(R (R Z7626 u64 64) u128 128),Z2626,Z2626⟩,Z3598⟩,⟨⟨Z1125,(R (R Z5045 u12 12) u76 76),Z1125,Z1125⟩,⟨Z1994,Z6795,Z1994,Z1994⟩,⟨Z2782,(R (R Z7811 u64 64) u128 128),Z2782,Z2782⟩,Z3800⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4240,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1412,(R Z5394 u84 84),Z1412,Z1412⟩,⟨(R u107 Z2271 107),(R (R (R Z7237 u24 24) u64 64) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u127 (R u107 Z3044 107) 127)⟩,⟨⟨(R u90 Z505 90),Z4636,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R (R Z1648 u16 16) u64 64),Z5723,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2508 113),Z7463,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3337⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4991 u12 12) u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1879,(R (R (R Z6491 u24 24) u64 64) u128 128),Z1879,Z1879⟩,⟨Z2662,(R Z7669 u24 24),Z2662,Z2662⟩,Z3641⟩,⟨⟨Z1162,(R Z5205 u84 84),Z1162,Z1162⟩,⟨(R Z2047 u111 111),(R (R Z6847 u64 64) u128 128),(R Z2047 u111 111),(R Z2047 u111 111)⟩,(R u127 Z2827 127),Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3861,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1167,(R Z5223 u87 87),Z1167,Z1167⟩,⟨Z2080,(R (R Z6868 u64 64) u128 128),Z2080,Z2080⟩,(R (R Z2861 u40 40) u64 64)⟩,⟨⟨(R u1 Z200 1),(R Z4270 u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1431,(R Z5410 u84 84),Z1431,Z1431⟩,⟨(R u45 Z2299 45),(R Z7318 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u43 Z531 43),Z4684,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1657,Z5739,Z1657,Z1657⟩,⟨(R u113 Z2513 113),(R (R Z7488 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3378⟩,⟨⟨(R Z906 u22 22),(R (R Z4996 u12 12) u76 76),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1885,(R (R Z6530 u64 64) u128 128),Z1885,Z1885⟩,⟨Z2675,(R (R (R (R Z7677 u24 24) u40 40) u64 64) u128 128),Z2675,Z2675⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4060 u12 12) u76 76) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u90 Z1284 90),Z5263,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6991 u64 64) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R Z2887 u128 128)⟩,⟨⟨(R u78 Z282 78),(R Z4338 u22 22),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1489,(R Z5522 u87 87),Z1489,Z1489⟩,⟨(R u109 Z2324 109),(R (R Z7353 u16 16) u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u45 Z3111 45)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4928 u12 12) u76 76),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1742,Z5799,Z1742,Z1742⟩,⟨(R u49 Z2530 49),Z7517,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3467⟩,⟨⟨(R Z988 u87 87),(R (R Z5014 u12 12) u76 76),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1943,Z6634,Z1943,Z1943⟩,⟨(R u113 Z2725 113),(R Z7733 u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4081 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u90 Z1358 90) u94 94),Z5300,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u43 Z2216 43),(R Z7101 u40 40),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z2958⟩,⟨⟨Z344,Z4498,Z344,Z344⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),(R Z5567 u87 87),(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u109 Z2361 109),(R Z7390 u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R Z3179 u64 64)⟩,⟨⟨(R (R u78 Z722 78) u94 94),(R (R (R Z4947 u12 12) u76 76) u84 84),(R (R u78 Z722 78) u94 94),(R (R u78 Z722 78) u94 94)⟩,⟨Z1780,Z6074,Z1780,Z1780⟩,⟨(R u49 Z2579 49),(R (R (R Z7577 u24 24) u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3524⟩,⟨⟨(R Z1065 u22 22),(R (R Z5032 u12 12) u76 76),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1981,Z6741,Z1981,Z1981⟩,⟨Z2771,(R (R Z7770 u40 40) u94 94),Z2771,Z2771⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4110 u12 12) u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1397,(R Z5367 u84 84),Z1397,Z1397⟩,⟨(R u107 Z2240 107),(R (R Z7157 u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z2999⟩,⟨⟨(R u65 Z434 65),Z4576,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1604,Z5670,Z1604,Z1604⟩,⟨(R Z2483 u111 111),(R (R Z7425 u24 24) u94 94),(R Z2483 u111 111),(R Z2483 u111 111)⟩,(R (R u127 (R Z3260 u111 111) 127) u128 128)⟩,⟨⟨(R Z776 u111 111),(R (R (R Z4967 u12 12) u76 76) u87 87),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R Z1862 u40 40),(R Z6366 u94 94),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨Z2640,(R Z7647 u24 24),Z2640,Z2640⟩,Z3615⟩,⟨⟨Z1134,(R (R Z5052 u12 12) u76 76),Z1134,Z1134⟩,⟨(R Z2018 u40 40),(R Z6819 u24 24),(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2791,(R (R Z7829 u64 64) u128 128),Z2791,Z2791⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3866,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1242,(R Z5229 u87 87),Z1242,Z1242⟩,⟨Z2087,(R (R Z6880 u64 64) u128 128),Z2087,Z2087⟩,(R (R (R Z2865 u24 24) u40 40) u64 64)⟩,⟨⟨(R u65 Z226 65),(R Z4292 u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1446,(R Z5443 u22 22),Z1446,Z1446⟩,⟨(R u45 Z2307 45),(R (R Z7323 u16 16) u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3082⟩,⟨⟨(R u107 Z556 107),Z4700,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1673 u94 94) u128 128),Z5748,(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨(R u113 Z2517 113),Z7494,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3394⟩,⟨⟨Z936,(R (R Z5000 u12 12) u76 76),Z936,Z936⟩,⟨Z1889,(R (R Z6566 u64 64) u128 128),Z1889,Z1889⟩,⟨(R Z2679 u84 84),(R (R (R Z7686 u24 24) u64 64) u128 128),(R Z2679 u84 84),(R Z2679 u84 84)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4064 u12 12) u22 22) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u90 Z1335 90),Z5270,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2176,(R (R Z7021 u64 64) u128 128),Z2176,Z2176⟩,(R Z2891 u128 128)⟩,⟨⟨(R u78 Z293 78),(R Z4360 u22 22),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1507,(R Z5532 u87 87),Z1507,Z1507⟩,⟨(R (R u109 Z2328 109) u111 111),(R (R Z7362 u16 16) u94 94),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u109 Z663 109),(R (R Z4932 u12 12) u76 76),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1754,Z5844,Z1754,Z1754⟩,⟨(R u113 Z2550 113),Z7526,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3493⟩,⟨⟨Z997,(R (R Z5018 u12 12) u76 76),Z997,Z997⟩,⟨(R Z1964 u40 40),(R (R (R Z6669 u40 40) u64 64) u128 128),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨Z2736,(R Z7739 u94 94),Z2736,Z2736⟩,Z3713⟩⟩,⟨⟨⟨Z88,(R (R Z4086 u12 12) u76 76),Z88,Z88⟩,⟨Z1365,(R (R Z5328 u84 84) u87 87),Z1365,Z1365⟩,⟨(R u43 Z2223 43),(R Z7114 u24 24),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2978⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z4516,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1574,(R Z5578 u87 87),Z1574,Z1574⟩,⟨(R u109 (R u78 Z2365 78) 109),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,(R Z3184 u64 64)⟩,⟨⟨(R Z747 u16 16),(R (R (R (R Z4952 u12 12) u22 22) u76 76) u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u43 Z1789 43),(R (R Z6098 u64 64) u128 128),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2604 113),(R (R Z7596 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3557⟩,⟨⟨(R Z1089 u87 87),(R (R Z5037 u12 12) u76 76),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1986,(R (R (R Z6778 u16 16) u64 64) u128 128),Z1986,Z1986⟩,⟨Z2775,(R (R (R (R Z7786 u40 40) u64 64) u94 94) u128 128),Z2775,Z2775⟩,Z3765⟩⟩,⟨⟨⟨(R u8 Z147 8),(R Z4196 u22 22),(R u8 Z147 8),(R u8 Z147 8)⟩,⟨Z1403,(R Z5373 u84 84),Z1403,Z1403⟩,⟨(R u43 Z2244 43),Z7164,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u107 Z3028 107)⟩,⟨⟨(R (R (R Z480 u12 12) u14 14) u26 26),Z4604,(R (R (R Z480 u12 12) u14 14) u26 26),(R (R (R Z480 u12 12) u14 14) u26 26)⟩,⟨(R u127 Z1611 127),Z5695,(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u49 Z2491 49),(R (R (R Z7433 u24 24) u64 64) u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3317⟩,⟨⟨(R u78 Z819 78),(R (R (R Z4971 u12 12) u76 76) u87 87),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1870,(R (R Z6398 u64 64) u128 128),Z1870,Z1870⟩,⟨Z2648,(R (R Z7655 u24 24) u94 94),Z2648,Z2648⟩,Z3619⟩,⟨⟨(R Z1143 u94 94),(R Z5198 u84 84),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2025,(R Z6824 u24 24),Z2025,Z2025⟩,⟨Z2810,(R (R (R Z7839 u40 40) u64 64) u128 128),Z2810,Z2810⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3875,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u87 87),Z5248,(R (R (R Z1252 u72 72) u84 84) u87 87),(R (R (R Z1252 u72 72) u84 84) u87 87)⟩,⟨(R Z2098 u72 72),(R Z6905 u24 24),(R Z2098 u72 72),(R Z2098 u72 72)⟩,Z2870⟩,⟨⟨(R u65 Z237 65),(R Z4296 u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1467,(R Z5456 u22 22),Z1467,Z1467⟩,⟨(R u45 Z2311 45),(R (R (R Z7334 u16 16) u24 24) u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3098⟩,⟨⟨Z618,Z4716,Z618,Z618⟩,⟨Z1678,Z5771,Z1678,Z1678⟩,⟨Z2522,(R (R Z7503 u24 24) u94 94),Z2522,Z2522⟩,Z3417⟩,⟨⟨Z958,(R (R Z5005 u12 12) u76 76),Z958,Z958⟩,⟨(R u45 Z1905 45),(R Z6586 u94 94),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u49 Z2694 49),Z7693,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4068 u12 12) u76 76) u87 87),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u90 Z1342 90),Z5275,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2201,(R (R Z7035 u64 64) u128 128),Z2201,Z2201⟩,(R u113 Z2928 113)⟩,⟨⟨(R u8 Z304 8),(R Z4412 u87 87),(R u8 Z304 8),(R u8 Z304 8)⟩,⟨(R Z1514 u94 94),(R Z5546 u87 87),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2334 45),(R Z7375 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u127 (R u109 Z3145 109) 127)⟩,⟨⟨(R u78 Z708 78),(R (R (R (R Z4937 u12 12) u22 22) u76 76) u84 84),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1771,(R Z5994 u94 94),Z1771,Z1771⟩,⟨(R u113 Z2554 113),(R (R (R Z7538 u64 64) u94 94) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3500⟩,⟨⟨Z1004,(R (R Z5023 u12 12) u76 76),Z1004,Z1004⟩,⟨(R Z1969 u40 40),(R (R Z6686 u64 64) u128 128),(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨Z2751,(R (R Z7747 u64 64) u128 128),Z2751,Z2751⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4098 u12 12) u76 76),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1385,(R (R Z5335 u84 84) u87 87),Z1385,Z1385⟩,⟨(R u107 Z2228 107),(R Z7128 u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u90 Z2985 90)⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z4532,(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨Z1580,Z5658,Z1580,Z1580⟩,⟨Z2435,Z7400,Z2435,Z2435⟩,(R (R Z3207 u94 94) u128 128)⟩,⟨⟨Z755,(R (R (R Z4957 u12 12) u22 22) u76 76),Z755,Z755⟩,⟨(R u107 Z1827 107),(R (R Z6246 u16 16) u24 24),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2614 113),(R (R Z7611 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3582⟩,⟨⟨(R Z1094 u87 87),(R (R Z5042 u12 12) u76 76),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1991,Z6788,Z1991,Z1991⟩,⟨Z2779,(R (R (R Z7796 u64 64) u94 94) u128 128),Z2779,Z2779⟩,Z3793⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z4224,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1409,(R Z5385 u84 84),Z1409,Z1409⟩,⟨(R u43 Z2250 43),(R (R Z7172 u64 64) u128 128),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u127 (R u107 Z3037 107) 127)⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4624,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1625,Z5717,Z1625,Z1625⟩,⟨(R u49 Z2505 49),Z7448,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3326⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4975 u12 12) u76 76) u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1876,(R Z6478 u24 24),Z1876,Z1876⟩,⟨Z2654,(R Z7662 u24 24),Z2654,Z2654⟩,Z3635⟩,⟨⟨Z1159,(R Z5202 u84 84),Z1159,Z1159⟩,⟨(R Z2043 u111 111),(R (R Z6838 u64 64) u128 128),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u127 Z2818 127),(R (R Z7848 u64 64) u128 128),(R u127 Z2818 127),(R u127 Z2818 127)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3881,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1278 u26 26),Z5258,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6965 u40 40),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2878⟩,⟨⟨(R u8 Z251 8),(R (R Z4316 u22 22) u87 87),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1473,(R Z5461 u22 22),Z1473,Z1473⟩,⟨(R u109 Z2316 109),(R Z7343 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3102⟩,⟨⟨(R u45 Z638 45),(R (R (R Z4923 u12 12) u76 76) u87 87),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5780,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2526 49),(R Z7507 u24 24),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3462⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R (R Z5009 u12 12) u76 76),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨(R u109 Z1925 109),(R Z6606 u40 40),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2714 113),(R (R (R Z7722 u40 40) u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4077 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u90 Z1349 90),Z5283,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2206,(R (R Z7081 u64 64) u128 128),Z2206,Z2206⟩,Z2942⟩,⟨⟨(R u8 Z309 8),Z4480,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1518,(R Z5557 u87 87),Z1518,Z1518⟩,⟨(R u109 Z2357 109),(R (R Z7384 u16 16) u40 40),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3158⟩,⟨⟨(R (R u78 Z718 78) u94 94),(R (R (R Z4942 u12 12) u76 76) u84 84),(R (R u78 Z718 78) u94 94),(R (R u78 Z718 78) u94 94)⟩,⟨Z1775,Z6046,Z1775,Z1775⟩,⟨(R u113 Z2558 113),Z7547,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3517⟩,⟨⟨Z1042,(R (R Z5027 u12 12) u76 76),Z1042,Z1042⟩,⟨Z1975,(R (R Z6730 u64 64) u128 128),Z1975,Z1975⟩,⟨Z2762,(R (R Z7762 u64 64) u128 128),Z2762,Z2762⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4105 u12 12) u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1392,(R Z5358 u84 84),Z1392,Z1392⟩,⟨(R u107 Z2233 107),(R (R (R Z7144 u64 64) u94 94) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u90 Z2990 90)⟩,⟨⟨(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),Z4548,(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40)⟩,⟨Z1589,Z5664,Z1589,Z1589⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z7412,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,(R u127 Z3250 127)⟩,⟨⟨Z767,(R (R (R Z4961 u12 12) u22 22) u76 76),Z767,Z767⟩,⟨Z1840,(R (R (R Z6291 u16 16) u64 64) u128 128),Z1840,Z1840⟩,⟨Z2628,(R (R Z7637 u24 24) u40 40),Z2628,Z2628⟩,Z3601⟩,⟨⟨Z1127,(R (R Z5047 u12 12) u76 76),Z1127,Z1127⟩,⟨Z1995,Z6796,Z1995,Z1995⟩,⟨Z2783,(R (R Z7814 u64 64) u128 128),Z2783,Z2783⟩,Z3810⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z4248,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1413,(R Z5395 u84 84),Z1413,Z1413⟩,⟨(R u107 Z2273 107),(R (R (R Z7264 u64 64) u94 94) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u107 Z3045 107)⟩,⟨⟨Z512,Z4640,Z512,Z512⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),Z5727,(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2509 113),(R (R Z7467 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3351⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4992 u12 12) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1880,(R Z6498 u94 94),Z1880,Z1880⟩,⟨Z2665,(R (R (R Z7672 u24 24) u64 64) u128 128),Z2665,Z2665⟩,Z3642⟩,⟨⟨Z1163,(R Z5206 u84 84),Z1163,Z1163⟩,⟨(R Z2048 u111 111),(R (R (R Z6855 u64 64) u94 94) u128 128),(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R u127 Z2830 127),Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3862,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1169 u24 24),(R Z5224 u87 87),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2081,(R Z6869 u40 40),Z2081,Z2081⟩,(R (R Z2862 u24 24) u64 64)⟩,⟨⟨(R u1 Z206 1),(R Z4272 u84 84),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1434 u12 12) u26 26),(R Z5415 u84 84),(R (R Z1434 u12 12) u26 26),(R (R Z1434 u12 12) u26 26)⟩,⟨(R u45 Z2300 45),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3075 u64 64)⟩,⟨⟨(R Z533 u12 12),Z4688,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1659,Z5741,Z1659,Z1659⟩,⟨(R u113 Z2514 113),(R Z7489 u24 24),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3380⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R (R Z4997 u12 12) u76 76),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1886,(R Z6534 u94 94),Z1886,Z1886⟩,⟨(R Z2676 u84 84),(R Z7678 u24 24),(R Z2676 u84 84),(R Z2676 u84 84)⟩,Z3656⟩⟩,⟨⟨⟨Z35,(R (R (R Z4061 u12 12) u22 22) u76 76),Z35,Z35⟩,⟨(R u90 Z1286 90),Z5264,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6992 u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R Z2888 u128 128)⟩,⟨⟨Z283,(R Z4340 u22 22),Z283,Z283⟩,⟨Z1490,(R Z5527 u87 87),Z1490,Z1490⟩,⟨(R u109 Z2325 109),(R Z7355 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u45 Z3113 45)⟩,⟨⟨(R u109 Z657 109),(R (R Z4929 u12 12) u76 76),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1744,Z5805,Z1744,Z1744⟩,⟨(R u49 Z2531 49),(R (R Z7521 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3488⟩,⟨⟨Z991,(R (R Z5015 u12 12) u76 76),Z991,Z991⟩,⟨Z1949,Z6646,Z1949,Z1949⟩,⟨(R u113 Z2726 113),(R Z7734 u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4082 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u90 Z1359 90) u94 94),Z5303,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u43 Z2217 43),(R Z7110 u24 24),(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z2963⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z4500,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R Z5569 u87 87),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(R Z3180 u64 64)⟩,⟨⟨(R (R u78 Z723 78) u94 94),(R (R (R Z4948 u12 12) u76 76) u84 84),(R (R u78 Z723 78) u94 94),(R (R u78 Z723 78) u94 94)⟩,⟨Z1781,Z6082,Z1781,Z1781⟩,⟨(R u49 Z2588 49),(R (R Z7587 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3536⟩,⟨⟨(R Z1067 u22 22),(R (R Z5033 u12 12) u76 76),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1982,(R Z6742 u40 40),Z1982,Z1982⟩,⟨Z2772,(R Z7771 u94 94),Z2772,Z2772⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4112 u12 12) u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1398,(R Z5368 u84 84),Z1398,Z1398⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z7158 u40 40),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(R u43 Z3002 43)⟩,⟨⟨(R u65 Z440 65),Z4580,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u127 Z1605 127),Z5678,(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R (R Z2484 u111 111) u128 128),(R Z7426 u24 24),(R (R Z2484 u111 111) u128 128),(R (R Z2484 u111 111) u128 128)⟩,(R (R u127 (R Z3261 u111 111) 127) u128 128)⟩,⟨⟨(R u78 Z806 78),(R (R (R Z4968 u12 12) u76 76) u87 87),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R Z1863 u40 40),Z6374,(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨Z2645,(R Z7648 u24 24),Z2645,Z2645⟩,Z3616⟩,⟨⟨Z1137,(R (R Z5054 u12 12) u76 76),Z1137,Z1137⟩,⟨(R Z2020 u40 40),(R (R Z6820 u24 24) u94 94),(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2793,(R (R Z7831 u64 64) u128 128),Z2793,Z2793⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z1248 u72 72) u84 84) u87 87),(R Z5230 u87 87),(R (R (R Z1248 u72 72) u84 84) u87 87),(R (R (R Z1248 u72 72) u84 84) u87 87)⟩,⟨Z2089,(R (R Z6882 u64 64) u128 128),Z2089,Z2089⟩,(R (R (R Z2866 u24 24) u40 40) u64 64)⟩,⟨⟨(R u65 Z227 65),(R Z4293 u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1452 90),(R Z5450 u22 22),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u45 Z2308 45),(R Z7324 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3087⟩,⟨⟨(R u107 Z557 107),Z4702,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R Z1674 u94 94) u128 128),Z5750,(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,⟨(R u113 Z2518 113),Z7496,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3395⟩,⟨⟨Z941,(R (R Z5002 u12 12) u76 76),Z941,Z941⟩,⟨Z1890,(R Z6574 u94 94),Z1890,Z1890⟩,⟨(R Z2680 u84 84),(R (R (R Z7687 u24 24) u64 64) u128 128),(R Z2680 u84 84),(R Z2680 u84 84)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4065 u12 12) u76 76) u87 87),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u90 Z1336 90),Z5271,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2177,(R (R (R Z7026 u40 40) u64 64) u128 128),Z2177,Z2177⟩,(R Z2892 u128 128)⟩,⟨⟨(R Z296 u72 72),(R Z4378 u87 87),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1509,(R Z5537 u87 87),Z1509,Z1509⟩,⟨(R u45 Z2330 45),(R (R Z7363 u16 16) u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u109 Z664 109),(R (R Z4933 u12 12) u76 76),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1755,Z5860,Z1755,Z1755⟩,⟨(R u113 Z2551 113),(R (R Z7530 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3495⟩,⟨⟨Z998,(R (R Z5019 u12 12) u76 76),Z998,Z998⟩,⟨(R Z1965 u40 40),(R (R (R Z6670 u40 40) u64 64) u128 128),(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨Z2742,(R (R (R Z7740 u64 64) u94 94) u128 128),Z2742,Z2742⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4088 u12 12) u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1371,(R (R Z5329 u84 84) u87 87),Z1371,Z1371⟩,⟨(R u43 Z2224 43),(R (R (R Z7117 u24 24) u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u90 Z2979 90)⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z4518,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1575,(R Z5579 u87 87),Z1575,Z1575⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3189⟩,⟨⟨(R Z748 u16 16),(R (R (R Z4954 u12 12) u22 22) u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1807,(R (R Z6165 u64 64) u128 128),Z1807,Z1807⟩,⟨(R u113 Z2605 113),(R Z7600 u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3572⟩,⟨⟨(R Z1090 u87 87),(R (R Z5038 u12 12) u76 76),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1988,Z6779,Z1988,Z1988⟩,⟨Z2776,(R (R (R Z7790 u64 64) u94 94) u128 128),Z2776,Z2776⟩,Z3767⟩⟩,⟨⟨⟨(R u8 Z154 8),(R Z4200 u87 87),(R u8 Z154 8),(R u8 Z154 8)⟩,⟨Z1404,(R Z5376 u84 84),Z1404,Z1404⟩,⟨(R u43 Z2245 43),(R (R Z7166 u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u127 (R u107 Z3031 107) 127)⟩,⟨⟨(R (R (R Z485 u12 12) u14 14) u26 26),Z4608,(R (R (R Z485 u12 12) u14 14) u26 26),(R (R (R Z485 u12 12) u14 14) u26 26)⟩,⟨(R u127 Z1614 127),Z5699,(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u49 Z2495 49),(R Z7435 u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3322⟩,⟨⟨(R (R Z828 u72 72) u76 76),(R (R (R Z4972 u12 12) u76 76) u87 87),(R (R Z828 u72 72) u76 76),(R (R Z828 u72 72) u76 76)⟩,⟨Z1873,(R (R Z6446 u64 64) u128 128),Z1873,Z1873⟩,⟨Z2651,(R (R Z7658 u24 24) u94 94),Z2651,Z2651⟩,Z3620⟩,⟨⟨(R Z1145 u94 94),(R Z5199 u84 84),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2026,(R Z6825 u24 24),Z2026,Z2026⟩,⟨(R Z2813 u63 63),(R (R (R Z7842 u40 40) u64 64) u128 128),(R Z2813 u63 63),(R Z2813 u63 63)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3876,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1254,Z5249,Z1254,Z1254⟩,⟨(R Z2099 u72 72),(R (R (R Z6931 u16 16) u64 64) u128 128),(R Z2099 u72 72),(R Z2099 u72 72)⟩,Z2872⟩,⟨⟨(R u65 Z239 65),(R Z4300 u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1468,(R Z5458 u22 22),Z1468,Z1468⟩,⟨(R u45 Z2312 45),(R (R Z7335 u16 16) u24 24),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3099 u128 128)⟩,⟨⟨(R u45 Z631 45),Z4724,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5774,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2523 49),(R Z7504 u24 24),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3418⟩,⟨⟨Z959,(R (R Z5006 u12 12) u76 76),Z959,Z959⟩,⟨Z1913,(R Z6590 u94 94),Z1913,Z1913⟩,⟨(R u113 Z2708 113),(R (R (R Z7704 u64 64) u94 94) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4073 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u90 Z1343 90),Z5279,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2202,(R (R Z7036 u64 64) u128 128),Z2202,Z2202⟩,(R u113 Z2930 113)⟩,⟨⟨(R u8 Z305 8),(R Z4416 u87 87),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R Z1515 u94 94),(R Z5548 u87 87),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2335 45),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u127 (R u109 Z3147 109) 127)⟩,⟨⟨(R u78 Z710 78),(R (R (R (R Z4938 u12 12) u76 76) u84 84) u87 87),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1772,Z6014,Z1772,Z1772⟩,⟨(R u113 Z2555 113),(R Z7540 u40 40),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3501⟩,⟨⟨Z1005,(R (R Z5024 u12 12) u76 76),Z1005,Z1005⟩,⟨Z1970,Z6694,Z1970,Z1970⟩,⟨(R Z2756 u22 22),(R (R Z7753 u64 64) u128 128),(R Z2756 u22 22),(R Z2756 u22 22)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4100 u12 12) u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1387,(R (R Z5337 u84 84) u87 87),Z1387,Z1387⟩,⟨(R u107 Z2229 107),Z7130,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u90 Z2987 90)⟩,⟨⟨(R (R (R u8 Z376 8) u24 24) u40 40),Z4536,(R (R (R u8 Z376 8) u24 24) u40 40),(R (R (R u8 Z376 8) u24 24) u40 40)⟩,⟨Z1583,Z5659,Z1583,Z1583⟩,⟨(R (R Z2457 u16 16) u40 40),Z7401,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,(R (R Z3208 u94 94) u128 128)⟩,⟨⟨Z756,(R (R (R Z4958 u12 12) u22 22) u76 76),Z756,Z756⟩,⟨(R u107 Z1828 107),(R (R Z6257 u16 16) u94 94),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2616 113),(R (R Z7617 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3587⟩,⟨⟨Z1122,(R (R Z5043 u12 12) u76 76),Z1122,Z1122⟩,⟨Z1992,(R (R Z6792 u64 64) u128 128),Z1992,Z1992⟩,⟨Z2780,Z7798,Z2780,Z2780⟩,Z3794⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z4232,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1410,(R Z5388 u84 84),Z1410,Z1410⟩,⟨(R u107 Z2269 107),(R Z7203 u24 24),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u78 Z503 78),Z4628,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1626,Z5719,Z1626,Z1626⟩,⟨(R u113 Z2506 113),(R (R Z7452 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3327⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4976 u12 12) u76 76) u87 87),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1877,(R (R (R Z6489 u24 24) u64 64) u128 128),Z1877,Z1877⟩,⟨Z2659,(R (R (R Z7666 u24 24) u64 64) u128 128),Z2659,Z2659⟩,Z3637⟩,⟨⟨Z1160,(R Z5203 u84 84),Z1160,Z1160⟩,⟨(R Z2044 u111 111),(R Z6842 u40 40),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2819,(R (R Z7850 u64 64) u128 128),Z2819,Z2819⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4054 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1279 u26 26),Z5259,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z6976 u24 24) u40 40),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z2879⟩,⟨⟨(R u8 Z260 8),(R Z4324 u22 22),(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1474,(R Z5481 u22 22),Z1474,Z1474⟩,⟨(R u109 Z2317 109),(R (R Z7344 u16 16) u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3103 u128 128)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4925 u12 12) u76 76),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5781,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2527 49),(R Z7508 u24 24),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3463⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R (R Z5010 u12 12) u76 76),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨(R u109 Z1930 109),(R (R Z6625 u64 64) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2718 113),(R (R Z7729 u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4078 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u90 Z1353 90),Z5287,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u43 Z2212 43),Z7087,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2946⟩,⟨⟨(R u8 Z310 8),Z4484,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1523,(R Z5561 u87 87),Z1523,Z1523⟩,⟨(R u109 Z2358 109),(R (R Z7386 u16 16) u40 40),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3165⟩,⟨⟨(R u78 Z719 78),(R (R (R Z4943 u12 12) u76 76) u84 84),(R u78 Z719 78),(R u78 Z719 78)⟩,⟨Z1777,Z6058,Z1777,Z1777⟩,⟨Z2575,(R (R Z7560 u64 64) u128 128),Z2575,Z2575⟩,Z3519⟩,⟨⟨Z1056,(R (R Z5029 u12 12) u76 76),Z1056,Z1056⟩,⟨Z1976,Z6734,Z1976,Z1976⟩,⟨Z2764,(R (R Z7765 u64 64) u128 128),Z2764,Z2764⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4106 u12 12) u76 76),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1393,(R Z5360 u84 84),Z1393,Z1393⟩,⟨(R u107 Z2234 107),(R (R Z7151 u64 64) u128 128),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u90 Z2991 90)⟩,⟨⟨(R u1 Z411 1),Z4556,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1599,Z5666,Z1599,Z1599⟩,⟨Z2476,(R Z7414 u94 94),Z2476,Z2476⟩,(R u127 Z3252 127)⟩,⟨⟨(R Z772 u111 111),(R (R (R Z4962 u12 12) u22 22) u76 76),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1853,(R (R Z6346 u64 64) u128 128),Z1853,Z1853⟩,⟨Z2633,(R Z7639 u24 24),Z2633,Z2633⟩,Z3602⟩,⟨⟨Z1128,(R (R Z5048 u12 12) u76 76),Z1128,Z1128⟩,⟨Z1996,Z6801,Z1996,Z1996⟩,⟨Z2784,(R (R Z7816 u64 64) u128 128),Z2784,Z2784⟩,Z3811⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R (R Z4258 u84 84) u87 87),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1418,(R Z5398 u84 84),Z1418,Z1418⟩,⟨(R u107 Z2274 107),(R (R Z7289 u64 64) u128 128),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3052⟩,⟨⟨(R u43 Z525 43),Z4644,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z5728,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2510 113),(R (R Z7482 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3357⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4993 u12 12) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1881,Z6506,Z1881,Z1881⟩,⟨Z2666,(R (R Z7673 u24 24) u40 40),Z2666,Z2666⟩,Z3644⟩,⟨⟨Z1164,(R (R Z5208 u22 22) u87 87),Z1164,Z1164⟩,⟨Z2076,Z6858,Z2076,Z2076⟩,(R Z2836 u87 87),Z3858⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29392 ok29392)
