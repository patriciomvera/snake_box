import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s39344 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359007) (lf 107762877497400) (lf 57349)) (node (lf 11342766245) (lf 1080976073842098252) (lf 11342766245) (lf 11342766245)) (node (lf 59928551661581) (lf 8265060173910305767468) (lf 59928551661581) (lf 59928551661581)) (node (lf 13282160193960214593576) (lf 720652915320127496) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 110512261111943) (lf 3490125) (lf 846770199574429734) (lf 110512261111943)) (node (lf 1974445) (lf 1080962874132037648) (lf 1974445) (lf 1974445)) (node (lf 114912858317001) (lf 7822320309438543102010) (lf 114912858317001) (lf 114912858317001)) (node (lf 69826572574799) (lf 1153025967338799112) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1204243) (lf 3473791) (lf 1098982775300456510) (lf 1204243)) (node (lf 11585104749883086422042) (lf 9371720695450234617886) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1777865) (lf 8265069198701746569292) (lf 1777865) (lf 1777865)) (node (lf 16443662549) (lf 1153029266142167052) (lf 16443662549) (lf 16443662549))) (node (node (lf 10551960982613777399822) (lf 1144021519011135528) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 125908377247941) (lf 8855247895680004816936) (lf 125908377247941) (lf 125908377247941)) (node (lf 9445746397715736690848) (lf 12617777247) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 9445872513899808129212) (lf 801722101290909716) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1335435) (lf 3309863) (lf 936856485370658884) (lf 1335435)) (node (lf 12550774955) (lf 1135030262339436640) (lf 12550774955) (lf 12550774955)) (node (lf 130306155323533) (lf 7600896326860307644468) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315742795) (lf 7231790284410349322248) (lf 7315742795) (lf 7315742795))) (node (node (lf 10403045515) (lf 3318163) (lf 846774597889441834) (lf 10403045515)) (node (lf 8929061900174174208146) (lf 123151745286160) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 679955) (lf 9298113878533520130106) (lf 679955) (lf 679955)) (node (lf 16040911055) (lf 6051198665889813790732) (lf 16040911055) (lf 16040911055))) (node (node (lf 696341) (lf 13086752784) (lf 1071986466303623276) (lf 696341)) (node (lf 9224218816401005428890) (lf 9297996769550045495326) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1728715) (lf 9298239993616737894484) (lf 1728715) (lf 1728715)) (node (lf 17248985321) (lf 1098966279539032078) (lf 17248985321) (lf 17248985321))) (node (node (lf 319523) (lf 1144013269854748707) (lf 319523) (lf 319523)) (node (lf 8486430125394151096454) (lf 1080956277062369320) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990887) (lf 1004400584444756004) (lf 1990887) (lf 1990887)) (node (lf 1153061708313116862) (lf 1098981673104474132) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 9463472261) (lf 3326265) (lf 846768000416923684) (lf 9463472261)) (node (lf 103915460059301) (lf 954849988058529808) (lf 103915460059301) (lf 103915460059301)) (node (lf 100949364644900102929465358) (lf 9298059832039456702516) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727060930661) (lf 6125057697579801018376) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 112711552835717) (lf 3342697) (lf 1062947375842525234) (lf 112711552835717)) (node (lf 134702859460787) (lf 1080977167783411728) (lf 134702859460787) (lf 134702859460787)) (node (lf 9003002017000365523092) (lf 954875276826345536) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192074449) (lf 140748226920460) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10671546503) (lf 107212987432990) (lf 10671546503) (lf 10671546503)) (node (lf 69823216705567) (lf 8855355976573503766558) (lf 69823216705567) (lf 69823216705567)) (node (lf 761933) (lf 122606285062156) (lf 761933) (lf 761933)) (node (lf 16980599019) (lf 1098981672701820942) (lf 16980599019) (lf 16980599019))) (node (node (lf 125906229469349) (lf 109962102112320) (lf 125906229469349) (lf 125906229469349)) (node (lf 128106595147913) (lf 9298167911833444024360) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852564549) (lf 1071972721200316458) (lf 7852564549) (lf 7852564549)) (node (lf 3219847) (lf 1062939682751217700) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10134560903) (lf 3195205) (lf 855787294299766820) (lf 10134560903)) (node (lf 1564843) (lf 94562295316496) (lf 1564843) (lf 1564843)) (node (lf 62127843434569) (lf 8855446060660679245876) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057823949) (lf 7674647250169005228040) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 113810124955787) (lf 3277173) (lf 114361826410552) (lf 113810124955787)) (node (lf 12013854871) (lf 7379454321087469649950) (lf 12013854871) (lf 12013854871)) (node (lf 1827015) (lf 1144037459110920256) (lf 1827015) (lf 1827015)) (node (lf 1990771) (lf 103363488710668) (lf 1990771) (lf 1990771))) (node (node (lf 3959676955) (lf 1134996726899245086) (lf 3959676955) (lf 3959676955)) (node (lf 1597507) (lf 6862963506918730334248) (lf 1597507) (lf 1597507)) (node (lf 1843297) (lf 116011094409236) (lf 1843297) (lf 1843297)) (node (lf 141304224768189) (lf 936836693356052500) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 11342766215) (lf 131954482479168) (lf 11342766215) (lf 11342766215)) (node (lf 5302214667) (lf 9297996777246626889772) (lf 5302214667) (lf 5302214667)) (node (lf 108203214782563847118569510) (lf 122609506680912) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3440913) (lf 882798996190953514) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 90119) (lf 3490079) (lf 134151156957240) (lf 90119)) (node (lf 128104447402121) (lf 1008919579315667022) (lf 128104447402121) (lf 128104447402121)) (node (lf 100344827939109294114947084) (lf 9298086849239174463532) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 128108608430249) (lf 7231754255613330292744) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 900812293645844612) (lf 3457359) (lf 1062940778772758566) (lf 900812293645844612)) (node (lf 63225878437907) (lf 900822184887795728) (lf 63225878437907) (lf 63225878437907)) (node (lf 132505178595529) (lf 9371846811632964010042) (lf 132505178595529) (lf 132505178595529)) (node (lf 13503521126143666995278) (lf 8560226073697495678984) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 10134659219) (lf 86863767650320) (lf 1062957276816310340) (lf 10134659219)) (node (lf 138001528627387) (lf 7822230222052832739358) (lf 138001528627387) (lf 138001528627387)) (node (lf 1007691) (lf 8855392030659290234956) (lf 1007691) (lf 1007691)) (node (lf 16980549861) (lf 1153051256375050252) (lf 16980549861) (lf 16980549861))) (node (node (lf 105014166282383) (lf 837768497676632116) (lf 105014166282383) (lf 105014166282383)) (node (lf 7822338331541218279556) (lf 7379535391378320605224) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 876647) (lf 122608701145156) (lf 876647) (lf 876647)) (node (lf 69826975227967) (lf 1153019371074240532) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 7158066364012550996100) (lf 3195179) (lf 140750643003460) (lf 7158066364012550996100)) (node (lf 15772115115) (lf 1135039060579942512) (lf 15772115115) (lf 15772115115)) (node (lf 130306960629901) (lf 9297996781644673400884) (lf 130306960629901) (lf 130306960629901)) (node (lf 7181262891) (lf 738678308946083848) (lf 7181262891) (lf 7181262891))) (node (node (lf 7453250302387237781643) (lf 3473761) (lf 1044928579018096682) (lf 7453250302387237781643)) (node (lf 64325255864371) (lf 918844280247222288) (lf 64325255864371) (lf 64325255864371)) (node (lf 1728659) (lf 9371954898024021098554) (lf 1728659) (lf 1728659)) (node (lf 62129856946281) (lf 1153002877862707212) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 117110136283269) (lf 116561319460880) (lf 140753864458356) (lf 117110136283269)) (node (lf 139100906021037) (lf 927828389891932190) (lf 139100906021037) (lf 139100906021037)) (node (lf 1663131) (lf 9372026976508780085344) (lf 1663131) (lf 1663131)) (node (lf 140753864818904) (lf 846767998940528654) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 1368227) (lf 107214866481210) (lf 1368227) (lf 1368227)) (node (lf 57730333745221) (lf 7822320299542938452008) (lf 57730333745221) (lf 57730333745221)) (node (lf 1925283) (lf 122608164306980) (lf 1925283) (lf 1925283)) (node (lf 141304359002337) (lf 9003074038853966594068) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 10000375941) (lf 3522875) (lf 765702100364902436) (lf 10000375941)) (node (lf 130304812884139) (lf 1144001175226662928) (lf 130304812884139) (lf 130304812884139)) (node (lf 131405532684431) (lf 8855355988668131672116) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727060930605) (lf 7674584199774221926408) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 112161729912970) (lf 3162479) (lf 882808893003563058) (lf 112161729912970)) (node (lf 103915996881045) (lf 1135023662652096528) (lf 103915996881045) (lf 103915996881045)) (node (lf 680007) (lf 1144026463994478656) (lf 680007) (lf 680007)) (node (lf 16175194321) (lf 7231862344203410636812) (lf 16175194321) (lf 16175194321))) (node (node (lf 3825377289) (lf 918841536971112478) (lf 3825377289) (lf 3825377289)) (node (lf 17114325179) (lf 9298086841542593069086) (lf 17114325179) (lf 17114325179)) (node (lf 16980386013) (lf 950367282910494732) (lf 16980386013) (lf 16980386013)) (node (lf 17114816699) (lf 8781587005880947834894) (lf 17114816699) (lf 17114816699))) (node (node (lf 6641602578041397330052) (lf 112163272884288) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 128106595131529) (lf 9372080988917983051816) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443580645) (lf 122607492333618) (lf 16443580645) (lf 16443580645)) (node (lf 3326211) (lf 765703206855852070) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13355835527) (lf 3342661) (lf 1062952877159186468) (lf 13355835527)) (node (lf 1368207) (lf 954857684640038928) (lf 1368207) (lf 1368207)) (node (lf 62127843434513) (lf 9372026952319524274228) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104127590573) (lf 1044909887320424456) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13892706439) (lf 3187075) (lf 134153036005432) (lf 13892706439)) (node (lf 11946737814) (lf 8855193846986918133790) (lf 11946737814) (lf 11946737814)) (node (lf 1777753) (lf 8265060189303468556360) (lf 1777753) (lf 1777753)) (node (lf 16443662515) (lf 1071933684510556172) (lf 16443662515) (lf 16443662515))) (node (node (lf 12550627475) (lf 1144001175226966046) (lf 12550627475) (lf 12550627475)) (node (lf 1630403) (lf 7600833269868454576168) (lf 1630403) (lf 1630403)) (node (lf 1585320401457315920) (lf 140751649538068) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 141304224719085) (lf 1098966279941685268) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1384489) (lf 139651063988288) (lf 1384489) (lf 1384489)) (node (lf 13758980235) (lf 927836086473326636) (lf 13758980235) (lf 13758980235)) (node (lf 16040911047) (lf 134154580099188) (lf 16040911047) (lf 16040911047)) (node (lf 3391763) (lf 1071950180540858410) (lf 3391763) (lf 3391763))))) (node (node (node (node (lf 1204357) (lf 3227941) (lf 114361827065936) (lf 1204357)) (node (lf 15637749897) (lf 1008922877850550356) (lf 15637749897) (lf 15637749897)) (node (lf 114912724082829) (lf 9371900847131911159852) (lf 114912724082829) (lf 114912724082829)) (node (lf 128108474212521) (lf 720654014831771656) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1138699) (lf 3375445) (lf 936852087726800934) (lf 1138699)) (node (lf 92487031319405306755432466) (lf 1008908577555300368) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 132506252353741) (lf 9298077849736501100602) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203907735783) (lf 1153035862943596552) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12013756563) (lf 107213658325008) (lf 1062963873886077008) (lf 12013756563)) (node (lf 103916399583387) (lf 9371756724247253647390) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827037) (lf 9371954907919625748556) (lf 1827037) (lf 1827037)) (node (lf 16443547829) (lf 738678309348737038) (lf 16443547829) (lf 16443547829))) (node (node (lf 8191210140077751713934) (lf 927848737702264884) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1630279) (lf 8855274917277769089064) (lf 1630279) (lf 1630279)) (node (lf 942115) (lf 129757338665068) (lf 942115) (lf 942115)) (node (lf 14093884494345342271550) (lf 1098959680723943444) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 2483101701) (lf 3326251) (lf 1099005863165591656) (lf 2483101701)) (node (lf 24741897609229) (lf 1144052856904466556) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898132620) (lf 927840484519837748) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906726059) (lf 87970057486344) (lf 15906726059) (lf 15906726059))) (node (node (lf 42332338626571) (lf 3162467) (lf 882808892466692138) (lf 42332338626571)) (node (lf 31339638464533) (lf 927853678659469328) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762089264516544363790356) (lf 918844280247222336) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13577312605488510992464) (lf 87970325921804) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 954862087049461892) (lf 878296495940796446) (lf 1153051260938453072) (lf 954862087049461892)) (node (lf 138551150198964) (lf 1134993975837982750) (lf 138551150198964) (lf 138551150198964)) (node (lf 6510321749) (lf 122606285029384) (lf 6510321749) (lf 6510321749)) (node (lf 17181769944) (lf 9002812826777043746830) (lf 17181769944) (lf 17181769944))) (node (node (lf 29140078370853) (lf 954865386523361338) (lf 29140078370853) (lf 29140078370853)) (node (lf 99135164195684672269221896) (lf 8265060171711282511912) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1876069) (lf 116011094556710) (lf 1876069) (lf 1876069)) (node (lf 17249050865) (lf 765702107344224292) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 13221666949) (lf 3375425) (lf 846774597486788644) (lf 13221666949)) (node (lf 12684992653) (lf 92363272028176) (lf 12684992653) (lf 12684992653)) (node (lf 8781650092566125265038) (lf 8265069185507607035956) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 110016824868412175078228012) (lf 846767998537875464) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 17043571204107) (lf 3408241) (lf 140750106279986) (lf 17043571204107)) (node (lf 846776247694688404) (lf 1144037459110920208) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 581655) (lf 1135020364117164096) (lf 581655) (lf 581655)) (node (lf 141303419347153) (lf 846767998806310924) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1261056277933637652) (lf 954849988058832926) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 1564831) (lf 9371900839435329765406) (lf 1564831) (lf 1564831)) (node (lf 794719) (lf 140751649472524) (lf 794719) (lf 794719)) (node (lf 2072701) (lf 738678309751390228) (lf 2072701) (lf 2072701))) (node (node (lf 8412526040113556504708) (lf 116559171977280) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7969930299079227113608) (lf 7822230229749414133804) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906676933) (lf 14161510456) (lf 15906676933) (lf 15906676933)) (node (lf 3178761) (lf 882796797167697958) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1140924423) (lf 3457353) (lf 7674728330355460833316) (lf 1140924423)) (node (lf 1958031) (lf 1144008871808172048) (lf 1958031) (lf 1958031)) (node (lf 62128917192781) (lf 927843783054721082) (lf 62128917192781) (lf 62128917192781)) (node (lf 9298240007368016167084) (lf 882808890184990728) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 44531361898509) (lf 3416479) (lf 1062977062656868408) (lf 44531361898509)) (node (lf 4362543157) (lf 6862963501421172195358) (lf 4362543157) (lf 4362543157)) (node (lf 6510288969) (lf 8855392028460266979400) (lf 6510288969) (lf 6510288969)) (node (lf 68727329415253) (lf 936852085981970444) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1279072873453092876) (lf 810740296400142376) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 97926681079912863791333380) (lf 9297933724652820332584) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 141302345441489) (lf 116009886548010) (lf 141302345441489) (lf 141302345441489)) (node (lf 141304224522429) (lf 846766899831537684) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 31338833174537) (lf 1008916280780783688) (lf 31338833174537) (lf 31338833174537)) (node (lf 8634004080183119200394) (lf 1135001672419377196) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1908841) (lf 950373883738456132) (lf 1908841) (lf 1908841)) (node (lf 3473689) (lf 103366039699506) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1204359) (lf 3162407) (lf 134153036365940) (lf 1204359)) (node (lf 10994736881380184383522) (lf 1144030864524427348) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 130306155323589) (lf 9372026947921477763116) (lf 130306155323589) (lf 130306155323589)) (node (lf 15638012073) (lf 720657313366704136) (lf 15638012073) (lf 15638012073))) (node (node (lf 9597722763) (lf 3539285) (lf 1098981674312433702) (lf 9597722763)) (node (lf 102816485367955) (lf 109955995140112) (lf 102816485367955) (lf 102816485367955)) (node (lf 1080987069898670284) (lf 8855364999165921312826) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 16175194319) (lf 846754804666581004) (lf 16175194319) (lf 16175194319))) (node (node (lf 5704425491) (lf 102258473984016) (lf 1062977068025610344) (lf 5704425491)) (node (lf 7010609527555859234970) (lf 7600896314765679738910) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1810587) (lf 9298167932724164952142) (lf 1810587) (lf 1810587)) (node (lf 139104664330421) (lf 882793497424855054) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 15033704606) (lf 954870335466537012) (lf 15033704606) (lf 15033704606)) (node (lf 13490512007) (lf 918826688061112360) (lf 13490512007) (lf 13490512007)) (node (lf 1990885) (lf 17181597856) (lf 1990885) (lf 1990885)) (node (lf 140204578824383) (lf 936852086518841364) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 4630618117) (lf 3277107) (lf 140753327358060) (lf 4630618117)) (node (lf 11611234469) (lf 837756396002066448) (lf 11611234469) (lf 11611234469)) (node (lf 61028331806735) (lf 1135006070465888308) (lf 61028331806735) (lf 61028331806735)) (node (lf 16846250155) (lf 1044923083607834632) (lf 16846250155) (lf 16846250155))) (node (node (lf 42334217707533) (lf 3424615) (lf 1071960076816597034) (lf 42334217707533)) (node (lf 11363716797751741530132) (lf 1135019264605519888) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 9003002018649834406084) (lf 1080973869248479296) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192107241) (lf 1044923083876270092) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 253975) (lf 837759151492251678) (lf 253975) (lf 253975)) (node (lf 1564735) (lf 9298059819944828796958) (lf 1564735) (lf 1564735)) (node (lf 6241820749) (lf 950373879711924232) (lf 6241820749) (lf 6241820749)) (node (lf 8389615675) (lf 936852086116188174) (lf 8389615675) (lf 8389615675))) (node (node (lf 88255274414891845003001860) (lf 1080971125435793466) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 114912455614661) (lf 8265096200508301541416) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047258149) (lf 116011094589482) (lf 7047258149) (lf 7047258149)) (node (lf 1157564759124345056) (lf 855774099891798052) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 1006706695) (lf 3506497) (lf 1044925280483213348) (lf 1006706695)) (node (lf 130303739076749) (lf 1134999473395925008) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750412365) (lf 8265096207105371308084) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104127639757) (lf 765686707202113544) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9961376916589078724614) (lf 3506545) (lf 9003083062545895768114) (lf 9961376916589078724614)) (node (lf 9002857884217955877012) (lf 6346436652957855711262) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1777863) (lf 1135023662652096576) (lf 1777863) (lf 1777863)) (node (lf 17248952553) (lf 1153014972490792972) (lf 17248952553) (lf 17248952553))) (node (node (lf 253979) (lf 1008893184392585246) (lf 253979) (lf 253979)) (node (lf 175926223028280) (lf 9298239963929923944478) (lf 175926223028280) (lf 175926223028280)) (node (lf 1843423) (lf 122608164126734) (lf 1843423) (lf 1843423)) (node (lf 1711436586065690716) (lf 87970862792724) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 10847144904496058220550) (lf 123156241842240) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8560262142083443753096) (lf 7379535393577343860780) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15369543845) (lf 134155384815672) (lf 15369543845) (lf 15369543845)) (node (lf 3293455) (lf 140748629737510) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4899086345) (lf 3375437) (lf 8781713118765142343716) (lf 4899086345)) (node (lf 16040386703) (lf 918833285130780688) (lf 16040386703) (lf 16040386703)) (node (lf 53331750363153) (lf 1135009369000771642) (lf 53331750363153) (lf 53331750363153)) (node (lf 9298240007367613317292) (lf 1071960074534895624) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10035389073414974177288) (lf 3539325) (lf 882809993186279486) (lf 10035389073414974177288)) (node (lf 1531963) (lf 7822194193255813709854) (lf 1531963) (lf 1531963)) (node (lf 14564368585) (lf 9371954905720602493000) (lf 14564368585) (lf 14564368585)) (node (lf 13724904574675183108148) (lf 1098981672567603212) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 156136825323532) (lf 900827139132686376) (lf 156136825323532) (lf 156136825323532)) (node (lf 125907840344261) (lf 7527082322370501181480) (lf 125907840344261) (lf 125907840344261)) (node (lf 9445746397716005191888) (lf 14161281080) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 139104127525053) (lf 846767999343181844) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 57728185999397) (lf 927853686511222860) (lf 57728185999397) (lf 57728185999397)) (node (lf 59928551710733) (lf 9298059827641410191404) (lf 59928551710733) (lf 59928551710733)) (node (lf 13282160193960349040680) (lf 1062965524495695952) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3440925) (lf 1098976176351641650) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 90117) (lf 3408159) (lf 114359947362360) (lf 90117)) (node (lf 92919941079177) (lf 1135019269370642508) (lf 92919941079177) (lf 92919941079177)) (node (lf 100344827939109294114947140) (lf 8855355984270085161004) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175145191) (lf 630578718380752904) (lf 16175145191) (lf 16175145191))) (node (node (lf 110512261111941) (lf 3359055) (lf 846774597621006374) (lf 110512261111941)) (node (lf 1974441) (lf 1135006070465789968) (lf 1974441) (lf 1974441)) (node (lf 123709085573325) (lf 8265042167208377647162) (lf 123709085573325) (lf 123709085573325)) (node (lf 69826438324303) (lf 7674728314962298044424) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1543675923) (lf 3506559) (lf 140750240579646) (lf 1543675923)) (node (lf 94905178124557991190806554) (lf 6862999530218191224862) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 761931) (lf 8855365009061525962828) (lf 761931) (lf 761931)) (node (lf 16443662517) (lf 8707800028486463782924) (lf 16443662517) (lf 16443662517))) (node (node (lf 10551960982613777367054) (lf 94568939257900) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 117111747289221) (lf 9297969753449839362088) (lf 117111747289221) (lf 117111747289221)) (node (lf 843877) (lf 14966816928) (lf 843877) (lf 843877)) (node (lf 9335178535360133824700) (lf 846774596413046804) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1597579) (lf 3326247) (lf 1044942876427747396) (lf 1597579)) (node (lf 15772000427) (lf 1135030264486920288) (lf 15772000427) (lf 15772000427)) (node (lf 130306960629957) (lf 7822257255745224917044) (lf 130306960629957) (lf 130306960629957)) (node (lf 7315742763) (lf 7674512142180183867400) (lf 7315742763) (lf 7315742763))) (node (node (lf 11476787339) (lf 3375457) (lf 9002812842170206535722) (lf 11476787339)) (node (lf 1482805) (lf 131948912050192) (lf 1482805) (lf 1482805)) (node (lf 1745107) (lf 9371900854828492554298) (lf 1745107) (lf 1745107)) (node (lf 17114718415) (lf 666609714423037964) (lf 17114718415) (lf 17114718415))) (node (node (lf 5704687637) (lf 109964249595920) (lf 1099008064067895404) (lf 5704687637)) (node (lf 9224227823600260169882) (lf 9371783745845017919518) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2056403) (lf 9372026969911710318676) (lf 2056403) (lf 2056403)) (node (lf 17248985305) (lf 140748226936846) (lf 17248985305) (lf 17248985305))) (node (node (lf 352291) (lf 1144013269854871604) (lf 352291) (lf 352291)) (node (lf 1646665) (lf 1134999473396121640) (lf 1646665) (lf 1646665)) (node (lf 1892547) (lf 116009483042852) (lf 1892547) (lf 1892547)) (node (lf 1148555359906676926) (lf 140750106034196) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 10000343173) (lf 3359035) (lf 8560036937906308562980) (lf 10000343173)) (node (lf 95119232770189) (lf 1008893184392282128) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644900102929432590) (lf 9371846808334429126708) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129722662989) (lf 738665109437841416) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 94567463469188) (lf 3178861) (lf 1098976173398360114) (lf 94567463469188)) (node (lf 99517816152213) (lf 1135020364117164048) (lf 99517816152213) (lf 99517816152213)) (node (lf 729159) (lf 1008918473160097856) (lf 729159) (lf 729159)) (node (lf 16175194345) (lf 6567779557548658819084) (lf 16175194345) (lf 16175194345))) (node (node (lf 1302679) (lf 900806791724818462) (lf 1302679) (lf 1302679)) (node (lf 1432213954964701214) (lf 9298077834343338311710) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 1024093) (lf 950357387305697292) (lf 1024093) (lf 1024093)) (node (lf 16980598971) (lf 140750105985038) (lf 16980598971) (lf 16980598971))) (node (node (lf 99517413499013) (lf 109964249595968) (lf 99517413499013) (lf 99517413499013)) (node (lf 128107132035269) (lf 9371954888128416448552) (lf 128107132035269) (lf 128107132035269)) (node (lf 7852564517) (lf 1098994318964588586) (lf 7852564517) (lf 7852564517)) (node (lf 3227907) (lf 1071946882005975076) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11208302727) (lf 3227973) (lf 882808892064038948) (lf 11208302727)) (node (lf 1400975) (lf 900814488306286608) (lf 1400975) (lf 1400975)) (node (lf 44535523123217) (lf 9298167918430513791028) (lf 44535523123217) (lf 44535523123217)) (node (lf 139104396091597) (lf 9002812823478508863496) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 13892706443) (lf 3342709) (lf 127555966140472) (lf 13892706443)) (node (lf 12819161239) (lf 7527028273677414498334) (lf 12819161239) (lf 12819161239)) (node (lf 1826967) (lf 1135039055815114816) (lf 1826967) (lf 1826967)) (node (lf 7852679219) (lf 882782497342423052) (lf 7852679219) (lf 7852679219))) (node (node (lf 10671579283) (lf 1135014319085289502) (lf 10671579283) (lf 10671579283)) (node (lf 565315) (lf 774711499179786280) (lf 565315) (lf 565315)) (node (lf 12986944728738600517712) (lf 122608164175892) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 139105067245805) (lf 1044923084413141012) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 15503532199) (lf 138549404860480) (lf 15503532199) (lf 15503532199)) (node (lf 99740291179273090748661770) (lf 9371783753541599313964) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040927463) (lf 129756533588076) (lf 16040927463) (lf 16040927463)) (node (lf 3457297) (lf 936842191719497770) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522847) (lf 17181179960) (lf 77978150488493595035746308)) (node (lf 11342749833) (lf 1135020366734786638) (lf 11342749833) (lf 11342749833)) (node (lf 100344827939109294114897932) (lf 8265096202707324796972) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16175145189) (lf 7674476113383164837896) (lf 16175145189) (lf 16175145189))) (node (node (lf 900812293645844612) (lf 3490127) (lf 140748628885542) (lf 900812293645844612)) (node (lf 11289668610479358230546) (lf 918836583665713168) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 132506252353743) (lf 7822338323837052616762) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203907735787) (lf 8707800026287440527368) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10403094675) (lf 89620801110032) (lf 1071964476071067716) (lf 10403094675)) (node (lf 103916399648939) (lf 8264952079822667284510) (lf 103916399648939) (lf 103916399648939)) (node (lf 614427) (lf 9298113888429124780108) (lf 614427) (lf 614427)) (node (lf 16980549845) (lf 1153052355886694412) (lf 16980549845) (lf 16980549845))) (node (node (lf 8191210140627843104918) (lf 878304193998700596) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8412634141899923931268) (lf 7527109343968265453608) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 942183) (lf 122609506451536) (lf 942183) (lf 942183)) (node (lf 14093884496544902529118) (lf 103364025581588) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1089541) (lf 3244331) (lf 1062963872007028816) (lf 1089541)) (node (lf 15771984011) (lf 1144046257687216240) (lf 15771984011) (lf 15771984011)) (node (lf 8707854109071898132676) (lf 9371783757939645825076) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040960235) (lf 747685508200841224) (lf 16040960235) (lf 16040960235))) (node (node (lf 1155085) (lf 3490145) (lf 1062942977796014122) (lf 1155085)) (node (lf 29140480991253) (lf 954873077803057168) (lf 29140480991253) (lf 29140480991253)) (node (lf 1744981) (lf 9298239979323086733370) (lf 1744981) (lf 1744981)) (node (lf 62129856946257) (lf 738678309214519308) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 98966046916740) (lf 131954482479120) (lf 8707800059272789360708) (lf 98966046916740)) (node (lf 139100905971885) (lf 954849988058808350) (lf 139100905971885) (lf 139100905971885)) (node (lf 2056347) (lf 9372081019704308629600) (lf 2056347) (lf 2056347)) (node (lf 17181868264) (lf 846770197963816974) (lf 17181868264) (lf 17181868264))) (node (node (lf 1400995) (lf 900827140340645946) (lf 1400995) (lf 1400995)) (node (lf 57729259970569) (lf 8265042157312772997160) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990851) (lf 1098994318561935396) (lf 1990851) (lf 1990851)) (node (lf 17249067249) (lf 1153051256911921172) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 11074117765) (lf 3211583) (lf 846770199440212004) (lf 11074117765)) (node (lf 12684992677) (lf 774711497837576208) (lf 12684992677) (lf 12684992677)) (node (lf 8781650092566125297862) (lf 9298077846437966217268) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129722466349) (lf 8560027915313891016712) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 918828891447050372) (lf 3285391) (lf 1044938479589195826) (lf 918828891447050372)) (node (lf 134702859460773) (lf 1144030862041055248) (lf 134702859460773) (lf 134702859460773)) (node (lf 974931) (lf 954876376337989696) (lf 974931) (lf 974931)) (node (lf 141303419347177) (lf 9002749775282748817420) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 5973155861) (lf 927848736225869854) (lf 5973155861) (lf 5973155861)) (node (lf 12819325087) (lf 8265096195010743402526) (lf 12819325087) (lf 12819325087)) (node (lf 14832804045) (lf 950373879980359692) (lf 14832804045) (lf 14832804045)) (node (lf 16846315707) (lf 1153035863346249742) (lf 16846315707) (lf 16846315707))) (node (node (lf 8412526040113757855906) (lf 113260637044800) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 128107668971721) (lf 6862999537914772619308) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638241477) (lf 1062965522482430002) (lf 15638241477) (lf 15638241477)) (node (lf 3350935) (lf 801732003874881574) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13356032135) (lf 3375433) (lf 1071960076413943844) (lf 13356032135)) (node (lf 1958055) (lf 1008900880973791248) (lf 1958055) (lf 1958055)) (node (lf 53331750395977) (lf 9372080995515052818484) (lf 53331750395977) (lf 53331750395977)) (node (lf 130307497500845) (lf 1062924286098341896) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 13892837519) (lf 3219847) (lf 17181409336) (lf 13892837519)) (node (lf 12752044182) (lf 9297915704756752678942) (lf 12752044182) (lf 12752044182)) (node (lf 6510288981) (lf 9371864833728054919240) (lf 6510288981) (lf 6510288981)) (node (lf 16846315699) (lf 1098955282677432332) (lf 16846315699) (lf 16846315699))) (node (node (lf 12550627467) (lf 1144021518340046878) (lf 12550627467) (lf 12550627467)) (node (lf 1663171) (lf 7822194198753371848744) (lf 1663171) (lf 1663171)) (node (lf 141302345474257) (lf 116009483894820) (lf 141302345474257) (lf 141302345474257)) (node (lf 141304224719037) (lf 140748226986004) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 31338833174565) (lf 918844288233209928) (lf 31338833174565) (lf 31338833174565)) (node (lf 15772278987) (lf 954857684640202796) (lf 15772278987) (lf 15772278987)) (node (lf 16040911015) (lf 17181597884) (lf 16040911015) (lf 16040911015)) (node (lf 3375385) (lf 1098971778305130538) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1335429) (lf 3260709) (lf 127555966599272) (lf 1335429)) (node (lf 1044928033423917192) (lf 1080980471888609364) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 130305886871749) (lf 9298167914032467279916) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175145161) (lf 846754804398145544) (lf 16175145161) (lf 16175145161))) (node (node (lf 1006739467) (lf 3391829) (lf 1044938478783889446) (lf 1006739467)) (node (lf 12550840499) (lf 1080966172666970128) (lf 12550840499) (lf 12550840499)) (node (lf 132506252353737) (lf 9371864826031473524794) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194343) (lf 1153052355618258952) (lf 16175194343) (lf 16175194343))) (node (node (lf 7748434236364146507923) (lf 107213926793232) (lf 1071971073140834384) (lf 7748434236364146507923)) (node (lf 105015911276715) (lf 837756396404949022) (lf 105015911276715) (lf 105015911276715)) (node (lf 1810643) (lf 9372081008709192351820) (lf 1810643) (lf 1810643)) (node (lf 16443416757) (lf 747685508603494414) (lf 16443416757) (lf 16443416757))) (node (node (lf 1319070) (lf 954862082686615587) (lf 1319070) (lf 1319070)) (node (lf 5302198343) (lf 9297996775047603634216) (lf 5302198343) (lf 5302198343)) (node (lf 106994141370981130044981282) (lf 130856850292846) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 115457101795695841518534718) (lf 140747420925972) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4630585349) (lf 3162419) (lf 140753058922600) (lf 4630585349)) (node (lf 59926403964965) (lf 756691601501437968) (lf 59926403964965) (lf 59926403964965)) (node (lf 8707854107422429315212) (lf 954862082686713908) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16846282987) (lf 103364831543304) (lf 16846282987) (lf 16846282987))) (node (node (lf 1140957189) (lf 3195235) (lf 936852087995236394) (lf 1140957189)) (node (lf 64325255864357) (lf 954875276826345488) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726248130400632852) (lf 927851479636181056) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1657386792662171728) (lf 103364831576076) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 116560313360516) (lf 810737553727979550) (lf 1153052360450097232) (lf 116560313360516)) (node (lf 138551150198956) (lf 1144001175226941470) (lf 138551150198956) (lf 138551150198956)) (node (lf 6510321741) (lf 950352988990685192) (lf 6510321741) (lf 6510321741)) (node (lf 2056315) (lf 103363622928398) (lf 2056315) (lf 2056315))) (node (node (lf 88253503491431971867082756) (lf 954870335869190202) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 99135754527523827993837576) (lf 9298077839840896450600) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7315726437) (lf 122608164323366) (lf 7315726437) (lf 7315726437)) (node (lf 17249050849) (lf 801730904363253796) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 13221798021) (lf 3408193) (lf 9002812838871671652388) (lf 13221798021)) (node (lf 15906349229) (lf 918826688060915728) (lf 15906349229) (lf 15906349229)) (node (lf 8781650092016033906830) (lf 8855364995867386429492) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104396091627) (lf 7674593206973476683784) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 17043571204103) (lf 3441009) (lf 9002893911361545863218) (lf 17043571204103)) (node (lf 1098981675319574692) (lf 1135039055815114768) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 974871) (lf 1144027563506122816) (lf 974871) (lf 974871)) (node (lf 17248952557) (lf 1153012773467504652) (lf 17248952557) (lf 17248952557))) (node (node (lf 1261056277933637640) (lf 954870333990141982) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 2089151) (lf 8855446048566051340318) (lf 2089151) (lf 2089151)) (node (lf 778319) (lf 122606285078542) (lf 778319) (lf 778319)) (node (lf 14020088513050675347548) (lf 747685509006147604) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1368103) (lf 116553870237760) (lf 1368103) (lf 1368103)) (node (lf 8560226109437932765320) (lf 9297969755648862617644) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906676901) (lf 14966816824) (lf 15906676901) (lf 15906676901)) (node (lf 3293449) (lf 1044926383753330726) (lf 3293449) (lf 3293449)))) (node (node (node (lf 22541129293831) (lf 3490121) (lf 1153029267752779812) (lf 22541129293831)) (node (lf 11476983951) (lf 837768490630152208) (lf 11476983951) (lf 11476983951)) (node (lf 53331750395921) (lf 954865381221597242) (lf 53331750395921) (lf 53331750395921)) (node (lf 8855504637150434525356) (lf 936852085713534984) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 44531361898505) (lf 3441021) (lf 1071986461069115448) (lf 44531361898505)) (node (lf 3825639465) (lf 774706001621647390) (lf 3825639465) (lf 3825639465)) (node (lf 794713) (lf 9298113886230101524552) (lf 794713) (lf 794713)) (node (lf 68727329300565) (lf 1044938477039058956) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 156136825372692) (lf 878304193193394216) (lf 156136825372692) (lf 156136825372692)) (node (lf 97926681115941660810297348) (lf 9371720700947792756776) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123709622460577) (lf 122606956314666) (lf 123709622460577) (lf 123709622460577)) (node (lf 139104664527069) (lf 7231862348601457147924) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 57728185999399) (lf 1080973874818842696) (lf 57728185999399) (lf 57728185999399)) (node (lf 1679437) (lf 1144008871808335916) (lf 1679437) (lf 1679437)) (node (lf 62129454227529) (lf 1062965523690389572) (lf 62129454227529) (lf 62129454227529)) (node (lf 3522841) (lf 882803394237464626) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1335431) (lf 3211559) (lf 17181409440) (lf 1335431)) (node (lf 10994736873683535806474) (lf 1144030862041055299) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 114912724033677) (lf 9372080991117006307372) (lf 114912724033677) (lf 114912724033677)) (node (lf 8855486620552901755048) (lf 6051198663690790535176) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10403029131) (lf 3359067) (lf 140750106181670) (lf 10403029131)) (node (lf 133603213615283) (lf 112155286831120) (lf 133603213615283) (lf 133603213615283)) (node (lf 1080987069898670280) (lf 9371873833230728282170) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 17114718443) (lf 8707502790911056789516) (lf 17114718443) (lf 17114718443))) (node (node (lf 46732801122323) (lf 102259078152208) (lf 1071984267280367720) (lf 46732801122323)) (node (lf 9224227824150620029098) (lf 7822257243650597011486) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827019) (lf 9298239990318203011150) (lf 1827019) (lf 1827019)) (node (lf 9298262528114529304756) (lf 936836692953399310) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 15033704606) (lf 1008913530995081268) (lf 15033704606) (lf 15033704606)) (node (lf 15503843527) (lf 927833887450071080) (lf 15503843527) (lf 15503843527)) (node (lf 1876163) (lf 17181696160) (lf 1876163) (lf 1876163)) (node (lf 1153061709118554334) (lf 1044938477575929876) (lf 1153061709118554334) (lf 1153061709118554334)))) (node (node (node (lf 2483200005) (lf 3326259) (lf 1099009161700474990) (lf 2483200005)) (node (lf 12684992683) (lf 86865713807376) (lf 12684992683) (lf 12684992683)) (node (lf 61028197556239) (lf 1144013269854847028) (lf 61028197556239) (lf 61028197556239)) (node (lf 15772246187) (lf 1062937482117349384) (lf 15772246187) (lf 15772246187))) (node (node (lf 5167751181) (lf 3178857) (lf 1098981674580869162) (lf 5167751181)) (node (lf 11363716797751741415444) (lf 1144026463994478608) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 8117540287063797563540) (lf 1135017065582231616) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192107217) (lf 1062937482385784844) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 188423) (lf 837756396606275614) (lf 188423) (lf 188423)) (node (lf 35738356244511) (lf 9371846796239801221150) (lf 35738356244511) (lf 35738356244511)) (node (lf 8389369941) (lf 1004417075240370184) (lf 8389369941) (lf 8389369941)) (node (lf 8523833403) (lf 1044938477173276686) (lf 8523833403) (lf 8523833403))) (node (node (lf 88255274414894044026257412) (lf 1135009371618508858) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 128106595147973) (lf 8855392010868080934952) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852630117) (lf 122608164356138) (lf 7852630117) (lf 7852630117)) (node (lf 3162371) (lf 882795697656070180) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617319431) (lf 3522881) (lf 1062939679261130788) (lf 2617319431)) (node (lf 130304812884109) (lf 1144006672784883728) (lf 130304812884109) (lf 130304812884109)) (node (lf 62127843434573) (lf 8855392017465150701620) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104127639725) (lf 846770197561163784) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9961593089371192508422) (lf 3539313) (lf 1153055656971763762) (lf 9961593089371192508422)) (node (lf 1098981675319459988) (lf 6641584558137745408030) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1777815) (lf 1144030862041055296) (lf 1777815) (lf 1777815)) (node (lf 16175145169) (lf 801717703244398604) (lf 16175145169) (lf 16175145169))) (node (node (lf 221203) (lf 1008913529518686238) (lf 221203) (lf 221203)) (node (lf 175926223028280) (lf 9372026940224896368670) (lf 175926223028280) (lf 175926223028280)) (node (lf 1827023) (lf 116009215361044) (lf 1827023) (lf 1827023)) (node (lf 1711436585663037532) (lf 103364831641620) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 10847144904496058220550) (lf 123151745310784) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1663051) (lf 7527109346167288709164) (lf 1663051) (lf 1663051)) (node (lf 7449944167) (lf 116011631607876) (lf 7449944167) (lf 7449944167)) (node (lf 3326223) (lf 801734202898137130) (lf 3326223) (lf 3326223)))) (node (node (node (lf 40134926016521) (lf 3391821) (lf 1153051257985663012) (lf 40134926016521)) (node (lf 16040583311) (lf 927840484519739408) (lf 16040583311) (lf 16040583311)) (node (lf 62127843385361) (lf 1144016568389730362) (lf 62127843385361) (lf 62127843385361)) (node (lf 1957999) (lf 1098981672299167752) (lf 1957999) (lf 1957999))) (node (node (lf 1225023080250851340) (lf 3359103) (lf 936853188714823742) (lf 1225023080250851340)) (node (lf 34638576115755) (lf 8264916051025648255006) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777877) (lf 9372026963314640552008) (lf 1777877) (lf 1777877)) (node (lf 112434676543674628493180980) (lf 140750105968652) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1302559) (lf 927848736896958504) (lf 1302559) (lf 1302559)) (node (lf 112713432342661) (lf 7600869298665473605672) (lf 112713432342661) (lf 112713432342661)) (node (lf 8302034753247350751392) (lf 14966587448) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 9445872513900345131228) (lf 765693304271880212) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 57727112224777) (lf 954875282128011340) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928820162629) (lf 9371846803936382615596) (lf 59928820162629) (lf 59928820162629)) (node (lf 108807456308923179341512744) (lf 1099008065611399276) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3473693) (lf 140749435043890) (lf 3473693) (lf 3473693)))))) (node (node (node (node (node (lf 155653) (lf 3440927) (lf 127554087092280) (lf 155653)) (node (lf 11342766217) (lf 1144026468625399884) (lf 11342766217) (lf 11342766217)) (node (lf 100344237589254090412032012) (lf 9298077842039919706156) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15638257865) (lf 846753704886501384) (lf 15638257865) (lf 15638257865))) (node (node (lf 92368171745412) (lf 3408207) (lf 103365233541158) (lf 92368171745412)) (node (lf 16107536552) (lf 1144013269854748688) (lf 16107536552) (lf 16107536552)) (node (lf 132505178595533) (lf 8855337977568157040698) (lf 132505178595533) (lf 132505178595533)) (node (lf 69826438291535) (lf 9002893888271801679880) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 3422724115) (lf 3539327) (lf 936856487249707076) (lf 3422724115)) (node (lf 105016045559987) (lf 810734798640676894) (lf 105016045559987) (lf 105016045559987)) (node (lf 1007709) (lf 9298086866831360507980) (lf 1007709) (lf 1007709)) (node (lf 139104664576213) (lf 1153035863212032012) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 88521357615247) (lf 107213926957100) (lf 88521357615247) (lf 88521357615247)) (node (lf 125907840311429) (lf 9371756729744811786280) (lf 125907840311429) (lf 125907840311429)) (node (lf 876645) (lf 122608298491966) (lf 876645) (lf 876645)) (node (lf 9445872510601273245884) (lf 8707664924895688933396) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1335443) (lf 3424553) (lf 1062957274937262148) (lf 1335443)) (node (lf 129205167038635) (lf 1144037461594194016) (lf 129205167038635) (lf 129205167038635)) (node (lf 121509793800333) (lf 8264979113515059462196) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449960523) (lf 8707529810309797806088) (lf 7449960523) (lf 7449960523))) (node (node (lf 11476885643) (lf 3408225) (lf 103365501976618) (lf 11476885643)) (node (lf 31339638579237) (lf 138546787123216) (lf 31339638579237) (lf 31339638579237)) (node (lf 1728707) (lf 8855446063959214129210) (lf 1728707) (lf 1728707)) (node (lf 9372026984762366017742) (lf 846758103201513484) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 5704687637) (lf 112163272884240) (lf 140753327587436) (lf 5704687637)) (node (lf 103916399665325) (lf 900806791725056030) (lf 103916399665325) (lf 103916399665325)) (node (lf 1728667) (lf 9372081013107238862932) (lf 1728667) (lf 1728667)) (node (lf 16443580633) (lf 846766899428884494) (lf 16443580633) (lf 16443580633))) (node (node (lf 417827) (lf 102258876825635) (lf 417827) (lf 417827)) (node (lf 57729796874309) (lf 1144006672785080360) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990891) (lf 122606552809508) (lf 1990891) (lf 1990891)) (node (lf 17249067261) (lf 1153025968144105492) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 11074084997) (lf 3391803) (lf 1153012775078117412) (lf 11074084997)) (node (lf 130303739125925) (lf 1080950779503951888) (lf 130303739125925) (lf 130303739125925)) (node (lf 100949364644899552838074382) (lf 7822338320538517733428) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129722662957) (lf 846766899026231304) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 112159649513604) (lf 3244397) (lf 140749434191922) (lf 112159649513604)) (node (lf 134702322573477) (lf 1008922871206674448) (lf 134702322573477) (lf 134702322573477)) (node (lf 974937) (lf 1080976068271767616) (lf 974937) (lf 974937)) (node (lf 141303419363537) (lf 738667308461096972) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1237127) (lf 900806791725080606) (lf 1237127) (lf 1237127)) (node (lf 1564859) (lf 9371864810638310735902) (lf 1564859) (lf 1564859)) (node (lf 15101305045) (lf 116011094343692) (lf 15101305045) (lf 15101305045)) (node (lf 17114816755) (lf 1153029266276384782) (lf 17114816755) (lf 17114816755))) (node (node (lf 125906229502117) (lf 112155286831139) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912455598217) (lf 9298239969427482083368) (lf 114912455598217) (lf 114912455598217)) (node (lf 6778560549) (lf 140751649718314) (lf 6778560549) (lf 6778560549)) (node (lf 3252619) (lf 1098968479770247204) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13355786375) (lf 3260741) (lf 936852087592583204) (lf 13355786375)) (node (lf 1958059) (lf 918828887084204048) (lf 1958059) (lf 1958059)) (node (lf 62128917192783) (lf 9371954894725486215220) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104396091565) (lf 103363220275208) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10671480967) (lf 3252619) (lf 129754989428792) (lf 10671480967)) (node (lf 12752142502) (lf 7822176178857304195102) (lf 12752142502) (lf 12752142502)) (node (lf 1630359) (lf 1144046255204073536) (lf 1630359) (lf 1630359)) (node (lf 7986896947) (lf 1044912086343680012) (lf 7986896947) (lf 7986896947))) (node (node (lf 10671579275) (lf 1144001175226703902) (lf 10671579275) (lf 10671579275)) (node (lf 614467) (lf 7379472340983537303592) (lf 614467) (lf 614467)) (node (lf 12986944728738600517712) (lf 950373880517230612) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 139105067245757) (lf 1062937482922655764) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1368199) (lf 138551552344128) (lf 1368199) (lf 1368199)) (node (lf 13893214411) (lf 900814488306450476) (lf 13893214411) (lf 13893214411)) (node (lf 15638257863) (lf 129757338894444) (lf 15638257863) (lf 15638257863)) (node (lf 3490065) (lf 1044928582776586282) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1106053) (lf 3178789) (lf 104466222415934) (lf 1106053)) (node (lf 15637749925) (lf 1135020368882270286) (lf 15637749925) (lf 15637749925)) (node (lf 114912724082885) (lf 8855392013067104190508) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638241481) (lf 8707493781512778776584) (lf 15638241481) (lf 15638241481))) (node (node (lf 109962438189190) (lf 3539279) (lf 855787294433984550) (lf 109962438189190)) (node (lf 11289920815357093109794) (lf 927843783054671888) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 123709085556937) (lf 8265060181606887161914) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192090831) (lf 8781587002582412951560) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 12013707411) (lf 86865915133968) (lf 140750643232836) (lf 12013707411)) (node (lf 103916399648923) (lf 8855247890182446678046) (lf 103916399648923) (lf 103916399648923)) (node (lf 1007643) (lf 9371900864724097204300) (lf 1007643) (lf 1007643)) (node (lf 16980549813) (lf 720657313769357326) (lf 16980549813) (lf 16980549813))) (node (node (lf 8191210140627843104910) (lf 98966985769012) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8412670170696942895236) (lf 7822257249148155150376) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 942187) (lf 127558315409512) (lf 942187) (lf 942187)) (node (lf 14093884496544902398014) (lf 936830091722686484) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 872488965) (lf 3260715) (lf 1098992669026058320) (lf 872488965)) (node (lf 8633913990596238000266) (lf 1144046259834699888) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8117504253868195217548) (lf 900818886352961588) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16846266603) (lf 765699906710355976) (lf 16846266603) (lf 16846266603))) (node (node (lf 1140957195) (lf 3514795) (lf 1098971775351849002) (lf 1140957195)) (node (lf 64324987412517) (lf 1135017065582231568) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327135043605) (lf 9372026955618059157562) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856913489) (lf 747685508469276684) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 116558232961156) (lf 138551552344080) (lf 1153035866970128452) (lf 116558232961156)) (node (lf 103916332548268) (lf 1008893184392560670) (lf 103916332548268) (lf 103916332548268)) (node (lf 9224371956932425629850) (lf 9372081028500401651824) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17181868248) (lf 1153014972625010702) (lf 17181868248) (lf 17181868248))) (node (node (lf 1466531) (lf 918841538850160698) (lf 1466531) (lf 1466531)) (node (lf 57729796874249) (lf 9371846801737359360040) (lf 57729796874249) (lf 57729796874249)) (node (lf 1597603) (lf 1099000915631702052) (lf 1597603) (lf 1597603)) (node (lf 17249067233) (lf 1153052356423565332) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 13221601413) (lf 3244351) (lf 9002776810074652622884) (lf 13221601413)) (node (lf 11611185293) (lf 810740295393411088) (lf 11611185293) (lf 11611185293)) (node (lf 8191291231262545068174) (lf 9371864822732938641460) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68726792233005) (lf 1153011673687425032) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 112161729912964) (lf 3342703) (lf 1062952878098710578) (lf 112161729912964)) (node (lf 134702859460757) (lf 1080987063388209168) (lf 134702859460757) (lf 134702859460757)) (node (lf 778263) (lf 1008919572671742016) (lf 778263) (lf 778263)) (node (lf 132507057856721) (lf 1153011673955860492) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1261038683465875464) (lf 954849988058570782) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 17114325179) (lf 8855392005370522796062) (lf 17114325179) (lf 17114325179)) (node (lf 16980353237) (lf 1062965519932293132) (lf 16980353237) (lf 16980353237)) (node (lf 16846250171) (lf 1153051256509267982) (lf 16846250171) (lf 16846250171))) (node (node (lf 8412490009117514285188) (lf 113262784528448) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128107132035209) (lf 810742495222071340) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638241445) (lf 1098994319501459506) (lf 15638241445) (lf 15638241445)) (node (lf 3514795) (lf 91270202982438) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7305658333200028598407) (lf 3408201) (lf 1098981674178215972) (lf 7305658333200028598407)) (node (lf 1564815) (lf 1080958476085461008) (lf 1564815) (lf 1564815)) (node (lf 62127843418185) (lf 900822184887844922) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104127393965) (lf 140746615619592) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 927828394254614662) (lf 3375485) (lf 1062957271447273528) (lf 927828394254614662)) (node (lf 104465551376534) (lf 9371702681051725103134) (lf 104465551376534) (lf 104465551376534)) (node (lf 5973385289) (lf 9298086864632337252424) (lf 5973385289) (lf 5973385289)) (node (lf 1126034063570387122) (lf 855787292689154060) (lf 1126034063570387122) (lf 1126034063570387122))) (node (node (lf 837756402512576650) (lf 774711505823563816) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1613893) (lf 8264916056523206393896) (lf 1613893) (lf 1613893)) (node (lf 123709890896033) (lf 122606553661476) (lf 123709890896033) (lf 123709890896033)) (node (lf 141304224653533) (lf 6567779561946705330196) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 22542605918217) (lf 927851487487967304) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893197963) (lf 1008900880973955116) (lf 13893197963) (lf 13893197963)) (node (lf 15503777959) (lf 17181696188) (lf 15503777959) (lf 15503777959)) (node (lf 3408153) (lf 140748898172970) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1597573) (lf 3309861) (lf 129754989854828) (lf 1597573)) (node (lf 1400875) (lf 1135023667417153620) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 9371954890327439704108) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175145129) (lf 7674485120582419595272) (lf 16175145129) (lf 16175145129))) (node (node (lf 2885787659) (lf 3424597) (lf 1062952877293404198) (lf 2885787659)) (node (lf 12148170899) (lf 1135009369000722448) (lf 12148170899) (lf 12148170899)) (node (lf 1008921229322191048) (lf 7822347331036307374138) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 140203907735759) (lf 720654015100207116) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1220629) (lf 98966985670672) (lf 1098992670905106512) (lf 1220629)) (node (lf 102816351084699) (lf 7379535385880762466334) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810635) (lf 9371900865823608832078) (lf 1810635) (lf 1810635)) (node (lf 139104664461525) (lf 765699907113009166) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 15033704606) (lf 954862087988478004) (lf 15033704606) (lf 15033704606)) (node (lf 13893181639) (lf 9371783751342576058408) (lf 13893181639) (lf 13893181639)) (node (lf 1892581) (lf 134154579869812) (lf 1892581) (lf 1892581)) (node (lf 141304358985967) (lf 855787293226024980) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1409392645) (lf 3195187) (lf 1071986464424575084) (lf 1409392645)) (node (lf 59926403964941) (lf 774706000279355408) (lf 59926403964941) (lf 59926403964941)) (node (lf 8707854109071898083468) (lf 1008905279020466228) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040943819) (lf 882793497022201864) (lf 16040943819) (lf 16040943819))) (node (node (lf 3020038157) (lf 3228003) (lf 1044938479052324906) (lf 3020038157)) (node (lf 64325255864341) (lf 1008918473160097808) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510330671253) (lf 954873077803057216) (lf 121510330671253) (lf 121510330671253)) (node (lf 1657386792662138960) (lf 882793497290637324) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1237015) (lf 878300893987373086) (lf 1237015) (lf 1237015)) (node (lf 1135011022429913260) (lf 8265042151815214858270) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 8389402717) (lf 116011094310920) (lf 8389402717) (lf 8389402717)) (node (lf 8523849851) (lf 1062927584633225230) (lf 8523849851) (lf 8523849851))) (node (node (lf 88255274414894044227608610) (lf 1008908582051905594) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 99135754527527676485877768) (lf 9371864816135868874792) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7852597349) (lf 950357389318963242) (lf 7852597349) (lf 7852597349)) (node (lf 141304224686305) (lf 90170691354660) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 7231862348606289805445) (lf 3440961) (lf 1153019372147982372) (lf 7231862348606289805445)) (node (lf 15906218125) (lf 927833887449874448) (lf 15906218125) (lf 15906218125)) (node (lf 1712209) (lf 9298086853637220974644) (lf 1712209) (lf 1712209)) (node (lf 132507057873101) (lf 8560036922513145774088) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 43432789811215) (lf 3457393) (lf 9002947954557074407474) (lf 43432789811215)) (node (lf 1098981675319574676) (lf 1144046255204073488) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1777875) (lf 1008922871206674496) (lf 1777875) (lf 1777875)) (node (lf 16175177937) (lf 765688906225369100) (lf 16175177937) (lf 16175177937))) (node (node (lf 1261056277933621256) (lf 1008893184392323102) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 17114325151) (lf 9298167906335885885470) (lf 17114325151) (lf 17114325151)) (node (lf 1040479) (lf 950352989393338382) (lf 1040479) (lf 1040479)) (node (lf 1711436586065756268) (lf 765699907515662356) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1324080283297005574) (lf 116561319460928) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 8560262138234951729288) (lf 9371756731943835041836) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443547845) (lf 129756532932664) (lf 16443547845) (lf 16443547845)) (node (lf 3178765) (lf 1062940782262845478) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2751537159) (lf 3244363) (lf 8707800041680603316260) (lf 2751537159)) (node (lf 16040419495) (lf 98960341893136) (lf 16040419495) (lf 16040419495)) (node (lf 62127843418129) (lf 1008908577555349562) (lf 62127843418129) (lf 62127843418129)) (node (lf 9298240007368015970476) (lf 1044938476770623496) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 44531361882121) (lf 3473789) (lf 1099008059235991608) (lf 44531361882121)) (node (lf 4362543145) (lf 7379472335485979164702) (lf 4362543145) (lf 4362543145)) (node (lf 729161) (lf 9371900862525073948744) (lf 729161) (lf 729161)) (node (lf 68727329169461) (lf 1062952875548573708) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 156136825372684) (lf 92369916002344) (lf 156136825372684) (lf 156136825372684)) (node (lf 97926681115943859833552900) (lf 6862999535715749363752) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 141302345441441) (lf 116010423418930) (lf 141302345441441) (lf 141302345441441)) (node (lf 139104664527037) (lf 9002749779680795328532) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 57727112241161) (lf 1135017070347386952) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928551710789) (lf 7527172396562072010796) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129453998121) (lf 1099000917779185732) (lf 62129453998121) (lf 62129453998121)) (node (lf 3375389) (lf 1044932980823097394) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1597575) (lf 3227943) (lf 1071961175657136190) (lf 1597575)) (node (lf 90068884532266470469812234) (lf 1144030866671910996) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 130306960662733) (lf 837768491032854580) (lf 130306960662733) (lf 130306960662733)) (node (lf 1925227) (lf 6272559592575707807752) (lf 1925227) (lf 1925227))) (node (node (lf 11476770955) (lf 3391835) (lf 1153035864956862502) (lf 11476770955)) (node (lf 12550824083) (lf 113254932676624) (lf 12550824083) (lf 12550824083)) (node (lf 1080987069898653896) (lf 8265096210403906191418) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16040943823) (lf 1152999579327774732) (lf 16040943823) (lf 16040943823))) (node (node (lf 172037) (lf 107214866432016) (lf 1099005865044639848) (lf 172037)) (node (lf 9224227824150620029082) (lf 8264979101420431556638) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2056415) (lf 9298167936022699835476) (lf 2056415) (lf 2056415)) (node (lf 8523800691) (lf 1062937482520002574) (lf 8523800691) (lf 8523800691))) (node (node (lf 1835169) (lf 1080962877555081268) (lf 1835169) (lf 1835169)) (node (lf 13893165191) (lf 954855485616947240) (lf 13893165191) (lf 13893165191)) (node (lf 1876131) (lf 950352990869733412) (lf 1876131) (lf 1876131)) (node (lf 1153061709118423230) (lf 1062952876085444628) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 4630683653) (lf 3424565) (lf 140753864228980) (lf 4630683653)) (node (lf 11611234445) (lf 900806791724777488) (lf 11611234445) (lf 11611234445)) (node (lf 100949364644900102929465414) (lf 7822320306140008218676) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9224444023324234301610) (lf 1098966279136378888) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 81000834017446539126980612) (lf 3211625) (lf 140750106214442) (lf 81000834017446539126980612)) (node (lf 103915996995749) (lf 954876376337989648) (lf 103915996995749) (lf 103915996995749)) (node (lf 9003002018649834406036) (lf 1144024264971190336) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16175194349) (lf 1071944681640542220) (lf 16175194349) (lf 16175194349))) (node (node (lf 10671546515) (lf 878304192522305566) (lf 10671546515) (lf 10671546515)) (node (lf 69823350956091) (lf 7822338308443889827870) (lf 69823350956091) (lf 69823350956091)) (node (lf 761941) (lf 950340894631034892) (lf 761941) (lf 761941)) (node (lf 17114833147) (lf 1062952875682791438) (lf 17114833147) (lf 17114833147))) (node (node (lf 99517413531813) (lf 1135014320964337722) (lf 99517413531813) (lf 99517413531813)) (node (lf 128107132035271) (lf 9298113868637915480104) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315693637) (lf 950367284923760682) (lf 7315693637) (lf 7315693637)) (node (lf 3187075) (lf 936838893184614436) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617368583) (lf 3547567) (lf 1098968476816965668) (lf 2617368583)) (node (lf 8707709974640019669132) (lf 810742494416699408) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535523155985) (lf 9298113875234985246772) (lf 44535523155985) (lf 44535523155985)) (node (lf 130307900154029) (lf 7674611221371986198536) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9961593097067773902854) (lf 3178869) (lf 104466221613112) (lf 9961593097067773902854)) (node (lf 12819259559) (lf 6862945487022662680606) (lf 12819259559) (lf 12819259559)) (node (lf 1728711) (lf 1080987063388209216) (lf 1728711) (lf 1728711)) (node (lf 17248952529) (lf 846774595876175884) (lf 17248952529) (lf 17248952529))) (node (node (lf 221195) (lf 1080953531370700830) (lf 221195) (lf 221195)) (node (lf 21475369022) (lf 9372080983420424912926) (lf 21475369022) (lf 21475369022)) (node (lf 2089183) (lf 122606285127700) (lf 2089183) (lf 2089183)) (node (lf 141304224768245) (lf 855771900063236116) (lf 141304224768245) (lf 141304224768245))) (node (node (lf 1324114368157466630) (lf 123158389325888) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 5302231115) (lf 7822257251347178405932) (lf 5302231115) (lf 5302231115)) (node (lf 7047274535) (lf 114361826435152) (lf 7047274535) (lf 7047274535)) (node (lf 3375377) (lf 93469226237994) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4899282953) (lf 3440973) (lf 1153055656032239652) (lf 4899282953)) (node (lf 1071961176328683662) (lf 954862082686615568) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 62128917192721) (lf 7527172404258653405242) (lf 62128917192721) (lf 62128917192721)) (node (lf 69826572574827) (lf 140750105935880) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1225023080250851336) (lf 3383707) (lf 1044939579771912254) (lf 1225023080250851336)) (node (lf 11585104751532957909018) (lf 8855211861385427648542) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101272265) (lf 9372081006510169096264) (lf 15101272265) (lf 15101272265)) (node (lf 13724936101521842143284) (lf 1153025967607234572) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 10551960965571011592206) (lf 954870334661230632) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 125908377215173) (lf 7822230227550390878248) (lf 125908377215173) (lf 125908377215173)) (node (lf 9445746397716005191840) (lf 12617777235) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 9445872513900345131196) (lf 846770198366470164) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 57728185999369) (lf 954875284275494988) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535388872717) (lf 7600977387255553949740) (lf 44535388872717) (lf 44535388872717)) (node (lf 13282128667113555558440) (lf 1099008066416705644) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3490077) (lf 12617777208) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 548869) (lf 3473695) (lf 129753110380600) (lf 548869)) (node (lf 15637749927) (lf 954876383787122766) (lf 15637749927) (lf 15637749927)) (node (lf 100344827885064449117683724) (lf 9371864818334892130348) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15638257833) (lf 7010393326728413020168) (lf 15638257833) (lf 15638257833))) (node (node (lf 109960357789828) (lf 3440975) (lf 1044926379994841126) (lf 109960357789828)) (node (lf 1466419) (lf 102258876825616) (lf 1466419) (lf 1466419)) (node (lf 123709085573321) (lf 9298059835337991585850) (lf 123709085573321) (lf 123709085573321)) (node (lf 13503584177088541573222) (lf 1153029265873731592) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 82814444134824463330082835) (lf 107212987195422) (lf 1044942878306795588) (lf 82814444134824463330082835)) (node (lf 105016045559979) (lf 7527082316872943042590) (lf 105016045559979) (lf 105016045559979)) (node (lf 761883) (lf 8265096220299510841420) (lf 761883) (lf 761883)) (node (lf 139104664576181) (lf 1153049057351761932) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 105014166282395) (lf 1144021519279570988) (lf 105014166282395) (lf 105014166282395)) (node (lf 8412670172896167502018) (lf 837761893963087912) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 942181) (lf 116011631378500) (lf 942181) (lf 942181)) (node (lf 2089087) (lf 9002812830075578630164) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597587) (lf 3162411) (lf 1098986071956291652) (lf 1597587)) (node (lf 12550758539) (lf 1144037463741677664) (lf 12550758539) (lf 12550758539)) (node (lf 130305886822541) (lf 8855274923874838855732) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449960491) (lf 1153002877594271752) (lf 7449960491) (lf 7449960491))) (node (node (lf 13624500363) (lf 3440993) (lf 882798990016839722) (lf 13624500363)) (node (lf 31339638579221) (lf 139646432968720) (lf 31339638579221) (lf 31339638579221)) (node (lf 1990867) (lf 9298167921729048674362) (lf 1990867) (lf 1990867)) (node (lf 1974385) (lf 7231790286609372577804) (lf 1974385) (lf 1974385))) (node (node (lf 117110136283283) (lf 116559171977232) (lf 140753461805166) (lf 117110136283283)) (node (lf 139100906021045) (lf 918821190502973470) (lf 139100906021045) (lf 139100906021045)) (node (lf 2056395) (lf 9298240000213807661152) (lf 2056395) (lf 2056395)) (node (lf 17248887001) (lf 1153011674090078222) (lf 17248887001) (lf 17248887001))) (node (node (lf 1351843) (lf 102265520652346) (lf 1351843) (lf 1351843)) (node (lf 44535120437257) (lf 7527172394363048755240) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925315) (lf 116011094540324) (lf 1925315) (lf 1925315)) (node (lf 141304359002353) (lf 8781587009179482718228) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 13221568645) (lf 3506491) (lf 6567806592340562624548) (lf 13221568645)) (node (lf 103915460059277) (lf 1134993975837704208) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912858300615) (lf 8265060178308352278580) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727060930637) (lf 7231862342004387381256) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 918828891447050372) (lf 3342701) (lf 855787295239290930) (lf 918828891447050372)) (node (lf 134702322573461) (lf 1080980466318344208) (lf 134702322573461) (lf 134702322573461)) (node (lf 729111) (lf 1135019264605519936) (lf 729111) (lf 729111)) (node (lf 17248952559) (lf 846766899294666764) (lf 17248952559) (lf 17248952559))) (node (node (lf 3825393673) (lf 900827138461597726) (lf 3825393673) (lf 3825393673)) (node (lf 12819325087) (lf 7822347315643144585246) (lf 12819325087) (lf 12819325087)) (node (lf 15101305037) (lf 122608164110348) (lf 15101305037) (lf 15101305037)) (node (lf 17114816747) (lf 8707800029585975410702) (lf 17114816747) (lf 17114816747))) (node (node (lf 125906229436549) (lf 112155286855744) (lf 125906229436549) (lf 125906229436549)) (node (lf 128107668906181) (lf 9372026945722454507560) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906709733) (lf 116010422566962) (lf 15906709733) (lf 15906709733)) (node (lf 3293443) (lf 140748495519780) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10134610055) (lf 3293509) (lf 1044938478649671716) (lf 10134610055)) (node (lf 1564839) (lf 927836086473162768) (lf 1564839) (lf 1564839)) (node (lf 53331750412305) (lf 9298239976024551850036) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104127590605) (lf 936823494652919816) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 113810124955783) (lf 3449251) (lf 130854501072952) (lf 113810124955783)) (node (lf 12752142486) (lf 8264898036627138740254) (lf 12752142486) (lf 12752142486)) (node (lf 999917878626533526) (lf 1144052852273938496) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 16846332147) (lf 1062926485121597452) (lf 16846332147) (lf 16846332147))) (node (node (lf 12550660251) (lf 1144003926154002462) (lf 12550660251) (lf 12550660251)) (node (lf 1614019) (lf 7527046293573482151976) (lf 1614019) (lf 1614019)) (node (lf 1585320401457348696) (lf 1062965520469164052) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 139105067180221) (lf 1071944682177413140) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1892519) (lf 139648916504640) (lf 1892519) (lf 1892519)) (node (lf 15772262603) (lf 918828887084367916) (lf 15772262603) (lf 15772262603)) (node (lf 15638257831) (lf 130856045215854) (lf 15638257831) (lf 15638257831)) (node (lf 3522833) (lf 1062942981286101034) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1138821) (lf 3195173) (lf 107764757299268) (lf 1138821)) (node (lf 128104447385737) (lf 1144027568137027662) (lf 128104447385737) (lf 128104447385737)) (node (lf 130306155323595) (lf 9298113870836938735660) (lf 130306155323595) (lf 130306155323595)) (node (lf 15638241449) (lf 1152998479547695112) (lf 15638241449) (lf 15638241449))) (node (node (lf 109962438189188) (lf 3244369) (lf 882808892198256678) (lf 109962438189188)) (node (lf 11289920812058490978322) (lf 954865381221548048) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 132505178579145) (lf 8855355991966666555450) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175194347) (lf 9002947931467330224136) (lf 16175194347) (lf 16175194347))) (node (node (lf 12013723795) (lf 107212987154448) (lf 1044949475376562256) (lf 12013723795)) (node (lf 138001394393267) (lf 9297969747952281223198) (lf 138001394393267) (lf 138001394393267)) (node (lf 104576584825608356753915930) (lf 8855446073854818779212) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16443547861) (lf 846758103335731214) (lf 16443547861) (lf 16443547861))) (node (node (lf 8191210140627843072142) (lf 107214463828020) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8412670172895966150788) (lf 8264979106917989695528) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 876611) (lf 129756533358700) (lf 876611) (lf 876611)) (node (lf 14093884496544365527102) (lf 1062930883168108564) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1409359877) (lf 3309867) (lf 1062977066146562152) (lf 1409359877)) (node (lf 1417261) (lf 1144052854756982908) (lf 1417261) (lf 1417261)) (node (lf 8707800064226900869260) (lf 918833285130879028) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906726091) (lf 801728703729385480) (lf 15906726091) (lf 15906726091))) (node (node (lf 24740152582155) (lf 3539297) (lf 855787294702420010) (lf 24740152582155)) (node (lf 64324987412501) (lf 1144024264971190288) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762974726248130400632900) (lf 9372080998813587701818) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129722695761) (lf 765699906978791436) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 116560313360530) (lf 139651063988240) (lf 1153049061915164752) (lf 116560313360530)) (node (lf 1135011022429913260) (lf 1080950779504230430) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1810525) (lf 116009215262728) (lf 1810525) (lf 1810525)) (node (lf 16376463576) (lf 846774596010393614) (lf 16376463576) (lf 16376463576))) (node (node (lf 1351717) (lf 927848738104918074) (lf 1351717) (lf 1351717)) (node (lf 99135754527527676485877828) (lf 7822338313941447966760) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 8929278100447367282850) (lf 950352991003951142) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 141304358904033) (lf 747687708834709540) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 11074183301) (lf 3350935) (lf 801730897383931940) (lf 11074183301)) (node (lf 15906218149) (lf 837761893560287248) (lf 15906218149) (lf 15906218149)) (node (lf 8781650092566125297806) (lf 7822347327737772490804) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 110016382146554406048989228) (lf 747672308692598792) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1171471) (lf 3375473) (lf 1098981675117740082) (lf 1171471)) (node (lf 134702322458773) (lf 1135030259721961488) (lf 134702322458773) (lf 134702322458773)) (node (lf 974919) (lf 1080977167783411776) (lf 974919) (lf 974919)) (node (lf 16175177961) (lf 747674507715854348) (lf 16175177961) (lf 16175177961))) (node (node (lf 1261056275651919880) (lf 954852741804097566) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 140200551866527) (lf 9298113863140357341214) (lf 140200551866527) (lf 140200551866527)) (node (lf 16980353229) (lf 1098994316951322636) (lf 16980353229) (lf 16980353229)) (node (lf 9372081034555501134010) (lf 1153052356020912142) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 8412526037914533249156) (lf 116553870213155) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8560262142083443769540) (lf 7527082324569524437036) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16443613413) (lf 1099000916571226162) (lf 16443613413) (lf 16443613413)) (node (lf 3547567) (lf 103365234393126) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1122313) (lf 3424585) (lf 140750106165284) (lf 1122313)) (node (lf 1958079) (lf 1135001672419213328) (lf 1958079) (lf 1958079)) (node (lf 44535388905489) (lf 918836583665762362) (lf 44535388905489) (lf 44535388905489)) (node (lf 9298240007368016167116) (lf 855787292420718600) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 9346855575561) (lf 3391869) (lf 1071971067906097208) (lf 9346855575561)) (node (lf 35737953542185) (lf 6641602572536254922782) (lf 35737953542185) (lf 35737953542185)) (node (lf 729173) (lf 9371873840927309676616) (lf 729173) (lf 729173)) (node (lf 2007157) (lf 882808890453426188) (lf 2007157) (lf 2007157))) (node (node (lf 156132396138508) (lf 878296496611885096) (lf 156132396138508) (lf 156132396138508)) (node (lf 46734412161093) (lf 8855211866882985787432) (lf 46734412161093) (lf 46734412161093)) (node (lf 141302345474209) (lf 122606687879206) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304224653501) (lf 738671706507608084) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 57727112241189) (lf 954873085252239432) (lf 57727112241189) (lf 57727112241189)) (node (lf 15772246155) (lf 1080958476085624876) (lf 15772246155) (lf 15772246155)) (node (lf 1071984270166769830) (lf 140751649882174) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3424537) (lf 97867272749106) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1138823) (lf 3326245) (lf 130854501482606) (lf 1138823)) (node (lf 10994520700901422022666) (lf 1144030862041055267) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 130305886871693) (lf 9298239971626505338924) (lf 130305886871693) (lf 130305886871693)) (node (lf 132506789159081) (lf 1152999579059339272) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 2885804043) (lf 3490133) (lf 1071960076548161574) (lf 2885804043)) (node (lf 16308936883) (lf 1144016568389681168) (lf 16308936883) (lf 16308936883)) (node (lf 1080978823360118984) (lf 8265069188806141919290) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 17114734831) (lf 639588116658765836) (lf 17114734831) (lf 17114734831))) (node (node (lf 172051) (lf 107214463729680) (lf 140751448539216) (lf 172051)) (node (lf 138001260109995) (lf 7527109338470707314718) (lf 138001260109995) (lf 138001260109995)) (node (lf 2056413) (lf 8855446074954330406990) (lf 2056413) (lf 2056413)) (node (lf 139104664461493) (lf 103364831592462) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 15033704606) (lf 954862082686738484) (lf 15033704606) (lf 15033704606)) (node (lf 15503794375) (lf 900812289283194920) (lf 15503794375) (lf 15503794375)) (node (lf 1925349) (lf 134155385176180) (lf 1925349) (lf 1925349)) (node (lf 141304358985919) (lf 882808890990297108) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 2483134469) (lf 3227955) (lf 1099008062188847212) (lf 2483134469)) (node (lf 59926403915789) (lf 810734797835190288) (lf 59926403915789) (lf 59926403915789)) (node (lf 1695823) (lf 1080962874132135988) (lf 1695823) (lf 1695823)) (node (lf 16040943787) (lf 936836692550746120) (lf 16040943787) (lf 16040943787))) (node (node (lf 5167521805) (lf 3309923) (lf 1062952877561839658) (lf 5167521805)) (node (lf 64324987297813) (lf 1080976068271767568) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704470204565) (lf 1008916274136809536) (lf 134704470204565) (lf 134704470204565)) (node (lf 1657386792527921232) (lf 936836692819181580) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 188435) (lf 837756396002107422) (lf 188435) (lf 188435)) (node (lf 138551150149804) (lf 8855337962174994251806) (lf 138551150149804) (lf 138551150149804)) (node (lf 794717) (lf 122608164077576) (lf 794717) (lf 794717)) (node (lf 8389615723) (lf 882808890587643918) (lf 8389615723) (lf 8389615723))) (node (node (lf 88255274378863047984037892) (lf 1008913531397734458) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99135754527527676485861384) (lf 9298086847040151207976) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047258181) (lf 116009885696042) (lf 7047258181) (lf 7047258181)) (node (lf 17248952545) (lf 103365100175396) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1105927) (lf 3473729) (lf 103365099323428) (lf 1105927)) (node (lf 103915460010125) (lf 954855485616750608) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535523156041) (lf 9371873829932193398836) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507057873069) (lf 1153012773199069192) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 43432789794823) (lf 3482023) (lf 9003074055346641010738) (lf 43432789794823)) (node (lf 1098977826827436180) (lf 1144052852273938448) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1827033) (lf 1080980466318344256) (lf 1827033) (lf 1827033)) (node (lf 141303419314385) (lf 846770197829599244) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1269787) (lf 1008895937332641822) (lf 1269787) (lf 1269787)) (node (lf 17114325151) (lf 9371954882630858309662) (lf 17114325151) (lf 17114325151)) (node (lf 778271) (lf 116011094360078) (lf 778271) (lf 778271)) (node (lf 1711436586065756252) (lf 801728704534691860) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 1324114368224616482) (lf 123151745286179) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 8560262142083443769480) (lf 837764092986343468) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443547813) (lf 134154579509304) (lf 16443547813) (lf 16443547813)) (node (lf 3244301) (lf 1098969579281874982) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2751602697) (lf 3342667) (lf 1153035864822644772) (lf 2751602697)) (node (lf 16040419471) (lf 900818886352863248) (lf 16040419471) (lf 16040419471)) (node (lf 62128917192777) (lf 1080966172667019322) (lf 62128917192777) (lf 62128917192777)) (node (lf 9298226494919463764140) (lf 1062952875280138248) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1224988445433233416) (lf 3506557) (lf 140753863868472) (lf 1224988445433233416)) (node (lf 1405158271937314856) (lf 7527046288075924013086) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 15101272277) (lf 9298167929425630068808) (lf 15101272277) (lf 15101272277)) (node (lf 13724936101522781798452) (lf 1071960074803331084) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1279072873453092876) (lf 107213658521640) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 117111747322053) (lf 810740296198815784) (lf 117111747322053) (lf 117111747322053)) (node (lf 141302345375905) (lf 122607493185586) (lf 141302345375905) (lf 141302345375905)) (node (lf 139104664395965) (lf 1153011674492731412) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 31338833158153) (lf 1144024269602144328) (lf 31338833158153) (lf 31338833158153)) (node (lf 42336231399437) (lf 8265042159511796252716) (lf 42336231399437) (lf 42336231399437)) (node (lf 13282160193960349040712) (lf 140751649931332) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3391773) (lf 1062947379332612146) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204363) (lf 3260711) (lf 140750240350270) (lf 1204363)) (node (lf 10994736881380117200906) (lf 1080987068958376032) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 121510062301325) (lf 7527109350565335220276) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449976939) (lf 846758102933078024) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624254603) (lf 3539291) (lf 801734195918815274) (lf 13624254603)) (node (lf 16308986035) (lf 116553870213136) (lf 16308986035) (lf 16308986035)) (node (lf 696403) (lf 8855392020763685584954) (lf 696403) (lf 696403)) (node (lf 17114718439) (lf 720657313635139596) (lf 17114718439) (lf 17114718439))) (node (node (lf 434197) (lf 10939269136) (lf 140753059151976) (lf 434197)) (node (lf 9224227824150619963546) (lf 8855274911780210950174) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1826971) (lf 9371954912317672259668) (lf 1826971) (lf 1826971)) (node (lf 8523800679) (lf 1071944681774759950) (lf 8523800679) (lf 8523800679))) (node (node (lf 303139) (lf 1080971125033140276) (lf 303139) (lf 303139)) (node (lf 15503777927) (lf 1008898681950699560) (lf 15503777927) (lf 15503777927)) (node (lf 1925351) (lf 950357388916310052) (lf 1925351) (lf 1925351)) (node (lf 9445881521099197104318) (lf 1071960075340202004) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 4630814725) (lf 3506485) (lf 747687701855387684) (lf 4630814725)) (node (lf 15906218155) (lf 918821190502694928) (lf 15906218155) (lf 15906218155)) (node (lf 100948774286038799349235726) (lf 8855337974269622157364) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1941613) (lf 140748226887688) (lf 1941613) (lf 1941613))) (node (node (lf 112711552835723) (lf 3309929) (lf 103366038847538) (lf 112711552835723)) (node (lf 103915996995733) (lf 1008919572671741968) (lf 103915996995733) (lf 103915996995733)) (node (lf 9002984002601856041108) (lf 927853678659469376) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141303419363561) (lf 1098966279404814348) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1237139) (lf 89620801388574) (lf 1237139) (lf 1237139)) (node (lf 69823350956063) (lf 8265060166213724373022) (lf 69823350956063) (lf 69823350956063)) (node (lf 8389369933) (lf 87970326142988) (lf 8389369933) (lf 8389369933)) (node (lf 16980599027) (lf 1071960074937548814) (lf 16980599027) (lf 16980599027))) (node (node (lf 99517145063557) (lf 1144021520219095098) (lf 99517145063557) (lf 99517145063557)) (node (lf 114912455614601) (lf 9371900844932887904296) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315693605) (lf 1044951123436044330) (lf 7315693605) (lf 7315693605)) (node (lf 3195139) (lf 1044925284241702948) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9597689991) (lf 3178821) (lf 140748494667812) (lf 9597689991)) (node (lf 1400999) (lf 837764092583575568) (lf 1400999) (lf 1400999)) (node (lf 53331750412361) (lf 9371900851529957670964) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104396091621) (lf 846774595607740424) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10671480971) (lf 3195253) (lf 107764756545592) (lf 10671480971)) (node (lf 12819259543) (lf 756691603112132638) (lf 12819259543) (lf 12819259543)) (node (lf 1728663) (lf 1135030259721961536) (lf 1728663) (lf 1728663)) (node (lf 9445818464107210014928) (lf 9002812825677532119052) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 483355) (lf 1080971123556745246) (lf 483355) (lf 483355)) (node (lf 21475369016) (lf 6641602578033813061672) (lf 21475369016) (lf 21475369016)) (node (lf 1826975) (lf 950352989795991572) (lf 1826975) (lf 1826975)) (node (lf 141304224768237) (lf 882793497827508244) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 1384615) (lf 131952334995520) (lf 1384615) (lf 1384615)) (node (lf 7181295691) (lf 8264979109117012951084) (lf 7181295691) (lf 7181295691)) (node (lf 7449927719) (lf 116012436914256) (lf 7449927719) (lf 7449927719)) (node (lf 3408145) (lf 103365502828586) (lf 3408145) (lf 3408145)))) (node (node (node (lf 79791760605864921497911300) (lf 3457357) (lf 765703199876530214) (lf 79791760605864921497911300)) (node (lf 1417385) (lf 1008905279020367888) (lf 1417385) (lf 1417385)) (node (lf 101553901283135817486237712) (lf 7600959380553625829434) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 69826572574823) (lf 7674701293364533772296) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1225023080250834952) (lf 3408255) (lf 1062953978281427006) (lf 1225023080250834952)) (node (lf 11585104751532957843482) (lf 9297933719155262193694) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1843417) (lf 7822347340931912024140) (lf 1843417) (lf 1843417)) (node (lf 16980549875) (lf 7674728317161321299980) (lf 16980549875) (lf 16980549875))) (node (node (lf 10551960982613777399830) (lf 1008913530189774888) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 117111478853765) (lf 8264952085320225423400) (lf 117111478853765) (lf 117111478853765)) (node (lf 9445746397716005126304) (lf 14161510560) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 9445872513900345000124) (lf 1153014973027663892) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10920940896786378440740) (lf 1008918477656555596) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 59928820162573) (lf 7822338316140471222316) (lf 59928820162573) (lf 59928820162573)) (node (lf 13282160193960348811304) (lf 140753327775852) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3522845) (lf 104464342564920) (lf 3522845) (lf 3522845)))))))
set_option maxRecDepth 524288 in
private def p39344 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x104c29647cf91d220ca3c2c7cf0fe51df63be85170f09477e03484e6a3bb0d9c1c751db8bc6186a8ecc86511c3232c47047bd820a1b8c0d2885f0f7a20cc14751d7812a086c41587c5106e0a3a8eac1a70096095c0e451d38c46068c04a840123a546760d3919ca333466474551d38c9e230c8e8c7bd104e086a463c7cb118d46564748818843b025420091950439473e0d380530bb2073a8e6c5bb06c600e420083750dea194231bc6371d11472e461864ea39320643de91c7917617e28dac7c5103911261b48069089217a41d051aba34239728d4c6230431467e316862f0a59466e0a282eaa3331dbc74846378e423a420e3c1a72352399c8cc8e230c6e0a8c153919b056a071c7308e5d1ce63a3c0f48201041a068c2eb8e531d1207442ee80110096231470582f903ae470c8cbc81b179f23ac41446378c6e46ac31b919f0402071c8cb8bcea33f068c3e051978402071c3e082fb232d071e8d491a51d06069c0e581c70391465e8da8e60979f46648d48637040246947418bcf236a388c74784ad0b82398437191c510661ef446e86f8979f18dc10091a9034e175c0e582cb1ce51f0612f8e5c8c6f466471191a9034e394c0d091971d1e175c5e78e7f1ce60b2c0e581d103d2083400780110096014c7448e0b0bba18dc0eb881b0f8220a441a91c31cba47148cf8e60a38b041414551c3812a087c30e86270c463a3474586bd23831dd433846379d06382c17c88c51cc20bec72e822d0c6218dc1418e8b085e3a3420086a9189146b674886310da619c25e7d1971d1e47047398e8b0bae46a40d382cb03a2012c0298e0b1d0610bc2008bcf046a46b28e0d1971d1e175c72981a12332388c8d481a71ce60b2c3ba81cb065e07a410682f9060a3a2473085dd020a0a2c41a87c11036075a3ead1b30fa946e61b380530bb20e2a8dbc36700a617641c651ad84c239728cbce530342466471191b703d2083474485b50bba46b425584ad1d060d9c02985d9071a0e8c2fe9197117546b672991a9235a39840d391b91d06014c2ec91b503a146e68db820d1d1217748d485b503d246b473091b90d4e17e445e87c111be1bf43a88e73057a0cda8dcd1991c4600f48db820d1d1217748d481e90342465c8dc51bf89f612fa8dcc3630b6a217c45d88dd06ea17e437e83f30c8e1d448e051b7a332388c8d48e67234a3a0c1b185c1007a12b48db8e890bba07cc8dc86fd0ea246fc40c87bd10be22ec1ba85f907e61a9c32391c18cea3a2a8dfce6703e646f62ee91bb8342075a8dcc1f30bba06848cb88dca36f46a48d68e61034e17340e591b5857a39ca8d9c8e9104d46b60d091991c4646a408286e3051e20cc3de88dd235a469474185c1095a1be28d6c1a10dc646647118105051e20d43e0881b03d2083474485dd03ad46668d481a7009e466474585d3235a07428d8c81b235f23ac41a5199a35a46628d5c2671cfd46668cc8e0b009e46a40d381d10bb218fc06180cd003e027c098854b0855466602791a9034e46ac72e91ad03a207242cc85cd0bae0804739919905d2136c39751ab846a46ac8d6c2c91ce546ae055863f009e46a473381a703a207242cc85cd0bb2175c1008e831d1e1004739842f179e0aa4730810d05420c14397843589b60baa217c4350a2a10ba8d4c24b1ce5218e4728862918b1ba415041c7809e388c0258e0b00560d8c2d885cd0ba6175c0e38e891d163a3c20084ad06ea217c43187bd0f8a206441388c5235239740d18623012a08d410e865105f21d4419a8e72a3530994131825f1d1a385472985db00ba469e0d081dca34b069c02985d90399468e47288108c7716fc01d81ba814f18ec053822ca33f1ba418582a0a337466c711919f1ccd46861858e72a33f0a9c15a8e731cc23a3c185919d8bae1ba4150801103a1466e02781d10b32175c7338e8f055239cc73091998616043415051978f7a20640eb48b58f8a22d42c951958c9e209c47488c28cf3151427b857a8ceb19d42cb8678a327068c02e81d8a3231f748c7c8fd100146362e8877a87b3016c1ec4e8586c600fc1ba83711d0a0e942568e229d0b3a3c1d28e8490e3235c438518b8ab2128c27b84e6a313156427f87b70af9461e2ac848307ca11328c2c55b22c1460e04e823d01850f1e1e383bb09cd18d631a86a4a3031d343a585aea2ff45240c8917d82ca00a21ecc5dd03b50f4e1ec84d907a545ee1b384b70baa0e3a31ac6350c6614b28bcc8a50c0323c444945ff8c02160c2ff517782ca02a28bac53d096205c48b9c89511ce1fe28b8c53702e215948b7c7f722db23c4452516b87ba1012445c3ed08a51f363e6888aa2d3134c266878ca2cf156c1ca83e5090211328b2c74304420ca418f51638ab2121c8b0c39508a1457e1ca8559090e11328aec559091a151c2bc515b8e861e0a8acc3e50855455e2ae87490f4609dc18f51558e921bac150515382a6454640088fd0fd5453e3c6914d901222b4481514b82be0bf218dc63b0a590c6618d852b0631452609e81630321451e32c86670b5d451623a80b701f519a632d86690b5d450e0b3818aa2831ab43559118a27f154427585310acd44f62998473080944ee2a8847d09e615a289cc5330aa211cc89bc4f30ac544d604d809f0a59391e0cf81b69c13391c01b80311c11391e764802d1c8d41e62de85c520f1) (ReplayFast.packedGroup 6 0x39840e38e49033e08bc136826f1c2a3a3431385df2326206440d88e911d620344598313065e3a3c2e186e30372001c2c9432f8eea0cca189c0cd1cc2071c72482a3055a0cbc3ba8e8e849309243ba832e85c3071c724819f036606d4015803f007600dc2df85c31d06388c7058e8b1d1e109c8bd42198bbe4862066c0cd04321d9c8f94219838e39243bc8e0b006e1a0c066819f05c20be418991ab1cba08640d942e19ce60b8491181c71c921de4705819f1c463a443e08e8b046e18ec40688e91032209c74240a5814a14b23e0c2e1244d1de634180cd05c2071c724877923e6098472e87c1046639cc745832d058248ac15f8e8f102a388c450803b10ce03241f9842723c63a0a3e0c0cd0ef2098472e91f30d06071c724826704da394c0ec8e148ef303343b3c3051ce51a0e06685879cce071c72481eb061b099c72940cd8d06161c8d58e0b05c2071c7248d391a7639cc185830f061a39741198e8b082e0326064800f0199161e2c3868305c2399c1498767179a0bd45af47678d060a4c1708e671ce61de474845878d060be473381c71c92067c69c8d3b03d21d9c72e81df1ca6161c474880d05261f0415882b31c463a3c73991d3061e0c340db85c50b7e3a0c74580510fe645ea3e0c1c71c92067c0da81b30b86474c7474779838e39241598e8f0ed60cda3b3d1a10d0739cc0e38e490d061de474485b9042607a48f99199101a23a441387670f823a2c0e38e49033e097c1348e5d1c2a188c9104e85838e39240cf921b23ea39723e0c2e124511d9e8f9868303d2071c72487791d1216e48cc88151142219c10982e10f823a2c12f8e5d0462382c74886d30ede1d9c33a82c1057e0fcc2138e84a333071c724819f245606e4015803b1c4625c6086812a8ef307a41038e531ce647cc1708779103223a4406922b06591de60e38e49033e075c0ea85df00ba4742341c6831ce6399c0e38e4903d6394c0fc8e890bce0b849128e8b0d9e171c30d85010ef20b04913872c8ef31d9c19a87750e591d9e3b7832e8d0739fc17081c71c9234e469d86831cba39cc3bc823304623a2c70582850666198c3b380c88ef30b845b08b63067a3a445b987a506651a0e7338779035a39cc17080a723e6071c7248819103623a4475880d116648ac8cc810d058e0a8474786e10dd6170c4b881c71c92067c69d825f04c609947298e8d089e177c5bd87a30b261a0c5c25199838e39240cf8e23007606e419785bf233148ae0e38e49033e0b0415f8e8f1c46170c01d81b8a4533a44913c76f066548960e38e4923e60b84733819f03d6394c1348e150f82097c72e8623012e086c41588e5102218ec7119223857e0cb23e0c1c71c9208cc3e0521b8ef2399a8f9ce67038e392415882b31c460b1c74742e185c239ca163c1ad058d160e313922085c3160c729921b1cba099c1704583a43639741178e67038e39240f5922304da385404b805d03b20a8c15882b31c463a3c73986e923e5076602e819f244a07642c18589036a484c9105225833e206440d88e911d6203441481b50b0a4882911ce7305c308bc0e38e49033e094c1288e8b05c2382a163c10d058e2312910c0970435487e2a284bca43b140430c872ea43708ec7395219833e07ac0eb4779838e392412f8e5303d61de290bc58903b948561b1840106e910562969135082a032a742ce851d05484e8d9880ca423228443351ab838e392411891aaa41f46544064219901a23a441381c71c92067c13791ef0431105e20b84290a5948361cb83d6a4171dd419b51d19d1a09c470a42e18c4602548e882e0a4130434900c049025547fe2ee85fc8ca3188c32851fb86c612b41b951f3821a06b40e38e49033e0a8417c830b03aa397440d8bcf042d474e0e38e49005600fc01d8e831c4612dc0868130871f173c0e38e49005600fc01d80371d06388c7058367096e0e3a3e2ce8d0bbe189c8f94587904e206410c82170b1200240ec42e1812a071c724819f05c2086c31185871d150b8641587c5106e0b84729880d038e392401b85871d1616fc72391cd83d6399a32bc4f909cd161e1298e7285c3217c40681c71c9200dc73f81a923f63a242f385871cc20b8415186571c8e47fc74191cd1d16480474181e90dd21b3c2e383630c361c941d183d106e60da425586690e3547361b181c71c92203401b8e4703d2230c42f862323a610048e686a706e23a3c1d192078b92186a8ffc2a3038e39248ff8e8f1cce0ac47119205821a480e02884b7026147fe0e391ff1c91480674791ff8566399a35cc6b90c35195e15181c71c9216c42df85c30b8a3a2c7478e830dd20d9c334871b096e399c1588e2285c3179c0d481c71c92067c69c8d3b037606cc2d885bf0b8617140f48e8b1d1e3a0c37483670b5e195c30d82e1078d161e40681c71c9200dc0cf82fb23fe06ec2c3828ca3ff071c72491fd854a399a8fdc80d038e392401b85b91c8e238e0fc8e668f971f2c47151f98c5619c28fbc16b02d200a28fac0950c46086a8f9c1a31032209c0ec8009043547c641591b5232547be3138e8c8f771eec00551ed82d20c728f5c1a1051947a63df800a8ef306840eb81d50bbe017474682771c291d9e3bc87672269479e46f88eb117947961b3838f884e0e3a8f1c3630b8212b41ba51e1834e013c16481d0906713e425e47f38846)) (q (ReplayFast.packedGroup 6 0x2004449817f0a0e12ca90cc5010c261cc290bc8a3241723f447d51fd81de05c2730ce6116c547d62a786630f0139862af91c116d6127c37791f516da13bc29e81210966225c45688f70c762dc438685490f6639828fad1c116d61bbc8e98b5f23e70d1c0a191ef85260b9a8e9c1251cb9470e1a3855f23854746451913ea3831c2c5b886ef2382055c0b38ad90a8634e45b151cd845216ba8e0c70b16e21c4c5af870f10221bbc8e08b62a387050c8a151c18a8618ec47988e7107a23dc45687fd11de23c442991c09a730cfc69c51c192da25bc08f82f102e60ae41ad8159050e0ce456c831d0286460441ac1e705d9204641a8b6b0e1620428d8c4f30acd46b63c688fb11fa21441ad4e538a6a18ec72988ef098a23c44528566a35715643b351a986a20b9a8d0c39507ad466647888eea2f7155c19d816102fd45b6479883909653a4605b80791c013a3e33a8e8b816e191c75d4e89876e3a164498e7f91e221b241cc8e7112920d641c8b7316c634ec56c855f10722dcc5b18d3b15b220d41a381431cfe0cdc16082e69cff1bbc386876b0eee39867308b5e9a770cfc69d4e5d8a7a3972730c1250a7a127c72e8b6d09fe15e452582f109de12cc449889511e2239c3f687f902aa05e403c80b716ca12345b34e5d893e397241ac8350665397627584b322f244fa729c5550e6a18ec3c688ef11e223fa70ac89311e21fb269dc5550a7a127c37781591a722dc43868b5f024a05cc3fb87f911e2239c401889502fe131c2594d398aaa1cd431d88ef11e2200c47f88e382fe134c3c648398aba20e43a488cb16da1eb41a4879c919713ac29e849f0dde44fc45288f11126219e09084b2907320a45b888358e1a0cb2416c89311e2200a3b3c4ff0ecd20a63a88332904f12cc44a88e70ff205ca40fc7570ace20768b688ee9033157430185af0e8e1a2c3cd48118e260cda404c6ef0ead1f1637f87090b5d1f0645688088f7f45bc0b9477991e21fda3b3c5490f6615f2392c35b0d07200433cc8fd10a118ee39a87568c6f05cc400861d91fa1fd21f7c3ef0a5917b62ac86788b0f1c4c1c7c4fb0e5906de01f81b6865f152c1bb84ba861b0fb48af42e180fe206447487d0851717b427342498e921e720eec0490195075e1108336800f1f3c40640058b8e19ca000c0011cfe033473081c71c92067c0038e8f055a170c37181d705f63974131825f04ca38547298e8d00ba177c0ee8819103623a4475880d106a0a3c00291cd0371075e0668e61000e3a3c37181c71c920ab40cf81d71cba092472982690516385404b821f1056239441b828c8493075c72e80cd1cc2001c74786e3038e3924156819f051a20e4465881f105a092470a82711d1a189c2ef82e08493025c02e9217043d075e0668e61000e3a3c37181c71c920ab40cf826304be099470a8e531d1a01742ef828d23620772003c1c71c92001c0eb85b90c6d001e0008e7f019a39840e38e49033e18742c4828b1ca60924746826504e2001c72e8e151d160bec02e80970b9e1af40ee881b11d620a410b822f238239ca124c0cd1cc20a2c72985890b1e18740e38e49033e189c30f8e5d1d1606ac131823f071e385402e81dd103623ac3df830d05f208b473980910016041471182cd04910c360e38e49033e0a2c7298589019a39843138e5d04c6385402e81dd103623ac41a861f1d1608fc2c6828d0546482c739428b84be09ac8f78e5c83af075c0008e7f019a39840e38e49033e0a2c746826504d609c472e8e531c2a0bec02e8097043e20ac472881d239a0752145c58b000239fc0668e61038e39240cf85df1ca6097c1348e5d1c2a0bec04b821f1056239441b91fd0519075e0eb8e8b000e0a2c7464007800239fc0668e61038e39240cf826504d609c472e8e531c2a161c02e80068517075c74580011cfe033473081c71c920c34475880f105220d42c38e5d1d220a2c17c8e730ed608ec199428b819a39840e38e49033e0a2c1178e730ed60cbc8e28e23059a0cda145c0cd1cc2071c724828b054639cc3b5823b066d0a2e0cf828b000a06ea2c3c19f05f608cc8d4430d9d220c343908e88861b22f40eb8e8b0d52071c72488e30bf1075e0008e7f019a39840e38e49033e0e3c2e7830d1d1239cc1298775235a397417d81d71ca609a470a8097043e20ac472881111c6071c724819f03720cbe151833683af000473f80cd1cc2173c1868e89071e39cc1298775235a397417d81c71c92067c0f781d71032206c47488eb101a20a40dc91c3043e0aac70580911c460c4e02480c2861b39cc36785cf071e000473f80cd1cc2071c724819f04a61dd433886311cba0bec1868e0b0462470c41588e5102247f40dd430d84a61b3c2e787750ce218b4318859f0cea00040668d391a76109c2149135061a394c10387250c360f4427282e6861b000473f80cd1cc2397417d81c71c92067c06180491c460aac8e288391196207c41682e183ba002410f40079056239440e81dc8003161c18681c71c92067c1308e5d000e3a2c2df862304660004472882b0436000c00481b7241e0752000c19f102220740db800103a9001e73982611cba071c724819f000e0be4136826f1c2a3a3404b86270bbe47c410f4007819a39840e38e49000e47f41308e5d038e392417081d9101a3854474827b0f89001e1308e5d019a) (q (ReplayFast.packedGroup 6 0x235297ecbe725f702dc0bc52f989b61cb297bc54f0cc61dea97ac6030e514bce27387290c260e82978c54f0ef5490e377870b24862faa96ed2dd25df1d0c1a492ed8aba1e943ce52df82a2054c08a811f024201f45e68beb17ca20ce251854d0e3220ca96ed2df25ba2c02975c3470286450a96fc8110aaa4b7c96e8afb25d314dc17a92e7a5b246c2972c15702e54b8e386872c96d71c2c5b551438abe06748a152e189de4a9a96fcaf325bb059c3a1834b063e4b240a1827305d54b6e2a78780a5b322ac456885906bd4b5e0758be8a5ab04840b947258aae1c92341c33b02720d6c341917aa5a7466442952d18a864b3e08f928f24ba05428abc34902ce455c96452cd8682453e2aa914ea35b15548d652cb8252049c01452c98abe050c0b38190a58f057c94752c58a9a1e0a961c3e50a594b0638285aea42f154429a8735242d4afe12f82e4a57b1ff445688f6a29f453c0bf52bb8a2e146418e52b987ca127295bc349049119e633c835ca56b04540b9522b8a321444915484591e22112959c36f22d54ac62ac849309fa15e242dc85d10b54abe480888991ae2222956c0791c614aae2858174a55301e40a952a782420542952c0b71d814a8e05b8ebaa42f1e3490b8566a543157c1a79142a39b46048e6456389e211dc2b151cd868a0c7418f829f23994a7e2f3861aa53b11e494dc07900014a662a384910af14a5e30586530b5d4a3e08f8172a4ab0ed4924c4d1029d2dce131831e96e301e40a746538ca61d043bd48e38b9a072a30ec1590e6a0d040b9861d11c52db627884790ac92dae2a684bc96c749544714b618a6e46c25afc28705cd20464088b5f033a2b663db82849497214442c88fd115a2004455924902fd20465b18a4b16e61554408928f16e21cd42a18b6115b20cfc0ac88e311fa1fd44518173022a46c40908b6d16d649ee27f921f8946487a5b0cb63251e292c5b9855f028649ec5b08333067a0d44806528f96be2d8c5258b730aaa1ecc5b68537251e2b6419f8159252b46c409c88af02fe202e42e880aa5270a4c948c34505cd4a3e5af87b316da14dc5b18a4b16e615542af814324f62d8439d833d02be46c4946c8a311fa210c945c2fd25030a1c8d44b679ffa40641598fb696bf20445b38b5f0ac206725afc81116be2d9e5b68b6589fe1cb25afcd9b14962dcc408853716be2dc439a901b066e0ccc27982930e5a136c93d82e715b20ce40ac922896bf14dc5b1900b14962dcc2aa881105e213cc8d88b5f114a23c439687f709f614045b58b6502422d9c9308b610e864a02944c52b0efd4a1e29b84f323620544942c8a72507239c3f748ef91e223bc3ac5281864e1dfa93fc85110b223f44568801115605fc28385668e4b1c940bf46798cf223ea93ec55f24f70d2c8a14a4b94962d8a916d22d100149e63a387450b5d49de024812b003e032a93ac4a70e8a1bb28dfc4a3237d49ce2ae8749069e1e8a938c4a30a9612f2937c17b032d49b625184bca4d70ddc25c52698b8e19c2933c5f10d69499625184b8a4c722b4455526182be05ca92fc17324bb1de43f6525b82b204e431b817ea2a345440a85259827245ea5b3c5510a62127c2a78b67024211ac1b784b122f244da525ca4b0f560a12927c33906b9292e5258ad9050a491e2ae83570d2e1e82047c1410732139a046c08d001a023a5b7c55d06ae1e725b4c5490efd292e09c8a4b0e922d8419d925722f520663058818949704e452585570aba49643d587ad16de2db489d847d114623f4400888322f6493c5b08339248e1e8c0be867b0d46142c2208b68a4b3292c09c855d0f3a0ce492792579002495647e925390a20d7235cc5e30b8e1ae2928c7a50e59493e2ab917b0306491c5b0524d8cf61ad2925c353220549262638566a48f157406a8b69069a1a8c3d1523f84d60baa913c69b0b5d47062f887309a771c04387896f8d361a7c2d7486786a61e72408c8111a762dcc9138b6d0f5a219c5b58b630e262d7c17890ea92db01e41d8486789de25b45b8853b093e1bbc433896d16e2224c44b88f1115a214c47b923e92db34ec5b9922716da1eb427f8b630aba2044377896d12de1c2c38687090e7a15249188b6b16be1e043ce879b0af218ac339833909062da42a991c106aa2b62913d2470a6214d4913524789e615443778567114a22ac47888ad112623bc42c923f16e21c2c3868b6b16be127c921c123096548fe69d8b730aba1bbc91f923916c20d343d186ef1a762dcc5b1923916c20d34408924306bd491638187110b5d490e1788b5f05260b9413a8318a4831a5c3cd523f8e661d5a918c7ab0aba1bfc384873d246148f60908827893e209a91dc293063148e639c8756a46f0a4c18e52358eae23bc478923390a60d72918c79b245f1a2c34885aea4531554914522d91fa228a471c55511c548ae0a1818aa453159c45188fd11c7200447d88e29ca715547294d3ba45234ec5b152298a7a150c913cb6b0e162dc269dcd3b16c2057c377922716e21c2c3868b6b16be127c09284ef104d489e69d8b61067a057c377863b11de23dc47888ad10a61ff41ad817305e204845af871316d534e62a18d38a43722b43fe8172a3830bc490d4e619c2a12ca69dce6115b22d8c8e08d3b16d548961ad9223915622b442c521b893e13bc09c812302a21fac3f688fd11e2) (ReplayFast.packedGroup 6 0x10bc0558178a69705640b953498b9a186a9a3c7ab256d4d1639a85430ead4d0e2f8872e903f154440f516d8eae04948b653418e5a1cc43818818a67f1bbc3964b618aa22d82950c13502724a84579533d8f5e4ada99dc543104d159e2a88566a67345ac5f45337a4be053299ac8f10fee05e2988c557027205fa97dc53d02424982974c45f11a5238e0d388e282ab05541425255877e0232921d17b22a713d403e9152a4834a0c0a94bf78aa22fda605c55125d12fde96c8b6096d7045493648ab8e821cfc2d746e58a3214ac3c141558996055440887b11156135c27d84ff0a022dac372873d24812f7e473886e97b3127c090926122e612c25b5cbf717be302c52ec07d05ea4b9a372c2f50aa21b945ec8bdd00fa04845b088fba50a0532372c6e5262122ae3d892431156184c3d8873091571ec4265815510220bd492a88ab11f62fec60a807d0ab215242bc8491011a032497d8e0291f7132c3d88811067a2dac47d85490996057c40887b102aa157c2bc8491011a4b8c1968a5d00ee0d447374b6b867a0bd45fb807d25ce302c5b58115029a4c963f788e710aa0d6a455c4cb0f6220440aa82f524aa2f645ef807d0ab215244558578a4ab4c9429b86e517f64c4403e8b6b022a4952372c33d0dc94c962a88bd905ea01f45b088a711ce1fbc0a6811502422dac5ee46e58e761b9426291aca62b22bc93087ff90ba1ffa988cbfb182201f4973c53d024249560a6925d24c1475e2a492e691f7152453448ab8922023452f80c924aa2f6a372c15f0a6e154439d833d0ace228c45288ab11fa23c4456884311f61fdc42c82fd05fe1e343c7926102ea4c440d281050dca189c8eb483791ca20da96bc2f31799132e14284cb17da13fc3d985490ab215e440892b109222f94530808d17ce032403e9255816e383a44ac8a711ce21bc3f79254899720440aa8bd7112a2fbc2658bf30f131cf41a992ec899713cc2a88b61114e239c43787ef099613ec2808beb17ca048403e84770bea4952265c55116c2228c47e88fb0a6e229447887f7258e2f34386933115e6050c45388e70fde21bc45588ad11b2226c2af873b0ac2057c39785f1266a2f942658789262a119496b47898be2050c0ce878926494cd6279807d08ee0ed41c884d109ce053c251812117d5225644a8bd6a6671ec4921c73d0aba490244ac4f302be225427d850117d62f9424f81212486115422f846b17d22f9c1f2854f0cc610ac218836d015645d2921c1210a6e15443df9136912b1ec4279853725c62f3496382f3023e1fdc3fc88f111ce1fb444a814d248601f4394861317c9132e2af85550f1a1e3c265867b0d02143c5f483db01d60e5422953318a6e4cbe39d815f068248a691484c7229f13148a752dda5ba2982996c0b71d6d219e39e855d10cd4cae2ae86950f354c9e2af9326a6531cf45b7532786ae062a992c73b0aaa157c3c6878b06721a0496b818ea2c3157c0759160a647127c258416b87ba10220aac15502f605ac3b3c55903261d9a25cc4b924d60df433952cf823e4c041af4a698ab2064c2be45e589ce179430d4a5d94ba29941778a690a824b3c1ac4a69822a04945b58a68a59f05cc953c77910a5300629e92d491a70e4c1da4801a5620a1225ec8e711a505ae0aa8159102205ac96782f502724c8c40088fd0fd61fd495384e909ea13bc5fb8c0b09461c2c2a6926b1802150425e532382b2155c0bf833f25de3052953d2a702a2302c990c115263f13ec5b552cf902205540b592cf0aae4bbc98e8bd5064e1c3414982f502720b5408a9286a63b0cfc98952cf89e60bbc29b815902724b3a98dc1a705a54b7e2f284e682d705542ab8811130a2fb44c18537027213cc8d89313114e0ce447387ef25be0bcc5e683270e1a48dc149816902d60b9c16982d5028a4b2c98cc04f02594c5e09281728f131e2435a531588e211dc2328be717ca459c5f452438e16490c24f8bea95eb0b4c57a82d4904f049441347c7801622843e3479f8e861e7a989c53702b24a562ab9294a6230bbc1ad530f827205423cfc34d0f3d4c2603b8152a5f729c405b8c06897b15340b9811509794ade2ae92b6a5bb2f9c06480b708e63ada57ac04f0399298e193901a82ab204496e85590a9205543d984ff261615e45778a3514c60a1422a92b109222bd457b807b0a8202dc07f81790fbf1de43ef4a63822a049498448978a824bea3f3c8ad112d092642e87e682ab20440aa82f50a921ecc985855902aa0d1c964824914c54c360a692830fc1298e40885490f6613fc2ac8a63019e15e422a807701fa1f8c46b885706bd298e06785590af220445388a5d0aaa047c14284552562122c2488a6314ce299403e839307ba053421f87eb110723f4441530b8e860c9c386877ea46f1d0c19392369cc30104061415582ce1d0c408815505e62f341938347246d05562ac881114c201dc3d9854909fe15e422a87431cc21dfc1938bcd023e05341a392c90fde033c47387e101f905360aa84c702993986377870d0e162f345f5811f093e14f42778e6102a94b9e3da92b0a5bb204496e8327260a2bcc57d8aef0aa214dc17792e6a6132dac57c479f8aba1e7a983c50d0a0a05ca982c34702864b24981c26905d54c060a892ffa50621525b5c4a316d549ae251926a865f128c197479f8f4e1a5c3cf48d591ae)))) (q (q (ReplayFast.packedGroup 6 0x7429c1c73d0f354d6e9ad879aa7030f7421e537f8ef222e29bec53726e54dee0ef937985260b929bbd26524da04a41c55365880614243ac52d7a5ae2f329a0c05107154cd627d872e8997132c05e52d78e261cba947c4fb022a047c947926ca59f077c17252978f5a4ada8f4c40f0a59200630c83d289971f0c3eb44b1896213ec5308801099611542f68bed08f24b7423e846717ca0ddc5f78be90c262b661ca83ce899720044088a6100ee132c5f8854309622b64142929717ca02348f48be7019202dc70051e989ea152c248848517da2fa49b98393114e2f7c94183b106da47a294bca6100ee124c2478bed17ce4dcc90ac0b7115e092407f4ad990022044530807709962fc42a184b10bda38dc5f6808d26e64b749429214900312c427d819d1002115456c4801896206742a2881114c201dc2658bf10a8613ec967857710022f9427a82850922122c5f38be9016e39fc1b691e9252e12ea967c4b109f62b6656c917ea52f1fb408a9334a3d313ec93291e909754a3e3898bcca50f022c0218047097d49fe02180470975496e0a2806509cd48f61c09264a44304d4273521589f60cbc93591e9822a1c4c96b814ca38b045425f517f8a8a15e28bac63f0eb145c609f802896db152c1bb926b085e10b42e783e70ce1292e301929691fb1eac9a048f18aa64d9225cc4a3097123ae17892ce843b16f410e48278a7a209a30ec5430c3923a62a8928691cf154493f48e58aae496a46fc53d2479235e2a88a4a8f7b0aa43de48cd8abe45fa464c49f22e923062a8917090331eac40c48b98a864a3a45bc55116d906de2e281b6811f157c04748b383424882456c5bd242921760d291c487b307d41ec41818aae06020eac1a103a915a62a88568851f0694147428d834a0a32148c1a50521086e0d1821a842f068c10b421f8346087a1b8c36306e10dce1b1837286eb0d8c1ba41b5833e06d20ddc19f037510fe2a9843e8967127c25944af893e12ba3c6c5550f1905f62ab817c8307155c0c1478f8aaa1e3a3c5c5550f151e4e2aa8792888b154c22244438aa6110a21ec553087911062a984408373067c0dc41b3833e06ca424c85d10911f9645687e48ffb22b43fe4873915a21ca3e1c8e50f8521de4758876916323ac8f4487f91d6237a430c8eb10c1203e475880e90f7235c43f47e391ae1f8a2f0c8e70bc120964738824907b239c41e47e991e21fa2083c8f1020d21d6478887a909f23f443a484391fa210a3e4c84f0f91228642788cc913f213c4604869909e21a23ecc8a10fb11f4e45087d28b2723a42c947bb91d21eea44ec8e91191178645c85e08b2722c42c9489b916e164a43bc8b30b25143e44f850e90eb226c28747e9913a143a1f1c87507c51f2643b83e2820f1fa4083400b8f92002a3e1c7c300154b3639d816125994dd62ee81db8342076a2b1c5510ac505fe2ab817ea6e713cc2b2c5510ac949ae27c854b24d51e462aa8790a3c700f48f145838346160a462c1ad11894676162919c9117156c4455155835a45520e8c1a703a1073e0d381ce870f0d9c1c3438d86ce0e32376c4a70dd9044e25481128397069c0e541cd834e07320e4c1a7039115fe2ac857e8afb15642be457b8ab215ea2bcc5590af1130625184c08977128c25d44bf894612fa1f8c36b07e10e261b3838887170d9c1c5444d8ab611322c0c5590b010e861b483a0845b06ac116444f8ab6113a225c55b089511462ad845088a7156c22947a38aba1e8a3cdc55d0f3539260e38e48854306b4150418f8abe063a0c5c55f031506362af818c8f3b15743ce47a18aba1e824c1c4fd13054b261a392c8a5db1cf497640a78356029a8aec4fd22b945262af9148a6e30dec216536f8a02184c397536d8e8e1d143488819248a1caa9b5c14326d30d440c8c55f03214d9e1cb84e6a26311c4323913082d7191c0b5536582fa142c21f513789e615440a99285226d4d8e1f28430a6c314043d8935f8c261ca29aec04101094ce622a848f09124ce45f3535b8e2a1c1491748018962151440053598ab60e5427353558be20eda913c2b5056e415a8d8c7130e5945b6422880287830f0427347f78dea45b2258c4b10fee0a144c2c7b72431260e2ac8547091a15ea449c5590a021edc24985808fef12c42808beb093e05545f88543130626145f6855109d604849aa86130c0a18348d888a511e21fdc449889509662f5c37786f523022f34149872d0f7215741a49275244e1e8a9aac12109d61544280849f0a8646c445288f111264d529abc89517ad4d5625987ef8dde1cba258cbeb093e05545f8854310222f9427684b109b613fc5f6812100fa15448d888a5114e23c447387f711261fbc259814f0dea04e45e68af326a722545eb933b868e47ba44ac54324c112c65f58be502aa2fc42a18811112a04842588284a38321b43f6814f09a20ed423d8a6089631edc94c84b106de2f9a258c07d09da127c258889311e221b43f6814f09a247041d9486f8dea4cea25ec6b5097a21ba9a8c8f7110322b4440516d893e150c8b6534f8fce23da9a6c6ef0e554a662ac92989cff0e4c8b583b11cfe21ea44acbe509da05545f8854310222fb4090807d269a2fbc2fa856708ee22529a6c1210aa213b424f815517e2150c8d888a511e21fdc44984b309621bbc1b6836f17ce1cb439786cb0dae) (q (ReplayFast.packedGroup 6 0x2fbc23e937d114e2294279870b09f64a3c932836d0fc22f9c9358be500f24f5a3f0c0b727c112be5308bed17de11f45f882f70c2e2f9403c80f717d6152c9be88a50a6e13cc27d84af10820db4932461797da4df407b8beb06fe13e41978115270d12be37791990ef22fb429b93b3274d0bde5f88bef14c20dfc5f380c91d1d03de5f682f7095e048429b8a6106fe12c43d8861523821f84453937d116e11542338be525ba2fa428086630a9e0e548b383e508620f5c06780ab00de03da257c12117da14dc5308bef08fa4df4452877925ca2fb427981210a6e29845f7847d26fa229430084b30dde229c941837f095e2f9403c814f026a04e478144afa43a12c217bc12117da14dc2798bf125424dec9be88a50ef2180444a856d09662f5c5e6861702ce2bcc25782f68c2f2984a038be500f20bdc30b8af2a5432fc40908bed0a6e13cc530837f09622fbc23e937d114a229c3bc860117be4a0c44a84b317ae1bbc90e8be500f2053c1db92a10be21ee48e0541186fe13cc8d58bec9e073c0c5794e8986de14e47449322a7af2f7c94193d6a81f0d04988534389664d0c1db540d809a0e2aa05c39f231550269a78752a7330e4c34084430f1e033c19c818ca6f71154530847908e6119c5f28be717d20e541f2869908954d5621e92af0f15492609c8bd723862bca89bc13901aa053c443d283110d21065f68565114e1cbc5ef93548fdf0264063461786fe12c4377861524921cba17bc13905461a9c29d84b103d21bbc379940717ca185439587b70f562fb45f98565226e229c17b8bdf250621049bd83b7113e485c38f85f8895f14ec530807917ca501c2588a6100f22f9430b806f06fe224c2808bed0aca228c45288830c0212bc3f7836d0912123c1ea8be917ce03549cc540789621bbc90e540382863c0a9c5d38b09654fe65ef83b0a493136c78143b7876e0ed425692489e070d440c5456d8a76048c37a84b286ff29841bf84551e06500c5f2807909ea4fe40ce856d0ae612442458be717d202dc2a08e7f06da0dbc5f594058e164992a00c14306aa0b9a9fcc37f17e206742b6854314c2500c5f2807908aa13d4781848b17d212445f380b71cfe0db42b9836f17d6499406484bb27f20b34a008efaa7f329845f28079066e4fe4702415389a2054aa01cf0306fe124c0ce540186fe15dc0ce53ff808e021a9fec4f90e1e0df493253fb815610ca9f8c3550f454fb620491b190f61fea781cf0327da0dfc0ce85730aee15b425891b117d64c7c385926500a21cac9a6c6190c1e0e2a8d8ca611e062f9c0ce80b70a820dfc2bb8121236247043fc8178a38313bc41c934d096546c609084ef14c23c0c5f380b717de0dfc22a84b10be218645f2807906de4f848e04f03a7da0dfc0ce85730aee15b47818beb0e16499420c877d0ef61d0c8d8832c9e07067429e93b306fe12347818be4a7df017c04353ed97e20dfc0ce857717de29849f78be70cea032432393eca7df4fbc0ce837f276615cc2bb856d27e22fac8d88a6117ca01e419b8e7d1f464fe693f93f7810e4fd600c812aa7e71d243ce53f1a7de2f940ce837f27662fc42a18f0394c201e42b9857717de13d439687310dde17c478184b2a7df0dfc0ce848d17ce2fc45f786470cea15dc53080c927db02dc78453eb9112201a9f4c8ab0a594f9e39a878aa7cb186439553e3808e0104217437f833a4ef41bf53e18a821de443a81710a16101270ace1502994f7e1f385aea7bb0d449c453db852e1bb29ecc5090f154efe286878ca6a7089c18f517fa26a031a433c7a910cd2db627b917e86ff29840ce837f16da2f9c05b80c926a615bc782846f130a2f929a9c19d277e0dfa346c3eb0d1a112a5b6c547277d200618b852c86ff06745308bef03262db41bf8be500f211ec40080009e0718048e048018a8e156427f93b30af21eb45f98f0317d6128c400533b82ce0642781cbf10e6a2f9427a87f7179a050c99d83331bbe3e6492d8043010d2db65f78a6117ce11d45f78bf114c22f9c0648675016e191c781437f89fa2fc4258915d27661eb45f9935317d60dfc5b6832f24d6030c38993c5803e04aa9a9c7350a8612c427787f7179a050c90e86ef096622643ff93529003496c9e2437f81060dfc40048f1808210b2443c805110e23c29ebc4fb263e1c2c08a9265029e0db49eac4d107614f4e00b8086a7a318fc3594b6b8dde2daa9e7d2f511561dfa9e6c0ef087d4e661c8839527314f2e2fc93c990ee22f23f7c50110020db43f784aea7334e645f453c781d611329e2d27f010d4f0e2e78670a7830f9c296458189fe1edc2c053bd8a924ef28b8c14522e14efe27f87b70af14ef627f87b30af14eee09c815902f94ee634c844ea76f059c5eb53b58a6e159c0ac88a3231e05f29d9c12117d6152c94753b18c0222942b353afa64618049d6c8a50ac91f3621e86b10f9a23629c3c8a50ef222545eb91c3270e2bca9d5c13d00514ea639a878ca74f4c1c3ab53a58c8e1aca9d1c35725d94e864798756a73f17541c5539d87ca112a9cdc0cf0726110a9ccc3dd087d4e5e285843ea72b16e472351798aca45e425953938672064244dc7c711354dee19c834126f54e462e5838aa6f74dec5eb538f8a8648e29c6c2f906654e2e70a814ea713077c175519b83c2466a9c3c1590a861efa9c2c0530bb2) (ReplayFast.packedGroup 6 0x13ac8bc54e9a1fa0bec85a54e7849222baa72c0b701fd538e2418578a9c33bec11890bca9bf175c0e554dd846e412a8c6d13506251c562a68715231a49929d6c7792759486e1528fc6a18708cc7b25053a8824b1a827c20b039120fe15c921b107d3e1e00f81309f0344d4a5880c29edb3e047c39053056a3db27c3c2b305623e1a7c0d0c31f020adc82754db8ba6072aa6cc0490261535e2a080bb02ed05e62a284f70af905be0b7850702f153562a6865f0e2a1deaa69c5330ac9534602694cf81320312a66c6ef24d5512ea258372a997013c02984baa6b74d6c3bf54c986724c4aa63c5350ac912be2578802a98b142421e54c1a4ca530493654c3a4da499408694c180a204aaa5fc5170a320c7aa5ec0b708de03e2a5dd149297606444668529073a1132a5dc4e502821134a5cc3ed005152de228844f09ca52d62948190865f13e419754b389f20f5aa58c049009a12ea9adc73d26b545f6a52818f031a05048be547f809651faa23c475288d52be2798566a95b17eca55c89f102d50b6a1685faa953059c0c654a78a324592916d22d26e545b68b682fca94b058c09e818a9cbb1bd472e4bf38a622fcaa51c13911d152862a7866d0f01527e2fd807f0fa622faa4ec8a516c1526e02080c4a5574aac20454998cca1e02a4bc22106314eae0a093aaa92b04847b5549382b24c42a47c647291d524605b854102e9523e39c8758a91b169433943f187e214b289bc393226d522e3268758a913013ca43c5d703a1454609c91512621521602891dca26f01e489b54838a0a159a1e5c3cb077a139aa40d12921a20ab48375479a8f24062a3fc5d304b20742a3ec36f26454d3e9a7863aa8f7025c10b54799fe20ab47db547784420c7aa3ac2210641089611285aea8e713f42be547182be150c0ba546f872a12241eb546d88fa4dca9a5c537269551ae0468e0ea8d3047c47447178e2e1df2a33c15f02e92fae3318beaa8cb4a0c9705463a4be053aa30c6030e55517e3fe8846a8bb01dc0a641338a9e198c215412f82660044097545b88e602dc4605459824223a2a2bc0eb22cd515603b9336a8a7140430983cea6db1e749b687a0a8a30de4330842aa89f23dc3fe88b8a3fb003c04348918272056427781210a7a4e2c25988911132463c3ff91fd02f9513642787f4a89721a400548b58096030a051c0a300510f8e45a83e2a89303ac22948319062086aa23c64708114f269e485fca88b048429e943aa8872254a20d16f16c150fe090943d8a7a2d844528779269550ee3df8b60a87314542bc5437a506053aa1ac485089d50ce031935ca8630dac296542f8d2e1e82a16c89f001550ae1b6842ca85322bc12480fca84f14c42b254258d2a112aa11c5e324f150860ef919b05ca0a74014541f8e621d1c3a285e30b9216ba91bc167246d4c66149923705aa0b4c08593188c23012c0e846098c1218442d744b181aa12c4220541d84520c7aa0dc0d501f1506606a817ca81f0584a07438b8ba20e2aa08c79b0f3a19ec19c9411088521ce43988f6a82f1a0439a920b06fe1e3c0678339031d50560ac817ea8270e842735411911a202c0c054078dea04947d053e18c7e0db421953d78fea463c44187e18fc205f29dbd13501854ece1ce80e9230d4ec6269878aa74f17541c3484985fa212447c53998f5a1cb29c3d34b26f745bc2b3535781aa3c6a9a1c6630cbe0e2a99cc09901854bf63a487a2a5bb077c10952d7872a112a959c8a525431de48cc93a6a51f186439852498a1210228e5c3dd109d0e260268388a38301342ea838ca2b303540c04f0387264e0277fc53109d611ac1b793ae9d1f18543954bf3a76212ca072c19101bf037c072802897e312141f293b897df1d0c193878297db18543984beb890a45625f4c59323951886310884e97cf48b42b24be58f4a4e0a5ebc0eb25ca064214fc29f0dd92f3605b8efe95e703ac0c84a618c1e16ba43ec5d923b921063d892188fc3134421f461788b24e022c0c4550ac915fe340844308821344258c50b02f90dfe90588830e6a1a043c584cf08850bde315867281ef29841bf80f705ee12c45f894110a92475c3da8be50afa15fc03c84f708aa12442458beb17ce2fa429e80b706de39fa258c2f701ee0dfc2588beb0a8a4622258c5430c2e2f9409082f701ee29841bf84b10c2a46242c087b70a8e115424591c117ce2fa443e80b72565185e17b80f706fe224a17bc0f706fe29845f782f708f611d45f2898317cd0bde07b837f23560bda257c77902e10bde5f780f706fe2fc417b854713062f942578beb0bda120c5f4839306fe03dc27b857d09ea298403c928f0f5a44dc5f98af30e6a1a0430b814f0fd61fb4441920b0ef24e6444a93b68c2f1cd41bf84d30f1623fc8e1877926ad12be090837f01ee260c5f284f514c201e42a3854309fe15ec2418be9072644dc57991c317ae057c44a88df0ff21bbc5ef928310724d0a07bc0f717d6185c25784b10f621854385872a8c2f2fc45308bed095e13cc9bd937d114e4a0c452877906fe185c5f280790fc22254924814e8fc303dc5f584fb095e12c430a811f25ad185e5308bed095e4dec9be88a510ea1de429b87e10c2e4bf23f0c0f717d613ec2578bed0a6e0dfc53081152766047c5f392dd179a02dc389933906da12fa257c0f717d612bc2a68a6117da))) (q (ReplayFast.packedGroup 6 0x136c6c855a589fa121c8d055a3a01a15dc87d55a187ba03540be93eb087d5666acc8ffca5a74b4c1af54758e8651d2924d2490eb15676ace9014a4931414924559f8c8e1d52aced1250aee4442acdc34526f15666870857721d555de19d9576ab2f220446c5595a1fe42dc17d90cc8b2f08b42cb81d0ab270da425284e6ab23192c359558f84d6099c3d1558d84c2097c175558ba9b6072c2eb877aab1306b40d482e8ab0f129c15082e8957f11d4238845b157d561624f85390fd1560e34c92d6ab0325844b18028aaff0d2ca54557d89fa121c2bd557b82860d440c7550f89b215eaa47c68108b61acaa3ec53928f94e9629f948e9d1313b474451798c624e92734c2a91cd13636298917889430ad4a8741078942041a3e4c3650f9134e60ac8d388bab17546c65433840a50caa71c54729c545de1f691769cab027472a504f808a413a9ccc4ff27314c9e0a19326a46f0d1c91b456d89de15b20dbc19f036d22b601c88aca75f13ac29893ae9b2713dc6c95489859e5222abcc29b24e9531634094c50f1d50f6092943ca4531cd419f9228aa9b0bf442388450f8223fcaa65577a4ae0602a5cc451089e0e74a5c46578946195aabac45f072610f2ab9c86f0a1a1fdaab8c1670abe1d0c2a7852caadf1c343be556d89e613bc508556ba1ca448c15990689f2313dc2a292649eeb3db47c882a51ee955a610581ccaabb53d4859554d82c254f61a0878d2a73134c0bf482789da209a8acc34122b127e6242813293db0d9ca02899893d71154a29813313d6116423589ec93d727e422f89ea82670d9c1b58132aa670d9c1b5854f0cc610caa94c36b06d25092a29c36706d2514aa76c20d15e953ae1068d40a95b057c6c254ab89f612eaa0fd37d22de4b1aa04c14305d54e9611f8672a3cb27241b789d49bfb28144fb836f143906f619281bd05a537d629d94090965366e23a93a495b3122456c4d938a8a12ea6c8c1df068a0baa6c6c4b7071929863038a609b0b13bc46f475b89fe1eb49cc87a1283e1e723aac7550a0a1d6a6b7c6490d653576282850d25291a4e02685d123c91a3e349868f0b5d354e0ef82e89a63156c2ac94ec97c7097c2f744e38c7a16ba16ec2dd09c64a4a1ecc1a107b129ae90781b894bf52ac2fc42dd85ba555a288c04b29d50b765358a5f0546144426b8be31b1a0af416082bf24da54646c282dd1aba35b46b7803b1b2206e4406919503aa016c02e8d312a66354a6c8c5b10b8a170c2df8df51bfa01348f24d8d94d636325f1ca6b17c60afc6c6d53d2a992f8e0f48a5f2a7215642af8333032e2f8ca9c84d70e1a1cbc16b8d418b9a2fd602581cc97c729ac15e8d851ada35ec0f582dd1add29ae2ac84e30abe0ce417581df2a520bd40cb8d7a94bf54645358a5f17c654646a9826d1b092f8ea8c953917c6146c2ae85590a2235046bd8d9b1b060c9caae87b91b12364416587130e221c8435386c717ea10c46b68d8d1b260e1c0fc83a329592f8e2ae855f2ad22c0419d8be2aad30cfc19e8af085231b8c1484007800e06e252fd51914bd559e0b09310aacb18543dc55638b9a083c02281ccaa7b138ca9e55618b3e19caaafc2bf05cd55762ae855909ae1ee46c5c6d90e5d297e6a0953909ae360c5358a5f01de03c46988d8b2ab6366c6c8876b0e5d556e108954b8db60a126c8c55d0ab21b743dc4a6b9a82360c53584e32a96097c6b982311ada0af41734d898aba156436987b894d7366ca9c8a6b0ede364411a82611ae529ae2ae855906661ee418386d31ae608d46c84a5faa7215742ac855f146a29c45358159067e14dc998922914be1cd41938a6e97eb36246a0851b09c2144426b86d90da61b746c683cf1b2210cc6c583a508022fd2aacc6cf050954e6a9c9557aa32360aaaac3cd0111554e16182e8aa730cac2ae85590abe0a040cc9538aaa346d48d3554f8c46086aaa6d5191b09552e27182ea8c9f187c3275547a41e54baa94c55d0abe54a42ae855f2a8e2b7caa4c3411749551e2ae855f06760cf45765545a36a46eaaa1c33905cd550646b835caa7f016ca90553d84ce0ba2a9dc2fb051954e63dc8d9aaa6f025c10d553580b6076aa99c55b0abe0264a8855318bb617eaa97c05d2a4154b60f092caaa5701740ea5529970e2b74a93c33f1729549602e81daaa4746540ea55218bbe076aa8fc65d0b5d547602e9374aa37056429b8170a84f13aca1355198ab2157c0cc551783b654562fd9513913e208aa88c05f01d9484e909821aaa1f0ac4836550d8062391aa56c5db0b7252b4a85c0371c8d542608f82f311d1541e4fe89fb0051541607592c8a99f0104a6755039ed63f1c158900aa80b13ec2a69404a2ef03848bb53e98a9e4fa2a80c3c90b96011c1c654ff8a021cbaa0dc45d283553f6278845f0ac9531e08580a1005147ae27894c6a10f13c42b450438a6e48942b3460f8c1e1cba734c6e323d5091631885d3048a19ca72ac2430096032a725ce5520b2410c0f88e4a9cab39a40f581f71ca939a673481ed210d00860098021018553ee2e885d50ef953e6021808aa9ef414485082311db95386a70906ea9eb41941188ef0a9bb53d4a6e8ed704663b1aa6ec23529b953d677a9069046242daa79c235222153c6007801f025953be0068019025953b62108498a9d7174c0e64ea7807600fc01b8ea6a2f3) (q (ReplayFast.packedGroup 6 0x2ac9e8450781aa119ca9c85690a0e140c261818127d65772b71c4c711195b862839372911b03544468440ad934dcc89f96c889630354233953926e60ce445187a3231e220c33d84b0ac8b591445756df8c161cbab6ec181030614348b456db85de0d7aa9cc46726e64e5c4515483872e0f3a350c6a108a51e468c7920b0f1e1e44286953891cf0cfc428885911ce482c931948322d15b6607893729753295c03c8ba8a50b4a140a756cf896e5b3ab6bc30505d55b561b5836708655b4e39a8758ada3592437b54c58f22133ca62569ba2ce09c4b4f55c187ca5702b43d69b2d0e32e2b4dc4772d355b1e32496c68f83498c3e094af0a0e4c42ad3c6152b4e1cba938c4fb24e15b3e9e18432ad8b58ccb6256cd8c1a1cba9cbc883231e03540c1818109a24e5ab65c13903055b262328abcad8f11943595431894a50c2b62d13f0ad22b2423e8d20ad8711f42b456bfad7e2a6423e8cb8ad8310cc21783e509355afe23c847715455af629a863a85a306b416856bb87ca113ab5cc66d0f055ade39c85352c665ad640e8758ad671ce4b58c6490eb15abeb068baea86b033c1f29434a587156c9614383870612ea2bfc0d50afd5a96208852c89635a9425856ad8bf60dc4b55c861117912c623384b0ad530354b5353d187ca1204b4f84310cf64f42b53c4b12d4b134422156a38d465a7ab50c07b07695a7e1f2848125ad53f603c80fc8fc30f7406a87e0a84b0f94242942482270a7408953f988be4fe4a7e568788ee5a1a926c8d524995a761a9958f05d5546e29b937b2a355a6e2328cb28faf1f5c05e569987265312b4bc39b09cd4e1e29b9386a87b30dca1e8cd6a6a747dc9a98028906b0d1441a5695ac7e03da8fac73d0f4e47d2b49c12109655a463bc92d4ad1f0d9c932568d802600940955275a98649d298cc327263156161fb9584ad1749b426084f923715a26941930ead0f117c66751dd8ba24772995c7a70e7a4caab42c59905415a0e1198fdead0300c42df81b8ace759cc1ad567fa32a076a2eac0510ba959f626c844cacf7228441155278676549a9cfc4bb273e49b230bc393210e228c4418616acf34f6c8a38782acef214c1af52b5a56a49b2b3ac1ad03520bb2b39c8530ef24c1ab38c2712c1159be19d833f191159b638c927aac7f0a4cb1f566b8dde49eab34c705053d57a60a295e8accf033c8b35665835a06ac18c4c21983e459c61052c58e324b12b31c2e503be2e7ab30c1151129597e2e885cf24c95976024812c911b2234405817cacb722540a483b4acb3150c326964719334af43ac459f8b3e19c263fcc7f08ee117c64c4c7f98fe119464242b9850e0ae22d4c5a90ce14a5629a9294acaf1b4c33a565586ba594e9538174aca302dc758564f806206e2b26d2a706b9592e9539646ac93164c46e56478a8202ec0ba5191a3220602b0fc47901fd45b6192961e8207040c082916ca93352644524c198c8e3062b22c85b06b945660b09158ac8702d40ba563f868a58fab20c6490ea958fe1929496ac0b52c40624753880658143a9417fa4ae05fa924c6470a8602dc23a81750ff61ffc43d88f924913c0e22b8f02a2db45b48bd563d92de5822b1dc1df06a60baa8d8c3dd23621012b1cc7cf10b93a1674283b4a46b1ce491a550f8a8e120ca87939cac6f120c2bd563587023e429fcd3f9114d58ce29a8566ac631a5cb04562f8d465822b16c331203558aeb108c64a6cb14fc9b25629a57a05d2b13c8d511e94f5e06a83dd27ae05d2b12d2a706bd588e19d83532019588619f8345203d4fb605b93ed2921587e11094beac3b0cec61355e186925782b0dc6970d46345a21fc0d507ba10fa8bfc22f22fd58661a492fca91714fca45443f83064fac21f542f86a650ba8b5c45d22d506f614981bcac2f085417f56158cf64bf221fc45d087d584e323864b14dd584627e8395090e0f42a4cd1990ea91ed63da94989e3f3d242bb8f1eac1f1f7407d560d83be566ab05c4f72962487ab04c3530f4550be3d7942eac0f11d405c864b081146468c880faab4309fc07b44c98aae0f7406a845d2b4205f426487e91005382e03c846f1c16383c2bb8e00ac0b0db43778f90ac070d4c3d056018e6a1ce463d55ff87b2016c17055fd84e23c6aafdd5fb18ea0cfc65455fb86760d0467055f9a0ae42fc1558f8a9093212491c46c588a61b1422655f7847e19d243ec05310f957d603c8e3eabe7023471f55f1809e073a181c5cf22f106960d181a5060557be02795c4abdb043415055eb8b3a16a4339521f89ee487c9cf8d92a91b1664a46440b8c6208b2203c4070a06102a9c8c3c3272157a60f282ecabcf17648f055e5821a0c72af1c10d05cd578635192fc9833193460c55df89b60b9aaeec0d5087d576e02f8084abaf575c80355d98bae09345fa55d79eca052471d55d587ea213aae9c24f0ce9574617282eb027e0a82ae7c1e505d5573609c9418ab971ce439a8cac89af135c29655c98b9e1744260439987320f5aae3c45929a557162e981d0ab87175c0e755c1873a114aadfc55b072a195aadec81d247156ee1cb85eeab73193405c8408ab071224ac155b782fa033c22954858ba25212adac36f225956ce1028063011156c635187a30a4e56be2278453072a1272ad6c1e724f156ae23994d285a3069c16855a98f0612e627c84b8ab4f) (ReplayFast.packedGroup 6 0x2acc451918f0ac62aac565873d0f4a4bb49778b6f06722a3cab38a4095571f2c5628aab033a4c4c52091c302862b245474aab95561f2c562833d2eda2a3a564cab311461ceca9c815f251a2902559caab0f9652bc5624aab8f9614dc562492785e2592437c45638f96158c5658ac9158a249c520892982b248a2493c56315961f2c56281432d4e06748b248498dde4d122b1c697158e1f2c5628ac90a6a2124547873906a6158c4948a4102860d4c91f89269253228c8c78161067645ec09a970e924f0d4c0a193032e81158e9b985632d9211c455586a32d3e2aca424c6970f962b1427996c5115e216c1af82f105ea5daa34bc6972ee11f2e42487cb0ece2b2241dd38f022a0a1c37782d68f974f045658929124e5dba081c7390676058469c861d0a865534a9c8103055e5d2c37188ed10765b4c3e585bb0df14f064248b63148149f63409760a2cb49f45474abda78216ba52bc34b22c92126bb98acb10922a3cb4c8ac92dfa2b1c0a1834723de29f4a828d91157a295c34096db10a2482c9f384d3098a23aab7ec849151e050c1a391ef14fa047c178812f0f6e3e4ab4cc849151e1ecc2a4930b14fa4a2e09782f1023e3e4a424d773159613fc19e884915921ecc9de84552dfa1de49718a7d25164b1c42885411106482c559849122ba538c5638aab2d322af2b7ec7b3067a13fc42992e325175bf453e4849aee62b2c19e84ff02864a2c47f9775158e1edc94c872d15661bbc29f815f25022122bbac14309fe5dd439686ef06a2150c0af8b5f10914a2ebb98acb02860cf439d884502be4a2abbac73b0f1e19ec3408abd06a203aca5b85772af55dce494892706aa1d6abb8c7ab2c055dbe1a9875a90931ce4424576d867e29049649505019e2af4b64868108ca4efeb8588a291cf4664b5e48d790a2239c46b920b098a4efabb5ca7d2c1a295abb4d12520de08cc85e576789be12a42908191085610c402680deaecb1d0c1948780aec71de4b235761867e1e4492946618cc216ba9fcc4f107264fe290fc54524fe487abafc0bf018200a2baec143031706740c551f1a3e222caae4d5c9098249b421384f92819138e25284a70a42148c271575b9eb6406415a8ffc8dfb170437e575990621e8a5d4cba900fa01dc55555378c4654dababc3fb074e0dc28ecc22f0ce51bf625691fb23b21bf2baac4ad23f6476437c447f8d5610e423f5753a01a0bec7ef5547aa8e06e2aacc2532ab15d4600b800f01115d3e00b800f0109193e355864eae9b5d3401d803f1f2d5d367b8803d20c55d2e371828eae93170c15b803b03715d1e04b85832e8b036c3ec882eae8716e40dc54d183d606e2004c1db0012086aa67d4d1299e0f42ba0c1430f465cfe2958190ae7b0cfc472573b89fa15e2954c4f5255157ce03c95f2ae7303ac0ce957aac1f0354b54960e9c2b3854a105737824638542b647e19106463c0ac87e0a363150493d8f91022a0db48d8816eae6b08cc3284f899f120ac415590c49f133e4c1528f88ae6739f41d5910cae63008c00a80c6ae5f00fc4078861036e192c1b8572d87d6114ab95c10b02d95ca63bc88a526e55c9ea7380fa9013202493d5725a32a1f3ca9a858b051d5c8e8b788949fff3ffc7ee82fb1fdd5c862328a7aa9ab12a42518130a75b14fc05b93ad28e14b062a694d525821deaaf8c2cf2be15c7e02c802d01de01fab8ec5b30bba0eb435785faae3716dc1ec971986e25c5e430881aae2b119ca3e571391321ffc0b75711898e13441da414789ea13440a383b48c7318e411650cfa19e41b415290e8ae1f228c4218b5f05f92d8e39a833f02b22d8ab85c88324161102b35c33f0e6a1e3c8a69310aadf14ecb7b4ec98a861de48cc88951d9248e27b9c7f511da22549c78ec9822a59aa2cbd4ab0e35090615e824106165c2c150801f0b2d022e031820301153a867538f731d4200f47644f73806a00e47b94f6f9ede0abc82e54139f8a3d442568fbaa7a30a2ca0948d9823e2392467c32b2add140e8b380cf27a1130e46788d91106498c9b985690a06130c21e570d821604aab70c0c101ed53f625184a70e354f6623c94fc8883110c22084cf27b15a9e5b088af10b61e4e19e835c888b119cb5488a32dc25a9a0c0c18303021344269850b0a1a1114957879281630d8c40d882110c222c43e98371016201fab85c011001e0c2c120822d0b4a0a82b84c02d0b661004b83c3ab06e15c16b5f8cb708f63372b81c15902fd5c0627f87ad0af94b6696c946cadff0cfcb7ec2f106b55bee0909150adf3032475d56f782422392b6ec33f2db956de09a84e52b6d570607495c0adeb459cb4f827904f60baab79d2792c7920c6306860524f11f263e48830adbb482c8c796dcadc731ec3408c76ad53220c8c796a8ad4f4dcc2b485032dc551f629a9372a72f03548c78883272e0ce43d0867b2d4d141e9cb88a30a0d48f638784fb24791a0e1788682a84313b4a3e52f3a5ea4bca9c5c34528410ede27a83b69f03128c7c04a4b8f62292a914c53524514db63d5936c9cff13bc9c5445788ae39fa10ec1a304395bc63028728addf18ac21556ed899e1e4ab75c3e70c7956f629a95bd2c655ba6385926aadcf18641ea56e5858a5ad6374871aabbb14d4b5a530985e64c22a9ec4d90e6154e60b0920b231e1ceca9e53eb867e1a043c853d181f6))))) (q (q (q (ReplayFast.packedGroup 6 0x430a148c10505210a36117863f2d0608cc11b8eaf2fb2013401885bf2fba06e4406881311c20a347f582cd2fb50a363e797df057e3f6c14684ab025a0404ba5428d8dc61bec3a8938d05195f7e0958101021a5d2c7ed57dd85465f6cbe582b31fb95f6e25b812eafb307dc7ee57d7835e0524be757d5a04a3eeabe7cfb504663f72be2c22f2912175ca438611008a5f44be795d7046a5f12be9c1491fb95f4674f8e0102923ac2be6c861113e0dc432585faaf7f5efc75957cb9fd608cc81b4d8f9ae208cc6c75025a04a08cc7f050c3a1863d52be4c5c3075607eca698813102e238444f86f70b1617f2817cfe5046640bab41d683202900163678004acaf17748e45223845e488ca9a97cb04625f22911d223045e595cbdf97cf008a082c82795692f6e469416482bd0b625f3411a8feb1fc222b67aa8fdb1fba12b43de88acaf9b409481b8f651fee401c01c97ccaf9f38ec11a8e2cacaf488c11785d32ad238ccb2b8e3eaf9b12b43de80bb06e955a60229568af9754d47d8822f046a5f32911c22f244654d4be5823504625f367e096571f8d5f2e9119535045e3ec4be4c2371fce595c7f657c787fa03d455455359fbe08c47db5223845e488c43e97c72f7e403c2e997c9009e52240e6901903d2080410685c11f9e54d480957c9af8e3d6c0a48ffcaf8f5f1c911887d045e579cbe497cb2cae1cac1069558acaf1dbcb2b57cb8ba61dd416586770b4a1c6abe4c23500de575aaf3c22f2bcd5f1e911887d045e3f7cbe295e7a3c20b242d885d32bcd5f167ee97c382923d52a9ac5dd075654d4be0d5130bf95c268ca83d8abcf08bc38b802d009e07240f482012d1608d481790252bce3f542ee805b0bfa22f445f88610fa60dc405c807ead173f9c7f28fe11f925c241d585dd2451488e91185d7045e1c4c38581cb066e5efc1418674a44708bc91197bf09f65a2c98f84bf0cea4694029934d0da61caab45c4fb0ba6013c0e6820d0e5d488e05a80bb2445579e81783ab2049488e11784fb2bce145c28c854d0a8a2ad41178a9b066e0ccc15e832306720d749118b60abcf5a2caf39264af7f405411a8fdeaf7b08bc06457bb8746021abdcc6eb05415ede1659486af6b0134b0853d183ca4f42bd9c85517be4a0cb8892a8af63037c466546985e251a2aa0c5372a815ebe1a8922aaf5b3b2442957ab867e1e42220c80b120a201c44480d50d021102bd4c4fd090e50e496b516991fe200c39d916922f55c3e0af970ea0870cf4821528f8a024a3a9f8d3270a564fc2bd3c53d02425e9619d88e4af4701e423180f8a4a70cfca9c9252ab730e4c23184428b230f74adc410786c617041b8885f10ca238437b85910dc6041c3dd53bfa77e509abd0c15902fe0d74269885110a6482c3bc93070f195e7e39f93daae4f14dc05a9726af3b0484991579b8a9a128c98f870b280a1dec02887f307155e66a209260a7e71eb49f957978a8a13dc3898f912eda4dda9a8d3510eb15e56b23850d29155e4e08a978a90030c5440056938a7a5a4a9d0c8390a1a4e82bc8c11f05e25e44b12816eaf2303d497fc35f25fe0532bc7c36d0761506e2a4930a8fc302dc3f087dd28355e3605687bb10be0dd2bc5c71324e15e260ac9490af0f021c00041718a7a04840b857858fbe05babc1c541016e45aaa26c5550a7a127c0af92fb0e76513298ac1210a6e13cc98a8564af034b2c936577fa57a4d12bbec7f50ef2482c452878d098a159abbdc63f2da54ae695c8452aef3056419f81750fea463c905941509a64ea2bbbd6290c755c9eb939372a7af056405b845d27ad587e03c961eaeeb0bd41af577382c25dc619d9294aedb172c394576b8a020f5aaf8c5d72be15d960d681a905c95c1e2db97069167059c3a4834f063d00262ef8627001116268ca91b32326162445951c9a392076a21fc33f027210fa704c0331c115d8633287b12ec95d062a5837708555bf61c79565aaca1cbab64c2f5024201f470a48fb91f6159a052c0a70c62029411656c58e1a3a3ab55d22516c15a6617990eaac9f03bc0a75649893249ac24d5637822a49ea909c2a521ad41d63119075012a484aab3c1ad03560c8aaa6c4a70541100e20186a9075d542e29f95b88b3f16542cf54d38b86593aa21c33f02b21cd48d684d30e494f0696f83c7262f13ec1c65303a606450488786a922214c0e889911b0d5e4482955cfcf03e238ca913c1f703e24102874d0e91f1542fe85f82a90566414285fd057055a42fa874d22721d11c5e10688e28cbf197c38b528d8a7a4c5a940c4692d511e6e3d2879aa47f16bc8c0870305361bb2017c02f0b6a0eac256837324535aac2fe5165806254d49078e46a297092c827512b86160a8283ac5bf046e542a838d12b20ea16f4838512b8b8a16fc89548818a8602dcb6988f70ffa22049554c0d9106482c9c084cf899e1e2a565c64d0c8e3032563c5472c6d2b162a196b091cf58cc47388a4953f1c6c39745638ac62a7a40ec81d29a52ace39d816106825532555c11f28852a3e2a188d894fb047ca1d4a578e72452a520c16714ad158e2b18aab158e29049998aca9483290453e8aab158e158c3d887cb033a0bc480548cf8cca1ec44674a419566228c4218ac5151e0cf439d953902be290417e8ac982864a02562c5630f9648dc19383451482066419f900c9557) (ReplayFast.packedGroup 6 0xe8c01782350df61b9c70046fb8bee38bc373c20b011917de256803d0b7a08bc3de881306e9162e2c58765005e188c0d1822f0dce17dc8ea95d905460b2415e86fb1b1e2194a198f0d0bba01744568f69201200f40f98eaf234d22b62de8363115a3d5c7ac86e30bba07cc9e446fb8dce1d942c585f723aa0af416482a32bb23ab471886fb1c793ab637387650b1617dc8ea82c90546576475687771e193ab62c586e70bee57643b291d505460b2415e8ead1ed21bec7ac4ead8b161b9c2fb95d90eca475415182c904d2219402c802f012e09ac1338033057a16f41b181a31d5a3fe4804903b020a07f435485db28593ab637387650b1617dc8ea82bd05920a8c2de86fb1ae63ffc7f7963910bd17de01787650b161b9c2de82350c7e08bc78a97c50392452c75f804f1c023a7c6b9885f2422465445f83d91d5a09ac75e86a90bb617da78ac2a305920b2c74f88ad1d7d1bee4568e191eae1b8c37d4f0d9ea622b47eb48659e4222b478646e7805e08d4003822f1d560324003802f046a3aac3738faf0b7a0fcc1358fc310ca0dc401994331c5121962ed86a924222192373c0070dce38a43bbc1f50eed1b9e37385dd000e00bc11a8eab0b7a08bc6c78f1101920fcc02e837110be46548d34d41a6723c42373c5dd000e00bc11a8eab0b7a08bc01593391e225f3c0f986e68b1716f40178235000e08bc0f4858b005600cc71585dd1a823aac99c86e71e213c4e1668fc49a8338ac2ee81e90b7a08d410586e71a8138b644f85fc8dcf5f048c9458b8dce17742c58765005e08d4003822f1c5638b41008fcd1d5a012cbdb8fd70df60a8c15a82a91ea625c47e54e2d800e1b9c2ee85db1e291b9e7d88e2d03d216f40178235045e3f241008ead1e2617f40258099117a031c43086e69f93001c7d88e2d1e2209a47d74fb183d23abc2de802f046a001c11791931f6222f4430837107e63f2410080c91d553f260648eac9f6307a42de85fc9e2b3ebc1358fc29c573c5471582011c513c56102820b1f5d3abe2de881b2f9a208a716c1e90eee00bc11a8007045e35041058eab1e22363e02093389a8308bc7148e011c22012c99c4765800e3edc3b281e9041608341008e3320263f3c3bbc5dd075600cc2de971b07b2192ca8a47658c7e001c7db97bf009600bc11781c91a82576480987650eee3d6a470c6dd05091dde80c82a3045e1ddc456c03d0b7a35cc37e9755242219242c58865917e17da3b2d5d9203208bc0258d412026072415182c31ffa3fc43b2877787460eac1f48e328ecb16f411787650eee1a9c14247778bfe17dc0f985db1f9e09ac80b47658dc616f41b18623034622ec3e785932a76176c806826f202d1bee2de803303fa1bec1b8864d0c961bdc8f385fe8df7219490888e1117e1bdc32485fe805f3f744568fe10b7a1bec1d180071f6208bc0178fdf0eee072402780451eaa0524716402f9fbe07a44568fe10b7a1bec1d180071f6218fc11787772f8a1c5c8a582011fd63f947168fc90bba5a2c2fe802f1d5e22f47aa804b0ec935ce01e91fa8eef1ddc164803d1ea922b60038fb1045e176445695691c5922b67ee97c3000e3ec411785d91b1d1bee0038fb1045e1bec7168fdd115a3f842ec8d731b1f47847ef4d7380a617646b9838d24e246e26b9c5d52f8522b60038fb11ae608347f282011f92177437d85b303d23f7c71683ab00660db41178777115a013caf385fd1d5e22f43b2c8610ec91dde16482cb1eaa3fac3bb91fa9ae7001c7d8822f1ae6013c0e482c91fbd35ce37d88ad9eaa5f4c716477785963fac15e8fdb0f7a3f723b2c03307560dccb8384ab07e604c400f81dc8df7001c7d8822f008a18fc82795690416175c2ec8feb1fc20fa4bdf8eaf057a0b2445643e9aea2030a146c1ef0bba0174a8b4007846608dc757828d1c5a010431f9683045e001c1f4803b1eaa0b3406480c3003e4f4c935812c87d3001c15181af2f9e08cc1468e2d046e3abc2df863f045e0fa44068815102e4654908889f0eca40bc0fc877707461bec1d18233051a38b42df863f0c961abc1b88fe3078a40923bbc777040a3f242ee804101860264a928f148eef0104044805700c64dd47e447658b7e08cc11b8eaf051a38b40d797cf000e0a8c1f48815242218fc1088041045e0234ba783a30792031cbea86e787e60dc21f4d4d128663f2219ac7650eee4eda003c1af2f9e18fc2df8233046e3abc1468e2d2fae001c0208d731b1e5a0c11780c901860cd42129135066e1d847f64335846608dc757822f051a38b4064804101860fa431f96830856153c19b4007a18601046b98d8f2d0606bc11780072f96032406183f30836107c00f91352faa478c3de8fdb061e5ee2003c04121860ac401d8d731b1e5a0c11780c90186106c20f91350dce1d9419a859705f20c3c2e48fdb205e07e4003885cafaf08cc11b8eaf051a38b4020822f1fd15d2e02e91c8851b08cc11b8eaf045e0a34beb8f552d0301247f4d3c501850a360d797cf03ee18fc14697d5006208cc11b8eaf0b7e5a0c11782a32d02203440a919524225d5c7f18fe906e25c1c1d18fe50db65d2c7aa804926723c5402c8285040e07547e4574b8546478c7f585c905823f6c08297251f924a7e103929e9fd308bc409c3f301911bee2fd85dd0bb63f241358fe8851b18fc119828d2fa6)) (q (ReplayFast.packedGroup 6 0x4ac23c8d18f0f22060c33d80cf01aa458c6044bfd85ea0bc4408960d17a52f6e06792c88fc311743f04af78d020ce433c4a7188b6191c39a96d30d02303447641818d02110406a818094db191c23a888094cf4c9cabd852b2ce12996b858850912703acabf46fb8272035419f8441030519e633c878e8ad7224c353898309fa03dc2b594732afa15ec22a80c9235619d437d87ad14ca3a2c5fe8c0716c62bdc0a191c3282e2f6c428879294cb150c07b86a70cea2994b098a6714e25674b69868106660cdc47697ab23e628d237dc0c90d4e03dc6028a6f016e0a1475882f117a6583490e8f190e261bea3e5d20f2a1915ae44989830a921f2c536856b180a03245378475265929b64c18c0501924a9453747cb8d4e260c2a486750a8a1f2c81c901b0c8e0cdc5ff81211ed60b349f282848f9703dc35389830a9219d42a2852f0ad603245368647254640ac75d87cb07fa13bcbce88390f5a23ccb698a7094db03dc2a2852f17fe04843d68c072e7a5ebc57b48939126260c07b8c030a8246ac33a8c171ea62bf40648a6d016e4a8cbbc8ec10f5a30627a9c9832356300c0648a6d016e3acc19b8f21a3e60cca78cc14327b921fe178887e9e2b0bc4091930e96e313d45b8443f872610fa789c3550f41221e06a8463072604e444392a89e1b532ca434ebf82b2361275ed16f29210c6e18d832297d7153c5f54eb99fa607e47d74eb58c061cc2165c2cb29bd3abe92e814e9d5b08a41914e8985e23d62724c70b071d38f6a7682d29c73010c9fb4e2f86822362715d25d25c138a601997069c2b4c949544d6ba44e39426a0c7a128461e7237dc6fb15fd22b6224819088af0dbc22b48a1a7221ca243fc1231c29219603b92e690bb056427796fa906f5014385854d29f64f3a414c023004e05b4a18481380fa048474447cfa9b6537c3be4673823e19ca37dcbe12f4e303a37bc53d2ded1aae2a093d68ce704845e845ff82b204e496845f982b2454220ac77925f50cd60c981788613153439e935a851f4aa45fc409f8c561af4339402f88364e42003c309000e00bc11a828f1d56027c7dd8fb7045e35b46b583348753013420a430f812e10e4ba2821e8613001c0178235051e3aac04f8fbb009a3edc6b68d6b0c4608bc06480c3084a024489a881305460be418783091f663ee410f882b106e54ec42e86e31e263d42148c5dd03e65d2a147c09f005e08d4117886507523ad4800828f20420a447af90290dba0a1410581491c690a4602582c91fd10a3e11782351d6a53ac811804b2f6e409c2dd86af051e0b2499c91d522963c641008e351fa20eb4355428f845e08d475a94eb20461abc02597b7204e40042dd8f5f056a17e48ea82bd1fe61b8c08282911c6a50cc7e885dd03e60a3a148c1fd052117e611782351d6a53ac81181e90416080471a86fb1fa10ea6432802f000e0ea2147c5f9051e46bc45e42918dc60eb42ff88bb117a1f3c43f82910dee0be441443a9845e17648f082352ad20ea445087bd2fa122868018e4902923d821d4c22f234a08342ec956923c20ea47b18e39029240121d4c22f234a08042ec91e1075238ac7a981491f990ea635785b303d2177437d83a9238d1bee37d971c90cb027c31f822f2f7e403c2ec91a52ad207a410682011c66404c7e785dd00b61ef4808971d0fb759fc45d47bd883603222fbc5dd0bed1d962ed85fb0df75c2445d46ab8bba07d42fbc5fb2a26464a1f4c6ab0bbe10e406d868911421f6a19ac04d01920cb419b80c3084a1d0c89a409f87d2001c2fb97cf013e05247a8409f866a001c2fb8fbf2f9e00bc11a8eab07d21d941179681057e0b347e2822f046a3aac02493391e22016437d8d6d1ad63ecc06480c3013e1ef436d841f226a0a140f482071f5e075440d91af1cd20be4409c3330ec23f1a3dec36d0c7e10ac2a5812c8df7007c06145f787d200cc19a87650b7a00bc11a822f0bee3ae4802804b2f6e40c437d82c923aa07a41008fd312e23fd4154812f24ee04ac25583f302020dd4b92885e8df740140a48f628bef0fa43b2802f046a08bc2e691e10b163ac40a48e9e8b1708bca7543e9866a1d940178235045e0fa42c58e0129d638e22c5c22f2ac6011475c90052f6e452c81882c9057a3d8c2fb8ff487d3001c7148007066a3efc1178211050a0cd40038fbf0db23f1a19ac765005e08d4003822f0b160e8c1d5833507d23aac714804927a6030a1f4c2c9009e452c7f48e00866b162c1d583a3000e0cd47a886e71c310cd62c583ab07461d941b1802f046a001c01e83e91d5638a419a86fb1f660b047e2808d046a3aac7148041045e07a47158d410bba16f402e91932392206c325886123c51bee11781051c5201040d180c326720244ba88f1103d238ac02e85dd0f8e20848c943a9a32a07a48de8e2a866b001c017823507d2162c1d583a52f9e0ea43b2836d0df608bc6b58d6d046a3aac1d58e2900820cd419b46fb9f7a17c47e29413056a1ef439743e98b160ea41d283ab0eca00bc11a863f045e0fa4be286fb095a1bec2f8914b1c0238c471b91d50c220ad430787bd8e5613ec27f86dd0ac6316462d80ff29ce5b0a37dd14b1c790fa62c583ab07461d940178235045e0b2c37d8e3d07d23afa37dc58b07560e8c0178235045e1bec7188eb107d3082c02283e88df71d9415e858b0756) (q (ReplayFast.packedGroup 6 0x1e3c0d2878d06b61a1438e897e920f1d3c1b38361002a009c011801d120e25acac0815f0e760cf4a02895309de14f46c292fb289a1fd43fc877907be210c905883910a60bf43c7835b0dc61a144bfc2f115fd1d3e3a789af12fe254c452899116c2256a4d7c7390abe28240a18ff3206213a45088a1d2c660cf41a8970e8e9f1ce43fb853b093e16ac17c85a70ea21d3c2a9815f25f61fd43bc884f10a622941ee8b61135e28243c98a269ecf1a047b349af926a25244ad82dd0a8e20a24bec2f912fa3fd40af901912c625fc4528b6112b626444d7895292ff0d9c3bc919925f622549c7897f12a540662ae8367002a009c39e94050f4a20a44a9812d0a9204840cb8f6a9feb0d9c19d86831fea4064bd393132043288ca028a10a03313fc3d689912f4e27b650a92e313d93fd692c8803233227c4507d399140f1bbc9c749f182c20cec94a9259100646643bc836725f622549c78a1112ff045437791be92fb12444be8a0912fe4bec3bc88a506aa44fc9768a2292ff2824248897d09de4bec3bc88a51fe658cc28089f11e3229744bf49cd8f56491a4d7cd850dde4e624beca0912fa40944d79329142926be508956d2c66228c0a18ff316de0d5444185010a561e844f781910cf6117c9cd497da04a1e943d68a15142255b4b1988af10b63c64bba897c93230d9c00a80271b263e444a5c7130255124624884ff1fea252c50784910f5a4adc4d789cd0d065e9c4c88587140d28360ac897ba4be4c3a4a5d019129612444bd8a0d0a9227341b394050f66281c81089af26162644092853d2e794086248897b141a1ecc27f89cd2032252c34192e3132140662488a0989fe3fca4bdc97b0922273427f94431fe91fde27787f692f7273424884ff1fe6252c17a897b05e226449299020892328242799019141a58cc4528779205e264481d8a070922252c8f992fb135d12462488a0f139a4c74504503b8922283c4e68a0920764c744a5503b939a40bc4c882dd028640c627d9592a05f12445079019141a273450484f32c6622bc42d88a50c0215b4b7f8a071296409627d8ff2a033124450789cd14122d8498e88a512961de480c92eb135d40661b392fb203112465048491129640945069027a9924bb2812c94b09e658cc452877906ce05649a588b9022a04844c88a07204713ec38984be8923282424889af02ce0d3cbae449189e612444a59023141a58cc45287791fe613ec97d8a06a04712449d1894a89232ff44e64133892204ca810d60d135d4066a028a069eeb3db47ba82a7055641727ffc55909fe564a7fcd6831f6d3fd64a58ff38abe050cac94feb8ef25e227f2c5230a3a139a7f1c4f125d13f860ef82849d8b3b1476a82331dcd21363e1884c9fbb01f499b4fdb8a6e507a7ebc33b19593f4e12582ca9fa315349324fcb8a8e15e27e4d76311493eee2a485789f731f7ca7243e98c3e0fa27d8d19f24d13e4e02782c903913d8e15994d29ae716d41d58d729ec32d8408f92b29ea7175cb724f0b8dd2574277ec2392ad1041e20d80c480e301c40834c1382be13d41b780b70242232241bc83706ce50125fdc8a50ef251c25ead633098a4ea241bc4fb106d2bd698d8af497a3153c9614bcb8d023032580c4650d024efa413c70b0efd19ce1478673104d219e08f92fe904f219c3d984ff25c62f540aa928f1e321cb45fd8b010dde1c2c0ac8827182119ce14780f718260bc417a88110f6613fc9718e491e322bbc339812f17a20cfc7d297a7068a2f2a75ec7b309fe4b8a60dd25b24fe0212609c7b309fe4b8c7248673181f04bc7c94c0981d62fc25f0cf19032529963408a6506bd21fe03c887e97a71c1cbcf4affad265e742e096d094df04845b847cb8e7619e2147c7cb051e304a3e5c7cb15fe4c4c07b931d1d7a306c33d86a31812111453747cb981e2f848f98bd301ee0cdc17891570f95303e0a1855f16c222943bc853705f24b1c5e9833325f64984607811509461c4c27d84bf2f160b6c273872f07770eec8dc4ebd86760cfc5f096191835305e75e9138980f02dc89c916f02dd3016bd591d097fb058419d954097f3159c263917a8f97306c1478c1309e64c748218aff25d62f82147c28f14dd1bee19d817e8c8713fc3db8bec851f2ff457f86430f5a306c07b8c0706ba0a3c428464397fa2bfc0ac80f709fe3d4c5fc864318120e4c23180d50d56301494c8c170df6306ca0887492aee2f82321cf5317f203dc27f94e3180a032423780b71e0a122c60b86751e12190c14281e91dfa3c2c3548f07040e08341088ed31d9a383c3e5953e9dfb1a8c1378c1b180e3bf27a9cbfd15fe13fc7a98c09090e5ea42bc851504e2457a7a9d15d0d5630125fec0f717fa0bd478c8810980f301c19e8be097fb2ff4941885506bd2ff65fe814d00de29bc03c807717f2204430c95a518123d4c603835b10a2214c3bc816f016e30148ae87ad0f6e306c7588c169ea72ff40a6806f00f22fe403b88110c32569460483332b3243ac23487b7182d2ff608a811f02422f4c60787918e2649ea147c0f72a720a3c5f08bfd26490a3e53780f72a722f845fe81390f220a3a758d20b11061a0423494c4980f0ce49f98c1b180e1edc07b833f15fe050c6c88284980f0ce49f98c1b180e03dc5fe91f3066e43aa745d619183309acacd4c0795fe0cfc07b4c038f6e) (ReplayFast.packedGroup 6 0xce4b0a4a299292191c4b1488d88ce03544a4895f12c6586433d84c31b3520a62cd85a70cde158424c801d004603b42488467111a20a43dc91311e9603544af49998b36169c33789ad137a24f44dc80d50c8e3d1a4a5c19d2afd1c6e0ca8f670e3524962db93ca905328c43dc882914511c6e4898071135a1244233871b137a24943d88367280a26cc2b08ff30a0226ac24a95b4924b15840388367002a0da400e849912491c6e2b0807106ce00541b4801d0e3612647b38925a26626ac28083d1079e1864042488d94021ee44148a048e371d44248807112262494248891308ce158400a85ab0b3600747f991f309f6140438d8495010e569c4468000924b14d44d690bf114a1de443a919906ce02dcbc1949102de143408a87570dde12b48df89b2922f02d47544913924a245c495849100e22474490894b121e244c4968929268e24ba489c45906ce50142b19427114a1de40ac964712260d14a539760929701c47b3891c922f124449284590ac2169c2cd86a70932245c496866f0c8e0674815491789222494038891d06ce50142b192ef125e248422c94270d0222a446a9591180a244c520890e832b12441b3905d032a245c487894b125a50142b1853109d624844cc8be71256159445193eb25de24ba4ccc54f002a008ca9997610185252e48b905d09222484487894b268e4c74497494b8a6a52bc452877911460d143a8892b27d624bc3a489992c31245e82e836b094a55c449684f32c66229430091f3122e15b44a58562a04315840cc4195a0ba06547b3c56125d5065682e8561092200540138133129606540969157219e45444a981211ed63d9c3d29020a2a313cc233856102661594451918f22a1455e27984670aca228c8c78015004e04b42b08195003a021c861915182720564a0c50c3928e254c03c90c2a267158403884910746126c1d1891d08ce005400e80792f0d42fe23383672e2a42fa867c48f28a5430e0908e18a17f509c4de94051365417603884f30ac226a4099894b136604842b388a5115e1de442d835d1eda4d2c19c81572eba24f281dc33928293d9e4b584910b4e168c3528f6712bd40be2fa88d2a04b04947d6502192c61584099849112be11949b988a911aa58644a5867b09e6254c6b79573126258fc49a494b86ce005401384fb0a9649944a59018933305641b385a70b364d2c0ba8115015640644cc82932c7e4de433882752daa14641914999824222e44cc50198a9652aa7fac54708593dd63bc88a5295d3dbe9bf88a49edb14dc96a4f5f822a1bbc50a46178aee3e9a25dc54d06ce0054013861709753a7e22e935693df005400e8087004e05e40968e9f0ac63a444f74e9f86ce04847af8e9f06de02dc4914be788ce11944954affa8824bea50ac543112a1ffc47c92388c2f2854932440388ca509c4538bdf114a21d429884f107260f741b784030c2d29be1b38015004e364c7c88a158e3204aa509c079266d27c66c994891f2125f61aa8b6f02865cfa4bcc07912f214044e1497986ce0da403780792dce270a446c07900ee25e2414c4910b4e168c35386810d4a126489947d581aa1cec23487d488bf0584ae641039eea3db415482ad1edd01c6414810313d2040c03889dd05f21244099845f138614045b088a50ef2466444689e525da0ce49898357203122361b38895271e045409086ef097e275222fc36708be25f49be941f280a13ec452898f13ca1de4389888c905301c40818491105225042af89dd02863fcc81885011386117c4be49eb9146571a4bed31513a920a6081807110522772446d661097d20a61a0816109e64a54988918f1016228c482849106c244fc2b489eb13e1201e85f90ce900b2f9ca0a479b85623fba264c367002a009c011801d12a65014ac041338a6e150c29e89ae80e3040c03884ff1fe62502038c103092201c426493bd08aa24841b3940513aa14e409c83dd02c204cc44687330e7619ec3cd89e8899327940b087390a7e2484099c139099101c60b0817b0206124400a8023003a01c449080d501da04cc3a789e113ca04e4234873928321f544f487ad22ba021c50941339242058400a80270046007450181392832264440195070a865a42038c10312424ef422a854906ce50143a8816102f6156417c84910aa600540138023003a04cca838139093e13bca0c882910062014399853d112204843bc860125064b1c3f4979d226e053c1f0803300e104ce3d9875102c204cc8ae813928322014941880712fa29bc4f84807a77a11542a48559100d284e4e180791c2d201e0b081392832201494180d50ea205ec17c88290e661cf43ea8aff14de27da3eac80b120a201c444868106825bb422140bd8e72150ca3888950eb200d404a80bd0faa553a4f9c7ad0f6e28b24f5c49108be11544f5945313e927c61b38a13280a28a24f6c49328a525f63a7915d13e5241e2a484ff14d1040e4be810309211d3e27f87b725310d8639d86810f1d040e1b0833b24b21a0c40589052f4e4c4c0818aff135e1cec3c784ff13221a0450a8a130f6227b2081d7a713e2040c4c88a1c86c3241c3a7836115fe2824b5389ae95ff0d9c50e9405146126be1b3902086c30d8497d8779114a2d8457f873b135d2bfe5048a26935f154c97d87f50a7a127c0af884f07be1de442987f91072482c42184ef067a)))) (q (q (ReplayFast.packedGroup 6 0x13540e685cd0e5d36d66db8e9b1b6a34ca74dc27b1b3a3a1c13d8d9d09aa55a4ab18e918bae1cba743c24b1b713a0e1d1808c9b8b0adcaa34dc18bb617f213dc27b1b6d35c60f6954694070eac501427b9ae209ec6d7852509be09a41338191032536d60a48d5e9aab13543974be780925352495c77517cd09ee0e98e8704f60a8c152892b1b720c146da427b9b8a20348ca8e8703d646ec0ea85df00ba370413d8d549b8b37147414e8783a6137c1754dc58b8616e46e18dbf0e423712741d4d1005600ec6af8e6d894612a40964e17894612a4b2e4e119ac2052469a44d789aa135a513c0f3144d0fa607883e8944f0fec5134e098bbe54bc344d67b0d1137c602e84391b3754bc41087d901b532661599212980b1b7424e4bf3880237c25f3c5cf29f90ffe1ff8df2979b5b744514ac1874e5f1a538c46f1d05128687484a11ee20acc7d04a2d997211bc5514a29ad8212721f4c05d07d1289e4f583a710c6223c23f43e981260fa2511c7b90e421e0a50fc10d02592846aee856894130e1c9d3976c91af01e4743437387560dca37ec33f11ad00f601e86fc940b14f446c4a0380665c6a500c5c52e5d27e623993ac81fb13ac07e49f38a865b4a41bc7b1106d10fe27a843e93df13bcbce49ed89ee487a4f5c5bd2ead26fe2df9734925712a4495421d846a087248ec5c5123926e63d9941a935b07dc7b149ab80de38224cdc4ef2d25022e022808a8e971d2cb344999849a53aa288c2590a21261e2a5923c930354a4038497393f201c24b5c07125e524f62a79678926b1534ad4457f88d215fa498c4752b2124ae26f9586843b188c10e49238a8a582a164c2c9009e04aa48ec03f06e9244e3c592af2b71201629b880491eb150447a850b0a123264a4848f58a8202dc20493ed10f6143447a8758901302dc29f8779233252440b7850d022a2022488c1592c8520a633487c383ce0baa14fc74b053d1ed6020809d01851e6e0268693084e52cc1c5471ba0b207d481f43838a960e0a337ce6d03da417a22cc4591581185e218849b06f610ca155c2ab0f3502f69d280bc8b4f024c06b84ca8b471cd4b2c44c98a965b3a248c1170f8510fe2319136869b3f24ae341958a921d0c19487b481f702d407d418380f2383a011c015003a021c01180c51392248474889c281fb04845f940718c2e01c407e893d032a12442d385a303060d34352896b0306257c3408367002a009c21f8963099250143d9941b126a04c4812443f921e0054013801d14da25240c98991130604b404390c283071d3c4a489ed0f6e005401180c5032627ba07ec0fd030610fc1a689e8887f1e1c07e81950c2e12442d380230b46007421f87b713c21a9434080ed124203542348f1e887f19bc24880fd1242035400e8617004603b40ca8367087e1d3c4f689c323ca3d12337c991032910fe3c384910b4e168c4f086a50d023d3a0c1c0fd00e226a207ec19500e212440c1843f137e03f434b89b881fb1eb448e80d508d24e5c3ee80fd00ee01e44b9928f135510fe0c181950c2e12442d380230b36007421f86a7069a03b4497876701aa11a4518871b140a19bc3238f471e9a15dc78e471b925e005400e871b091a27dc04380791c2215dc70b471b83263c6a21fc9f3256e28b44f6864313ee260417a8887125d060e38d819500e212440c189b90e9e27b44d689ab087e24720c1c71b067e06547ff8135092220a406a9257030520a619f8015003a24ac3db89ed0c86021c491891100fa0d14740471ba4fa12420c0c46903010d3694b8195832a01c44db871b144e0d340ca80710e36289c4ee8617002a009c414899b032e04ac446c11f1d1120a64db87492b1e4de238dc1950e3627723f0c7792519110623484408e37065430b895b0e3604cc19f8071136e12441b38345203e1f843408a1f0f62288c69c956f0dde23945088115237d1f8638d81950c2e256c19f8071136e0d1480f81590f0e169c2d1901d2cd61a943d88a228e37065c30bc195141201c497589b68b23185c7d645078a0e0d7a299c53f14e1141ea328854892b056445c440389e23c0c44189ea832b0654038849100460074489871b01da100c24a850712c6280c29993d68a0f141c3f0853508ce51f445288750b211f864d69347140916462c887e10d2e26fa3f0d3470502261a283c5350fc2119c414850728fa0cfc4528875111a0a042c880f6911b119c283833f139120a62d3859b12920a04b9889310cee193405c8e9a8fc3119c06a8949127a258c9a3853312d61cd414089310b2221ec47a948a892b100c00e802301da244c2b0849106ce0da441484950a02184c1ea806f0fc203543a884c91292119c90a94268fc31d4423387e11292132429984eb0aca02dc457824901f11f861b3940508ce22343f089fc911b50a4a13482988ce514c41480d520423c6a414c75106ce005401189490992251c1b780c51799100e248891308ce1584038836706d212644148751111a03544a4893d12be13249778403284e25ac4a388a90d0214041e788d524cd223641485610932007401180ed0922244c23385a70b4626647a587a50d4a3d24340896b111a28124ccc56112be2804446c1991d3d20a62b08499003a008c07684911226119c03885a70b3619bc4cc88290e9222347a38a2912be280429984b09453119c5148507088a) (q (ReplayFast.packedGroup 6 0x5024134957aa54304bca4a52978a9a1302947c61124ee5a127c4c3410ded20767c4881d1eed49f608495e2a4ef007c00880c2a4cf04e4a84525faa721fd292bd3e301093e1e0078f8683bb02740ee4d9f8552367a925c0430255491e2d7868f0c7948f62eb8610a46301140e44fbfa5f20baa75ccfbf1d723f327dfd231200a07ac7df523183de07cc7da4805827213cc402522f88fa50a489d521f976a2f1c3238bc8a32f51ec8cb952aa42b3ff47db82b11eb5484e3a1920f8a9e5ae2901c8f70ffa05ba8fdc52902d2480c21941cf809e57b42cc81cea3cf1c8c3ce51e1852657a28e8c54b09f649928e4c66d0a9e5b028e3c13916c24ed4a8d88a701de50da8dec4ff0af52fa62dd8be8a03b11d4323901ca2a348c48a8517b8e7a1e943c047378a6e590c1ae972702ae45ea310c7370c421d628bdc0cf2725455e2399427024a22943bc88968997229489c415b8e920c8a03ac16f02e60534016815d02b601dc03a84ca97ab0d7442888592416498c5ea4359aca60d6283ec2a5055241f28aacec5046a08dc82451518a021eac9af513782860d4407251338a864a82898cf91268249ea880d1732841054e27a8bdf2506054c1d850e9858a570a86ec5bd00720dc2867c7a30d8e1e72861c5d3049e55a420c90c2a18f0a8c09850c3849e46dc8d2820d07ad391e2dc81fb1c8d42fe1188da68b2b1654ab0505d83ea00b4aff5059800e3aec7f382311f81414e27d84e6a07f1734106861aa04b14041e850218a6e5ca40b7501d8a1614349a884089fe3057c9244f95a98204ba7a3ce6f1cb60bec72f4f1b824251526e1c15f0a8658a49c74d81894257b44034d4189ee530268dd7531fe12aae3778d84941f00349fa486f823e0bcca2a474588fa1d1240ed05f054e41523ccc471103a4e923a2c54326e62dac4524597abe2165a391cd410e461d1439e874906621e640978c330242346c7ad47998e8a1c8c61a87991b86057c80e4745941e1e646e1815f0a861c8c45c87450ff21ffc41c88f90ada2aac399851719aa13ec7a389870f56330c3ac864719b91d163918dc30f321cf43a48331141e047c7ca851702be21bc78d8d1b02be22e43fa918f0e8a1d1c2d7811f0a861d2429585270e6635f46c08f5b264e213caf68b2d151e04e40be833912de079c80b82ed087656dc6664f1b8f322aac6e1486f93ba3c6c279886f13a93e560d681ab2d1a3df47ad8f8305f6065c1aa8f94941f1e646e1815f11721ffc47c8a0ea03f04bc7d1501d89f63f6e5b5949c9f43003c9e2428b85160bb27a5c4fb1e8d3a6e37a8ebe9b871c8c3a48c1d0e461e646e181590e922a3c45c83390ff21de441c88a50ada31cc74d87ad16c231d274dc4fb0e9226a44d387450a2e1e847a3896e9b87370c3918749162631d41ab8e9a9e8f282c38787289d371c8c3a489a9134e1d6a6e1c7230e922c4c6e185611a3714ac0cb83552eb934169e0861a9417172c2e492648f333a6c391873d0e921e6429b905318f11e663cc87230e7a337c3d696028f33282c39e87990e46337a3ccc73d0f321c8c4f189e50eb5282e3918a0b1d3533b629b90529417282c27985370e7a1d2454a937b258d282e35187450e7a149c28b80711e8e115423c846708e611f468d8ced14163414a28922e9e8f1cf43a48fdb18f13a6e391873d18713a1e00880889bf314dc45b47238e921cf419887231bf235046f9c197203535066fc85170f2f064cb8047238f2e1eb419c87230e7a1d2419887452ba235040cb8ffd03be37cc19d82f515b537ce17a8b749a830ce43d68f468f2f1d2439e833124961cf43a483310f2e40343d687970a565d740cb47238e7a1d241988df31e961d143a385230aba35040d691552bda009c087872322060d540cb8e9b203e13fc96f85ae8e471d143a387490a4615743cb8e872ba23e5415a82b12202418439185d71f41350639e8749066237cc6a087971d0e431c15382a51f2a4184027812b02120b9a6a0cf4b1a82500480f4d41a0421cf43a483311be64074097968d09f61cc41a98d40a0431cf43a483311be6009c00a812b2039407e0cb8e9b0b924e6280ed0d11d0e3f261538fa29f430a2c2d74f63912a517c52b4f4f8b5e079cae84df39be63d2e39e874906623d261788ffc9d3f0bc47c54df3823e37cc74f8197067204bcb4687ad2732264469d87a09d3f065c39e874906623a7a6f9c3390e7a1d2419887450a56050c0c88f491be657b474f4f4986723d1e295975c9e8b53a48654f1f82be513c9c74f1b804e00541b3812b29553a7e3d68fa296d7150c39985170ef246640b98b6b0ead165e8e785d70b2d3a6e39884ff032d3a1e86e879721d537e61aa852b028606443a4874504d257426f9c35502860bb413c87ad0f41370e29593269b7f210c4284dbd84d206426dcc4a92a9936de9e882ea97e70d2c07243fd87fa2fcc6fc4db5a95a158a6d7c4011bb536766b38dfb095a37ca6afc5210946144c43e91b7078610c2699c1ab094e129431885d30b5d0ffe19280f687fb0ff41ff47db89be0ba2271c5e709c516d642f91b32a9d09ee13d8d9d1d0e16d2271c26b09c516d674d8d3304f636742da94891abe05246db45b59d3609ec6ce8dc31b6a3a7c0f48201041a36bc6df85b50fb617648f08db88fb736fc2ee8d3300b636f41d587db0bf93a7e13d8d9d009e) (ReplayFast.packedGroup 6 0x5e525fcc5150a4e1dfa525c15f2c8d1f563ea915893a7047c5b849cf958a589c6b7486982de1f7e3ef80fe8cab150c56292bd2c85185e8758fa31f920ad446291288b7754e445196c3098e13149664495867a16ea22fcdbf05f90c0605a9654842b1fd43bc918f114a2fe206bc33d17a9002e2b0830106a6002cbae852b02865a72005c30101ae08541a98b61114a4664451918f0a6e4bb40059259169a2d3c39c8ac515f2158c96c82f5070b09fc572400b96c222943bc815f0a6e0d4c976817502e6045c08e88a717be4664451918f09e6130c4e789d319ae2cac66c93bb0e721d5c06780930ac611f422f80ef01a6332c00583e50d46114c8b38869072232d48f183b0860308545b088af10b6035c2b084c319820e141a8975d0a3214a4295816302ca2d84457885b19820e140a18351114a46643bc815f0a6e158478c967514960bac0f281e70602275466d80290e76125466c81750eb202ac31f97390c2d12563868654860322bc42d8301092919560af89d5127a0cac0ba80f7016a158a1c2cb510f262caa10ac69701ae085426143018e760cf4b87421596c222943bc88a31086057c29b856119160d4460481431e325d7403896750a3214a4295816302ca292c5fb8c4505d60b9c0ba81e503ce0a1c14b80ab00520c0432a8433042a0e149234a4b99da13cc5258c3316fa0bd48214c8b998233b46458b51165625444a68bf7067a16ec5a74cc196c2228c8c7933124b2336a645ca4b26622c2262ec15f2c85311639d87391a492fde2a789730f624b8c5e9870d09b656242484a4b99da317a37ec33f0dfa0d72330d64528d9195632a8660909b0ca490947d78b9a3a4234dccb52dea332a2f5c45300e10b4645781bf90b60b4206bc0d718e613cc0df8ca12c6622bc42d85eb0d3613cc06b8c73037e3284b1988a50ef226cc4d8853716364c740ac929519460ce49b68c9f0ac64b6448882f517ba09fc5c6469b81ae31cc0df812f18460cc408f8e9e837f06fc58d8b61115e216c63985eb9e325dd45c644918f62292c39541bf98e64c748138ca281af158497581bf0a6e1584261819701ae0a4c24887d716c222943bc884d17ee1d24b0c834926f2577cbb285eb0d361a8c13a807102b6491428c81570a5255e439781752c7a171c2e593fa97ef1ee4805960d05ea2efa426cb611152235466c8cdb19ae586433d963f0d4603dcb638cca8faf4d1c5b08cdb16a222bc989885b06724de40ef8495aeea2efa248c5610f0e12443dc900b092a4c7417a960d15c912565b088a52332336466b8735158a5a52248cb61115e216c452919909224c745a793450dde569cbba8ae489232d8445287790a6e2cacb1f80f71222158a06bc561032e06fc2798537025e2fdc62287492c320d249a3867b16c22294454877911aa1254426899718ba264c5848c5b027205649da86a3269605d40498c4f023a12c406b96c709221f5a426cb61114e4a0c452877909e614dc08f82f11eba05bc0a888fb261e05cc1a1802d026e04ec4a8894d02ba213224accd9186612545954c4599b62d4462f8d2505e217fa5fbcb61115e216c5fb931d16120b46178835e837f158426192eb0a9e31141498bd3064e1c341688bef24264c641698667067206fc9898953228d31162b0819725de04bc6228cdb111a317a622cbf7263a2ffe4468b0897ef13cc6198b2b023e471c2b14baf85e601d2248c11d09212cf66928b51092a317a4fed6430a1a2b122f9c0b502dd130e66084c30be62cf24fdd19924711c763d5936d23cd17ce38e8d0717ee0bd487b415386be215c3f18855250601e472792a9029a03fc0a985f3026e04ec08e978c8e3b1c74660492789fe1cc2261c71d1a0e130c98e8d0c8987130c3c48d0a89871c7468389271a1227ec64596190cf61a8c67f846528fa130c45296c70ef22ffcb1f8495188927ee38e97731a0d249e38e8d0709e6249c8c788a32c664ccc6854927a4b227f238ec71d124e343238ec9fb0e3a342a4fed347191527ee3d98ebd25163112493c9fd13f65dba38ec71d124e322a38ecbaf167a0cfca218a8f0e39249e9298baf16791c7617a96af188916ee39a853509e6394cb19921711462294457871d0e3e482c8cc885b0f1e5b4c1ad85bb0c3e249a5d7c5630e6a4c2c645833d1e322ebc17a807706ba46b442a84d3098a4902985cf1923e62ebc62292f385ea455603b8866a1ef3c645d74e4f80f25ecc1af4c0d83de393a171c2e327a11d4e34087350a7e191c1ee8c0d10f223b43a9436186820d82817c4f500fa40ba86dc07905e24c3407f50d18a8e4b0a862cd9320fb106c5b6505f9d4a3e7411a8f7ca0b73bec8928235217939ae11a8e6a9d8b45548558ec50462416a065c0cb29b1415682f90c520aa0acc86d4fc99f92434282fd07d20be0ab487b52e98cc650140289361071547b602d85dd293d1c1e26c85ee88970da41b5844b00e10a6614c91ec85371d0c14d87070dd94b9e01f8e2b8b8a551a382c54d0e7e1c143bf430f8c4e0c3a347c69900e21a3a168c013004a04b4168482d82b204e4715817083c7266c4169492837f2bd416a81bf03c604b409f82e8a5a31c34a3040cb803e004406552b7825e5a3495b52c1856a3f128b9d17329ad4ade45592c0a2fb037c8be52b38092012c08152af9f0e5caa7f3c0071fcd4a9614382e4a547))) (q (ReplayFast.packedGroup 6 0x1d642f8863f05ea14f45da881109de2f642a3836d028e2eb4246842f085614a49a74ad3972a2a0609091c694f7057451a8a972f4e4bec524877910a63c64bba8a5a94cb0cfcbd04a4d89064e7251ac63702ba28d45268d2d14ca319c78a8b590286364463382f115a645545e24a65824214f48f9973d16b129360ae8637146a14f42558121149a29ec540812f14ca064cb9e91c71eb62bac561c27f066d29968e392c9019e3c64a828b7b176e0bc4bc88a64950318dc0ae8a35149a29ec090853d23e65cf48e3960d15d529ee277812114f62a0c1788f15148e541456188eb06be1a04269885110a6482c3bc93070f1529ee090853d23e65cf45234a4d824212ac56b9281259247cc067812f18d6451468982f12f22219c03c8cfd091a3e3251ad351146a1cd429e812109de5cf43fb8a4d14f6410c0a18d910242471c5c04a7b8a7a0484b9e91f324b9293652291f3150128d639a853d09560484b9e87f7146a471c9018a4d025e29ec5bd827f15b52dee96491c31e3254145bd84690d0209c42c84a7b90223c645774a4d852658fc4088345259d28d639a87f70a7a0484b9e8a35146e3c64a828a4d14f60bd43408506946b47cc14983452c7e4b3c51a8a3326f70bd49235351824213bcab9937b238e4d44b1f827f17094b3629e92cca6a313bcab9937b0242471c2559351025e0cdc5c28be11eb54dee27781210a7a2a148f9829314920564ab7817306721fe4967928314b60bd498753639c6639cc2bb8e7ca69f02fc06093ab01c9480e05a92031589141e1af850710a2134c90593e6a59b36149d0899aa38f0bd403b92fe990b04948e3466182ce0d2ca3b463782ba4d8c31b934f15fd18de0ce815d0f724d8cb1692cd0cc218dc89f88a5114e1de48cc8bdf25064d14377872b0e5a17c428092fb1526321403c8479076d19860ce937b2036402c29e812105ea5cf47b582cd057e4be46a982e71466198457352cd833a406c8058121259a0bd47b586ef057e4be43968d530a02296caf98baca6f7050c0ce901b02423dac9bac2bf23514db60ce901aa6c706743dc901b26ae31429adcb5b287e34a29abc32526a33f84acd497f8e3e25fa9a7d329227e50fc452877925f62c84996d3251ed94ca66539327a5f60cf4b26532582ae4c5231bcca5024218dc19e8ac91ec54c561a8975ca61b14f419e80bc95ff32bc57f8d2aa61732b457f8d28a5a7322477f8c92a59b048407e8a1519514af6555872ca55332a467c8a5d1785481e39692070e614a7e19f86f6a50314f45ae812109de3c5463581592c1a2f2494081729e2b05642778f1489674d3c259525d868a58348f7925d15d14a2e3238074a5031fe417a9688a4bf171c94f525d826a0bd42835247a5a62b12920c2f515d5485e39686ef1d7d484e0b3834b0315457e2a7915f065a1dfa8a2c0b72f0a45128e3c6f52265117e22f835c8f3b1de4422879c9fd719aca8f4f159e2a497494645738ef246642b94fbf89064d8a7aac355281139761a781670645325e208841f0a59057634b815c98a312ac95048198f561cac301860b103249e49ed4a5789de36144cd815f0c022c7459088a52c65212e351807112dd20ee1b693fa8cc30ce4330479da33220ea0ffc5f103fd1d6e19d80bd8e72057c1ae885110a6210c3bc919905fe5acc05e4733824a39720aecfb902b91a7e27f814306aa3fccb3a875a842f1404bac872e82bb05741a991e70f3a1e843a3869f0d465d94038924504d63efa0aeca6702ba085c31b8b61287e229420a8b1e8c6f2d4cbd38ca4842f1e9429e821716c250fc452877923324bec5908a390ae64b6457882f5068709fc56e42178f4a085c35196090e6618dc97d97a702be1de45aa8a4310a619541a1835e8c6f048429e8b1d1522056409c8a5702e632343fc96a325062dc46414217824214f410b92fb2f4e1de43ff8b5510a623e41af96b306870bd457d827f15cd085e58e8a91042e325a0aeca670f4a0484277853d2c321a8c0ae834316c250fc4528b59148a1de4ab9816f161a02d4b1f8afc86872d4c68b8acd042f056409c863728310576b0c86a30cf60be41a987a5024206743c3853d09563a2c0978f5d18a22d84a1f88a506861de47ad884b02e60cdc5e7815d045e088410b8f5498a30484277853d18a23fac0ac81730fea1fe494092831e2a29fa0a3cb7108f6051a533c19d14cd31fe63f8ca518fe320c63f8461192d457e33692f0a2b310044f750f788c240ba7eecb8f19060bd47ee4fb98f5a3ee2821cb592ae62c327f5cb552ae62c2a7f2c1571f930d24b0c829326f209d40ad4c519a3255cc6284fb986a61e8435180712eca1d6a756c6ef2b3d295e0ac853d09de0484bd381731b0a1fe4377928310724c3ca1082f527322e3c90e8c829077295c41d88949d3f292c2378fb89d23064ca394e5388d2313a5b7d64b06bd24c607594b522bd22b649895972c0d15ce2a189fc8ae311ec0a9444986aa050c2ae848d0ae64c9c9f8818f0a4a14ac2248b6f0ae2139a2b9c355028612342bb857316de3c4c29588ad1fc9393e238846b19e136fe89c8feb114934868c08ead0b5d343692f947096bf2d7c52b4d0b975251aa2d1c1590b453426565864b1a41341e0ac815f163533fe179945c998356bc24c48f58c8e11d447a4c8b823e301a18ec5270a520c72604d1990ef2) (q (ReplayFast.packedGroup 6 0x1bbc9b08e8f25511f863f08847908e44fa3f0c15d034a4bac3f0897f26511f2e3e582e692ff14f409092cd0dde4dbc0a1931506a23c640ab82e7050e3f74469c33d1ec51f863f08afe90b30a0419947e189de1f84b198847914a1de499647e19952057c6c286ef26de3c6495447cb850e117a312c41101910c0623a94e485370a6c386854f17de451c303872e85ff21ac46941a5834a0bfc8d5830102ba1f2c0c98121095604bc3d987e10c4a0d4478c8fa5067a2a4c61392f317211f86255812f277a1ecc29e8c6902422b543f08cad02be21bc78c8bc68fc315242ac87510e86059c5208865016a19ca3e5c1a51d7a0bfe180815d0a7a067417f884726b62a043f08a7b17fa1cec19e977d0f95211e255812f108e4bac1a8931502ae28d419e81211eb9211e694930b18d2484c178813528b10bfe18081a50ea2057429e84ab108e4d6c4bf8a7b05fe1cec19e977d25f5211e0ce8859108e4c2a3e5c53d163e1f2c58647e196a63294afd8c6102b21f848b44a81a5d614f4090973d16a62c34168913e94f73294a1f8b1e908f0d440a1931505ce055c1438a350e760cf417e88470ffa4bea51ad44519491f7e3ef8c5c88bf057c39d833d08bd1f7605a8125204103ee23480fa86cb49845914301860206941b287b323564ef40c98ebd0fba12ac0978121238e3e8c19682510496094c117823b1d523ddc7d590751efd1f76255812f0a9215643a8874302ce290433980b50242219207dc0fb0d025c2c3ee48659d5235a4b5280c886cb219451a8301034a0574090836514f644fc23e80fd287e4ebc45288af0dde0db43bc885b25f62a021b2c19d095604bc090853d06ca50fc23e92d91eb640841788329016a2bba1b2c121095604bc0ce83451eba0d9419f8e89161528d618081a510ca28d453d913f115e216c45286010ef21c3429e8121287e27bc97d836d150311f4bba8c0720422b7458b80ab016a48748e48af094f71d4417f4a35895625fe1a283e290cb06741a892a290b31d0c193957f02ce0d2c5b94811972a5b6c61547cb824a49823c9c35105ce0bac14a81e52f6118a658896db15d90c060d28629060205748d5879303251f260af92bc8f2704843d984ab1d7a3c641a8812f1f4a1e4c97d833d0ef2296c42997748f2704847d1832d045e14f448d891914e6293c178977510a6215412882530ef218049418ea91f56456403a463786a2050c98a88290dc918a61808637034a1d4417f913f287e22943bc92fb14710bfe277812102ba14f433e973d163a25644aa815f25f6513419e873b1b0a1fd43fc87791086482c41c885305fa0bfc3c6835b0dc618a44bf467d96ae5e9c6544637860204840ae853d1e324c540ab81730ef2214c452913f2eea2f0c3c98b8e860306940ae83012356064c312ca410a0f3c6414243018956141c0ce92eb068a0f8c097853d024213bcb9e8f5b146e0ca44758301050915ce18592be8a0f4bac1b243e38e1a4c621b2c12109de0d9417a835f10aa21649419263261e2d845ab436586ca3c54a1f8c652c1a2f0a1b2caed06ca58341788b1086cb2d5c5769459060304d46c841a587c6069451a815d19564c9c69641a587c6057451a95cb0a7a127c283815f0ae6155419e863706021f2c1ae9655246a214442980b70de2210c905884f233206949d483650c4a27cc38f8be88c6f0cf409097a71ec62b24522457395aa0484bd38b5b1e32471c5e345078a7a32b454981212e7a2c7c78c91c717210f8e1f18a3502ba14f424f85070ae6057c31b8555067a1cec3e5965506ba0c0433e8681016e02b44288843109e1f2417f4637af4e2d7478c8bc905ea21922b9c15d0a0e14f46578121238e5cf45c98f191641141e56b932715290f8e51a863714f6141c2b98a6d0e6a155429e849f02be0cf43e592352caa0d7433e867f0d021bc437980ad10a2210c42781a506ca0f8a2b9c81116c6048439a85730686214c9274343a4064a8c1a145738ef215cc0908b630a7a05cc0ab940306872bc48e38342902329b439a84ff0956064c1a881431502214c43687ed06be0bac1738811025e0cc40908db90ab23e8c134826b0aee4524a5b8f9f118a4f44340940718412046090819306a2050c27f8ff31e32480c173829705d6079c0f2967509fe471c966881117161bbc7f585470e5a1cbc2bb85f1028e2b4c5c44a8183263c645368779233232149a289f30c7e2a345408b74951b1bbc0c9814306a259d427f8ff31e32156429e82eb05ce1cb40f382970ade15dc0908a8c95a70de40609042951b05cc0b7815701562a348e38b8a951b064407583792ece4f42283ca7b146a4c3429e81212e7a28e40a183511e32293c17a850706be1a044298a8d0ef22f5a53dca7b146a18dc0ae8b7b15a5410e17382eb052e0a540f38feb005202fc1bc4f8d9fd60de25c0cbdf2e212b4e0ae853d17022b4c0908bc5a4c21de4429835d0676471c5764b8189fe14f45c08121176f498450a87f90ef21bbc5ef928310a64874397835f06ba17c419d814716752e0629e8b2302424b340ac956f027205cc37787f9243a4a0c5b8966e96f72dec0908f1915a6285437a91c717092dee27f814306a23c647f9967505ce0a54569812116f50de6217843106f24f7a5bdc73902be19547f884ff0a7a05cc50a87f90ef21ffc3778bdf2506214c47c872f06be) (ReplayFast.packedGroup 6 0x62c28c816329810ece38984fb0946157c6888c9316c213cc45288a70ef22f7c0a1926109ce1cbc9b78115072217c430a8ceb097e2ed41b6807d076526566268ced19252496238892526e525fe3dc8586924b22943bc887523322492201d32b17ca19ec4ca8c4f22a2100c61e497b9d5a24da4b5c85306b52496acf86ef0c8e24943ac493b889a01c249bc4710c8e2844492d365260e0db48e24907981259da469c11f184521fe98f870b09f6128ca60968d021222ac96f872890bb157c0b387432f35211e1978f5f24d51f3e27d870b24a11e160a187928e671ccc08f8c2b247231aa399c77924c244cc657467d98564e3c6354581995234ac78f8c648aa714dca1d4415aeca34ea1acc3570b0e479a1a6d19f0ce1078e0058d1e82bb0db40ae41a589a62dc20cac553239505761ed842a8037069400d815d03c606541a686cd2f4e3c5420a931d06b2309220ac34d2f4e0484366867d0b022104969434d869a1b340cb87b118a25b141ac900b227e0bd4452841515b90d3636684ef0f622c8c33e815f0b021f3c97c834c832b065494f819503c6069400d815d287e211c33e419582ba069400d81e30e6606543c284ff0e9e1edc4c2933f12491e1627781210a7a295c43f86ef227e4dbc452877925f62c5456e807d05ea23ea0cac4ef024205740d2801b03c61ccc353853d03d218543218a570dde4dbc39784db1aa60a1c3c2913f1146229445388830ef218048cc8bdf25f64c8c49d893716422c541b686f12da63bfc0b9816f0c7e2c5c28580ab085e121451c8b1900f255d430f81948f0b2d544698b1c8e672c8c5ae815f25f613bc6c287790dde22949b79633167619f452e864315d9078e0d2801b0956078c3d886cd032e4a843d88a628d9b1ec4483465f8f621c3446783270526197c57a41e3834a006c0ae86cd0f0a078c94f913f114e4a0c09080fd0dde4dbc399924116722bac03e814c8e671ccc42e833917a9217607e86ef26de44fc09088a7250615840cb896b05ea21724b5c121095651647ac813523de04ba42ecadb14662b848f7813516e1078e0ae81a500361b343c2885d09fe1d3c3db89850e5a1bbc492833f03c524964cd883911e64d1459c8aeb2d922d0a42ec87f067e55bc42e82f5178121fe0cb84ab16aa2b9c09092cd05ea3d6437794ef26de2cd4a7c886580fa38c23c2c8650f0a50fc5ae8aed0e660bd458894592d5604d419c91ee90cb13fc3a787b7130a1cb43778ebf15da2d14b648b3a8f0b14f45e18b5705ea056409084ef12f51b3614181a48d1b02dc3c2466584663c22248c68f06d65124038421d846e3aca0cacfe30d0a24949fc40698a4a064200dc1a5092201a49de848b08aa13fc2a491d70f6e1d3c2af84ab0242065475e81430c862824097808d00361bbc4cd88990ffe4bec10e889715125b24527421d82420874432401b80e24bd4394860b0d9a1dec29188ab003625aa10ec6a718fa307c5c580790d1a388470f88690cca08ec712821d1c3921965548a8b14ba294a0cac121277a11542a491d70ea21edc3a7855f09561d0c0ca89b902ce19cc0978643011a562c43f80bb10c921fe43f80b510d201e403b8ba690ff2aa453c8a53036201f470d4069892201a443f48df88de01eca72487f834a1edc3a784ff02ba190c4238985267e266c44c88390ffe23cc97d93451922321cb648b92908f190c3db874f09fe211c3f086ef1b0a057c54b887f1925211e42389b5267e21fe05b81212e26266a423c97f19251e16880816e80d30694248815d108e261425591f3025e190c090874f00d21bbc4cd889910721e143ff88f3268a237c53d887f02de02dc5564a7b97065b2462048df91be2ecc55c82f128b921feb64887f14b101a609087b709fe4b240a1855f1ad2139c034950512d5237e5bc91c714f1211e32191f30e9e237c377899b11321ffc4c2884683af075c19148478242211c44b89b5955e5b2452d4847976a0bd442348df8f6e2d92423cd13176a33ac55d8c4d00f65cda3f0c7b709fe4d7a248c1a502ba1f8497584908f9f1bbc46f4491908e12421a6c4ef02420d343e786ef1336361444c860102be1e144528c2b19264b4cae382f10c26140464d814d00de51ba3e7c4ef02421ec4747936125a6057c4bf8eff28b62aba346c32d02aa1f3c0d88f70869b13bc09087b10a7a12ac38688cf25c63a3c5e9936109b2055496895890e56182c969815f25f62f643bc8dfd114a16bc2b284550d1a25fc77f834d19dd25fe5da8a5d19d516060908bf70b021bbc4cd8d851b1a22640af87850ffe30ac0b782f1029a03d454b45818cc6153c27787b10a7a4bdc74793610a4e25fc97d8bd90ef20db44528581085525fe090853d172a322417a807d029a4a0c45388b7152d12464bf8491136a0d64255812f14f6199427781210f6214f49b08e8f15022a34a268bd907ea06747b24a8d99065b245c74a7b82421ec41968fa289230d64255812f14f60cb424889b58dde4c946c2449194f6198c2a781210f6214f497b852709221fe441c89ef06da094421944918f624bdc39f89730a9e49844da849094f704840ce8f5a86b304843d8853d0e1a233c7478bf726c2055453d87f910722a0405d942119062eac0af833d05ea0d62540cc8d19d229745d84a7ba4c205bc05d8c8c946b184c2808ad892ff1ec4654815f1b0a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbf41ac874f2562130c2a080b71d7a3c641a88ba9011a0ecc1bc833d1c0e219473743799846320408f90da86b30bf49d185630f664ef42af8ebd02863c641a8835906f20cf427f8def09ce49547408ba907961cc21bccc2325e62e321acc4551a46328c62f8bbf02be047c178807710de05342a087f1098621c4241848d1a2a40bc67a42fd8ac61ecc2a48751148219cc05a8f19050a1d3c95880c91a15054e0c5930502a60de44c88545094613fc2af82fd06b226443c28f1906a21a7c42b833111a60cf448c491b8946306a48cd1032b465e44633846908f611d462a8c412d36312a469cb9325e630a242bcbc925e631aa3c2c35913222b5c54a873b067a3c6434f8a5915060bd408f884486f3062c0a9930506f20d644c8930509fe3c6434f87850d720d440a1854510ae214c8cc93450dde3504a61914904d20bb242bd77506be0bc45ba47858f0a5eb4bba87cb86be0bc45c24785972a4bcc61546b9867a3b249194379831626442a284a309fe157c1bc82fd8e9e1edc95882fd02860d4434f8f4b27a244c41768701058e0a84008939e86f3062c1ac899102863c641a8869f06f21ae419e8f7310862d7a35cc7350a86293c48c891b152629cc17a9775023e491c42988550ef24664941928b13e51a7e0a183512cea1c4c3c2812924f50de654b8a5b2f5a5dd21acc7ad06b1054e00d818b260a054c650869f02860d443e58d2482a7006c0c581530ac61d3c26180b70f6e4c1427f855f05fa050c1a8837906621ae21d9cca318be0ecc5df46b99df61a7614080c886f3190c3db84ff130a1cb417382eb175202341608d3527a10bf624580eb28724ee20a9d30506f20cc4097801b0ac6062c34f81431e320d4417e815312622ea40468e6f0d72387a0a9c56302a6316c9798bba82a704bc2b18a6d10ae130c0a9869d091a43ec7cc86b9867a234a34ecba9011a320419e8e6e85fb348c62f811f05e20bf21bcc5430036158c0c584ff06f203ac0a18fff1e320d44abd81912b120b9c17589310a3214a414b81e7175202349038577296e033434e92450b5e1cbc2e586b90856130c556846f19e10de600d856303164c1427f837902863c641a882e705d60a1c4d88997132526c622f8c9e932f29b4261845f091a32545c684690d020bd413590ee9327157c9e885251b790de6038801b0ac6062c982869f02863c641a88ca31436285c50c8d231a2a0b9c1758bbf02be31147f88469052e079c17a8655098615c4acc8c110a8e33d41298251091a0de24b5c47b2535110e89987ec82a31cd4221970b110a1fac564815109a64d52432c2510191215ebc88e528e6f216cbba415388f601e439b811f132e264c50481528e6f4bfc8e382f113691cce03b80790c862eb22c0c347157236da281c4ff22ba12341bb926b0e021c84a418abc85fb5e442a18a17143613fc55691c706be130c2b88867177e214442988570a8e33d4037861911061de43f188d50a0612341eb88b902de34541c8850b2799062e00d818b25d6160439982fc8c6f1ec4b6242fd85fa14dc2b1800b227225ac29b800b016e44e4452877928ce26c44d988af10b611cc386814317a61cdc5ee832b0c6d0bf617e819d10ca13ec2a6870b298226561a894a490cb327462c812f067a047c1a88f5c85fb1d444d78a7b05f91606975818b0036265443284fb033a050c1a894a5245616024cac8650f0e1c4c27d84a30abe050c1a897390b0e0bac9e8936f0f7121fe27d87132f0121962b182fd00162b642399139182e2294285815f10ea3284a85828117b9078e0b3834b15a9062e00d92eb03161ccc0f1461590fe457a0f1c5632746078c68f8ca302be305a1d9c15f10dd062e9758ae114ce062c432819d155e0ecc577861519da31aa30acaef02be2b4c4ca854b066235f427d855f0e7214dc2a88b610c2a228c45286ef109e1de45408ac895df30ac168c2d116c10ece0a1855f20622b4c29b83b32b125e2c0948792955f1ee42c3962c90cb067454b8ced150a295c389858714b61ee49b782f5155e0234432418ba5d62b845338d2b0a8613ec577818b15e313ec3898d8b0b0d2bbe695854309f61ee42c3818a95c34bac00d856314ce078c68f8d25194602dc2398bfb28f92b6600580b70a6e44e4452877928ce05d4650901d193d2b56ab380e4957b128c4c3854b23022af2569c0b70a8213ec89c8c07114a04543bc887523325244285850d227a0db425f86ef0e261d5c08f8c6a9593128c28583db16d614b255dc6350bd2139a55cd2c32d2e4602556c0b7203a4922554c7132c6d2a3619e85370e765df49304a89a62a2a0628c815725691cce540931f280a01443994a8189f612ec53dd405263e1c2c2a684fb0946157c0a18bd325c61cbc96f87b12b12172c1e388ab0b5e186c9bb893d07ce0afc9f482e902ca54b2531c2f105ea2dfa52ec4fb2df9295e38984fb2aca161a529c4fb094648746db4a11ace621124b5c8af10b622943bc896b06b60bc4504c2f5136b3c645be496b867a308c98a811f25c921168d6835b09a6131498042fd993a057c19e873b02860d4478c82e717720a1c17a82fd108a25aa42ed31f0e161534251855f02ce1d0c42e877f0ef60ca48cf92e909711cceb8693148c2b2d8445291990e651606a6088c505cd062e0a18c6519524b1c2c082f10ef21bbc429835b0672) (ReplayFast.packedGroup 6 0x2364178811f0a0a211217ec2830a8605645b18c6510de2f0a177cad116c62b3a13ac18b14862c2c08f8283238e2b9a0c5c18b04ea2bc40ac873684eb062c0cc827505de1c4c52b936f011a267c17e838f15d649041d9c0771c610e3e2c384fb0e261cbc35f86d70896180c9b789fb09f61c4c29b8b61114a1de4540838f253a250c4a2849516290e3e389829f06930a4cacd83450352348217ec08d146623bc51e42ef8ac6002c5a78b5108e62204326873715f258fc68342758f564d1c2c38673169d062e0cc82750d2e062c68e8acf1a561c4c52b833f26de2f0467b813905ea38520c5c69715e2062a13acb4b12ae256c27d871311fa4dbc52e808d1249056e0a9801b02b609d40cc82fd0f720bbc4ce901b066e24a41a4838f0fe231a21c7c22f203614dc96c824b04a208ec1298fc71d823fb481c82f520e90d263f88a1685df0bf43dc85370332406c19b8349161e2d6452392d905de09fc575434985fa1ee430a8349132614dca3688a523320e3c377934513610d260cc87b920360cdc11784fb148a28dc3e6890d121214dc5b08f6105e2047c45288a70dde1de49418a5d00ea28ca17ec2fd02b21cdc1a483b30a6e1c8c4cb841512dd0ece3f88a82869310341a4897b13150d260ac896f069213ec39183b30e8910362b881590e46242c20696088ae358644b7840d89f61f343f886a300e229e448a8d3b11190bf629b861505fa2c3c5ac8a4705e24b6217ec2fd081a1c8c29b8415161a3d8464586ef111a2d0220ad6190cf613eca36847d1152235435a83b38be2262439742fd89f629143e68a3f146e14dc7b086ef111909d60ad81530332006c1d987b92c5a09d4b1582fd2c4234aa1d9c15b0e46006c0a98785033209d41d984151a4e26bc51096090d4634ec68c964901aa11a4afe44158036054c0ad827507661e140cc815912a6586433d841518c2586cbc888b92d521fd220ac543155a58641a486a300e2105427d829f111a234c4ff860f10c90ece00d815302b609d45678a7f05fb05644a742758f0a2d4c5858a4316aa150c5568b3f12aa2564178811f06be15c44298b35299a44ca0adc15300360bf40cc815b0f72161c80d856300162b6419283b282b714dc13a81590e6e13ec389815b0eb61e545fe89bd195626ec42e92d905ea2e4a3cacbfd15291d6e0ac875b17fa305c27d87130e5e17c40ad83532eca1d143ca8c8e8e8b14dca36847d0e8a22a492687a28eb7056c0ac875b12175dc4549475b89f6056429b87cd0eb60d4cbb2871309f62a2c3cacfdb130e4f6c42587a28e6f28242b146158c2a2d3a13ac53704ea258c4b08b59169e291c96c84fb0e26217492042758c2a1e540ad871309f60d4cbb2827512be2d8442e88af0e6e2ba213ac3532eca13ec389872f0be214dca36847d1152235435a867b0f46145c932836704e91e560ad871309f6243c4858a4504eb217413a46158a6e158c0058aad16990bf600d81530c2a1ee42c382fd16951ac62a197a48c2b28640ac801b0c2a347409c815b02fe0cec65346159432006c50d815305fa1c4c27d854302b20d4c30a833b0d621e8c28b926d022a5e92358c3532eca161c38986a30f2a01c49ed86b1026a5c0a30ac3532eca056c38984fb194a26dc924885d191a2e3cbc58115238d0bf617e86151939286e2b18acf159a056c2a1875b152128660a9801b16a62d2c521895716aa256c27d87130a862ab459f978b022a471c42e8ae6942f2a144948a829413305c005460b89f61c3c3058728940f01c42ad903093f713ec38796de936b04e4178872493670bd41788ada936314dc5888f6116b9267e57688ef1675249659a8ae711df01f417a8e3091a3128c92d92868f9b14dc49246b185d6157427d84a30d4634ec42596cd27a1142635887cd11a21424477499da63a04e4a348c6a932f04e49899469067630a24c5c139262651a4b0e49898e021c3c49bc353126e58224bdc72309f613cc09c8b61262651a445283390676262c4c4877910ea46643d18d3b111a25ec60f496f8e4613ec09c8b61262651a445188a50672267c4ce88830ef21e8c9a5867b1a7622343518115053e312462984bf12de3c0c1be8c3e926f5d94425440d8662103458f8ced1619103620686ef0a6e2d847b088a513f62c0a206c7230aba065c29b84fb094613cc5b088a50ef221d48cc8a81126e265c2a5927124d64744961852d022a10349308c7f2021265e58b8ced160d223639196090d4601c427d854b24ea22324c9c2d11619254e19896231e9230924a7c2f12c4a22e248cc2f109ea17fa469cc4711a64a9c45c48d3988e5b6c5d8488d8e46261c938968d2c7921c6380870f10c909d65b088af10b622948cc88750ef213cc29b871309f624dcbba8ae315ba5e4c930415b8e2613ec397829306925864172976510e209d4505851902b521c6abc88659096586242ec3530e5e183c30392cf24f20a5cb1e4857a63a1fc462f4819825e2ffa3f8c13928d11e1662c8197025e2232339c953129a253c4a88b1b16c212544528b512332281c40c461586760ee609c970287670fcc33a90391a122b2c14742fd96963474745818b96c6347a0a9c01b0316054c17e835986b2501438587b314de15249de855f1d7a050c8c58f4b06f20ee489843798e16261c30a43598f66217217ec563277a11543d985492746)) (q (ReplayFast.packedGroup 6 0x4246a99291102106a60ac8543022a05cc3bc885316c61cbc50581a9037e5dd45ca41bf868a5d940ff41a9a43a58340ac811502e61fe49418c8902722dc454b40bd835202f43b38b58817b150c0d48fb916b602f437787130c762c340df88f8817b06a47dc8b5b12be25742a284ff0ab249ec7c8811500a202f45868d4129865c3417881091aa628445748339067a0bb458f81e7053e2af45a0890715fa0884191918106fa2cdc03e8866817b49ec7c880510352257c4ae854509fe02f43978b5b141607fc35c8b1e835306a419a83430e160a6c587811f05e225844c884ff0f5a1c845ae8a11067a2c841ae8aeb238e291a1aec54505ba2b0c7c54343866a49ec14d85451a82042c084968d022a13fca618991094615643d687b31aa62d74587924115d6284419c833d10ce0bb4590807d03ce0a7c59c93fd0637460418d85ae85371c4c93d8129022a13fc2a2872f14163e4475e8961017a2d744c881ff16420cf439d8a112482077c9a6867908be19ec340828716920ba4115c4e5149906a619a87ad035208ac4b389330e6a0bc408f884506725d92115c7ad03521d444c88545094613fc2ac822b05361bbc380870f0e424d1447c885b06ba0d7c19c89b303be466cae882dd1b260bbc9c591f7044e09fc19b8f0d069a4b7417ec193010e3fe42b542efa4fe014c96e42dd9f424e2c93f804f25b90b468b895e302550a6e0d487510a8a13fc2ac927b1f223504a6181091aa6473c94883310326246ca3c8e3315b601dc51b422b8f5a06a427f8b1105e2047c11581df04ea1bbc899967684eb151493d8d4129860424174422b9622047c178896512d2150c576862910a621543bc919925064c1c3ac96b1251506a611581a92eca0ce41ae959b10a63b2449c422b832617b43898f9109fe1cbc93d81292722120c2a28a0b022a26440ff822b0d721cd40c98a3916322bdc1a1422b8a8629245918bb7178908568fb83ee83ff0a7c1a2959b23c2079c8fb8348837b04d40a7418ba3ee2af20bfd3b323ee434205ec5450f2d01d60aa81530ece006c0a9815500ea056427f8fb9017a04e40bf40bd82b20cec19f8ca31a4a348c05e8c5f167a0bc4b1240bd8a860a4cb1f959b2c1a30440e98bbf0c920bd4bba885310aa1de48cc882502e61d5408a86ef05ae1cbc0d781fe80eb2d345a7894d12a2150c7dc8b510e6a02f4584811f05e2491c57c835f10a621543bc9199250627cc3238075070902f67dc8b510e6a150c27f818b16360cf405e867914da1a040c984c3158e2d1a0c5d63f2c1a2be49bd8ae482b714bc534415582b6062c3d8815509f61534385931f280a194c97a836700a24b8c305936126864ada0aac15b0316054c00d8215037a055442b800b0a6e4bb4995833900e22364201421582aa08520dec15518b22d2c999838f1a3d05563d888cf2d8a05545fb92e30cbe130c2748d070a82591c3fa8779231e22942b38b4b24b232720c5c15b02a6006c0c581bd045609d498f968d280a0d9c0288fa122e21c2c2a684fb2986550c9894275a63e5a34a02836700a23e848b8870b0a9a13eca6187cf022a09d494882d105e2550c5084275a63e5a34a02836700a23e848b8811516222d8454688af1606216cbba8d9115b508ae0c581bd263e5a34a02836700a23e848b8970d0e16153427d94c3045605643e78115053609d4afd89b518ca28446a98a6285374c7c08a829b14ca056460a813905e223ac5b784f51a225ba467c429b94ca319213ac32928e908ae98f87cf16ae501438584fb022a2c2c4ab805106ce15347d094c32e1a45c41788a1106720cf41768b1d0e86097c19141bd845606f40c5878910ad08ae0c58215832e20620dec18b18b21e2468f838f1695062e16e870d031614dc3c481bd094613ec2a6931f280a1cbc25d8a0b022a04a4115829b05de085437e8274842b14dc10a926084eb09d45ca42ef8a6e0b445468add05ea13cc47d88e900fa04d41e38b1485a314dcbcc8b2285371c34193829305de2bd2115d31f0252045427d870d0e5e153450584bb280a2f4c9a68607053608ac0ac855284571c3427d84bb263e0454251853705ba08ac546893916c216bc45283e70ef22a049f4429b8e1a0c9c149931b053508ae29b8b6112ce229414d877906c906f60de818b0f1208ac98e931306720cec1f18ca284571e245a88ae505a208aa0dec18b0f1214dc005870d243a393c9b988af10b622943bc88a3231e0bf40ac9647263a304492c81bd19450bf65a8835d05a30ce419e83e3163509d617a94a284572d8417a922483171d444d7878903164c7c08a819704560b4413a42ef8e1a0a4c5f7884d05a6196c1c581a70c0a48fa168c159263e04545328bc302720bd43928ffd064e57ea13ac19716ae2b9c17a8ffd14220c9c19e8b1c84574c7c093812909f61c34397854d14165014251934d04561c3427d872f280a4c7c094934d02b204545328a25053604e4afd817e84571c343978607032e2f4c16e895714c222ac14d893d228e0f9c19582c927d22bec0b69135045641620c5c7891696347c0ac833f02fe494c09a92931939056e0a9801b02b6062c13a82ef05fa2674177892905060b446058b8485fb054c00d815b031609d414182d118162b6a177c1990f564d1cb164275831609d434b82ef05fa318c1c78d2a881b0454532438f867e) (q (ReplayFast.packedGroup 6 0x45ac6678395197228b427a896c8ad7050c4c884a309fe15644c3856b0ae24d9c246926b065e1c04b4683e79fd616bc1f397408ae3261c0a185431322151425184ff003615c44e085971966169c636815f10de3c645cb45a789fe15640b38ab88b2f050c251811f0ab2006c21b93d10b0209d4636458182860d1c17545718286462c1c884a3023e13fc2ac801b00f211ec25d83310a06056c2418c7127a209d650a86ef04e9056e23d811f0d02142c2698b710fd61fb4441877902b610f2285c73526aa1e2c285937f11fd12ee0a18991068e59d425d456b8286264425184ff0ab2006c4ef856b108e4d9c9358c770e02059c55e456b8036277c2a189910a8a047c27f8cb900f212ec1988c7702be285499b86ef055249eca618e391cbd154e2a18545023e006c3a787b70c864ac47a591310dde44cc3ab87ed11ee1ff40b780b7138a271c5d78b988a5f116c3a945039f3238e473944e99f5a38e474941418a8a128c27f855909d2000493f8abb0282021a274cfa71c723a32248c01b19ce124466d849589de55ca248c01b19ce006c553814323160e442a1801b13d2279c08f849519ca2ab46648491197a13d403c847b097631ec9638a150ff21bbc5ef978f1f2112ee4c381430a8a128c27f855902ce160224ac54500361d3c3db864319924ac404680b706fa1ccc7074491803627a44f38559108e31ec22fc1670a0510567d18e391cf910363dc872c880702dc5cc43ef82ce2fca1f1c0c90a963e021dcc73515890e3e29e854109850e2689683891e0902f645580bc870b38e44f6437d89ee1514a5880c51f42248a083c04d020d0de60f6916486e7112ca5c4365846641d21afc033144d0d762db837283530da40d442478e9239720eec24703b90d6e3d49382839f0b0c0e743498062391a1a1c40121b90c6e29e89ee861300cc4f5402f809a00ba17ec6910d161a5403885ae816300b405842f5acca4d4a178c1f50ec90a362dc828c85df150c48842dd8ab2260c56393d085a303548c842cd865e0b3493541698a8a13dc2ac84a32986350414f963502d204fc14542bf88723822145c28b06350aee9c289f083c74eac0f142b9857e0b0493d429b82520e0a10ad4b11fd243120ffc29f10c907868a6836083af03ac34c848b296d06a62cd85ab092105fe3d3830882b7142c45c415586d20dac2f541538832449205ec32b0cd24b1203ac70b263e15343d8874325d21dea00dc01b02a6055403a84ff0f6e0cd43a784c314d21b345f680bd02b60cfc4c2872d0dde34e45de8cf30272524c17a915282b72fb428c8517169e2b9417a890715f21cb4377934511e623e441e885b06b60ce419e8b1b22da08845848323023e0ae205ec4ff0f6e2fb453485172c62146419a815b0d9a2d446928bbf02b20bd439686ef017a317c547811f06720cec41f8ca3050e075c95d40bd89fe1edc5f68bbf05ea04e450e87110e06261475a834919ea490c651407582a6055403a80bd02fe06a437787130e1607fc0ac833f1a7207820ffcfb903521c2c38980bd02b234b44a78c68835302f49cc83350f6649ec08a8a65035107864da8c66835f1cbc50581fe835349ec7c88051022a26440ac8545094613fc2ac8d2d1456150c0b988e50fea1fe419d918f250632b40f08d41298631a4b86810905e20854987837d09ea33ea0bfc15302aa01d40bf81a9017a06bc19f83b8835f1c4c7dc870b18d6047c05e8a2f0536062c5e491c715ad06a60aa807524f604540a9939902fe02f40d48a6524f615146a081091f220144b86968d09fe530c4c88159094615640d78215057631ac657833b13690aee93d8f9100a226442a284ff0ab21ecc9de837911410a6e6358683195d085614f8345106a0c6a0d7c5451e960df43d98cfd18d613d409c88ea8353055403a817f02a602f40d4840d24f506a627f85450e5e282c93d8ebd1f2201449cc8991017a05640df81390df632ba0bfc15302aa01d40d487131f7202f43778d390a8605642a2817f042a0cec61582f10bfe22e408f933709ea1fe43bc806f191220f44298e910576204439081af25b9085669c875102b24c445478803233219f20bfc3452eca1c4c7dc80bd0dde34e42a187511322056425184ff0316085414d83f3065e0e0c168885110a6463c3bc919922662dac0ba875502fe192401a811f022e4eec4d089a318862e1462b85a705ea221a168d775170a24645d6429b85360b7442987792332567c16842ddaeea047c5c242d19172313214dc5430ea205cc89987ff10a623e43aa959f0535085638987510a8a1c040c585971f7202f43778d390a86056408a817322661ffc42988f90eaa567c31f829b0e263e841a2899105a2151427f94b1042a0cd214dd21f2db6313210ac7210e2612dc38089910a8a156421791fb0aee2af40f38eb90f95062e1a2870f0e021c4c4c88545094613fc2ac81df23360a6c6c98215271647dc113818b04fe0cdc786834d05fa084a0c5c60703164d3210ac54509fe0854177429b8e2626442a284ff05ba08563908334835301d40aa8153017a49ec08a86b10351078614f84a30e5e282c0f0829b0c3646042d783c7028a08548b8429ba5be179c09a903b26f107869a6860705260a7c0c5814503c20ba20d4c0bd02b2150c93d811502e61de44298b631f2201449cc89910a8a13fc0d48d412986) (ReplayFast.packedGroup 6 0x31e4717873b0682503c559854104ea202c1438cc705e624145d1878f06c2354c33d822b19a109d609c815911ca17e4282914e83170d1419a801b13c626442a284a309fe1564552818b24da3504a618169053e04fc085827527fa0a2a0c5c193066a006c55289e301ce151427f855903162e8c48d82f3076512ee2a284ff02b22a3c45c83390ffe23e49a286ef1a82530c22fc13f05cd110e047817b00363384221876719cd110e00d8c3b023e05640bd84951172336c3fa87f901ce463c9418ce5154e4eec067813902b2006c924941916e2332466991671979110698f8c3287cf31cc3ea8cca876354e47b941638a8e094c1288fbe82b7110434094190afe134c444890127cd023e047801b01ee056c61a8b0500360d640978c33024213fc3d98fa306521f2460e415b8036023c0ad8b2d023e03dc550819d02c604bc66a8f5b0a7a0ca463a815f10de3c645cf4163811e056c00d816316590e16b9c8ccc82c7050c2a684a30abe006c4ee89d9023e0e141798b9f09f64c7ca02870b243a1cbc30784e72982283c30393410742058c45592c2870b15340ce8ffd1eb2402c3b58fa1070a13e4932837700362a8466196052ca10e160ce801b154232dc71c92ac866b1ecc19a437f8f663e8a180c1df14a201f454c41df80f201dc5cb4183954e01dc5d2415b803603dc08f818302b50696b718c708307006c19481831626057c0d28b2b09fe1ecc95e41a58f6639220c1c329023e006c0c182f306b204bc3d984ff277a1cc439686ef034a36d454341a5828613fc2ac8d6909ce0e441e585f108aa006c0d2815f1b0a3c645ce41a5803631b463984f500f23a144cd4183823e1ecc7248c0e82b71ecc724901e82a34f545b8414d82421a320a0c38501c30df4707408f8036023c59680e1003605046618c3519be338439a87f719aa047c0a195bf199a2a8400d8cdf0a8602dc0ce816f23861fd463a833102be35f40ca4141803630d466f8ce10e6a1fdc66a80e10036067442391c318e9038600d8aa1003632dc61a811f00f206740a891c30661023e00d808f160a2cc459980e11475039e3db833481c3006c39a87f7165615142a184ff032646245978aad164e260c5638b25029a2ca2047c01b01ee038453a801b1872150c0478c2f155a30dc3db80e718660484966868d0dde1f8461640e7803630bc05b8545256230b41c2837d0305023e00d8c3b18721cd427f874f186e05040978c3302424b3437780e7243a2ddc03b808f08d2056a047c48d1f323594711808f04a6495a073c01b18721cd40a08c33024204bc0a1874f186e151c4c6898f09fe1564616807908f6077c19881672592033c0d28c310906039c7118d65010e4f8c3358ab8834b11ec39a868106fe244c3f581a48283006c4c6898f187215640a0814323160e4400d874f186e30e42a18c2d09ea01e423d8301022a12ec19881de860349ec6c986ef06da1d5c43983b082b7515c6184141908e117c60e40e1803603dc0a083e7154a050400d80f707ce336408f80e1198e02dc346816f19761fe43fd88390fc6266c377921d0fc22e8c67180770601038600d80f702820f9c248814313c62794097811f09fe151c20a848307ca056c9ac91670952038407380292dc24dc20adc48300361d3c67185470286278c4f284ff0ab232ec03c847b03be388c6b2833124b6056a20ac01b0e9e338c2a3814309fe156466884690d02110c2468f991aca10547d344438036338c668868108d232ec03c81df06624b24067970b10d63c6487b8ba287cf124439a87f70ac6124439a87f70a86047c00d83e709862ab405b8cd702de190c3fc8b9d250633fa1f3c4910e6a1fdc097811f09fe1d3c2a383e7091a260ca2b801b19ae050c2ac8ccb08d21a047cc8d650b221056198936702ce18d21f3c7350fee006c3a78cd70a8e050c4e889d5025e047c65a807908f6077c19892c9029a332c24180e71c4635940adc0870b4e19ac9f1414d8726056a0a0c01b01ee0534552814323160e442a28491023e006c0a08cc7016e05bc3fa888304ea56fc668845d27021a046018ce284eb006c66380b719760e141be8e0a8283050c00d89e31322128c27f8559130e0f9c00d874f19c6261c0a189e3132215142518491023e32ec03c847b03be0cc42d381410d0233420efc503082a15dc0a8ce331c723d6a0a0c74f0286151425184ff0ab2059c8e18abb028215dc274414d8922006c07b814302a209d40a681df2b7e2a6c2978a9c83bf12440a6873509fe077c2a1801b15362a74323875911ee1ff49639505150d05362a2801b029a300c551414d80362a8c2a2811f00361edc3218f4b1532294489882f300fa1bbc221814c84eb050c4c884a309fe156400d8987123e09d41f3d367091a49ac38083e684eb006c48f8987028626442a284a3023e13fc0ef8a9d0b4e2a1c50a86ef2982058c1a88af283bf006c0a184a3023e156421b93d10b0209d454341518286462c39a85430a8a047c27f8559003603dc2a9856b0ae22ab42cb95bf197e1a04234815118de057c7b98a1510de3ac43778b990672294a0a8c3910a16131400d811f02ce4b242c080cf03be05441798b988b2f150c556814323160e4400d8385196201e423d815b197e541419893628ae30e442a1801b198a202405b886d02de1fec3ff887b11f21d5c3778f9106da)))) (q (q (ReplayFast.packedGroup 6 0x12b46b0465fa366002232dc5db0bbe424a329c5df0d1254fa31ac1b7221118a62e2803f03da016c1d397192a41036e02c80f301b518561d682f0841f0f34107460f84aa0322305c1f321d5083e360820e8c0b1aec17b46038082555222cc459156d17fe500881a8bf31aa4a9845ed8ba6093cab445eb83de169e2c4880d036d083e2f1820f2691168e2e8940c818f08bc06345978082576a2c0c97d04e23c4a2b8c22f050915ae1188efa8aaf14fcb69433d867a155c7eb8ce48a5f154c673433b8a5e332419d8c92867b2cbc5ad833d163d155e19f834118ed154e1a0833f18f114be19f834118dd143e2d996568a173e4420c85ec899f16642d286708993001c81a4495803615042a18cc6887b006c66c84c30b462caa205c3dd0d02116c0c5415180f213d45ef928302a10fde16e82e882bb127c18d815d0a1d0d66090849f02be150c9d288ed11ee213c3fe87e702ee0fdc18d4323893e150c3fa87f90ffe213c41c88f907b60c6c9f087588577006c5978ff1164d062e2aa87e9110a23fc267843c82f3006c5898c77150e31e4638815902b5054e2a19776811f05e41ac821501f6023c1178153025e3e841898efb016a02ec0c58a7f14f22db420c940482a73e8c090801b186a054c6194179811e03ec1ac81790429062e11791250efa08dc0c54179823e3e8c0978fa1045e0c4c1918efb0a9a37ac117817916da13dc15d906f046e08c489290bd0daa597c8bc840b081e1246ab8819286b30d6410a801b0f6630d2221c12b2e1a579220ac00720290e0e90e8cb686b3047c10a80fb011e1ecc191432f9dc2415c11890a4843b405410e8fb685173b8482b823721c9054e11782bb20de2db46c981531df643140644153816a02ec11b815314f108561ac828b01f6023c00d8c35045e006c53a832f016a3e8c77d8121019230cc2a3821486b3023c07d828b023e3e8c1ac812f1bd637b4117801b19be33842a18735070633743248ac5224a23dcaf786750ffa41bc2a589870ce20d343188157217a08c40bb43838036047c7d18383025e13ec5f64383ad322e7a1accfa1025e08bc5b682bb08aa41bc1898efb046e08c4acc9125217a0acc36a95f7081e18c42649128865f08bc09782bb20de2db422a84f71f42006c1898efb016a0cd411b8aa7154a457494c94e3224a150c71c8a9915462a7420c97330d020e4c284428b81f6023c00d828b186a023c07d828b023e0c8e117801b1542067405a8f5b2d023aca145c01b051630ec61c873514ea0c8c619812124061edc61b43238516006c53a8c3b18721cd42ac822f094615143db8443186e261c32492030caa04540ab832f069a30b423d959c85170a2c097811f0646064c7ad4323823e0a2c0978f5b0036047c145812f0922050c3db838309fe35842bb83231f3202d40b787ff11f20d64671841508f64d6465d428b8f6e125411782bb023e110c0c985ed05163e84189822f1f6e3acc11b9535202a18c49e18b66892b1edc1d9c22f0a0d0e0e117845f07650d6600d8735092a2b1466b432380362a9424a8562851713dc6c984191ee23e741c1823704663a948c18f7c81f7023c117801b06460d6461d8c35065a1ecc145812f1866048407d81931ed503ee117801b259203ec53a91d7016a30b475480791b1e389a145c179032608bc196874309ee1c5415d874b094615242ac801b131a263c1a3814302ce0a2c53a8f810616530c05a8ecd1db21dd433240fb803630dc96480cf01d629d407d8c3086b3023c11783368647047c047822f00360cb419b835925d62cb40cb81590646335409784ef140a4a347b583390ff21dbc9418f65261e001c179830b2cc50c8e047822f065a0cdc3a184fb263e1c2c2a694c12986042408583450646097c1764359845e0cb419b811f23562f848d58193045e1ecc2a487432b164ef42ac801b02ce0d640978d691eee14b40d88625122e2942282c06f11ee1f9407f421589ee0852262d069054a4332221c22f0036110c2624503821a5362274d77f05dd131606483350cea12ee77a845f88be19243258cc688bf338c3268cc4888708bc3a787b701920cd477d43b38cea3e721b0cc2f06de30b219ac01b016a02ec54d422ba0d63bdc11890b883175224837408f811e05a600d80f681cf530c22f94c0811f023c0bd801b0886039c0cb8c35023e05a466f822b19aa04bc502818b1eb508ae047844301ce006c61a816919be047c0bd81970a9a13eca02870b2986530409f8d53173e473c179947904ea062e19495fa82d3056400d87510a86125445c8cd50ffe23e49a286ef14ba2e7c4378aa081cf05ec00d818b01ce1d9c61c40e78036062c4c6898f027205642ab85430e6a039c619849f09de048430e8173183a1fd43fc87ff109e4a0c41c88f907b6053c18d875906da0fd431f8c2f0a8e10cc21580c1017e12349c5830081cf1cd42a1801b031626344c7815902f6039c1d88c37183a0d14115811502e61ffc47c93450eb21bbc3238169185d08ae0c5801b027205ec0738c3724f61bbc9a288ed231e05640bd801b032629d42f69419249230c42418c2e831705ec0c5822b0ece04e40ac801b19b24a343fc928325c20bcc13f8ba2845704e40ac8543092a22e43fc87ff250623e49a286ef0ac6047c00d8b7110de32d490e8b9c8317047c0bd801b01ce0cd425d8ce30316) (q (ReplayFast.packedGroup 6 0x134c09b857703f25564905880d102e4f9c0398e25118e193a02ac1430ac21eb40478275003602b42bb86f70e76057c0a1958909fe3fcc2ac872f00aa128c3c882b91ee61ae4166829b25be049caaf82e9108601ac01483a10672061c0c483ed017e585c054405589fe1cbc2f8873b0a8e155444681431fe6015408a8149019a11ec234869a819b071c06682d680ab050cac4822f112a1fe45ef9283028e32d41a887932abe5b8402a40ad8a8e050c2b0808f09fe46f44c18ac708aa0bfc39785f1015a2aa40a542ff8dde0b0450a83f7029234ba0a5c0ad0242052c0a48cb51996505c17f40ad912a1fd43fc941717be4a0c0a38cb280e7164ca3880ad0f7601cc0004593893e057c2aa85430fea1fec3ff88d511f21ad435b938f0c4219fc32086f10b251bde16091a882a332f444a847b02a21fe225ec8e9003612f447984bd0326006c3db87ad0f6613fc6718b3126ae14be0ac8ce70a5e31e40c0953919a21fd4563882c897b006c0bcc7b702f228ec3d68aa707624d5c54343b187623e242b141798a86064c00d87b702f22cbc55687ad09fe2c9c599854713062b1c39a91bd164a2ca422a8681139e03dc13f8adf07cf17d425e90f682f3064c00d87b702b204e40bc832501ee0bbc3fa918f28321eb427f833d11422b1c667433d85de1ffc47c88f5077233245638cd282f3064c00d87b70f5a056c63b833d111233920adc4ff0ea223d437b8983158e056c0bc8c7a82b705640ad813911fa0f9c3c883b1022a32f421f8cd287cf0f9c66d48fd89de0484757889491f7056458948f38f662a92477cadf2a922e1a2a9cce70aa62cc2475cb2b068231ca13ac27511d31584472c7ad01f509de13b94a8905b5244663453fa94a45f213ac53f00361ecc3d68ce713ca2a9413a8b311e420c9463c882d11731a7c66c482d82be14f40908d85266e1bbc03b80791746487465d4275905a0c9463c85531f1209d45548cd8905b278c4f284ff01ee0ccc05a882d19b215143c88713025206ba42dc53d0a7107860f0940e8a7f14fc00d885b0326260c3a88e310602221613f960d0665056e03c8cbd02b632ca42dc85b0a7e22142a391bd00361eb422a84ff158e260c0a188b9154e2a6454e941710d643dc78c8a509173260c7188f1903bd22163a88f210aee1eb442d853f00360c94b008543117231ec553815f110a32f41668cdb02424b3499b86ef243a060a45cc4ff1fe60c942a3855511722a1c46cc88d11a71a7c2b148b98aaa13fc7f983250a8e221445c8c6d111a1a7c65a488d82be150c090888c9173050cac484ff1fe60d443c9955f018201560e1837b00a9223644a853904b60c8a442c47b00f2399a42dc7b7003614fc45c8b2f1546006c3db87ad19ca1cd42aa81590a86223444280f710b6335a45cc01b0f6e1eb467287350aaa14fc3a88aa31e4222362a18547064a31dc0af888519ae04840b993370ff21ffc19180791072096c65c848d02b92216bc582cd022a284c65c45398a724b5229fc8851172006c3db87ad0a7d1bde664833b18de1bdc1d884c28a7f05ec0c9853f1536223413f8e3100ee2e6229fc53f111a2ab41928aa7150e0ec444348b9910a228600d87b70f5a3314672873502b205ecb2c80f7064a31dc19e888987621bdc66b4885910a1eb400d87b7111a0c9444482bb96260aec51d488d8ea203dc33a80c90c920cd477348898a8613fc8f98ff31e321a7c4438a9b18de2e64261815f1e35221eb008543155a2a9c54385630aaa0d62442c01b0f6e2cbc55189e10a8647cc63b815f1e321a7c5d08f1b19ad2206323855690e71fe43ff883911f245d40ae486f84fe0cca29cc7f90ffe20e40ae44578a72115a433c53f0985217629d84b290b702d441648579c0639ac72c4855800e38ea187c059061d18562d98614904b04e427993b48c1f108430747018e022092010c6690041214e22c8acc90a33cac1188f2490332064702435d80660d72422c45d08e6333241fc01b14a120f615890e0906b17a41eb4825a21e39cc1d591049033396c1188e44902301941e7480b80362762404c36906d624ea00bc01723f91fde13d90bf1a890086010914701911fc68338ef3046242d23f4d061215e08c477647e5aa6a3aca3f0c2371df51f263e48e328187003400b80c28487027412188b48fab42cca798ef08f9f1cf4a5047cd849a22d23e5c3a309391f2675980ef1e2d1e9e00d8aa28f2f0dc4a91885e805b016c016479584da3d0a3c2ce331d6603d4808476589f614048db475b80362e823abc01b19b906360ce818c8eab066420a475383323fe23a5ce5b1cee08d470247459c223742399d0a521ca08cc82b47258e4a35ac84247258e4a07b491390568e4b39140f58e648e2b41ac11990b88e031c0488383ad1ce11c061d283a71ce91afe35f91188dfb391473b82331cb51bee37d9051054e3dc237dc2a505623e0a34ac69522211b3636690671c8a07f482b46cd8d9a07dc0fc8e748d9b438c0fd8e648d833cf474c82371e491a4634890948d7f419c11990b48d773c941198f2a8d73128c82946b1a222419411b8ef08d2b42cc11990648d23410411990808d1b186424d468ba7560642341d71706e919f68b882e880ff012c029843280cf03b403391de805b00b403f4679a132423c2568f7880cf019c07646738312066a332cde91bb6) (ReplayFast.packedGroup 6 0x1c0c9ed433d82be3db217fc15926963db4b23811519b25e2c66342e38036337a16ed41902fa50d466641d39812132a0b5c54302d505e6003903882d744ec4528779233227f200bcfb9002d04ee2f88b8080e71ce40af884e802f005c75e81d2802f006c0bc8017092a01cc6648ce702760cc461d816b05ba006c65e816b1666056461d811f027213d4a318079154d0b7600d8b331d22151474d8cda82d7006c61d801b023e0b8c66d8b6d154e0b7405b87fb0fc621ec0b58cbd00f22f6ca5e416b88aa124c2438ce502d6334a171c11f0ada22643ff82dd8036225c553413b803601cc00b813b19b60b7400d8b3309fe485a16ec01b00e604ec1718cda82771c4c09d82dc85c713fc00b81ba80e7158403980fa85bb1c4c27f8179002e15149bb8a0b0e5504ee00b8b6d1f220f0c3954073827613fc00b872d0dde05e424a8073003613bc75f812109662cc2039c0170b0e060c00d8cd909fe1cb43778179092a18ec21e83ff00e506ee39686ef259a06ea15ec4ed08ad0aee6fb8dff0802354215cc36f024245cc18d429b8036334213ac01b19c5082600d8b3082f3005c2a384ff0afa15e40c9844902f2074e2b080fa80d701ac39641bb803647cc3968c790dde52b20bcc01709fe151c2be8193027713fc00b81430dee1cb209ac1590272096a056d3ff11e10196032918680c314ec433405589ee49fc043802b80c201948c540178036005c01587b70f66338a015c7b7002e15843d6808f005627846728055015a00ac277812123e6127c00b8cc50e6a15542a18c7702be225455187f50ffe02dc42788f911920fd4b694055802e27840158055015b1a7c66b4055802e00ac55191f30242127c2a387350aaa150c3a8801700aa01bc1998c7702be223447e88950646123424184d30fea1fec0558cb9199e482c42787e32f4610ec3c5402b8ac21eb40bc808e802f006c2b088e50056005c3d680ad0f6604d48f98c78826f13bc0908eaf02dd04d63d98ce709fe01542ac813519b2151415c871302860ba43978209123504d639d815f00de300412d87f5026a134c905878d0f160ce43408cd1271224c404640ad8f662cc2015c56111ca00ac19280f7002e1eb48f98a3b16661cd4901811502421e44595402b8f5a150c00b86a700aa01bcb0084ff015a0aec7f981431e321a7c1a89589011a221c49882eb05ce1e4c54d8cc918de27144e384c3197e074c160802b02be127c96688fd0de61a04234818b0e5e300437884d109a604dc09d83e107be17c43fc85e1113502b63a884ff066601540dd808d1306064c7f981432b1202b20ddc75110dd056e2778121029d02b60a1854706a21e4c78c82e705d60104046829703ce12347c6401780361ecc0dd815b0f5a0c9407b805509fe005c056425b89de30040908eae815b05640bd8193154a2a9c32480ad13065834046401781ee05ec35380b50326005c33a845f2df1005e0bd819301ee02d44c18ac7002e54447308e9501aa0cf4668415b8662056c3d68163154a0ec4553415b82f6064c3d6825b02f61a9c0ad8ce684b705ec353878709fe056c29741bb8ac21eb40474189816a1f7a0c1c01b1655058e00d8a8682a3006c51d414b80362c920a3c01b15310336ad682e4815b1254b6988f70ffa05cc08a81210f2210f2039c15911da23dc8c787fd292605cc08a81210f2223ac66d4055897a09d400d87b70ac21eb43d9808f00aa2a8c5528921154e155439a80731536191c44088f70ffa02b41928a8706b2234a056c0f7019219d419a8e0d029205ba039c01b00aa15843d6808f097a1ecc3db8aa71e420c945438547154a1cd42aa892104ea01cc2bb88d880e7050c2a38aa70ac2023c5528aa309fe46f44c18ac705fe115454c8a9d0e5e505c27a83930be221ac3fa965a80d71bbc96640558ac21eb4047805523e612f202ac5610f5a023c27f87b3097a006c3db83331fe601546718c7719ca572c2a1815f0aaa01ac66294910fea1fe43ff883911f25b4c34f8cd7093e575418d406b80361edc3d68ce50aaa057c3d98ce3028609d4ac484ff1fe6158404785590a8e01cc2bb888d19ae128c3c882b91ee61ae4166829b024e557c174884300d600a419c82e3017e585c8bb40738a8e338c2b0808f09fe46f44c18ac705fe115465c8ccf0e5e13d403c83930be234bc1da82dd07ee21b417582bd06721e7202ac4bd0f660ccc2b087ad011e13fc00d805518f2150c5568c6f00e615dc05686ef0e264b3463940ad92d631b490e8b8700ee0004234816318e101ce0a1898300e631b202ac4bd0f660ccc2b087ad011e006c02a8ce70a8658045568cc90a8e02b42bb80cd19b61e443898f91059a04541b68150819b057c6c280cd0dde133447e818300f2487465e40ad99ce150c5568cc9028613fc4c180731979015625e87b3066613fc7f985610f5a023c00d8055015a331c23a80b70d3e3c6466c8ba3024201dc43440ad8e7615540af84ff1fe615843d6808f0f66006c2a380ad0aee22e4066c49f0a7a048429c817304b61fd43fc884f10720f6ca15831a815b050c4c18cbb00e701e469782dd06a20baa02ac15f097a1ecc199822f028609d4ac484ff1fe615843d6808f0546006c2a18aad00aa27144e3869f1e320d443c984c317320b9caaf802b038604846c280770582225437988fd1c32386c39787f50376))) (q (ReplayFast.packedGroup 6 0x9de9398277116501ce2a18072870b116c5e54383802e56721b6c80929750c3e079830e81f701f407d433d8b6617e219dc07d25890cde03e923a866701f489542d980fa0b6216ac07d05a90b6e03e82da85a701f4169433180fa0cda196c07d06590cae03e8330864f109c2d141a98b5a06a2192c07d12550c8e03e8be685ff01f48a542e380fa475216ec07d2aad0b36bb28828857356243c9429f8546185a142c07d1c7906ee03e893c831307d48f640dfa18621f206bc0eb00e2037a05dc74d283901f603e80bb266602ec03e832701ae005c00d8c7502be0cac07b8ce10aaa1cec0c48aa1033a02d40dd8cc3019215045258d3f0fea213c0ca83db2b0633320ddc1890176123c0c4807d064e035c00b801b18ea338439d85550176057c2a78663059a216c66a418981760a7c00b80d700fa006c65b8aa100f20cac07b832718ea3a7c66140bb80fa1e2400b807d01ae1d5c00d832718ea0cac07b8ce10312330c52587f50ff6463c46a940f165a02ec65b850100fa005c06b8757065603dc3259315028614949ac948f199902ee03e832b003603dc19380d7002e31d452587fb10f6192c05d815f057211b466a84070e320db40dd92968313006c03e80d7002e0c9c63a832b03120b3466a94ad0dde487414241898036035c00b8aa1003601f400b80d7196e1d5c1938c75065603dc05a807903125c1429e88692642335206bc01b01ad06ee0a1937481af01f419580f7064e14dc0dd80d7162605640b180b502ea1fd43bc918f114a37e46368159227257349dd8c6f2cce31c214fcbf700f9035e03e832b01ee2d848b7815f0a6e035a0ddc29f037601f41938637170e1ec43868bf70b0e48643958c6f18e631b42f8846b10250a7e0dd807d065603dc3d88b61114a161c3bc828f94960e820ddc07d0656141a06bca4b02e6045498f83a080fb005c06b82e3003601f40dd80d719cd06ee00d80d70a6e0c8c598933118f20c941478f7505fd035e00d80d7002e01f40dd8ce0826f006c4ee40d7803606ec06b86a7002e04dc19e829f15e2335214fc01702be006c4eb89db0a861cd42aa849f1f124b343788c01165a1fd43fc87ff241601cc41c88f906365b4c31083f517d21c7c3c58685070904de00d87350376035c00b822f13b20ccc55080b523e60ed40ac813909d20bbcb2c81370dde1fd46618cd5053e463c4c3868f05b904de00d8017259a04dc377807700f20e0c5cf42c180362cca0dec01b18f506ee00d81bb064a03dc191853516c222943bc8c09037a0b041778a9a837b28ec59380b502de045409081bc83770c8c0dd80d700fa2c4c543813909e64ed40ac9313019e035460b833b17e231c2191d1f310b2035a0ddd38d0502035e00b80d705c601f400b80d70376006c670418980f211ec0c441bb81ae005c3ab80d7064606ec1da801700fa1ee419e801700360ee40ac88f70ffa30042c38cd4876b005c1b7c01b165906ee06b8323002e006c596940f0376200a19ec017003603dc1928c748647005c06b801b06464bac63a4323802e035c3ab807d0f720be4199815f002e006c4ee89d90e6a15540a185870f263354600835919864c540608519064506ee0af801b002e1de48cc88951802220408a8cd52f16330a06bc07d01ae0b5c0dd80d704124c74104933116c231e445283250ef20bfc14742d78036339a0ddc1bb01ae005c00d92eb18f106ee06b801700fa1ee400d8b61114a1de419e858719b1035e0dd80d705ae0c9400d8c7685af0b5c00b807d0f720ccc14984f30e6a09e437792f9252106ee00b807d05ae035c3dc8587003606ec5b083b5114a0c948cc83b901ed06ee00d858723e631cc5b081bb01fa229c28086ef17be4a0c636872b08ee17c41db8079150d035e16b80d706dd10eeac48a0710fd0ffe00d8ce485af006c1b7807d05ad0dbe03e80170f72161c1ef42c182b252bc452877918020b049a542d78a6a339463d832501ee19245b088a50ef246646048759199214349838c01058304540ded78b0015055eb91963280fb006c03e40cd8dde56f203ec01702ae3a2c63a8697002e055c1f08b2d02c204e44428b9f19be150c03e8cd5026a01dc550407d802e27740668b9f094613ec1d881bd196e13d403e9463022a5e2c25f926d0a2e0b5a13cc535103d085e28081bd0e5d03361a997650e220b04066836e837b0d4cbb2843a82af22140de81570f564d1c90c85870b022e1c5898c7307fe31b20abc1bd110a055c10b8e8b0769085e5b088a50a6e13ec389877915020ec47e48b1302b24d2c08a84bf0b9631e45b5836e82af0d540a18f5523e65004bb28b87135231dc1608b610a6e2294453877917be4a0c2248c73180203f40ab83f7032231b413c82168893005c21ec4fb151106f634b888507c206f45d18209087a336409a8077154910f6104871309f60ec45b088a50ef24d2c08a84bf24da172c28b836e88771834418836e85af172c2ae91b90c36476c16b92df05be1e8a0dec88507c206f41ef43ff80fa04d20dec3532eca13cc29a8017032e157438984fb0762159c4539283037a18341b785172d1e20c20dec4fb0e2613cc00b88d106025afc71b849d2f1604540de955e87ef01f423b85f5076d0f8600b8a6687bf13cc5b088a50ef20cf41d0879919ad0ed6639943f16250ec6389933487430cf4005436f926e) (q (ReplayFast.packedGroup 6 0x5493c459b802a46022c9c015228d15f600a85ae80530054014456b8b3a16a2095c12b025e01447e84221844205a22b4c2a3011d13d6132825c87bf5a1c65b8ccd08c23372147c28f07be0ac496043dfa0120adc7da42ab89ea0aac1ef44f59eae3d641528f50851f0a3c7b444bd8b9e5ad2259d6bf2e0a2a82252c7b920a911ae22c8da31bae0ab46e3445988b2367c6d54459854a0acc6e6444b84a60cc2206c40d1dd60ab476d440d854a0acc76f4401880242b415290a288030acc156909e873309341008bf486d712cc33781f108d50da62b5906e86cf0d9c1b490c1055e43d21b4c367056a0a9c86b43679f523e141548f8e85fb0cfc17e836708ba119c687436790a60cfe55f833f08ca11a455a433f957e2ac423e8d0085fb345c22c84731a0509fe00b8b688267001c8154013803626340998561034e009400981ad09e604ac08f80f70a6e24fc0cb8f571ea20a9450641a99f8e3fec156903c82ab1dbc82a413784fe05a2099c1a7035a202c00b813309ea5a34afc413389ea202c00b968d034e06b437d40f9909a05a2064c01b186d028e00a81ab014501c600d8c34804f0fcc05c864d0cea032477a402388421f9200ec0eb0325005601181370266005400e80270896021c03883670e9e122c3db8b6d0036270c4e491e50979008e01381550046248419f81a9121d008e01381a9004e112c07c89c308f201e42b08015003a021c038819b1c6e121401140f982aa158400a801d004e112c043833f01f206a40cd95f5128d03e6279839902aa58cc19f88af0492009c22581a900e20dac1b486c5019e158400a801d010e0d9c0cd894700f211e42be929d01f238d44a486d1080238ea0aac39902aa009c225807106d60da44fb892f08f247ac457824905fa1b1406793d885fb05544978027089627dc2b08015003a021c25295f482ab0e6429a80270b5616b42cd87ab13020bf422a81550f42033c19c93731146463cb65801b08190e660138071073215a4497932b125915a61cc8561004e15a400a801d0896021c03883670b26501499587b11bfa235c4fb4593802a0074013844b010e16ac2d6859b146227d43d582fd2bea055433987a08ad301c41b3836917d65094518439980360e622b2c8cf02d112960d4819a889701c41b38a3487330e64013840d835225021ccc4f3004e0d9c19f892113ca50144b989d513920ee4ad5433f89e60cfc3e08d5d12061e3c33d844b02aa11540678bcd0ad1009e0998027022a0d9c00d8121023e2754811898e8267006c4904027803a00540998085003627844bb8077004d04ce038855b002a12941b4801d081a01bc04385010c320e6422a8487026e04cc2798565114e4a0c910814e881b006c4f08979004f009c09b813301ee10344a0402780e20d9c00a80271322584409689c31c4211ec8f284831c451606386884c8afb01c42428699089515e62948519091a10b212ec25d29ba05a22b6c345066d159e39e87a5104d14e614982d3068a06fcaef87d68a5f0d143e191cc869f06740c741e3844e078a13bc34f04ed143600d8cc28a0f006c4ef44f580362632276c01b12e908960d5822489d3006c56f44d38aee3012147c28f1eb113461568fb4899b152cb2f44cba24a1f84837431b8c021de40b89585063512be0ac84af2925131e0088027021a19f225fd7651e9d12f603c8a708967422c72b81f720890e661b48367079d02060408398892b0b6c08682d288db11b4272839d119911b644584530a521a2a071c0e301d24b2a143c287271d11ae0f58e4c87830f042f24457861a526a224d6f10cd1110607b808e887b158404741f5a13a07d4897443b8086110a206c4f302724a14a57415382b214dc39a96bd02a609e447688f7098e463c93196d902f90fde09c89d287bf3ecc1538fb481cf13ec07343bb9ede2d8200cc0191d0d0ee64539283114a1de4451918f02b2048409c93bb2c9e05c214cc07d05310d56022804305b50b36386816e851f0acc7a84125824a17ca10bc4a30e1650141e3872e82df06b40d382d282af486c7fd40f78ac206748e180f7023e006c5b08ced114e2a1c9418cff1e322e1a07bc0f702ae1c8c1aa90cf0ac206748e1815701ee4e8c1474157803603dc61d801b01ee29d42b0819d2386006c60e815f16c222943bc853702de006c60e8b61114a46643bc84f30a6e30e431d815713f2085c1d0428f803630dc60e8b61114a46643bc8c39271e22549d283df042f1bbc08a9271185d05be0b9801b022a048422040f79ece05bc07b870d17a601f42b082172e7201c210bc14306a24c5416686e482df05bc14080f682df2d84453928317be157c2b0801b02863c641a8931505d614640b281e508760a3c0b78c7713522e1c63980fd0dde0fdc10b8c6c851f2d84453928317be158400d8ce313ca2e8c66c80fd0dde0fdc65d8217842e1404206416f96c222948cc84f300364e3c0ab83df0dde045427d83b10d7212fc16d978b077503de07b89cd0a0d03de7b38507003603dc03e8561051e31ec2248b61114a46643bc801b01ee14dc2b08c790c761bbc0b7843d18e505be090816f016a058a147cb61114a1de429b8561051e4c5438983b888931ec43869315080f146494443b989f62a0214bc29705cd0ede89c94e7076d0a1e3778286876f11cca724287850e0b521dac11505b5) (ReplayFast.packedGroup 6 0x112c64c82330196428c3b8809d0622077413283a90fbe14b420890d921a6398c1af90d481971dec978854d0195055615282b3100e103411b815521ad216642c82b3054a373a42ccdad05523682206c40d10b1112e403815582aa112c40340ad9bb20ab46d2408780ba366a032c065015a021a032c05f00c9219e0ac853714fa01c20abc1572015216e6bc8d75054e356a42ccec305523b2a429c419093911ae6dc846a89a340242688fee8017006c0058cd4909b40b480182b31f79107620e91e89087210c55084750ead210e2398471154520c600b882980362e7a40fc81f199a11a4550481f88fa119454e43df802e006c1ef42ab84a2001c121825100e2001c1558813861604ea404d0a921e208d477247bfadae0ba23cfc32d050105d68cf85d10891054e3cf813a80e3054c00b807d00e1054e409807d003605d461c8535106230ec53a815302b21bbc60b8829185e30cc9359271185a04543df8df882eb01f400d8a75103e0ca407b8537016a20240ac8829182e05d46198c2f0ef25ba44528df9185920c6409881f00fa006c53a96192bc219ec2228c30905303dca1f8808903f006c03e8813103e20a49988c3a90531e24195482780fa3f4c37b872a903f01f43f7481381ee202603e801b1609200e01881b28fdf006c60e4775803631d231dc22d02ce18ea372c5d30fad19462de86508c6f059c3ba8347868e0c7a283c7050855101e2db83a50bb65ab21ffc5b7075606221c5c1391cfd0db689f86f52931048e3c380e7804e039c10a801b004e30dc0738ce301ee2cbc0ac83ba81cf006c09180f701ce532459740e78036009c07b8b2f287a153438580e6847f009c04740e58286151425183510a7e039406b86370a56101c37281e50aee0db40d7862b28161a920d7c27d014a08fa013c01b07fe141c1c58b2f035e1fbc3ab827f004d1fbe998832318ed06be1ff801b19c60e2c597807d050e31dc0d787b91be506be00d85070ac213fc01385450e2649ec7c88051035d0e2e00d80f70eae185c01343238e1a0b4e14982d505a6013c00a427f8f6609fa0b4c38b02d108be11783228fc308bc47047df845e39823ebc22f23f115ae117856a8b0316040b44225844a05a2334c66902d11f3ea4b81688c9f193c0b447c5845e1fba2cfc22f0b3d030e11780c28f831f3c0b44625845e1892267c22f099d0c4e11783128c0b08bc30243e3845e0f8a05ec0bd02d118863108168869b08bc1a646618cc205a23dec22f2461032e11780ca8b2b08bc2ca47bb845e46323dac22f13e11eb6117923c8f3b08bc45a4793845e4a3a3c7c22f24ed029611780a48f1b08bc934478b845e1ed23acc22f1f611d361178fe08e8308bc7c9473d845e238a391c22f2f6d0b2e11782ca800b08bc00242f7845e0bda04fc22f013d1c7e11795688e3b08bc6c74717845e552a388c22f0f790ea611783a88e0b08bc9c24285845e0a1237bc22f0e2d1bce11794de8c2308bc3084639845e18e2378c22f290d1b1611789348d6f08bcae246b5845e57ba34fc22f29191a6e11795ea8d1708bcab14677845e556a33ac22f267119c6117904e8cdb08bca6d466b845e522232ec22f2349029e11780a68aaf08bc8ce44f78cba05a212cc25902d1093e12781688387070c0b441d1845e0742129c25302d1092e125816884af095c0b44329865205a2126c24d02d10946128816884ab09540b440c1818205a211cc23902d108fe11f8168847b08f40b44223844605a211dc23b02d102fe05f8168839708bc0e541cd845e07320e4c22f03910a061408168897308bc33a4449845e19da116c22f045910fe3358168838b07140b44331845e19c2196c22f066104ee117832c804f1d5c013868f0f4e048c09d8214850f1874a9c8ab3022a23b4143413b87fe09d439a853d0a8e1554090813b087e31dc0af8873112910fe2a38275027646f48f981928277048422a8483091a333c65c843f165e112403c8121142a225447e86ef0ff213fc09d872e87eb483c0b4437f8cda05a2091c75700c33af404740278eae009c13a8ebd0d1e005c064812f02460dfa013c68f00c2009c00d87510f4e0ffc10a8b2f198a02dc09084ef07ea11268f98c7687eb1cd424f855502be51c446487f50ffe213c47c83f50aad009e3a887570f4e0ffc00b801b198a085405b80271a1a1a2a1c5c73f0ec61122013c02702d109fe5b6854509ee005c98f870b280a1c1413f877d00a21d0420c838b089212e234bc1e70b511a3e00d8cd6837f0b4c16a87d7009e06fa345d63f18ed0c8e18983231f0e152c89a4685948205a233fd63f02d119f61a295ce8ce7423473790f921fa1ddc87f466f9c1e3c047698a031e0d10062009047209a0aa4824465fa32a197a29cc5f905d5005600a85388a5f005429741e3802a078a112c015044919a600a8f8c897f005425f4449802a1122071c01501c511b600a846c8c9f0054baf464d802a5bca320c0150f2514fe00a853e80430054010463b802a1a2a0dfc015037d06be00a81ae817b005405e4637802a5ec2310c0151fd5185e00a869e8573005415c4609802a1c72300c015226d039600a80e487df00541f7417f802a05fa17ac01505e906ee00a81ba8bf300548b845e5802a4fa22f0c015298d16be00a91f68b5b005430445ab802a22aa2d4c0152489168e00a87c48b3b))))) (q (q (q (ReplayFast.packedGroup 6 0x1becafc41638036278a07dc05f0051037e06f80fb002e06748e1886702a103ee0b180df002e006c11d93311475037e3c380fa811700f437380df03ba022c70b874481bf022c25184a92cba022c126804b01be460c44a408b81be022c251803d236e14842898433098607140f2824f04ae1a3c21582590aee575c32387b31155096625185210a2610cc15d84c284af013c736424f894600f48db808b01be079429085130866130c24e81c483cb128c29085130866130c0e286dd057507161fe8d491a9a0fec6a540df89be093c06f81c50bda1d1206fc7af0d6a0804aa9408b81be022c0e2c07d049e135437b83250e5d037e0f282570116071412782590aae037a12cc257038a128c01e91b71116022c2e9839909be0bac292826d0821095e04581c5049e128c01e91b70a42144c12b842d0cca37ac36987690971095e6bf808b049e135436a819d0ae215dc2f041e59afe095c13281e484af022c29284dd09be07941318d3304c206445f18631049e1b3c37b878d1372065a0f2c1c50116093c251803d236e149429184d5064219947a982c50ed21bdc39841c58116093c3d7820109be554c35a408b894612a404581e50116128c01e91b7038a095c162866484af022c6dc81c5094600f48db81a70a4a137c33285d70a5d071612b808b094600f48db84a70952137c03e824b038a0ccc2c5827b05d608d41008d491a7a1bcc2568d4e84af022c251803d236e12a426f82571b3a0b144628de30f7e08047e94257894612a40f2c04f058604c2045c08b1baa372c0f2807104960a9c154866b1bf507966f1808b83ca1f6c100825f04f6095c04582012be200f46f58d550bce1b6481f408b84be09ec10082570e8a00f4045425780e2092c3a08fd3046a123a0f2c24d133213540f2866b0e5d0796126804b094600f48db81e51b3a1c8c06f41e581be071600b819d0555037e251803d236e137c33285d707320ba2031c07d0e0a092a01ec03d00a6128c25384a900c6005c03e80710e0a037c19482a10262067442d40df807a128c031807d0e0a095c1298d5f0bb2129c26a8a9e80c7128c01e887d09aa018c06f83c30e423f2c0e240df89ba13540f283d7007a176438f803d01be079601e84a310fa12341e740df894621f429084dd0a26135406f824d086107160ce8d98815307943274063807a018c25184dd09aa037c6f14063807a018c90e865c80c718fc01e84d5049a357c397403d85da0a140e2803d0586069c11c824f00c6138c3ed406384b2137426a83d5007a0a142928239049a013c0d385210952018c014826901510a1626a82ed007a0b3c161872f0b9a0a1212cc2ed007a0b0c3ed403d85da00f426a84dd07a201f46bf819d0aee37aa01ec5ed007a175c38f82ed007a175c03e83a31bb6378c1268efd1a8a09ec1a180950b6900f601e82592f7a093201ec2ed00fa37a433084a305da01f426a84dd11420f441ea86db04b2130c15183a3007a02dc2b1403d9a7a352444d95d30ea200f244dc89b1a9922ae00d8cd8914317b4450489b8946226c33284c291430bb412c807d094619842618de3113736bc6a2466185da01f4332458b860a36e2247cd3d1a9e0abc6a142ed89ba135421583d50dee092c6bf85250a46064c330936b094e12a415084df04d209b4176442b808a082c17f95db1afe149426f9369032509662158259091e148426e851309aa162c219889b0bda0f5244dc20d0ae1162e215858b04b210ac24784dd09aa0f54105857088571484289824d049e10ca1e7c19d1afd096629084dd0a261354215842d07a20f3c34582588bc3083439842d59efa08c47b8410b8222042c16a44018b5e02842f0840102d91ade9118ec08a0f1adc28348998eda10a425c4897a1ca08d477043118d5a0c4244ac0072bad223616195ec9117361c6ad84ad1b29222687281f32129221e9558ffc910b18e4296406d89b2136c036488193065ef235dc6bb1e7921464288e9890ff1d7c1a647af8ba6013c0e64545897218bc5fc85cf23b10e2600b821c86c31f94052821c85df1084bde414185de1ec40a042ef80360d84617874f186a03dc582887f18720a04a2082ee86c3006c0a08361186a1ebc047436180360d8407b8b0486c336fc43f41418036050461a80f7033201c480d4141803621fc3a78c2f016e0504245869916da5ea46198c2d06c211bc1c44141803630c40a0801b0e9e30bc43f845d00e24ac42498545186604bc0908f988283006c6168c3110fe1d3c61780b700f20af40a08c3290ff006c53a47c18c62476229cc7a50f8101562a28054898f5d9429c41e38356078a00fc01f098d21ee1518d80889701f422543ff80660ffa33ec1450cf9159e2a6856682df05bc009415d8a7a05721f3c46107cd0a160b782848573050c15c4873803632ca437c01b0601112e22580a680cb0f942a3806490db0a8c10a445985861ad21b9d1350f3900668c2801906e5112e149831c88234dac0c9440d972e11bc5cc4407a21a445c77d8ac11cf9100608882d4875356845d143658c4e025c10f43118066101a153cdcb054e359a128c70d05b508ee07b8aa082ab055440341dd802e0672065c8070196055600b819d1f65032e0aa840d100e032c11d840104a63264179836482ab201c12880cb85660a94403810302aa4acc33a8f3108b20a8c196813b0e86) (ReplayFast.packedGroup 6 0xf6c0a1872f282e17c443587f50a120ebc0bb863f1075030e3d9806b818601ac8d540c396ca15840478aa50dde4e3c47b87e71336161c2b1406b8326067455380c31d7a13fc03540b1832602c455380c3033a057c39d857702861ecc0ae83511e3203ac4988617296e0c042b1867b2762096a0aec8ff0ef2482c0af81fd154902c6553873b153a06740f0856f0aea15dc0af80c3277a2a942a1815d016107f67b98c010ac505762a1815f154e1cec2aa845b08c22a6c0a388470ac630043fc87ff107223e4bbd815c8163050c5538a9d0d021a9c2af80df1bbe377488984e70816062c2f48a9b07b63c6415c86a501620decb7741e1954e030c553873b0aaa078475e858715362a941ac856283c313fc55394e3153a078451d80c31d7a01ae2c38aa500d6158a0e5c56914e9030e3c38440805b030c0e585ed0daa1af436786d305060a0432e802d04820fcc875911f224e443488b8e7d03fa0c42120c2830502030c32e81cb0daa1b3c2f683d30a221b4c016840683970a141318281018600b40e5874f1caa09ec96481930e9e090213dc283050200b4061828504c2098c12f81cb04f650bc179940903250bceabd8887201a0bb6477952709d10ba63d587a083970a1412f826304ca00b435381cb0336405478b901b1f9e405c30f86dd0bbe017480891a708721a220e5c14303950a1614286c70d861b24138826b05060a04061865d005a1a9c85e9125223e443484d8f43222e16cc1d2860b0bed0a1617482bb050a0a0213dc65d0d1609ea171cf3d07f63cda15dc2e30f6e0a0401686dd05d21f5414180c30cba10bc3aa82ed0a52061422782ba85db0a0c14080c30cba10bc9b580eb05750ba606181a7005a0a0402597bd0f1e1e743a7809b0c021d52171c02d082a0a020f9c7430c71054e81490331c7e280c7ec40c3805a030c0f98df3018607cc016814306a20d3c0a981852035054e0f99314818707cc0a9802d05020a0c36e86d30db2030c037819d1ff2460c02683d310dd030e0f98153005a0a0414180c3033a4d7471941f383e6054a167c6dd0da61ac2165ccb108ba32ca157cf2301e23b020a9c02d0502054c36982af02490aee00d823b01ee211428642af8f6e054a155c52b01490a9e0cc87e482a7054c36a86cf005a0a0414194e104c6097c88f8efb20de445c7a1909b01e207bc41f4285805a416a13dc045011a021424984fd1021096601686dd0995090619a8eb2845f3cec7948e130eee3cda0fac897214907ce3a7869c83970984131834e838f098c12e41b1a0ca1b7483741798e2a44820a9c02d09960a02099c199043904960ce821c80eb1034528402d850600b4140832d10820232016c071005a0bcc03a801b02a6037c00b8283173e04cc09286d30daa54f494e976b172d04ce03a807d04c2097c21a82e505d61cbc185810f11890496141801b02a6037c00b8281024a09c436481c7036104960a9801b0506037c00b8b9f05021a9c092800710aa3f9c264862702f21b740d8813304d2119c3298fd4824b0a0c00d81ca80eb006c0a9801705020a0c36c86cf0d861b6c03a812504c6071c0bc412581be04940e581b104c2204c17241cb802e071e08d8198824b097c1348124836304cc003885501e63c72092c0170276046c17c81990266001c42a8fe709920c3c78e4075850601f4140873d0db61b0c3678071002e06c409282690276252c03a4125850601f4140873d0db20daa08dc0f7173d02c60468301000100b6016807d02a61102016c01b02a6037c038807d002e0a04141802d0cf61af4132826b04e21b1c36486990d8602c40d8811b024a03c442281f30cba1ef4171866e824b41dc0fa87bd038d046e7a68f271e5a08d41718e9c8163005c5cf8adf088a2e6a03ac0b1045d00b614080710506006c0a9802d00ea072c09281b101be046c05880b51d5504960388017173e2e945ce84eb024a1ec45d186f511cd049606f8125002e2e7c06f80710c7e09043319157173109065cf836d1745049600b8b9f0a6201c436f8613172e22dc45287790249072e03a802d0036054c06f8071002e0a0414184550dba06647e381b1173e1f745ce407585020cb403a813a81bf037c553402d80fa0a0414181cb0b320b8c33682cb0e821ef432e86f700e2005c016825f04820d9c0cd900520023f343bb8e3082a70a040a9879e845f066482c8eab1f823f0c7de826304be3c441f48fae83e73f1c08dc017033102c603e8017065a04ec0cc97bd0e8635b4331822f05563f02031c1f303fa3902016cec5101200b4031885705fe3b8411a90a480c700b40318ec50162046c11a907f214a08040388741023e3dea08dcecf1daa0804770807d00e20b2c3a081cb03923bac751859900220abc6b982691db6217c1358e97054246cc77482f906c902c6016877700c73b140588235214e018c85240b19d8a3b8c76a8063112d00b676290ab1dce068c872807105fe018c42b90ed075616dc01690f51fa619ac0f482011f1e422402d83d9103602c4430811b06b900b6872806321da16dc038807d0dde00b43a081cb03923e3c1b38599002235cc150885f05f246548d983d9211209a41358f3506ca43ca016c3ab03d2080484485dd0bfa0eac45e88bf10c21f4c71480b90059095e0c98414849f4464501910883cb3e648488f39222a41946e29112838b)) (q (ReplayFast.packedGroup 6 0x1924a22873714ea0ce480a83b1066e18c43c642b7858e0c5418b841c855b001c38042a9800e369c6ed8d571bce4b9c6d84299800e377a149c007222d07260e4828f840205720e4c0070066424c02d81c9223a17040a48f9b06265ef4a7883f309561a0c0ea41c9800e19ac0a48f9a8197001c025947f0f5a072406581d10e0a07a488e85990b6219c41008e75051e19d479d428f800e441c849805b00660d8c8c180072126068488c90b50c46025c147826f2236196ca97881b179e22c443b836502021b8c17c82a121950a3e00390b5012e446431181a12a56206c5e788b1043e040417c82a11e890a160039012843b001c20a4155800e0872084c0072035040e00384ca81f7001cbb440ad800e1b64265407d800e4db2038c3510a7d018e0318e4b00e23034721407183f61c6a003c155000d005e020809901f5001e003807100fa005c0cb80ad025e047c7b540ad815a040c147828482070a140038017032e13ec038807d02065014084428f802e065c003807d0592013c0868ffb051e1bc409b428f800e01c481e82a920150a1698f8108850716842cc85ab07e90a0603880311e7235c4848427b81925c8453f425b9f2e3de47cd87771f39094e00b84cb0aee0e22125d1ab17c205720d4c63103521e3439741dd9f7210f20d4c5cf027b18c4198413b841a1caa056c00700e20774056813b0656094c125950300fa004c0038071025e3e8425184fb280a1c2c2a680510e52530c09e877b141617e496f85aa820712dc25a94c3035102b60ee800700e201f405684fb025e040c14788270495040e03e812f03ba001c0388fd32a0502b60ee80070e5a3f4c8e1800700e201f400b81031f8e402ca8180ad053a07dc9258e3e848f00fcba14241814e2212112c31d014d085e36b849a83ff40648e887132401078e16c801282af14ac28f85250a320c54052413d827a35b2056c83110ce13a2003c1ff026e07fc1258157000e02b400b802d0f72066c0f1961904d63ae42748867105107fe003832c83fb580439d8c7880c7392c0fc806282eb1fcc0ba41e3800e0caa0abc143000e0cac96482690f7d001e00d8007065201f43d2808f00e201f42208ced10ce2c4a0a0cf1902b9001e0ee80068257022c1b940078276001c1838572800f001c095413d9b2e0ab46bb412b82561dbc3b58071206e3f0415b82ad1eca3fdc409905900fa4822095c76f0ed6401c81b807d00e20ad41548f651fee013c4b8410f82be23ea081c19702ad032e02585cd03a102b636c87270e4207f40658103015a043c03e812b04b502b608480ac820702b40818109865a04da081c0cb015a1c9c39081fd026e005c09d8305228601f40f1810d0255032e0568d530e4201c40fe8103015a181c393814100fa005c065813d0a2e1dc4376832b065a1294112824681971c840fe8017032e032c03840ad8e4e1c8403e81ff06561dc413d80ad02123e52056c1fd0e4207fc13d832b0e4e0504038807d042e02b41404217850a07f439081ff050609ec19587610ee204ec129814100fa085c03880170332365c6b682b31af5085eaf685a10c36169439383c1042e0f1c1e58f87255e140c12042858e4207fc13d81410e4e0cac03e855f05010a0e038807d08d50a06095812f002212a4a0282171a0909ee0ff832b0f4a01f422081fd0e42078a12dc14303c504f609e8f9483ff07fc00b87b902ba0ca20ffc1410e4201f400981fe848310bc81284e1072a0fc211dc49b17a212720fec24b00fa1bda056c8590159055603e83e10881032e26881551f8a0a9442c80ca83c701c400b8197051d02b60568dc88283078c1a8814083c701f40a085992812050c13482e722924cec1504141828201f400b80710b9217340cb860d051e04bc36c85cb0b92474424e414180fa005c03885c90b9a065c306828f025e1b642e5884d07be1c9ca028a0b0f72145cb1740c9828203220f0c40314a1072e0e5829b19be03dc10480d51049072e66f827508fa03dc1048537039632ec45b84f11146229c8c79283027220141dc93bb07ee2dc419c8cd9019e30e408a897f2f1656c20e5ccdf04ea11f407b820902b24df445188a5231e1de49dd80cf22ce20b20dfc07d02ce0d2c14c81e3063d062e00d881e82ef30c42348a7482d3004c33e802882ab0acc154815482bb00b42b840df8efa05a43bf40c3a17608c477c40b1884212e2035c01b08bd005600a856301860a8c00a856309f602c451d815900d62a84989926707760ce45288aa5259e153438594c2802b01ac55080df0956005453a91d30dde02c40cc812f2eb500560358aa10162232c00a406b82ba158c03580b1147615844368a7502b22aac00a415d8ac201ac43680c394ea1c4c061406b8ac23af40e5401585a62a1c00a8aa50a762a9c51d932f00d62a82061caa7002a2a9427d80b114760a1c5438293037d00565538ebd1542030c2b1931f016204a429b8a3b265e005454340c39d7a2a8455384ab0a6202c451d932f26262a1c19c93188163057454380b10476030c035415d816203dc0ae92370395057605880f710da47cc53a40b19f7208ea035c06b0162158c2b0808f154a2a9c3c881150c3a185c51d40b1954a150c0af8aa70e76155424f84ef02423e2442e8a3b0dde13fc3db8aa301620d6454d8547158e260c8de8a9d1532115434083930316) (q (ReplayFast.packedGroup 6 0x241069119075a017c043905d1de9021e00380190012017c01d8e77006e4444106914122320ffc88480530ce9017e003803b1cee006401b9111001203d40798ef51e7a012c33a403b8032015c0044019800e005c004805f1dea006411c803b216e189c04a821b04d220acaa290948033001c02f8ef5006e444400b80090cf63cf4049843901e2021c84a80191cee0164ba380c68033069c02282030031017e126800880af082c0ae403788aa089c0e9401783a6067400380171e7a00240f480371dea015c078838280af001c0e981e902ba005c79e8009047242dc2c1882f0fb200dc77a809300ae5d1c06c843902f605a202bc00903d2017c02280570109017e003800900be028c063c239216d028e003800903d2005c79e803700be39dc77a80ef00b2025c2c1819f105d017e0f4815c802f002400b805f03d2001c0ae8e7704d2425402d803b1dea098c85b8627012a086caa8882a80bf07a401bc15d0499005e00481e9008a576a004c00720d2036c0048017006e39dc02f81c7000e07a4301911903f2439201bc00703da00da044d7bd0f1e325c18b88c48077001c2ef8036802f001c83480171cee00c400480db04d2098c84a825d2a7e026440d880f03ee08f420d804d0f89005e00380db00be002400b91190422180c0e34017800e036c8728017001241a4892803b0fc20814131909504ba086404c8041018e206c20d880f048e442201dc00720d216e406d90e5002e06d4406800704d2098c84a865f216d002600380db20d2439400481eb006f09a484a4009800e036c1798e7721ca005c02f9069006e3e7401d8009014606cc0dc85c522120f240238211011106ce00380db04e60c1c84a40a3800e41a401b8f9d0076036c1798e7721ca005c02f91110cf6446498185b90bb65d0c40b889f0bf60e8c1d293ff221100260039069006e3e7401d80db05e639dc87280170cf60974020800922324c0c2dc85db2e86205c44f85fb07464fba004c009042220340ae81b2806f001c06d82f31cee017c8348043006e4464051880d042202240ae83c90c69028e003803722320bcc73b80db21ca41a48ca800904e6086484a4009800e46cc8ca80db216e09a4108909502ba002201bc00701b60bcc73b90e5002e444483485b90bb61ab452f800720d206d40dc80370e3a3bd200bc00700be41a415184c50562004c7ce8043021a028c00b825c8367001c8729069036e4e540d99109223255ac15883c905fd0bce00380db20d201bc01882f304d2425487287250bbe0de42e285c32212448c18581b30546131415892051f390c2e0038307a0d20c16406919504310bce06d8263000e036c12e809905e508f688490e50b8a06e4158823c85e743940038149047b0c4c7ce4227870606720fbc007069206dc88c802f221105a61c1819881b7001c06d8e7702d207dc11e90b71e7a160c41591b520d250cc0038f3d212a0b64a9741f7800e19ec06d8e7702d2010479e815d03ee07a4102821122224c0c84a82bf0c4e460c85b41f7800e036c73b81691e7a41a4bde871102ba0fcc88481e9040a439401f85c5212a54bcaa3881b05460ac426288611f3a140c255891c81b7001c0b48f3d20d200c406d815d0f1e5ef40f483f303ee089c3889119221216e42ed83ab245238a2164c8bf0bf9089e00381e9040e4254a97881b101e2184017822722123e742e2891d009206e425590c683ef001c79e867b22225aec079843900362a7206dc007047a42dc04b8583105620bc8d187d9069244640fb81b7221200bc888843901b507de00381f721c9089e00381e9040e00bc872909522120ac47154169800e3cf48348ef504ba0bcc0b48e77000e0164077809304be42540f6952f1042067e3ec80d902f6064c80a416982d20f34108808c82d3001c12e9069223205a40f782c882d3001c182910922323bd412e81691cee0eacb8f87d1232a54bc1644169800e097412f8007060a44241b19069223216e477a8037012609740cf909500ba54bcaa3881b054622c408090e52ad60ac42628f9d118a010c1138168860b001c83491190b723bd401b825d21ca07e41828e770592001c077906921ca07e42dc80370292551c82e8f9d2ad60e8c2ea4305800e43948348047078a56cc84a9547056255ac17fc5d51f39006600c8a5485e7001c79e8ef5222203c4049825f212a37c416cc1eb21c90b2612f909484ef46e432b887c83a7001c80a4183800e006c19a97bd097212ea0bfc007034e06ac3f2416b80d65ef425c8eba82b73ee4003801b033a0b240ad827702fe0dbc0b5847d08e62cbc8fa8b2682d7001c29b80b526e622943bc816b03a604842b3818283a713cc7f288c082ff001c16480b502b6067400d874905b2202c17981150242047c66a8c350a9a05fc19d871903a50bce16c81590592006c3a482f30fea463cae6962f19990bce2f982c885b3409c0ad41d390661304ae484b310a63ada0b5c01b160a047c2f9415b800e0b2400d819d04ee056c1b7820902d62cbc3d5901a82b70b240ce813902b202d400d874905b2074c29e84ef024205c41dc84af0fea1fe43fd8339231e4a0c46a87a3219e4eec0ad867b16c203cc3ab8d6f19bd074e00d8cd519b2074c00542d9800e02d43a4855d09f60f8c75942c9800e067413b81510036056455093470f4e4bbc55283bb252a) (ReplayFast.packedGroup 6 0x3bc2146c0071c090a0e0038eb284f7001c8324273800e3e6a133c0071e5109460039082849f001c7e74247800e421211ec0071ca108e60038f78844f001c719421b800e4382107c0071e5d08160038d588407001c7a041ff800e3cea0fcc0071e4907de0038e9883e3001c18c41ef800e42ca0f5c0072141078e0038f2a83b3001c7ef41d3800e42020e7c0072169071e0038ed6836f001c85d41b5800e396a0d9c0071c2506b60038f328343001c78b419f800e3b820c4c0071cc905de0038efa82d3001c88f4035800e39f2012c0071e85008e003905a803f008c3868025003e109ca02849502d1007e003803500461c3424a801f02ee1ecc043c141010d05de0118025084e50143868169acba0b6a0a2c007221d04c607b8cb68223001c4284087800e0a9a01ad4e1003d009601287b3003e05040038752804b001cbb4801e8047001c01a80230262153c3bf92db004a007c04386371be5021e00394e1010e37ac3dd8417103a044414f4131800e007c01180250e861cfcbb494e10ec652043c782a081b7001c80840c7ad3613f441a86a48047001c0118769004a1284403810d0a9e3e5427d812e80bf001c40c80f310a100d6125801e8047001c012854f00461e0c8ad873f10f5008e003801f00461c8435f402380461b1c15d4023800e007c01186950f12017c0734023800e007c01a85771ff2001c00f80350aee008a01ac007003e00d421080c71ff100d600f8035018f05040cc4025800e007c06d80c70fca00940cc412d800e1fda063c01b000e007c3c480c9018e036c61d8c3514ea04b40a2869508365014619813118622c0406a8025160904c600380db003e30d409680c70f1230ec53a81450d2a106ca028c33284e22bc12480ab090204c20a2c0ab019218fc3b4842723a230cca1388af1152092446a86b30d0230c4b4d8131ac3e30b2096c0c908fa11dc53b969b04f5031e06380db8f1210f2063c007004a37ca05fd1350fbd021e0038dec806f001ca704035803e001c3f2401f800e14e400380c7006e007c1bf825d018202ac06d8131017e14fc00382db0942006c3f78b0518764cc41a08c35006a021a05fc12d017d04c60d681e2825b1ecc0ce40db8e1a036a083c01b170d02a617582950151036e003837f017e1d740638037003e1ecc38486ff01b607143f780250332346a06dcf0b097e09acb7540bf800e0dfc063825d018202fc1f990bd000e1d44001906f137e230c8d995371e8609a426340c7800e0dfc06380db04ba1df48ae801f218a47041f9800704de1d4407c8101020e000c4df88c32366160c3ca41078ea241cc83d8651118646cc2c1826d1e4d0406003912681f3001c85e40db818e0d4406cc0071be5031e00f8251005a00dc00f8351000e0dfc2a787b322f6066407380c7003629d43f78b05187616ec61a40c7800e485201bc581006d02f60038d7e810f032400d8a75160a30c40bb815905a100de00380f90dde007c01b80870326485400d8a75160a224461940a38aee0662043c01f263d017e35780028077001c41e4037800e1d0c0b38346803f001c00f837f04ba030401b864f00be0fd4141851d240204b401d8381017a0e7c0a286b880bf001c1bf825d003e0304386870b026100ee06081ff025900de1668012804b006c07b8c34803f009493e8267003d00d624183e52a1e2b1c138967c805f16e40f791fe8033001c3484009800e3b4411a908080070024001801780363ee400a4009800e067480a4003800e000c8908019000e00bc0048ef5002e4254001912101e203bc8888e77006e08e4105820f223209bc44480070006448410791190bba42dc022809300ba06842c491f103b623742c2858f0b1a206c4108bcf28f60be4aca81cf21d23e7489180350f8e439415a81190df100de003800309ea4482017c0070012000c890815d005e39dc10584f4805f001c0048ef500064484077801984e23cf2004c007001239dc01b815d005e083400c402f800e002473b803702ba005c84a90e503e2016c001912104ca42dc0d08de31bca41a410980310bc609bc1388f3d012e03cca95911110362084017880f221226b41b185c522461f1ca6885c902020a8c15884c5118a004c7ce94bf0b361eea01bc007002e425487281f100b6093483481d51036203c40181b7054655ac15884c522123e7425b850280335ef400380091cee005c84a800322420fcc1388f3d049e03cc20d91108013001c00191210012001c8928007002e425400c8007049a000c8908265216e09c479e800720d243940f581d9232e55ac15884c505f20b1c7ce4019800e006488880032242005c84a815d04e207a410582111e7a41a488c805d0b7217740ed8823113e00dc23d85fc806f001c88c85b9212a0a448724019800e01bc0e980ab002e4254001912108aa09c400c857701fe3cf40ae86770fc6092410591191152236c83486b3051a421c3ab4019800e093483480032242099485b82711e7a006401b9751020e442416c85a6806f001c1e683c5223217ac8844019800e41a40f4858903b24394406956b056206dc7ce9109078a175200bc007000609ac89040098d8e4492001c00300320a3c0044003800e425400c815d000e017c01d8e77006e444400b8009041a44648a083ad010e3cf415f8df10b0a000c0c44087800e00dc888803b1cee)))) (q (q (ReplayFast.packedGroup 6 0x6c0ad8aa114ce409c0a8415b94ce05440ac8aa109e60664552815b150e1ce413c8109270e511437787ab022a158c93887a70f322a6a0adc15b154a299c0a8815915420eec33f8a74860309c49f842ed89fa01ca174c84319862a6c23e8cc485cf039c97682cb86a6039a15ec01b165d0ab67dc80e6842b006c66741e789fa0e54a678456829b053466340158036005201ec705007a0b743f941e18e0e48320efc501262d00f6251803d236d075e2d4872e837f0ab41e980728353006c63841958a2a149c1cc4183930601ca0b4c67f06f9052e2a391bc828f04bc00041298bde167208fd2b908a1046e09b801c80e7006c0398fb90ac2023c0398ebd0296051c08d8b2506a201cc3a78cb1016e046c5928cbb0a86075c43982cb023e31b40af873928e2370c3fa86ef032a46c424f8cb4823f01cc08f8561267a04a20a5ccb900e615840a58fb90429052e08d8b2502860d4454c811f1976270433f8c6d05d63fc432081e7052e32c40e180c102631884ac6825c825321b433f8c2c823f32ec0398fb903ba32f439a8a99016a047c3db874f02d1047e54c8cbb1972060c901811502425e2c65a411b997601cc2b081591f7213fc65e873510da30b408d965919621d3c1438cb9035231b208dc0731f7232f433f828718d9041eb368743025206fa039c131029601cc08d8c6d020e4c4c998833925da32f208dc10709e604c40a58073064630b408f938680e701cc65d8131029605640838b61077622946169199023632f442482d28237041c098814b26260ce497e867b0d4621cc222814680e732ec098814b02b2065c08384f30aa231b418393872d6e51145b083bb022a32d445188a5185a01cc3bc947107f25e2c6584107803632da06fcf19003b006c00e882916c222948cc811b15be4c4c19c81df1732037c0f092ed0d462e8caf082e9020e4e943ad41e196c2228c8c78adf26260ce40ac82ed057a2ddc19b867f0896078215ec4f3023e516c52841e1a3de3064adb41df81be0074414811b15be20940679167032e0c04046822681bf2e6c00e811b15be20a429b815900ea2942054c19701b501d609c8467245a506200ec02d0036037c5d185090eb601d400e8487091a2e6c2998b98803b037c284878700ea006c2b08ba310da2ddc3ad873514a213b400e8b9b08d214cc34089cf1732151c4c1819302860d443e182e7052e02a4334401d80ea077c4c1801d22cd077e06f801b17461d6c52888f5173101d600d8075011a29440ef8001044e04be2bb803481bf006c52884ed01be077c04681e10f6609fc5ce81211c4e3af409741e180360e3c5cd80df172e29440ef84ed0e9e2e640f082bd08b62e721c7c01b01be01d40468a5103be2e5c2888adf0a121e1c2ac856109da0004245848317320e3c083808f18262e7438c966d0252039609380e4871f05743424075972e294423d80750e9e2e8206fc0df090e4ef206fc5090f0e475c3ad801b14a215842768b9b0d024ef43d9827f091a0e3c5cc83dd115a037c047451182f61d9a0d4c56d0c9206a4001450980363ee45d244978f523eea06fc54909fe4ef4386856501be125a281c51902ce0292058c6d1016113d60c9833a820304040014169af7a05da080c1690d520402278c52d0ec60d32112d07d0f69001e003822484b7001c12d42e3800e0b8a275c0070e9508be003822e83eb001c0fa422b800e08aa16ac00705a90b3e00382ce865f001c19744e9800e1f5212bc00704ad079600381e489c7001c7a241b1800e06c206fc00701bd030e00380c2824b001c0924133800e04ca26ac0070fe10d86003836089a3001c37e44cb800e1b020bcc00702f1132600387328517001c14544c7800e2062262c0070d7d13060038694897f001c2a244bb800e1b1225bc0070ce5039600380e4896b001c7a344b3800e1b32257c0070d610da60038368895b001c39244a9800e1f3a21dc007087502ee00380ba894b001c3f444a1800e1e1224ac0070f91110e0038442891f001c33c4473800e417a235c00716cd11860038a2288b7001c41b4441800e5d3217ac00705e910e600393028867001c2504431800e59920e2c007038910be00386ba885b001caae442b800e53da20ec00729e9105e00394be882b001c7684411800e4102206c0071b51101e0038db28807001c6a343ff800e35121fec0071b610fd60038ef287e3001c84943e3800e3be21f0c0071ddd0f7e0038f3687ab001c86f43d1800e43e21e7c0071ce10f1e00390b08783001c86443b1800e403a1d7c007220d0eb6003908e874b001c882439f800e1e0a1ccc0070f010e4e0038f388713001c8854383800e444a1c0c0071cf10dfe003911a86f3001c77b4373800e3cfa1b6c00721cd0dae003901686cf001c84b4359800e41421a7c0071ee10d2e0038da68693001c8354347800e412a1a1c0071d8d0d06003906284bb001c12e433b800e3eda19ac0071c890cce0039056865b001c752432b800e3582194c0071ac50c960038f7c8643001c7cb431f800e3b7218ec0071b750c660038de0862f001c7874311800e387a187c0071cbd0c2e0038f98860f001c6be42ff800e34d2179c0071ba10b6e0038dd285b3001c6c142d1800e34da166c007063d0afe0038d568577001c73a42b5800e438a153c0071cf50a7e003906c852b001c8484291800e) (q (ReplayFast.packedGroup 6 0x9c0048003051e008c00a8263004a00d407780b907be280c133404f87c200e600a80ef04c60f7a01ac01501de098c0ff4009804600242e6820d039a013c239814903e90026006800300720a3c00480230eee00d201cc3e1046a0f1a01ac1cf046a0fd2011c28d004606d404a84c709d600341e7801502ba02e40f4820d04020aec11e85dd007206cc138826d0702189c8dd881b179e218410f82f9006a12d201cc023098e057410682bb040208f42ee800d079e16dc0c481e9051a005405c81b5012a068c27583630072464c02e881b235e2184458837501260e0413780dd061e12d47348105054e19ac18840dd88b20464188409390c22f3c0d1800d079e0d8c313836510ee0be4144830f006b11642ab831123c60a9a011c00d079e0a3401c82d105fe039413186310366008c002826504be0e0411e801502ba03c40f4820d00020cd40c485c52a8e0acc15882a5054e0c4415b830e804705740f4800d079e0aec2db80e5051a098c0d980930072005405c849504be08f4011881b10c20dc41d18035001a06fc36a82bb03d2097c11e802310421f6413181b300ba15dc24d843724de0372072c28d001a000c12f823d01ca0aec0ae81e904ca098c19c81b300ba143a072c237066a009e106815c8047098ca8e81b2801b0034001801502ba009c0838023051a13ac11b833504020994131849501ca04bc0264023820e009c0068023025a042c14881770aee0a0a096c023020e009c00a800d0006009612f826504c61254072804d0aee05da011c01501ea03bc0118107004e00541318495009a15dc0124023802a03d40068003046a041c0138fe709d215dc0114107804e0034083825d09d607d4040866b029211ca085c00302ba09741008009041a005422a80e301ea09c41fa837908721852083c02d004e05740f48015001a000c12f826104ca098c072804d0216041c077805906f21054a9f881b101e049c32286a907ea08341e18343051600c4aa382b1135a0cb42ea83e2824f187c0f48e09086e126c30c8322820f009c00681070995042e013800d00060a3411b8335020f1c1404080ed858a0b92072c0e3051a0e0411e83e90365038e07980f503ed0136000806d0725009e01397bd083601340069183002a134426080f30cea10ba013d7bd08361094016804d001a2664382837d01c6039407688810aea483409581a71f721cbc2d486330872009a076c0e52f7a106c2ec87051332069c016800d01021d943868703241a00842d4859d10961e8c13096ea81cb1c148db87130101038ebde807d22ba08948db409f84ca017a040c65d041a1d94397405f86f208dc1a440218f7201f2006c00d005a017c25c8021002a106425085d1066218b421184a32a3205d404f80e7010203b204fc02d00be17442b584cf0b3e193202fc789005a005402f800d0042174407380e3092a03b404f91d901ca18bc382810b098d039634d95190e3206740c9966d020e014407240ed88320ddc076807281c700b402f800d004204b438c80e32cda0144093816f01ae064c141850b2445038e38c8015033a4c7c0bf84a101c65922096c705010e004c13f410b822201b40778cc1038e15dc1b4405f801a00b401085d104c604f48bc841906ee01cc00a80ed05cd003601680210ba2003403991b7071a0e1c00780510832017c131863104ca08b4b0c80e7002a03b623d800100da11ec1c940c780f2005202fc4c7065e052416a832c807b074c1188414805305241a7400d805a00842e8802908320f0c25c85950d3647648bc91dd290a21f412185ab0c5e04b4263800d001e00f4296805f0686005407781110676061407684870335017e8bc860500be0cb48bc84d5098e07ec8ec862f097218140528269082a0f6440d8037101e1da4ba480c2814b005466084950aee00da02fc22b09aa176c26384b907460b54118805f036e02863b4803680bf07ec2dc97491c5a205a01ec403063a08c4206402985fa00a421185d1005a0c9c1c7841309ae008400a815d0942546401e87f3035618c41c5402985fa104c211802d0042174401480150942017c040c1850325017e00a84a1064e0e3c040813d00be10b2040c51f0a4a007c24880a48053174401682fd08460c9c1c7837b004207340e880290dca04f4b4f80810142147c29280210ba20054250818503be019a040c6e50402005424a827d030e064a036c0f301de0a42014c20d0402069c1938769021600a40f081ba80531964014806d010100a601480a102ca005424a819909fa125c063406d84e201b21c7c5230a3a14ac43f403d807a04b43f9438b89ba129c2d683d685fb00b401085d1013e12e48ec917910fa18bc21692d705fa4ef419f42fd885a0bf427e849701cd0c9eb9d807c8043109c19380210daa1b3c3cd40218972165434f869b00410c9e34984a3064e109c02685d109c20e5c01684b90d36090c2d5917e86fb146c16e8506849b10040e842438a921db403e406380c6084c00e40b1805a022c126804b0162000c38887cd0486026c1be826f06720aec15a81c983920eba1bec675043a15dc0c68198816302c421088991a621d7c8bf43398d520e041b3877707110cde0e783ab078d0c8e28783f4860f03cc0d642798d96171c3e041e3878e0d7c0f1415b847a0eb41d583f082a304841c54017872a01ca00ac017002a) (ReplayFast.packedGroup 6 0x7a410382630026183c00185bf00620274189801900460aa4aa3815d040e101c130815d040e5ef4312841f05ca1e3c04e880104820ecc0b64023813a0c4c1518433038a1ba401282b106520cac01140258dd20bcc16d80238f1e022418a82a0803300c41ef8267035a0c5c2e2953f056229aa009c015013a0c4c00980030c62171c8ec83f3004603cc0fc801906e5008e22083a504f60a541c183930616171401d9546802718fc009802304f641c41c1828105620c2a011c0f303f20dcc171801987be18a41334013860e086a004c005001a0024009801907020e2401185c500620574bde81e9040e0fcc21083670706016c1d3879680470034009802f000900660098009000a003400c802f001a0f3c01f85c505a20bfc013800502ba5ef40f482070852007c0c4823d0f1a18b43dd831105620c140dc4019801200140068019037e008c0ae82072f7a0fcc0a480248047004c0068019037e171c0048027000a008c0ae8207006600d41d380732f7a0fcc214801f0c520c9c6c483fd04720e3c3dd403587260c2c04c831280670054079831905320c2c18997bd013610a400f875880470e941908049002a03cc33a83de8033004c307800480270024002800d000613440bc861f046600c407c80230dba05740f480330026073c19b85db0d520cf445d889d02461a1a009c21d085e05740f48003046616fc0bc82070992006413e954705460ac415282b300260c940f581b70092043416380a305be0fba019c15d03d200c400182330b7e0264134801900b6548440d880f099206e415883130649008e0018233001a13441e381ef07f6078c1348629003100260068335068210341a58349068e0d8c01986270346002400185bd006a00e42608717002a07a4103801900b6177ca90881b179e21dc011842f04fa025c1b288b105120d6416f83cb00f201ca011c009000a0cd42648099004500e6001830906be217c0fc919504d2057400c81e92a7d00d600683410012000c2de8335037e131422a83ab0d520bc420881b10e99002619a8009000900be30781be80130024307827a801300240fc809900530ccc011c313005100260798014800b00bc011803d0012001404981f8804b086c1ea836d0c52091a002c05f004a013c318803d005e00d4011800d001226ac00a815d007203d4077825f04ca17140268267057e08140d68373042608642e3878d000a206c121840f101e26b40dc8203054a13c40ab820e80bf013c004825f0959013e0178023007a00240498110807b00bc0128023001a00244d5826304d209c4136822b094a00540ae80b903d2013c118803d078e54fc2e2881b101e218419789ad0372247406182a3054a12ac21580a10979013e0f480b9015e26ac1a083470822189ca9f881b179e2184197821f05f20bec1ac807906e205242e0834f058e0a7a017c04f03ee09a402781f7001a0f840048343004610540f6805f07ea0eac1388379005e54fa02fc02300120d0c20a81ed00b6009402781f704c6071c00683e10b8a0ffc20180351356171c13883790bbe189c0ed881b101e2f3c0dc826d002a067c4d682b1054a0f8c196831f058e0be420b84352c32087c048805f083a028425c834d0042059c241806680bf07b4314845d08ea194a027c00d07c200241a185c5004a00d401189ab019e0054036815d03d2013c03983ab07ea171c92f8415033e017caa3837904ca01f617b801f0fad017e2e383ff08060a8c15982b1054a004c1f1832d063e0b1c374834500be09f431585e30af9017e15b9178809f05741d1861902ba07a4011800d07c200241a185c507ea013c42f9211232a22fc1ec841504d637041bc404f804a008c0068009135600d41f08343002a05741fa804f07c6173c03680cf1c520fcc18191d90c0a18bc052404f83d2171402781b9102a484471483f309721d44be4404f8566067a017c823113e00ba012c023001a00244d5800304ba02b401284af074e013c13180e300bd013e001825d009e03d41848863111e0e9c1fd847f013d00960048023004a097400a80ef009f098c2654025809e00340048003015a00d4011802500fa0e8c04a405f899601641a1825d0006097c132841500be07b4170953e812b0d0c12e800302ba07a4103826504c6105402f84cb00b6049c2ff953e80fb00d4012807d009e002412e800d002a085c514826104ca098c08f8519092a13940c88198804b002412e80250005013e004800304ba02540278025804a0052027c00d0012008c001825d006a013a04ac0090046003400180ad012a0972027c25f009d025612f8094806b00240138259006902b61f08237068100d60048027001a02b40df4027801a1b5436781be80130024011828f082a00341f0815d03d208341fa83d9075617742db97c080130024147802301ba009c00680c702ba07a400a80b9006a0eb413383f10b6e09c471483672422176c164403582ba07a400a80af01ca00d40ff82b5039e09c4136837f0c4e54fc40d8bcf043e0524271845904e5039600a80b9015e0f64501881b00720f7c1ea8bcf078e09c4136814907120f44190862708b2087c17d83c081bb008c049c0ef00290026011828f001a009c0018009037e00b4049804f809e05741328263012a0de40fb83f5082a1aa402c8126812b098c00a803501de1ddc1334093801a))) (q (ReplayFast.packedGroup 6 0x92c24e402f80460972013c007001e00a4bde8027085a121c0434027801e009c34d97bd072a001c2ad8025011600bc2e984870c0a47648cf972d01d603a412681990ed21ada013c00f2f7a0574003801904b9001e007855b004a06ac132826104c611b401985210a4e009c003917f00620e7c01a803922c604ca01cc029004a45fc1cf8035095e134c0aa4035858a1bc2018c0330a4e003c2908261000e0fac1f680270a52098c132825f048a0c0c8bc85b10ba200d422880250ab645fc0ae803903d200140d5846d006212ec27a8a1f08d6093c0d0836b1d4e551a01cc7b3047500d600791790ba216c4019802704f20c0c12280250ab6149c290917f04c2001c053826304ca097c014839d088e0e543d182f500e6039c0868ea1028a17d40f2403384c60994007824b2b5d003e2ad8025006a0f94b4d803b090600cc132825f04c2098cae0845309ba0e6c007918308da00f401f8039145100fe01a86670b5617942d781ae807b00d409986670b5600fc2f2400f82ba120c1f2855b004a003c0f98bd10f4600f401f839908c2084c3c58124807f00d42c981570a061bb40cc8769021100f600781f302ba00d41f9802500ae083403f80530b26055c28186ed03321da40a9403b87ca00f4019c023003d00a60198073002a11e423d8463005200ec3a78215047e1a8c1ad403d84ca098c227403b806601cc00a847b08f200b43ab4039810246dc38c8704806b069c0d5801e806700a422a802d2d361e249de818b01cd00c6041863b032500be1ca855b02ba00bc105820d04ee136c8d0402988aa4ef4016801b05d1009e25f8194804b15342a7802710fa009422a8549002a00a4039802f82ba082c10683d2805311e4237850c804f15242a785190052009c3b697bd033200dc1318261031900a6012854f004e1db400a97bd006e098c15740278a92153cbde8124804b15242a78515004a02ac014802f0046040c12e86dd004d00be0148025015615242a785150eda00142f680370daa009a014c029004a02ac01184ae80531db414940258a9e5ef42a4851502ba00a43b687731e0a1b5424c8025027600da014c54f2f7a152428a802302060b3c257825d004f1264012c26304ca56ba011c15d0033082c0024011802a006c008802d0395004600c802d04ea0044011802d004a121c0138271061a006c6638275002a02dc23a829103ce5ed406240278046121c00d8025198e00b413a801922c2458c96b8209019e149c2948159002a02dc23a919104c609b41668552804b008c012820928ae00b413a80190023004414d402582f6008c24681930295008e011829b09fe006416b8027041200a4a9c87f5005e0092014c02709fe008c14d8029005f064c5634029803631e400a801b198e02dc0138073005a064c03c816b0052380409b808c8053006c0398015029a33640168cc7016e009c0c9816b02d1009e00d802d04ea01cc00a847b00460a6c0138cc7016e00a463c8893029a01e466c8055000215dcbcb80e08053006c011829b005a09d4039801508f6009c66380250ff61f8c46f80de804f0054039848300ca4a6a012c15f002a006c4164023805a09d400880198032058c1a986088033006c7dc81cb0029004600a85610032008c008808e80470b5c00d82090aa60602008c6a70766006c0b1814306a2006463c815f05ae07f400a84690d020ea41f380730c2e0bac3208cd904d209ac008849f0a7a0484abd936b0816164466380512cba15e200cc01508d20b5c340843d0cfe02d4b0791f304110036acd800d0ad9004e2438072801b0b4c11486968013006c16086ab199100160168009000a0034025815d0402004c00c91830cea039c12b835704f9003600c8013001200140068999037e057410081e90162040200cc005001a00244cc82ef037d004e0068005001226640df86c90026174c21082f6802700140068009133209bc138826502ba08040f48003045e004c1e781b5047a0aec1b185bd0346188c04b805d0bba547440d8bcf10c221dc10f86e105f212d42ab888d054e0c448f1864b0a1d004e0048005001a26640df815d040209bc00c861105ba008c00986eb05c9004e002800902ba080400c861104de03b400940238256107cbde4013801a0014004899902ba07a41008003004a07240098009000a00344cc815d04020994001802500321844137802303e1004e002800902ba080400c861104de4a940068005001226640ae8201000600940f4801310be46541ec825102920b0c11c4025804e0ad2009c1c90006004c1e080238586052412d4019800a0994004800d133205741008271000608bc13784b70b32175c0e080cb004a0064011402787aa1ddc1234025878e1ddc0e94019812e0062011c009000a00344cc815d0382032c2eb820110360f640ad94ff00e50066001862301962f3c430821f05f20bec00987930781004e3bb835d04a222342474009801209ac031800500120994361801309a200540ae8271085e03cc260821d2f7a007c00c857701f5006601086a30d19004e2e3807c8013004c12f80088027018c0028009013a00340ae81e9040e004c1e783350702062411e803f0b8a098c0d9954705620c4c188401382ba081c0f48009000a003401682630026183c00c834907120dcc83c8367006201640ea802314d5006604e802902ba) (q (ReplayFast.packedGroup 6 0x511c39a838510f1004e0168013004e11d406d401d803a007e00a80790002064c09b8e83044d0076000801b0016064c0c18b271f7233248d580110cfe00aa00cc05d00e9005e00280b50a0a5902000c00b002e000401386430f6e3a0c02189268003002c7dc8015002e3af400891f30002057c00d96010286562432a861706a20ae43e1804500820d542d486ef04464e3c12e88f709ee1ff46008024802f01940028137002a007400580050286562427f855906a20ae4ac682eb0f860a5c0e1826904d612ccabd801926d6139c294852b002e11ec00f40178016006c01f8017007a15f4006863d08d20954026401f80f6051a005c00b02ba007c07b81970016007400a8b61115e0924014802d004e11f407f80b301b648bc1db82271d06012c01c83b1050a16dc1b8885f2366008417c822128f60762010cb61114a1de4279853701ee006c000810f074205cc9908115002203348df400b826e007c07b8b61114a13cc00d8007000a00440378c09005e0004010800b01fa04d4ab986ef05a62c12017cb61114a1de429b8c5d0029007e017836f1e32007400f8015033a01dc113401f805e0dbc0a080150062007c017836f033a55ec00d819d005a009c4ca8e8313b2098c138826d04d203ac2cb80d7199a0114234810904ba036c3dc8049007212643d1843f025100c60178f1906dd007e0038015026e067400e8077044e006c017836f033a2764038802f06de0674022957b005a009c13180eb003e126419f80da805f00bc037817b032e006c4ec813519aa00c40038011017a042416c802d004e1ee432484fb0006015c02980550bda13342a588650b3a02fc1b04031803600bc037813519aa05ec0cb80bd05b2005409b8e83006e496c042804124fe0a0c2a580b7198500be0bd8197000a089c08d802980ee0052006c5611f72023c01889cb0052003400040299f72334c39a802f1652005401680271396057c7f88655197e00a41a881430f86070c0608297026100be7dc8cd3139600bc018cebd19a100be006802b850e0002007c2ed001e15ea000c01b00ca00c4017802b00021dd407b8033104a033c2388465006a06a41f2805e806300ac000877501ee02a2017c02b00021dd407b819700ca11dc06d402b802a00ac000877501ee00cc09c8b61114e4a0c5b8805907ee045403487ef005e1a9cbc587ca805f00043ba80f70066209406a81a9021e009c242806a805700043ba80f7006620940158027002a013c06a81a880571154000877501ee00cc41280cf16c2229443a853709e600c4015801500b201cc06a80d301a206a400b805108a600d41ed806d016e045c08e8062805706f400a80010eea03dc0198b611146220c8c7810f0afe06a4028806a8003006c00080610021000600a8001005e00ac7dc80650d4e003c24181a9034a04dc1f3801c805f11547dc81bd0e6a019435389cf0c9206942418074805700d447a806480033ee42b0806500b61fbc2a181bd0e6a0054033802f0076000401586ef0e2601a4277812102a237d4019863f0c8e00d49f1802880573ee40de87350a86019c00a803b000200ac7c8806900fa158402d87ef06aa0ae201dc06508ea11ec23480350352052c1f28017278e064a015c4ff0e5e011ca80803b00565eea03ec12109de127c0338fb9037a1554019810f0272053c3f587ed109e1de418d83db02e200d40558ff480cf005403b801d00de019a030cfb90ac2018203ac057000501ce33d86a3088a06a2036c10f28b501ae60b803480d3006c6394067800a04da032c02d004d018e20484050b7a0d8ca254027855a009c0ce82cb0286063c18080e680bf005c22640278f4e039c00d805f18ee018c66786a3057a0584156875705ce338c29a89df2c5e149c3a384f3027252bc45188a7231e2f7c941817d2b6e033cb1d8453089e009c5d084d90722005c22a93092d4203242f881d680c70af40b082ad0eae0b9c00d8ce30a6a01d202fc2ad0eae0b9c00d8ce30a6a039c15e87492bc212c4667405d800e01aa02dc75110d9016627783b8804303dc0104057800e12e202ac0070b3d014e00384ce80a31204039404f891201ca025c3c500e501261df80728087184c039403f8c1a01ca01ec3bd00e500ee1e4807280730f34039403789f201ca01ac01b18dd00ce00d8b128063006c4d2402f8036269a014c1430c81009e1cd86a08043009c2b08021000a0d1400d8029005a0d14218800d09f6128c0cb80d905b21ee492d87490b5e10ec17a813f022500a627d927f008e010c28c854b237e02ec3878449000600b422f4021868a10c401385610cfe08842548417053a13eca608871005a0082013c007068a19fc3a19405263e014422140258036130c7f88c728047124c039400f891a01ca003c02d001e001c0118024800f001c007802e804b007cbde4007801e001c012801e800f001c012c5ed0009001e007800700520094bde8499085900963d9800f005200dc3078292801f009c0ae800f04c6098412f8265000e00a41258025093656ec0d586310b464872012c0250152157c4a5818d0556006626f8068801f008c014800f095e094c092400f813a1f7c0024007800e0574014800f04960064041800480335ef40ae849d00620064216403184ca098413194b70151009e0ae82110009001e0078007004e5ef40148023085a) (ReplayFast.packedGroup 2 0x207740054001801600540048007016a0014008806f000200343a780270c9211ec001801710d21bbc2f683b4801b0034004400180120004006c02d00310006000800b0a8e064c0074009803e005400e80b70a820fcc00081930016006c009800d1f7246ac22e83dd0022036c01180270012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39344 : (runProg 6 (evenMask 217) (s39344,get4 s39344 0) p39344).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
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
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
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
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6259 := (m.poolC false [15, 29] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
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
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h30 h64 h72 h76 h78 h87 h88 h91 h92 h96 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u123 := (R u124 (R u107 (R u91 Z3035 91) 107) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s39344 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3460,(R (R Z7355 u16 16) u92 92),(R u1 Z3 1)⟩,⟨(R u88 Z1016 88),Z4636,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1962,Z5483,Z1962,Z1962⟩,⟨(R Z2654 u60 60),(R Z6715 u16 16),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z177,Z3677,(R Z7492 u30 30),Z177⟩,⟨(R u88 (R u87 Z1231 87) 88),(R Z4834 u72 72),(R u88 (R u87 Z1231 87) 88),(R u88 (R u87 Z1231 87) 88)⟩,⟨Z2076,Z5719,Z2076,Z2076⟩,⟨Z2795,(R Z6862 u64 64),Z2795,Z2795⟩⟩,⟨⟨Z406,Z3884,(R Z7774 u30 30),Z406⟩,⟨(R Z1491 u30 30),Z5221,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z5818,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u124 Z2975 124),(R Z7021 u64 64),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z748 u16 16),Z4312,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1774,Z5348,Z1774,Z1774⟩,⟨Z2486,(R (R Z6259 u16 16) u30 30),Z2486,Z2486⟩,⟨Z3208,(R Z7238 u92 92),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3505,(R Z7377 u16 16),(R u65 Z29 65)⟩,⟨(R u87 Z1070 87),Z4702,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1985,Z5601,Z1985,Z1985⟩,⟨(R u49 Z2687 49),Z6757,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3756,(R Z7579 u30 30),(R u65 Z231 65)⟩,⟨Z1305,(R (R Z4863 u72 72) u96 96),Z1305,Z1305⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5741,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u87 Z2832 87),Z6902,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),(R (R Z4012 u72 72) u96 96),(R Z7791 u30 30),(R u14 (R u12 Z472 12) 14)⟩,⟨Z1517,Z5266,Z1517,Z1517⟩,⟨(R u109 Z2322 109),Z5858,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3089 124),(R Z7066 u16 16),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4465,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1833,(R Z5378 u96 96),Z1833,Z1833⟩,⟨(R u113 Z2512 113),Z6308,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3262 u123 123),(R Z7263 u30 30),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3587,(R Z7402 u30 30),(R u65 Z62 65)⟩,⟨Z1126,(R Z4778 u72 72),Z1126,Z1126⟩,⟨Z2020,Z5623,Z2020,Z2020⟩,⟨Z2745,Z6779,Z2745,Z2745⟩⟩,⟨⟨Z292,Z3800,(R Z7693 u92 92),Z292⟩,⟨Z1340,(R Z4885 u72 72),Z1340,Z1340⟩,⟨Z2206,(R Z5762 u96 96),Z2206,Z2206⟩,⟨Z2872,(R (R Z6931 u16 16) u64 64),Z2872,Z2872⟩⟩,⟨⟨(R u107 Z556 107),(R Z4216 u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1588,Z5288,Z1588,Z1588⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z6040 u16 16),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R u109 Z3139 109),(R Z7143 u30 30),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z924,(R Z4554 u96 96),Z924,Z924⟩,⟨Z1873,Z5410,Z1873,Z1873⟩,⟨(R u49 Z2530 49),Z6438,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3320,(R Z7303 u16 16),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3633,(R Z7453 u30 30),(R u65 Z116 65)⟩,⟨(R u88 (R u87 Z1176 87) 88),(R (R Z4803 u72 72) u96 96),(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨Z2055,Z5643,Z2055,Z2055⟩,⟨Z2772,Z6833,Z2772,Z2772⟩⟩,⟨⟨Z341,Z3847,(R (R Z7735 u30 30) u92 92),Z341⟩,⟨(R u91 Z1400 91),Z5199,(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨(R u107 Z2235 107),(R Z5782 u96 96),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2893,(R (R Z6992 u30 30) u92 92),Z2893,Z2893⟩⟩,⟨⟨(R u45 Z634 45),Z4246,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1678,Z5316,Z1678,Z1678⟩,⟨Z2435,(R Z6198 u30 30),Z2435,Z2435⟩,⟨Z3188,(R Z7182 u16 16),Z3188,Z3188⟩⟩,⟨⟨(R u91 Z970 91),(R Z4576 u96 96),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u45 Z1905 45),Z5462,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2600,(R Z6580 u30 30),Z2600,Z2600⟩,⟨Z3394,(R Z7325 u16 16),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3465,(R (R Z7360 u16 16) u92 92),(R u1 Z8 1)⟩,⟨Z1025,Z4656,Z1025,Z1025⟩,⟨Z1967,Z5492,Z1967,Z1967⟩,⟨Z2664,Z6724,Z2664,Z2664⟩⟩,⟨⟨(R Z190 u72 72),Z3684,(R Z7527 u92 92),(R Z190 u72 72)⟩,⟨Z1273,(R Z4850 u72 72),Z1273,Z1273⟩,⟨Z2081,Z5724,Z2081,Z2081⟩,⟨(R Z2810 u23 23),Z6869,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u65 Z434 65),(R Z3981 u72 72),(R Z7778 u30 30),(R u65 Z434 65)⟩,⟨Z1496,Z5241,Z1496,Z1496⟩,⟨(R u45 Z2309 45),Z5824,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u124 Z2983 124),(R Z7033 u64 64),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z758,Z4426,Z758,Z758⟩,⟨Z1779,Z5364,Z1779,Z1779⟩,⟨(R u49 Z2495 49),(R Z6268 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3229,(R Z7247 u64 64),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3519,(R (R Z7382 u16 16) u64 64),(R u65 Z34 65)⟩,⟨(R u87 Z1083 87),Z4716,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1989,Z5606,Z1989,Z1989⟩,⟨(R u49 Z2700 49),(R Z6764 u16 16),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z244,Z3761,(R Z7592 u92 92),Z244⟩,⟨Z1311,(R Z4868 u72 72),Z1311,Z1311⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5746,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2841,(R Z6916 u64 64),Z2841,Z2841⟩⟩,⟨⟨Z505,(R Z4028 u72 72),(R (R Z7796 u30 30) u64 64),Z505⟩,⟨Z1554,(R Z5270 u96 96),Z1554,Z1554⟩,⟨(R u109 Z2326 109),Z5865,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 (R Z3099 u123 123) 124),(R Z7086 u30 30),(R u124 (R Z3099 u123 123) 124),(R u124 (R Z3099 u123 123) 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4516 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1851,Z5384,Z1851,Z1851⟩,⟨(R u113 Z2517 113),(R Z6316 u30 30),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3293,Z7288,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3596,(R Z7413 u92 92),(R u65 Z66 65)⟩,⟨Z1130,(R Z4783 u72 72),Z1130,Z1130⟩,⟨Z2041,Z5628,Z2041,Z2041⟩,⟨Z2749,Z6787,Z2749,Z2749⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3818,(R Z7698 u30 30),(R (R Z297 u72 72) u78 78)⟩,⟨Z1350,(R Z4892 u72 72),Z1350,Z1350⟩,⟨(R u43 Z2216 43),(R Z5767 u96 96),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u88 Z2876 88),Z6939,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u12 Z579 12),Z4224,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u91 Z1611 91),Z5296,(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨(R u109 Z2358 109),Z6074,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 Z3147 109),Z7160,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z930,(R Z4560 u96 96),Z930,Z930⟩,⟨Z1879,Z5417,Z1879,Z1879⟩,⟨(R u113 Z2550 113),(R Z6496 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3327,(R Z7307 u16 16),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3641,(R Z7457 u30 30),(R u65 Z127 65)⟩,⟨(R u88 (R u87 Z1180 87) 88),(R Z4807 u72 72),(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨Z2059,Z5649,Z2059,Z2059⟩,⟨Z2778,(R Z6843 u92 92),Z2778,Z2778⟩⟩,⟨⟨(R u87 Z345 87),Z3866,(R (R Z7739 u30 30) u92 92),(R u87 Z345 87)⟩,⟨(R (R (R u91 Z1410 91) u92 92) u123 123),Z5204,(R (R (R u91 Z1410 91) u92 92) u123 123),(R (R (R u91 Z1410 91) u92 92) u123 123)⟩,⟨Z2242,Z5791,Z2242,Z2242⟩,⟨(R u113 Z2928 113),(R Z6998 u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 Z663 109),Z4251,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5320,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6230 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3195,(R Z7186 u16 16),Z3195,Z3195⟩⟩,⟨⟨Z989,(R Z4588 u96 96),Z989,Z989⟩,⟨(R u109 Z1925 109),(R Z5466 u96 96),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2613 113),(R Z6594 u30 30),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3403,(R Z7329 u16 16),Z3403,Z3403⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3491,(R (R Z7364 u16 16) u30 30),(R u65 Z21 65)⟩,⟨(R u88 Z1034 88),Z4676,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1973,Z5498,Z1973,Z1973⟩,⟨Z2670,(R Z6732 u16 16),Z2670,Z2670⟩⟩,⟨⟨Z194,Z3707,(R Z7533 u30 30),Z194⟩,⟨Z1279,(R Z4854 u72 72),Z1279,Z1279⟩,⟨Z2089,Z5730,Z2089,Z2089⟩,⟨Z2818,(R Z6873 u64 64),Z2818,Z2818⟩⟩,⟨⟨(R u65 Z449 65),(R Z3988 u72 72),(R Z7783 u30 30),(R u65 Z449 65)⟩,⟨Z1500,Z5246,Z1500,Z1500⟩,⟨(R u109 Z2313 109),Z5831,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z2987 124),(R Z7053 u16 16),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z776,Z4444,Z776,Z776⟩,⟨Z1784,Z5369,Z1784,Z1784⟩,⟨(R u49 Z2503 49),(R Z6280 u16 16),(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨(R Z3236 u64 64),(R Z7255 u92 92),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3525,(R Z7390 u16 16),(R u1 Z38 1)⟩,⟨Z1101,Z4732,Z1101,Z1101⟩,⟨Z1993,(R Z5610 u96 96),Z1993,Z1993⟩,⟨(R u113 Z2714 113),(R (R Z6769 u16 16) u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z251,Z3765,(R Z7598 u30 30),Z251⟩,⟨Z1321,(R Z4876 u72 72),Z1321,Z1321⟩,⟨Z2177,(R Z5753 u96 96),Z2177,Z2177⟩,⟨(R Z2861 u64 64),(R (R Z6922 u16 16) u92 92),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z510 u78 78),Z4196,(R Z7839 u64 64),(R Z510 u78 78)⟩,⟨(R (R Z1568 u78 78) u96 96),(R Z5275 u96 96),(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,⟨(R u45 Z2330 45),(R Z5968 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 (R (R Z3103 u92 92) u123 123) 124),Z7126,(R u124 (R (R Z3103 u92 92) u123 123) 124),(R u124 (R (R Z3103 u92 92) u123 123) 124)⟩⟩,⟨⟨Z894,Z4530,Z894,Z894⟩,⟨Z1859,Z5392,Z1859,Z1859⟩,⟨Z2522,(R Z6366 u30 30),Z2522,Z2522⟩,⟨(R u124 Z3301 124),(R Z7294 u16 16),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3614,(R Z7435 u30 30),(R u65 Z70 65)⟩,⟨(R u88 Z1135 88),(R (R Z4789 u72 72) u96 96),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z2047,Z5633,Z2047,Z2047⟩,⟨Z2759,(R Z6797 u30 30),Z2759,Z2759⟩⟩,⟨⟨Z302,Z3827,(R (R Z7704 u30 30) u64 64),Z302⟩,⟨(R Z1354 u92 92),(R Z4897 u72 72),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u43 Z2223 43),(R Z5772 u96 96),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2880,(R Z6950 u30 30),Z2880,Z2880⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4231,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u91 (R u87 Z1615 87) 91),Z5302,(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6098 u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3158,(R Z7173 u16 16),Z3158,Z3158⟩⟩,⟨⟨Z934,(R Z4566 u96 96),Z934,Z934⟩,⟨Z1885,Z5437,Z1885,Z1885⟩,⟨(R u113 Z2554 113),(R (R Z6534 u30 30) u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3351,(R Z7313 u16 16),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3656,Z7468,(R u12 Z146 12)⟩,⟨(R u88 (R u87 Z1184 87) 88),(R Z4812 u72 72),(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨Z2063,(R Z5710 u96 96),Z2063,Z2063⟩,⟨Z2782,(R Z6849 u30 30),Z2782,Z2782⟩⟩,⟨⟨Z357,Z3875,(R Z7759 u92 92),Z357⟩,⟨(R u12 Z1425 12),Z5211,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u43 Z2247 43),Z5803,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2952,(R Z7003 u30 30),Z2952,Z2952⟩⟩,⟨⟨(R (R u14 Z693 14) u16 16),Z4263,(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨Z1754,Z5325,Z1754,Z1754⟩,⟨Z2478,(R Z6242 u16 16),Z2478,Z2478⟩,⟨Z3200,(R Z7193 u30 30),Z3200,Z3200⟩⟩,⟨⟨Z997,Z4604,Z997,Z997⟩,⟨Z1939,(R Z5471 u96 96),Z1939,Z1939⟩,⟨Z2628,Z6630,Z2628,Z2628⟩,⟨Z3436,(R (R Z7344 u16 16) u30 30),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3498,(R (R Z7368 u16 16) u30 30),(R u65 Z25 65)⟩,⟨(R Z1064 u23 23),Z4690,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1981,Z5505,Z1981,Z1981⟩,⟨(R u124 Z2674 124),(R Z6748 u16 16),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u65 Z221 65),Z3715,(R Z7537 u30 30),(R u65 Z221 65)⟩,⟨Z1286,(R (R Z4859 u72 72) u96 96),Z1286,Z1286⟩,⟨(R Z2099 u72 72),Z5734,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R u87 Z2823 87),(R Z6892 u30 30),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u12 Z463 12),(R Z4005 u72 72),(R Z7787 u30 30),(R u12 Z463 12)⟩,⟨Z1513,Z5261,Z1513,Z1513⟩,⟨(R u109 Z2317 109),Z5845,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2991,(R Z7061 u16 16),Z2991,Z2991⟩⟩,⟨⟨(R (R (R Z827 u72 72) u78 78) u96 96),Z4448,(R (R (R Z827 u72 72) u78 78) u96 96),(R (R (R Z827 u72 72) u78 78) u96 96)⟩,⟨(R u107 Z1819 107),(R Z5374 u96 96),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2508 113),(R (R Z6290 u16 16) u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3252,(R Z7259 u30 30),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3559,(R (R Z7394 u16 16) u64 64),(R u1 Z42 1)⟩,⟨(R u88 Z1122 88),(R Z4773 u72 72),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2006,(R Z5615 u96 96),Z2006,Z2006⟩,⟨(R u113 Z2725 113),(R Z6774 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z263,Z3787,(R Z7602 u30 30),Z263⟩,⟨(R Z1330 u30 30),(R Z4881 u72 72),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2202,(R Z5757 u96 96),Z2202,Z2202⟩,⟨Z2867,(R Z6927 u16 16),Z2867,Z2867⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),Z4210,(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨Z1572,Z5283,Z1572,Z1572⟩,⟨(R u45 Z2334 45),Z6006,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u45 Z3115 45),(R Z7139 u30 30),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z907,Z4540,Z907,Z907⟩,⟨Z1864,Z5403,Z1864,Z1864⟩,⟨(R u49 Z2526 49),(R Z6414 u30 30),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3314 u96 96),(R Z7299 u16 16),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3618,(R Z7448 u92 92),(R u1 Z89 1)⟩,⟨Z1140,(R Z4797 u72 72),Z1140,Z1140⟩,⟨Z2051,Z5638,Z2051,Z2051⟩,⟨Z2768,(R Z6808 u92 92),Z2768,Z2768⟩⟩,⟨⟨(R Z321 u23 23),Z3831,Z7730,(R Z321 u23 23)⟩,⟨Z1358,Z5193,Z1358,Z1358⟩,⟨(R u107 Z2228 107),(R Z5777 u96 96),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u88 Z2884 88),(R Z6970 u64 64),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z4235,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R (R (R Z1646 u16 16) u24 24) u30 30),Z5308,(R (R (R Z1646 u16 16) u24 24) u30 30),(R (R (R Z1646 u16 16) u24 24) u30 30)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6136 u30 30),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R Z7178 u16 16) u92 92),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R Z959 u23 23),(R Z4570 u96 96),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1889,Z5455,Z1889,Z1889⟩,⟨(R u113 Z2558 113),(R Z6564 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3388,(R (R Z7319 u16 16) u64 64),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3671,Z7483,(R u12 Z159 12)⟩,⟨(R u87 Z1193 87),(R Z4830 u72 72),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2067,(R Z5715 u96 96),Z2067,Z2067⟩,⟨Z2786,(R Z6853 u30 30),Z2786,Z2786⟩⟩,⟨⟨(R Z375 u16 16),Z3879,(R Z7769 u30 30),(R Z375 u16 16)⟩,⟨Z1466,Z5216,Z1466,Z1466⟩,⟨(R u107 Z2270 107),Z5810,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z2970 u60 60),(R Z7007 u30 30),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u30 30),Z4280,(R (R (R u14 Z697 14) u16 16) u30 30),(R (R (R u14 Z697 14) u16 16) u30 30)⟩,⟨Z1769,Z5344,Z1769,Z1769⟩,⟨Z2482,(R (R Z6254 u16 16) u92 92),Z2482,Z2482⟩,⟨Z3204,(R Z7206 u30 30),Z3204,Z3204⟩⟩,⟨⟨Z1004,Z4624,Z1004,Z1004⟩,⟨Z1953,Z5479,Z1953,Z1953⟩,⟨(R Z2650 u60 60),Z6658,(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3454,(R Z7351 u16 16),Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3462,(R (R Z7356 u16 16) u92 92),(R u1 Z4 1)⟩,⟨Z1018,Z4644,Z1018,Z1018⟩,⟨Z1964,Z5484,Z1964,Z1964⟩,⟨(R u124 Z2659 124),(R Z6721 u92 92),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z183,Z3680,(R Z7513 u30 30),Z183⟩,⟨(R u88 (R u87 Z1234 87) 88),(R Z4836 u72 72),(R u88 (R u87 Z1234 87) 88),(R u88 (R u87 Z1234 87) 88)⟩,⟨Z2077,Z5720,Z2077,Z2077⟩,⟨Z2801,Z6863,Z2801,Z2801⟩⟩,⟨⟨(R u1 Z408 1),Z3885,(R (R Z7775 u30 30) u64 64),(R u1 Z408 1)⟩,⟨Z1492,Z5236,Z1492,Z1492⟩,⟨(R u45 Z2299 45),Z5819,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z2976 124),Z7023,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4330 u96 96),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1775,Z5350,Z1775,Z1775⟩,⟨(R u49 Z2490 49),(R (R Z6260 u16 16) u30 30),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3209,(R Z7239 u30 30),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3506,(R Z7378 u16 16),(R u65 Z30 65)⟩,⟨(R u87 Z1072 87),Z4704,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1986,Z5602,Z1986,Z1986⟩,⟨(R u49 Z2688 49),Z6758,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3758,Z7586,(R u65 Z232 65)⟩,⟨Z1307,(R (R Z4864 u72 72) u96 96),Z1307,Z1307⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5742,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u87 Z2833 87),(R Z6907 u92 92),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u12 Z475 12),(R Z4016 u72 72),(R Z7792 u30 30),(R u12 Z475 12)⟩,⟨Z1518,Z5267,Z1518,Z1518⟩,⟨(R u109 Z2323 109),Z5859,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3090 124),(R (R Z7067 u16 16) u64 64),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4467,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1837,(R Z5380 u96 96),Z1837,Z1837⟩,⟨(R u113 Z2513 113),(R Z6310 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3263 u123 123),(R (R Z7264 u30 30) u64 64),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3589,Z7406,(R u65 Z63 65)⟩,⟨Z1127,(R Z4779 u72 72),Z1127,Z1127⟩,⟨Z2021,Z5624,Z2021,Z2021⟩,⟨Z2746,(R Z6783 u92 92),Z2746,Z2746⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3810,(R Z7695 u92 92),(R (R Z294 u72 72) u78 78)⟩,⟨Z1341,(R Z4887 u72 72),Z1341,Z1341⟩,⟨(R u43 Z2212 43),(R Z5763 u96 96),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u88 Z2873 88),Z6935,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u107 (R u91 Z557 91) 107),Z4217,(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨(R (R Z1598 u23 23) u27 27),Z5290,(R (R Z1598 u23 23) u27 27),(R (R Z1598 u23 23) u27 27)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6058,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R u109 Z3141 109),(R (R Z7144 u30 30) u64 64),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z926,(R Z4556 u96 96),Z926,Z926⟩,⟨Z1875,Z5411,Z1875,Z1875⟩,⟨(R u49 Z2531 49),Z6442,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3321,(R Z7304 u16 16),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3635,(R Z7454 u30 30),(R u65 Z117 65)⟩,⟨(R u88 (R u87 Z1177 87) 88),(R Z4804 u72 72),(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨Z2056,Z5645,Z2056,Z2056⟩,⟨Z2774,Z6837,Z2774,Z2774⟩⟩,⟨⟨(R u87 Z342 87),Z3849,(R (R Z7736 u30 30) u92 92),(R u87 Z342 87)⟩,⟨(R u91 Z1403 91),Z5200,(R u91 Z1403 91),(R u91 Z1403 91)⟩,⟨(R u107 Z2237 107),(R Z5784 u96 96),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u49 Z2902 49),(R Z6994 u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u109 Z657 109),Z4248,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5317 u96 96),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2456 u64 64),(R Z6200 u30 30),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3189,(R Z7183 u16 16),Z3189,Z3189⟩⟩,⟨⟨(R u91 Z971 91),(R Z4582 u96 96),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1913,Z5463,Z1913,Z1913⟩,⟨(R u113 Z2602 113),(R Z6586 u30 30),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3395,(R Z7326 u16 16),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3467,(R (R (R Z7361 u16 16) u64 64) u92 92),(R u1 Z18 1)⟩,⟨(R u88 Z1027 88),Z4666,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1969,Z5494,Z1969,Z1969⟩,⟨(R u124 Z2665 124),Z6725,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R Z191 u76 76),Z3686,(R (R Z7530 u64 64) u92 92),(R Z191 u76 76)⟩,⟨(R Z1275 u27 27),(R Z4851 u72 72),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨Z2083,Z5726,Z2083,Z2083⟩,⟨Z2815,Z6870,Z2815,Z2815⟩⟩,⟨⟨(R u65 Z437 65),(R Z3982 u72 72),(R Z7779 u30 30),(R u65 Z437 65)⟩,⟨Z1497,Z5242,Z1497,Z1497⟩,⟨(R u45 Z2310 45),Z5826,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u124 Z2984 124),(R Z7035 u64 64),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z773,Z4428,Z773,Z773⟩,⟨Z1780,Z5365,Z1780,Z1780⟩,⟨(R u49 Z2496 49),(R Z6272 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3232 u64 64),(R (R Z7248 u30 30) u92 92),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3521,(R Z7384 u16 16),Z35⟩,⟨(R u87 Z1084 87),Z4718,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1990,Z5607,Z1990,Z1990⟩,⟨(R u113 Z2708 113),(R Z6765 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z247,Z3762,(R Z7593 u92 92),Z247⟩,⟨Z1315,(R Z4870 u72 72),Z1315,Z1315⟩,⟨Z2155,Z5748,Z2155,Z2155⟩,⟨Z2843,(R Z6917 u16 16),Z2843,Z2843⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z4036 u72 72),Z7819,(R (R Z506 u76 76) u78 78)⟩,⟨Z1563,(R Z5271 u96 96),Z1563,Z1563⟩,⟨(R u109 Z2327 109),Z5868,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u124 (R (R Z3100 u92 92) u123 123) 124),(R Z7098 u30 30),(R u124 (R (R Z3100 u92 92) u123 123) 124),(R u124 (R (R Z3100 u92 92) u123 123) 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4520,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1853,Z5385,Z1853,Z1853⟩,⟨(R u113 Z2518 113),Z6342,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u124 Z3295 124),(R Z7289 u64 64),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3608,(R Z7414 u30 30),(R u65 Z67 65)⟩,⟨(R u88 Z1132 88),(R Z4784 u72 72),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z2043,Z5630,Z2043,Z2043⟩,⟨Z2750,Z6788,Z2750,Z2750⟩⟩,⟨⟨(R Z298 u78 78),Z3823,(R Z7700 u30 30),(R Z298 u78 78)⟩,⟨Z1351,(R Z4893 u72 72),Z1351,Z1351⟩,⟨(R u43 Z2217 43),(R Z5768 u96 96),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2877,Z6944,Z2877,Z2877⟩⟩,⟨⟨(R u12 Z581 12),Z4228,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u87 Z1612 87),Z5298,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2360 109),Z6078,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u109 Z3150 109),(R Z7162 u64 64),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z931,(R Z4562 u96 96),Z931,Z931⟩,⟨Z1880,Z5432,Z1880,Z1880⟩,⟨(R u113 Z2551 113),Z6518,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3328,(R Z7309 u16 16),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3652,(R Z7458 u30 30),(R u65 Z130 65)⟩,⟨(R u88 (R u87 Z1181 87) 88),(R Z4808 u72 72),(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨Z2060,Z5652,Z2060,Z2060⟩,⟨Z2779,(R Z6844 u92 92),Z2779,Z2779⟩⟩,⟨⟨(R u87 Z346 87),Z3868,(R (R (R Z7740 u30 30) u64 64) u92 92),(R u87 Z346 87)⟩,⟨(R (R (R u91 Z1411 91) u92 92) u123 123),Z5206,(R (R (R u91 Z1411 91) u92 92) u123 123),(R (R (R u91 Z1411 91) u92 92) u123 123)⟩,⟨(R u43 Z2243 43),Z5795,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u113 Z2937 113),(R Z6999 u92 92),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u109 Z664 109),Z4252,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5321,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2475,(R Z6234 u16 16),Z2475,Z2475⟩,⟨Z3197,(R (R Z7187 u16 16) u64 64),Z3197,Z3197⟩⟩,⟨⟨Z991,Z4592,Z991,Z991⟩,⟨(R u109 Z1930 109),(R Z5467 u96 96),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2614 113),(R (R Z6598 u30 30) u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3432,(R Z7330 u16 16),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3493,(R (R Z7365 u16 16) u30 30),(R u65 Z22 65)⟩,⟨(R Z1039 u92 92),Z4680,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1975,Z5501,Z1975,Z1975⟩,⟨(R u124 Z2671 124),(R Z6739 u30 30),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u1 Z195 1),Z3708,(R Z7534 u30 30),(R u1 Z195 1)⟩,⟨(R u91 Z1281 91),(R Z4855 u72 72),(R u91 Z1281 91),(R u91 Z1281 91)⟩,⟨Z2092,Z5731,Z2092,Z2092⟩,⟨(R u87 Z2820 87),(R Z6882 u64 64),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z455,(R Z3992 u72 72),(R Z7784 u30 30),Z455⟩,⟨Z1503,(R Z5258 u96 96),Z1503,Z1503⟩,⟨(R u109 Z2314 109),Z5837,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z2988 124),(R Z7054 u16 16),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R (R (R (R Z824 u72 72) u76 76) u78 78) u96 96),Z4445,(R (R (R (R Z824 u72 72) u76 76) u78 78) u96 96),(R (R (R (R Z824 u72 72) u76 76) u78 78) u96 96)⟩,⟨(R u43 Z1789 43),Z5371,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2505 49),(R Z6284 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3237,(R (R Z7256 u64 64) u92 92),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3553,(R (R Z7391 u16 16) u64 64),(R u1 Z39 1)⟩,⟨Z1102,(R Z4768 u72 72),Z1102,Z1102⟩,⟨Z1994,(R Z5611 u96 96),Z1994,Z1994⟩,⟨(R u113 Z2718 113),(R (R Z6770 u16 16) u30 30),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u14 Z258 14),Z3767,(R Z7599 u30 30),(R u14 Z258 14)⟩,⟨Z1322,(R Z4877 u72 72),Z1322,Z1322⟩,⟨Z2178,(R Z5754 u96 96),Z2178,Z2178⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z6923 u16 16) u30 30),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4202,(R Z7841 u64 64),(R (R Z511 u76 76) u78 78)⟩,⟨(R (R Z1569 u78 78) u96 96),(R Z5276 u96 96),(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,⟨(R u45 Z2331 45),Z5978,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3105,(R (R Z7128 u30 30) u92 92),Z3105,Z3105⟩⟩,⟨⟨Z904,Z4532,Z904,Z904⟩,⟨Z1861,Z5395,Z1861,Z1861⟩,⟨(R u49 Z2523 49),(R Z6368 u30 30),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u124 Z3302 124),(R Z7296 u16 16),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3615,Z7442,(R u65 Z71 65)⟩,⟨(R u88 Z1136 88),(R Z4791 u72 72),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z2048,Z5634,Z2048,Z2048⟩,⟨Z2762,Z6800,Z2762,Z2762⟩⟩,⟨⟨Z305,Z3828,Z7716,Z305⟩,⟨(R Z1355 u92 92),(R Z4899 u72 72),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u43 Z2224 43),(R Z5773 u96 96),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u88 Z2881 88),(R Z6958 u64 64),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4232,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u91 (R u87 Z1616 87) 91),Z5303,(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6108 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3179 u64 64),(R Z7174 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z936,(R Z4567 u96 96),Z936,Z936⟩,⟨Z1886,Z5441,Z1886,Z1886⟩,⟨(R u113 Z2555 113),(R (R Z6536 u30 30) u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3357,(R Z7315 u16 16),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z147,Z3658,(R Z7473 u64 64),Z147⟩,⟨(R u87 Z1186 87),(R Z4827 u72 72),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2064,(R Z5711 u96 96),Z2064,Z2064⟩,⟨Z2783,(R Z6850 u30 30),Z2783,Z2783⟩⟩,⟨⟨Z360,Z3876,(R Z7763 u92 92),Z360⟩,⟨(R u12 Z1427 12),(R Z5212 u96 96),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u43 (R u12 Z2249 12) 43),Z5805,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨Z2963,(R Z7004 u30 30),Z2963,Z2963⟩⟩,⟨⟨(R (R (R u14 Z694 14) u16 16) u30 30),Z4272,(R (R (R u14 Z694 14) u16 16) u30 30),(R (R (R u14 Z694 14) u16 16) u30 30)⟩,⟨Z1755,Z5326,Z1755,Z1755⟩,⟨Z2479,(R Z6244 u16 16),Z2479,Z2479⟩,⟨Z3201,Z7195,Z3201,Z3201⟩⟩,⟨⟨Z998,Z4608,Z998,Z998⟩,⟨Z1943,(R Z5472 u96 96),Z1943,Z1943⟩,⟨Z2640,Z6638,Z2640,Z2640⟩,⟨Z3439,(R Z7346 u16 16),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3500,(R (R (R Z7369 u16 16) u30 30) u64 64),(R u65 Z26 65)⟩,⟨(R Z1065 u23 23),Z4691,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1982,Z5508,Z1982,Z1982⟩,⟨Z2677,Z6749,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z225 65),Z3733,(R (R Z7538 u30 30) u64 64),(R u65 Z225 65)⟩,⟨Z1287,(R (R Z4860 u72 72) u96 96),Z1287,Z1287⟩,⟨(R Z2100 u72 72),Z5737,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R u87 Z2828 87),Z6897,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z469,(R Z4007 u72 72),(R Z7788 u30 30),Z469⟩,⟨Z1514,Z5262,Z1514,Z1514⟩,⟨(R u109 Z2319 109),Z5848,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2997,(R Z7062 u16 16),Z2997,Z2997⟩⟩,⟨⟨(R (R (R Z828 u72 72) u76 76) u96 96),Z4452,(R (R (R Z828 u72 72) u76 76) u96 96),(R (R (R Z828 u72 72) u76 76) u96 96)⟩,⟨(R u107 Z1827 107),(R Z5375 u96 96),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2509 113),(R (R Z6292 u16 16) u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3258 u123 123),(R Z7260 u30 30),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3561,(R Z7395 u16 16),(R u1 Z43 1)⟩,⟨(R u88 Z1123 88),(R (R Z4774 u72 72) u96 96),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z2012,(R Z5616 u96 96),Z2012,Z2012⟩,⟨(R u113 Z2726 113),(R Z6775 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u14 Z267 14),Z3793,(R Z7603 u30 30),(R u14 Z267 14)⟩,⟨(R Z1333 u30 30),(R Z4882 u72 72),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨Z2203,(R Z5759 u96 96),Z2203,Z2203⟩,⟨Z2869,(R Z6928 u16 16),Z2869,Z2869⟩⟩,⟨⟨(R u43 (R u12 Z521 12) 43),Z4211,(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨Z1575,Z5284,Z1575,Z1575⟩,⟨(R u45 Z2335 45),Z6008,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u45 Z3121 45),(R Z7140 u30 30),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z908,Z4546,Z908,Z908⟩,⟨Z1866,Z5404,Z1866,Z1866⟩,⟨(R u49 Z2527 49),(R Z6416 u30 30),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3317,(R Z7300 u16 16),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3619,(R Z7449 u92 92),(R u1 Z91 1)⟩,⟨Z1141,(R Z4798 u72 72),Z1141,Z1141⟩,⟨Z2052,Z5639,Z2052,Z2052⟩,⟨Z2769,(R Z6809 u30 30),Z2769,Z2769⟩⟩,⟨⟨(R Z323 u23 23),Z3832,(R Z7732 u64 64),(R Z323 u23 23)⟩,⟨(R Z1359 u92 92),Z5195,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u107 Z2230 107),(R Z5778 u96 96),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u88 Z2885 88),(R Z6982 u92 92),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u45 (R u14 Z625 14) 45),Z4236,(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5309,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6170 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R Z7179 u16 16) u30 30),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R Z960 u27 27),(R Z4571 u96 96),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1890,Z5456,Z1890,Z1890⟩,⟨(R u49 Z2576 49),(R Z6574 u30 30),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3390,(R Z7321 u16 16),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z160,Z3672,(R Z7485 u64 64),Z160⟩,⟨(R u87 Z1194 87),(R Z4831 u72 72),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2068,(R Z5716 u96 96),Z2068,Z2068⟩,⟨Z2787,(R Z6854 u30 30),Z2787,Z2787⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3880,(R Z7770 u30 30),(R (R Z377 u16 16) u24 24)⟩,⟨Z1477,Z5217,Z1477,Z1477⟩,⟨(R u124 (R u107 Z2271 107) 124),Z5813,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z2971,(R (R Z7008 u30 30) u64 64),Z2971,Z2971⟩⟩,⟨⟨Z724,Z4288,Z724,Z724⟩,⟨Z1770,Z5345,Z1770,Z1770⟩,⟨Z2483,(R (R Z6256 u16 16) u92 92),Z2483,Z2483⟩,⟨Z3205,(R Z7217 u92 92),Z3205,Z3205⟩⟩,⟨⟨Z1005,Z4626,Z1005,Z1005⟩,⟨Z1955,Z5480,Z1955,Z1955⟩,⟨Z2651,Z6694,Z2651,Z2651⟩,⟨Z3455,(R (R Z7352 u16 16) u64 64),Z3455,Z3455⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3463,(R (R Z7357 u16 16) u92 92),(R u1 Z5 1)⟩,⟨(R u88 Z1021 88),Z4648,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1965,Z5486,Z1965,Z1965⟩,⟨(R u124 Z2662 124),(R Z6722 u30 30),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3682,(R (R Z7522 u30 30) u92 92),(R (R Z188 u72 72) u76 76)⟩,⟨(R (R u88 (R Z1253 u72 72) 88) u96 96),(R Z4837 u72 72),(R (R u88 (R Z1253 u72 72) 88) u96 96),(R (R u88 (R Z1253 u72 72) 88) u96 96)⟩,⟨Z2078,Z5721,Z2078,Z2078⟩,⟨Z2804,Z6867,Z2804,Z2804⟩⟩,⟨⟨(R u1 Z414 1),Z3886,(R Z7776 u30 30),(R u1 Z414 1)⟩,⟨Z1493,(R Z5237 u96 96),Z1493,Z1493⟩,⟨(R u45 Z2300 45),Z5821,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2978,(R Z7026 u64 64),Z2978,Z2978⟩⟩,⟨⟨Z752,(R Z4332 u96 96),Z752,Z752⟩,⟨Z1776,Z5351,Z1776,Z1776⟩,⟨(R u49 Z2491 49),(R Z6264 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3210,Z7244,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3510,(R Z7379 u16 16),(R u65 Z31 65)⟩,⟨Z1077,Z4706,Z1077,Z1077⟩,⟨Z1987,Z5603,Z1987,Z1987⟩,⟨(R u49 Z2693 49),Z6760,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3759,(R (R Z7588 u30 30) u92 92),(R u65 Z237 65)⟩,⟨Z1309,(R (R Z4866 u72 72) u96 96),Z1309,Z1309⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5743,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2834,(R Z6908 u30 30),Z2834,Z2834⟩⟩,⟨⟨(R u14 Z478 14),(R Z4020 u72 72),(R (R Z7793 u30 30) u64 64),(R u14 Z478 14)⟩,⟨Z1550,(R Z5268 u96 96),Z1550,Z1550⟩,⟨(R u109 Z2324 109),Z5862,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3092 124),(R Z7073 u30 30),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4513 u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1849,(R Z5381 u96 96),Z1849,Z1849⟩,⟨(R u113 Z2515 113),(R Z6312 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u124 Z3291 124),(R Z7271 u64 64),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3591,(R Z7410 u64 64),(R u65 Z64 65)⟩,⟨Z1128,(R Z4780 u72 72),Z1128,Z1128⟩,⟨Z2022,Z5626,Z2022,Z2022⟩,⟨Z2747,(R Z6784 u30 30),Z2747,Z2747⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3813,(R (R Z7696 u64 64) u92 92),(R (R Z295 u72 72) u78 78)⟩,⟨Z1342,(R Z4889 u72 72),Z1342,Z1342⟩,⟨(R u43 Z2213 43),(R Z5764 u96 96),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2874,(R Z6936 u92 92),Z2874,Z2874⟩⟩,⟨⟨(R u107 (R u91 Z558 91) 107),Z4219,(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨(R u91 (R u87 Z1609 87) 91),Z5291,(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,⟨(R u109 Z2356 109),(R Z6066 u30 30),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 Z3143 109),(R Z7157 u64 64),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z927,(R Z4557 u96 96),Z927,Z927⟩,⟨Z1876,Z5413,Z1876,Z1876⟩,⟨(R u49 Z2532 49),(R Z6446 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3322,(R Z7305 u16 16),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3637,(R Z7455 u30 30),(R u65 Z118 65)⟩,⟨(R u88 (R u87 Z1178 87) 88),(R Z4805 u72 72),(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨Z2057,Z5646,Z2057,Z2057⟩,⟨Z2775,(R (R Z6839 u30 30) u92 92),Z2775,Z2775⟩⟩,⟨⟨(R u87 Z343 87),Z3854,(R (R Z7737 u30 30) u92 92),(R u87 Z343 87)⟩,⟨(R (R (R u91 Z1408 91) u92 92) u123 123),Z5202,(R (R (R u91 Z1408 91) u92 92) u123 123),(R (R (R u91 Z1408 91) u92 92) u123 123)⟩,⟨(R u107 Z2239 107),(R Z5785 u96 96),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u49 Z2908 49),(R Z6996 u92 92),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u109 Z659 109),Z4249,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5318,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R Z2457 u16 16),Z6210,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3191,(R Z7184 u16 16),Z3191,Z3191⟩⟩,⟨⟨(R u91 (R u87 Z979 87) 91),(R Z4584 u96 96),(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨(R u109 Z1918 109),(R Z5464 u96 96),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2604 113),(R Z6588 u30 30),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3397,(R Z7327 u16 16),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3488,(R (R Z7362 u16 16) u30 30),(R u65 Z19 65)⟩,⟨(R u88 Z1028 88),Z4668,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1970,Z5495,Z1970,Z1970⟩,⟨(R u124 Z2668 124),Z6727,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3688,(R Z7531 u30 30),(R (R Z192 u72 72) u76 76)⟩,⟨(R Z1276 u27 27),(R Z4852 u72 72),(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨Z2086,Z5727,Z2086,Z2086⟩,⟨Z2816,Z6871,Z2816,Z2816⟩⟩,⟨⟨(R u65 Z440 65),(R Z3983 u72 72),(R (R Z7781 u30 30) u64 64),(R u65 Z440 65)⟩,⟨Z1498,Z5243,Z1498,Z1498⟩,⟨(R u45 Z2311 45),Z5827,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u124 Z2985 124),(R Z7037 u16 16),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z774,(R Z4430 u96 96),Z774,Z774⟩,⟨Z1781,Z5367,Z1781,Z1781⟩,⟨(R u49 Z2499 49),(R Z6276 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R Z3234 u64 64),(R Z7251 u92 92),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3522,(R Z7386 u16 16),(R u1 Z36 1)⟩,⟨Z1093,Z4720,Z1093,Z1093⟩,⟨Z1991,(R Z5608 u96 96),Z1991,Z1991⟩,⟨(R u113 Z2712 113),(R Z6766 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u14 Z249 14),Z3763,(R Z7595 u92 92),(R u14 Z249 14)⟩,⟨Z1316,(R Z4874 u72 72),Z1316,Z1316⟩,⟨Z2175,Z5749,Z2175,Z2175⟩,⟨Z2846,(R Z6918 u16 16),Z2846,Z2846⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4044 u72 72),(R Z7822 u64 64),(R (R Z507 u76 76) u78 78)⟩,⟨(R (R Z1566 u78 78) u96 96),(R Z5272 u96 96),(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨(R u109 Z2328 109),Z5871,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 (R (R Z3101 u92 92) u123 123) 124),(R Z7106 u64 64),(R u124 (R (R Z3101 u92 92) u123 123) 124),(R u124 (R (R Z3101 u92 92) u123 123) 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4524,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1856,Z5389,Z1856,Z1856⟩,⟨(R u113 Z2520 113),Z6344,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R u124 Z3296 124),(R Z7291 u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3609,Z7421,(R u65 Z68 65)⟩,⟨(R u88 Z1133 88),(R Z4786 u72 72),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2044,Z5631,Z2044,Z2044⟩,⟨Z2754,(R Z6792 u64 64),Z2754,Z2754⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3825,(R Z7701 u30 30),(R (R Z299 u72 72) u78 78)⟩,⟨Z1352,(R Z4894 u72 72),Z1352,Z1352⟩,⟨(R u43 Z2221 43),(R Z5769 u96 96),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2878,(R Z6945 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4229,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u87 Z1613 87),Z5299,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2361 109),Z6086,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u109 Z3151 109),(R Z7169 u64 64),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z932,(R Z4564 u96 96),Z932,Z932⟩,⟨Z1882,(R Z5433 u96 96),Z1882,Z1882⟩,⟨(R u113 Z2552 113),Z6526,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3337,(R (R Z7310 u16 16) u92 92),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z139,Z3653,(R Z7459 u30 30),Z139⟩,⟨(R u88 (R u87 Z1182 87) 88),(R Z4809 u72 72),(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨Z2061,(R Z5708 u96 96),Z2061,Z2061⟩,⟨Z2780,(R (R Z6847 u64 64) u92 92),Z2780,Z2780⟩⟩,⟨⟨(R Z348 u72 72),Z3873,(R Z7750 u92 92),(R Z348 u72 72)⟩,⟨(R (R u91 Z1412 91) u123 123),Z5207,(R (R u91 Z1412 91) u123 123),(R (R u91 Z1412 91) u123 123)⟩,⟨(R u43 Z2244 43),Z5800,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z2942 u123 123),(R Z7001 u30 30),(R Z2942 u123 123),(R Z2942 u123 123)⟩⟩,⟨⟨(R Z665 u78 78),Z4254,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1731,Z5322,Z1731,Z1731⟩,⟨Z2476,(R Z6236 u16 16),Z2476,Z2476⟩,⟨Z3198,Z7191,Z3198,Z3198⟩⟩,⟨⟨Z992,Z4596,Z992,Z992⟩,⟨(R u109 Z1931 109),(R Z5468 u96 96),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2617 113),(R (R Z6600 u30 30) u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3433,(R (R Z7331 u16 16) u64 64),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3495,(R (R Z7366 u16 16) u30 30),(R u65 Z23 65)⟩,⟨Z1042,Z4688,Z1042,Z1042⟩,⟨Z1976,Z5502,Z1976,Z1976⟩,⟨(R u124 Z2672 124),Z6742,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R u1 Z200 1),Z3710,(R Z7535 u30 30),(R u1 Z200 1)⟩,⟨(R u91 Z1283 91),(R Z4857 u72 72),(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨(R Z2097 u72 72),Z5732,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2821,(R Z6885 u16 16),Z2821,Z2821⟩⟩,⟨⟨Z459,(R Z3998 u72 72),(R Z7785 u30 30),Z459⟩,⟨Z1509,Z5259,Z1509,Z1509⟩,⟨(R u109 Z2315 109),Z5842,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2989,(R Z7055 u16 16),Z2989,Z2989⟩⟩,⟨⟨(R (R (R Z825 u72 72) u76 76) u78 78),Z4446,(R (R (R Z825 u72 72) u76 76) u78 78),(R (R (R Z825 u72 72) u76 76) u78 78)⟩,⟨(R u107 Z1815 107),Z5372,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2506 113),(R Z6286 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3239,(R Z7257 u30 30),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3555,(R Z7392 u16 16),(R u1 Z40 1)⟩,⟨Z1105,(R Z4769 u72 72),Z1105,Z1105⟩,⟨Z1995,(R Z5612 u96 96),Z1995,Z1995⟩,⟨(R u113 Z2719 113),(R Z6772 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u14 Z261 14),Z3769,(R Z7600 u30 30),(R u14 Z261 14)⟩,⟨Z1323,(R Z4878 u72 72),Z1323,Z1323⟩,⟨Z2199,(R Z5755 u96 96),Z2199,Z2199⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z6925 u16 16),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z512,Z4204,Z512,Z512⟩,⟨(R Z1570 u78 78),Z5280,(R Z1570 u78 78),(R Z1570 u78 78)⟩,⟨(R u45 Z2332 45),(R Z5994 u30 30),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 Z3108 45),(R Z7133 u92 92),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z905,Z4534,Z905,Z905⟩,⟨Z1862,Z5396,Z1862,Z1862⟩,⟨(R u49 Z2524 49),Z6406,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3304,(R (R Z7297 u16 16) u92 92),Z3304,Z3304⟩⟩⟩,⟨⟨⟨Z87,Z3616,(R Z7443 u64 64),Z87⟩,⟨(R u88 Z1137 88),(R Z4792 u72 72),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2049,Z5636,Z2049,Z2049⟩,⟨Z2763,Z6801,Z2763,Z2763⟩⟩,⟨⟨Z309,Z3829,Z7721,Z309⟩,⟨(R Z1356 u92 92),(R Z4900 u72 72),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u107 Z2226 107),(R Z5774 u96 96),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u88 Z2882 88),(R Z6961 u92 92),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4233,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u91 Z1617 91),Z5305,(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6118,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7175 u16 16),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z957 u23 23) u27 27),(R Z4568 u96 96),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1887,Z5442,Z1887,Z1887⟩,⟨(R u113 Z2556 113),(R Z6554 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3372,(R Z7316 u16 16),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3665,Z7475,(R u12 Z149 12)⟩,⟨(R u87 Z1187 87),(R (R Z4828 u72 72) u96 96),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2065,(R Z5712 u96 96),Z2065,Z2065⟩,⟨Z2784,(R Z6851 u30 30),Z2784,Z2784⟩⟩,⟨⟨Z366,Z3877,(R Z7764 u92 92),Z366⟩,⟨(R u12 Z1430 12),Z5213,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u43 (R u12 Z2251 12) 43),Z5806,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨Z2965,(R Z7005 u30 30),Z2965,Z2965⟩⟩,⟨⟨(R (R (R u14 Z695 14) u16 16) u30 30),(R Z4274 u96 96),(R (R (R u14 Z695 14) u16 16) u30 30),(R (R (R u14 Z695 14) u16 16) u30 30)⟩,⟨Z1756,Z5341,Z1756,Z1756⟩,⟨Z2480,(R Z6250 u16 16),Z2480,Z2480⟩,⟨Z3202,Z7200,Z3202,Z3202⟩⟩,⟨⟨Z999,Z4616,Z999,Z999⟩,⟨Z1949,Z5473,Z1949,Z1949⟩,⟨Z2647,Z6648,Z2647,Z2647⟩,⟨Z3451,(R Z7348 u16 16),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3501,(R Z7374 u16 16),(R u65 Z27 65)⟩,⟨Z1067,Z4692,Z1067,Z1067⟩,⟨Z1983,(R Z5598 u96 96),Z1983,Z1983⟩,⟨Z2681,Z6751,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z226 65),Z3735,(R Z7556 u64 64),(R u65 Z226 65)⟩,⟨(R u91 Z1292 91),(R (R Z4861 u72 72) u96 96),(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨(R Z2101 u72 72),Z5738,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨(R u87 Z2829 87),(R Z6900 u64 64),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),(R Z4008 u72 72),(R Z7789 u30 30),(R u14 (R u12 Z470 12) 14)⟩,⟨Z1515,Z5263,Z1515,Z1515⟩,⟨(R u109 Z2320 109),Z5855,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u43 Z3011 43),(R Z7064 u16 16),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R (R (R (R Z829 u72 72) u76 76) u78 78) u96 96),Z4454,(R (R (R (R Z829 u72 72) u76 76) u78 78) u96 96),(R (R (R (R Z829 u72 72) u76 76) u78 78) u96 96)⟩,⟨(R u107 Z1828 107),(R Z5376 u96 96),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2510 113),Z6298,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3260 u123 123),(R Z7261 u30 30),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3566,(R (R Z7397 u16 16) u64 64),(R u1 Z44 1)⟩,⟨(R u88 Z1124 88),(R Z4775 u72 72),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z2017,Z5619,Z2017,Z2017⟩,⟨Z2731,(R Z6777 u16 16),Z2731,Z2731⟩⟩,⟨⟨Z270,Z3794,(R (R Z7604 u30 30) u64 64),Z270⟩,⟨Z1338,(R Z4883 u72 72),Z1338,Z1338⟩,⟨Z2204,(R Z5760 u96 96),Z2204,Z2204⟩,⟨(R u88 Z2870 88),(R Z6929 u16 16),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u107 Z551 107),Z4212,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1576,Z5286,Z1576,Z1576⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6034,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R u109 Z3134 109),(R Z7141 u30 30),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z920,Z4548,Z920,Z920⟩,⟨Z1869,Z5406,Z1869,Z1869⟩,⟨(R u49 Z2528 49),Z6422,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3318,(R Z7301 u16 16),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3620,(R Z7451 u92 92),(R u1 Z100 1)⟩,⟨Z1146,(R Z4800 u72 72),Z1146,Z1146⟩,⟨Z2053,Z5641,Z2053,Z2053⟩,⟨Z2770,Z6812,Z2770,Z2770⟩⟩,⟨⟨(R Z326 u23 23),Z3842,(R (R Z7733 u30 30) u92 92),(R Z326 u23 23)⟩,⟨(R u91 Z1397 91),Z5197,(R u91 Z1397 91),(R u91 Z1397 91)⟩,⟨(R u107 Z2232 107),(R Z5779 u96 96),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u88 Z2886 88),(R Z6983 u30 30),(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨(R u45 (R u14 Z627 14) 45),Z4238,(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),Z5312,(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6172 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3185,(R Z7180 u16 16),Z3185,Z3185⟩⟩,⟨⟨(R (R Z962 u23 23) u27 27),(R Z4572 u96 96),(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨(R u45 Z1892 45),Z5458,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2579 49),(R Z6577 u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3392,(R (R Z7322 u16 16) u92 92),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3674,(R Z7488 u64 64),(R u12 Z161 12)⟩,⟨(R u87 Z1200 87),(R Z4832 u72 72),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2069,Z5717,Z2069,Z2069⟩,⟨Z2789,(R (R Z6855 u30 30) u64 64),Z2789,Z2789⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3881,(R Z7771 u30 30),(R (R Z378 u16 16) u24 24)⟩,⟨(R Z1489 u30 30),Z5218,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u107 Z2273 107),Z5816,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z2972 u60 60),(R Z7015 u64 64),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R Z746 u16 16),Z4292,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1771,Z5346,Z1771,Z1771⟩,⟨Z2484,(R (R Z6257 u16 16) u30 30),Z2484,Z2484⟩,⟨Z3206,(R Z7218 u30 30),Z3206,Z3206⟩⟩,⟨⟨Z1009,Z4628,Z1009,Z1009⟩,⟨Z1956,Z5481,Z1956,Z1956⟩,⟨(R Z2652 u60 60),Z6696,(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3456,(R (R (R Z7353 u16 16) u30 30) u92 92),Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3464,(R (R Z7358 u16 16) u92 92),(R u1 Z7 1)⟩,⟨(R u88 Z1022 88),Z4652,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1966,Z5487,Z1966,Z1966⟩,⟨(R u124 Z2663 124),Z6723,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3683,(R Z7526 u92 92),(R (R Z189 u72 72) u76 76)⟩,⟨Z1254,(R (R Z4849 u72 72) u96 96),Z1254,Z1254⟩,⟨Z2080,Z5723,Z2080,Z2080⟩,⟨(R Z2809 u23 23),(R Z6868 u64 64),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z429,Z3906,(R Z7777 u30 30),Z429⟩,⟨Z1494,Z5239,Z1494,Z1494⟩,⟨(R u45 Z2301 45),Z5823,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2979,(R Z7030 u64 64),Z2979,Z2979⟩⟩,⟨⟨Z753,Z4368,Z753,Z753⟩,⟨Z1778,(R Z5363 u96 96),Z1778,Z1778⟩,⟨(R u49 Z2492 49),(R Z6266 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3211,Z7246,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3517,(R Z7381 u16 16),(R u65 Z32 65)⟩,⟨(R u87 Z1082 87),Z4708,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1988,Z5604,Z1988,Z1988⟩,⟨(R u49 Z2694 49),(R Z6763 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3760,(R Z7590 u92 92),(R u65 Z239 65)⟩,⟨Z1310,(R (R Z4867 u72 72) u96 96),Z1310,Z1310⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5745,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2840,Z6910,Z2840,Z2840⟩⟩,⟨⟨Z495,(R Z4026 u72 72),(R (R Z7795 u30 30) u64 64),Z495⟩,⟨Z1552,(R Z5269 u96 96),Z1552,Z1552⟩,⟨(R u109 Z2325 109),Z5864,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3095 124),(R Z7081 u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4514 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1850,Z5382,Z1850,Z1850⟩,⟨(R u113 Z2516 113),(R Z6314 u30 30),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3292,Z7280,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3595,Z7412,(R u65 Z65 65)⟩,⟨Z1129,(R Z4782 u72 72),Z1129,Z1129⟩,⟨Z2023,Z5627,Z2023,Z2023⟩,⟨Z2748,Z6786,Z2748,Z2748⟩⟩,⟨⟨(R Z296 u72 72),Z3817,(R Z7697 u30 30),(R Z296 u72 72)⟩,⟨Z1343,(R Z4890 u72 72),Z1343,Z1343⟩,⟨(R u43 Z2214 43),(R Z5766 u96 96),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u88 Z2875 88),(R Z6937 u30 30),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R u12 Z573 12),Z4220,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u91 Z1610 91),Z5292,(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨(R u109 Z2357 109),(R Z6068 u30 30),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 Z3145 109),Z7159,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z929,(R Z4559 u96 96),Z929,Z929⟩,⟨Z1877,Z5414,Z1877,Z1877⟩,⟨(R u113 Z2549 113),(R Z6494 u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3325,(R (R Z7306 u16 16) u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3639,(R Z7456 u30 30),(R u65 Z125 65)⟩,⟨(R u88 (R u87 Z1179 87) 88),(R Z4806 u72 72),(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨Z2058,Z5648,Z2058,Z2058⟩,⟨Z2777,(R Z6842 u92 92),Z2777,Z2777⟩⟩,⟨⟨Z344,Z3861,(R (R Z7738 u30 30) u92 92),Z344⟩,⟨(R (R (R u91 Z1409 91) u92 92) u123 123),Z5203,(R (R (R u91 Z1409 91) u92 92) u123 123),(R (R (R u91 Z1409 91) u92 92) u123 123)⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z5788 u96 96),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨(R u113 Z2924 113),(R Z6997 u92 92),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u109 Z660 109),Z4250,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5319,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6218,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3193,(R Z7185 u16 16),Z3193,Z3193⟩⟩,⟨⟨(R u91 (R u87 Z980 87) 91),(R Z4586 u96 96),(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨(R u109 Z1924 109),(R Z5465 u96 96),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2605 113),(R Z6590 u30 30),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3399,(R Z7328 u16 16),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3489,(R (R Z7363 u16 16) u30 30),(R u65 Z20 65)⟩,⟨Z1031,Z4672,Z1031,Z1031⟩,⟨Z1972,Z5497,Z1972,Z1972⟩,⟨(R u124 Z2669 124),(R Z6730 u64 64),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3691,(R Z7532 u30 30),(R (R Z193 u72 72) u76 76)⟩,⟨(R Z1278 u27 27),(R Z4853 u72 72),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2087,Z5728,Z2087,Z2087⟩,⟨(R u87 Z2817 87),Z6872,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u65 Z446 65),(R Z3984 u72 72),(R Z7782 u30 30),(R u65 Z446 65)⟩,⟨Z1499,Z5245,Z1499,Z1499⟩,⟨(R u45 Z2312 45),Z5828,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z2986 124),(R Z7044 u30 30),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z775,(R Z4432 u96 96),Z775,Z775⟩,⟨Z1782,Z5368,Z1782,Z1782⟩,⟨(R u49 Z2500 49),(R Z6278 u16 16),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R Z3235 u64 64),(R Z7253 u92 92),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3524,(R Z7388 u16 16),(R u1 Z37 1)⟩,⟨Z1095,Z4730,Z1095,Z1095⟩,⟨Z1992,(R Z5609 u96 96),Z1992,Z1992⟩,⟨(R u113 Z2713 113),(R Z6768 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z250,Z3764,(R Z7597 u30 30),Z250⟩,⟨Z1317,(R Z4875 u72 72),Z1317,Z1317⟩,⟨Z2176,Z5752,Z2176,Z2176⟩,⟨Z2852,(R Z6919 u16 16),Z2852,Z2852⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R Z4048 u72 72),(R Z7836 u64 64),(R (R Z508 u76 76) u78 78)⟩,⟨(R Z1567 u96 96),(R Z5273 u96 96),(R Z1567 u96 96),(R Z1567 u96 96)⟩,⟨Z2329,(R Z5966 u16 16),Z2329,Z2329⟩,⟨(R u124 (R (R Z3102 u92 92) u123 123) 124),(R Z7119 u30 30),(R u124 (R (R Z3102 u92 92) u123 123) 124),(R u124 (R (R Z3102 u92 92) u123 123) 124)⟩⟩,⟨⟨Z883,Z4528,Z883,Z883⟩,⟨Z1858,Z5391,Z1858,Z1858⟩,⟨(R u113 Z2521 113),Z6350,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3298,(R Z7293 u16 16),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3613,(R Z7434 u92 92),(R u65 Z69 65)⟩,⟨(R u88 Z1134 88),(R Z4788 u72 72),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2046,Z5632,Z2046,Z2046⟩,⟨Z2757,(R Z6796 u92 92),Z2757,Z2757⟩⟩,⟨⟨Z300,Z3826,(R Z7703 u30 30),Z300⟩,⟨Z1353,(R Z4896 u72 72),Z1353,Z1353⟩,⟨(R u43 Z2222 43),(R Z5770 u96 96),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u88 Z2879 88),(R Z6949 u92 92),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4230,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1614,Z5301,Z1614,Z1614⟩,⟨(R u109 Z2363 109),Z6094,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3153,(R Z7171 u64 64),Z3153,Z3153⟩⟩,⟨⟨Z933,(R Z4565 u96 96),Z933,Z933⟩,⟨Z1884,Z5435,Z1884,Z1884⟩,⟨(R u113 Z2553 113),Z6528,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3339,(R (R Z7311 u16 16) u30 30),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z141,Z3654,(R (R Z7460 u30 30) u64 64),Z141⟩,⟨(R u88 (R u87 Z1183 87) 88),(R Z4811 u72 72),(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨Z2062,(R Z5709 u96 96),Z2062,Z2062⟩,⟨Z2781,(R Z6848 u30 30),Z2781,Z2781⟩⟩,⟨⟨Z354,Z3874,(R Z7756 u92 92),Z354⟩,⟨Z1424,Z5209,Z1424,Z1424⟩,⟨(R u43 (R u12 Z2246 12) 43),Z5801,(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨Z2946,(R Z7002 u30 30),Z2946,Z2946⟩⟩,⟨⟨(R (R (R u14 Z692 14) u16 16) u30 30),Z4256,(R (R (R u14 Z692 14) u16 16) u30 30),(R (R (R u14 Z692 14) u16 16) u30 30)⟩,⟨Z1742,Z5323,Z1742,Z1742⟩,⟨Z2477,(R Z6240 u16 16),Z2477,Z2477⟩,⟨Z3199,(R Z7192 u92 92),Z3199,Z3199⟩⟩,⟨⟨Z993,Z4600,Z993,Z993⟩,⟨(R u109 Z1936 109),(R Z5469 u96 96),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R Z2626 u123 123),(R Z6626 u64 64),(R Z2626 u123 123),(R Z2626 u123 123)⟩,⟨Z3434,(R (R Z7343 u16 16) u92 92),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3496,(R (R Z7367 u16 16) u30 30),(R u65 Z24 65)⟩,⟨(R Z1063 u23 23),Z4689,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1979,Z5504,Z1979,Z1979⟩,⟨Z2673,(R Z6747 u64 64),Z2673,Z2673⟩⟩,⟨⟨(R u1 Z206 1),Z3713,(R Z7536 u30 30),(R u1 Z206 1)⟩,⟨(R u91 Z1284 91),(R Z4858 u72 72),(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨(R Z2098 u72 72),Z5733,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R u87 Z2822 87),(R Z6891 u92 92),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),(R Z4000 u72 72),(R (R Z7786 u30 30) u64 64),(R u14 (R u12 Z460 12) 14)⟩,⟨Z1510,Z5260,Z1510,Z1510⟩,⟨(R u109 Z2316 109),Z5843,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2990,(R (R Z7059 u16 16) u30 30),Z2990,Z2990⟩⟩,⟨⟨(R (R (R Z826 u76 76) u78 78) u96 96),Z4447,(R (R (R Z826 u76 76) u78 78) u96 96),(R (R (R Z826 u76 76) u78 78) u96 96)⟩,⟨(R u107 Z1818 107),(R Z5373 u96 96),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2507 113),(R Z6288 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3241,(R Z7258 u30 30),Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3557,(R Z7393 u16 16),(R u1 Z41 1)⟩,⟨Z1114,(R Z4771 u72 72),Z1114,Z1114⟩,⟨Z1996,(R Z5613 u96 96),Z1996,Z1996⟩,⟨(R u113 Z2720 113),(R Z6773 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u14 Z262 14),Z3773,(R Z7601 u30 30),(R u14 Z262 14)⟩,⟨Z1327,(R Z4879 u72 72),Z1327,Z1327⟩,⟨Z2201,(R Z5756 u96 96),Z2201,Z2201⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z6926 u16 16),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u43 (R u12 Z516 12) 43),Z4209,(R u43 (R u12 Z516 12) 43),(R u43 (R u12 Z516 12) 43)⟩,⟨(R (R Z1571 u78 78) u96 96),Z5281,(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z5996 u30 30),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R u45 Z3113 45),(R Z7138 u30 30),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z906,Z4536,Z906,Z906⟩,⟨Z1863,Z5401,Z1863,Z1863⟩,⟨(R u49 Z2525 49),(R Z6410 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R u124 Z3307 124),(R (R Z7298 u16 16) u30 30),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨Z88,Z3617,(R (R Z7444 u30 30) u92 92),Z88⟩,⟨Z1138,(R Z4793 u72 72),Z1138,Z1138⟩,⟨Z2050,Z5637,Z2050,Z2050⟩,⟨Z2764,(R Z6805 u64 64),Z2764,Z2764⟩⟩,⟨⟨Z318,Z3830,Z7728,Z318⟩,⟨(R Z1357 u92 92),(R Z4903 u72 72),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u107 Z2227 107),(R Z5775 u96 96),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2883,(R Z6962 u30 30),Z2883,Z2883⟩⟩,⟨⟨Z618,Z4234,Z618,Z618⟩,⟨(R u87 Z1618 87),Z5306,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6134 u30 30),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7177 u16 16),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z958 u23 23) u27 27),(R Z4569 u96 96),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1888,(R Z5454 u96 96),Z1888,Z1888⟩,⟨(R u113 Z2557 113),(R Z6562 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3375,(R Z7318 u16 16),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3670,(R Z7478 u64 64),(R u12 Z158 12)⟩,⟨(R u87 Z1190 87),(R Z4829 u72 72),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2066,(R Z5713 u96 96),Z2066,Z2066⟩,⟨Z2785,(R Z6852 u30 30),Z2785,Z2785⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3878,(R (R Z7768 u64 64) u92 92),(R (R Z374 u16 16) u24 24)⟩,⟨(R (R Z1435 u27 27) u60 60),Z5214,(R (R Z1435 u27 27) u60 60),(R (R Z1435 u27 27) u60 60)⟩,⟨(R u107 Z2269 107),Z5809,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z2968 u60 60),(R Z7006 u30 30),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R (R u14 Z696 14) u30 30),(R Z4276 u96 96),(R (R u14 Z696 14) u30 30),(R (R u14 Z696 14) u30 30)⟩,⟨Z1768,(R Z5342 u96 96),Z1768,Z1768⟩,⟨Z2481,(R Z6252 u16 16),Z2481,Z2481⟩,⟨Z3203,(R Z7201 u64 64),Z3203,Z3203⟩⟩,⟨⟨Z1003,Z4620,Z1003,Z1003⟩,⟨Z1950,Z5476,Z1950,Z1950⟩,⟨(R Z2649 u60 60),(R Z6650 u64 64),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3452,(R Z7349 u16 16),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3503,(R (R Z7376 u16 16) u64 64),(R u65 Z28 65)⟩,⟨(R Z1068 u23 23),Z4696,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1984,Z5600,Z1984,Z1984⟩,⟨(R u49 Z2682 49),(R Z6755 u30 30),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3741,(R Z7578 u92 92),(R u65 Z227 65)⟩,⟨(R u91 Z1293 91),(R (R Z4862 u72 72) u96 96),(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5739,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u87 Z2831 87),(R Z6901 u16 16),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),(R (R Z4010 u72 72) u96 96),(R (R Z7790 u30 30) u64 64),(R u14 (R u12 Z471 12) 14)⟩,⟨Z1516,Z5264,Z1516,Z1516⟩,⟨(R u109 Z2321 109),Z5856,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u43 Z3016 43),(R Z7065 u16 16),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4456,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1830 107),(R Z5377 u96 96),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2511 113),Z6306,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3261,(R Z7262 u30 30),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3569,(R Z7401 u92 92),(R u1 Z45 1)⟩,⟨(R u88 Z1125 88),(R Z4776 u72 72),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2018,Z5621,Z2018,Z2018⟩,⟨Z2734,(R (R Z6778 u16 16) u64 64),Z2734,Z2734⟩⟩,⟨⟨Z283,Z3799,(R (R Z7688 u30 30) u92 92),Z283⟩,⟨Z1339,(R Z4884 u72 72),Z1339,Z1339⟩,⟨Z2205,(R Z5761 u96 96),Z2205,Z2205⟩,⟨Z2871,(R Z6930 u16 16),Z2871,Z2871⟩⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R Z4214 u96 96),(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨Z1582,Z5287,Z1582,Z1582⟩,⟨(R u45 Z2337 45),(R Z6037 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 Z3137 109),(R Z7142 u30 30),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z923,Z4552,Z923,Z923⟩,⟨Z1870,Z5407,Z1870,Z1870⟩,⟨(R u49 Z2529 49),Z6430,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3319,(R Z7302 u16 16),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3632,(R (R Z7452 u64 64) u92 92),(R u65 Z115 65)⟩,⟨(R u88 (R u87 Z1175 87) 88),(R Z4802 u72 72),(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨Z2054,Z5642,Z2054,Z2054⟩,⟨Z2771,(R Z6830 u30 30),Z2771,Z2771⟩⟩,⟨⟨(R u87 Z340 87),Z3843,(R (R Z7734 u30 30) u92 92),(R u87 Z340 87)⟩,⟨(R u91 Z1398 91),(R Z5198 u96 96),(R u91 Z1398 91),(R u91 Z1398 91)⟩,⟨(R u107 Z2234 107),(R Z5781 u96 96),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2887,Z6990,Z2887,Z2887⟩⟩,⟨⟨(R u45 (R u14 Z628 14) 45),Z4240,(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),Z5314,(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6182,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3186,(R Z7181 u16 16),Z3186,Z3186⟩⟩,⟨⟨(R u91 (R u87 Z967 87) 91),(R Z4574 u96 96),(R u91 (R u87 Z967 87) 91),(R u91 (R u87 Z967 87) 91)⟩,⟨(R u45 Z1904 45),Z5459,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u49 Z2588 49),(R Z6578 u30 30),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3393,(R (R Z7323 u16 16) u30 30),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z164,Z3675,(R Z7491 u92 92),Z164⟩,⟨(R u88 (R u87 Z1228 87) 88),(R Z4833 u72 72),(R u88 (R u87 Z1228 87) 88),(R u88 (R u87 Z1228 87) 88)⟩,⟨Z2072,Z5718,Z2072,Z2072⟩,⟨Z2792,Z6857,Z2792,Z2792⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3882,(R Z7772 u30 30),(R (R Z379 u16 16) u24 24)⟩,⟨(R Z1490 u30 30),Z5220,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u124 (R u107 Z2274 107) 124),Z5817,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u124 Z2973 124),Z7016,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R Z747 u16 16),Z4296,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1772,Z5347,Z1772,Z1772⟩,⟨Z2485,(R (R Z6258 u16 16) u30 30),Z2485,Z2485⟩,⟨Z3207,(R Z7226 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R Z1011 u24 24),Z4630,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1959,Z5482,Z1959,Z1959⟩,⟨(R Z2653 u60 60),(R Z6698 u64 64),(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3458,(R (R Z7354 u16 16) u92 92),Z3458,Z3458⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39344 ok39344)
