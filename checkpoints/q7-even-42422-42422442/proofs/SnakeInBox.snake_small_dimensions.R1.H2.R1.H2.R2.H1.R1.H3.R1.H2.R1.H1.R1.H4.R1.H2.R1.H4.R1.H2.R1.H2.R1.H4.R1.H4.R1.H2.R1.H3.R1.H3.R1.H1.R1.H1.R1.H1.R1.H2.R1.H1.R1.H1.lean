import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s33181 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139104664527037) (lf 57349) (lf 57349)) (node (lf 127005875364007) (lf 109964250480712) (lf 127005875364007) (lf 127005875364007)) (node (lf 8486430125394151096454) (lf 954876376337989662) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638241445) (lf 1062972116733624328) (lf 15638241445) (lf 15638241445))) (node (node (lf 84122371432581) (lf 3391763) (lf 84122371432581) (lf 84122371432581)) (node (lf 61027123585063) (lf 98967590404112) (lf 61027123585063) (lf 61027123585063)) (node (lf 8707854107422429315212) (lf 138549740404832) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726059) (lf 140752454975524) (lf 15906726059) (lf 15906726059))) (node (node (lf 26939175854093) (lf 3162443) (lf 26939175854093) (lf 26939175854093)) (node (lf 93696104730988573316399126) (lf 92369178066968) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1990867) (lf 9371873826633658515502) (lf 1990867) (lf 1990867)) (node (lf 9372022478413690945710) (lf 1004417078730031164) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 972861642219094152) (lf 3219847) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 96114251527134608856891438) (lf 927837185984806942) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 2056415) (lf 8855365002464456196160) (lf 2056415) (lf 2056415)) (node (lf 9298276040563618513076) (lf 1153049057351761932) (lf 9298276040563618513076) (lf 9298276040563618513076)))) (node (node (node (lf 1597579) (lf 141304358985975) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 109964249792584) (lf 1400875) (lf 1400875)) (node (lf 128107132035269) (lf 1135039055815114782) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040927463) (lf 1004410478438940684) (lf 16040927463) (lf 16040927463))) (node (node (lf 5033517067) (lf 3309861) (lf 5033517067) (lf 5033517067)) (node (lf 1071961176664260750) (lf 864790094165835792) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 113813078204559) (lf 116560313548884) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104396091627) (lf 122606955397162) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 79724123619464) (lf 3539285) (lf 79724123619464) (lf 79724123619464)) (node (lf 34638710399027) (lf 1080962876816883736) (lf 34638710399027) (lf 34638710399027)) (node (lf 729159) (lf 1117004869854494796) (lf 729159) (lf 729159)) (node (lf 132507192107217) (lf 1071979320014913604) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 253977) (lf 98965710462992) (lf 253977) (lf 253977)) (node (lf 4362592313) (lf 136351522422814) (lf 4362592313) (lf 4362592313)) (node (lf 8389369933) (lf 1080973869248675912) (lf 8389369933) (lf 8389369933)) (node (lf 16577880247) (lf 1153025969352065062) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 13221568645) (lf 141304358969585) (lf 13221568645) (lf 13221568645)) (node (lf 95119232770189) (lf 810731505474273296) (lf 95119232770189) (lf 95119232770189)) (node (lf 99740291179273090748661770) (lf 900815594260594734) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13282196222757368004680) (lf 950373880114577422) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 112711552835723) (lf 3162419) (lf 112711552835723) (lf 112711552835723)) (node (lf 133602945179827) (lf 7600959357463881646096) (lf 133602945179827) (lf 133602945179827)) (node (lf 62128917192783) (lf 109962706288712) (lf 62128917192783) (lf 62128917192783)) (node (lf 9298240007368016167084) (lf 1071972721200316458) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5704458261) (lf 3514795) (lf 5704458261) (lf 5704458261)) (node (lf 8389140541) (lf 11544100894) (lf 8389140541) (lf 8389140541)) (node (lf 2023647) (lf 9371810780636921724982) (lf 2023647) (lf 2023647)) (node (lf 16443662515) (lf 140753462091886) (lf 16443662515) (lf 16443662515))) (node (node (lf 303139) (lf 13086703646) (lf 303139) (lf 303139)) (node (lf 1630403) (lf 112155286781982) (lf 1630403) (lf 1630403)) (node (lf 876645) (lf 9150666037728258162766) (lf 876645) (lf 876645)) (node (lf 1121531563521933528) (lf 140750105313336) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 13355786375) (lf 3252619) (lf 13355786375) (lf 13355786375)) (node (lf 34637904994347) (lf 1080943082922557456) (lf 34637904994347) (lf 34637904994347)) (node (lf 100344827939109294114947140) (lf 139649252048954) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136904835670185) (lf 140752454844436) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 81604190059559036492267526) (lf 3277117) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 134702859460757) (lf 819738698689265688) (lf 134702859460757) (lf 134702859460757)) (node (lf 132505178595529) (lf 1080962878293278766) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192090799) (lf 134155384815664) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1237015) (lf 3375473) (lf 1237015) (lf 1237015)) (node (lf 35738356211743) (lf 12081004574) (lf 35738356211743) (lf 35738356211743)) (node (lf 16711885013) (lf 1080973869248479290) (lf 16711885013) (lf 16711885013)) (node (lf 136905641320661) (lf 7674728314962298044424) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1026919682631073957) (lf 112163273637964) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 8412634141899923931268) (lf 1144019866924613662) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990851) (lf 1004379691844468744) (lf 1990851) (lf 1990851)) (node (lf 14020088513050675347548) (lf 1153049061109858372) (lf 14020088513050675347548) (lf 14020088513050675347548))))) (node (node (node (node (lf 155655) (lf 9445872513900345000124) (lf 155655) (lf 155655)) (node (lf 1035923583082487942) (lf 138551552802940) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 57729796874309) (lf 1135020364117164062) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547845) (lf 1004380791624548364) (lf 16443547845) (lf 16443547845))) (node (node (lf 110511187435657) (lf 3490077) (lf 110511187435657) (lf 110511187435657)) (node (lf 96218744414351) (lf 900814493138354192) (lf 96218744414351) (lf 96218744414351)) (node (lf 61028197556295) (lf 98967724851246) (lf 61028197556295) (lf 61028197556295)) (node (lf 15772246187) (lf 122606687027238) (lf 15772246187) (lf 15772246187))) (node (node (lf 44533509398543) (lf 3440973) (lf 44533509398543) (lf 44533509398543)) (node (lf 105015642742935) (lf 819749700382408728) (lf 105015642742935) (lf 105015642742935)) (node (lf 102762974726248130400632900) (lf 1135002771931267118) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856913457) (lf 140750105501756) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 118757524668552) (lf 3441021) (lf 118757524668552) (lf 118757524668552)) (node (lf 140200686117039) (lf 1116988373152940062) (lf 140200686117039) (lf 140200686117039)) (node (lf 2056395) (lf 1135012667535917120) (lf 2056395) (lf 2056395)) (node (lf 9298276040562678857908) (lf 9003056021156922195982) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 872488965) (lf 141304358887615) (lf 872488965) (lf 872488965)) (node (lf 10994520702000933650442) (lf 1144026468625399884) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 128107132035209) (lf 1144052852273938462) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577847527) (lf 1071979316256817164) (lf 16577847527) (lf 16577847527))) (node (node (lf 13624254603) (lf 3227943) (lf 13624254603) (lf 13624254603)) (node (lf 62126769446929) (lf 819734300911386640) (lf 62126769446929) (lf 62126769446929)) (node (lf 8191291231262545068174) (lf 100067101327414) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 130307900154029) (lf 950362886877184042) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 114358941237384) (lf 3473751) (lf 114358941237384) (lf 114358941237384)) (node (lf 33539064487979) (lf 9371765728147973521432) (lf 33539064487979) (lf 33539064487979)) (node (lf 974919) (lf 1117009267901005908) (lf 974919) (lf 974919)) (node (lf 132507057856721) (lf 1062963868517163088) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 2080579601) (lf 107212584501272) (lf 2080579601) (lf 2080579601)) (node (lf 4362575921) (lf 864791188308672542) (lf 4362575921) (lf 4362575921)) (node (lf 16980353237) (lf 8855365009061525962828) (lf 16980353237) (lf 16980353237)) (node (lf 2039929) (lf 140748897255466) (lf 2039929) (lf 2039929)))) (node (node (node (lf 11074183301) (lf 141304224751809) (lf 11074183301) (lf 11074183301)) (node (lf 130303739125901) (lf 92368640655376) (lf 130303739125901) (lf 130303739125901)) (node (lf 13893197963) (lf 1080959579355742254) (lf 13893197963) (lf 13893197963)) (node (lf 132506789404841) (lf 1071979316391034894) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 112711552835717) (lf 3424567) (lf 112711552835717) (lf 112711552835717)) (node (lf 133053122248883) (lf 8855355968876922372112) (lf 133053122248883) (lf 133053122248883)) (node (lf 62127843418185) (lf 113261241172046) (lf 62127843418185) (lf 62127843418185)) (node (lf 9298240007367613317292) (lf 140751649718314) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 117108257235091) (lf 3309923) (lf 117108257235091) (lf 117108257235091)) (node (lf 139101174472877) (lf 11274764318) (lf 139101174472877) (lf 139101174472877)) (node (lf 2023575) (lf 954863183003811894) (lf 2023575) (lf 2023575)) (node (lf 2007157) (lf 1152999579059339272) (lf 2007157) (lf 2007157))) (node (node (lf 1351717) (lf 109964249595934) (lf 1351717) (lf 1351717)) (node (lf 46734412128261) (lf 131948912001054) (lf 46734412128261) (lf 46734412128261)) (node (lf 843843) (lf 1144030862041153620) (lf 843843) (lf 843843)) (node (lf 8523849851) (lf 140753326932024) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 13356032135) (lf 3350935) (lf 13356032135) (lf 13356032135)) (node (lf 26941189316623) (lf 783718703803252752) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724082885) (lf 109962437853256) (lf 114912724082885) (lf 114912724082885)) (node (lf 9150634525732254580904) (lf 122606552743972) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 96216999387271) (lf 3350935) (lf 96216999387271) (lf 96216999387271)) (node (lf 1098981675319574676) (lf 918817891967811608) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 114912724066449) (lf 864786790262194222) (lf 114912724066449) (lf 114912724066449)) (node (lf 140203907735727) (lf 1071979318806954034) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10268893331) (lf 3391859) (lf 10268893331) (lf 10268893331)) (node (lf 69823350956063) (lf 109962706092062) (lf 69823350956063) (lf 69823350956063)) (node (lf 16711884953) (lf 116554675683386) (lf 16711884953) (lf 16711884953)) (node (lf 134706483601589) (lf 8707800026287440527368) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1368103) (lf 131954482937968) (lf 1368103) (lf 1368103)) (node (lf 5302198343) (lf 109957605818398) (lf 5302198343) (lf 5302198343)) (node (lf 7852597349) (lf 1004393985495842824) (lf 7852597349) (lf 7852597349)) (node (lf 14020088509751603462204) (lf 1153051260938453072) (lf 14020088509751603462204) (lf 14020088509751603462204))))) (node (node (node (node (lf 1106053) (lf 2089087) (lf 1106053) (lf 1106053)) (node (lf 128104447402149) (lf 107214598307894) (lf 128104447402149) (lf 128104447402149)) (node (lf 99135754527527676485877828) (lf 1117009263874179102) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1892455) (lf 950352989259120652) (lf 1892455) (lf 1892455))) (node (node (lf 7379454313395251101828) (lf 3440927) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 131403384971407) (lf 1080958478233501712) (lf 131403384971407) (lf 131403384971407)) (node (lf 100949364644900102929465414) (lf 1080959579624177710) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129722712141) (lf 950373881725190182) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 3288473613) (lf 3408207) (lf 3288473613) (lf 3288473613)) (node (lf 1107986125593821334) (lf 7084333434206809341976) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 134705007206549) (lf 112162266251322) (lf 134705007206549) (lf 134705007206549)) (node (lf 62129722499121) (lf 1044957721847988286) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10403070090) (lf 3359103) (lf 10403070090) (lf 10403070090)) (node (lf 139650863194294) (lf 12080070686) (lf 139650863194294) (lf 139650863194294)) (node (lf 1810525) (lf 7600977402648716738632) (lf 1810525) (lf 1810525)) (node (lf 8523800691) (lf 1153014974101405732) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 2483134469) (lf 9445881521099734106334) (lf 2483134469) (lf 2483134469)) (node (lf 129204361732267) (lf 131954482479200) (lf 129204361732267) (lf 129204361732267)) (node (lf 8560262138234951729288) (lf 116559776645204) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15503777959) (lf 1004393985898496014) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476885643) (lf 3195179) (lf 11476885643) (lf 11476885643)) (node (lf 1369155863667154960) (lf 864770297587777552) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 1712209) (lf 105564659515450) (lf 1712209) (lf 1712209)) (node (lf 139104396091597) (lf 950367284923760682) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 82814444134824463330082835) (lf 3440987) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 67624193450027) (lf 900803494800850968) (lf 67624193450027) (lf 67624193450027)) (node (lf 1827033) (lf 139650057355360) (lf 1827033) (lf 1827033)) (node (lf 1153054011731837160) (lf 1062977070374420584) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 6510092319) (lf 13087637534) (lf 6510092319) (lf 6510092319)) (node (lf 140750441922748) (lf 954863182198259742) (lf 140750441922748) (lf 140750441922748)) (node (lf 794719) (lf 1135019264605683788) (lf 794719) (lf 794719)) (node (lf 13872496543863466033208) (lf 1099005860212703280) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1105927) (lf 1157564759124410560) (lf 1105927) (lf 1105927)) (node (lf 130304812884109) (lf 819734300642754576) (lf 130304812884109) (lf 130304812884109)) (node (lf 59928820162635) (lf 12080971872) (lf 59928820162635) (lf 59928820162635)) (node (lf 136905372803301) (lf 1004392886789505044) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 918828891447050372) (lf 3277113) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 103915996995749) (lf 1080943082923098128) (lf 103915996995749) (lf 103915996995749)) (node (lf 62127843418129) (lf 138550008840288) (lf 62127843418129) (lf 62127843418129)) (node (lf 69826572574767) (lf 122608163455024) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 117110136316053) (lf 3342697) (lf 117110136316053) (lf 117110136316053)) (node (lf 138551351550124) (lf 113260972589086) (lf 138551351550124) (lf 138551351550124)) (node (lf 8120901717) (lf 900825483422728250) (lf 8120901717) (lf 8120901717)) (node (lf 68727597867109) (lf 7674593206973476683784) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 99517413531813) (lf 13087014942) (lf 99517413531813) (lf 99517413531813)) (node (lf 117111747322053) (lf 900825483422728222) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925349) (lf 1117024657037197408) (lf 1925349) (lf 1925349)) (node (lf 17114833147) (lf 1153035866433257532) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 9740205138888510980100) (lf 3211529) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 61026184060943) (lf 918826692624613392) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912724033677) (lf 113260972736590) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449976939) (lf 1004407181514620964) (lf 7449976939) (lf 7449976939))) (node (node (lf 783705509597364358) (lf 3293509) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 31339772796967) (lf 1080947480969068568) (lf 31339772796967) (lf 31339772796967)) (node (lf 941365585509941392) (lf 864786792409727022) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 140203773452495) (lf 122608297689144) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12282159239) (lf 3342709) (lf 12282159239) (lf 12282159239)) (node (lf 34638576082975) (lf 136350985551902) (lf 34638576082975) (lf 34638576082975)) (node (lf 1007691) (lf 139646433230906) (lf 1007691) (lf 1007691)) (node (lf 136905641205973) (lf 1152999579327774732) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10847144907794593103878) (lf 107215270019136) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6912794631) (lf 1144024264971190302) (lf 6912794631) (lf 6912794631)) (node (lf 7315693637) (lf 122604673761288) (lf 7315693637) (lf 7315693637)) (lf 139105067245805)))) (node (node (node (node (lf 1138823) (lf 14093884496544902398014) (lf 1138823) (lf 1138823)) (node (lf 127554691580068) (lf 107215269396544) (lf 127554691580068) (lf 127554691580068)) (node (lf 114912455614661) (lf 136347495694366) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449927751) (lf 122604942196748) (lf 7449927751) (lf 7449927751))) (node (node (lf 2885787659) (lf 3178789) (lf 2885787659) (lf 2885787659)) (node (lf 131404458745999) (lf 783705506442493968) (lf 131404458745999) (lf 131404458745999)) (node (lf 131405666967751) (lf 12081004602) (lf 131405666967751) (lf 131405666967751)) (node (lf 13429788193594314408036) (lf 1071979318001647654) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 79724190736521) (lf 3391829) (lf 79724190736521) (lf 79724190736521)) (node (lf 66524816023577) (lf 900818891721736216) (lf 66524816023577) (lf 66524816023577)) (node (lf 9003002018649834406036) (lf 109963243159624) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13577312605488242360368) (lf 140752455188542) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 4093812749) (lf 3473791) (lf 4093812749) (lf 4093812749)) (node (lf 1581121) (lf 113261777895454) (lf 1581121) (lf 1581121)) (node (lf 794717) (lf 8855365006862502707272) (lf 794717) (lf 794717)) (node (lf 17114800375) (lf 936839987327270950) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 4630814725) (lf 9408965512754617893054) (lf 4630814725) (lf 4630814725)) (node (lf 1053937981860438154) (lf 1144046259834699888) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 5302231115) (lf 138550009200764) (lf 5302231115) (lf 5302231115)) (node (lf 62129454227529) (lf 122605076414478) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 5167521805) (lf 3178801) (lf 5167521805) (lf 5167521805)) (node (lf 11289920815357227327522) (lf 864770299735310352) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 44535523155985) (lf 105564659777600) (lf 44535523155985) (lf 44535523155985)) (node (lf 139104127590573) (lf 1044951123436044330) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12013756563) (lf 3408225) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124557991190806554) (lf 1080947480969609240) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1728711) (lf 100062001053750) (lf 1728711) (lf 1728711)) (node (lf 1153054011597586640) (lf 1071986468652433516) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 532497) (lf 13087703070) (lf 532497) (lf 532497)) (node (lf 17181450428) (lf 1135007169977434142) (lf 17181450428) (lf 17181450428)) (node (lf 1827023) (lf 1080977167783559246) (lf 1827023) (lf 1827023)) (node (lf 141303956185305) (lf 1153049059901898802) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 4764852231) (lf 3162371) (lf 4764852231) (lf 4764852231)) (node (lf 1062952877763674252) (lf 918813493921300496) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 59928820162629) (lf 100066832891958) (lf 59928820162629) (lf 59928820162629)) (node (lf 128108474212521) (lf 1004400583371014164) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 25840603766799) (lf 3506491) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702322573477) (lf 92369177526296) (lf 134702322573477) (lf 134702322573477)) (node (lf 62128917192721) (lf 98967723917358) (lf 62128917192721) (lf 62128917192721)) (node (lf 110621361578709332567834670) (lf 122609505796144) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 954862087250813074) (lf 3342701) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 35738356244527) (lf 136350717116446) (lf 35738356244527) (lf 35738356244527)) (node (lf 6510288921) (lf 1135012667535654970) (lf 6510288921) (lf 6510288921)) (node (lf 13724936103172250681444) (lf 7674647250169005228040) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 125906229469349) (lf 138551552344094) (lf 125906229469349) (lf 125906229469349)) (node (lf 125908377247941) (lf 105559559241758) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990887) (lf 1144050653250650208) (lf 1990887) (lf 1990887)) (node (lf 17114816747) (lf 8560172060188781084734) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 84122371432583) (lf 3244301) (lf 84122371432583) (lf 84122371432583)) (node (lf 34637770743823) (lf 1116985076229275664) (lf 34637770743823) (lf 34637770743823)) (node (lf 8707854109071898132676) (lf 116559507619924) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7181262891) (lf 1044957720103157796) (lf 7181262891) (lf 7181262891))) (node (node (lf 927837190414786694) (lf 3408201) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 93694038668630720082395158) (lf 98967322034200) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 696403) (lf 7600977388355065577518) (lf 696403) (lf 696403)) (node (lf 9372026984762366017710) (lf 1004407183125233724) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 31337759285257) (lf 3424633) (lf 31337759285257) (lf 31337759285257)) (node (lf 69823216672815) (lf 819750793317302302) (lf 69823216672815) (lf 69823216672815)) (node (lf 1810643) (lf 900825485033406528) (lf 1810643) (lf 1810643)) (node (lf 139104664461493) (lf 140746883989516) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 96218610196615) (lf 13087637600) (lf 96218610196615) (lf 96218610196615)) (node (lf 13490512007) (lf 1080976068271767582) (lf 13490512007) (lf 13490512007)) (node (lf 6778560549) (lf 950373879711924232) (lf 6778560549) (lf 6778560549)) (lf 141304224719037))))) (node (node (node (node (node (lf 90117) (lf 139104664395965) (lf 90117) (lf 90117)) (node (lf 127005875298439) (lf 116561320247380) (lf 127005875298439) (lf 127005875298439)) (node (lf 1646665) (lf 113256140750878) (lf 1646665) (lf 1646665)) (node (lf 16443613413) (lf 1071979315988381704) (lf 16443613413) (lf 16443613413))) (node (node (lf 92918464454789) (lf 3178773) (lf 92918464454789) (lf 92918464454789)) (node (lf 61026049777679) (lf 819749699845537808) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898083468) (lf 139649252048992) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16846282987) (lf 950352991003951142) (lf 16846282987) (lf 16846282987))) (node (node (lf 1140973577) (lf 3244363) (lf 1140973577) (lf 1140973577)) (node (lf 105015642841255) (lf 1116985076766146584) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728659) (lf 954858784957300782) (lf 1728659) (lf 1728659)) (node (lf 1974385) (lf 1044957721713770556) (lf 1974385) (lf 1974385))) (node (node (lf 118757524684948) (lf 3375485) (lf 118757524684948) (lf 118757524684948)) (node (lf 96114251527134608588390430) (lf 954858784151683102) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1728715) (lf 954868680561950784) (lf 1728715) (lf 1728715)) (node (lf 9298276040563618382004) (lf 1153011674090078222) (lf 9298276040563618382004) (lf 9298276040563618382004)))) (node (node (node (lf 1597587) (lf 141304358985967) (lf 1597587) (lf 1597587)) (node (lf 32438747488267) (lf 1135017070347386952) (lf 32438747488267) (lf 32438747488267)) (node (lf 114912455598217) (lf 1144046255204073502) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577798375) (lf 1004417075508805644) (lf 16577798375) (lf 16577798375))) (node (node (lf 9597722763) (lf 3326245) (lf 9597722763) (lf 9597722763)) (node (lf 1071961176664227982) (lf 918833289694380048) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 131405532717199) (lf 12081004640) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507057873069) (lf 950357389318963242) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 936828446616682632) (lf 3359063) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 34638710399019) (lf 1116991673835913240) (lf 34638710399019) (lf 34638710399019)) (node (lf 974937) (lf 113261778042958) (lf 974937) (lf 974937)) (node (lf 141303419363561) (lf 1099000917779185732) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 253969) (lf 878307490117713936) (lf 253969) (lf 253969)) (node (lf 4362592305) (lf 138550545711134) (lf 4362592305) (lf 4362592305)) (node (lf 761933) (lf 1135017065582428232) (lf 761933) (lf 761933)) (node (lf 17114783975) (lf 1153049059096592422) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 10000375941) (lf 141304358969537) (lf 10000375941) (lf 10000375941)) (node (lf 130303739125925) (lf 7084234350616960499728) (lf 130303739125925) (lf 130303739125925)) (node (lf 13893214411) (lf 918829992770109486) (lf 13893214411) (lf 13893214411)) (node (lf 13282196226605860044872) (lf 1004417075643023374) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 95117487743109) (lf 3195187) (lf 95117487743109) (lf 95117487743109)) (node (lf 133602810945683) (lf 900799096754339856) (lf 133602810945683) (lf 133602810945683)) (node (lf 53331750412305) (lf 112161729544268) (lf 53331750412305) (lf 53331750412305)) (node (lf 8855504637150434525356) (lf 1071979318270083114) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 5704425477) (lf 3162467) (lf 5704425477) (lf 5704425477)) (node (lf 1423205656265465914) (lf 95668786282526) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1826967) (lf 918834385984782390) (lf 1826967) (lf 1826967)) (node (lf 16577880243) (lf 7674476113383164837896) (lf 16577880243) (lf 16577880243))) (node (node (lf 319523) (lf 105557411520542) (lf 319523) (lf 319523)) (node (lf 1663171) (lf 113254932627486) (lf 1663171) (lf 1663171)) (node (lf 942181) (lf 1080980466318442580) (lf 942181) (lf 942181)) (node (lf 1153058410315186392) (lf 140750239547448) (lf 1153058410315186392) (lf 1153058410315186392)))) (node (node (node (lf 10134610055) (lf 3285391) (lf 10134610055) (lf 10134610055)) (node (lf 26941189349391) (lf 1116971880478392336) (lf 26941189349391) (lf 26941189349391)) (node (lf 100344237589254090412032012) (lf 900825489865244736) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9150666052579048063176) (lf 1004393987374891044) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 81605370723237347941498886) (lf 3326269) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 134702322458773) (lf 83566776270872) (lf 134702322458773) (lf 134702322458773)) (node (lf 114912858284177) (lf 1135006073821823022) (lf 114912858284177) (lf 114912858284177)) (node (lf 140203907735783) (lf 17181696048) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 3691192343) (lf 3457393) (lf 3691192343) (lf 3691192343)) (node (lf 69823350956087) (lf 100067101294622) (lf 69823350956087) (lf 69823350956087)) (node (lf 14564368537) (lf 112156629106746) (lf 14564368537) (lf 14564368537)) (node (lf 136905641320629) (lf 9002893888271801679880) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1026915284316102788) (lf 11275075619) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 8412670170696942895236) (lf 918844280247222302) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1089999768121016514) (lf 1004380791356112904) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 14020088513050675347516) (lf 1153051260133146692) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 155659) (lf 9445872513899808129212) (lf 155659) (lf 155659)) (node (lf 1035927981128999046) (lf 139651064430718) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 44535120437257) (lf 1144027563506122782) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547813) (lf 1004384090159480844) (lf 16443547813) (lf 16443547813))) (node (node (lf 110512261177481) (lf 3522845) (lf 110512261177481) (lf 110512261177481)) (node (lf 131403384971431) (lf 918828891647868944) (lf 131403384971431) (lf 131403384971431)) (node (lf 43435743043599) (lf 95669054816302) (lf 43435743043599) (lf 43435743043599)) (node (lf 9224444023324234301610) (lf 1004406082137194534) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1140957193) (lf 3457357) (lf 1140957193) (lf 1140957193)) (node (lf 855784546461073558) (lf 94568201011224) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 102762089264516544363790356) (lf 1144009971320225838) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856716849) (lf 140752455172156) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 253979) (lf 3473789) (lf 253979) (lf 253979)) (node (lf 140200551833775) (lf 1135002771930857502) (lf 140200551833775) (lf 140200551833775)) (node (lf 1663131) (lf 1144019866924875840) (lf 1663131) (lf 1663131)) (node (lf 2023543) (lf 1153052356020912142) (lf 2023543) (lf 2023543)))) (node (node (node (lf 2483101701) (lf 140204578889919) (lf 2483101701) (lf 2483101701)) (node (lf 10994736881380318601250) (lf 113262784675918) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 8560262142083443769540) (lf 95669055717422) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040911047) (lf 1099000914021089292) (lf 16040911047) (lf 16040911047))) (node (node (lf 10403045515) (lf 3260711) (lf 10403045515) (lf 10403045515)) (node (lf 1369129474381430800) (lf 819734303461523472) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 8781650092566125297806) (lf 100067101638710) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104396091621) (lf 1004406082405629994) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 114358941221000) (lf 3490135) (lf 114358941221000) (lf 114358941221000)) (node (lf 33539064422427) (lf 864774695634288664) (lf 33539064422427) (lf 33539064422427)) (node (lf 974871) (lf 131953475846240) (lf 974871) (lf 974871)) (node (lf 141303419347153) (lf 1062972121565462608) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 6509813785) (lf 98966247596056) (lf 6509813785) (lf 6509813785)) (node (lf 4362543153) (lf 900819985864507422) (lf 4362543153) (lf 4362543153)) (node (lf 16980353229) (lf 954875277631717452) (lf 16980353229) (lf 16980353229)) (node (lf 66528306077753) (lf 1153051258388316202) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 13221666949) (lf 141304224686273) (lf 13221666949) (lf 13221666949)) (node (lf 103915460010125) (lf 94567663910928) (lf 103915460010125) (lf 103915460010125)) (node (lf 15772246155) (lf 1144009974139043886) (lf 15772246155) (lf 15772246155)) (node (lf 136904835915977) (lf 1099000914155307022) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 774698310208405636) (lf 3178809) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1089971177462849682) (lf 8855364976076177129488) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 44535388905489) (lf 116559776055380) (lf 44535388905489) (lf 44535388905489)) (node (lf 1957999) (lf 140752455024682) (lf 1957999) (lf 1957999))) (node (node (lf 117110136283283) (lf 3178857) (lf 117110136283283) (lf 117110136283283)) (node (lf 139100905971885) (lf 105564391079966) (lf 139100905971885) (lf 139100905971885)) (node (lf 9076798002143725928598) (lf 1080963973644025910) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 68727597867123) (lf 7674512142180183867400) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 160531180961796) (lf 112163272884254) (lf 160531180961796) (lf 160531180961796)) (node (lf 97926681079912863791333380) (lf 136347495383070) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942187) (lf 9150666041026793046100) (lf 942187) (lf 942187)) (node (lf 8389615723) (lf 9002866895261339729980) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 7305658333200028598407) (lf 3416479) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 61026184060967) (lf 819747500822282256) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306155323595) (lf 112161461108812) (lf 130306155323595) (lf 130306155323595)) (node (lf 9150666052579047833768) (lf 1004400584444756004) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 113809185431687) (lf 3547567) (lf 113809185431687) (lf 113809185431687)) (node (lf 1098981675319459988) (lf 927825091356770328) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 132505178579089) (lf 95663954542638) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507191861423) (lf 1099000916571226162) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 10268893319) (lf 3424627) (lf 10268893319) (lf 10268893319)) (node (lf 34638576148527) (lf 116559775957022) (lf 34638576148527) (lf 34638576148527)) (node (lf 761931) (lf 131948912312378) (lf 761931) (lf 761931)) (node (lf 139104933028069) (lf 8781587002582412951560) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 56628540137479) (lf 138551552704636) (lf 56628540137479) (lf 56628540137479)) (node (lf 6912811079) (lf 1080973869248479262) (lf 6912811079) (lf 6912811079)) (node (lf 7047258181) (lf 950352988990685192) (lf 7047258181) (lf 7047258181)) (node (lf 141304224768245) (lf 9003083092232709718120) (lf 141304224768245) (lf 141304224768245))))) (node (node (node (node (lf 1138821) (lf 69827243663423) (lf 1138821) (lf 1138821)) (node (lf 128104447402121) (lf 13087014970) (lf 128104447402121) (lf 128104447402121)) (node (lf 99135164195684672269221896) (lf 1135023662652096542) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449944167) (lf 1004396184787566604) (lf 7449944167) (lf 7449944167))) (node (node (lf 7379454317793297612932) (lf 3473695) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 105015105872015) (lf 1144008873016803344) (lf 105015105872015) (lf 105015105872015)) (node (lf 100948774286038799349235726) (lf 1116988376643207214) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68727060930661) (lf 1004417077253636134) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 44533509398541) (lf 3457359) (lf 44533509398541) (lf 44533509398541)) (node (lf 1107989974220062870) (lf 783709904489005080) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 134704470204565) (lf 12080382010) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129454063665) (lf 1062953972912513086) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 172045) (lf 3383707) (lf 172045) (lf 172045)) (node (lf 139650863194286) (lf 105565196386334) (lf 139650863194286) (lf 139650863194286)) (node (lf 6510321749) (lf 918844281589432392) (lf 6510321749) (lf 6510321749)) (node (lf 8523800679) (lf 140748494602276) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 4630618117) (lf 9445881521099733975230) (lf 4630618117) (lf 4630618117)) (node (lf 129204227498123) (lf 136352529055840) (lf 129204227498123) (lf 129204227498123)) (node (lf 8560262142083443769480) (lf 11544100960) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9076870068535266164902) (lf 950352989393338382) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13624500363) (lf 3244331) (lf 13624500363) (lf 13624500363)) (node (lf 1466419) (lf 79171280125968) (lf 1466419) (lf 1466419)) (node (lf 44535523156041) (lf 11543511098) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104396091565) (lf 1004410480452206634) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10134659219) (lf 3490139) (lf 10134659219) (lf 10134659219)) (node (lf 94905178124558541550665754) (lf 918817893310365720) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1777863) (lf 1117024661063794800) (lf 1777863) (lf 1777863)) (node (lf 1085498367919587536) (lf 1071984269629177960) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 204817) (lf 107214061027358) (lf 204817) (lf 204817)) (node (lf 140750441922748) (lf 100062001020958) (lf 140750441922748) (lf 140750441922748)) (node (lf 778319) (lf 1144026463994642508) (lf 778319) (lf 778319)) (node (lf 13872496543862660726840) (lf 140753326932016) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 1006706695) (lf 1157564759124345024) (lf 1006706695) (lf 1006706695)) (node (lf 846771849111306380) (lf 79168729759760) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 59928551710789) (lf 131953476305008) (lf 59928551710789) (lf 59928551710789)) (node (lf 132506789388457) (lf 950352989795991572) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 918828891648401540) (lf 3326265) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 103915996995733) (lf 1116971880478933008) (lf 103915996995733) (lf 103915996995733)) (node (lf 62128917192777) (lf 139649520484448) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856700463) (lf 122608297689136) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 117110136283269) (lf 3178861) (lf 117110136283269) (lf 117110136283269)) (node (lf 138551150149804) (lf 116559507521566) (lf 138551150149804) (lf 138551150149804)) (node (lf 5973385241) (lf 954868679756480570) (lf 5973385241) (lf 5973385241)) (node (lf 68727597867093) (lf 7674611221371986198536) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 95119098552453) (lf 131948911812638) (lf 95119098552453) (lf 95119098552453)) (node (lf 125907840344261) (lf 918839882200645662) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990885) (lf 1135039055815114848) (lf 1990885) (lf 1990885)) (node (lf 16980599027) (lf 8781695117560772362300) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 9740205143286557491204) (lf 3227913) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 34637770743847) (lf 927833891879370768) (lf 34637770743847) (lf 34637770743847)) (node (lf 130306960662733) (lf 1080977171541786702) (lf 130306960662733) (lf 130306960662733)) (node (lf 7315742795) (lf 1004410480049553444) (lf 7315742795) (lf 7315742795))) (node (node (lf 927820697673220230) (lf 3342661) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 34638441930791) (lf 1116976278524903448) (lf 34638441930791) (lf 34638441930791)) (node (lf 1080978823360118928) (lf 9371810776238875213870) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 140203773452463) (lf 129757338239032) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 819738705199775878) (lf 3252619) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 69823216705583) (lf 138550008840222) (lf 69823216705583) (lf 69823216705583)) (node (lf 614427) (lf 1117024657037197370) (lf 614427) (lf 614427)) (node (lf 136905641205941) (lf 8559955859918876213260) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10847144912192639614982) (lf 112163273670732) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98531217785703672605851654) (lf 927853678659469342) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693605) (lf 1004406080123928584) (lf 7315693605) (lf 7315693605)) (lf 139105067245757)))) (node (node (node (node (lf 1204359) (lf 14093884496544365527102) (lf 1204359) (lf 1204359)) (node (lf 1044928033423917192) (lf 1080971125838446656) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128106595147973) (lf 138546787385374) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449927719) (lf 1004406080392364044) (lf 7449927719) (lf 7449927719))) (node (node (lf 2885804043) (lf 3195173) (lf 2885804043) (lf 2885804043)) (node (lf 855780147877691534) (lf 8855220860888101011472) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 114912858267791) (lf 105565197271104) (lf 114912858267791) (lf 114912858267791)) (node (lf 13429734148749317144652) (lf 1099000915765919782) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 114908697059469) (lf 3424597) (lf 114908697059469) (lf 114908697059469)) (node (lf 1405158271937331224) (lf 927840489486008344) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 9002984002601856041108) (lf 1080973873812209736) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13577312604388730732592) (lf 1004417079266902084) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10478164998019837231116) (lf 3506559) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 35738356260921) (lf 116560312827934) (lf 35738356260921) (lf 35738356260921)) (node (lf 6241820749) (lf 954873078608461896) (lf 6241820749) (lf 6241820749)) (node (lf 16712130791) (lf 7010609516003201613862) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 9463472261) (lf 141304359002361) (lf 9463472261) (lf 9463472261)) (node (lf 128654404575370) (lf 1144052856904466556) (lf 128654404575370) (lf 128654404575370)) (node (lf 7181279307) (lf 98967724818478) (lf 7181279307) (lf 7181279307)) (node (lf 66528037642313) (lf 1004406080526581774) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9887797105876965343236) (lf 3211569) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11289920813158002606098) (lf 8855301925681393827856) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 53331750412361) (lf 1080969475228827712) (lf 53331750412361) (lf 53331750412361)) (node (lf 130307497500845) (lf 1044957720505810986) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7748434236364146507923) (lf 3440993) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548349) (lf 1116976278525444120) (lf 1548349) (lf 1548349)) (node (lf 2023635) (lf 1135007169977466934) (lf 2023635) (lf 2023635)) (node (lf 1990771) (lf 1099008066416705644) (lf 1990771) (lf 1990771))) (node (node (lf 794641) (lf 100060054863902) (lf 794641) (lf 794641)) (node (lf 565315) (lf 1144014369366392862) (lf 565315) (lf 565315)) (node (lf 2089183) (lf 1117005965339394126) (lf 2089183) (lf 2089183)) (node (lf 9445854497302812360920) (lf 1153051258925187122) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 9597689991) (lf 3187075) (lf 9597689991) (lf 9597689991)) (node (lf 1062952877763625100) (lf 927820693310259216) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 44535388872717) (lf 100066833203254) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803273) (lf 1004410478975811604) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 43432789811215) (lf 3522875) (lf 43432789811215) (lf 43432789811215)) (node (lf 134702322573461) (lf 94568200781848) (lf 134702322573461) (lf 134702322573461)) (node (lf 114912858317001) (lf 864790096179101742) (lf 114912858317001) (lf 114912858317001)) (node (lf 110620845065368920025317422) (lf 127558314950704) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7822230218758660702340) (lf 3162479) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35738356244511) (lf 138549740404766) (lf 35738356244511) (lf 35738356244511)) (node (lf 8120901705) (lf 1144019866924613690) (lf 8120901705) (lf 8120901705)) (node (lf 13724918087124272316500) (lf 936823494652919816) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 99517413499013) (lf 139651063988254) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111747289221) (lf 1080969471201902622) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892547) (lf 1144052852273938528) (lf 1892547) (lf 1892547)) (node (lf 1144052860663513322) (lf 1153035866567475262) (lf 1144052860663513322) (lf 1144052860663513322)))) (node (node (node (lf 92918464454791) (lf 3293453) (lf 92918464454791) (lf 92918464454791)) (node (lf 61027123585067) (lf 1134999474738790416) (lf 61027123585067) (lf 61027123585067)) (node (lf 8117504253868195217548) (lf 1117009267095699540) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040960235) (lf 1062972118612672548) (lf 16040960235) (lf 16040960235))) (node (node (lf 927837190347636870) (lf 3424585) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 93696104730989123407855654) (lf 864783497632940056) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 679955) (lf 918829987938271278) (lf 679955) (lf 679955)) (node (lf 8855513644349823500462) (lf 1004410481660166204) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3825410057) (lf 3449251) (lf 3825410057) (lf 3825410057)) (node (lf 69823216672799) (lf 95661404307486) (lf 69823216672799) (lf 69823216672799)) (node (lf 1810635) (lf 8855337980866691924032) (lf 1810635) (lf 1810635)) (node (lf 139104664330421) (lf 8560136003903971360780) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 100616656707719) (lf 131954482970736) (lf 100616656707719) (lf 100616656707719)) (node (lf 15503843527) (lf 1117004865827602462) (lf 15503843527) (lf 15503843527)) (node (lf 15906709733) (lf 936823495659749384) (lf 15906709733) (lf 15906709733)) (lf 141304224653533))))) (node (node (node (node (node (lf 155653) (lf 9445872513900345131228) (lf 155653) (lf 155653)) (node (lf 819750800968704134) (lf 13087703136) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 44535120453641) (lf 1080977167783411742) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676933) (lf 1099000913752653832) (lf 15906676933) (lf 15906676933))) (node (node (lf 92919001325701) (lf 3277077) (lf 92919001325701) (lf 92919001325701)) (node (lf 61027123585039) (lf 94567664140304) (lf 61027123585039) (lf 61027123585039)) (node (lf 1695823) (lf 1144046258022760560) (lf 1695823) (lf 1695823)) (node (lf 16040943819) (lf 1004396186532397094) (lf 16040943819) (lf 16040943819))) (node (node (lf 26939175854089) (lf 3375437) (lf 26939175854089) (lf 26939175854089)) (node (lf 105015642841239) (lf 1134999475275661336) (lf 105015642841239) (lf 105015642841239)) (node (lf 1744981) (lf 1080959575597514798) (lf 1744981) (lf 1744981)) (node (lf 62129856946281) (lf 1062972120223285308) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 972861642219094152) (lf 3391869) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115691372719) (lf 95663954444318) (lf 106115691372719) (lf 106115691372719)) (node (lf 2056403) (lf 1080969471202164800) (lf 2056403) (lf 2056403)) (node (lf 9150688575524852891828) (lf 140747018207246) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 873778601320824964) (lf 141304358985919) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 58827831894059) (lf 1144024269602144328) (lf 58827831894059) (lf 58827831894059)) (node (lf 128107668906181) (lf 1135043453861691422) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257863) (lf 1044957718492545036) (lf 15638257863) (lf 15638257863))) (node (node (lf 10403029131) (lf 3162407) (lf 10403029131) (lf 10403029131)) (node (lf 62126769446959) (lf 98965710962704) (lf 62126769446959) (lf 62126769446959)) (node (lf 131405532684431) (lf 131953476337776) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104127639757) (lf 116009885696042) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 936828446616682632) (lf 3408215) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 34638710399003) (lf 819738701508034584) (lf 34638710399003) (lf 34638710399003)) (node (lf 729111) (lf 116560312926292) (lf 729111) (lf 729111)) (node (lf 141303419363537) (lf 140752455237700) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 532511) (lf 107212048171024) (lf 532511) (lf 532511)) (node (lf 35738222010417) (lf 139650057355294) (lf 35738222010417) (lf 35738222010417)) (node (lf 1024093) (lf 1144024264971386952) (lf 1024093) (lf 1024093)) (node (lf 17114783927) (lf 1153051258119880742) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 11074117765) (lf 141304358904001) (lf 11074117765) (lf 11074117765)) (node (lf 103915460059277) (lf 684626314640162832) (lf 103915460059277) (lf 103915460059277)) (node (lf 15772262603) (lf 927837192024866862) (lf 15772262603) (lf 15772262603)) (node (lf 13282196226605860028488) (lf 1044957718626762766) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 112709673787525) (lf 3227955) (lf 112709673787525) (lf 112709673787525)) (node (lf 133602945163411) (lf 8855337954478412857360) (lf 133602945163411) (lf 133602945163411)) (node (lf 62127843434513) (lf 1080976072298594380) (lf 62127843434513) (lf 62127843434513)) (node (lf 9298240007368015970476) (lf 1098994318964588586) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10182981044251920580612) (lf 3195235) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 106115557138605) (lf 12080971806) (lf 106115557138605) (lf 106115557138605)) (node (lf 2023623) (lf 927841585239539766) (lf 2023623) (lf 2023623)) (node (lf 16846315699) (lf 1152998479547695112) (lf 16846315699) (lf 16846315699))) (node (node (lf 352291) (lf 105557613084702) (lf 352291) (lf 352291)) (node (lf 1613893) (lf 116553870163998) (lf 1613893) (lf 1613893)) (node (lf 876647) (lf 1117009263874277460) (lf 876647) (lf 876647)) (node (lf 1153058410180968664) (lf 140750642249784) (lf 1153058410180968664) (lf 1153058410180968664)))) (node (node (node (lf 11208351879) (lf 3293443) (lf 11208351879) (lf 11208351879)) (node (lf 61026184060971) (lf 1134986279256309776) (lf 61026184060971) (lf 61026184060971)) (node (lf 100344827939109294114947084) (lf 105564391342144) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9150666052579048063144) (lf 950352990869733412) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 96216999387275) (lf 3162431) (lf 96216999387275) (lf 96216999387275)) (node (lf 846776247694688404) (lf 864774695634059288) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 132505178595473) (lf 819750793585803310) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507192058031) (lf 1004410480989077554) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3691241495) (lf 3482023) (lf 3691241495) (lf 3691241495)) (node (lf 35738356146207) (lf 11543199774) (lf 35738356146207) (lf 35738356146207)) (node (lf 16711885001) (lf 113256140750906) (lf 16711885001) (lf 16711885001)) (node (lf 139104664576213) (lf 1153029265873731592) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1026919682362613892) (lf 11275075651) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 8412670172895966150788) (lf 927851479636181022) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876069) (lf 1004384089891045384) (lf 1876069) (lf 1876069)) (node (lf 14020088513050675216444) (lf 8781695128555888640080) (lf 14020088513050675216444) (lf 14020088513050675216444))))) (node (node (node (node (lf 548875) (lf 9335178535360133824700) (lf 548875) (lf 548875)) (node (lf 1035927981531652230) (lf 900827140072210486) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57729259970569) (lf 116554675683358) (lf 57729259970569) (lf 57729259970569)) (node (lf 15369543845) (lf 1004392886252634124) (lf 15369543845) (lf 15369543845))) (node (node (lf 110512261243017) (lf 3359007) (lf 110512261243017) (lf 110512261243017)) (node (lf 105015105904783) (lf 927836090902626320) (lf 105015105904783) (lf 105015105904783)) (node (lf 61028197556239) (lf 864786797510000686) (lf 61028197556239) (lf 61028197556239)) (node (lf 1941613) (lf 1004407181648838694) (lf 1941613) (lf 1941613))) (node (node (lf 26939175837705) (lf 3490125) (lf 26939175837705) (lf 26939175837705)) (node (lf 1107989974220161190) (lf 94568201322520) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 102762974726248130400632852) (lf 100067638509622) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129722695761) (lf 1004410481794383934) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 483355) (lf 3506557) (lf 483355) (lf 483355)) (node (lf 105565935550638) (lf 1144009971319816222) (lf 105565935550638) (lf 105565935550638)) (node (lf 2056347) (lf 9150666030031676768320) (lf 2056347) (lf 2056347)) (node (lf 8523817079) (lf 8560136008302017871892) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 4630585349) (lf 140204578824383) (lf 4630585349) (lf 4630585349)) (node (lf 10994736874783047434250) (lf 116561319559252) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7969930299079227113608) (lf 105564660367424) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040911015) (lf 140752454778892) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476787339) (lf 3309863) (lf 11476787339) (lf 11476787339)) (node (lf 1369155863667154990) (lf 9150404794865009737744) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 8781650092566125265038) (lf 1080963977670688822) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507057823949) (lf 950363986388828202) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1204243) (lf 3359067) (lf 1204243) (lf 1204243)) (node (lf 67624059232299) (lf 83569326637080) (lf 67624059232299) (lf 67624059232299)) (node (lf 103367511432038938879508502) (lf 136351522422880) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 141303419314385) (lf 1071979320820219984) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 4362330129) (lf 107212585041944) (lf 4362330129) (lf 4362330129)) (node (lf 141300197744829) (lf 918834384642424862) (lf 141300197744829) (lf 141300197744829)) (node (lf 138553297895628) (lf 1080976068271931468) (lf 138553297895628) (lf 138553297895628)) (node (lf 66527500640313) (lf 140750105313328) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 13221798021) (lf 141303956250817) (lf 13221798021) (lf 13221798021)) (node (lf 130304812884133) (lf 783705503086919696) (lf 130304812884133) (lf 130304812884133)) (node (lf 8634004080183119200394) (lf 105565197238336) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136904835915945) (lf 140747018493966) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 918813498284261508) (lf 3211577) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 133052988022930) (lf 9371873810140984098832) (lf 133052988022930) (lf 133052988022930)) (node (lf 62128917192781) (lf 131952938975328) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856929871) (lf 122607492284464) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 99516071190661) (lf 3228009) (lf 99516071190661) (lf 99516071190661)) (node (lf 105565801316524) (lf 109962437656606) (lf 105565801316524) (lf 105565801316524)) (node (lf 6510288981) (lf 1116992771199860790) (lf 6510288981) (lf 6510288981)) (node (lf 66528306159701) (lf 7674584199774221926408) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 160535408844834) (lf 113262784528414) (lf 160535408844834) (lf 160535408844834)) (node (lf 97926681115941660810297348) (lf 138546787074078) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 106994141370981130044981282) (lf 9298276022413756923988) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8389615675) (lf 7674728343549600366652) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1122313) (lf 3514795) (lf 1122313) (lf 1122313)) (node (lf 34637904994319) (lf 864783497096069136) (lf 34637904994319) (lf 34637904994319)) (node (lf 130305886871693) (lf 1117004869049188428) (lf 130305886871693) (lf 130305886871693)) (node (lf 9150666052578913616040) (lf 122606552809508) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 113811198713999) (lf 3178821) (lf 113811198713999) (lf 113811198713999)) (node (lf 1499191) (lf 954846689523646488) (lf 1499191) (lf 1499191)) (node (lf 132505178546321) (lf 1144009971319914542) (lf 132505178546321) (lf 132505178546321)) (node (lf 140203773485263) (lf 122608163455032) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 12282175639) (lf 3178869) (lf 12282175639) (lf 12282175639)) (node (lf 34638576148511) (lf 11543511070) (lf 34638576148511) (lf 34638576148511)) (node (lf 1007709) (lf 136347495694394) (lf 1007709) (lf 1007709)) (node (lf 139104933028053) (lf 9002947931467330224136) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10846928735012479320070) (lf 139651064332414) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 6912860231) (lf 1117002666804314142) (lf 6912860231) (lf 6912860231)) (node (lf 7047258149) (lf 1004396184519131144) (lf 7047258149) (lf 7047258149)) (lf 141304224768237)))) (node (node (node (node (lf 1204357) (lf 69826975227967) (lf 1204357) (lf 1204357)) (node (lf 128104447385737) (lf 105559559241763) (lf 128104447385737) (lf 128104447385737)) (node (lf 99135754527527676485877768) (lf 1144030862041055262) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7047274567) (lf 122604942131212) (lf 7047274567) (lf 7047274567))) (node (node (lf 1138699) (lf 3490079) (lf 1138699) (lf 1138699)) (node (lf 131404458746023) (lf 810743600102359056) (lf 131404458746023) (lf 131404458746023)) (node (lf 100949364644900102929465358) (lf 1144009974407479342) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722662989) (lf 1044957720237375526) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 3288473609) (lf 3490127) (lf 3288473609) (lf 3288473609)) (node (lf 66524816023607) (lf 8855220865286147522584) (lf 66524816023607) (lf 66524816023607)) (node (lf 9003002018649834406084) (lf 900825490670551104) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13577312605488510992464) (lf 1062972120357503038) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 499733) (lf 3408255) (lf 499733) (lf 499733)) (node (lf 1144019871287656622) (lf 109963242962974) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 6510321741) (lf 8855355999663247949896) (lf 6510321741) (lf 6510321741)) (node (lf 8523800631) (lf 1153029267752779812) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 2483200005) (lf 9445881521099197104318) (lf 2483200005) (lf 2483200005)) (node (lf 95669055742090) (lf 138551552344160) (lf 95669055742090) (lf 95669055742090)) (node (lf 8560262142083443753096) (lf 131952939434096) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1908841) (lf 1004396184921784334) (lf 1908841) (lf 1908841))) (node (node (lf 7453250302387237781643) (lf 3260715) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 32439284424723) (lf 1143993478645497872) (lf 32439284424723) (lf 32439284424723)) (node (lf 53331750412365) (lf 131952938975290) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057627309) (lf 950373881993625642) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10403094675) (lf 3318163) (lf 10403094675) (lf 10403094675)) (node (lf 94905178124558541550600218) (lf 954846690329395224) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2023641) (lf 1135039059573309552) (lf 2023641) (lf 2023641)) (node (lf 1153054011731837136) (lf 1099005867393450088) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 532505) (lf 12079882270) (lf 532505) (lf 532505)) (node (lf 140750441922748) (lf 1080963973643681822) (lf 140750441922748) (lf 140750441922748)) (node (lf 1040479) (lf 9150666036628746534988) (lf 1040479) (lf 1040479)) (node (lf 141303956300009) (lf 140753461166128) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 2617319431) (lf 1157564758855909568) (lf 2617319431) (lf 2617319431)) (node (lf 1062952877763674276) (lf 864770297587548176) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 42336231399437) (lf 136351522816120) (lf 42336231399437) (lf 42336231399437)) (node (lf 136904835899593) (lf 1004396185324437524) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1171471) (lf 3359035) (lf 1171471) (lf 1171471)) (node (lf 134702859460787) (lf 1134986279256850448) (lf 134702859460787) (lf 134702859460787)) (node (lf 53331750363153) (lf 1117024660526923888) (lf 53331750363153) (lf 53331750363153)) (node (lf 69826438291535) (lf 116011630624816) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 810731505810817156) (lf 3195245) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1564735) (lf 11275075614) (lf 1564735) (lf 1564735)) (node (lf 6510288969) (lf 105559559241786) (lf 6510288969) (lf 6510288969)) (node (lf 66528306045013) (lf 936823494652854280) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 125905692598437) (lf 131954482479134) (lf 125905692598437) (lf 125905692598437)) (node (lf 125908377215173) (lf 927847081589604382) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876163) (lf 1144046255204073568) (lf 1876163) (lf 1876163)) (node (lf 16980599019) (lf 1153051259596275772) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 9740205143287027277830) (lf 3293449) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 25841409253391) (lf 92368641196048) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306155323533) (lf 1135020367070330958) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315742763) (lf 950373881590972452) (lf 7315742763) (lf 7315742763))) (node (node (lf 7600842263877932630150) (lf 3342663) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 34638441930775) (lf 1134990677302820888) (lf 34638441930775) (lf 34638441930775)) (node (lf 1080978823360086160) (lf 7600959373956556062766) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 140203773255855) (lf 130856849883192) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1253401) (lf 3375481) (lf 1253401) (lf 1253401)) (node (lf 69823216705567) (lf 139649520484382) (lf 69823216705567) (lf 69823216705567)) (node (lf 104576584825608356753915930) (lf 1144050653250650170) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 136905641074869) (lf 1153002877862707212) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 88859811120685952352403462) (lf 116561320181844) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13893181639) (lf 954875276826345502) (lf 13893181639) (lf 13893181639)) (node (lf 7852564549) (lf 1004407179635572744) (lf 7852564549) (lf 7852564549)) (lf 139105067180221)))) (node (node (node (node (lf 1597575) (lf 14093884494345342271550) (lf 1597575) (lf 1597575)) (node (lf 127554691580040) (lf 1116999922857476160) (lf 127554691580040) (lf 127554691580040)) (node (lf 110514274869385) (lf 139646433230878) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986798631) (lf 950363984375562252) (lf 7986798631) (lf 7986798631))) (node (node (lf 5033287691) (lf 3227941) (lf 5033287691) (lf 5033287691)) (node (lf 1071961176664260774) (lf 9371729694952907980816) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 131405666967695) (lf 109963243782216) (lf 131405666967695) (lf 131405666967695)) (node (lf 13429788191944845590604) (lf 140752454991910) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 114908697059465) (lf 3473749) (lf 114908697059465) (lf 114908697059465)) (node (lf 1405189058732695606) (lf 954862087250280472) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 9003002017000365523092) (lf 1135017069340753992) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192107241) (lf 1044957722250641476) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 4228112399) (lf 3539327) (lf 4228112399) (lf 4228112399)) (node (lf 35738356260913) (lf 12080381982) (lf 35738356260913) (lf 35738356260913)) (node (lf 8389369941) (lf 9150539933640156676168) (lf 8389369941) (lf 8389369941)) (node (lf 16712130743) (lf 8560136018197622521894) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 10000343173) (lf 141304359002353) (lf 10000343173) (lf 10000343173)) (node (lf 128654538793098) (lf 684626310210977808) (lf 128654538793098) (lf 128654538793098)) (node (lf 5167996939) (lf 95668786380846) (lf 5167996939) (lf 5167996939)) (node (lf 13282196226605860044900) (lf 1004407180038225934) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 95117487743115) (lf 3244337) (lf 95117487743115) (lf 95117487743115)) (node (lf 11289920815357025861650) (lf 9371810759746200797200) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 62127843434569) (lf 918844286689706056) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104127393965) (lf 1062965521945559082) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1220629) (lf 3473761) (lf 1220629) (lf 1220629)) (node (lf 4362575931) (lf 1134990677303361560) (lf 4362575931) (lf 4362575931)) (node (lf 1728663) (lf 864791190456238134) (lf 1728663) (lf 1728663)) (node (lf 7852679219) (lf 140753327874156) (lf 7852679219) (lf 7852679219))) (node (node (lf 794689) (lf 107214597963806) (lf 794689) (lf 794689)) (node (lf 614467) (lf 105557411708958) (lf 614467) (lf 614467)) (node (lf 12986944728738600517712) (lf 1135020364117311566) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1153058410315284712) (lf 855787287454646328) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 10134560903) (lf 3219847) (lf 10134560903) (lf 10134560903)) (node (lf 1433647) (lf 954842291477135376) (lf 1433647) (lf 1433647)) (node (lf 59928820162573) (lf 1135007172930797622) (lf 59928820162573) (lf 59928820162573)) (node (lf 136905372803241) (lf 1044957719029415956) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 43433863553039) (lf 3178813) (lf 43433863553039) (lf 43433863553039)) (node (lf 103915996881045) (lf 783709901133430808) (lf 103915996881045) (lf 103915996881045)) (node (lf 132505178595533) (lf 918833291707645998) (lf 132505178595533) (lf 132505178595533)) (node (lf 110621361578709332567638062) (lf 129757338239024) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 954862087049461892) (lf 3244399) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 69823350956091) (lf 139649252048926) (lf 69823350956091) (lf 69823350956091)) (node (lf 8120901657) (lf 927851479636181050) (lf 8120901657) (lf 8120901657)) (node (lf 13724936101522781798484) (lf 7674692286165279014920) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 125906229502117) (lf 107214062026798) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172896167502018) (lf 1116998268757737502) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990891) (lf 122606553030692) (lf 1990891) (lf 1990891)) (node (lf 2072701) (lf 9003056047545201262654) (lf 2072701) (lf 2072701)))) (node (node (node (lf 92919001325703) (lf 3162383) (lf 92919001325703) (lf 92919001325703)) (node (lf 61026049810447) (lf 1144006673993547792) (lf 61026049810447) (lf 61026049810447)) (node (lf 8707800064226900869260) (lf 131952670539872) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16846266603) (lf 1071979317867429924) (lf 16846266603) (lf 16846266603))) (node (node (lf 1187857) (lf 3457353) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407855638) (lf 918826693161484312) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1745107) (lf 927837187193028654) (lf 1745107) (lf 1745107)) (node (lf 9372026984762365821102) (lf 936852082156765244) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 84122774184073) (lf 3506553) (lf 84122774184073) (lf 84122774184073)) (node (lf 69823216607263) (lf 864786790262095902) (lf 69823216607263) (lf 69823216607263)) (node (lf 2056413) (lf 918839883542921280) (lf 2056413) (lf 2056413)) (node (lf 134705544077493) (lf 1153029266142167052) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 127005875314855) (lf 138551552737404) (lf 127005875314855) (lf 127005875314855)) (node (lf 13893165191) (lf 1135019264605519902) (lf 13893165191) (lf 13893165191)) (node (lf 16443580645) (lf 1004417075240370184) (lf 16443580645) (lf 16443580645)) (lf 141304224653501))))) (node (node (node (node (node (lf 90119) (lf 9445872513900345131196) (lf 90119) (lf 90119)) (node (lf 1035927981531660455) (lf 136352529547384) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 57729259986953) (lf 1117005965339246622) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676901) (lf 140752454746120) (lf 15906676901) (lf 15906676901))) (node (node (lf 92919001391241) (lf 3391773) (lf 92919001391241) (lf 92919001391241)) (node (lf 105015105904807) (lf 864785696119324688) (lf 105015105904807) (lf 105015105904807)) (node (lf 61028331806735) (lf 1144052855092527228) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040943787) (lf 122606686961702) (lf 16040943787) (lf 16040943787))) (node (node (lf 3288473615) (lf 3391821) (lf 3288473615) (lf 3288473615)) (node (lf 135802505322675) (lf 98967590469656) (lf 135802505322675) (lf 135802505322675)) (node (lf 64327135043605) (lf 1116988373153349678) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946225) (lf 1071979319478042684) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 118757524684936) (lf 3416479) (lf 118757524684936) (lf 118757524684936)) (node (lf 140200686117047) (lf 1080959575597105182) (lf 140200686117047) (lf 140200686117047)) (node (lf 1728667) (lf 1116998268757999680) (lf 1728667) (lf 1728667)) (node (lf 9298262528114529304756) (lf 1153024868229808142) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 1089541) (lf 141304358953151) (lf 1089541) (lf 1089541)) (node (lf 58827831861259) (lf 112163273048140) (lf 58827831861259) (lf 58827831861259)) (node (lf 128106595131529) (lf 1144050653250650142) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257831) (lf 1062972117002059788) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476770955) (lf 3211559) (lf 11476770955) (lf 11476770955)) (node (lf 62125695688721) (lf 1080962876280012816) (lf 62125695688721) (lf 62125695688721)) (node (lf 8781650092566125297862) (lf 136351522848888) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104127639725) (lf 122606955462698) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 114358941237388) (lf 3424599) (lf 114358941237388) (lf 114358941237388)) (node (lf 67624193466427) (lf 9150404799263056248856) (lf 67624193466427) (lf 67624193466427)) (node (lf 680007) (lf 1080980470881976404) (lf 680007) (lf 680007)) (node (lf 141303419347177) (lf 1044957723055947856) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 794655) (lf 1135014318145765392) (lf 794655) (lf 794655)) (node (lf 4362575929) (lf 100059450884126) (lf 4362575929) (lf 4362575929)) (node (lf 14832804045) (lf 927853679867445324) (lf 14832804045) (lf 14832804045)) (node (lf 16577781943) (lf 936842186350526506) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 13221601413) (lf 141304224751857) (lf 13221601413) (lf 13221601413)) (node (lf 130304812884139) (lf 8855121781696298680336) (lf 130304812884139) (lf 130304812884139)) (node (lf 13758980235) (lf 95668786692142) (lf 13758980235) (lf 13758980235)) (node (lf 136905372803303) (lf 1062972117136277518) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 112711552868493) (lf 3408183) (lf 112711552868493) (lf 112711552868493)) (node (lf 100067639189650) (lf 7600977371862391160848) (lf 100067639189650) (lf 100067639189650)) (node (lf 53331750395977) (lf 1117004869317623884) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298226494919463764140) (lf 1099000916034355242) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 99516071190675) (lf 3228003) (lf 99516071190675) (lf 99516071190675)) (node (lf 139101174472885) (lf 100066832859166) (lf 139101174472885) (lf 139101174472885)) (node (lf 1630359) (lf 9371873831031705026614) (lf 1630359) (lf 1630359)) (node (lf 9224480056519836713138) (lf 7674485120582419595272) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 417827) (lf 107215269134366) (lf 417827) (lf 417827)) (node (lf 46734412161093) (lf 6442926110) (lf 46734412161093) (lf 46734412161093)) (node (lf 942183) (lf 1135023662652194900) (lf 942183) (lf 942183)) (node (lf 2056315) (lf 140753058463800) (lf 2056315) (lf 2056315)))) (node (node (node (lf 11208417415) (lf 3326211) (lf 11208417415) (lf 11208417415)) (node (lf 34637904994343) (lf 1143993478645268496) (lf 34637904994343) (lf 34637904994343)) (node (lf 100344827939109294114897932) (lf 1135012670488936512) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8855486620552901755048) (lf 1004396186398179364) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 113809185431691) (lf 3211583) (lf 113809185431691) (lf 113809185431691)) (node (lf 1098981675319574692) (lf 900803493189894168) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 132505178579145) (lf 819750796135940142) (lf 132505178579145) (lf 132505178579145)) (node (lf 140203907735759) (lf 1062972119552196658) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 3691175943) (lf 3506545) (lf 3691175943) (lf 3691175943)) (node (lf 69823350956079) (lf 105564659515422) (lf 69823350956079) (lf 69823350956079)) (node (lf 14564270233) (lf 1080977167783411770) (lf 14564270233) (lf 14564270233)) (node (lf 139104664576181) (lf 8560226073697495678984) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1026919682631049348) (lf 13087604832) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1630279) (lf 954873077803057182) (lf 1630279) (lf 1630279)) (node (lf 7315726437) (lf 1004392885984198664) (lf 7315726437) (lf 7315726437)) (node (lf 14020088513050138345532) (lf 1153049061915164752) (lf 14020088513050138345532) (lf 14020088513050138345532))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9445872510601273245884) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 92919941079177) (lf 918841538581725238) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729796874249) (lf 1080980466318344222) (lf 57729796874249) (lf 57729796874249)) (node (lf 9003074085041038983332) (lf 1004393985764278284) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7379382255801213173892) (lf 3408159) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 131404458746027) (lf 94567664451600) (lf 131404458746027) (lf 131404458746027)) (node (lf 61028197523471) (lf 95669055127598) (lf 61028197523471) (lf 61028197523471)) (node (lf 68727060930667) (lf 1004410480183771174) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 44531361882121) (lf 3359055) (lf 44531361882121) (lf 44531361882121)) (node (lf 1107989974220161174) (lf 1116987275789402136) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 134704738771093) (lf 1144014372990861366) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129722695729) (lf 1004417078864248894) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3959676955) (lf 3539325) (lf 3959676955) (lf 3959676955)) (node (lf 1144019871287656622) (lf 100067638165534) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 9224371956932425629850) (lf 9298276011418640646208) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8121147447) (lf 1153049057888632852) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1409392645) (lf 140204310388927) (lf 1409392645) (lf 1409392645)) (node (lf 96218878664843) (lf 1144030866671910996) (lf 96218878664843) (lf 96218878664843)) (node (lf 8560226109437932765320) (lf 112161730134092) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577781927) (lf 1004392886386851854) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624270987) (lf 3162411) (lf 13624270987) (lf 13624270987)) (node (lf 1369155862660497424) (lf 9371765723749927010320) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 8781650092016033906830) (lf 1116992774689718326) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057823917) (lf 1004407181917274154) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3422724115) (lf 3391835) (lf 3422724115) (lf 3422724115)) (node (lf 34638576115755) (lf 864774697781821464) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777875) (lf 138550545711200) (lf 1777875) (lf 1777875)) (node (lf 9445818464107210014928) (lf 140752455336016) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 6509813777) (lf 13087604766) (lf 6509813777) (lf 6509813777)) (node (lf 12953567420) (lf 927841584031383582) (lf 12953567420) (lf 12953567420)) (node (lf 1826911) (lf 1117004865827766348) (lf 1826911) (lf 1826911)) (node (lf 13872496543863466164312) (lf 1071971067906097200) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 7231862348606289805445) (lf 1157564759124410608) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 130303739076749) (lf 98965710422032) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679437) (lf 109963243749448) (lf 1679437) (lf 1679437)) (node (lf 128108608430249) (lf 140752454795278) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 918828891648401546) (lf 3227961) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 133053122240658) (lf 954842292282884112) (lf 133053122240658) (lf 133053122240658)) (node (lf 53331750395921) (lf 136350985551968) (lf 53331750395921) (lf 53331750395921)) (node (lf 69826572574799) (lf 14965735472) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 117108257235077) (lf 3260777) (lf 117108257235077) (lf 117108257235077)) (node (lf 1135012671898681516) (lf 112161460944926) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 5973385289) (lf 1144014369366736950) (lf 5973385289) (lf 5973385289)) (node (lf 68727329415253) (lf 1153011673687425032) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1315106069256880132) (lf 116561319460894) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 97926681115943859833552900) (lf 139646432919582) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892581) (lf 9372081013107238862932) (lf 1892581) (lf 1892581)) (node (lf 8523833403) (lf 8781587031169715273788) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 9739988966106397196292) (lf 3178761) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 61027123601455) (lf 900812294115098640) (lf 61027123601455) (lf 61027123601455)) (node (lf 130306155323589) (lf 1144026466813460556) (lf 130306155323589) (lf 130306155323589)) (node (lf 1925227) (lf 1004406082002976804) (lf 1925227) (lf 1925227))) (node (node (lf 113811198697611) (lf 3260741) (lf 113811198697611) (lf 113811198697611)) (node (lf 34638441930803) (lf 83569326407704) (lf 34638441930803) (lf 34638441930803)) (node (lf 1080978823360118984) (lf 7379562416274619760686) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 140203773485231) (lf 116011227922488) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12282159251) (lf 3277173) (lf 12282159251) (lf 12282159251)) (node (lf 69823216705591) (lf 131952938975262) (lf 69823216705591) (lf 69823216705591)) (node (lf 1007699) (lf 138546787385402) (lf 1007699) (lf 1007699)) (node (lf 139104933028021) (lf 1153035862943596552) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10847144912193109418018) (lf 12081004611) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 5302181895) (lf 1135017065582231582) (lf 5302181895) (lf 5302181895)) (node (lf 7852630117) (lf 122604673695752) (lf 7852630117) (lf 7852630117)) (lf 141304224768189)))) (node (node (node (node (lf 1597573) (lf 14093884496544902529118) (lf 1597573) (lf 1597573)) (node (lf 92919873962120) (lf 105559559266368) (lf 92919873962120) (lf 92919873962120)) (node (lf 99135754527527676485861384) (lf 131948912312350) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047274535) (lf 1004400582834143244) (lf 7047274535) (lf 7047274535))) (node (node (lf 1006739467) (lf 3522847) (lf 1006739467) (lf 1006739467)) (node (lf 131403384938639) (lf 7600842263873569800208) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364644900102929432590) (lf 100067639132214) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727060930637) (lf 1062972118746890278) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 44533509398537) (lf 3375445) (lf 44533509398537) (lf 44533509398537)) (node (lf 66524279136281) (lf 819754098428919832) (lf 66524279136281) (lf 66524279136281)) (node (lf 8117540287063797563540) (lf 105565196648512) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13577312605488510795824) (lf 1071979319612260414) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 499725) (lf 3441023) (lf 499725) (lf 499725)) (node (lf 139650796011694) (lf 112162266251294) (lf 139650796011694) (lf 139650796011694)) (node (lf 8389402717) (lf 927851480844189768) (lf 8389402717) (lf 8389402717)) (node (lf 16712130803) (lf 1153051257985663012) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 4630683653) (lf 9445881518900173848766) (lf 4630683653) (lf 4630683653)) (node (lf 128654538801323) (lf 139651063988320) (lf 128654538801323) (lf 128654538801323)) (node (lf 1663051) (lf 136350985945208) (lf 1663051) (lf 1663051)) (node (lf 66528037642343) (lf 122605076348942) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1155085) (lf 3309867) (lf 1155085) (lf 1155085)) (node (lf 63225878470707) (lf 7379562399781945344016) (lf 63225878470707) (lf 63225878470707)) (node (lf 62127843434573) (lf 136350985551930) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104127590605) (lf 1004417077522071594) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12013707411) (lf 3375457) (lf 12013707411) (lf 12013707411)) (node (lf 94905178115550791936065562) (lf 9150539907251877609496) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1777815) (lf 864791188308705334) (lf 1777815) (lf 1777815)) (node (lf 1153054011731804368) (lf 140753059438696) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 794649) (lf 12080144414) (lf 794649) (lf 794649)) (node (lf 17181450430) (lf 1116992771199516702) (lf 17181450430) (lf 17181450430)) (node (lf 778271) (lf 954876377143345230) (lf 778271) (lf 778271)) (node (lf 141303956283625) (lf 8560136024794692288562) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 2617368583) (lf 1157563659344281792) (lf 2617368583) (lf 2617368583)) (node (lf 1062944631225090188) (lf 900799095143383056) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 59928551710733) (lf 138550546071676) (lf 59928551710733) (lf 59928551710733)) (node (lf 136904835899561) (lf 122605479002132) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 43431850270727) (lf 3391803) (lf 43431850270727) (lf 43431850270727)) (node (lf 99517816152213) (lf 1143993478645809168) (lf 99517816152213) (lf 99517816152213)) (node (lf 62127843385361) (lf 1135039059036438640) (lf 62127843385361) (lf 62127843385361)) (node (lf 69826438094895) (lf 122608700391472) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 954846693886673028) (lf 3244397) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35738356244535) (lf 131952670539806) (lf 35738356244535) (lf 35738356244535)) (node (lf 8120967257) (lf 1116998268757737530) (lf 8120967257) (lf 8120967257)) (node (lf 68727329300565) (lf 140746615554056) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 99517145063557) (lf 136352529055774) (lf 99517145063557) (lf 99517145063557)) (node (lf 117111478853765) (lf 954868679756480542) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925351) (lf 1135043453861691488) (lf 1925351) (lf 1925351)) (node (lf 17114816755) (lf 1153052359107919932) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 9740205143287027277828) (lf 3178765) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 61026049810471) (lf 1080956279210246160) (lf 61026049810471) (lf 61026049810471)) (node (lf 130305886822541) (lf 1144027566325088334) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449960491) (lf 1004417077119418404) (lf 7449960491) (lf 7449960491))) (node (node (lf 927837190414786698) (lf 3375433) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 34638307680295) (lf 1143997876691779608) (lf 34638307680295) (lf 34638307680295)) (node (lf 1080978823225868432) (lf 900815589428756526) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 9372026984762366017742) (lf 17181696056) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 3825410069) (lf 3408249) (lf 3825410069) (lf 3825410069)) (node (lf 34638307647519) (lf 98967723819038) (lf 34638307647519) (lf 34638307647519)) (node (lf 1827037) (lf 7600959383852160712768) (lf 1827037) (lf 1827037)) (node (lf 139104664461525) (lf 7010510422517748121612) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 100617059377319) (lf 11543511075) (lf 100617059377319) (lf 100617059377319)) (node (lf 15503794375) (lf 112156629106718) (lf 15503794375) (lf 15503794375)) (node (lf 7852564517) (lf 936823494854443016) (lf 7852564517) (lf 7852564517)) (lf 141304224719085)))) (node (node (node (node (lf 1204363) (lf 115457101795695841518534718) (lf 1204363) (lf 1204363)) (node (lf 127554691563656) (lf 954873085252239432) (lf 127554691563656) (lf 127554691563656)) (node (lf 128106595147913) (lf 1117024657037197342) (lf 128106595147913) (lf 128106595147913)) (node (lf 6912794663) (lf 1004407179904008204) (lf 6912794663) (lf 6912794663))) (node (node (lf 2885902347) (lf 3260709) (lf 2885902347) (lf 2885902347)) (node (lf 1071952929991475342) (lf 819754097892048912) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 131405532717255) (lf 112162267037772) (lf 131405532717255) (lf 131405532717255)) (node (lf 13429788193594314358860) (lf 116009885630506) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 114908697043081) (lf 3490133) (lf 114908697043081) (lf 114908697043081)) (node (lf 1405189058732695576) (lf 98966247833624) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 729171) (lf 112162266415180) (lf 729171) (lf 729171)) (node (lf 141303419363565) (lf 1062972120760156228) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 86441664369572064459407374) (lf 107212047630352) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 35738356228145) (lf 131953475846174) (lf 35738356228145) (lf 35738356228145)) (node (lf 761941) (lf 9371900862525073948744) (lf 761941) (lf 761941)) (node (lf 17114783987) (lf 1153024869840420902) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 11074084997) (lf 141304359002305) (lf 11074084997) (lf 11074084997)) (node (lf 103915460059301) (lf 756688309945827344) (lf 103915460059301) (lf 103915460059301)) (node (lf 7181295691) (lf 864786797241565230) (lf 7181295691) (lf 7181295691)) (node (lf 13282160193960349040712) (lf 1004410478573158414) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 112709673787531) (lf 3260721) (lf 112709673787531) (lf 112709673787531)) (node (lf 100617462112403) (lf 7527172381168909221904) (lf 100617462112403) (lf 100617462112403)) (node (lf 44535523123217) (lf 927851485944463432) (lf 44535523123217) (lf 44535523123217)) (node (lf 9298240007368016167116) (lf 1062972119015325738) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5704425491) (lf 3490145) (lf 5704425491) (lf 5704425491)) (node (lf 8389107771) (lf 1143997876692320280) (lf 8389107771) (lf 8389107771)) (node (lf 1827015) (lf 9150449851752004452406) (lf 1827015) (lf 1827015)) (node (lf 111830139851395719213236274) (lf 1099009165928333422) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 6510092305) (lf 4496769054) (lf 6510092305) (lf 6510092305)) (node (lf 1614019) (lf 109955995090974) (lf 1614019) (lf 1614019)) (node (lf 843877) (lf 1144027563506270286) (lf 843877) (lf 843877)) (node (lf 1153058410315284696) (lf 1044938474622779448) (lf 1153058410315284696) (lf 1153058410315284696)))) (node (node (node (lf 11208302727) (lf 3227907) (lf 11208302727) (lf 11208302727)) (node (lf 26941189349415) (lf 79171279896592) (lf 26941189349415) (lf 26941189349415)) (node (lf 59928551661581) (lf 11275075642) (lf 59928551661581) (lf 59928551661581)) (node (lf 132506789159081) (lf 1062972117538930708) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 43433863667727) (lf 3195197) (lf 43433863667727) (lf 43433863667727)) (node (lf 134702859460773) (lf 98966247292952) (lf 134702859460773) (lf 134702859460773)) (node (lf 114912858316945) (lf 98967724228654) (lf 114912858316945) (lf 114912858316945)) (node (lf 140203907735787) (lf 130856849883184) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 954862087250813060) (lf 3285391) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 35738356211759) (lf 95669054717982) (lf 35738356211759) (lf 35738356211759)) (node (lf 14564368585) (lf 109957605818426) (lf 14564368585) (lf 14564368585)) (node (lf 139104933028083) (lf 7674701293364533772296) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 810742502202318980) (lf 109964250382408) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 7822338331541218279556) (lf 1135012667535654942) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925315) (lf 14965956656) (lf 1925315) (lf 1925315)) (node (lf 68727329366077) (lf 1153035866970128452) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 110511187370119) (lf 3293455) (lf 110511187370119) (lf 110511187370119)) (node (lf 34637770711055) (lf 783720902826508304) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707854109071898132620) (lf 136350717116512) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906726091) (lf 1099000915631702052) (lf 15906726091) (lf 15906726091))) (node (node (lf 9346855575561) (lf 3490121) (lf 9346855575561) (lf 9346855575561)) (node (lf 93696104730989123407757334) (lf 954855490180513816) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728707) (lf 8855364992568851546158) (lf 1728707) (lf 1728707)) (node (lf 9372026984762097385646) (lf 950373883201585212) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 84122707067016) (lf 3187075) (lf 84122707067016) (lf 84122707067016)) (node (lf 96111964126363120197550110) (lf 900815587817930782) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1810587) (lf 927847082797678656) (lf 1810587) (lf 1810587)) (node (lf 9298276040563618513108) (lf 8781587004781436207116) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 100617059360903) (lf 107214061436974) (lf 100617059360903) (lf 100617059360903)) (node (lf 15503777927) (lf 1144026463994478622) (lf 15503777927) (lf 15503777927)) (node (lf 15638241477) (lf 1044957718224109576) (lf 15638241477) (lf 15638241477)) (lf 141304224522429))))))
set_option maxRecDepth 524288 in
private def p33181 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5165518f5b05a23d6416e8f4b14d63db47a1802f055240dc7b083bb0bea141c44283cf028a117c7b486070d02078c18cc013047505167a182a9206e3d845358f6d0bea2a8c16e8f4b005e0eec28382d11eb23d6c44283cf025e1cf47aa8f53211a21dc30381e3002230bc42d8883117225b40a2875b01720c641554c2f81322a8c16e8f4b05a23d640978a6b1eda1cf40e38f5b115e230482f822d0576416433b82f11ebe3dac7a8862d052a0822442c12f0e7a071c47688ef10b6218c460888512de337415d48779ec23d0c7b4848308be30ba154caa305ba3d2c01782d11eb204bc5358f6d0e7a071c7ad823f049a076c0ee83451ea642347b48675013217bc11688af1166216c43088771106254c4b688c5057a0aec82c82f11ebe3d44154844f08be3d841df83e50a0a33763ad831702890aa67b48f550d3602ec7f982a9052a30fa551ca6b1eda3d548438f610bea2a8c30086071ece3da43878cdd1e86120c22f8c9f047e3d4c8468cc499bb011412581de998b19d40e2809908be4092551ca6b1eda421c7b085f5077607840f2823f0496093401380491ea642347a18f691e96071404c867508be141c11683cf115e25fc4764a6b8c16423c5358f5d05be08fc0f04a6ba11e411412182411e8629ac8488f431ed2421c7b0848308be3442535d08f208a09047a182431ed2182c7aa8cc514d6421c0f28f610906005422f902f1eb20c847af828d1e8e04940808aa294d73d0c7aa82d91eb63d641d283211ebe0a341438f47024a3d4408082f114d60e145364cc5a146182c8479045048642141208f55214e02b437f823d1ed6175c8548f510386186c66e82d91eb63d641d29099198933767a18f69210e3d84241845f19b942a60328208a14f3d0c7aa8f47024a04048488a94a14b260445d50a3a11e3d5412e90a11ea2426c104801900ca1bfc7a382711ed5428612e8f5504d609a484fcf6b1e8e427605686fea13709747aa85d70c5a08f47b580ad04e23d1a84cc2ed05e23d4410282070032175c11e50458c1607840f182e3008a4112847c60b211e07840f182e305be01147a590959eba424e0cc8f42a11f42347a981c50c163d548479085212a3d748499061115e216c7ad88b9212f0e9415650959ea6423c7b486750c16421484681c505be092c8438f431ec2026422f85f1204b409411650939ea6182c19d832904b23d6402282d903c9423e1278f43049a3d74847909185c6410a846cf531eaa405c131908d00ca3d1a847c24f1e8609347ae860b03ca0124821508d9ea63d5412e901704ca08243168f6aa117006c0ae495990d22562662ccc5055942264bf88a4a10f013430681e4a10b3da47aa87030e1e3fcc7b38f6f210718843db8664a103254c34d507f8e3e3dba662c8bd03de22a643088a88d93079c3068f610c0e3da47aa8f430906117c66286c8a0fb01140f3507b8c16079a83cc675045541de1d482aca0eb1c0c37c88291edd41ce35f867f8cfa19fc2c75071879a3d82837c8bb11ce0ab41c087030e1e1c244088f691ed619ec37c506d9ea63d5480b826106063d7a81ec137058e012481e506b873e0ab2834c8a512fe22e2833c1710625419645c82ae8597182c3a081e7002a0b2a831c7410f01418682f822b1e8619d41278f68a0bf0264114505d8cf63da282dc98111614166191832f1eb20b447ae505784721a1c7b55055a0822372829c97f119541461688acaa09f0efc026860d07c1413628285071ec2412e1df804d0c1a0f8a824c6810475411e2b0851aa08b3d0c821c1991e9541064bf88aea07f229c4c088c2a07b05740aa816d0ac6061a81dc0090575120e241857b08f940e6223847e90f724d443d5037809a18340f1503585e23d6a819c957206325cc44e502f8e820b32816c60b0e820b3400a81e6998b02b431a81e70ba2181c11c8f6905221c3c3998cc4928f21844a385cca057181c399502984d209ac813cf471ed602b43438238a04b1a6c811c8af12fe254a565c2c7059200542e981e6958f184c31e46c99e863d1c092810115151b1612886c50ba21b22560c1c500ae09d40f8488d9326223207cc605100903de07b801901f113463a082d90f0913162629023158e13242598aca898b13145638ac5096e2b02262c4c51b2a12e46cc44c589a213146c8502389ae132c25f8da8958f2b1c56484bd157d408602a861703e1407e10e82170c02198a80ec7410bfa1dfa80dc0ad0d0208f280cc62d0cf61c02645c3291915404e8098b4c91fb259447e50179ea23d5412f8f52a02b2e545d0863b173d404e5ac863b16ad19b6396866b8cda173c33544258516404220dc4250836152a808c6870df53b5676b8ed50a95387670e8e1f0a95403e2dd83951ce110d61fb83f9041910be21a8533085d1a161df85130c120f92341c6850d06163a806c5670309402e2b38186a01324e4322c9871231190e32285bf0c85401e4c38938a00b10e42314915889212ba436c86d1229400e2dc83f50886136c25446ff8d0e08f237ec6ff0bae1bf2800c7a507253ffe2b48186831322544a0899a82ff062429b817e9ffb19d434c4ffb852e08327fcc5fd0cc51a9e35386b90bc53fde2ae83170f613fd67a581771eb53fce7b58f690e0e3d52054c0a50152163a7f8c5d10092079a13dc1c504f60c8c1154fef8382073a7f6c0430199) (ReplayFast.packedGroup 6 0x29fe0a281d1058d08fe7ad8145047e074404a8239202e3d447a981c514fe3d641788a871eba09347b48675045a22c4459885d10c2229c46281ef03da171c81d4a878652336253fc145047e074404a801f0472405c7a88f53038a2a1c5498f5d058e0b3417685d903de2294453885b10ba22e44588a7f045a19dc7b54a93828a074404a801f0472405c7a88f53038a09347b48675045a22c442e88a7152307bc17682c6950f051411f81d1012a007c11c90171ea607142e2822d115e216c4658f55058e40f417683ab150b3fd418d4a7f803e08e47a98f55074a336c156870319b20b1c16683230bba3d7c1c386f894d7177437c48598fbe3da2364c2d7206a3d6211fc239202e08fa18cc2bb207e07b211fc23f1e8e3d54083812914fd090642c800e847f08e47a98c8901463d0c11f8f5d191629aa11fc1451912076461c81931e9508e60a28f551eb608fc12081d904720e941cf8f5d1ebe30e416f82d11e963db47ac812f0e7a071c18c8f5121420bc415d88c310ba229c0f781ed0c36015c7b58f47051e427218ccf5b1eaa08e41cf8f5f047e05141088287046a08dc05380ad0d021a1c7a181251e8e3fcc3998101152108e611f8f5504723d7c18c8f51050e1b2405380ad1e8604947a3810114fe09c47b58a838d0e08da364c2391ebe0c647a882870d910c6611c8f5f048208fc7ad8f5506320bc47ac82d105b23d748508f6d150608d411d828f0cde1a047b48ff30bde1f7c4414a839eb60c641788f5921420bb40e1823f1eaa007c05380ad059e3d0c7a385dd020208dc1559069208d0c6611c8f5f047e3d5418c80a7015a3d0c0928f47020209a453f8a87070a2a0a18cc1c304723d7c7ad8f550d920974147828d1e8e411c452885b11720ab418c8ff28d9308fc11a4239847e3d6c7aa86c910b6229411c8f510386099c179904303de07b430d8057204d08e65428a930472029c0568aa6847308fc0a28f55047232b465381f7152908e60a282111ece08fc7aa870f0e123da47b58681051608e2653cc9103ee32b2549c14504223d9c5428355048208fc7ad8f5505da0bbc7ac82d105b23d747b687ab1526329c55390451ed21c3c3ef8cbb19aa335c42483b0994f0a2403282390bae0832553cf43028a08447b3823f1eaa3d1c092826d020229fc548828b0e123daa549c24105a23d7416b8f4b014e424a542c6c910b6229411f8f5b028a3d5455380a7015a3d0c0928f47020209b453f8a8720862a147a8821103ee0a2c39b8a83108a0dbc5494aa78d92216c4528aa7047e08ea553cf5b028a3d5434086871ed61ccc13782111ea2070c179861b03dd2a5613790568d9322e43648f55014e02b47a18f4704da268608082aa8d9322e47aa83190d921a1c7b58ff304de0ab2364c8b9028a09040eb823f1eaa08e412e82ad05563fcc07e829101963d1c0808f42863308fc8244241847e0904364860103ce01145408291051a3d7c4d08ff30d020c62540cf431eaa3d1c0928101150126860a286c904223d44120825d1eb63d541cf90a28d93090411f8f5b028a3d547b3821d050e07dc1458f5f192e3dac1cf82ef0e12326c7ac8ca505961cdc7b6884d0f56329a120c23f028a40a47a882111ece090411c86810d0e3fcc84242418d9208fe7ad81451eaa08fc12081d11eba3d0c1d289a1154e006411980ad1e8e423c09281011ea22a54136827121363d7c7b59075041a0ac417688bd149e21844678aa503560c6a553c9a11eaa09047a182431ed205140e88ce11ea208447b3870f21563d1c0928101154e1bfc39950ab99c23d4412089a100ca04ac0784ce193423d6c11f8f5d048605140e881d503d2087437f8ce0a14f18843918c2ca0c7070c17882b899c3070c7aa83a51ed205147b58ff30c3609ac1568ce119b622e432e873510b6212c4528ce303de1f7c1788f6d20c63d624d0cf551eb608fc7ae83a5048609744d0829105120a347f98f511ebe428e15690692085268612e8f551eb608fc7ae83a504823d0c0a281d104863d1c092810113420aac45c885b114a411c7a8821105163fcc3998aa6a08f097482180571ebe411c0f85099914a25fc848c8b905551b2600980a70d91423e8148241211b3d0c7aa8f47024a04041348a94a0533d548148c88a10b1ccc652505fa09e3d8282ac1c304ba07bc0f882f700ae3d7c1468f46a08f186c1478f6aa08b029c824504384ba070c17981ef03da186c02b8f6b05223d1a563c7dd0d823dbc381871f0e4e3dac7b387ab158d40960518d11820e3d1a66ec5050a0e3d8462bc3bf07cb11dc1f24c4d877617d428383ce9873012416e81e6986f216c46082ba986b25fc4604145828a3d6a407c829071d201e403857d101d30c61df83e4985f01a42a54c2d90521be2535cf5905ae410a154c6210ccd05161548f43028a065c7ae496f8c421992477c8ef10ef257c4b742a99eaa05147ae83a514d63db402288770482093c7a9908d1ed207143ef82a903ca30b47a582d71eb20ca48309055068530b60a281951eb92a8e22780cc91071a6415690a512a90aa67b48f550c0207747b3870f18a631341548c5690ef3d540a28f5d074a29ac7b681e30c02181c7b38f690e1e1f7c61a8c2d18720aa64258738828b29ac7b68df915460b747a58f5b028a011412581e3206e18047b08f670a0e1eac6189047186d)) (q (ReplayFast.packedGroup 6 0x3d5445288a710b6217445c88b1045a02647a1824b049e3d747f99096825b05140e8800b043a3d6c11c90171ea23d4c0e28f550c4204b417681ef114a229c42d885d117222c40f58f47013608b433a8f69049a093c7ae8f43211a04941d28101070a2a820f5c14503a208e480b8f5505320c641d58cdb00360ab41c382cd0e0629aa096c145043a08e480b8f53038a04b483081eb044e13420f5c14503a208e480b8f53038a04b416381371e9608b433a8f69049a093c84a412d828a087400582391ea23d4c458885d114e2b047a38299028a074416485dd005f429c7b7400b828a08747ad8239202e3d447a981c51eaa17142e4861b1ed608fc00582ed05e207ac1798f591ebe134445788b310b6218445c885f05860e947ae824b14fe3d0c09681370132003c0178f4a89a305140e882391ea60714116809901360b247a18f470bba1d04125824f05323db47ae8f69214e1f7c4038ce285873d6c7a8800b05e63d7c1788f5905da051411f81d10c363dac0778239202e3d5415580fd1a220a64163801b01e1002e0a2823f03a23d4430d8f6b0b8e08747ad8239202e3d4c0e282c3000e002c04c809b03da3d0c7a388a5114e092c42d885d1eba22e445888c320c20aec1918f591ebe3dbc14c8319214e006c2ee82cc8587051411f81d103a63d4430d8f6b0c2217242e285bf1eb603bc11c90171ea607147aa8a91045a3d6445788b110b6217445c88cb11da229c0f6800100a2015c7a383191ebe0e7c16182ad063a0c6c7a587030f5205d409b815b203e00942828403077e41c218cc0ef0472405c7aa829907560aac07e80f0858704f411c90171ea607142e2822d115e216c4658f5b1eaa0e7c542423f9ea2186c7b586110b9217142df8145043a18047ad8239202e3d4c0e28f55047e009c022804d0092075c7a18a811ec23d2c644809905322a441168f5f1eb222bc1cf82f310b622e446588ed055a0c7438187a9203e100c1e685050a0e13447b6423f8b8e051410e86010472405c7a88f53038a079c11f82c31eba0b4461c8f591e962a44097800706310b0e11f8145043a18040f38f510c363dac2e28f5b0472405c7a981c51eaa0e94161822b045a4164003809b1ebe07b47a38299114a216c45c88cb16be0aac195c1a906350b0e7aa8f5b074a08fc0a2821d0c02079c7a88239202e3d4c0e288af1162216c42e88cb114e0c6c0f6800715223d6416b8ff4847f051410e860103ce3d4430d8f6b0c3a18442e485c70b8a16fc7ad8239202e3d4c0e28df91bfa0bc40f582f30d923d647a582d105b23d747b6823f065a0cac4a98023025a0b0c09c85e30cf61a0c7b485910fbe21ac11688af1166216c430896d10be1d740a1800e90d73d7c7b58f6f105208e47a98dfb1bee028404d85751e8e24bc14c886b192a265440e49538472405c7ad8145043a18042e28f510c363dac0f382f11eb20b447ae8f55074a0bcc7af82ed1ea6071416785dd12a6216c457822d01363d1c14c90a7077232324a9cf551eb6051410e860103ce3d441788f5905a23d741d286c91e9603bc11c901710b322e415580fd0332032c7a1423f9eaa0e9411c8f53038a06641158f43115e216c46e894b12da0d0c653885881df2a4c2e38a871eb203bc0098239202e3d440a28f551eb6087430081e705ae0b4416c8f4b1eba3db41d2823f115e216c45c894b12a625b415580fd19162a4c2df861b1ed62a9c7a381011e86034c2278ca71ed21f7c34e4ca78cf63374563875c954f028c8494a93950e3d6400980ef028a087430081e705a208e416b8f4b15263d445538f529917004c0778145043a18040f38a871eb20b4416b8f4b152608e47a88f530b8a2a9e5608f470146425211fca93047e025411c90171ea23d4c0e28229045a41642e286771ebe2b0454acf6b05323d1a549ca871eb203bc04a80130472405c7a981c5114a229c42d885d129625b4458822d0b82172c33786751ed2181c0f382d705a20b647ad8f4b1eda2b1c84a8cdd0eb92a1e07780950472405c7a88f53038a2a1c453885d1162230c114822d0652172c33a8f5d1ed2181c61c8f4b1eb604bc17882ba950f02545488239202e2a1a548c239202e3d447a981c50b8a171c11688b1116621744308f5b114e231454940ef812a08e480b8f511ea607140778f59070222c4459885d10c2229c4628a910b8e3d6c549c2f1207607b2548c239202e02540778f59070222c442e88a7150f3d447a981c5206a07ba1c0c2391ea60714830822d065219d47ae824d1ed103be04a8239202e3d447a981c5150e03bc1c08f6904b219d4051822d1e8e239e45988a915810e060778a871eba05140e8823f012a007c11c90171ea23d4c0e2824f1e862a4411c8f53038a3d5445288a710b6217445c88b120c208b419186771ebe3dac14c8f5b1e8e0e944d040ef950e3d7411f80950472405c7a88f53038a3d542e286110c3608b47b588af1162216c42e8f5b1172239c1d282ad05561c0c5498f69049e19ec7a181011e8e03bc14c86f71ebe204419182f307012a4e11c90171ea6071404a85c5045a22bc42d88b91eaa2a1c7ae8f5b074a0aac346902504b12a1e11f8095003e08e480b8f511ea607147aa824b049a3d0c7b48675045a22bc458885b10ba22e44538a7f05da07bc0f68f5b0c36015c7b58f4705323d7c1cf81110555) (ReplayFast.packedGroup 6 0x1a6c321844f08be100c82f45c984723d4c096906d1eb20e041948f5d1eaa09947b582611ebe051400582111ece3d6c3d487ab1eda3dbc3fc83ad105221421c0c14503d60744165cb91034e344a11fcf5507563d6a0f5c00b04723d4c0f586750cee3da47b58607047e079c0228a81052e32241128c98847f07ac2e28f5b04723d4c7aa82cb044a09840968f5f05da41b47ac87451eba0e9411f42cb801608e47a981eb0cee3dac31686751ed219bc2e2814504223d9c7ad82cb1eba0b4416f8f591eda1d143d582ef1ebe0a5483a8c9119261c7c30e42cb84723d4c0f586751ed2181c33b8f6b0cde172c2e08145001608447b38f5b1eaa0e941658f5f064641fc3608f6f0fba1fdc1a18f6d11c61eac3ac834f90d225c2165c00b04723d4c0f586771ed618b433a8f690cde0a5483a907f192107ae0a2800b04223d9c7ad8f550b92184c7b585e91eba0e940f5834f05960b641c08f5e8bd3051400582111ece17243098f6b1eb608e47a981c51eaa17a43648c89052a0a5c7af8f4715020e7c04d8045045a079c457860710b63da445c870f05591b262f48f5b04723d4c7aa826110b23d7a2f4c5c90b8e16fc0a2800b04223d9c7ad82391ea607147aa82d105ba0b7c7ac8f4b1eda04bc3d585e904c204b47af82ed044e0aec460885b129625b436486428bd305140058f5b04223d9c16f8f6d0f560b447ac85c90c263dac7aa85e91ebe0a54649861d075a0eac646461d8f7a14d43e245e99eb608e47a981c51eaa0e7c82c82ef04560c7482988ae8b9308e47a98f550b923d7430e8f5f04c21d7416885e91eb11d760a2800b1eb63d5430e8f5f04723d4c1308c8903ee325c1778acb1eb118762e48f5d00163d6c7aa861d1eb21d7409682ed0e8a21661d588588e8b08e47a981c505ba0b7c7a58f6d025e1cf461b874490b3326c1d68f6e8ebb002c2e48f5d0c3a3d640a282111ece3d542f48c8905260a545408f6b008a1c240f3902b194917a60a2800b04223d9c11c8f53038a0b7416f8f4b1eda1cf42f4874510b622bc4a1822d001a17323a2c14500163d6c1088f670f5617a44a5896d0c821b263ad84032099187618190508b93051400582111ece3d6c7aa83a503d60d3c16c8f6d0bd21eac1658f5f060604b41c08f6b0e120ab431e88bd09a325cc4a6438180160c0c09681451eb608447b38f6d0f560a543168c8d1926083400d82cf0bba1d0c83a87bd109a3242096c00b04723d4c0968f54859707ac11c8f531eaa098482c82ca869f07ac7aa8f5b074a08e47a98f5906520b2c130823f1ebd0b2e0a281eb03b23d540058f5b074a08447b382391ea6071411588af10b622e446e82ad06861c0c384870f0fba3dac7b4867b0d8108fe0a2800b04223d9c7ad82391ea63d541328f6b19622d941138cb520fe1ce44268cb719661eac0d58f6d16160b8c0bf4227801608e47a98f5504ca3dac316825d028a08447b3870f20ba41d20f5c2391ea607ac7ac8329193107ae7aa814500163d6c1d282111ece08e47a981c503d63d7c1308323191208ac0fb88af0596216c7b688b911ba252c2f482ad06861c243878f6b1ed2181c33d8ac683d7002c11c8f531eaa08fc181812d84ca098c7b58f47019718b40328ffa801708e480b8f511ea607140a28f5b043a180400580cb1eb20bc40f788a710ba22c4461812d1eba0ca483185cb045504b607782391ea6071461c8f4b025e0aec2e5873d045a3db404c82df20fa3d0a077c2391ea607148308381065202647ae824b1e85032e0058f5b0472405c7a88f53038a032c7af82f303de229c42e88b101de41841918f5d049609347a18f69013219d411640ef828a08e47a981c51ea2405c0058f5b01963d7c17981ef114e217445888a510b6252c46e8f55073e087430080ef05a20b6482c8f5d1eda08ac83c83430b8219bc5638f6881df05147ad8f5101963d7c1798f55073e08e47a981c5202e002c0f788a510b6232c18e87a911720ab438188a710ba22c4476821d0c0227bc64481e7053a009c022804d009218847a18f611e96407c04c8403045a170481683cd0a0e3db2065c145043a18047ad8239202e3d5409680cb01de0e947ae82d11912079c14c8045150103be096800b01de08e480b8f511ea605147aa82271eba08fc0eb82d705b23d2c0f58f690cea0c6442d8858847f08fc64d41eb9bfa051410e86010196188433d871d025a1b0426886c30b5608e480b822703d60d3c40444d18b121f4c41685e30df21bdc1e0829909510d3e10e86211052429c42486f70532400c80f41eb825a051410e80cb0e3a180433d86c30d8216ac11c9017044e188464d89f10bc60b043a2880910520e42065c12d0016051410e86011eb603bc11c90171ea23d4c7aa8f6b0cee07ac113831910b622e415580fd069e032c64d434f9ed63d5411c90171eb6051410e8601025a07ac7a98f51001619dc18c885b11720aac07e822701de08fc065c1d705ae3d2c06590948633071445288af03e20b0e003822c847f32241c28aca844f0b448288c89070a326a0f5c2391ea63d541cc83a51eba3dbc16881e7069e011402687fd1e863d847b48ff30be23312096c00b1eb608e480b8f511ea607147aa812d1ed619dc0f581f1000e08b4457885b11720eac11c90171eaa0ab41558ff3049e04447a141eb84723d4c7b58677038a))) (q (q (ReplayFast.packedGroup 6 0x704179904303de07b47a985c5058500be005800d042e3d441f2889912fe22bc4528f5b1e9a3d540e080d31ea6405c0178f5f073e07d44a68f5c805f00347a883e5113225fc7ad800b1e9a3d540698f5306323dac10b901713ba30ac44d8981117622940e083ab055a253438182550cf600bc0f886110c2e1be47b38829105e17ec2f186650cce1d042b287be805f00bc7a38f5b00163d54006821701a6405c61583ab129a094c0518f5d13ba0144430813700860092069c02f1e8e00347a883e5113225fc4ad88a500163d347aa81c10d0a02b480d8f5f047a1bfc7f9866f1ed609ac30d895303de1b641cc82ed071d00be0068f5107ca22644bf88a500163d347aa81c104d209d402b8f5303e21a1430d86171ebe3dac7b38687005d00361f2889912fe22bc0058f4d038200347af830303521d1432180d3047a3d1c7a988c31ed618b4103802f043d06a60068f5f07ca22644bf88af00163d340e08287052a0a4c46e8f52801b0f9444d8981117622644bf88af1eb6002c7a68f5503820e7c0d482ed03d60aac0068f4302023d1c069829705123dac7a98677013208b2069c06511c6087c102400d9eb6002c7aa81a905da07ac1cf83e51136260445d82ab001a034c7ae894d043e238c68840d38d0a3d4c7aa81a905da07ac1f2889912fe22bc0058f4d03820c8c2f48229043e026c4718f46801b3d540d482ed03d63d6c1cf800b1e9a07041f28899113622844bf8981126a22bc45d88f1055a0aac38183831ea6253c7a382971ed63fcc006867704f61c241168f5d1ece3dbc00182510bf61edc3fe87b91eda1b14360844f08ee034c7a5494f820e3d521c1c28b08da3fca0d4cf5b1eaa0e7c0058f4d038206a412e83831ea60a241458f4713de3d0c2368f691fe617cc156894f039927be4f78f5488db1a04053824904750e0e0d4825d1eb63d541cf83e51132226c450897f130224d445788cd117623c418e82ad05561ea400682971a2100363818f5500163d340e08f6b1fe619dc13d8709045a3d747b38f6f0006003404c86270bf61ff47a186630d8a100c22784771ec217e41e541a99eb63d541cf800b1e9a07046fe86851ea609841f28899113625fc4c088af119a22ec18e82ad05561ea438180fd070606a47b58ff30cee09ec4618709045a3d747a38f671ede026403280f50c4e17ec3fe8f430cc61b141fa846d094d06a61c18f5b00163d347aa86851ea609841cf83e51136260445d82ab01fa22644bf88af038206a47b48675045a026c7a3806501e106a63168f550d0a3d4c1308f5b073e0f9444d898111760ab438188cd05560c6c44c897f11ca19ec0d4494d985630ec1a28c3e87073d543428f5304c23d6c1cf800b1e9a0f9444d898111760ab438182ab119a0c6c44c897f11ca22bc0e08095045a19bc33b8f6b0c5a06a637c881103520e0a342cf5b1eaa0e7c4a689531e8e1a140538f4313df04044b8c3e5129e0aaa342cf550dfe08f4340868492a73d54056901b0dfe1a167f9868507c9253e852889a929b3d54137826d213d238e31388e28d8f200430186c6929718b437c48ed8162163a069cc4d1ec1033e067801301a51b0609b82d310d20b342ee87430d821ff43df48e380ca0832470c54903091b263048780863319dc18c45e98d92081c00d85e891bb3dac7a388c38cee09f404d822c8d930f9444c897f115e0824102862d06061b221f2c00b1e9a07041f2427580ae09d40e088c303e216fc2e281cd10b6218a461c1c1114a229c4bf8981113222c40e685c110c50f960e685cb039617cc7b683e51ed123064af88e090d7188437c4869826e0b6c8174863813609d4116431984ee186c18c4861832a3d2a0fac2f303e921762b286610f810f3e1dd845f079d216e820889890b324d447847c5a11222620fac273064608ac11485c5000e07d211cc70504711ef61fc80248ebb0eec28383cc844f098c04d8226871f20441c747458bae1774106801b059d1b267b58f5f04f719dc13d46859136429415641eb84ba07ac321c019003e08342f4c5d9059d07ae12e85e9041a006c03282cf1e8e177413181ea8bd309742eb862d047a3dac1328f5287cb180c0058f4d004e00e401a80311ec23d2c7a183bf0a260f922e5c1c10bee07321c0c617158108e63388698844f070411441eb847a3d4a0a2c55f0a9504b6025851302b903be025868480173d540a282391ea6071400582111eb63d9c0f5812d044e3d741d280ef1ebe0c8c83088af1162216c42e88b9055a0aac384870f1ed63da4316824f1e8604047a38065052e3fec176906e81df3d540a2800b1eb6089c7ae83a5025a07ac0e882111ece08e47a983811e86093c7b486750e1e179c44182ad0fbe22e47b6885b115e03bc7ac83030b931d0416443819eaa05140058f5b044e3d741d2812d03d608447b382391ea602dc04c8259070222bc42d88b9055a1c247b5862d052a19ec83a4381825a05140f581d1001608e47a981c501de08b47ac867706060b1c1648f6b0036176411fc2950419089e096814503d6002c1088f671eb608e47a981c51eaa09341258f691e8619d43878099045a22bc42d88b907560ab2096c1eb028a002c1088f671eb608e47a98f5504c204b47af82ed20da089c7ac823f07020ca41128f5d049a092c7b48f430bce172418e88cd11a221744318955129e) (ReplayFast.packedGroup 6 0x14b6494852c9203249c29648f5925614b2440c9250a591106480844090cf240c22043f391ea0fca098c8810261003e433800e90bf217c007503f8c2e07ce0e181f2985716c46154a818abe169c540481d8b6a20727fbc78f1fed0f562d483d48c6316ec3184f598ad23d62670c7d119c1230e0e288c2884b18b421249158b7224521eec3bf07b90f8e1df83e28e8f14043a3413b8a0604ea28ec4fd0a39145e27e85168a3713f428d444d878611321efc3bf07bd0f861df83e0895316e4254440187821002255c5b90955129e2dc84a6895b16e425644af8b7212ba41cc5bb107120c62dd8830906b16ec41a503d82da3ffa419c5bb106520de2dd8836989b0e1c6264a918f3e2a4281dc169030140d62b2865b0f8140b61fb854aa057110c23f47b1991a1ec2814c16305fd0f5627e877707a918c63d18630a04f1ddc3b28952a04b1a84645491f8a92060a48dc5b907ea152a484c183030e052464c450b883e152a233c54f09f2169434b83c7204a142c48f891b128225ec4c689090fce065c23350258b4a06540c987e708ce2634486c9411219405e6fb898ca00f1b2c38a4ffb8f323fd63df87c30ec617a2430c86108213fce044842c9edf25dc3d74f6d82a232d27b5c4bb08291f563ea87d30bc523ee4bd88fa9ecf1aac7b3488b91d6222a7b4ccd916cd3d9e35085e299b3069466c4f618ece1de44a947b38f6625d44c8c9930b6a264440c48c592e623127afc79d1ebb1dbc3df4f5b8f9e16d41b7879510313d663ce87c299731dbc30e4a7f8e2a12443468a7e96cf32e40d38b669eab16ec3738831106a15143d2838d01da2d027a9c78f0f6530de2b18c369ea303140124f4d89f2142a7a5c3c71fc110561f484149e8f20ec7a1c7990f7d2196007893510c930de3bd8c368a3313f42d485189bf713e409e850c9bf3159c044812b0252028c0688047008610b42a381809bef250448f490f9326243a688c6210ded338e2da878d0da21c6440e88dd12c133862dd8ce0950313f4540420589fa0812670c83d0dd220d24b1c96512c5337629b85490f7d336e2d586b1100914562d5880487ab0f5428a4cd9837a2db261bc4fd0b5230da3b4c7690bc5261627e8c36861b0c344c24cd782a6052c0124cd58886163a662c149004932ee3b285e2861b261c4bb430b861615241864cb7911225044c643b3908a0eca585cb0b0f5d31363d28c4c916322c485282aa996b05b4658c563030531362dd883f189932b627c87530a19329e24e80f694d703545354ca58112402a64dc64512ed326604080790049231e42583b88e8b1e343a242fd85fa0ccc46388d7930e235a64ac4f9078e1422649c7c9113932463778c8a991b23744ba49239326248c2964c8b8f3e1e8c2f145198ac61462644c999122725944894c4d8fa220ca61fc347077130ee2a885a509f21d4c3f281950a1930de0a885189867156c31d87b2929b16d41be894c9857155426985bc968313942564b0b8a521052565c79d0f7d078630081e088fb13e42a685bd0a1612c41e2847c958f03b4801489791d6225a553c0890ccd2a862c68808919325ec4644a958f361e5c2f14a938fb21f5c2f14a918a021f5c3a34a8789fa169c28c4a8589fa1462540c3d10a2929fe21b848094d702dc09049f189fa145249fc941127d0b1e09b82c68bd319442f449ef8dde1bcc2f149718ec61dcc2f1475f90821e642dd875f0ed61f4441889538dbe1b8c2f1494f8ad2060a4a6c6d1103524662b4846c91e3159432d87c28d0b1a1448c48e5926e23764c98990915f196c39c48a58b561ac4405489d8b6a1e541bd8818912b0fd42194887930e261243cc91b0fca25ec4c448619232261c47c47b992f6246a3a2c5b50f920bdc40c86c1930a1a164c389948c872d040d38c328c631884418462fa00e26122f4c7990b76191c2f187d90dbe20c2236c16d03050f9627e87710d06178a1c7c75f0ed6178a1c1c94111290dfe4c38886865724fc4a0897c863305b43d2830e85ef1f243f242c38f321dd4103c5610f7d073e01c81ce840b169c1e8851683d718c4317854a81a7177409c82cc801b017c104400b83d6002c7aa80d31ebe09740068f591eb60bbc1cf83e51132226c4bf898111ca2334195837e83d73d540698f5f074607aa0fac5fb0cc907ae7aa825d12e100be2ff841b0cd1002e1f28f5501a63d7c0068f59065e3d4c01782891e8e07ac7a18101012e002c7a6803105163dac1908f5d04ba226c44e898112e622ec43c82af01761c0c7f98709089e1a041238f670bf61b0a0f5c0d31ebe00347ac832f1ea600bc144828b06423d740058f4d08da07ac7b48ff30cde17cc1f2889d12e6255c34d844f048a04a4067402f81a63d7c0068f59065e3d4c12e800b1e9a07047a882f703ea3d1c1488f6b0c3600bc0f741f580163d347a8800d1eb2034c7af82f704ba070402b802f03d907ae0538245047506a60e0832f20f1034e0058f4d0382034c7a88287052a0a4c7a98f6b1e8e230c4598973113a0f92069c0d303523d4a069c00d1eb20a3c7b5861b20aa00be452897f11320f92006c00b1e9a07047ad83e5113225fc452800d1ea200bc0698f5f03d63d4c14690471e8d07ae0698f5f005e00347a881a987ca22644bf800b1e9a0c6413a8a9481a700bc12e800d1ea20f9444c897f115e22947ad800b1e9a)) (q (ReplayFast.packedGroup 6 0x1f3c4c8517f8a6e151c218517d87fa03ac254515d811645728bdc8f3079545e6276812aa2ef068459d51758b561af44055173893a13ca8b8c03b019945be21c8494a2db06cc0db8acea2d71acc405496b899210e41f4896a88cf132423347b18f1e1ec28b4c25b22cf406c12951658dd21cc2803c68d200d458e3e686970fcd458606f9121a242067a493c9271319457e3ec8838a2bb197c276842ea2b71d4c692417386de0dec5e54133826605ca8acd15719cb33941be8373174d33965bc837519c9455e8aa836f06f62dea8aac37706d60de45e7514d8aae45328a9c2210d6609528a8c04b1861453e0768128964f1e54593505f87d2417a472c81d11ca16f28a6c5510aba2cd2312c6250c46152a8a5c5930a19452659b85591b89448e2fe9122932326442de51478c0e093c0f351458b760e5a8a1c78d0f1e2aba8a0c3c71e9944fe80b82f696531e343c78b28a27b1e343c78d4ea277041c1584c8d991a3d6a89cd05b11751ec63d88f5a89c30fd42708432a26f02340b6900aa0471a6c811822ca26b1ba441b51338f920dd482486c1103144c63739056a25f1ba441a51198f3a44624c8c991126d057e2d586b108f105660af801502b144b68608496a257189c1065129870a0ec2893c0ad004944964a38866a24717ec4035121a162125a88fc7cf06e620627fbc92d1fed32f626784d5197944760208c30a2370f0c2c75119909a23c288bc6e7094d44563ce88431e860e1c3e18833106e1dcc3108a92a15b0dcc8565113952620c21f9c1f70431003e1f9800ea22307e410b510f8cf6178a886c38910653d0e4218f4287a719641e9842aa2170a5c37d51098cc21f0a479c8f31145441e37886ed0bc5441654289f1100a053c881c60507c14406200854aa1ff260c3f050fd8a12326e64d87ae92fb1f3447448f58f5e23d44be498f82ca324c3ca8901132d236e19988db131d43ee2238480a1f305ac04850f787ea129a87ac16d030d43ce2d38a870a2e1d241e28ff4a1e302340bf50ef811205fa812c6ab204943b621c88e891c314d447050eb8d6213ac39c50e9808e0f7a873c58b08fd439630483e2a1c70fa44c950e18ad219743e150df810e087a836c5930a9a131c1e3906ca1bb03ac01250db87c6181423f50b7a16e2032840c5cd2101436633988e892831e644a050d7810e05fa86ac83b0fa2434e3cc8830a1a304f4867c06d02fd43360438186a1971e5483050c98cae178a585c8fb125a2c2a863c65f09da10bc10f804b218b1834618501d85ca407417550c38a92061a860c91312791bbe31a87ae871f1bcc377838ea17f017c10c50bd9226266440e50bba02e1f82644c4911912205a85cc4e1210942de2c48480a16b07f43d38632a1671f24853c78d214d42c64898892a15f1f542c74dfb8e9237ea856c6d1103542ae3e48816a14f1b3c40b50a58f420b043a350a38ae2205a850c995213f221c824509b8f92425e3c68816a12b13e4219842f07ce0f1444086450a11424e2ec877ea0bb05bc82e508f8f9e42363c6881889471a0c251844c9ea70c5c7a9508587ea12a283fc44708f541e602083de96171d4c31d8b0a928b05c44a2507599121242838c3c71e9a1184485891ca0df125c644881aa0db3d3432289390b7921862cd83c710c23d32833c927133521b6436896694d7124c5358464a0c71e34830c7c91031417e4808997103d417615f813aa0b318241f050578886129a82ac0d507d2125a3c4c6d3092d1e0e3c485d30f0540262f68fee9257164c3a985bd20121432432c8651255414e15f8024a0a31e94419504d8bfe0f82824c5a50f9a0cfc3f2504783ee0c4a822c1fb20cd3fd67fa87aea08718ec20b4ffb809a18340f34ff58a5210425a0c7d1106129fe8138830932710e4248498785ae0844188498193e225fe02583e092f710dc05b846292f31b441bc881c92e707dc185446b88d6163a4b5c6cf092125363e4894c92d307640eb8c3092cb1e743e0495f87ea10aa4adc093007a010428d4955807a010428b495182e201842a5494987b227c24a2c16f0049250e2d98a7e88fb16c423e43e58ec20f924a0c8411fe924262b18908926b15a47fd45e9908217a2431c5b91681073e2fc81ce8473179c11c41c38386218a1e7c5f1079d23ae0e2907883db070c0f642bb838e0aea15cc1c705710af60e382bc83e3070c0f841ef838607ba116c1c5045908a60e282288457071411543cb87760f2a1e6c3bb079907360e081cc892716cc249450d89f21432284c4f90a1116f62d885bc903316d440c419f8b6e067a40dc5b51035205e2da8816903f16d440f44978b66125a248c5b3092112562d98494839707040e548db91d6236a493c941124d23d64a088f49113250444448ff928223fa42fc97310bd21ce4b98872919f25cc4674929930224a246fc98111bd226e4c0889a926726044aa490b92ca242a39fc97b0e7d24064bd8900925b25ec4bc4925930e24b2481c987120504c64c38130920f261c48348e99326249246ac99311a90fce47483f2926323a44a848f391d223ca43fc93510fd21d649a887491a3257c46845cd92fe1732220c97f088109064bf8240925f25fc4ad487d92fe21f239fc96b0e7d24b64b4873e8b9b250c2e6492b92921732494c9450b9915d64988574924f24cc2ba4925925a15d2481c92f0ae9) (q (ReplayFast.packedGroup 6 0x1a6c201844f09e144e67348e7d04e2424284cc5b90b7644e2832c2491cf639a473c870f0b72150c2988ee71c5e03dc08c821b030e0e02773ce631cf239a408391fe92bb06ac7068e69049239ec05385b90b763b9c637895d241e38bc84c8e7920ca39f489cc6870c5a1c02832c70f0b7216ec33882710c262e3468086d901b624bc8325099a41e38bc73485bb1dd639f41388b8d034e342a4aece691cc608647758e7d0ce21c1c135895c9dd716e42dd86870c421c02637c5b90b762d746418c771896037c71780f7018e046c63784b51ced3b9e0d58e0d1cd2092473d8245014e15042dd85431dce3bac73e828f051639c473183131cda0bcc5dd4eeb8b7616e4605825d1cde19c4383895d1846398c14382891ce238bc1ce8487055a2f8473b88b9076a1cb44978e790c261b62773c25d1cd239ec70680a71dce3bac73e495d8b722572773c28f05223b9a775c5b90ce21c1c7758e6312bb186c36c895d125e22a445c81f1055e014402b80fd01e638ba775c28705123b9e738819d1c5d31661bd8c5894ef16e463884b918d5090e2dc8a7314ea090c26086b514ed3a6e3e187bf0c8e25c2713c77523b9385e1aa88dd103531762dc8b4301b63112582c2f118b929c602d80f2848716e453a8a73096a29c20d5c1d1070206ac0e885810a8615dc2988e170676060c1718b051c2638ac1218e27101a1f7c72ccc81034e2d6a70bc5430a62385c0c141ab83a2150c29881ab1c2e392e0c183809c2f0b7470d8b0583a22c141c0ce1703420e0270bcb55036e2b62582c1d10a8614c40c381471c2e26bc5aa81bb160a292270bc1a70346279c53a8b05817a32621c0c1a7160106ae74d83290356385c16b81951c1506ae19481ab0cee07441278ee7075209941c082e305ae3bac72585ef0fbe1c1c44143818702065472c4381867616042a185770a620b644068183067e0e0458250919686069c62341ab83563a6c841c3291dcf3b3416b81951cad3a6e0e88d1083570ea40d581d114f60cec1dc8d11067e3a6c0d38c7d1096320274dcb5710962d6a688cc5f034e2d221c0c33f036e32020d5c1d107521c0c0d58e29049e3ce433a870f0e223ccc796838101fa046c7248a3f8136098c458d13905550e0677a85b90a8614c427a84291c06061c08a817b147d06ae38181d1075229ec19d85b90b761bf412e81ab11620e04127867b0dee18443168e0f1a22382414c83ae9a23041c84c8ac0870316e42dd86fd04ba0ebc14c83811c8e4224083909087030a5414c8e970702391a458c5b90b761bf412e81d114f6344479886210dee19bc1d7829505323a5c4588e469a2316e42dd824f0cf634447124e4b9c2e093c77341ab8e060ea40e8870f035629ee63281a7169506ae19d81d103ba0ee42dc85bb0dfa0cec1d78295053206ac1719083032a39720d5c6750d1a16e42dd86fd04ba0ea419d85810a8215dc298880d109e1f04310866703561f7c7258e9b1163041c45881c28357150c6408b5b035606bc5828ca514f5485631690a8a40f0d2c9088111240d484e01881caa42316ec381870710a63cf41288247049a38b47658e810062099433b80990396216c116520f8b7202b403280faa41b15a43e142fb834e2dba17cc2fb0a560be20bec5650ad2024a099c17d0265482e0158feea413184c902520781324802902c5ed2306480a885c67b0c5a1c8424e910aa40700c47f752018cee09941579139a27208b28ffc0570c2e47f613491fb855e47e683481f0a3ef16fc2e2869aa3eb21247ae519d8dae206a8cbc3e90976124a184c549106220cc316829506120832886c5df232e443437b4da9807604648ce4d999b32365425d8da89b2313346c851f3896e12f46c94d918982134c6c84d99896a131c6cc51f18cf61afa8e6c05d02fa47328f7c5610b521db44f850af8b5642ba8f6c4270bfe01041f151dd8ad2054454391dd0a3547ae2fd86030f7547a62aa84bb0b79479e09a80ab004947962aa85970b7942b63e790aca32701948c951e389821b3c85e88170a4614a42de90c1092142f64cc899b122624fc24885210b7925ae367896b0f2a42f28f0c55509a626428efc237047a029c12d46578cae1f028eec79d02da1f040c291db808217fc21383e0a3b318ec63451d7836e2bda8eac1b715e1474e8e89177a2ee30628e8c1a7036e2bca8e7c6050c12201a629cc530c76313a8e6c03d0125472e17591c9826e0b3a8e3c013003e055a8e2c021002e03428e1c1d90ef20b9a8e0ca330c7628828dfc47509e546f60c8858ea37728c451084bd145546e60d38bc4a36f0db41b58b7695070a2c54140f98b521ddc07c89f0a36b2a940d18b9ca367069c0dd8a52a36301f401251af956646b60d18bc6a357007c0ae51a9907e0eda594c1a716e12c9e4088b29164d469e02580248d5716a435587771009469641a88370f462a4a270c65f09c1468e2ca85bca3431fac2c7519f8b2a13342de519d814603328cdcba10f1e2e3a8ccc049009a145a8cbc5db0bbe1bea8cac5d10df5464e10687a30c5a20e253fc80b14fe20228c8c5710921463e54289f1026e012c0aa518d88920092102c55f0409462e02180470a2d41d636b83e9087241d440f4a7f8fa2409453f5189991620da8c3c0e501d200928a3c045228d46163e687e4992320cc6488834a30718fc49888a2a303) (ReplayFast.packedGroup 6 0x1b2c12e85b906aa09ec150829d2082028c03288b901e603f415546db8bce1b6c73486cb04ba399c2dc82a1053a028c03280f301fa046c08c8e771bce1c2c90082af0006001c45e88731cda22d60bd806e8db7179c12e8e670b7639a436d82931c5e29e473788b506520e441818e6a94f3026c1a59211020e480236dc5e71cd21b2c12e85b90b76398c14f861b01461b6c1a5839124220bb40f7908911720abc4aec0fd01e6016c08a8de68db7186c73485bb1cde1b6c1c882ed03de39b4455908911a222e418e82ad0f521c0c42a8e80916b399c33b822b208222e445a88c11cde16ec36d82ad06861c0c3ee88bf90a63a0236dc3a51cd9179e73385bb0db639a44ae8e7d14f239bc2f3839d117d29e613285bb06963a0442985bb1d02214432e909092bb16e42dd8cf50df91b6e1cc83450bcf399c2dc8e6904aa179c73e867704ca1b6c07b8e2f013622c4475c1091cee11d439484f28db7099433b85b901fa02f445882ab000e026c45e8e2f115203ec0328e630d3f186c0f845e78b7216ec38e86fc89a306ac11c8e0d09a21a7c2f38c6f1cf2399c2dc85bb01fa39a436d834504aa086410f9019023239f471787090136480236dce670b761b6c45fc3931ce11b6e13083a319e51a7e34f84d1035608e473385bb070239a41f986db072239c41d18be10ed3069c6c546db8db60e0234fc4d1047206ac706869f0ed216ec7348673157a068c5f047698ed2399c36d85bb16ba320c0d78a7c8db70d1445f8e788d3f06ac706823909a21da412e81751cf2399c2a185311cd223ac73d869f04a239bc86686da91d703f433a870f055e22f445c8873208208b40018007013601bc5888e2e8ed331bc86f85e79cce16e407b8e2f0bce098c73445e78b7216ec5c68d0101b62a72268c1ab1cf208e47338e0d09a21da42f3834511d6399c2dc80f71c5e026c1cc85bb12ba086473482552032041c1318e7d143719dc458495d8b7203dc7178e69020e098c53448eb8a8614c40638ca5030e060c73480870232047c0a88e2f1cee43a41318e73081231022f3c7691cf223ac2a085bb0a8614c40c185e705a60e4c18745e78a8614c40c38e6d0a8216ec73783a7072629ec18981fb0bce0952475d00f11bf16ec8ac47698ed2399c2dd8e6d072639a473883ab04c233a41ba8b7c8ed339e473385b90b760e641a283810432087c73482552032017c73e867704ca1c2415688b92082230c1168e2f012a03ea268c1ab0472399c70684d11cf61a7c1288e790ed222fe10c8e69075e0a4c14a8e2f1cfa026c08387092401220e35485e28ed339a4737825d1cf20e0436d8e6d1cde39e42a085430a6234440c183291cd60b6c73f87c10f562d640d18a788db705d473683990a8614c407e82ab030622f468888cf06520c7c73587ab05b639fa34fc1ab1c1a39ec11c8e671cd209447378e6d074a097473c8a7b0432087c0fc85e70d3e03f408c811f055638bc73b88b901361c4c8209201045239f419182951ce11a7e2dc869f020e38bc05180f28d3f290c0d08a548bcf00ec73482511cde39b41d285430a62021c0468183028e05442f3847501821ad473b80250e26286a2f3c03b0b7236a427883df1c5e39dc739810708122ada268c25d1cf2399c2dd868d09a239bc1a28e690e1e179c1c882ed07e60e040ba8e6d0ce60c6c15688d1117d19ce1d58e6c8bcf39c42f3839f1cd9179e12e85410a860ab445c904111d60dd41b78b4b208e2ea2268c33b04a908e60d58e0d048a09247378e7b1cd2257454b82310db60ea41248e7b1cf2179c734870f046209741228e6f0b720ab445e88bb09a222a449986730d3e39f439986710c261a6c31f844f080613c4061811f1bce103473983e1047218243ef8e7e8d3f0974148828b1c5e398c02b861703e119ce73d870f055a22f426885e71cde37743b4863d0f521e34740870f055a22ec49988df0bce16bc2dd884f0fba0d0c44182390d3e1f3c339818d0b46419c40b47698b7216ec30886130dee39f236dc25d1536398c14582870512189c73e8e711c5e19c4383839d055a3a0445c88bb125e237c3b486db090e39dc3968b1506860dd41b78b5703ee2ed258ac5bb0fba1f7c42787b71cfd1da615688bb126616ec2df91f71106113c3ee87df1cfe17f43db884f0e5a39dc22c8e73077e011c3b48c30953716e42dd8b151c5e2a6c73e86210dee33d63918e8095371c1c30d8a9a962b097405385b9051a0a447388e7d073a1c1c30d82ad117a22a40f8805100aa03cc588c1191bcd2a5e73482491cf6029c2dc90651dd639f43838a971cc609ac30d8a9b1c5e03dc07d80fd00a247ea54dc5b900ae47f407e81050212379c73b8429162a13d254bceeb1cfa39a49078e2f04e242447758e7d1cd2483c7178271049239ec38385b90426379c0828b11152e2a6c2438e77162b1cb47404b119dd639f47348271049239ec38382450b72031c5888e77090e33e467e8cff098e197c67a4b119cd239bc73683a51bce150c298818702f62c4458a872d0771419673482491cf609147378e790e1e41949078e2f213239f433882710c2644e48ee80fd055e22e449786db090e39dc08f821ea3bb39e473e86131cd209c473d86710bce1c3c2dc9217055e2a6c45e88bb23ba1cca90bc5e70e1e16e40848e771cda0e9415688bd1176477626889330c7e))))) (q (q (q (ReplayFast.packedGroup 6 0xf2c2e1870b066211d406384b88b87132c46085b9055e03f42d784b9097e13546dc86b51b4d16be2dc847509e112e62dc84b8899723042dc844f06620abc07e84f108ca12e675b8dfd0cee230c1168e43012a29c2232c5b9099e12e42658d96866323042dc87030e1613bc75b8dfd0cee230c1168e43012a0cb608c8a70813f0b6c20183cd079613e42cd844f118216e42d785c30cee230c115822d012a001c050809f0d3e17943858465120a23a4198832d1df238ec7458df30526046402d80f48bcb16bc29f8531055e186425885e5085518662328905121e23a43e786dd0db2186424945e58b72133c25c8a770cbe36e22e1ceab1bda3aec2148eb70e160ab41d28ea685b70b6c33b8eb281df001402384770c0a0f8420185c3118a03ba002c1cb000a0732077c8c10c0a011c23b83e101de19dc44c9041045a025406680fd05560abc38585e507523c0a2f2d1db084237f22e1c8c10806231407786770056170c42d81ca81df3aec2f280ee918b17b43848613230607322e1c403118200ac0e588a1114621d449885c30bda1c24309863e918316e412e826504d609c440ace851c6a1eb603280a301f5170e2e18ebb0bcb108475b870b022e0aba2e1c403008e08b404a800700e203f406642db8b723acc77d8265118608b413d8e3f012a001c786869f1d1e0af6032829301f503be6f684271d7500162fb85ed0bf2170c2e085e5004e000c002802b006a1eb4132822d116623140778efb1cb63c8c16d8ee506520af2077c47707c220540778f3523b6381240acde5084e3972409c1c1117a22e48189041039e072c0e68003005600d42f285c10bda17dc2f9873f04921eb4132822c8f5b3acc72a8ec708ee144c8a8473f94f23cc2247c0db047206ac12d8e1b04a61b54247870320ee22f481883a783960e9c0e6448f8daa386c24781cd1142226c42c88bb0e7e0e9470c473f8b720c94155870b01fa388c27a84f308de100c2278e2100720f2a36ac25d04d609c4707920f1c11123e2dd85ed0bee38947158e2d0f6e1fdc4274325855a097419243a78bee38ac2f68e250bf2388401580351bc2257470543258b720ab4158827101fa03dc704428380ae0a0c34f42778b760e4a06dc0db047206ac2dc8e151da60c9412a8ea1153622644519089208224c41a183a71dbe230c71b80a301f601940288e8704ee1a7a1d3c5b90b761b6c33d86fd20321c0476d87030e423a1c30885ed0c7e3b6413a840f1c6e37bc08c80f686870d0c76f829505323a1c13a8e368687097433b88c3045a38dc0038293064f1a7c743432581b63b4c70a82390356092476e85f3039a2264844832504ba0a34143828f1c6e3a1c76f80570d3d0c9676e80a71da63b442dc85bb064e0c941a186ff228a3b7c1d38b5d0dae2d421d3c2ed0be6073444f88d11d9e0c6c2dd81b7074e1b5c60e448780be00921d3c5b90a8614c460181b703762bac8668a5a864b3b441a18ed31dba17cc0e6889f11a245141768324864f3b4c2dd832705da0e5a193cedd0be607344518959113e23440538ed30b7216ec1938b8d17022e141c991df0dfe2dec76783990cde3b7c3e7831b063a1b3c2ae878d0d361a642d084b513210c9e768832706870e9c76743279dba17cc0e6889f11a20c9676781a106350bd684c82188453383c704805703d9036e11482391c2a3b441248edd0be6073444c889f2112234446f80db1d0e05cc1798ece82e709740f781ed0c36015c76f82911c6d036e76882491dba17cc0e688992112227c46888df04ba228c4ac892f014e07042dc85bb05160a2476f8e37156e036c0fb817305ea0c94605836f175d0c962dc85bb06ea0db46a342f5891a06746ef8ed106aa16ec17a8bbb06ae0ebc5f042f5864e0c8419286710b5e0dbc40a86d50d9e26ec2e6869b0d3216843ef873f0ae905ce33885f3039a227c46088991bbe07042dc85af0b7606745e789bf17862e9c40a881306c61b543678487091e3b8c1a18bbd0b9a2f2476c872d0fbe213476d81731d9e1eb417782f5124a220206dca9d01b606745a440db9da20d542dc85bb06423b3415f8ecf07362af41ba8c7713da036c01280c314f92af61d78b4a953b19c41058a9d0c22189c76d87050db20dbc1ba8b46956f3b743388ed10b7216042dd8577003607fc0fc8a9d06423b3416787411dc220343ef8699190e1b3c63a4a9d8b762d2462c8c6091bf029c2dd823d0dfe175c2ee85df1dbe2a74743920f1c6e0a1454b8ab7003607ec16788df1d9a0c846764ab786aa15042a1820d05da0c3c76782bf07360c6c012803b008637bc0bc8e56953b16e430d828103e2014402b80fb1c6d08a611c81ab0b7216ec70a8ed104aa3a841918a9b11324224820827b1dbe08a437e871f1dc508a612e822b04521714003809b03e238dc14b8e869537070429f85410a8614c40e781cb0b963b5401a8ee108ee03bc72b4a978b7630f46258375168529e67008e5f1e763c7c4aec51323d923ae4298eca917f015c0f845e7813609d41168e97116617cc268d031039908e60d58e0d047213442f38e7d0db609541a2834b19ea16ec45f46db8c4216e42dd867b0e3a1bda2f3c5e704ba399c2dc86770db60e641a28e6f04aa39a453c8e7112ba38bc04d88b101fa23aa4aec3990cee09742dc80a30526398c30d895d11620aac00391f894f3) (ReplayFast.packedGroup 6 0xb3a115c7b723be175c7fc84031dea05ec03b42278b0216ec2bb811505560abc1cc870306623d0442988550ede20320f8c02b00da070412a825305460cb4113822b0db6086c0f88243020a39148108e30848719ec36d85b90b760aac15787030dee184416d9021097107c636d806d0b7214fc298832305560abc38181f1018e046c21982431b2247cc638424387523c020f8c24303e10c8e2dc80fd022e03dc14c81f10e061c841568f0f073a3c020f8c5b9014603cc028867b0b761bdc30881f11d2611d48b9422b8b7216ec7838e9900aa07b40f882ed0b8a08ac1918f1707220e6415582ad01fa045c38185e4844f16e411380a300ca03cc07d80fd052e0a4c1558f07073a3c5a113c5bb09a23c1c7248105044e0aac194832307323ba478b8303072113462dc85bb0cf618b437b87030e420abc08281171c850cb62dc85bb1d563b0c36d8ebb20423a1480c8295052e3abc71a839d020a0aaa151c06d0b72097419680a301f603dc028806501fa01bc0ba84d104be0a8c76144d19d320a8e36d821b0701002e00280db047206ac2dc82a304aa094c005825d065a028c15e80fb1bda019412f8de8865b09742dc85bb065a40642688e3504be38c2268c26304d23a12196cec304c63922005c00b1d863c1c70182bd1c92026c19680fd07520aac45888bd0b821342196c2bd1c9209d474c803b0b7216ec1968f330bda073444c889b208222ec113832906463ba478b830307220e6415687030e2617968df8f2c865b017c109809108523cb40848242857b16e4196400b8b721b6c0058ebb1bfe0af41968e44857b1b6c78185b90b7609d474a9019052a0af478888b906464104113400b8b7216ec2f681cd1132226c82088bb0bca37b46f9800b1bc609d41138de90646406414a8df4801716e42dd87070e061c4c37e800b08ea046c8b947078b720ab4157839d01fa37d414c80f68bcb17b40e6889b117616e415e87110bca0cb6051832c8bcb17b40e6889b1176179438382ac8e2316e423a8721023e13ca2f2c5ed039a226c45d85e5055e1c1e3898eb71c8609d474942bd8cf616e42dd9019052e18b437b87030e420ab42f282ae8547001406d8239054609247148de10db638942f681cd1132422415e848f891e383c1459098891f16e430b81f100a2015c70480ad052203ea15ec5b90b76097480c8e0f04d2382405682bc8547001406d8239035616e412d80a70b96226c45d82a304ba123c2e18e031e7216bc72486dd22761c0c38787111e663cb4214811f09e91b761d28ef48b87029c12e86fe8b5f16e415e448f84ba16e47838df321323a2c1348e3b057b016c07d42a3854603f415582af07520af2151c5b905460ab438185cb113242241988e031e721c3c3888f331e5a109621484f486631c0c2dc85bb0d0e1bf421286f70522184431082db0e1e391c45f8e9685b73a5445f8e44857b1c0c2dc85bb1e0a3c1c38786870dee188478142a38b7216ec1cc83a305460ea47828f071df217cc34390990e020e540e68e8b0c220bb444c908903dd0a8e1d183a904f73c1c1478ef8800b036c11c85b9091e204c0028249014e09ec16d82bd0b5e0ab415180f701e60a3402d8df5073a37ca151c23901b6123c4098005049209ec16d82bd0b5e0ab419882a30746170c36c45af8e0e16bc70046d99d160a1c77c45c38b860ea408382aa85470a8c3e285ca857b03f415e82af0e0e38022e1ce471c621c1c14382ad073a38f2151c6cb0b7607a430d828303de0a8c72382ed0e0e0e441cc82ac866308e406d848f10260014124827b05b6170c15e85af06620ab41d486d88b9707040e781cb039a172c01a85ed0be61cfa36ccf051c7617cc14186198f8a07322f2c3a91c76042478042bd81fa047c15e82ae8663036c11c848f10260014124827b05b60cc42e1cdf31c021c1c15683a51be10cc611c80db091e204c002824904f60b6c2d782ad06620aba2d7c5b90e061c1c38482bd09ea10a4798433181b60014083833089970e741cf8eec85b7029c12e826b04e20cc416d8de31c8e00ec38385f30ce20ac40e680fd11462564551869a85b716e407b920f023237a213dc249102616e413d825d04d609c419882db01ee03f408d82bd05610b6e01581cb114625642dc8e470e0e17cc33882b10d36393c07e82db089e13c427984030e5a231472243318662483c25cc3a91d150b6e2dc80fd022e03dc721427b8492204c2dc827b057a0ab415780fd020a045c7218f0101ee0e741468f0e857b1c2c3838f2a84f700ac0e588a110ea029c1248813057a100c16d827b01fa046c15780710e0e014c723427b8b7209ec27942db805616e40638115055e01c4383805100a603cc72342bd8b72027c06384f504f71c0c077c115055d027e2dc84f1099613ba002c23901b6123c40981ab04aa2304002889911424224820892f10b221d407782db0bf200e404f84b90b86102c13d84750b5d09ee2dc8eb71e0219dc461827b045a390c7878095000e1a7c15e8e928b8723042dc83cb089e16bc2e180fd020a045c72180a301e60144032869f1d25170e15780710e16001c75b8677045916be2dc84ef0b5e132e38180fd055d12e603685b90a7e14c4201842d086211d439484f301fa046c155807100a60cc61d48e3a813f0b6c01c85f90d1a204c1988403118a027a198c8c10996)) (q (ReplayFast.packedGroup 6 0x22ec44c908903920d2c1a280b701b61a340d5825703e2027c04a8097045208e408882ae84731a342dd870324220cc44298f40845316ec12e83930b5e1bfc71e826f1c9107c644d88bb03e2044411482391bea097413786ff1c0508e644d88bb1132422415792110662380a114c5bb07260a3c12e8e0324220aba0f8c5bb015a08bc6f18111072608e46fa409f800a02dc0e480db0d1a0d140189213114221ec12b81ab113622ec1a585bb045208bc1c981f1089e117422f8111048a08e47878f0d0846027a11cc26d0485027e2dd8345045e0e4c2dc809f09de09b478691db0471091605685b91c8638fc8ed8423047213ba114d213114221ec01881f12426226c45d85770a62113c22e845f04523c6c1df91db00823c9c387824508060f7c1f085d10c1208f4542825d19ae0abc02d81011c85091690492051e5a185c37f828b1d2508a622f844f0452100c21484231e3a1c3c90492051e42185c37f828b1d1d08a62dc85bb013e13bc278825d0e0603f408e83930dfe0ac41138e3d04e23c5a0d5c005068a00c490988a110f6036c0d5868d113242242dc853f0a82150c2988def1d4208a40f8844f08ba117c76c8ed523b6108c27784f1032608e41df804107be395c66b815100f60e0211cc34b068a16e42a085bb0a62004c119822f07c2173c30487010e621f044284229812a001c04b8e370b5e09741488289064e3b7a0f8c273017506ae34681c9016e088412b40f38c5a082206dc005019a036c1109213113230d48209089068a03be07780f30326395a079c2e105a63b3c7708ecd065e0bbc39e82b881b73b741238ea0819b0014909889b117607241a58345016e002c05382570222226c45d88992112033479c80db06620aba06dc5bb04ba0e4c84c8f1504ce3a5a066c5bb24220abc12e826f07263c52053c5bb048e04440538ec324220abc12e826f07263aba053c5bb014e0c9415740a78b7216ec12e839320323abc1338e8480170014909889b1176228443d8899208200c40e4834b068a02dc110809904ae03340058261014d002e05b81c90442095c04c9213113622ec450887b0062044400592112401002e04c85b90b763c5c33d800b04ba097c80c8e8c819b001405b81c90442095c04c9213113622ec450887b11324104018834b068a16ec1c9825d014f481c116866f0222002e2dc85bb055e02ec381844f10a61afc2e786f71e8100162dd8239000a0d141a580a70016094412285cb1132422482080db01de03347008ebf1e2a0af41c98e4704ea230c74b82951e7103be75081ab1da5033612885cb113622ec45189591132410412285bb03e203bc33a822d013603343819211063a214c1918392819b02542f982af0d3603f422780cd002200ec0798de281df37b419682bd055e041c71a40db8b96226c45d80db045203bc16d832d8b760c9638188ea81df172c44d88bb113241042dd80ef057a37c41cf82ad0e06214c70340ef81de16ec71c839f055a1c0c4298e4e81df09d42dc85bb01de230c33785c10cea073479c8e97113618b445d86f71de61c0c83542299bde3b7475082bd0be619d471b81cd10b603ba06dc1f11bde3a8415e82791c6d002e70a83a71132226c84488bb01b6384c1148e1f064a1b540058e28864b091c1928e2906620b6a192d21107460c92114c5bb07260e4412e828d050e0bb411440db9c2a14fc2a085bb0a8614c406d832d1c3a0e4c12e82ad03720aba196c26105b70e8c15640f38b72025400180f3039603f444d88bb055d03be13c809b0459029e05380ef1c2909ce0d181b9035306ec5ec40ef814e08e401581cb11324104844800506960d142dc8251048a3b7475081ab1da603bc13c825d04e638dc3d68e8681df19d42f9802b0396228c4ac88a110ea226482085b9045a001c077869b089e06a476682d31cae3b3c0bc807300de100c07e846509e23b620d5c5bb06860e4a077c5bb0e06214c77140a7847200ac0e5889b11762264844800506960d142dd80a7035609440f882db01de0e4c08a82af0e06484442983239e823b2c79e8299052a19d42f38e4e81df03bc18ec5bb0e06214c78c42db8056072c44d88bb0b76045415582af073e1c0c4298ef6848716e42dd82af04571c0c90888530dfa3d020f8c5b90b7609741c981f104c209b41338814844f16ec1b3836506b22f3a0f8c25d0b723abc131825f1c7a1eb474641ab8a7e15042dd85430a62384c08a80db055e097413083931c39036e2dd870310a638b2053c245048e029c71492110daa03ba053c00b091e0cc471282af1dd604141488e08801716ec12e90990726383c1338e1e800b08e40d585b90b76036c002800b0056072c44c88a11146226c844904110ea24c445d81f1014e096c71486810db638942f6848f04ba1bf438087030e4218441218e22814f06ac11c80db000a002c01581cb1132422482088a110ea226c45d81f10b720924053822704ba08ac07e810501ee1bfc724422b81b6001400582390056072c44c9089113622ec0d59041114221d40f88249044e170c11542a380aa07ca121c40f0c7d08ae06d8005001608e401581cb1132422444d88bb03564104450887503e20924113825d113e21dc46885810b7615dc7838f390be60ea415887030e1e3ccc7a0822b101a3cfc42787df1dea0bac17387a9026e0c743ac82ed0e76) (ReplayFast.packedGroup 6 0x1b540f3470789da19ca37fc1a713cd1b961df83c10ace10c2370d17f20151b6642485310db20ee236ec1a70346269236cc56910920efc8f78017004600840c886d9068e05740c146d9878613fc2a185490f7e1fcc401858e8a63069c29846d586920ee20afc4eb02bd1a7e8ef82548d3716ec27f83c10b831e942e0467d89ba057e1df83c302bd19ce1df83c10c2702242b3842c8bcf13941e183c1222d17960d389da8b9715a47af45c58ac2145a2e1c56909fe0f043ce85c182da152a2d7c387063115b60e8821e8a6306844d644f183a20b9a268c0e7089212a2265c84121a5130e8f886bf0cfa20c225fc54d0b7912e62ce90bb0a19123e28983e288cb1934864445d8fc615b43f444258aae24aa1d4c5430a62022c0c343a7874e0e7c54743a78376068c5b643a38b720e8c1d38cc9097e33021d3c4c309aa32fa1d1c5b9151e2a3425d8a88873f069c525439d8aba32347a9439b86f60dd4654438186ca2b6c0db8b6c86cb069c0d08b0c86b3011c3028c56835f06bc52143438dca1b842f14331872607dc188432f834e2f6a196c1a717c10c9e55a836d155d0c960dd8a3c8647180402281e2863b06d40de8aee85eb001466c4237851a08da16dc601042a00fc0f142278426089a15cc8a110ea01ba157c5d70d850a7e0db8af48507306c140c1a1167909ee214809084ef069c69c4273834e2f2a137c385075d098650c8251834e271a123c1a1034e2cba122c20b053d08e65ec81b715c907c60f88be084570dd469b42278c4e017c10541738cea08b2070ccf1034e2df206ecd8901b7069c5ef40cd834e2932053c14720b9002e02f862704110016002800b014e05cc07080dd04a2033406d85b90b761bf405b81270e4a0ee206dc005001605cc07080cd0456091c848827104710336002800b02e603842dc85bb019a1bf406d824701df16e42dd824501de312a06dcb57034e31f2066c00b000a02dc06d80a704c205cc07080cd01ba0e642a185310e060e040ba81870b5e025405682590e3e45141768227056222f4467831b1d4e480477a4261814e002c1dc42518b7203dc5348a4914e6037c115c1971c7503762dc80fd01ba03dc0888e3681bb037462e40cd82e6002c00280b704b6094c80d80cc81df16e42dd82450da631da066c00b000a02dc129825b01c205cc05383990b7216ec07780cd048e3bac37e90990e061c7c7739213113622ec77181010561033605b825b01de09441cc85b9048a090c35a80cd188e311462e8c43096a29a4130822b024d098676c872b1dc5033605b85b901ba09c436b8e6914e63b8c39380cd024109462dc85bb16ba31dc06f8c4a848b1b443678c44848716e42dd8c8518921b5c639422b816e096c2dc85bb04e2312c62289a10d9e22f462490310e56484c74040ef873238bc71b9213113622ec08885b90b760ac415587030dfa392436980ee81c305cc05383990016001405b81d104b6094c11580e10486484c44d88bb048a392471b82611c8a09bc155826b04a2084c718426f8b7203f408681131bc6390c394842484c30e6438481110561094671b8399016e16e42dd8de3021a0ac436986d102422b32122c245047209c4123c1971e0d09161219213113622ec1cc89a10471038607080ad0b5e085a121c1971cdd03762dc80dd01b22d420b9c0db0016001405b80a702e6094c0e8825d0732089c1218eab0132044445882ab0b8a19dc45e8f0711520a6414a8e3b15823a2a121c1970009089e7508ed1210634420b9c1730016029c1cc8005075e0a3412e823902220aac45e88a9032e089a11cc1971da1089e13d8e3b05061b620d5c355075d05ce1aa80db80160ebc05340cd9db6184c38186b50d5e1cac90280db080601041f040a78016089c11c8243044e029c0058005016e094c0d58287051e0a34066824702e60e947378e3b048a1b620b9ce6902e61f1490942479cda38e47448245a4261f1414141ab8356089a121c00b04ee089c0d5823989963b441cd8ece84571b6c17a422983ee07e48e485e10049089e53d82270a8614c40d381a303422ae48668b2e844f150c2988bd9036e06ec57290cd14a9086e0de81b914bd06ae0058ed31df20e9477840ef8da231da06dce691db23b6c76b84092411033678386dd1dbd029e0e88a7b03a206940de8b54812f0dec1b78bbc8017002c2a1853103a20b74725400b801639a433980971d01027e5ee81a71b0d025e005834b068a00142a085bb0a62214c428819314f6394432e82e10f81002e04b80052426226c45d81c906960d1405b8257013e002c053409fa426226461a9041211203bc7504097813e0014909889910fa42240e48345019a036c0d58edf02e63b4c10d8e87012e38dc070c289241d025e04b805301fe0674070421b80aa1a7a0b9c5bb07260e4414382ed02e63a1a0d5c5bb03563b4c14783928357036c03685bb03560a441458e371d0e025c02980ff01c205cc1bd836103e30db46ad41ab952e3bac84c821a81b716e42dd825d07263b4c8aa80db1dbe1a1c38090990c220a8c74340db84ba0a141408e37241e3a1a066c09f000a484c44d88bb06960d142dc85bb019a043406d825d072608ac12e82b1044e06ac78b86ff1dd642640568f111d1a47fc71e41ab84ba09c41358e3d241e3a3206dc89b117622648448239055d027e00292131136))) (q (q (ReplayFast.packedGroup 6 0x14763be83d90a392556275812687af110c26f847e809f0f5c4aa918b2332013a71ec4b321c538ee4f78e0c990b16746424e39818e04aa71bc563126938d63748e0c8d93145c3648a849c6313b439c48fd899223f2217c3c5085d08ae1bd822a90330f1c40c48fd8b360f1c31d88fc903315442cd8508828b05ac0a24463922e247446e890b08c6206207fcf791eae03fc7c24e2f90a23f0a715c1612019138604684e09c53456c6974e258f4e40b2711c60507b923f62ad88fc9c4320f47aa497d8fa220f44be838d1065387e1fa84e31341387664c817e9c3705b470cc08d201938563bc87670bc5384e2a890fc9a6b413c70983e091fb142448e864511fa25dc7fa444d8d1211323f0c7e11a691ef61e087bc9c27181412a4e0f8b3618ec8a083630c8a14a44bb8c329c1b1e941c588389c171e941c591349c13149c4814e058f4a20c2701c5fb0cc533b60e88cec9a9f10e44bc436186d20d846a74e0185d6180c3bf4dff8ea61f92035c06b00492a363e8883d151a25f26fec7771509338631d84c90e3107ee1c58ce080f712dc06f869480d725140fd807b01d60ff40354df58442094a6f9c4b701be067c85886949be310e448788e90a4e264a1adc35b1aaa0da46b8435b86b60dd46c54def825612740904deda2fe06026f4c20d07f618b42574aa98b9e2aa2392c5e10bbe0f0c3924de78baa176c33146ff8bb60f042ef83c30dfd3796095812101da13ba6f1c0a31bc5118e2b8846288a716dc0c787cd08a5378e02d80f09bc30e2489a430b86260c2c3d082cc9bbf02248bc4ddd8846108410f8da9809a43126ccc63b1e95356e1ef83dd209e01042ff821e8aeb24042ba4d478092079269bc4e3229d071e045821c838b07140e383389a4f0a3480d4d0183a20baa67fd1cb05cd33e609b82cc997f18ec65f43f9816608f20a2c3f9028906767ee819d1f1133d60778f4099e701ec8884ced80f607ec10b4ce999d20dd41b68d4e99d335c41bd8d3899cb07441294abd907e2af2671c21f042e189c7fc4cbf854e338a654c1d104b532361dc83af070e213a643c421209932162a88cac98ef181c0f24a718b1e1a0c5384aa98bae1afa193c32706ea0dec5544c5d8f92317263ac38720a131ce185831302de0b32638c609008e30c2183c307060a152a637c7a5106d31863e6895d21fd31763d6906298b3174c2ee86be98af0e1c1d7495d8b6e2572625c5510ab6366a624c439096a1b5c85e881c988f19146564c458116431a621c8450771310607390dc987b03b40934b7d908a0eda58ac74905cd2c463468258959b182c0f24ac5958a0dd41be8cea958b35c41b88d0a95833fdc4c44abd8fa2202a55bc6eb01da12aa55ac5b907ea0512047c08f043d2abe1b9899095471a8c2f1408fa17e023a54ec375211d2a6e1c383b2952f07441f94a8da04a202a53ec3f509a1114e44386450b4215443a9850908a625e253cc389075d29de25584af07ea13da539d1f122be1afa538c6f508991f863a98d2688a7114c3f04a69898e2b12521c389235124a64aa81808d2b1b4c8b746918d2a1a44494430d8f5e0c343f04a098c92194c5494a0383a2085a4fec595185527ee2dd84fd0b521f4405449f3817a030c01249ed8ac6052481d496992d2087a09dc169027526fe297853d0305247e29a891e937b05ac03549bb89ca453a409c16d1026061a3f9c0890fe61b924d0c433085a17fc618497d8fa21ba441e883092f313e42cd890280ef054486b407580ea000403b495d831e25f249ac16d219924be1c587a502da411a3a0c2eb05ca1d04167492b937a0092492c0ed0adf138c84241bf8b6a2374491856f211906c62cd9140835b06fc0d681b1148906fe57781bf147921862d0916286c7153c4304247908224d2121c1a5048d025e1b1809681df03bc12148eb9b22366246fc4c123e50ed61a283b491831e544bc487da29a452227dcce51022455a098c4fb026111061de844090cf0ef443348778b7621f225fc34710ed123e2c984be86131824247413380ce0c2202ec05d0265073e0e081ce879f00cc1e743d58abe0f5245fc7cf06ba423245cc2b3066e088412c82d104ad22c63679191103512b625684ab07fa463238dcc2b09a624f44b1871a91531e8c3cf8a9312a620d20a2c4fd0289128e25d83e9092110762c780af09450186030841d08011dfe17582e50e821dfa43ec4ff078215a43cc854a90f31f3c8f148779092216e3b78806902b21341dc48138a6a0c423e2c7c513f9200e501875314111fce2ed85d50cd21c1c33247eb810e199a3f4c4eb08f51f8e2a6859d0ea621e428647c593e61a5c4fd47ad932a221c3f04781868a0ee23acc355076d1cfe3cc884324191cee27486728e570efc2f085d50ac6145c4f881510f011c963ed858e8db3176c3cc88430db11c862b48f428e2308f412946ff8df212ba36cd10d10610ea629886dd0752021c37f43a98e421c4429886ff0dba435c36c85db0baa00741a486d5075e231c3318567226e0ea4392820d042e07440d38a048e4b0d2400b85e1004600840c882cf0e4a05740e8821705ce0a1c393c7f704a91c961df83c309fe16a48d089f08e2314c437f86dd21ae0efc00b83c309fe008c010821f0e221c842b6815d0b52158c0c389f10a861fac8de4721834e27e238fd1c114611c4600b85d5187e) (ReplayFast.packedGroup 6 0x69474443c9834a31921b1c42102450d6e86085bc837f2a444a94131848606940d3813107de06fa098c131034a069c6be8243001e30dc6c183630ab636141e490d7027a06c448b88dd1b160d6c8478d54879318ec3d48855080619ac6cc83df21d205347c081931f1d06fe0d281a703160d8c6c5878d0486003c61b8d831afa04c42ad83c91a7a05941bd8c6521ae04f40d88917111a23740df819f103a0f9c1f480d50d96218c6bf43c9834a0d8c0d38d8b0f1a04c46be8243001e30dc6c1855b02da05fc73c813d0362245c46e8c65130e07dc678911f1aa90d8e12181a5034e0fbc0d28243001e30dc0d38d83026235f41f68d85099218ec1e4818b078e168c2ad84030f52319486b8e47027a051c1ef81b106c6245c48e83e707d222344858d7f1cf205941768d7d0fa235541b6819f01aa10141c68fd910721bc433185d3059e2d9c1a591c2880b1bd46f2897b095d0fb60d28243034e0fb41f7c08718c90fb6007883d034a090c09881a707921e3c0b28d7d186e360c1e384f90ab6100c2db8c6521ae356c09e8f650362245c49183e9080a35fc2728fde87930f2486b8c64879334f43d28d7d186e360c2d18a17142a156c0ba813d0362245c48783c91b0a18ec26488fd1c1e0d8c3aa874d07d60c6c46588cd0b9a1a4421d907087931f4441e8d81106239dc6bf41318486003c61b81a50262114c044856721ea062c2db81a71afa0d6c6c18d8b1aaa34f43e78f5b02ca26544cd8979070615ba098c453048602242b3897d11c243d40c5800f186e06942db81a71432285450b8d7d1b0636146aa8d3d0b4613e42a8836d02ca1e3c74a819f111e224444986451202244c1f38c6521ae391c652813d1c3e26840b5850d1e9a35fc25880250e9a1d541e483ef07da45bc04a86cd10ca0ad40984e95834a090c0448567034e28644be80d518ca391c652816b004a048405e8b6692fb05a40a3818091c3090c044856721ea003c61b84ed12fa159c2a288e1029a2682452c7d1107a2292747c7d1107a1ab47b088309d1b05042864c61816e3182745c6bd018e0d2c6544e21869634026c0c7d11c41034605480d0915322a44194c3189763602302c60518613a1e01585f31fdd39fe4f981208613012c1844e798a6a430a4c3c21d130e085a71dc51720b22a123d9c78d0f6538762d580c70d7a0f5a66dc0e501520482656c1210256138c07d404f8ace053c0274c61824204ac06a84b10925311e359834c92ef1d9471d48f589d238e2356c83d0fa2336a22ec0ed0dd6218a007c1a5001e069c6c4400f834a16dc0078e7f09f21d4c2a882430d5a069c6c28c471a7a05943c7845d09be13a46bf8d7907d218ec47a445d8aa21d4c2ce89771af218ec22e49778aa21d4c2ce80890ace25da623c243034a1ab40d38d851cfe1d4c4ba8d791a2e311c2588e870aa216744c689891bee2c2c8688cac988f003c12181a50d5a069c6c28e7f0ea625d46bc863b14321ea442b85510b3a13e46aa9049130626344ae8df7086e32b4284813d078a435c70e866b03263e02356c00f048639fc2a8859d09f206942758c4708a6069c3568d3d0f1e318448b8cad18ca04f486b4c6182ca16dc46e892319260f9c1f48c611b151ab60d281a71a2e090c00781a51cfe069c50c84eb0aa21d4c2ce850509f21ea46aa9049130626344ae8df7086e32b4284813d078a435c0bf80811c3a120c35a86ad06a2078c3bf4e1d82fe020486b80c7017e0d4470e905d057e15fc17482e508f2180c0f14c47801e13ac1218e7f0aa21d4c2ce81a50b6e02242b38e79034e34f40b2878f12ef425431a87af02fe25dc09e8c469cf325d4121445d8f5e384c4bb83c50c8a221c73c8cad032a117273fc1a51cfe069c6c14c61a26235fa31bc1a718c912e635a825a88a706940d38d78887b265432288871875101e0e88e48861b0fa42598412801f06840d28e7f034e2cbc50a8a171afa360c2038d851d1634f46aa878f02ca1d4c47e86970aa213e42d2818b0b6e1f34229836d18c212e4186888f1102067c21e8439027e050c31b8059001d3a2e3a98d8511fa35e44bac16d1949101e73f81a5034e360c2a8875309f216946be81a1165e16dc7458d3d02ca1e3c20384ed0112159c84a86350f5e384c4ba83c512460f9c21644078f1e360c2a8875309f235f46bc83c70a12384c48b86351a2e319449190d7010e101c10f8d5b05c63d8a745c1a503422cbc0b68e8b194a35e2745c5510ea616940d283c70a121ee44c48e869cff069473f8e89834e345a075c0eb13e53a1e8248d548adf067c21b843901aa15bc6bf4e7f834a090c0d38e7e9d0b181430189f09cff01dc6324e7d8086055a731c4bd07d2037c7314e7b845e335a73cc68d0906031c5b34e778d9638f2739c83310621ba41c64d6793e6094a6b0c0d5024d2cae0db8b2a9abb357426984bb1acd35766ae84c11ac139c60b2819e9cdf0e1c5be4e6d932e39ae49687ae9cd3021c0954685a0c61a146424e67927e47a2731c3710da644823c4c3e90f11397e1e8847a92d3022c32f896922b939764c6893f1855383e2648e0e80b7016c0124e5b810205fa72bc4ed08593956275812a9ca300944f980e50241392e86d847a9c93021c0c3821f042e05ac8954e47810a39160a6817e9c8711c48744e3f80f227cc093477d89d6120a198c331061d)) (q (ReplayFast.packedGroup 6 0x2b3a477c8090c3a1efc31187d480ff05ac03f900a81931dcc2fd861c81830304064802491cf12d48d18e89126d230e47381c2916f1e6441b458d88961a2c2c680b488b317fc1f143cb88b2102c1e5475d8a0e1d74477875a911f1ad4241421b884e19a20d4c1a9034a068c0d38ab88353086c0d48a5481230064009809090ff1cf415d47278bee00d47f740e38136230c071887f116d1c561788eb28dcb1b9c64591128d2b0a4c6fc46698bfe19a2332c5670f7a009403f842c8cb30dec4b5440798fe069c5ac43f7827a312a191c93711ba42b2027c0890ace169c1e8820509d2013c21681490f7a02fc83f4289830643e40bf41af84960c8a0d6c1ad15ca06bc59741f587ee10c209ac135032105861498161011223d4805817f02d205ac0b6813d05121fcc4f98ddf0242101c8c3814d0092012c8bf8659051a349c12b8349155207d232cc635075e0d243328e2904ee196469246658e2a3062203c089201605a40b582890fe627cc0908ddf02da05fc0b088f5195a004c056815d068a1e041d7825304b2077430286651d7e2aa2144c08902fe402c0b6816902c2159c144840716a2392232cc5510d221e3c6864289811205fc47a8161188a402c0b581691cf20a4c34a8121025635140728ddd22fe196414481d103a628140124695811205fc47a8161027a402c0b6816b02d20a4c06180bd13e605743728a33144e0d140e88a2d142218d42d182170aa21e3c1148b150d210a4e0b0808911ea159c34a8935201605fc0b48c450526030c05e815d068a1e040e88407075e085c1c48229050e213c39382e685271a5404488f502c205fc622900b02d605a473c8567126a04840958ddd22fe19646a28d7319360a2610b829305120edc44782569ae702242b38d729a8b0224090900b02d605a40bf8567126a0d241d78d451ae7101c656801302b935161498217193707445a8c1d302b91a560b0808911ea1fcc652816902d627cc6ef81210256035425884e30b322d4464d81a7183e2fec6038c110a9a16f449b890f0d2a45bc5c486cf1486309a5a8c557011223d43f98ca502d605a44f985990256138c25881211bbe16f449b890f034e2d5c06a8b4f16a22d1434a90ef168605348c34c9b9126326c6a282730f9a16c40c6833f034e2fec6038c1110c210e427c89269a8b372c6b98dc11b6a307c27c848f0872257449b4d4396b62d5c34b8b4e976b069c5da4a73834e3042449c1a71849223e539884e8dc3069c5a346658112159c80586e10a8e395c3324591834e24aa0b0c1610fe601dc5028405834e26e21adc1a713a9058604489ed02c210144f942778b4616946d841619d86022409584e30962048406a8ddf13da13f447a900b02fe05842a1816b02da05440a791e7004a461c05780ad0b220cec1ad82770316069c66f8377033e223c44988871226350c6958d451ac601ec6b24d4590c2347a6a1cdd31b7a37cc6d8427784ee069c67342779a860dc413b4715834e34b21adcba116ee2e7c38a835b18111c567668b9717222444443886086b7306c5fe85570b320d6c34a45919d8e03541d783b904b20d544128d270d1a2aa42c7820d0b22087431a87151ba1350e0c581a719ce35146a18df31a951c5638a85570b7a24dc48781a71d9b2e5c5bb8b9f0d2a2e6238acb9d0316067c449896319be34ac38a86d31a4537465d081a7031636ec6d78dd11be6341a763c84f072e0eda761c089024227b41a485a9009e461c80583af077205b475fc83f072d3aee0d38bb69d6f087c10c805f04193ace8448c350546171c15d4c7798ee09640ef4eaf8aa2155c6924d0f8f1a1e3c687432b8aae18ec615832b0f5d3aae01f8ea78c020792750d0d7010e30e410b4e998a0613f40ae49298ac6053c4944cbb831e05941b6819e900b16a43558cbb1009351e1718d469a4f3a6412d8d2704a53a660248c7703ca09642e880ad051a08f24c2c56313092d7e64781a716bd3a5e25384ab07fa03c274ac5690f7d257e0f5910085ff1e5417f485b8696216a26dc4db12bd3a262d9859521d939de27e85010f0d39ae3d28838892b125c24a8529214538ae375890a9c1f345c0d38b929bdb1e6442090e098bb165c2ab878d20c6264462e89970e1a39aa3afc75f0d59195632a864b152525263b8856112911a5625b869498930e246244c4b8a9a452a466c54d11991a262ab8c4a8363153c0d843f98d120fe22c9c55b21e511f62c9847c9617153c5854de58b524412114c137045137862599074931f16d44c74dcd8f32210c6f04445888a1a2a6ccd1ed00820f8c30487c09b03096463b82529af70f0c1df84809aef1f243f34cf18dea242a31bc6a90df104c631b81311af518de269863699ab119410f4c9b8b2e164c6e64c49908a44ba618c561150d2a461be919c937b02344de4a7d811a38aa50bc4e314f928561e39042937b159c6f649a189fe446a4c3c63b0e2925ee2cb82f6921703b426f84430955238631787e6919b164c28448638a06140416741f983f226f226ec44309ba11fa3aac5b919a91b361ed851687db1e941c388368793139488b400f801e0fb2098c4d31861003e0078131034a069c36683c88e9b461c09046cd9d162d9a348cc9b0a1918de2608d768b9b0d34452456f87f6152a229c1a50c6d10160b58ca4831306240cf43ef8b2a3122098c13107db) (q (ReplayFast.packedGroup 6 0x5c27f80230042061c0bf81910a86057476987250b5a1cec361c1a713921a4e25d89908b2315cc7fb82610b2217942828017004605fc0ae88430e420b841dc4591939a3fdc130807b0ae6022424b85050d2618d42c84693802e008c39f8a39109a483430e83b9123e0b840ae4591897601b47b588fb1276123a2b9cff704c201ec518823b13cd0b0e42685690f3a24647a18f4b159508ee426856921c2152486641c38b3216942cf8fde80f7070c2cc807a8387070c11d8a3680f7070c03d8983126e1c0c7fb826118560b0c39d86c30a4b069c4e589d90a430cfc430434f802e008c010801d0b210b0e1948a24838701ec4c18937139a3fdc13082c30b3230ac43c81c308720d3c0b68ca5092f069c4e4434f941a1cec50741c39eb6266448984c1091e1b3c2de8c2b217a14942908573087210fc24b870302ea1ea40d381c3069e1cec3618bfc869f0efc50f91ef1445070e7ad899511ae0dbc3e789971192412419f8b150fce0cd415b86930eb625b41a7904111a6070c17fc31f05fd0b0e3e7818d058628447ad836f132a281446b8ed3146a169419f88610fce0cd44fc8a270d1a088428fc0c7120d0b0e2b4893513cd01ee4e688dd00f608ec51b8ff506ea274211dcff704c21c0c42183290ce61cec258823b0586281203dc9cd1fee098403d88dd0bc2008c3e78f5b1fea1b3c1aa8375102e1e2c28f816d12320c3c16682d3075d147e00b802300420074495407b8e063fdc130807b0e761794194c56909fe0f0401085db0baa007442187210e7e170436c86670fa2021c86b83b707720e2417080fb1f020d4c125812080f7243c38189cd1fee09842b483bf09fe0f04010801d0d860ca428f884310ee170416186d90afa171402e83b707720e241a980fb0242092c72489af13c201ec4ee451f898228a451d8ff9031a0cfc74488610a3e18ba194c9cd1fee098438186c3098208ec4218a29145e3fe427c818d1d1108ee2ea85df0e063fdc13086c30d7e17840118021154e1e0411d87c51e7a3eac7f485c309de0b3c044900b1dce3eec66e832905c23f52553c0170bc217543c38fa319ba253a361c3bf002e177c2ed85d523de212436a86c3097e3e8c86b891f02fe2a9c9064ff7834a3fda7fcc7cf0f9a28ea7fbc1bd13a13fd63e786cf10353f7e1df8a3523de28b277bc77502a902e605c8ef69fbb1dd45154fd98ac6145a755c345195133463a48a2b8ac6334210ac2151d5527364e681a714553dae2aa8f6a8ce319c42f986992066482a7e3c1a7184d3ee62d489f095471abc5514cb180920b740ef4907868a09621f5c3e907d6449247bd0630ea64282296c15119610c3625983e909f2166c1e38881124614b448388f712260c327d1c02302b93e3e35a87349f13235c58a4f859f723f1c1788fa29f03085c895821e9ee7065c0ca8f729efb47a41f4912c9ef30de41f74f639332244c71e4f618c761eca77bc3c71ef91d9e3b38ef699a3054428d4b7396e6069c668486d87d212cc15286d319c221b44c94f5f82a23baa65ec385191d32263e4878d096e10e485986cf197a3222493c92710c13d564c188609c1304f47664cbd9c122652630c79510390c36186806d18c12a2e8cc907a92bf30bc4af4a89837625aa3b5ccbd1516131c544442b8cb615a490685450c3a10ac219876d0ed644727a9cf1f16d9002e109800a9e4316747904f4b82da21a41884f4382da061c622800c9e7f05ac0c346478f36191c3e14f3b870a003279cc1a716e93cd62ec87a71e670b341874f318112329403f817f02d2469a795c1a716c53c9e1a388c69e471b7c34546558f32159432a87c29e43153c2864f1f83462a3a78ec13d21dd3c6e021908a9e3311bc881469589da1a5278bc1a716d5268601080230322268278ac1a7199d29fe2d487d114fd3c462388c868e2b158c4f8412f825e1c52442c5bb10a90f3e2838033110a0f3a787c2df20f53c360438ffe91e740dc28d43cd8bf20f3447981ce9e0f21341db4f0590960d248b54f038f4a0c4a630c3e9087231848024f01810e048277dc38916f93be636b906e9237140c48d4ef78fa6429277ad1e90dae24dc48788dd1de7428c2514ef182823d32776c5610eea3d0a746c59f1d193bae3ba8c309dd316a42c74ee782fe247c214920c996f32dc0cd4085810a0612772c77513093b8631286669a972ed46a5438f871e435242dc595096a216a76fc5ab0d7a42da23dc44320060fd423d81190859351e2b2843294bb182c6a348b5821622d220fc41f0ccd1cbe52e872e9dbb16743a987449db721147054ed7811a402a76ac169028e253a769c3471da321241dc4a079a662e8a401c803140d17062dd85c09a671d4c5cd47e18fc234ca767c4750d8929c62dd882314e1188e311862508360f8c2b0866a9d9b1d4c8249017190939b63c68e6d15393b1e5c281a116253b0e90685fd0e413ace2b491089caf243c46e89931bbb14a440b4dd38f1a0caa6e8c79d061d372e0b6830e9b83212465c4db5923240f401e815c9ae7173c31387870f81351636088609a4f088412c4cad87d2458264dc345075d18be31791a2988b0e141db4b5185d204f40cd80b7159d2c563e6833f031a0cca42dc6d7087242f48ce48478d66211c42d4acf84b20b7412b406980d2082252ec5e90fae132a52ac7cd11b61f924b5ca5d034e) (ReplayFast.packedGroup 6 0x3ab417985c7135e3a8c15d8009134d26be29d853d03d20c4c43142cf8a060b3a4d3c1ed04cf099c74f405b807613fc28180a300b50ae6015817905723fba4d2c5a708fd180e3018e769347135426c8d9481e3007401080f092db153c64a4949827a06c244ac567011a2252417c545105e129a495c5b90a7212842c74927871a38141c949078bfa1e1247fd001071922060878070906b04dc0ab41ad835a2cbc0d98ab8835b06d40d6449d8ea6206207ac0a30236127403280f481c709f407148178f92317237bc4c90ded200e33e8e8e8bab00e42ea47f38fb23c8a0fcc07d03f10f3601c83cc8fd305b478147e58732003a3afc5531de11d6e33e875e879717c41e5473b8f323b0a392c1191bc51bfe2a98e8c84ef166413b444d8dfe01ea059c0b308991c7e2d389488bcf179c03d467d8cfa01ea383c9351c911bde2a88a148b9b31342e646918aa21a42366c5631bc91afe27f87248973031c25c422b86d208aa033d145041a019c61746938c4e084c79d82268bcb213445745df834e34c22eac5f922f6073a2e2c56910ad165614b921481a7034c34145258b4e1b3224bc79523c10c76148909c855b0ab483481ee84872f7c5eb875317b908e6121831d047112263e8883d106910560ae802502d624221adc1d120390ca600781a880f701ec19481a714250d3e2b88c3a865301ec4e042938b2a10e485e8e57102e24dc29185bc84171b3c779415f877e005c01185610b4e27c477b85a70b8901ee03d815f1466069c4eb415f882a1c1c14984150b322734194815f0aae0d6c26085bd1272221c322807b0baa1494395849704162dcc24489f484171cec6f3872b002e008c105808721ae15b40ae420b9bce178401185db003a241c2ef8c8d1f7e0b3c1058fb71f3a0bc41a745df867e27aa292c293082a16644e685570a4a0d6a2eac293082a2734194835b00f617542cc85570a4b13042de8939110e14922eac5990aae13042de8939110e191439581a713b21f348248c3b13ea0d1440144978376269c4b584898f9a30ea149c591139a0ca420a835b0b32155c26085bd126e2374244807b0042007424b873b05261fcc8e28f0101f6069c52189da892f125c0af84ef0b561d6c20a89cd0b32155c1ad84c10b7a24dc46e84890bc9125e19489cd02be10541ad85990aae13042de893711ba122403d86731bce125c31d8fe7107e179224bc673092d12263e790a686b7057c1ad841582be0ca403d89cd0b6628c40c686930dee28d43e685a5067e1f9451b84150da627fc1c485d5145a13e42a887531d9a412409e8983110e23a424485df14221e3c361888113ce29f438f45df925e279a2eaca351462177c2ea88770e56284451386bf0f8a1a5c789836d13a1105637b8a35067e16943e68693031a057c518807b139a16cc20a8a2d0e56289c25b8df11ea9105637b8a35067e1694349818d02be28c403d89cd09f215443a98ecd0f8a412409e8a27131a23fc493871f2376288486784148fcb28d42d990b31912265451388870e561f943a98a2c8def1a4c0af83290fd21bdc5168c3714091fa651889cd0bbe00842ed801d107e290c4e886fb13fe03ec36980df1f151bde2cf84f90d2606342ef815f146201ec4e685b3077e176c37b8a370f9e1b3c85389951332240c48989630872289c2d589271bce1c7c8dd8a211fca0fa427a87e91285249e39d89a5034627423f4c0c713f1057e0af87e90d25223e36087e68a870efc1e185428fd3057c383c1b7034e26a22a1c5a70fd10c363c683a882bf057c2c88329139a0c342a1878d0bc9150e383888f124e17942cc8557002e008c010801d0f9e069c4e4892b0976150c4c849278b321c1c1c283af076e0cec4258ff9034e27244ec91e91272221c3f289b90ea63db44e7488f8bca16640d389c91dea26ca1d4c5570f9e2aba186c405108a1e040d389b082bf0ca42c8870700f6273451083e90ab6223c508815f146e211477d89d102ca1e3c4e685b30042007407d89ff01be32ec4488e4d1201057e4e88a1102ca0db43c787071442156c2d9815f144e0c3451683a914221e3c4e883bf146a2814668913282bf057c39589271469223e4e683290b2227443838a21077e25b41aa8387070a28dc4ff87cf0f1a37844478a2692db2df41db8a3710960dd451a88f7145a3db4502492791ee28b2483c9df0c7627a2469c7530d8522de8cf90c11c791d6e2dd875a8f8b1f342d98439124d0ca619481bd0f89223e4fc887989d6031c447472b8b4e1caa3e2c7c5065121de27f83c10ac617023e2c1a513a10ca603d8a1d0652268c00789c68eb71f444d046dd831e398a36cc6d319591b0e3f288871edd03d614b80f48a631af425f407b8d8601ec29889a88d8701ec0db86938a62274203dc07b0b231b744e881bb133d0ec61c483b08ae70e5c1d7454386da0dbc4ed43298376286211dc84d21c1070e42188b680f73fdc130807b0ae6070c11d835b0bb60b0c1a7423b8ad224d411d8bb4838715cc03d8ff704c2070c1db884d06b5070e2b9807b1fee09840e183290476069c4d7432994720ca439f866113d1070e2a1857300f6070c2c8870706b5070e4e681c30ae60d543ca87cf0aaa1a4a2c8c3bf143e3f7450045438ae615341aa89cd1fee09840e185910f9e1e542a180890d85150e3ca88110a9a14140e18569139a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16c75c8e330e1e3a941d28039041e3a0c30b826905e20ab201cc0011cca2b3401c40a3812a37ac75481f3014502560368ea90002399404a80a38332394a04ac4fd0a0614f42978049011f061c0ad405f9d7201b40008e650a7214bc8438eb10862103462740518002399427e85030a7a14bc64b8a9f03a643340ad8b1702f2394a01ac403209500c60ca8ea88057047c12b400180023a92013c4fd012900060e480011d0600d47548e9f074a01443138027113e226c46888bb00be0aac12e808f1c6609c41368ec11d5a028c12a8b670c861a4c6f5803102f600aa051c50109fe17ec887408f8c4e3aa474f83a511c642a41768213063605ec6f5405f9d3e017c7198115022237ac02d8e1080bf03f40808105021238446f58eb50076017c109827a80a33a7c01a8ea9074a072475c85ed039a226c45d80511d7a095438786430562087c0838e3300b6023a028ce9f006a3aa475c85ed039a226c45d83a500023a0c0288deb011e016c719810705620aac381870904ba09b47608ec91d5a18b415d408f806a01c675481971c21014675c8e9f006a072427e806d043e190c0388253081a0d6475840479d8a14ec2978eb90f821eac203403580023a0c74f83ab006a38440889213113622ec15582b104ba1c0c018808f1d721c3c38487131d7a3b247608eb50c5a442c33d8e330df209b44148eac80633a7c70881110756484c44d88bb05560974450887510f6227c468803100023a0c6f5817b008e0c6c037862705da014410640359d3e0eac01a853d0a5e028c6f5818702f604540158afb01770d14321402b9bd600ac74f81c9043e035c75e8e87114202ec43a805100dd035e0008e830c4e00ac27e83590bf63ac42fc8fef113e22844688875063e01d43d484030816198c3948eb4817707240e5889f1136234445d831b05560bb412e8f8081473a7c1d5803500023a0c02f805b1c66041c05182131d7217b40e6889b11760ac4381870f0e263af47648eb50ffa3b3a051c4ff0a06190c1a289f314d90256201840d081e3ac47218eb480e300ac0e588a110ea000474188c500e23b042ca8e3280e3014c0828070811f189c70881c90a0213fc27e821323da190c75882570bf62a8c33384030852175422d8eb4808f3ae474f8e110062072427e8deb043e0434321806f00ea095c0038403081a02ec758844f1c4500d60878e5302ee043c4df803480733ae429d852f1d8a1f043d58c54806b26ac27e8b1d00023a0c0238deb00be043c7298035039207042c184ff0a063a7c57c82131d7203d4804803911323af4081870f0076016c5838b21004a38cc4f980951482023c85c813f1636035c1204047821e394c0008e830a0213fc27e853d0a5e01b40bc818515f22c740518ec50e4e141c4508eb110ea03d431385ff1d3e011c2f181031c22043403a8b0708061aa46ad41038392095c583404789fa011c22c8f1108063ad408b807481eb3b1429d852f1d721f043d58b22814714bc087853d00da0614729817915f200d40008e83039200e475e8e871142216443a810b1c22028c7198053020601ba051cebd00da16142c184ff0a0601940518025008e3ac41e58eb501ea1a2c28084ff09fa087c66a8906821700e40e480b704ae042a087c4fd02b214f4297850302ba00f40c3410b80723af470885830af23b243fc8e770c123ac4240845f193d015e0218e9880732004301400189fa009c4508875000217e42f985f70bda3ac475e8ec51d720d648f68e111bd600c402a810b00e201bc20181790612394a004c47509ed000600082f11d46140417682ce800300247088027021e3ac401c88a110ea2264844800103d2072417980571bd6015415181ed0c363b0408d8e3304d23a7a08dcdeb1d62046c74f8217194e37ac75885390a5e3ad4216840b022e29ba08dc0fd023601c42058eb480af3a7c1d081ed00ae0ae21d0c26905710bce12e81ef03da186c02b8ec1053238ca15cc05b1c65002600080271132422461a82b9032e002215dc67b185907ce01e8e9880133aa40048ec503e6064c72941f3807a0b8474c40099d5207a429d853d0326394c15d83111d460bc443f800903e607b430d825d1d823b241d6880e8577140428182d305990ae6013810f1d6200e44508875057637aa133c58309fa15e41d0410f914221d41338e110572228c49884fd021e0bcc6f591ed084641e475c90e508de185c7628ebd0f5618f43878e9e85e700c415dc05511690ae6020804b1bd6394c02a810b0571043e1338e1100623ad415d8041009637ac7298055021e0ae215dceb51c22228c49888a110ea160c27e857905763ae430b82f308060e8672583de85e718fc3898e9e857713f48f684591bd6100c02a888084cf228c49888a110ea13f402382bb1d6a099c75c91ed08b237ac201802b00aa05ec03942bb808e13f478884711d7231c41ef86171d8a100c3d5864084cf13f41ac8ebd008e185c386863f0c7a100c3d590e51d89009e0e684fd04cd000627e8001114e226c01382678bf217cc7588ebd06b2484c7084027800222ac46888a711363ab417984fd0a063fbc01380351ca60e8418d817502ad000675682f309fa099c61a8899000240fc0f98eb90b7e3fbc01c802b1d6247b46f5400189fa000402a8fef201237ac2fc8eb923da3ac2133cead05e60aec13381ee8577) (ReplayFast.packedGroup 6 0x2e740e581e183462a920e5c1030382210c6968d2b173a2084411802f020e0b2c3eb87d103960dc41b68cdf1a1a24bc0b6804712ea0c3c629866b0ac6346467c87831a4a456c0bf90491f623fac03689890e162c2a0e5c1030382210c2be8d2d173a2084017810705960cfc0c685a50fae1f443e381cb1a1a05b4023830f0ac60acc8ad8a548397328c696878f1a56058468c855b0c761b0c3a48e290ac627c4038804b0292058468c81651a56281420a80bd18a2021c780874d1882337c36e8d22838300bc1db8102805f041c16581030fae1f443e3857d06aa20941c38389038200bc0dd81a7149e2ddc0e5919b013207360b08b6081332e842ab89b5136e16c419f818d0b4a40545ca86c31856134c3a487510e96281c49b89391276158c4f8807111aa0dfc44388fb078a04f419a819b10c2104404c82250a4e0fac48141cb9372169439086550e922e540e4ce5d209100be08382cb020620941c3882d071207043eb82c9105615f419f85a50fa216243e385850b762e740d18aa5194607240b08d191a1a34b43c7816519be28142ad863b0dba1b0c69187491c52158c4f880710096052420a8c41003212bc6f4854707f63e14866802e839328143eb87d90e7e119462841c19a56069c5cf41af834e2ea20bdc1a717b9040e0818e0e82f3069c5de417783422f1a0adc3c100f6179c07886e7095d055e5e3812f83422cb208dc1b7034e2b8a08bc5e90e7d045642281070b2e1f1c50483b7077220b419d87370e6212c434688e10b79011e3eb8387008d043e742810e822306ec532410f8e6217fc2fe89f08217068460d4109834e2bd2083c7d117461f440d38d2e820706f407ac1a51739035e0f58066814706940de8c18812b178c1008c72811f0e6411c40718ac61b2202dc5a5031a32dc8244055a10e27c2028c0cb1f3d011e0b6831919f2060a01cce010fee0baa01bc4290cd900c610c8642805318b411f402784ca286a000c4fd00023994018802700520b6c10a91ed0496093416f82dd05a23ac47088ebd1d8a3a947298ea30bea0f3a014c0011cca00c401380391d8a011c0148eb11d7213f429d852f1d4a1f043d5803700a20b74729850712d631ec0438177166d00de0008e65006200e47628eb91d4a1eac297853b0f8200dc70880291d62160c2bc86071d7a120422f8c6d03aa331a028c0011cca00c401380391d8a3ae475287ab0a5e14ec3e080371c2200a4758803f0b0615e40f3824d1d7a120422f8d208073140427e853b0a5e182c16f8038808f00dc70881111d3d00e63c387850ff21f0a01bc0271d3e016c7198039020e00da01cc0011cca009c01f803104963c3c76280291d623ae427e853b0a5e015c7298ea50f82141c3d58d28806f00047328027007e00c41258f0f1d8a3ae40148eb10bd613f416e82d11d4a394c75187ab0a0e00dc39e896b0eba047c2048eb480533ae40008e65004e00fc0188e9f09fa14ec29e852f209618342118eb50072092c02d907d03c63c3c71982d1041e022c76287c1021200a201cc4fd00023994825802708463ad43068da91d7200fc0188e9f0b0614ec29e85790a5e384423f8113049a3fec0f18f0f05a2083c0458ec50f8200a67528ea306223a0c3d582f11559009e7528deb00620004732853d0a5e011c729818502f200a475c803900a2384407a80271631014601c80291d7237ac0008e650062011c72981790a5e14f40c28e9f09fa14e408680511b52412c7fd8433049a139c2748ebd0e1e291a028cdeb007200a475c80011cca00c40238e5302f214bc29e81850a723ac4218840d163100e60148eb91bd600047328031008e394c0bc852f0a7a061429d82df1d8a1f043d58b0303a22c3a014cdeb0002399401880471ca605e4297853d030a160c28084ff09fa15e430080391c2200a4108862715fe178c02882df1d8a141c7588da9209640dc21086a908fd01467088031000239942c1857903c2421c1268eb109023af422f8afc808f13f4281853d0a5e012416e808e80533a0c02a80291d3e04340bc806f10de0144023805f8a02140c16640518062000473282d1008f04bc7514039800239943008deb006214ec29e852f008a092c0d781e7187208441688e53030a3a0c1888ea302f20bc458440318002399427e85030a7a14bc03880450062028c03880510002399401c80311d4a07447548e9f074a15e42c282e3049e20347628ebd0fbe319c16b809500be1a4c0234051800239940188071008a13f4281853d0a5e0144051c18702ad014632180011cca00e401882db041e0142018c0311ca502567518ea50a7614f474183111609017e7518ea50a7614f4756830f05de0c8469d40519d723a0c75280011cca14ec29e852f05c60b5c76287c11d460c443d582f1195d00e62808503059a014401c8e110002399429d853d062202546f5803f041e31da01ccea31d520004732853b0a7a011406b8ea5062200e41088ea680733a7c1d280011cca0114081803880a3140428182cd1d46028c7088ea501ae37ac0008e65008a0144753805e80a33aa474f83a501ae37ac0008e650206084474182f1022a0142081cdeb1d3e000473291471d7a16142bc8eb90e1e009c07a8d151a36327478281d51cee34743ef8ec481eb13f429c852f086210cc2388da881af3a7c75480011cca451c75e8045042a)) (q (ReplayFast.packedGroup 6 0x3d947438fe28bab3ecc7ab85f31d0e19c44518fb512b22a0c7fe8fa88b7f1fd435083490d8e1404211884b0d9a30fc2e4813d069216fc64f8ca120da32722e4c501069210ae86b864288471404044817f0a02377c211884b187e0314027815d02d23292211c50109da108c425842a884714040b08422868715ec2bf80b4853b0d0c14e45c787820f0c253807a8b7f0d1c651459b99d22ecc5e3836f183916162cd896c8b071cd431087388a7716a43e9876510110d0e375807b068510362068ac5170a0dcc60e452f8b66353a28fc125063a1cd2283cb0103422d52280c38109ff212c36a44f789fa3ba2162c7a1058a009223acc0d03422cd2162c2c50e8d116e6518459834e2d82229c1a723ad10c659f842983423072211c4ed1bf104ce349831081af0acc6e84029a352290c62687d10b760d241a390d7010e0abc73c81331682035c06580290ac63c6c7804421803600440ae44178ad22b2c0b6891910d23742207c1b715c510365628bc687bf158c1ef440b82da25cc0fb830b062604dc48f41df83be32c472d44099736069c69244078bbe2e92202cb97034e347a1f6c36f06f62e421efc5a91ff62a2c7dc43cf8cf61c7443543cba3ce163a1d5c08d0cc2087a1d2c01323550e863008c3886d715a4565432186de23da18fc5cf21250c2642183b505910b7e313800d05bd0bce1c387e885df060c0b4874085bf05b481e900b0cd50b760a8817e856f0dcc47b414382860adc52442cf809233e42e981e4822f045c82842cd831a2952165c0271cb10b263cc802f10650ade0dd8b548287068c0d38a74827f169c2b089f0817717bc840409d9eb60cfc6a24027813a2d540dd8a49036e2b640de8b49067e2d1c09f80bb16ba009c5a240bb96ae165c3e687dd0f2a0dbc83091e1132a2d3444380890fce350c47a8642804f2d5c5248b4b067e06342cb802711b2235449f8983185641245a687490c861c840b040279696009c1aa80ba804f2d2c1658027017702ec1d7402796ae2d2c4218b590aae07cc5a787cd066a08845248597075a0e244148b430446190c063816104b22d3433590130d1a1c6c0138fd2827f02745aa81bd16962d245a3813f130623747ad8b5d108a0b2c04e8b44827f02745aa81bd169606ec524813f168e2d245a281bd1696050c4ca8f5b05ba2d720a1c1bd169641243a487cd0c8a050c1678406828706dc56c85970aae30ec2de8b530ac6054454390ef169e131c5a6413f96922d1c49b88dd1eb62d7442282cb0575027668882c9059a069c63f82bb034a31944f189e5013a31e40d08b0102a204fc3a481a103462c0453a8563145643bc2968a8702d2413c05d8740827f0694632878f067e16943e69133190606840d18b0114ea43bc634855b0d86476416e8c7c813b1e3c19f85a506da063c3e681650b6e13e42a887531d9a41243618a55028604fc4c1898d056e223446a895d124637dc65d83350cf2027402c86150a1217ac43242dd908a0b2a166c2c9059a344216dc34507610b3622982cd05b6069c62842db867e0db43e6818b0b4a069c6418795059e31f483081a3132a29d446b8887066a1f9c43082210c861a3428f8c6a859f213416542cd834e314442182cb8f02190a164c6e118b50aee62881a716890ae62d390fa855f021c75082170c020872156c6b510f2031c27584b904b2412c1fc89a48437211439a87390dc6086a0c4c4a709521b2c06a8189103d0aae16485c90e863a52151c7cb21b21f9a13dd0d10ded05660ac883505cd09c62d48dfc84d3210445742418a761a0c54a423f8ad23d72108c5cf055d08360d38bd083db16ec2dc86fc83cf169c81541cb90fa45342a685531675072660b81a1167107063eb87d913de46220d9c1a7036e2bb2083c10715dd045e3eb87a518e60fb43168209003605c4799409986d62e12017c02f00e3026403841158342041e0d381a3148902660d081a7163d01c656f81b71739011e0d98a5e805f01c42028103005e01c402381a71742155c08a8b4480e300bc08187d7140a045c2be8103140a2e740178845020e0b2c19f87d90fa234b403883891db61ba489a8d0d231214d41b6810f0f06456c7e583530d5e1cc45048c5080e3040c5028b9d005e211408382cb00e204f404c856303462a946518c5114121c1c1db83b9049a20b43984099973a34b42db85a50b12349475784f9190a39bc6868917034605943c7888d12ba248c5528cbb07ce122c1e48d2280e32e740f090d718a1011e3eb85891b9a1cfc0ad85e8805f041c1658103005e070442181cb0132069c2be833f031a16943eb87d1173e26e45d085570392011c5c7919b236e079c038813d0292053c0f6874913e20f140f98b9707a240545ca8c2b09a624e449d837f11f606ec0cd8417149e02dc036874c83e71334317886083db26e419f85a50656016c0dd8b95016e293c044874c83cf2e842d28b9b140e3b3419581bb027a2e548778a4e83932e842d285670ac62e5450381c88133210c4108823067e06342d287d70fa21f1c04c816d008e0c3c2b385630566295419987e111b224fc61581a7172902662d285890f8e15f40d38b9f1742466c2ab8099185616f45ca84b1098243dc5cc40998376293c5d089b9173e0cfc49c8645110e30ec4308b9b16c22e5c5a28071009e031c0438149029e02643a68b768397) (ReplayFast.packedGroup 6 0xe142fc8b1501ae37120e1c1c304fa305441f86d516d509f624981c3034e20fc36a8cca83870a8430a81c304fa0cda249c1a71b9109f61588609036609a40328423108609f46068c1318220cfc2ab81f284fb124c0d38dc71a0618bc6a48dc5067e1f3434b85211306262c665888d11aa258c0b08cbb066a12dc6cd827d130d124e1c383190566069c6e38d03067e1f341b888db10c1108e2e48417882e332a0e1c1c314860cde2118dc88387070c150c96b037617ba0e1c3a1036609a424982a101da182403286150b460cfc0e182b08543022469b41c38f9a186c1c486f50542070c11088611306263446a893f066a0cdc15983190c5e07cc4fe85571b3918be606836d1a91186e6e48d9f0c2f397443044b7899a13246cd4493892636dc0d38c008927124c1d0c3a11b8d124e30480650926022430a84b70b460cfc15884390d2e21843e28983131a149c487890d14d5124e30484ef0c2a019425b85a3067e0ac421c869710c21f144c185271dfa3ca448786c51ac2124a30ad1b91ad112de25a84b71b850ac61588dc289871e648f584c28c13062c0c68bc48c0f1e547bc45f383a233cc6b34475805e31d2142c26d050a1c5a0d9c1b308e911ee1a385ab0ede12fc35b88ee882f1e04692426984d2113c0378d68863b137c093426984d2105c227806f1b86372418e85f3181a0ee44268dc50f1a212c6e391331c52068c4b5847b199517e63c68dc7226617e4714431d8be6113c0378b35082e370c8b684eb19961ad40638879063a09622fcc345199509a620b844f00de370c4228ccb04d217e22f9c44f00de17ca2fbcdd106220eb43498f58882f113c03784170be7332c1a28d24882f105c227806f199517361c28dd08a630dbc1ba8bb0882f113c03784170b9a14c42fb85f30c0e0ebc1c48c0d1a4a07440d1896b018e3aac8b38f008c0f009c6e345f98bde25aa2fbc7031a4a17d42f7896b1d1631e22fac84f077114c6227806f0b9a35242988dc90be3210c1dc45319eb60dbc4ca8d2511ae221c2988dc7162a4124159874905ce074463c45cd889e01bc20b87030b9a09bc68185ef12d625d46cd83af07720d541c3884f1b92303470e87cf1b6e12f4029c3e900a517be0d18c0c8b9b15a460681a312d624d463c45bf910e0cd43f3850184422c4226bc4d7197d105e227806f08e90ea63c685570f9e26441d483551706102c5a9413382da15a481e879d1232212490687bf10d204cc20b43798bea2e0a0fdc83d04d207ea161c84d0585002e2b487c1030a002c189406f80de086a0fdc1fb107a17c42e6431d8256049c8f6831d0e65086e0de81a717ad01be03291b9036601bc10d8379070e0c64626818d0b3206ec0d3896b181e304c4ba87cd067e2f9c61589371272235444387e708122dac34680c711710de62f7821b031a16640dd81a712d6303c6088bb106f2304c3e6833f0b7e2dac28080c7068a2f9c1d78c2b06aa24dc49c88d5110e0cd43f385f70bc917be42185c9834e10243c08b6a86f317cc5b54269818e180c72a421b84d221140dd81a712d6102410d8b6a84d31d6c2b488450376069c4b589cf128209a2037c065237206cc037860706f114de1a485ee86f301941bc85990376069c4b58c0f182230544ba878d17ce30ac2698937075223742fc8b8286f316640dd81a70a6e25ac6078c11182a2ec42d585570f1a0de43e7836f23c22e0c2e489908c0f2a2403291b9036601bc0d38b9b16d611ee1a2847a8bcb435c013406f951215a40d3806f126a2d4a037c5e500de14da2fbc68d04422b3a29bc1a70bee16646078c1517620dbc3ca91e10a6d179642486d51e2d01be54481a7102a0cec783884d058601bc2fb85990bc9180e27586b510f247b439c45e586aa13ac1cb8c1518262ec471590cb180226544cd8887127e1f9c8f4868d0bca2f9a2fec0890fd517562b4869b0ba909a640a826906a50b0e7ac865d0ad2191c16145fb872e3c1a2fcc7cf034e30446079097214e1b2c4858c008bef1f3c3e68dce8beb30548568c0e8be716ac1a486bd157917c635687790fa219f440188ff115109a627586b510f2031c1348739209647b428fc51f04ad086e27586b510f2031c755834504b2086c28f45ef909e0eda2f5c2470bd300bc26545df81be1e222eac3870ad2210c88a82c88b932f9c2608ac7180112be257807a8b7f1e3c2cc8d33065614de29b8be688f7058443c904b09710de62ab8795139e0de436888e50962134c2608be71802159c23d8a171e6114de5b58501837625ac238c4e9011238e2211c1a718290e860d38c128563069c60742af8dae426a14ac6a90462096211bc0bf1ea1077e2a485370cba1f02062c47104b501960328bf480df00a45444065834e36aa02bce671335014e06f8ef880930dd47fa403b825200ec093402d834e2e82014c8c71096140461f83490b9200a42d5867d09d643ac35887350b060edc3218087055e39a43298129052a031405f80570faa01948f3875501f500a62e483490846212c28087dd0b7e00b44258501076e16fc2e48349187e0e8461c81df00923fc439c87310b9e0abc74c84e5052a00a4380402d876e05d41cc870301fa190c04382af043e194c4bf85d51f2a3e5c7c98f4f0be20ac401688bd117621cc499806f1ffa1a640298f910cde08dc7c145d58baa0ac445e9031039e))) (q (q (ReplayFast.packedGroup 6 0x6b45ce88f700ee3032047c9d1014600e40d6808f06ce07ec5aa82a518362e745e3833d031a1f3c45f81b9132a297c5b688d7069607440ec915306690a960fd81ad02da00e41b380a306823b74606852d173907ee01c8367014620441cc8bb3072a0c540fd8b9d178e0cf43b741fb81460c5401c8811011e0e647174039834a00e419e8bc683b3021c50181fd03a2087c3b38ced06961a9c12d869f13e617440a38e1b0cc503d666f80df1a4500e60d281ad007203d40dc8c1d14be1d7c4e881ad01462e145aa808703b2305c1528b9d186e303486b913721ea391c09e814717d214cc0fd8bf7036221b448e8c0312c601ac6208ce10d9624520fdce8b16d907663e889d1073220f433281fb1c0a1b8c36f8b9d0ece25a470a87371ece356c0ec4039834a00e2114c34b010e280c27886711c4208a40a3822f0be507660ec86530c1d00e607a81b9035a028c04789d114be2ecc18a835f173a30dc5aa8087178e0d5c5b6834b03a2280c7de8fc1050e17cc12a814700710d7e0518bb3062a0e645c2835f173a0e343b7cfbd06962db23afc92f16a903d607a81b9034a06b40518a5f18362f1c5aa807721ae382460640eb89ca39a4075860285f313c410c82b303d20be23aec23702551d6e881825a8eab169c4c241ad837a028c0d687e515dd06b61cc81ac8ea3031c72a40658b3e168c03246039c7e04a228fc6b50c06031c28f44b5a26e2922149c4b505251cbe420872e8e97281c5d044ad8b8e12b2355c0bf0d551d1e3b986568e870b4c16342cf85ae0b3a3a0c59f0ebd1cee421873a8e7b17b490145258ac6149239bc6e30dbe1b9c03d85e287d70ef41f547358bb235ca311c5cf0c451cce1df8f308e5f171c39747298aaa22da0c9cf8d03263dea393c749130a293a080c1011e911c763cf8e728d47096c12986a30479049611b81248e3702dc34684dc8033100400c81908d5713ac81c4665907a1aaa2b7c5b90f4e15ba273c447040a0f4427381490cc91aae3d28b410dc61b7c3e886ab14fe409c4a98805214a311a38bcc0707d22fb2389c83d14fd1c063578700895f0f041e184ae8e231f442d4827112ee2a120e0c1c119211c3e3bd8e208ca321043cc86510eea1d844a985e8859b169416646f98ad21dd40a88f5f1fba05fc48f86f88ca315843b886510f75111634584450af62604542470d89fa25444ad43f18cb60fc2384cc990e9914960a785248e03077412b428b85161c02265c6e709951be68ed87c08def1b5c7b1919c8c97192c3e046eb895201ea370c5610eda3d1a354c6a90e211b2646e90608d8f435c0a380871c8e26ec09486c580f6461a336c66d05cd1aee0c5818d179513862b384e087e302242768d4686d301a4189436786ce0da45c2416790be251c0b383f112011ade3ce8dca8d5b01a4188469b818e3b7a34cc287042d19c60a686708d27349c19a467d82d601e40c346718696076c17544f1869613c2337c1a7147902ee3c980ba8cdb37ec17240698a9607ac0344655a33a14bc4ca4641a27e1432051c08f0145184e1fa86128c7f1aec441463d878e2fb2317c5cf0ca63ada042c14d0109177e25e85de86f320dc1bc88388c37006c0b491008c2f091c2f3859082b70f0c0ad44b78bb212da30ac6f500f627ba304cdb5026e2462047c08f0bf30e640d4408f837a023a2eec2df0621023e07a808f0bba15a40d28b6d09262d522f7c16b1ca10e3e37a807b0ad21e641c787be8bbb023c0de81a519b227445aa80871ffe05a40b589f30e9a391c5ce45c9804e3202298c02716b514566ae8d6b1aba357c6ae84bd1ac912de2ee86fa88471af428a40838022074c0418f80882f1b4c25144099bde03ea14ec1f7152e25cc32486530582178c118829c8753051c728421b8752086a1d0c21b07420ea60de8c0c8743069410d43798fa2215a19bc0870439086e06b821b1b050ac6043914e84231e8418740c98ad2212425f91f50f0232e410880c9054317f473c41b39f12265206bc0d7036600a415041b383661852134c4e5156d06ce15082b10742182406b81b3109a108a0d9c1b30f9e09a403285a3066e069c34a8a7317ce1a243c684c716d626441aa8c9b17350cde19f87cf0b4630346e283750f1a2a7489989950e9238a41bf88d7110e2c5419a87e705660884665868d068a2d42158c33701ae21142e48845082d09f62e986628387020472240d785420ac430a81b301ae070c408826900ca168c3e7827d181a13341d48b8306f20dcc42d899b180224fc8cf89fd0aae2f9c539897509c621241cb8fda875330341d48a731da62e6a1d4cc0d0f9e155c3c689910a6209bc1a383a884fb06cc06b81c304d201940d3827d0812069c68186d1145a20446e28a9d1332258c665834902c20ebc6cd84b7072e261c3468c791a4a435c6768eab028e27ca13ec1a7036609f46e284099da6349213ec1a7153a266c1c1827d1a9232ec20480d518f228b486b8f01028e332c0e88cf313e509f613783491995035e1588615038609a403285a30f9e035c13e8c1317060cfc34b87e70d8242b213ec26904fa0192249c1d10e0d09f60d387cf0b46340c6e3894d067e1a5c44740d78366070c13480650b46035c609833f013a2ec44ba8be70c2e303206bc1c3036609a403281a706ea1f3c2d18dc7067e1a5c3f3809d1306352413788d502da) (ReplayFast.packedGroup 6 0x1ea43b7451f89d6147a17fc03905fe1ea43af80da85ff00e43d4875f0b2e16c419d81a904720ca417f87cd031a1f0c5d4816d1eda32945eb867b09f23b34317813d1306263423688e9127e14cc21b91e918562f541e48bda8f871ea40d482ff065208e43e18bd71d9a04f486b8b4a8f870bb40d4879f04711eee01c8d888f432b04824479f80ee009a3b7c75f0edd1e1e2758f8e8ef313e42ce89028eab1d243aa82428a3b054428e477180721dbe1948bd88ebf0d140e0875f16e51cde3a487530e6d1d7e1a2875f16e21d7c1a28b6d0ede10ac3b08b648edf0d140dd8a4a8ebf0d1478a875f034e0d14659876788561d8609e81511d9a035a3afc1a7068a3c7a088c1a702211d162b38ddf011201fc4be82368e8304f40a887e301ad1cde3aa80d683831cdc1a281c115b51cde0db857d868a2db40e0c34506c9043e42286e918920e2489a81c10afa043a28ec5a70a391bfe37f80d689231bd424847338f9a0634474446188720fa42598923120a1182080c1011e891bae4a4817e8dc7461480b88188d9300e45ef451f86a221e4825851e8d630e2c0e046a7a0c6432c69f4487890e1272198c7cf06690b46168833083130f9c0c44687a30e180a340c03917ad19ee01c8bd084571e7411543eb8eae1d3c27c854f07d6263a024c18f009108ae236816d05bd07c60c58bbc812f025c0f88d40812f08ac04b46718c4e019a04bc097175119963c7902885bf0b4c18741078d2e041a07ac00f05be2f445eb8bd30f9203d2329c2bf0d5903d607a862e8c7b1674320462f8b3a37fa29ac67b1295043e29a810e8a8b14cc2a291ea8c5300e453d462380723632307c8eb1b4236b42598db886c30d845ec42639b22098a304c6b10052033a213c5610ec21eea133c3c107861baa020c4270082199c13391cd0c450fee253882f07f6444a300c7d122e917e601c8aba807f00fc56645f78afe439a2d0c0391b0903360dd80cc8aef03dc653902a847b1a1c8088a170479079e82781e72095081e3b082068a47188431487c2899f18044b740ad815a03ea145c6870c5a0a2a24ec94506210116022804d090112461c58c6e88ab115426789a288ab11542668a6888ab2b242698abe86c30d846c5837b1a790146028833484c7237c6cb84c91b4d06d613186d10369098e6df86d31a15097e5fd863d1821014612f826304ca01421c6c68107f223b411e41078b4235da023c047020d0d765e68f5b17710cce3c687c911a50bfe6ab800f17790b7e6c7800f17bd01263e7852f132a01220a0c14109f206342d288611306263447488891bee066c22a874085373d6c6578a9d16c509ee01c8bdb013a2f4a0d9cf5b06de06ca0fdcd531aae1d4c6ac41e18b6a240c48889951bba12420ecc6210439011e0d08046836b1b3c67e417383462b5207ad0170939026e05f890902d205ac11b4059973a0684651805906ba2e7404d8b1f03f603d420681330ad205cc0d18ad5126a32020b9c1730f9206d41618919027a337c695894d066626520dac56903462acc49a8c5e82e705b43ce8173123240f443485f682e705b42b4879d15961f0442683ad02e60c4c109903c82e705b42b4879d15961f041d682df062503d659f85690719026e02c835d173a2c7c04d8ed11a6233a469780f50f92068c5528a051a1a344c44e8995066604f486b894f1cb605fc0b4816b193227cc1178d8081372e741ae8059163e34c467487a9031600e41a48d2f0b4a1f2407a825d03462a946868d1302ca1e5444e9133132a265c4cd874911ae221c4648383066a1f9c65d8221013605cc06a88b3119e06d41d6829b03d20bfa0dac56919ba433416540f59a6234bc3e4839703c23c1c6868d131a56227404e899b080a0e0c0638cbb01aa0c7407a405999460d745ce81b501ae01646968b1f1a62344c1ba88f7153a34bc4ca899713320d2432288fb1226068c5528161005209bc68c8d2b19be038e2ef8d231c3a347c051c27b036101661ae81b501ae167c27c8b9d031616dc01c8b1f19d234c469681d90f1a15446868d131a5e05943e78f5b132a265c4cc899b0346235c481890112c60e0c552833519760584014867900b2122c68c8d2b01c6348c70e8a3f014514060d18ad2883f068c55541b5973a2c7c0da856303462a9449a8c5086170c2c79a8208871b068c87a8ad7010e320a0dac5631a6228146868d131eb6266c0d18383154a32ec0da8c5101aa05a40b580871cfd0d9e0cd80b71e010d7e0d18ad686bb00e468b43578652361a1a0c0c712a90cf6399842c866706342d2837f11ae221c0cd83350fce02dc28043158f921f346ba42f590921b52152cbe9226e2d520fdc16d070a1e746e8831303ee0804304805f0f3a05b42b481fb0aee152c81e8919058621a467c87c10ba6107a0fdc79d0ad240f448c82c310d233e44f887c10ba6109c33341d99a263434696836f1db906f601c8bd88373148c3648982836b433462841ad8b4a1d1201cc1b5007106963bb89768147338468f408f83aa18ba028cfd700a23e1a01cc1bd034a00e42da81ad0146023c5aa8b9d178e0cf40c687cf117e0d744ca88d706660acc2fc80870372306c61b8c0d09f2167c481843703b207dc40941d9810e2f1c1ae82f510220e645d98391062a3bbc7de8fc30ffe1fbc86b8cdb026a163a0dccb550bf22f1c01c835d0146)) (q (ReplayFast.packedGroup 6 0x2c5417b8d77066a0acc3a4868d04422d42111c38d04a507061118440831f005c1d74179909e034600b83b8807716e4715845d09ca09a407685390af61624093803b01a1005e01c801681b720f43e889270911025e22184df07ae45f411b401780160d1c1a58b668017002c04b80170f75025e01c800b002e036a048c2c30bf5005e0bc800b8072002c00b80971b16002c00b8097044d002e0058091012e063a0d7c6b5018e13ac2fb41258a9e0492048c345012e02447a941678a023062048c3450016025c0e08cb30ece333a005c097056a05ec04b82b5001606bc0838351012200e45ec82df05fe15a437c8ed51b0606a433e89f31bbe35e42a7829b1afe139461e4091856a0d4404b82ff001606bc3ce8569020e3b5448c903d029a0b84169848706d6059c4b2903501221cb4343400b856a06a40d78017056a0e4c005835085ff00e450c400b801615a4249802685bf00e469e400b82da1e7416f800a856b06bc15a810685370dd43e4859d024b05943ca84f90b6a049482f41af812e15f411c40f580722f8204bc039012e069c5b283451779025e01c801705360cb401c81a70536025c5ee833301ea1f0c0d740f58352005c4288107067605b47b68ca50a3e03d204bc3330536069c4e3818d16ce1f342cb8107002e0cec0d486f90d020d5c0d780971eb626544cd88d7110e24fc1988d77064608843468bd305fe031c3be87450e020f8a1abc56902da1e7448c903d194a366409e8bd110f241b45e94333853608e2191c5b10ef2114424742ff83b6030c12b429b868a041c00b81c11e720d143e6859706760c8c15a8b290aae1d0417f829b132a266c443893f12f616f439b876b21e2190a17fc7cd0e823db423680d70ace18bc17f8983131a237449f8a9d091e13545254323868a1f3419d82b516521d0421542ff834e2da215ac84d05860ad217dc7411f8d0b760d381bb14cd0b467ad908f1d750ad615a865d004d0ad6906861d05c2247a144c9bb00f6070c3e6859705ba05fc06b8741028e153475d879506de2644258822ba30e04a20efc3730199059e08380170f3a19741f981df05a1041e0b381070f7605e4083c01702ce041c11580391b1508ae083801702ce089e1a28cd2831f00e43b88d86820f059c083817b02ce041c0de818f00720d5a0c7c039031e059c083801710a606f41ba822b072234f47e1879503660bc48998fa10e923a5430e82271cf1063e11c810782ce0d140838ccc824b059427c818f0a9e0fa448085751122123465d4107868a059c09281c119660d1419d8b6d199e0dd454e81ad132a1cdc443810684f7237454e91d2824b0d140b381c1045632cc37c80d70b3a13e41a287c90b6a0cec0c68b6d13ee27e41cd8cab0f2a324c04e9133034626544cd8cc31daa2a3c46b890307060cc465d80a10cf203541f58cc1011201fc2748124820f041c661424797660684592417b807235520b3c17b02ce069c364417b82ce05e61a28b7282cf05e4123817b02ce06ec11585f90c46003c01c8bda82f3091c0bd817902ce0cec1158f6d01ae15342cb81a703762f2460f8a610ec20ccc4ba90d72025091e0e2817b82ce05ec358822b8ad2005c48c822b05c20dac1d6885283f72b1c57441f7864630aa0bdc03902ce005c0bc884f02f6091c7b681fb01ae07dc13941fb9eda05b42cb8d5703f606ec6e98ab1194a3542123c03903822caa0bdc039002e213c0bc8167048e05ec1a28f6d01ae2ca40fbc7530eb2205a0bdc24702f2059c0bd8f6d02da165c1d08ecd0ea623dc09e8dd306aa0dcc236891f0ace0c4c67781f718c5091e0e081b7034e2b920bcc039002e09ec00b832c82cf00e40b382ff02f2059e1238289068a0e7c0b382fa838b069c8ea4167868a0cec1c086f901ae3cac019c5971eb626544438d770d1e0dbc3e6854d0f2a264426084d923c207cc2d881a700662da478e8a4a80673d6c4ca86451e9a0eec46b837f132e0dbc3ca86410eae1d3c27c87cd031a06cc3bc819b038a0cc415a80a10066059c433439f802e09ea197c237024d0a26123801710a6025c1968239035e0cbc3e6859706761e547ad91e1132a221c17b874919ba069c5e88ca50351091e123828905ff0d140d38b6485ab069c5e7428982f2091e00b8247068a09ec59482fb068a3cac2ab878d0f9a165c1b7881713221d4c06b83810c8601dc0a8873721e2115213dc3451e71091e00b80970b2e0cec11c832d0d4e265444382f702f60ca45d4875504f5002e0b686b705aa002a00bc039002e0d1414482471ea50a261238017068a09460dd839e848f1ac400b83450ebe1c84170842a802f1ac417f8251002e361c50c8246802f0944358876f0ad237b43cc88411d2a23c417080170512179c1234017802e091a128c7c504a21ac417f8d870ad205b43d287c70bde246417082d30bba1f023e3cbd90ad2068c49a8ab88f8b1ac4128816d0f4a1dbc2b481a9123208ac49a82d30716177412886b10ad205b43d287c105c2253a2f7c569071608aa128c5ef04a231921a1c343090117be06d802704a3094417f8d870d6228641a881a903a215a40438ed51c8e3c342f7870684a31ac43b785691daa391c1a881a903a2021c383911104a239423b7c2ff02f51ac60e082388cf71dd42b0896489231ac4248807a864b06dc1924109836e042217fc03905fe) (q (ReplayFast.packedGroup 6 0x35c2cc897504de2fc45c68c2b0c76134c49b8939127624f4487864511f6258c5ba80a317fe16ac70e80c70d7a302c12d86d30f12105c245904b128507ee019818d002a035c2a684f90b3216c43e781fb14c6267c530878d056229441b78f5b230223dc8f08995022212c426084cd14ae240c52d8a590ace01fc80183f5086e16e452490f11c8e3b5c44a83d323ce14f432790ae8563298c530801701ae05b4525826f0f1a1f3c0c684f90b3216c452690ad06e60c344ca88f723c212c426084cd1206044452b8a5b14b210dc805900321ee16ac35e87250aed08ae1c2818e83f7005c2a6859903f60a842b9878d03861f3c00b83af06aa0b448c0899b096224fc16289d505622fac2b3808904550ac68f48c0505622d5a162c4b10f1a478426082c50ace0224339822b92fa08aa162cbe5229e021c5a642a18f9e166460f8bb70f2a0dbc8f08bed02c22dc20fdc1790f9e005c2cc897504de07ec1d7835503ee1e348c082a1170e2fac77a84c7180a38745fc42a1a3c213042668be51c3a2f8a0fbcc1f171207dc5f641fb96de2dc43c687cf0b322da48f08355031d00ce0d38453002a00cc11f80d70a9a0b143e78599036e07141508b2715c20dbc8c091e10982133457381fb090d0b1600b826f054316640db81c523a62b74186838102fb130426684871c3a2ba2019c015109e00ca099c33f036e18bc57940338f0205f200ac1a7002a00cc5c84015834e0a840198a4f174a00540998b9f0f9e15a406b854d0b320a8e5c7879507da0a8c4c840158f9e15a406b854d0b3200545c7879507da26445cf82a3896247842608b9517320224011c3f5142e0cf200ac5690cfa24d40b68db50f3a246400f8015004604dc2e6849d058a0822150c03303bd08fe0db8a3c83bf069c066417d836e2b6a066c1b715bd00ce06b817d006646cc7698ed50386005c16a85690cfa15340d3859917922f344e087c9004a02fc49b88dd075e0d5440d90cb0da22e9c1378b7a817f16f461584c1177e285c5e1403382fa15a400b80d70a9a00cc4248dc1047e172c891878b0f360a8416e8599034e267c5288a61065a0dbc52c80bb899a4602019c17d00660b742b48017038619f476a81a7031a035c2a685991852308c4ed833f03e62ffc11b80bb1816310418e40bb8f9a13042478b75126e24e446a8887075e1f9c1aa868d0d2500ce0d3817d0ad2005c06b85991daa077c05d8a6514c200cc52b8c2b126e23747ad90ad14a209bc0664033834e166425a8a5106de3d6c1cf803281771f3c0d3818d002e035c27c85990b6202fc49b893911aa2374474837f110e3d6c1de832f1842274c6a5833f209224644ba826f05461f9c3a7813d17d62e1c83680bb223d0cbe7ad81a7002e1664856832f06ba3cac1d78355044d0cbe2b4893504de2d0a05fc5690cfa070c76a81a701ae15342cc85bd096202fc4ea8c41004a285c5f584c7065e2fe205fc5990a9a16f425885690cfa070c76a87cf034e063400b84f90b62467c2698489132a240c21b80bf08fa03b44928267024e08dc5f1447d802e15ca019c33f006502fe3e7859909f216c40c681a70a9a467c2de84d30912265448184370c8a12c42dc903d1232170c4ba826f193204f46208be3017e134423e84ab16d218ac31b44899eb642b42448bad16f22b1c5d5448992ea09bc5bf41df834e005c2448a5b14c21304247893711ba3d6c7fa8a5104de077a244c07b0f9e069c0c6854d09f216642d881c30cfa12244ca899b0c8a221c481893f086e12346028c2111ce47a4012833f17f22fac05f87e721de1a3409e847c891b16642a685bd096201ec0d38c2b233e13045f28bf301121d72244c7cf034e005c7ad8489180a352c1378b8706e64672244cf5b034e005c8568489170209bc5d7417d9da6035c246811b09aa04240db833f0a9a069c57889a903e62ba4049c44309be45f400b8381018e0ebc093812b01ce03b41cb91690f3a07440ed817d012600944a2891a891b046c06b8017091a121a26ac1b70cdd123622981c50982123c49b88dd09130ebc1aa8ff4890f06dc0d38aea83af05340eb447b898e479222ec1510eea3f747af904f05d510ce3da850a803712c421985148023004400d8154832f065c7bf44558ba21a7a228c195032e3dd2222c5d9063e0d6a1abc1e906ad0d2e42182c8848313b432d834b15461ce20d7c56109fa06bc3c3871f0b4e09043418e9a8883005c654442b90f20f441564427a09e1d6a20ac57f15410846160821087d7005c2e881dd07bf1abc34f43c3832e3dda0ebc1d705d50e363a4838c87771f34846839f932a0e6e1bf88d7110e089a1c8c01710290e3615982e886d7169439942e187860b82069c01701a50d6e00b8cfe86af0c5c332426384c6183a056c01700b1018e03180ac86a7005c6804351802e33921a6c01715350d2e3cb8426868f30dc1ef42078f2e081a174c01705d10bae00b82ea85cf005c17342e5802e0b921a2c01706a50cce00b834c82ab10540aa43318ba21112196c84908f50bbe23682ee85ff005c1ad4107820e3232170c52509cd0b4e00b866c859b140c30d42418a82090208bc387022d0b163cd87348017002c3bf42b5867e0b3214dc05f01a5032601480c884d31784162405b867e016a021c01703b60bac021825280a3063419f8050844f1f2400b818d067e) (ReplayFast.packedGroup 6 0x20941c080c7088207441114093805601c43d4884f0f020e02015c1a7002a024c0158191039a1cac53184eb16b2026e04d8e68839b0054015809323a606464228dcd1dda056c0178c75032237b416541918e3e169c2f485610ca2463c0df40938056024c0c882731126069c3e6833f002a169c2cc8c1f14c6013c5f685551856134c49b89391276243c44388fb20921f9c3a48b710d1a1c5406383c507ae301c38b8413082201b438290550241064601591d1012716ec00a85a710863bb401790d301222684390873f0c62024c0d385250e3e15842d38a530bfa19f402783e5013605fc15491e71e01024e00a8eed108600bc63a879901221cfc31887210b4e16ec4d090d3034e1d2400a871f0b4e009c53285fd009e0f9404d89ed055206440558f00804f16648248b9f131a24fc6158b951d66009a048c0151dda01c2015c01500560244049872b034e298c2758ba1017f14942b180170a3a05447b6852d00ee0ebc1778169072e1a1c0f1409380564744048c093012200542d38ee5034e293a048c84d012220541a283b706820a643c34093872201c2015c02b1f8e00ac4278093034e00542cc8bcb14c6013c0fb8c450541024e8e8802b802a00ac04981a70b4e3b945d2409388a600ae0d380150b4e00ac08d8ee5172100ae0e680150b4e024c7728ba3002a00ac54087492092260c46e8f5b03be02fc0278a60817f42b405f8975149900ae00a85a71dca2e7c19f80150a4a169c77287cf0e3e15842cc802a82f324d45a6402b949e26e45ca855518560a8c49b893902da24d487a8cb511ba221c48481e5029205e46bb822f0d0e1a34015409380e200543ba8a8102be1f3c2cc81b7038a28f457380931856121c0c789370d9e385a0e6c1cd08b5077e102886903be013c52841df82da17320e6c0151ebe0e020bccb9116ee42b45d240d195c62b7457b90ad15e103361c4834a817f1f2427d80be802b06ec00a40bf9036432c3688b78814330846158bee8077065434840338ad200ca00ac0d7002a00ec0d38a53172202fc0508bce817f00a45e68b91002e02fc5e58753075e0d543428195035902fe1c88b908077069c01d407f837e20c201dc015017e00ec03f801501ae0344422802f18ea03345d18a4f17423b3409e81cc81a303345d080d117462e941908b8e81a303441c2840b168903465d18ba5056e2dda01dc1a7002a3c9c01d40bf805213fc525403b802a00ec050c84501a100ee00b807f002a035c05f803b14ce298c0508a648077005c06b854d0b320ebc1aa8179072e00ec6128c290f1a1f3c4c884b10d8e14c201dc017075e0e5c1aa833f0f9a00ec17d81cc80770cfc2cc82d111ee0a244ca899b01120dfc46b8887127e2fb411391e90076301a0bcc0170b3225d41378179184a30a45f78b8b061a131c5b982ad17f905e600b826f02da25d41d78355031a035c2cc833f0f9a05e461382fb0ea6435c0bf891f14aa01e4159831105d20c7c10441798f9a0cfc00b88f717da2e2459482ad07d62fec12f83dd0dee131c7e684e5180d0326299814708d902fe22991d3021202861d7835511ed01fe0d3801501ae01fc42680a1005e31d40668ded149200a4165403f94ba00fc0bf40a181422e8c0148a4e814303341618703067e2e945c783ed012209740c685990b621f345d28b8f219626544cd88d7110e1de449f833505ee1f9c33a80a10eae0c8c811407f8722005606480150037069c5c840158192005406b81df034e294c0bc81c313822f242cc8bcd017e2f2c3a98107174e1e3c1958bbf011243bc2b3807f194a04f40a380250a8e10943488a170c6a006a0efc11b0193069c0648b9f03be032400a81fb04fa20fc105427d81ae1d2c5d1854d0b324124527898d127e37dc2de8c2b119a12c42608b95078a184c5cc41fb83be0054064802f01ae210c390873b0e7e1d2431881fb1746082e36a8b6083f74124527898d0bfa37dc1fb817e83bf077c064c015019207140d380bf14c2307c105817903f63082105cc4d020d03260d38017002a0324099c83f0771032609980c9002e035c2a684f90b3216c41058a6314ca1d843a9833f03e6412452c8983131a0dac49f8df7086e16f461588cd0962130452b83c514b6159c87883f5094e0bbc26784da84171664083820b177230943c78b7302c22fbc195874916b6021c0e8856d088a09f41ad420b81ae041c00b818d0a9a166419f87cd03e607ec5fd8b71018e05845f683af18560d5449b893911aa16fa0fdc761039b435c2984133834e032400a823f026605e641f80d08267035c083829f0a9a166419f81b70f9a07cc5798ae102662ba43a9878f131a0cac3618df715ce18d44668ad9011613a421740c9802a02fe42180d080670cb40644015834e00cc00a8bcf14a62e445e5878d13822f2406b854d0b32005c08d81c302f243bc03f8147004a02fc50b89371786237436781ab103905e65e5878d17922efc6158dd3126e24e449d8753121e237432288fb179a082c0518bc3178238745b24033802a00cc0d38ba5173e01c40bc81cd149d05e65d0807102f20ac41c281fb0a6e09ba158c78d0f9e16645ca91e106de2e3a0fdc3850816190a0bcc599172a134c1868b768067069c0198017002a16640fd8c2714ce308c4ed817905622eec3c78b7502c20ebc5f8839706561d241148b5c8563))))) (q (q (q (ReplayFast.packedGroup 6 0x63c723813d0b3616942c8829f02f207343a482f7037218f20e6c1d1002e0d6c0e68287045e46c4501417982f20cfc8d6422380d2088c105c3970415088e144809910861e020b3c30904150266034814305120264150822302ce01a414c81d106aa10341da83f3053a1cb439185c6844701a400b82a1109e0ed4894835502ce46bc111833f03f63eb468582a71ba90a860b3859b0533088c14f81a303f62f1a04cc28901320d3408340998132011a0b9c8450f010266144817300d2059c0348289028602643b081511a721e3c11f4099813207441a982e50e920acc15a91ad05310a7e1af8c1c8533297c5598a9906e20ad2144c069236907362f0825504a63164060807d2221002e0e88017031e3db4137835501ae0734005868484fb0bac09b82e6847f035c2ce81d101ae11143a98eb70c6a08fc17f427385b600bc624425f80d20162120c843076108fe09e869084472b5c52f8ab306ea07ea04cc099178e026467583771a71002e09e800a842b29140d08a5e841702b41d74209967e07ec59e41738712326a06ccceb156603645e34111822205ca01fc569007e18743df82151cf1081e2198ee082e705cc60d420580d217220fdc5a5077502b619d80ac83ef069c6ec4055807e01520f9c1a70a010796210817e83bf3fb48b8817e83b7005460d41d5802a30720e6c5d103aa0f7a0d7c11b165906b60348114813302645d9837119cd02661b680988027005c00981db01861a8a0c8d1b3156505e6559833f15a9045602c810f9a5e042619f8d128097012c21340c588de0312078c01518fd011e08a804681a3069c20f4047864a011a05fc0f1089902866298c5480ff05442b1877508ba01fc70c854910b901fe175807f05d1026e392811f0123099c4f9407f85ae23ca034c02b034e2e8c01581a716b601a400a815121ae0442034c02b0211019e1c3802f00ce39aa015c0270056069c03480910376028452781bb036e2b7c05f8405013600542b18695172a11ec49b893911ba221c824874913722d845c78f5b080e2d140178845021e435c04387071cf20b1c0ea807e8137026c06884b514ad034600a85630d2a05e204dc7cd067e166423d8937127224ec1bf888711f6026c3f340bf8aae0cfc20281f3173d028601381a701222e8204dc4c70aaa00542b1833f031a16642d890f5196a01b409e819b08be115c05f8412812301a40d380270056005400b81b70376024404d80a10ac6054417780d11492074452540d18f3e0052050cae915b60cfc2ab81f315e2005c2cc83af07720d5442283bb15ed026e2ab81b7067e005c00a85991eda2ba40f98af115360ebc57b835507760e02048c1bb002e00545fd91d314c6158c0a890ef05de2fb4827847b145624e43a4909e80d3069c5c88015023646cc0a88f6d0bc9019e17987a50b7605b44ba893512be1bd403440278056005400d8eed005e210c3cc90d30d96009c0d38bfd13b20a7c39d809b040e441c6108c0916b63acc3948bee804f006c03380151dda00bc4218c750f3203340d380910e421d24013815b0135019e00d8843002a3bb40178c750f3203341648561005613f40d38bc113822e9c207873f0556026c31884c31792019c34b8fc91f760bc47d2401b8142006c00a86f90142046a05fc52706d502860d380a1002a042437c8ba28143069c0dd802b014202fc1c88015109a15843238b97149e26e45d28b8f102a3d6c1a2899b048224fc23d8b94817f213400a856122322b2c3a49049131a24fc0db82c315d211ec57340a181420cfc5cb8a4f173e2e940f9809d0aaa15645c78b9512ea2b7a050c015014206dc37c8af715c22ba404e8af08143005400b8e27036e0714574852104de260c46e80d0805706ec015409b8ca21c82049c4eb002e031c00284b90d6a21e42a181af03a21ce42c183d10cd100ae0d3809b002a00ac3d480930e56294c0508bc9017e2e42050c015009e2efc2b18599185618ec269893b125a23ec2c981511721026e0d3801500561ea4049872b0b32026c53280a1017e2e8a050c04f17de158c61080a10c76134c49d892d11f6164c0a88ba281370054049802b0b4e06440d6809b0e4e29448248983149e237400b8f5b1886299a04dc0150f521cac275809b0a6102fe27580170772211405f41ad83220054049802b0aae169c2cc8cb5027a06b4393904900b6263405b893f0b7a12c40e68a5705c2397a0e6d1e914b6137435a8a4a835b00547b6816d0f521cac2d389090d561ad422d4191812600ac00a85a70b3206b40c88a610e4e29443c78a4f065605441028a56832300543e6833f0f521cac2cc81cd009e2e5429285630aae1ea42d38b9f202a466c61584d30d8624ec49e874911f6258c38a8a87078a0524208819107d22e620e6c563002e054429680770cfa08140b490130cd608dc0c941ad802a024c7b68a4f002a3db42b189350575024e08d81b70212069c049802b147a077c5708adf002e1e3c00a81cd15ce155c2d381ad03ca1f3419f818d0b323d6c1b7899513220dfc44384bb03361f9c38d8486835b2b8456f8017027a06b40f2cc4308a506b619f836f03660e340d641e38e920ba20efca3d002a2b7c00b826f08562b6a0e6c3d110f22b6a0c8c44309be025c62090070955024e0d3823f00e2024c00b80150b4e13f40db8ad90772005c2dd818f0712) (ReplayFast.packedGroup 6 0x160e880050b5a010c73e87b70ee6140c10c9073020101b60e88351045e0a1c146828f043212bc3db8cd7008501761d7805b04de0214010835500fa0ee4421805d003609dc141816f08610176000805b04de01f404280050042042c1dc80c7052a01b427e85610296054c3ba815f0e3e055c54a81210f820174103406d875e016c137808500420d5403e83b91086035c00d817680b702140028021021601f400083b910860ebc1cb879d00da0744676805b020e13f42b0814b0eea19ec3a382e70c9a0b041818307042e0f0404d8cd70bc608cc129405b818e45a402d8127238e03143ba813e80db01f41dc8843075e0214010835500da006c13b828302c610c2036c07d00020ee442183af072e0214002802102160d54063806d00d2059a036c79d09fa15840a9877502be169c38f867b027e2a04333870d0bae1764312812b02421f6c0b884690795016e354825a8043042c03e83b9108600840a8801b0229014e00083af1e020424090402180a6000403e83b91086006c08a81c31daa0014085815700b6008403d8267026a137c2d686be80b7000403e8ed50386055c13780050ad219f41dc89f3004a3c04090822f00ba094c56781dd05c6016c55491f10489016e1178295088e2a5405a87c10b0e081a029c00100fa0ee4421801b022a070c76a800501ae15a408583af06aa0e5c249879d21ea170c4ba8c83190201b42cf813d00a6016c2a780d911f22654830811d0a5206c41e3891712421ee420988d51116262426482271ad5047667d8dad129a2fda06cc59f0c8a0e6c0d88d6280b736846c98cf71abe2fa406c852080a719f4012809b02da124c002844700a645a408e82cf00b615e435640538f92180c25884df18d2056460b8d0500a636e20acc7c9036a206c4ca89990736244c6758bc70bbe35920abc0ed0d8904660c58e7082170ebc1aa807d0772210c0bc85610232006c08a80051dd61dd413b851b05d20bac82782b302b206b40858157162a05bc19f88d51b663d546ea41ad95de2cf459f8b2d02222c920acc4fd0f3a19ec182841a82832bc4573849715c1041e06b83af06aa01f41dc884300d2056408385b50b3e1f240ab833f073626540c881a117ee050460b4191967242b458941798232021406b83af06aa01f41dc884300d2059c13781778b3e0564083816f82ae0e6c4ca8f5b048d059e06b8159020e167c0b1c157073626540e490ad1d8d056659f81a103a9047e281816f0ca50466000807d21ae24641024091823e046404841118f2a06cc1c69132810b01f404283b8821b099c30141099b0208bc146828f095e3262083c28103b502960fd817681170824596407d8bea0434083807d021a02948e98a79011502960348c7e80fb0434083810d00d201f410281d103420ebc60d8bb3178e0d543c7831702c606343d087cd067e1d2408882fc80fb01a408682050f020ebc53c882701162c9459e878f00f9022e0008161014901f600083af03a2169411f807701162cb459c8b3100fa1f3419f855b0c76176408486c282870acc15f833913e637d2045c4fd03a200042af808b042e19c42b6411185660b9a052c1d100ee0292086c3b9109e315c086410f89a6261a086c10d00d22812086c84f00e201a46968d0d0f1e344c69787cd0b4a2e740b2810f1a5600040b08a791a32337c2ad863b0dba1b0c6918e290ac619f410290d7010e05240a78c411cfd0406143825480ab158c02a40d18e921dec37f404783a23d6c4cb88c90f9e0dbc3d887b30e9218d417c400180020d24768810d01a2306408680d1000213fc60b8047000204444088349028609bc086810101a22e1420684d70549050e023811110220434068800106922ecc2cd8bc7031a1f3c5ce8f5b000a30dc4ca8c0d11ae19142a8859f16aa0ee40e882d30566218c19c822106a209543f687fb0d7a02a40ef4111821a0344000834902663072086c1bb020304040688a5e82131d241ad410181a2000400a81b7149e30dc51e40d180020bd40f981a3034e000427f8ad100020d24068826f034e2a6400080d1034e06840c58215154a30dc06b859f0aa213e40808ad706fa1e34368881d1332244c4cb88fb125a265432288d705da16dc1cc8ab3154a1f3c4818143226e074456182d30bbe30cc05182b306360ce44658225038103460d18101064e16dc0008143008e07cc068914302ca062c0c881a715ae2a947ad87cf186e07444ca89971336035c46b864511920e0c27c85510b3e0b4c65d890112060acc19c83010cf2041630f88c28203000407fc83f0da90366360894c817f03fc0808105021a3dc2052c44500f90266087825e800300040884085908606b2021c1d102b2010c01e869880fb3adc3318e0308a9016e8258479049e392a004c07d1e7d000604c817900d200041c281668003011c0a1809902f2175408481d1075615a40b680850f3a1d1c7138005002e08ec05f80690f0243d42368ed500fa04f4012800112ca08643a4876303fa178c119844b04aa094c31f8535016e1c9400480a50b5a29dc02d867f098a0364720400183a2001400b80bf0c9a1edc10982e70582178c119844b04aa094c1e7863f0e4a002405285ad14ee19fc2628e910002390413a8e74821301a4084805882f3011c1448099028607441d5845d01ae15a403480170446090440a8ed505de)) (q (ReplayFast.packedGroup 6 0x35c02987c900b6002c86b8a330d76341c6d781470caa03ac6dd405b98fe07ec62f40538b4a37646b88db31b4a1d4c19f86e2801b007400b8005102a004400e8047001a166c02d8053014a10a202dc01d0b36169460c8d6d1a9a07dc18a839f1139014e0008005005200740088047001a166c04580530f9242344ca8645110e30ec3cf80d680a700040088047001a0014014801d1ae21d8486b8204808f0044105800502e60072021c1d121ae021c67983a8805b005c06384b909d621e435a834103ce412c12c80630a5900760088001000a00a404c8071000a007400080871cf208ec3a890d7005216ec77d884502b639bc0178c431062023c04187431d3206fc3c185110a1e052433e8e7f23ce107200ec011003a00340168000807f12cc6f086d70a5632b200fc01f09ca039c301401d8022000400e802d800a00a408a401d800200140148845022e0812008c001000a00a4034400d800a21141394005800a0bd401691d3003a00141a4826f008600b4002801d189a0044006840d007e014c0008005069200345778bc713a206343e7908f132a235c322804701a213c2029c043007e00040028349003a0034626840d00220744745802d031604bc0d087cf032209ec4d68b33132a245c2d188d7008e13c417287490ef604f40e5850d01ad011e0e88ced028500fe00e8005005a313401f4043801a00b4283403f801a10c2016c001000a0d2400e8c4d0022003461b8161075e035c1aa803f005a31fa01fc1d1010e280c671830309e100b663e8c8316aa476461b868918be31a48478e6d132a265c3a4864511f600b40518c6a805b031c35e8edf2096096a00ec00d005a45dc0168011000a00341a48001003a290c89e85071d16074403580650396035c2188247007e0c5c0d08047178d00fe2da84f90b362bbc0d78b33031609ec0b287cf1eb6245c4ca899713360b4c46b8979119224041c182b3087604641808105067100b6008800506921b5461b83af107e00b41cb804301e100b600283490002004461b80d70daa20fc0b081c3001a007402e804318fa00fc01640438002058400881c303a2435c0438cf321be051c6f38e50807f316c62f8c6918d63d6c4ca89970c8a23ec051402d946e36946d988fd0e9208a4641401d800a0d241d78ebf0da900460388001000a0d2400e8c4d001a05841d7826f06aa004406b802d1a5900460008161000a1b541a485a90ac632d4008867d126a43d40a480550122012c12d87f71f7100b66988d131a562e7466f908f1a3226544cb89990c8a23ec48980e2803b003400e9177003a0034000805b163e34c4686855d062e34ac68987cf1eb60dbc1ce8f61132e314431a8d1911920d5c0e3401d801a00740168d2c803b00040b080010ac619f400285a9001a0d2436a883f075e0e5c008801d029e052450289f300a500b6006800500021b5441f83491a1a34c402c83af06aa058406b8b9d0b3e346468987cf211e04940ca89951a46191470e81b11a3d00360068005002a00b461b91d30ef616a41a48849097e47bc2b086b9077e23ba016c6d5109200b2006c1b7034e019c01f8001000a0d24006826f0085019e002800d189a114c01fc005002a16640008349001a31342ab87a902c230dc1d78355080e1e340d38b91173e00fc5ca400d80ce0714002800d00ce016c00a84530f1a1dec2cc855700da046c0db81a70f9e46040a084cd15022ba2036c349035501ae3bd81d10e1e33cc1ad827d0bc239ec2f94067801a001402fcc370029017606385ab0d7a35ec61b80c70b561af412d8259209608bc34d84810e120b64171858b02750036006807080b703fc002400d800a00542d485570f520d2400086d502c20ebc41f83551a1e16640088397003a053c0a4800d034e2e445cf80bb172d003600280010daa20fc1a48a0b001a014e8c38052808716645718add15e205f4186403f89a6460200ec5630002396c71d401180021b5441f8349075e158c2d480c70d7a14946bd825b00aa435c043893502921d341cb400d817a069c4ed8154800b01a400680ad000900360068005002e01c2006c005002e00bc000800d1086033486985690e761c8439f867d0a4617f40bf81870a8e05a40968011055200fc47a823d085a130c271825700f627ca008c569030e05a40bf867d002e1984383824d0496074c6f7812b0242057427782b901f500360028017005e16ec0008011070e11d42d782f31cd6017c0338563003a030c06380bd0b5a2684069800d03fe29c409c8024801b18b400080170df6003486b813700d5003631680f3001a079200ec005002e000400885af00be019c2b1802f070e39ac17987a502c20074497829700d234b400b87831c5219ac00b8b9d0142067200ec001002e007486b8087208a3c041d28408803b18b42ca800d024100460008161000a005c017805b00220e2410280871cf220e437a86f309de407c0658128802300040028017040a435c0438043049602f47c0801d0021016e0008161000a005c01780c700b60e2410280871e0239e441c86f3052e407a02dc001018e001410280438002058400b802f010e3c0473c8043075a20c4065901f0c620872021c8392326076480f40218d9e0782002c07d00020ee41d7810b0042021402d826f00ba0744679806d018e02f409a800502961dd41ad85e113e5) (ReplayFast.packedGroup 6 0x21141aa83891f5a01445af401f80722d9c00e815121ae3d4a00ec05f00d1003601c8b6700222dcc61b800c8033330c1e38cc080231f7401c8b67005632ca006c0151965002e01c8b670016005c66789f91966063400c8b6d070216dc0d1816d1eda2a3c003826f194a070c27c859f191e0034660837119a61f3c54e88f7132a265c5b98645120623ec0088029086e332466680a3198616ac26f8e4b095245f40648236803300e45b3800b196600645b68c8f13f2333c01c8b67002e0dc41b281a31eda05b45478007194a070c2a88cc1001a334c54e878d11ee265c5b9892d002200a46648ccd188218ec0538139028e078c3d7400d807200345b34019807208ac5b3401180722d9c6268cd306ea423c0d08999161a244c01c8b6703462a3c014897504de333466085df191d001e01c80d716cd000e00185a909fa158c2e087a502da001c55a801d002204d40188516802331340d484fd0ac6170400385a910ee000c00c801d0162004441480ab13f6012c38a84190f4a05b455a80610245007600c801110520e2c3d2816d000e2ad42b1887700061f4400e85a909fa17042dd84f707f2007c3de89fb015e012c38a806121e9007e00185a902da158c0a4851700c20612008c7d11cd61e942dd8007028a05b455a83d50ac621dc0018011189a00742d484fd0b82007c0d286150e2a2a041348061083227ec021841d0059010e00e87a50b76001c0a287d110ee000c008816d156a007c0d283d51cd6185413489fb09fa158c2e085a90e2a10640308711189a479c016401f8fa239ac0018c370b5216ec37d829b0631001e00c85630fa2313400e8c370b5213f42e085bb003e011c4148499093e163c18c80070272010a003c5bb09fa1f442d4858f186e052409a89fb205e33e438a85d312fe16a423f83d9000e3da2023c019003e21dc27e85630b82007400183fd008e1f442d485bb196a052401284ad13f611242c780b100961c5478c85a910ee000c00c801f09fa158c2e0801d189a0ff40238cb5029200944fd85bb0fa211242c780b100961c5425680530ba625fc26f81a880a7313400e84fd0ac6170400f83fd10ee000c00c8047196a052401289fb0b761f442d484490b1e02c4025880d06660cc438a85e30c1a095a025c7770eca1fdc2c685e2808f007427e85630b820ff43e880030b5221dc252849b094224ac8f380ab1c1a3a5c28c82711c761d943fb8e1d0bc608d43454043a05e1462016c1230351007e27e85630b82000c20085bb0f4a254487a401990ee000c00887d1189a16a427e85630b821e942dd80f91682124400f86830dda00b41668018805b1f442d487a5168221dc27e85630b82000c626801101f2124400f85bb005a034c0b691370d5900c6030817e803f1bec1fa801e805b16a4405853b221d007e2b180f90bc614ec3b2833308461b32008c7d1189a20f471a80db0e261b7c19986b31009001e2d487f70d7a0f8438a4003800605b42b18c3709fa001c0f5862d0402080c0fe86270b76007c28c814900220e4c185401f8ff220043988cf4800f05b43d385d9186e0c4467c8cb4800705b42b184fd00060d1c003801f0c4a00c200fc7a702da13f42b18007062615bc2dd86430062085c32686490c42193c04383a309ea3cbc7968ed91d262154135800b1979001e0fe864280071e9c2ec816d0ac630dc2d484fd0006001c28c880d19f216040f58310800f007c2dd80010f4e05b4003830f062208041c9401f8ac605b427e81eb0f4e0c44434846c800705b43d38c370b52000c02a824f03fa011c188800790d232d2001c6bd0d6600043d3801d02da158c2d484fd003e09240018715008634d2001c01f0d7a1acc3d385db003a05b42b181750b5213f43fb87f1000602a4712854b1c760ffc0a489f31fd9000e124861105da3a047718ecb005a3d0413286770096189c74e81ef1186229c4568e4f1136416c43a82bd039e08b47038f250006001c69a840300e5012e7a0853f0f4e42d4319820101dd00b6740861103da1b6c316825d1e6e3a742f6861903dd007e35e86b30f4e176c2ec85d70b9e007461b85a904a6011c3f8801f005a07b41478094805b16a400e86bd04a6011c3f8801f0fee1acc000856309fa05b42b781750a0a00b427984ef01fa02242018e811c5a381c03a83cd10e23c9444d8c870e7a3cda023c6bd0d6600043d3816d0ac616a427e85190e2a012c021ce250b0220243258884805b158c27e816d0ade00742d487f70fe2007c29f8ee31e823cbc7858e2d0e16098c089802d03323982016c5630a263fcc2fc401f8ac613f40b6856f01661e9c2ed8e250a96163c71d83ff0162331200ec5a902da24a2009c0010c11002e00880150002002c12840118002190a006c387031d002e71b8380800b1ce43988ca7017d0006002801d0722007400b800d04de000400280290022002c006801d183628d40d08b3d0386010c2e4400d8022002c00080050052011c7378ddb1ade1f3c00e80131a12306c1be818b0b6a375c51a80170342423c59e899502c23db43228da3055a035c6d889790a5e06c42c284371b7a04f43a484e5003e0ba48be90528017007400b8005102a0074006801704de00040028029003a00440068e6f081a002c0168429014a474a016c08b1675002e002800d1cde000400e8011081a00a40b08f6d005a))) (q (q (ReplayFast.packedGroup 6 0x46c540db800234f2055c78d0ea616743e487ad2155003600680bc80af015c8ce40638002383c0618001015606a40318238815700040de81a9047202a400e80c321ae01dc09e80aa80c702242b3897d1dae391c0b580630121032e0008768815300040548d7c80f7022400e404b80020372018c4bb1ef900b63e48165131e1e540c4401b8002006c3748e0b1682012c8b280cb0f4615ec06d802d00f600c200ec03900020834000801c808f1e6441486ed0de2011a073c617017902ee0008328808f00ec74a401f808e007a00bc017017501fe00b807e8117005c04540e3802e064a04cc0170131023e00b808e80bf005c02f40e1802e2292025c0170095036e00b912281b3005c7cd40d7802e2032069c0171f9d034600b8efe819f005c78440cd802e3f42065c7d70e3903260b481828057005c015400b802e002a04fc0390002027a063c0870161016602c8126818b06340f840a3829e028a061c0010c510306000885680ab0a341488378806300c43f980331061007e02a801e807f0df401f40bf82a23f6205ec00102050176265858910821b9c27283c90e5e151402e40bb90760262042c96112ce243c49f84170ad630aa039c03901c1017e63b8072801f0004007405d80be017203fc085209601fa05cc06d090502d60b6879d0ad20da2059c79d003d01062ff8040816300040d4406f807201bc6c140af88e611aa056c001047102ae836821a8153069c01440a797b22f542608bda814b197419b40a382920092004cfff001200140b4805100b502862ce82f6802f000400b40538dd2014a00bc0170205020e01c8d55067e3622002c0830009027623880048023004400240938126001204dc4410009018e03180048133180400240978ea2001204ac10d0009016e02d80048123124c002408f852a0012046ce1d0009022e1568004810b21e4002407f8972001203ece8b000901ee118800480eb08bc002407384a60012038c0bd000901b635e800480d7031c0024069800216840d3803900022f6a033c0010b41019602a87c080230044060406380223942030c011012d017e00883fa80bb00448d2405b802239fa02cc011046d01560088a9480a700442f5405180223102025c0111519011e0088464808700448f3403b802225c2019c011191500c60088a92805b00442f1402580220092015c25b000900a601c8bd2804f04c46bc8d7f097a361200fc5690f81007601c8d7880371acc00240198b9e465200ac011224d004e0008d168023000401c8260801b211c002400180020012005c2590009001e1078310800b00140098011002a01640068013000a2db400c80071956068481e8b0c800f0064003801300722d9c002800b002202b400a8ed116e62db40c58cd30f9216941e28f5306f622741c08995133615a40bf8e7906fe19144438383027a066c7a682f7023202dc2a7874901aa33041b187c08033004c5b681a1161a0e9c0438642802b004c651800500722d9c659833f1da62dca009c03916ce001400980150ac213f400583bf003621243b685a908b6005c8fa84bf239e10542a0867f1529004e00a86e1004d002e002803916ce002c008801523de009a008cca3002e00e45b385f10009002e01c8b6700160054651800500722d9c0058015015a27e45b6838103463b542b48a8f102a19f40e18ccd004a004465589350c85004601c8b670016005400289f903462a3c0198b73002200e45b3800b002a334c1bd8c9313360e0c08c80d5031616d400387c9132a1de421b888711ae0dfc2cf8111067e027419a813d033635dc6618221016e1a341a1400b800a002c651800d80fe0e02005c00523de00e400d8b66800b002c0028ca280171164002c0051652333a002c381001600147958caa800b00ac5b9800d001600e45b3801d0c86007c00385510b3e13e44fc818d0f1e005c5b685b702ca00b40028cd30f9e3d6c4ca89971336068c0ca8645120624041c1818f151e3d3421b83e719760e5c86b80d50916051c0fc8f01199208dc4928018800b005c01c8b67001a0074321801f000e00ac5b9802d0b3e1e3c5218b5f006200146608013199a18ec01d4013998200e45b3883f000e00a44528d5b151e033c05c8cc2800b00e45b38a43107e00745b6801f002e02340218ccd0052229432f8013151e033c00240438ace05941b6803916ce00740c6801700862af42d58cc3034637cc5478cc90386387a021c03916ce20fc0b2836d0b6e001c2a8859f0f1e005c02183c5239e0d647098635212a11bc8a8845080871f4401c8b67107e27e40c68017008633246f98cc30b561a944048e150c6207d2021c3f5085a138c78f403180722d9c0158b7314862d7c3e8883f001a00745b6816506da16dc321801f000e167c0c6878f002e1d240eb8807101216ac66186050062159c0468013199a068c6f98a8f1c3e3322009c08d00722d9c521883f0052004c2708a8f01ee02fa018c7d10e9220242d58cc3100e1a342a884f913f233041e38fc508c21eac6648fe1224618c470186a10dc900b65b6859f00722d9c016813319a500b60c68f5b132a266c0d1837f07062a3c65d90d701aa04f41b3402b801a002c01c8b67003a190c00f80070aa2167c3c780170f9a0cfc3b087530c5e1b0c4c1898d0c6a235446e8df71eb6142466983c5137a330431d8ccd0766) (ReplayFast.packedGroup 6 0x2c2017c06b016100a627580b0804f137c058402381da02c200fc0e90161007603c80b080330204058401781ca02c2001c00300e5003e20183e2800f13a400e400589c60072001c039028603c40568039028603f42cc800300ee16e4002825d02da005c10d854d00321e9407b80b1026e009c65284df08860234381801d0096134c615833f019a24e4068811501821914007800721ea0204098400782da0afc4be811f000e0b4a00cc143002e086c07a80190a6615a404f8039028603f40018077016204dc26f90570d96023402587c9087a426a00cc0050072050c07e800300ee02c409b90f508da19f426f803d028e014402c40179eda0012007c16d0ad215bc3d285b90dda011c01d8211016a195c00f400989ca02c2001c0b1001e04dc0078039001201a40d384c10b320014056816d0006012c00b801d23d224e432280c3126a435c7868563027a0e8408b8c4a802f05b40448567009e40f40c083a1013e04f42124003815a1214004825d005212dc00c8023000a1f4400b806d0006035c3c2807d018500a60048069001e13042cc86d3005e02b4014806b003a00c406a8f01018500be09b800e8047003c004806909821b4c242825d0dfa008c00e8137005313a4035819701a5008e0048069001e069c07a848504ba1bf401c8113022213042cc86d30e520fa48f48031010a3bd449b87930f22243c46e84a3116210fc13682850e3218e44a38957004603fc7da40238fba1a72007c043000a02b42b489350185002601c8009004603f405d800f013d008e0048703007204cc007c0e701590026011802f0b32002400e91e9126e237448784bb07d2121436b84950946264c06f85710052015c275800e805f002400e803901ba03f40c580bb013e003402587c9017a00fc017807f02150026020800900960034021c09f01760472020c039036e069c077809d026d003e136827904fe3ebc7d3828b1f31002601c80cb0fba001400483a1001e02f402181010072024c085843901060102021c65b0cf501063e485a50fba16cc04f8101055e033c4ca8903031a0492017c0051eda02b2007c7c90dae069c1498029009e02b2004c0050072008c004865b001e154c2a6810302da022480680b3017a0b8c09d400f8cb615943e486d7000a25943a4800f10362a441b98011807203da007c5a5132a1914443850d032a0282004c6d70fba027c08085510ea61e3415780ab132e1a3449686ef1c6100160028039008602c400480b10186004405680a503d200ba004c09f001e010407d878f008616640088009015a455407a83ef1dea00a404b801c805f004402080430b3203ec00480ad04ba039c075915501ea1e543038ef5005200741f8843500d600ba021c11d0083062c09a8011015a00e40d3800906ee037c0b2819f112e2674020804301b9010636b8c60802300140344009800a01a4008801d001202b427080c28023004401180ad000a00e402080fd00ce010e0738138808300440118005004f00e403481a7016201dc007805d013d008e01c80ca80230024201801100720974002806900c6022c0584011800a01a405681a7023602c41be84e50022012c64980bb017a266c04f8ed50706046406a80948023003409c4009825e069c03b40058022069c01c810d015a0504008816503160ddc0028039021637cc09780b104ba021c05d809f0ad20022002c1410022008c12e80bb013e009c0d380ad016215a402090d71e1a05a4048800502b9010601c810c805f0f0c06c40278176027c01381a70eea004e01c8012804f02ec04f837702ca1c0c54081a7004e02b4618813f0b4e0524058806108ee00ba013c01d03161c0c01c812f004e1b62017cc31029204fc1ed871f0ac216ec22184df00a204c409186ed010e010403240158b5601b40904011815a04740088557018a166401c80c3002a12c42de893d12c602c426f84e900ee007403586d3021e1a3404d80f0802b031406180b1010e01ac09540118186008c062809f016216ec12e80ad1e1a435c2b480870a7a05ac0b4801100b60244002812b005e010c05780148047050401c814301ea018c01c811d1182266c49f81b701de02c42cc8c2b003a02242b38703089e013c274806f091e008c0534143815a02c405d809f0ad2097406180910179050608d81a701f50056005801501c101c603880b0826f00e409b404b8072012a065c0cb01e904ee10f80c281f700e407d41398176027a09bc1a700c504d60d3811a8267003c04f413180a212aa097c039020d035e2d580d682431f4406b40e1824202c2062c03900c501de01c8108801f01a400780e10176018a007c04b015a1ea4034800f00c6113c06280971272007432280bd0186435c03b813d022e3c8403740c5801e165c03480ad012e00748f4810919e2022a04bc089012d000600080c480df0004037412d80020d8202ac00100a901ce0008072824b00040bd4029800200a208ec0010379029e00080a68107000404140278002009a08dc00105bd03d600080f4822f0004121411580021712089c0011389044600089c2821b0004632410b800235f2084c00117a9041e0008d7e820b00046c1410380022cba080c00110a103fe000885281fb00045ec40fb80022ea207cc00117ad03de0008bbc81e700045f040f180022e4a077c00115c903ae000839481bb)) (q (ReplayFast.packedGroup 4 0x19640834021815a006e06380c2802b001401c8001001e042c05d809f001a01a42648013078e002c06e80ad0b3e40f407080db025a02dc3ca84630dd5001601c8001001e042c00580dd015a004c001811d0176027c018800d00d2001408380490021001601180050075003e056800700da00e4005800101ba02b4009859f0a0a13e4017800f002200ac034818d0f9e00d401785ab00da014424084b1004e10dc01081068003002c05680130b3e141427c80390b62069c09b80f300da16ac0178011000200ac3e7800f00d2001c615893711d210dc2408045009d001e0188006801f01b4017802b008e00a4306804d007e003c018400b815a000c00d806900ae027c021813700da005404c802f001600ac047860b00660154070803d018e00c401b8a5d0c763dcc07140438086015e00180ad21aa20ec1c7404780520142009c0ad0072011c08280130df2010a023c039008e158c0d380f8808f069c10d81370a4a000c0178047018e007402b80250146032202bc02f0b4e149403a80170016017c01e846f017d011e4f6804701c2005c012404f8c1a003a00dc83d0035001e003804e80a300bc05c404f805e00fa008c011034e0492023c01f01c101060638ffe807f04ac058403d824e02c201dc1290161001e00380b0800b0014058403180f6) (q (ReplayFast.packedGroup 3 0xe001801700e20382002c16b003a3ffa000c001013e000c002801f002e02b405e80099daa00940a6801902fd0006001800500460354000804b0026167c01c80bb023a04248f489371272243c3228887069e465a002c039000a02a4056802f00360382002c44f026e000402580ad0026000c01c811d0176027c00280dd00a601a423387cd00210016056811d0176027c0c580130a9e0004025859f09f200e43e4846700d200140b68041018500163e488110b6e036c0968c93131e26541f48903020e10dc004802c8003000408e800500720004007810b0016037405680030176027c0068069004240f400a80db0046) (ReplayFast.packedGroup 0 0x2f40038001015a00c400280030011001e04f80bb000202b401c800700c5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33181 : (runProg 6 (evenMask 217) (s33181,get4 s33181 0) p33181).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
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
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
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
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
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
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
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
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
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
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5894 := (m.poolC false [17] [40, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [40, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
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
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 57] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [40] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6613 := (m.poolC false [30, 53] [40] 0 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [33, 54] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [54, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h14 h16 h20 h22 h26 h64 h78 h79 h81 h88 h92 h93 h112
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s33181 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3202,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z980,(R Z4436 u26 26),Z980,Z980⟩,⟨Z1833,(R Z5292 u79 79),Z1833,Z1833⟩,⟨(R u113 Z2552 113),Z6016,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z178,Z3403,Z178,Z178⟩,⟨Z1166,(R (R Z4800 u22 22) u26 26),Z1166,Z1166⟩,⟨Z1994,(R (R Z5410 u20 20) u112 112),Z1994,Z1994⟩,⟨(R u113 Z2714 113),(R Z6348 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z356,Z3661,Z356,Z356⟩,⟨Z1386,(R (R Z4947 u20 20) u112 112),Z1386,Z1386⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5571,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2839,Z6580,Z2839,Z2839⟩⟩,⟨⟨(R Z613 u80 80),Z3868,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1594,(R Z5228 u79 79),Z1594,Z1594⟩,⟨(R u109 Z2320 109),Z5770,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2994,(R Z7030 u64 64),Z2994,Z2994⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3238,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1042,(R Z4604 u112 112),Z1042,Z1042⟩,⟨Z1875,(R Z5308 u79 79),Z1875,Z1875⟩,⟨(R u113 Z2602 113),Z6076,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3495,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1198 u88 88),(R Z4828 u26 26),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2035,(R (R Z5437 u22 22) u26 26),Z2035,Z2035⟩,⟨Z2762,(R Z6404 u88 88),Z2762,Z2762⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3715,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1467,(R Z4987 u26 26),Z1467,Z1467⟩,⟨(R u43 Z2212 43),(R Z5629 u26 26),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2869,Z6644,Z2869,Z2869⟩⟩,⟨⟨(R u16 (R u14 Z778 14) 16),(R Z3997 u26 26),(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨(R u16 Z1631 16),(R (R Z5244 u26 26) u79 79),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u45 Z2337 45),(R Z5807 u112 112),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u107 Z3041 107),(R Z7545 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3295,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1127,(R Z4738 u26 26),Z1127,Z1127⟩,⟨Z1913,(R Z5331 u20 20),Z1913,Z1913⟩,⟨(R Z2652 u20 20),Z6146,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z283,Z3553,Z283,Z283⟩,⟨Z1284,Z4869,Z1284,Z1284⟩,⟨Z2057,(R (R Z5476 u22 22) u112 112),Z2057,Z2057⟩,⟨Z2782,Z6438,Z2782,Z2782⟩⟩,⟨⟨(R u14 Z472 14),Z3763,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u14 Z1535 14),(R (R (R Z5193 u20 20) u22 22) u79 79),(R u14 Z1535 14),(R u14 Z1535 14)⟩,⟨(R u107 Z2236 107),Z5671,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u113 Z2928 113),(R Z6708 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4212 u79 79) u93 93),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5260 u79 79) u93 93),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2491 49),Z5847,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3102 u92 92),(R (R Z7740 u64 64) u92 92),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3322,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1150,(R Z4780 u79 79),Z1150,Z1150⟩,⟨Z1964,(R (R Z5372 u20 20) u93 93),Z1964,Z1964⟩,⟨Z2674,(R Z6232 u64 64),Z2674,Z2674⟩⟩,⟨⟨Z321,Z3602,Z321,Z321⟩,⟨Z1352,(R Z4925 u79 79),Z1352,Z1352⟩,⟨Z2081,(R Z5517 u26 26),Z2081,Z2081⟩,⟨Z2817,(R Z6488 u88 88),Z2817,Z2817⟩⟩,⟨⟨Z512,Z3826,Z512,Z512⟩,⟨Z1578,(R (R (R Z5209 u22 22) u26 26) u79 79),Z1578,Z1578⟩,⟨(R u107 Z2271 107),(R Z5721 u93 93),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2975,Z6863,Z2975,Z2975⟩⟩,⟨⟨(R Z931 u81 81),(R Z4284 u20 20),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1780,(R Z5276 u79 79),Z1780,Z1780⟩,⟨(R u113 Z2518 113),Z5956,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3179 u64 64),(R Z7826 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3207,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z985 u81 81),(R Z4464 u26 26),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1849,(R Z5296 u79 79),Z1849,Z1849⟩,⟨(R u113 Z2556 113),Z6032,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z185,Z3456,Z185,Z185⟩,⟨Z1186,(R Z4804 u22 22),Z1186,Z1186⟩,⟨Z2008,(R (R Z5418 u22 22) u26 26),Z2008,Z2008⟩,⟨(R u113 Z2726 113),(R Z6364 u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z363,Z3674,Z363,Z363⟩,⟨Z1403,(R Z4954 u22 22),Z1403,Z1403⟩,⟨Z2176,(R Z5579 u112 112),Z2176,Z2176⟩,⟨Z2847,(R Z6597 u64 64),Z2847,Z2847⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z3876,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1607,(R Z5232 u79 79),Z1607,Z1607⟩,⟨(R u109 Z2325 109),(R Z5781 u112 112),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2998,Z7165,Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3246,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1063 u22 22),Z4648,(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1882,(R Z5312 u79 79),Z1882,Z1882⟩,⟨(R u113 Z2612 113),Z6092,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3501,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1221,(R Z4838 u93 93),Z1221,Z1221⟩,⟨Z2044,(R (R Z5443 u22 22) u93 93),Z2044,Z2044⟩,⟨Z2770,Z6414,Z2770,Z2770⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3721,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1471,Z5001,Z1471,Z1471⟩,⟨(R u43 Z2222 43),(R Z5640 u26 26),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2878,Z6657,Z2878,Z2878⟩⟩,⟨⟨(R u16 Z782 16),(R Z4056 u79 79),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u16 Z1639 16),(R Z5248 u79 79),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u109 Z2361 109),Z5819,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3052,(R (R Z7577 u64 64) u88 88),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3303,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1131,(R (R Z4768 u20 20) u79 79),Z1131,Z1131⟩,⟨(R u109 Z1931 109),(R Z5336 u20 20),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2661,Z6160,Z2661,Z2661⟩⟩,⟨⟨Z292,Z3575,Z292,Z292⟩,⟨(R (R Z1302 u81 81) u93 93),Z4879,(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,⟨Z2061,(R (R Z5489 u22 22) u112 112),Z2061,Z2061⟩,⟨Z2786,(R Z6446 u64 64),Z2786,Z2786⟩⟩,⟨⟨Z489,Z3773,Z489,Z489⟩,⟨Z1560,(R (R (R Z5197 u20 20) u79 79) u93 93),Z1560,Z1560⟩,⟨(R u107 Z2240 107),(R Z5693 u112 112),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2946,(R Z6747 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z883,(R Z4220 u79 79),Z883,Z883⟩,⟨Z1749,(R (R Z5264 u79 79) u93 93),Z1749,Z1749⟩,⟨(R u49 Z2497 49),(R Z5856 u112 112),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u45 Z3108 45),(R (R Z7765 u64 64) u92 92),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3328,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1154,(R Z4785 u20 20),Z1154,Z1154⟩,⟨Z1970,(R (R Z5385 u20 20) u112 112),Z1970,Z1970⟩,⟨Z2678,(R Z6304 u88 88),Z2678,Z2678⟩⟩,⟨⟨Z332,Z3613,Z332,Z332⟩,⟨(R Z1356 u92 92),(R Z4929 u79 79),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2088,(R Z5532 u93 93),Z2088,Z2088⟩,⟨Z2822,Z6524,Z2822,Z2822⟩⟩,⟨⟨(R u107 Z542 107),Z3835,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1582,(R (R Z5213 u22 22) u79 79),Z1582,Z1582⟩,⟨(R u107 Z2278 107),(R (R Z5738 u93 93) u112 112),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z2982,Z6870,Z2982,Z2982⟩⟩,⟨⟨Z936,(R Z4300 u20 20),Z936,Z936⟩,⟨(R u43 Z1789 43),(R (R Z5280 u79 79) u112 112),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2524 49),Z5976,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3184 u64 64),(R Z7839 u64 64),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3211,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1019,(R Z4496 u112 112),Z1019,Z1019⟩,⟨Z1858,(R Z5300 u79 79),Z1858,Z1858⟩,⟨Z2575,Z6050,Z2575,Z2575⟩⟩,⟨⟨Z190,Z3463,Z190,Z190⟩,⟨Z1190,(R Z4809 u22 22),Z1190,Z1190⟩,⟨Z2017,(R Z5427 u22 22),Z2017,Z2017⟩,⟨Z2737,Z6378,Z2737,Z2737⟩⟩,⟨⟨(R u16 Z367 16),Z3682,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R Z1410 u92 92),Z4969,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2200,(R (R Z5600 u26 26) u93 93),Z2200,Z2200⟩,⟨Z2856,Z6612,Z2856,Z2856⟩⟩,⟨⟨(R (R (R Z665 u78 78) u79 79) u93 93),Z3880,(R (R (R Z665 u78 78) u79 79) u93 93),(R (R (R Z665 u78 78) u79 79) u93 93)⟩,⟨(R (R Z1621 u79 79) u93 93),(R (R (R Z5236 u26 26) u79 79) u93 93),(R (R Z1621 u79 79) u93 93),(R (R Z1621 u79 79) u93 93)⟩,⟨Z2329,Z5789,Z2329,Z2329⟩,⟨(R u43 Z3011 43),(R Z7422 u64 64),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3258,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1072,(R Z4696 u112 112),Z1072,Z1072⟩,⟨Z1887,(R (R Z5321 u20 20) u22 22),Z1887,Z1887⟩,⟨(R u113 Z2617 113),Z6116,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3519,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1227 u20 20) u22 22),(R Z4849 u93 93),(R (R Z1227 u20 20) u22 22),(R (R Z1227 u20 20) u22 22)⟩,⟨Z2049,(R (R Z5454 u22 22) u93 93),Z2049,Z2049⟩,⟨Z2774,Z6422,Z2774,Z2774⟩⟩,⟨⟨Z429,Z3737,Z429,Z429⟩,⟨Z1481,(R Z5024 u112 112),Z1481,Z1481⟩,⟨(R u107 Z2227 107),(R (R Z5646 u26 26) u112 112),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z2888 u88 88),Z6676,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4196 u22 22) u79 79),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R (R Z1673 u88 88) u92 92),(R Z5252 u79 79),(R (R Z1673 u88 88) u92 92),(R (R Z1673 u88 88) u92 92)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5830 u112 112),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3075 u64 64),(R Z7680 u88 88),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨Z88,(R Z3313 u112 112),Z88,Z88⟩,⟨Z1141,(R Z4772 u79 79),Z1141,Z1141⟩,⟨Z1946,(R (R (R Z5347 u20 20) u26 26) u112 112),Z1946,Z1946⟩,⟨Z2665,Z6176,Z2665,Z2665⟩⟩,⟨⟨(R Z298 u78 78),Z3585,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1338,(R Z4894 u112 112),Z1338,Z1338⟩,⟨Z2065,(R (R Z5501 u22 22) u112 112),Z2065,Z2065⟩,⟨Z2796,(R Z6460 u88 88),Z2796,Z2796⟩⟩,⟨⟨Z501,Z3800,Z501,Z501⟩,⟨(R (R Z1569 u78 78) u93 93),(R (R Z5201 u20 20) u79 79),(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u43 Z2245 43),(R Z5708 u93 93),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2957,Z6800,Z2957,Z2957⟩⟩,⟨⟨Z920,(R (R Z4236 u79 79) u112 112),Z920,Z920⟩,⟨Z1768,(R Z5268 u79 79),Z1768,Z1768⟩,⟨(R u113 Z2507 113),(R Z5863 u112 112),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u109 Z3134 109),(R Z7786 u64 64),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3352,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1158,(R Z4791 u20 20),Z1158,Z1158⟩,⟨Z1982,(R (R Z5398 u20 20) u112 112),Z1982,Z1982⟩,⟨(R u49 Z2682 49),Z6320,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z347 u79 79),Z3639,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1362,(R Z4933 u79 79),Z1362,Z1362⟩,⟨(R Z2097 u112 112),(R Z5546 u112 112),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z2830,(R Z6540 u92 92),Z2830,Z2830⟩⟩,⟨⟨(R u107 Z558 107),Z3849,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1586,(R (R Z5219 u22 22) u79 79),Z1586,Z1586⟩,⟨(R u45 Z2309 45),(R (R Z5746 u93 93) u112 112),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2986,(R Z6900 u64 64),Z2986,Z2986⟩⟩,⟨⟨(R Z959 u20 20),(R Z4332 u22 22),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u43 Z1804 43),(R Z5284 u79 79),(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u49 Z2528 49),(R Z5992 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3189⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3234 u64 64),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z4572 u112 112),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1864,(R (R Z5304 u79 79) u112 112),Z1864,Z1864⟩,⟨(R u49 Z2587 49),(R Z6064 u92 92),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3488,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1194,(R Z4821 u112 112),Z1194,Z1194⟩,⟨Z2028,(R (R (R Z5432 u22 22) u26 26) u93 93),Z2028,Z2028⟩,⟨(R Z2756 u22 22),Z6392,(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨Z380,Z3708,Z380,Z380⟩,⟨Z1432,(R Z4982 u26 26),Z1432,Z1432⟩,⟨Z2204,(R (R Z5620 u26 26) u112 112),Z2204,Z2204⟩,⟨(R Z2865 u64 64),(R Z6628 u64 64),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u14 Z688 14),Z3884,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨Z1625,(R (R Z5240 u26 26) u79 79),Z1625,Z1625⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5798,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R u107 Z3031 107),(R Z7506 u88 88),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3263,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1091 u81 81),Z4720,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u45 Z1892 45),(R (R Z5325 u20 20) u22 22),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2640,(R Z6132 u92 92),Z2640,Z2640⟩⟩,⟨⟨(R u14 Z262 14),Z3545,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R Z1276 u26 26),(R Z4863 u112 112),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2053,(R (R Z5468 u22 22) u112 112),Z2053,Z2053⟩,⟨Z2778,Z6430,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z449 65),Z3759,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1492,(R Z5047 u112 112),Z1492,Z1492⟩,⟨(R u107 Z2232 107),(R (R Z5658 u93 93) u112 112),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z2892 u88 88),Z6692,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u16 (R u14 Z791 14) 16),(R (R Z4204 u26 26) u79 79),(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨(R (R (R Z1677 u80 80) u88 88) u92 92),(R Z5256 u79 79),(R (R (R Z1677 u80 80) u88 88) u92 92),(R (R (R Z1677 u80 80) u88 88) u92 92)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5843 u112 112),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3095,(R Z7726 u64 64),Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3317,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1145 u88 88),(R Z4776 u79 79),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1955,(R (R Z5352 u20 20) u93 93),Z1955,Z1955⟩,⟨Z2670,Z6192,Z2670,Z2670⟩⟩,⟨⟨Z308,Z3595,Z308,Z308⟩,⟨Z1342,(R (R Z4921 u20 20) u79 79),Z1342,Z1342⟩,⟨Z2069,(R (R Z5510 u26 26) u93 93),Z2069,Z2069⟩,⟨Z2809,(R Z6472 u88 88),Z2809,Z2809⟩⟩,⟨⟨(R Z508 u78 78),Z3817,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1574,(R (R Z5205 u20 20) u79 79),Z1574,Z1574⟩,⟨(R u43 Z2249 43),(R Z5715 u93 93),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z2968 u26 26),Z6833,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨Z924,(R Z4248 u79 79),Z924,Z924⟩,⟨Z1774,(R (R Z5272 u79 79) u112 112),Z1774,Z1774⟩,⟨(R u113 Z2512 113),(R Z5867 u112 112),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u109 Z3145 109),Z7798,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨Z172,Z3375,Z172,Z172⟩,⟨Z1162,(R Z4796 u20 20),Z1162,Z1162⟩,⟨Z1990,(R (R Z5403 u20 20) u112 112),Z1990,Z1990⟩,⟨(R u49 Z2700 49),Z6332,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R Z351 u79 79),Z3653,(R Z351 u79 79),(R Z351 u79 79)⟩,⟨Z1381,(R (R Z4939 u20 20) u26 26),Z1381,Z1381⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5559,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2835,Z6572,Z2835,Z2835⟩⟩,⟨⟨Z579,Z3860,Z579,Z579⟩,⟨Z1590,(R Z5223 u79 79),Z1590,Z1590⟩,⟨(R u109 Z2314 109),(R Z5756 u112 112),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2990,(R (R Z6981 u64 64) u88 88),Z2990,Z2990⟩⟩,⟨⟨Z968,(R (R Z4352 u22 22) u112 112),Z968,Z968⟩,⟨(R u107 Z1819 107),(R Z5288 u79 79),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2532 49),Z6006,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3197⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3203,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z982,(R Z4448 u26 26),Z982,Z982⟩,⟨Z1837,(R (R Z5293 u79 79) u112 112),Z1837,Z1837⟩,⟨(R u113 Z2553 113),Z6020,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z179,Z3412,Z179,Z179⟩,⟨Z1167,(R Z4801 u22 22),Z1167,Z1167⟩,⟨Z1995,(R (R Z5411 u20 20) u112 112),Z1995,Z1995⟩,⟨(R u113 Z2718 113),Z6350,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u16 Z358 16),Z3665,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1397,(R Z4949 u20 20),Z1397,Z1397⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5572 u112 112),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2840,Z6584,Z2840,Z2840⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z3873,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1597,(R Z5229 u79 79),Z1597,Z1597⟩,⟨(R u109 Z2322 109),(R Z5774 u112 112),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2995,(R Z7081 u64 64),Z2995,Z2995⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3239,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1056,Z4616,Z1056,Z1056⟩,⟨Z1876,(R Z5309 u79 79),Z1876,Z1876⟩,⟨(R u113 Z2603 113),Z6080,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3496,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1199 u88 88),(R Z4830 u26 26),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2038,(R (R (R Z5438 u22 22) u26 26) u112 112),Z2038,Z2038⟩,⟨Z2764,Z6406,Z2764,Z2764⟩⟩,⟨⟨(R Z401 u80 80),Z3716,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1468,(R Z4988 u26 26),Z1468,Z1468⟩,⟨(R u43 Z2213 43),(R (R Z5633 u26 26) u112 112),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2871,Z6648,Z2871,Z2871⟩⟩,⟨⟨(R u16 (R u14 Z779 14) 16),Z4012,(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,⟨(R u16 Z1633 16),(R (R Z5245 u26 26) u79 79),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z5809 u112 112),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R u107 Z3042 107),(R Z7560 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3297,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1128,Z4741,Z1128,Z1128⟩,⟨(R u109 Z1918 109),(R Z5332 u20 20),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2653 u20 20),Z6148,(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨Z285,Z3555,Z285,Z285⟩,⟨Z1290,(R Z4871 u112 112),Z1290,Z1290⟩,⟨Z2058,(R (R Z5483 u22 22) u112 112),Z2058,Z2058⟩,⟨Z2783,Z6440,Z2783,Z2783⟩⟩,⟨⟨(R u14 Z477 14),Z3765,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R (R Z1541 u22 22) u26 26),(R (R Z5194 u20 20) u79 79),(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R u107 Z2237 107),(R Z5682 u112 112),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u113 Z2934 113),Z6725,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4213 u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5261 u79 79) u93 93),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2492 49),(R Z5853 u112 112),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3103 u92 92),(R (R Z7747 u64 64) u92 92),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3324,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1151,(R Z4781 u79 79),Z1151,Z1151⟩,⟨Z1965,(R Z5373 u20 20),Z1965,Z1965⟩,⟨Z2675,Z6296,Z2675,Z2675⟩⟩,⟨⟨Z323,Z3604,Z323,Z323⟩,⟨Z1353,(R (R Z4926 u79 79) u93 93),Z1353,Z1353⟩,⟨Z2082,(R Z5519 u26 26),Z2082,Z2082⟩,⟨Z2818,(R (R Z6492 u64 64) u88 88),Z2818,Z2818⟩⟩,⟨⟨(R u43 Z522 43),Z3829,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1579,(R (R Z5210 u22 22) u79 79),Z1579,Z1579⟩,⟨(R u107 Z2272 107),(R (R Z5727 u93 93) u112 112),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2976,Z6867,Z2976,Z2976⟩⟩,⟨⟨(R Z932 u81 81),(R (R Z4293 u20 20) u112 112),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1781,(R Z5277 u79 79),Z1781,Z1781⟩,⟨(R u113 (R Z2521 u81 81) 113),Z5960,(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,⟨(R Z3180 u64 64),(R Z7829 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3208,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z986 u81 81),(R Z4468 u26 26),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1850,(R Z5297 u79 79),Z1850,Z1850⟩,⟨(R u113 Z2557 113),Z6036,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z186,Z3458,Z186,Z186⟩,⟨Z1187,(R Z4805 u22 22),Z1187,Z1187⟩,⟨Z2009,(R (R Z5420 u22 22) u93 93),Z2009,Z2009⟩,⟨Z2731,Z6368,Z2731,Z2731⟩⟩,⟨⟨(R u16 Z364 16),Z3675,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R Z1407 u92 92),(R (R Z4955 u22 22) u93 93),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2177,(R Z5580 u112 112),Z2177,Z2177⟩,⟨Z2850,(R Z6600 u64 64),Z2850,Z2850⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z3877,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1616,(R Z5233 u79 79),Z1616,Z1616⟩,⟨(R u109 Z2326 109),(R Z5782 u112 112),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z2999,(R Z7171 u64 64),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3250,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1064 u22 22),(R Z4656 u112 112),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1884,(R (R Z5313 u20 20) u22 22),Z1884,Z1884⟩,⟨(R u113 Z2613 113),Z6096,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3503,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1222 u20 20) u22 22),(R Z4844 u112 112),(R (R Z1222 u20 20) u22 22),(R (R Z1222 u20 20) u22 22)⟩,⟨Z2046,(R (R Z5449 u22 22) u112 112),Z2046,Z2046⟩,⟨Z2771,Z6416,Z2771,Z2771⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z3722,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1474,(R Z5002 u93 93),Z1474,Z1474⟩,⟨(R u43 Z2224 43),(R (R Z5643 u26 26) u112 112),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2880,Z6660,Z2880,Z2880⟩⟩,⟨⟨(R u16 Z784 16),(R Z4071 u26 26),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u16 Z1642 16),(R Z5249 u79 79),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u109 Z2363 109),(R Z5823 u112 112),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3067,(R Z7629 u64 64),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3305,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1138,(R (R Z4769 u22 22) u79 79),Z1138,Z1138⟩,⟨(R u109 Z1936 109),(R Z5339 u20 20),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2662,Z6164,Z2662,Z2662⟩⟩,⟨⟨(R Z294 u78 78),Z3581,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1304 u81 81),Z4885,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2062,(R (R Z5494 u22 22) u112 112),Z2062,Z2062⟩,⟨Z2787,(R Z6448 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z495,Z3793,Z495,Z495⟩,⟨Z1563,(R (R Z5198 u20 20) u79 79),Z1563,Z1563⟩,⟨(R u107 Z2241 107),(R Z5698 u112 112),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2947,Z6758,Z2947,Z2947⟩⟩,⟨⟨(R (R (R Z904 u20 20) u22 22) u26 26),(R Z4224 u79 79),(R (R (R Z904 u20 20) u22 22) u26 26),(R (R (R Z904 u20 20) u22 22) u26 26)⟩,⟨Z1754,(R (R Z5265 u79 79) u93 93),Z1754,Z1754⟩,⟨(R u49 Z2499 49),Z5857,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u45 Z3113 45),Z7774,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨Z139,Z3331,Z139,Z139⟩,⟨Z1155,(R Z4787 u20 20),Z1155,Z1155⟩,⟨Z1972,(R (R Z5392 u20 20) u112 112),Z1972,Z1972⟩,⟨Z2679,Z6308,Z2679,Z2679⟩⟩,⟨⟨Z333,Z3620,Z333,Z333⟩,⟨(R Z1359 u92 92),(R Z4930 u79 79),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2091,(R (R Z5537 u93 93) u112 112),Z2091,Z2091⟩,⟨Z2823,Z6528,Z2823,Z2823⟩⟩,⟨⟨(R u107 Z547 107),Z3837,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1583,(R (R Z5216 u22 22) u79 79),Z1583,Z1583⟩,⟨(R u45 Z2299 45),(R (R Z5743 u93 93) u112 112),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2983,Z6871,Z2983,Z2983⟩⟩,⟨⟨Z956,(R Z4308 u20 20),Z956,Z956⟩,⟨(R u43 Z1792 43),(R Z5281 u79 79),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2525 49),Z5978,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3185,Z7846,Z3185,Z3185⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3226,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1025,(R (R Z4536 u93 93) u112 112),Z1025,Z1025⟩,⟨Z1859,(R Z5301 u79 79),Z1859,Z1859⟩,⟨(R u49 Z2576 49),Z6052,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z191,Z3464,Z191,Z191⟩,⟨Z1191,(R Z4812 u22 22),Z1191,Z1191⟩,⟨Z2018,(R Z5428 u22 22),Z2018,Z2018⟩,⟨Z2745,Z6380,Z2745,Z2745⟩⟩,⟨⟨Z369,Z3684,Z369,Z369⟩,⟨(R Z1411 u92 92),(R Z4974 u112 112),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2201,(R (R (R Z5603 u26 26) u93 93) u112 112),Z2201,Z2201⟩,⟨Z2859,Z6613,Z2859,Z2859⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),Z3881,(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨(R (R Z1622 u79 79) u93 93),(R (R Z5237 u26 26) u79 79),(R (R Z1622 u79 79) u93 93),(R (R Z1622 u79 79) u93 93)⟩,⟨(R u45 Z2330 45),(R Z5791 u112 112),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u43 Z3016 43),(R (R Z7433 u64 64) u88 88),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3260,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1078,(R Z4700 u112 112),Z1078,Z1078⟩,⟨Z1888,(R (R (R Z5322 u20 20) u22 22) u112 112),Z1888,Z1888⟩,⟨Z2626,Z6118,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z239 65),Z3521,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1254,(R (R Z4854 u93 93) u112 112),Z1254,Z1254⟩,⟨Z2050,(R (R (R Z5459 u22 22) u93 93) u112 112),Z2050,Z2050⟩,⟨Z2775,Z6424,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z434 65),Z3739,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1489,(R Z5031 u112 112),Z1489,Z1489⟩,⟨(R u107 Z2228 107),(R Z5647 u26 26),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z2889 u88 88),Z6680,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u16 (R u14 Z788 14) 16),(R Z4200 u79 79),(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨(R (R Z1674 u80 80) u92 92),(R (R Z5253 u79 79) u112 112),(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5831 u112 112),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3077 u64 64),(R (R Z7684 u64 64) u88 88),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3314 u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1142 u88 88),(R (R Z4773 u79 79) u93 93),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1949,(R (R Z5348 u20 20) u26 26),Z1949,Z1949⟩,⟨Z2667,Z6182,Z2667,Z2667⟩⟩,⟨⟨(R Z299 u78 78),Z3587,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1339,(R Z4895 u112 112),Z1339,Z1339⟩,⟨Z2066,(R (R Z5502 u22 22) u112 112),Z2066,Z2066⟩,⟨Z2797,(R Z6464 u88 88),Z2797,Z2797⟩⟩,⟨⟨Z505,Z3810,Z505,Z505⟩,⟨(R (R Z1570 u78 78) u93 93),(R (R Z5202 u20 20) u79 79),(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R u43 Z2246 43),(R Z5711 u93 93),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2958,Z6812,Z2958,Z2958⟩⟩,⟨⟨Z921,(R Z4237 u79 79),Z921,Z921⟩,⟨Z1769,(R Z5269 u79 79),Z1769,Z1769⟩,⟨(R u113 Z2508 113),(R Z5864 u112 112),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u109 Z3137 109),Z7788,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3353,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1159,(R Z4792 u20 20),Z1159,Z1159⟩,⟨Z1983,(R Z5399 u20 20),Z1983,Z1983⟩,⟨(R u49 Z2687 49),Z6324,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z348 u79 79),Z3641,(R Z348 u79 79),(R Z348 u79 79)⟩,⟨Z1365,(R Z4934 u79 79),Z1365,Z1365⟩,⟨(R Z2099 u112 112),Z5550,(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨Z2831,(R Z6556 u92 92),Z2831,Z2831⟩⟩,⟨⟨(R Z559 u79 79),Z3854,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1587,(R (R Z5220 u22 22) u79 79),Z1587,Z1587⟩,⟨(R u45 Z2310 45),(R Z5747 u93 93),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2987,Z6912,Z2987,Z2987⟩⟩,⟨⟨(R Z960 u20 20),(R Z4340 u22 22),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1807,(R Z5285 u79 79),Z1807,Z1807⟩,⟨(R u49 Z2529 49),Z5996,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3191⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3235 u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1038 u88 88),Z4576,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1866,(R (R Z5305 u79 79) u112 112),Z1866,Z1866⟩,⟨(R u49 Z2588 49),Z6068,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3489,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1195 u88 88),Z4822,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2029,(R (R Z5433 u22 22) u26 26),Z2029,Z2029⟩,⟨(R Z2757 u22 22),Z6396,(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨Z383,Z3710,Z383,Z383⟩,⟨(R (R Z1434 u20 20) u26 26),(R Z4984 u26 26),(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨Z2205,(R Z5621 u26 26),Z2205,Z2205⟩,⟨(R Z2866 u64 64),Z6632,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u14 Z696 14),Z3885,(R u14 Z696 14),(R u14 Z696 14)⟩,⟨Z1626,(R (R Z5241 u26 26) u79 79),Z1626,Z1626⟩,⟨(R u45 Z2334 45),(R Z5802 u112 112),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u107 Z3033 107),Z7531,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3291,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1093 u81 81) u93 93),Z4732,(R (R Z1093 u81 81) u93 93),(R (R Z1093 u81 81) u93 93)⟩,⟨(R u45 Z1898 45),(R (R Z5327 u20 20) u26 26),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2645,Z6136,Z2645,Z2645⟩⟩,⟨⟨(R Z270 u22 22),Z3546,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1278 u26 26),Z4864,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2054,(R Z5469 u22 22),Z2054,Z2054⟩,⟨Z2779,Z6432,Z2779,Z2779⟩⟩,⟨⟨Z455,Z3760,Z455,Z455⟩,⟨Z1519,(R Z5048 u112 112),Z1519,Z1519⟩,⟨(R u107 Z2233 107),(R Z5661 u93 93),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2893,Z6696,Z2893,Z2893⟩⟩,⟨⟨(R u16 (R u14 Z792 14) 16),(R Z4207 u79 79),(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5257 u79 79),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z5844 u112 112),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3099,(R Z7729 u64 64),Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3318,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1147 u88 88),(R Z4777 u79 79),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1956,(R (R Z5358 u20 20) u112 112),Z1956,Z1956⟩,⟨Z2671,Z6208,Z2671,Z2671⟩⟩,⟨⟨Z309,Z3596,Z309,Z309⟩,⟨Z1343,(R (R Z4922 u22 22) u79 79),Z1343,Z1343⟩,⟨Z2076,(R Z5511 u26 26),Z2076,Z2076⟩,⟨Z2810,(R Z6476 u88 88),Z2810,Z2810⟩⟩,⟨⟨Z509,Z3818,Z509,Z509⟩,⟨Z1575,(R (R Z5206 u20 20) u79 79),Z1575,Z1575⟩,⟨(R u43 Z2250 43),(R Z5716 u93 93),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z2970 u26 26),(R Z6842 u92 92),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z926,(R Z4252 u79 79),Z926,Z926⟩,⟨Z1775,(R Z5273 u79 79),Z1775,Z1775⟩,⟨(R u113 Z2513 113),(R Z5868 u112 112),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3153 u93 93),(R Z7807 u64 64),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩⟩,⟨⟨⟨Z173,Z3378,Z173,Z173⟩,⟨Z1163,(R Z4797 u20 20),Z1163,Z1163⟩,⟨Z1991,(R Z5405 u20 20),Z1991,Z1991⟩,⟨(R u113 Z2708 113),Z6336,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z352 u79 79),Z3654,(R Z352 u79 79),(R Z352 u79 79)⟩,⟨Z1382,(R Z4942 u20 20),Z1382,Z1382⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5561 u112 112),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2836,Z6576,Z2836,Z2836⟩⟩,⟨⟨(R u16 Z582 16),Z3861,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1591,(R (R Z5224 u79 79) u93 93),Z1591,Z1591⟩,⟨(R u109 Z2315 109),Z5757,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2991,Z7004,Z2991,Z2991⟩⟩,⟨⟨Z970,(R Z4356 u22 22),Z970,Z970⟩,⟨(R u107 Z1827 107),(R Z5289 u79 79),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2549 113),Z6007,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3198⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3205,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z983 u81 81),(R (R Z4452 u26 26) u112 112),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1844,(R Z5294 u79 79),Z1844,Z1844⟩,⟨(R u113 Z2554 113),Z6024,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z181,Z3417,Z181,Z181⟩,⟨Z1168,(R (R Z4802 u22 22) u93 93),Z1168,Z1168⟩,⟨Z1996,(R Z5414 u20 20),Z1996,Z1996⟩,⟨(R u113 Z2719 113),Z6352,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z359,Z3671,Z359,Z359⟩,⟨Z1398,(R Z4950 u20 20),Z1398,Z1398⟩,⟨Z2155,(R Z5577 u112 112),Z2155,Z2155⟩,⟨Z2841,Z6588,Z2841,Z2841⟩⟩,⟨⟨(R Z615 u92 92),Z3874,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1603,(R (R Z5230 u79 79) u112 112),Z1603,Z1603⟩,⟨(R u109 Z2323 109),(R Z5779 u112 112),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2996,(R (R Z7117 u64 64) u88 88),Z2996,Z2996⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3241,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1057,Z4620,Z1057,Z1057⟩,⟨Z1877,(R Z5310 u79 79),Z1877,Z1877⟩,⟨(R u113 Z2604 113),Z6084,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3498,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1210,(R (R Z4833 u26 26) u112 112),Z1210,Z1210⟩,⟨Z2041,(R (R Z5439 u22 22) u26 26),Z2041,Z2041⟩,⟨Z2768,(R Z6410 u92 92),Z2768,Z2768⟩⟩,⟨⟨(R Z402 u88 88),Z3718,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1469,(R Z4997 u112 112),Z1469,Z1469⟩,⟨(R u43 Z2214 43),(R (R Z5638 u26 26) u112 112),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2874,(R Z6652 u64 64),Z2874,Z2874⟩⟩,⟨⟨(R u16 (R u14 Z780 14) 16),(R Z4032 u112 112),(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨Z1636,(R (R Z5246 u26 26) u79 79),Z1636,Z1636⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z5810 u112 112),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R u107 Z3044 107),(R Z7563 u64 64),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3299,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1129,(R Z4746 u112 112),Z1129,Z1129⟩,⟨(R u109 Z1924 109),(R Z5333 u20 20),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2654 u20 20),Z6152,(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨Z286,Z3557,Z286,Z286⟩,⟨Z1296,Z4872,Z1296,Z1296⟩,⟨Z2059,(R Z5484 u22 22),Z2059,Z2059⟩,⟨Z2784,Z6442,Z2784,Z2784⟩⟩,⟨⟨(R Z483 u26 26),Z3767,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1556,(R (R (R Z5195 u20 20) u26 26) u79 79),Z1556,Z1556⟩,⟨(R u107 Z2238 107),(R Z5688 u112 112),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u113 Z2937 113),(R Z6730 u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4215 u79 79),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1731,(R (R Z5262 u79 79) u93 93),Z1731,Z1731⟩,⟨(R u49 Z2495 49),(R Z5854 u112 112),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3104 u92 92),(R (R Z7753 u64 64) u92 92),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3325,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1152,(R Z4782 u79 79),Z1152,Z1152⟩,⟨Z1967,(R (R Z5377 u20 20) u112 112),Z1967,Z1967⟩,⟨Z2676,Z6298,Z2676,Z2676⟩⟩,⟨⟨Z329,Z3606,Z329,Z329⟩,⟨(R Z1354 u92 92),(R Z4927 u79 79),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2085,(R Z5521 u93 93),Z2085,Z2085⟩,⟨Z2820,Z6508,Z2820,Z2820⟩⟩,⟨⟨(R u43 Z531 43),Z3830,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1580,(R (R (R Z5211 u22 22) u79 79) u93 93),Z1580,Z1580⟩,⟨(R u107 Z2276 107),(R (R Z5733 u93 93) u112 112),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2978,(R Z6868 u64 64),Z2978,Z2978⟩⟩,⟨⟨(R Z933 u81 81),(R (R Z4295 u20 20) u112 112),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1782,(R Z5278 u79 79),Z1782,Z1782⟩,⟨Z2522,Z5964,Z2522,Z2522⟩,⟨(R Z3181 u64 64),Z7834,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3209,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z988 u81 81),Z4480,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1853,(R (R Z5298 u79 79) u112 112),Z1853,Z1853⟩,⟨(R u113 Z2558 113),Z6044,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z187,Z3460,Z187,Z187⟩,⟨Z1188,(R Z4806 u22 22),Z1188,Z1188⟩,⟨Z2012,(R Z5421 u22 22),Z2012,Z2012⟩,⟨Z2734,Z6372,Z2734,Z2734⟩⟩,⟨⟨Z365,Z3677,Z365,Z365⟩,⟨(R Z1408 u92 92),(R (R Z4961 u22 22) u112 112),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2178,(R (R Z5593 u26 26) u112 112),Z2178,Z2178⟩,⟨Z2852,Z6604,Z2852,Z2852⟩⟩,⟨⟨(R u45 (R u14 Z628 14) 45),Z3878,(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨(R (R Z1619 u79 79) u93 93),(R Z5234 u79 79),(R (R Z1619 u79 79) u93 93),(R (R Z1619 u79 79) u93 93)⟩,⟨(R u109 Z2327 109),Z5783,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u43 Z3005 43),Z7260,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3252,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1065 u22 22),(R Z4676 u112 112),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1885,(R (R Z5317 u20 20) u22 22),Z1885,Z1885⟩,⟨(R u113 Z2614 113),(R Z6100 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3505,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1223 u20 20) u22 22),Z4846,(R (R Z1223 u20 20) u22 22),(R (R Z1223 u20 20) u22 22)⟩,⟨Z2047,(R Z5450 u22 22),Z2047,Z2047⟩,⟨Z2772,Z6418,Z2772,Z2772⟩⟩,⟨⟨Z406,Z3733,Z406,Z406⟩,⟨Z1475,(R (R Z5007 u93 93) u112 112),Z1475,Z1475⟩,⟨(R u43 Z2225 43),(R (R Z5644 u26 26) u112 112),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2883,Z6664,Z2883,Z2883⟩⟩,⟨⟨(R u16 Z785 16),(R Z4104 u112 112),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1655,(R Z5250 u79 79),Z1655,Z1655⟩,⟨(R (R Z2381 u78 78) u112 112),(R Z5828 u112 112),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨Z3072,(R (R Z7659 u64 64) u88 88),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3308,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1139,(R Z4770 u79 79),Z1139,Z1139⟩,⟨Z1939,(R (R Z5342 u20 20) u26 26),Z1939,Z1939⟩,⟨Z2663,(R Z6165 u64 64),Z2663,Z2663⟩⟩,⟨⟨(R Z295 u78 78),Z3582,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R Z1305 u81 81) u93 93),Z4888,(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,⟨Z2063,(R (R Z5499 u22 22) u112 112),Z2063,Z2063⟩,⟨Z2790,(R Z6452 u88 88),Z2790,Z2790⟩⟩,⟨⟨Z499,Z3795,Z499,Z499⟩,⟨(R (R Z1566 u78 78) u93 93),(R (R Z5199 u20 20) u79 79),(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨(R u43 Z2243 43),(R Z5699 u112 112),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2949,Z6787,Z2949,Z2949⟩⟩,⟨⟨(R (R (R Z905 u20 20) u22 22) u26 26),(R Z4228 u79 79),(R (R (R Z905 u20 20) u22 22) u26 26),(R (R (R Z905 u20 20) u22 22) u26 26)⟩,⟨Z1755,(R (R Z5266 u79 79) u93 93),Z1755,Z1755⟩,⟨(R u49 Z2505 49),Z5860,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u45 Z3115 45),Z7776,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨Z141,Z3337,Z141,Z141⟩,⟨Z1156,(R Z4789 u20 20),Z1156,Z1156⟩,⟨Z1979,(R Z5394 u20 20),Z1979,Z1979⟩,⟨Z2680,(R Z6312 u92 92),Z2680,Z2680⟩⟩,⟨⟨Z336,Z3632,Z336,Z336⟩,⟨Z1360,(R Z4931 u79 79),Z1360,Z1360⟩,⟨Z2094,(R Z5541 u93 93),Z2094,Z2094⟩,⟨Z2827,(R Z6536 u92 92),Z2827,Z2827⟩⟩,⟨⟨(R u107 Z548 107),Z3842,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1584,(R (R (R Z5217 u22 22) u79 79) u112 112),Z1584,Z1584⟩,⟨(R u45 Z2300 45),(R (R Z5744 u93 93) u112 112),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2984,Z6872,Z2984,Z2984⟩⟩,⟨⟨(R Z957 u20 20),(R Z4312 u20 20),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u43 Z1801 43),(R Z5282 u79 79),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2526 49),Z5980,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3186⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3229,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1031,(R Z4569 u112 112),Z1031,Z1031⟩,⟨Z1862,(R Z5302 u79 79),Z1862,Z1862⟩,⟨(R u49 Z2578 49),(R Z6056 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z194,Z3465,Z194,Z194⟩,⟨Z1192,(R Z4813 u26 26),Z1192,Z1192⟩,⟨Z2020,(R Z5430 u22 22),Z2020,Z2020⟩,⟨Z2746,Z6384,Z2746,Z2746⟩⟩,⟨⟨(R u16 Z370 16),Z3686,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1420,Z4975,Z1420,Z1420⟩,⟨Z2202,(R Z5608 u26 26),Z2202,Z2202⟩,⟨(R Z2861 u64 64),Z6616,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z683 14) 16),Z3882,(R u16 (R u14 Z683 14) 16),(R u16 (R u14 Z683 14) 16)⟩,⟨(R Z1623 u79 79),(R (R Z5238 u26 26) u79 79),(R Z1623 u79 79),(R Z1623 u79 79)⟩,⟨(R u45 Z2331 45),Z5792,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u43 Z3018 43),(R Z7473 u64 64),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3261,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1089 u81 81) u93 93),(R Z4704 u112 112),(R (R Z1089 u81 81) u93 93),(R (R Z1089 u81 81) u93 93)⟩,⟨Z1889,(R (R Z5323 u20 20) u22 22),Z1889,Z1889⟩,⟨Z2628,Z6120,Z2628,Z2628⟩⟩,⟨⟨Z244,Z3522,Z244,Z244⟩,⟨Z1266,(R Z4858 u93 93),Z1266,Z1266⟩,⟨Z2051,(R (R Z5460 u22 22) u93 93),Z2051,Z2051⟩,⟨Z2776,Z6426,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z437 65),Z3756,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1490,(R Z5042 u112 112),Z1490,Z1490⟩,⟨(R u107 Z2229 107),(R Z5648 u26 26),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z2890 u88 88),Z6684,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u16 (R u14 Z789 14) 16),(R (R Z4201 u26 26) u79 79),(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨(R (R Z1675 u80 80) u88 88),(R Z5254 u79 79),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5832,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3083,(R (R Z7686 u64 64) u88 88),Z3083,Z3083⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3315 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1143 u88 88),(R Z4774 u79 79),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1950,(R (R Z5349 u20 20) u26 26),Z1950,Z1950⟩,⟨Z2668,Z6184,Z2668,Z2668⟩⟩,⟨⟨Z300,Z3589,Z300,Z300⟩,⟨Z1340,(R Z4896 u112 112),Z1340,Z1340⟩,⟨Z2067,(R Z5503 u22 22),Z2067,Z2067⟩,⟨Z2804,(R Z6466 u88 88),Z2804,Z2804⟩⟩,⟨⟨(R Z506 u78 78),Z3811,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1572,(R (R (R Z5203 u20 20) u79 79) u112 112),Z1572,Z1572⟩,⟨(R u43 Z2247 43),(R (R Z5712 u93 93) u112 112),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2960,(R Z6823 u88 88),Z2960,Z2960⟩⟩,⟨⟨Z922,(R Z4240 u79 79),Z922,Z922⟩,⟨Z1771,(R Z5270 u79 79),Z1771,Z1771⟩,⟨(R u113 Z2509 113),(R Z5865 u112 112),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u109 Z3139 109),(R Z7793 u64 64),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3357,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1160,(R (R Z4794 u20 20) u112 112),Z1160,Z1160⟩,⟨Z1985,(R Z5401 u20 20),Z1985,Z1985⟩,⟨(R u49 Z2688 49),Z6326,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z349,Z3651,Z349,Z349⟩,⟨Z1366,(R Z4935 u79 79),Z1366,Z1366⟩,⟨(R Z2100 u112 112),Z5552,(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨Z2833,(R Z6560 u92 92),Z2833,Z2833⟩⟩,⟨⟨Z565,Z3858,Z565,Z565⟩,⟨Z1588,(R (R Z5221 u22 22) u79 79),Z1588,Z1588⟩,⟨(R u45 Z2312 45),(R Z5751 u93 93),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2988,(R Z6916 u64 64),Z2988,Z2988⟩⟩,⟨⟨Z962,(R Z4348 u22 22),Z962,Z962⟩,⟨(R u107 Z1815 107),(R Z5286 u79 79),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2530 49),Z6000,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3193⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3236 u64 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1040 u88 88) u92 92),Z4580,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1867,(R (R Z5306 u79 79) u112 112),Z1867,Z1867⟩,⟨(R u49 Z2590 49),Z6070,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3491,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1196 u88 88),Z4825,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2032,(R (R Z5434 u22 22) u26 26),Z2032,Z2032⟩,⟨(R Z2759 u22 22),(R Z6400 u64 64),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨Z386,Z3712,Z386,Z386⟩,⟨(R (R Z1435 u20 20) u26 26),(R Z4985 u26 26),(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨Z2206,(R Z5623 u26 26),Z2206,Z2206⟩,⟨Z2867,Z6636,Z2867,Z2867⟩⟩,⟨⟨(R u16 Z732 16),Z3886,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1627,(R (R (R Z5242 u26 26) u79 79) u112 112),Z1627,Z1627⟩,⟨(R u45 Z2335 45),Z5804,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u107 Z3035 107),Z7534,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3292,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1094 u81 81) u93 93),(R Z4734 u79 79),(R (R Z1094 u81 81) u93 93),(R (R Z1094 u81 81) u93 93)⟩,⟨(R u45 Z1899 45),(R (R Z5329 u20 20) u93 93),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R Z2650 u20 20),Z6140,(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨Z276,Z3547,Z276,Z276⟩,⟨(R Z1279 u26 26),Z4867,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2055,(R Z5473 u22 22),Z2055,Z2055⟩,⟨Z2780,Z6434,Z2780,Z2780⟩⟩,⟨⟨Z459,Z3761,Z459,Z459⟩,⟨(R u14 Z1522 14),(R Z5049 u112 112),(R u14 Z1522 14),(R u14 Z1522 14)⟩,⟨(R u107 Z2234 107),(R Z5667 u112 112),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u49 Z2902 49),(R Z6700 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u16 (R u14 Z793 14) 16),(R Z4208 u79 79),(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5258 u79 79) u93 93),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R Z2456 u64 64),(R Z5845 u112 112),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3100 u92 92),(R Z7733 u92 92),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3320,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1148,(R Z4778 u79 79),Z1148,Z1148⟩,⟨Z1959,(R Z5361 u20 20),Z1959,Z1959⟩,⟨Z2672,Z6216,Z2672,Z2672⟩⟩,⟨⟨Z310,Z3598,Z310,Z310⟩,⟨Z1350,(R Z4923 u79 79),Z1350,Z1350⟩,⟨Z2078,(R Z5513 u26 26),Z2078,Z2078⟩,⟨Z2811,(R Z6480 u88 88),Z2811,Z2811⟩⟩,⟨⟨(R Z510 u78 78),Z3821,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1576,(R (R Z5207 u20 20) u79 79),Z1576,Z1576⟩,⟨(R u43 Z2252 43),(R Z5718 u93 93),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R Z2971 u26 26),Z6850,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z927,(R Z4260 u20 20),Z927,Z927⟩,⟨Z1778,(R Z5274 u79 79),Z1778,Z1778⟩,⟨(R u113 Z2515 113),Z5894,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3158,Z7810,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z175,Z3382,Z175,Z175⟩,⟨Z1164,(R Z4798 u20 20),Z1164,Z1164⟩,⟨Z1992,(R (R Z5408 u20 20) u112 112),Z1992,Z1992⟩,⟨(R u113 Z2712 113),Z6340,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z353,Z3656,Z353,Z353⟩,⟨Z1383,(R Z4944 u20 20),Z1383,Z1383⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5567 u112 112),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2837,Z6577,Z2837,Z2837⟩⟩,⟨⟨Z593,Z3863,Z593,Z593⟩,⟨Z1592,(R Z5225 u79 79),Z1592,Z1592⟩,⟨(R u109 Z2316 109),(R Z5763 u112 112),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2992,(R Z7021 u64 64),Z2992,Z2992⟩⟩,⟨⟨Z971,(R Z4364 u22 22),Z971,Z971⟩,⟨(R u107 Z1828 107),(R Z5290 u79 79),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2550 113),Z6008,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3199⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3206,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z984 u81 81),(R Z4460 u26 26),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1847,(R Z5295 u79 79),Z1847,Z1847⟩,⟨(R u113 Z2555 113),(R Z6028 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z184,Z3452,Z184,Z184⟩,⟨Z1185,(R Z4803 u22 22),Z1185,Z1185⟩,⟨Z2006,(R Z5417 u20 20),Z2006,Z2006⟩,⟨(R u113 Z2720 113),(R Z6356 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u16 Z361 16),Z3672,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1399,(R (R Z4953 u22 22) u26 26),Z1399,Z1399⟩,⟨Z2175,(R Z5578 u112 112),Z2175,Z2175⟩,⟨Z2844,Z6592,Z2844,Z2844⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z3875,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1605,(R Z5231 u79 79),Z1605,Z1605⟩,⟨(R u109 Z2324 109),(R Z5780 u112 112),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2997,(R Z7144 u64 64),Z2997,Z2997⟩⟩⟩,⟨⟨⟨Z35,Z3244,Z35,Z35⟩,⟨Z1062,(R Z4632 u112 112),Z1062,Z1062⟩,⟨Z1879,(R Z5311 u79 79),Z1879,Z1879⟩,⟨(R u113 Z2605 113),Z6088,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3500,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1211,(R Z4834 u26 26),Z1211,Z1211⟩,⟨Z2043,(R (R Z5440 u22 22) u26 26),Z2043,Z2043⟩,⟨Z2769,(R Z6412 u92 92),Z2769,Z2769⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z3719,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1470,Z4999,Z1470,Z1470⟩,⟨(R u43 Z2216 43),(R Z5639 u26 26),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2877,Z6656,Z2877,Z2877⟩⟩,⟨⟨(R u16 (R u14 Z781 14) 16),Z4044,(R u16 (R u14 Z781 14) 16),(R u16 (R u14 Z781 14) 16)⟩,⟨(R u16 Z1637 16),(R (R Z5247 u79 79) u93 93),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u109 Z2360 109),(R Z5818 u112 112),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u107 Z3045 107),(R Z7572 u88 88),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3301,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1130,Z4747,Z1130,Z1130⟩,⟨(R u109 Z1925 109),(R (R Z5335 u20 20) u112 112),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2659,Z6156,Z2659,Z2659⟩⟩,⟨⟨Z289,Z3574,Z289,Z289⟩,⟨(R (R Z1301 u81 81) u93 93),Z4876,(R (R Z1301 u81 81) u93 93),(R (R Z1301 u81 81) u93 93)⟩,⟨Z2060,(R Z5485 u22 22),Z2060,Z2060⟩,⟨Z2785,Z6444,Z2785,Z2785⟩⟩,⟨⟨Z488,Z3769,Z488,Z488⟩,⟨Z1558,(R (R Z5196 u20 20) u79 79),Z1558,Z1558⟩,⟨(R u107 Z2239 107),Z5692,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2942,Z6742,Z2942,Z2942⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4216 u79 79),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1742,(R (R (R Z5263 u79 79) u93 93) u112 112),Z1742,Z1742⟩,⟨(R u49 Z2496 49),(R Z5855 u112 112),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3105,(R (R Z7762 u64 64) u92 92),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3327,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1153,(R Z4783 u79 79),Z1153,Z1153⟩,⟨Z1969,(R Z5380 u20 20),Z1969,Z1969⟩,⟨Z2677,Z6300,Z2677,Z2677⟩⟩,⟨⟨Z330,Z3608,Z330,Z330⟩,⟨(R Z1355 u92 92),(R Z4928 u79 79),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2087,(R Z5527 u112 112),Z2087,Z2087⟩,⟨Z2821,Z6520,Z2821,Z2821⟩⟩,⟨⟨(R u43 Z532 43),Z3831,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1581,(R (R Z5212 u22 22) u79 79),Z1581,Z1581⟩,⟨(R u107 Z2277 107),(R Z5734 u93 93),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z2979,Z6869,Z2979,Z2979⟩⟩,⟨⟨(R Z934 u81 81),(R (R Z4296 u20 20) u112 112),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1784,(R Z5279 u79 79),Z1784,Z1784⟩,⟨(R u49 Z2523 49),Z5972,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3182 u64 64),(R Z7836 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3210,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1018,Z4484,Z1018,Z1018⟩,⟨Z1856,(R Z5299 u79 79),Z1856,Z1856⟩,⟨Z2574,Z6048,Z2574,Z2574⟩⟩,⟨⟨Z189,Z3462,Z189,Z189⟩,⟨Z1189,(R (R Z4808 u22 22) u112 112),Z1189,Z1189⟩,⟨Z2015,(R (R Z5426 u22 22) u112 112),Z2015,Z2015⟩,⟨Z2736,Z6376,Z2736,Z2736⟩⟩,⟨⟨Z366,Z3680,Z366,Z366⟩,⟨(R Z1409 u92 92),(R Z4963 u22 22),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2197,(R Z5597 u26 26),Z2197,Z2197⟩,⟨Z2853,Z6608,Z2853,Z2853⟩⟩,⟨⟨(R u45 Z634 45),Z3879,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1620 u93 93),(R (R Z5235 u26 26) u79 79),(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨(R u109 Z2328 109),Z5786,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u43 Z3009 43),(R Z7286 u64 64),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3255,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1071,Z4692,Z1071,Z1071⟩,⟨Z1886,(R (R Z5319 u20 20) u22 22),Z1886,Z1886⟩,⟨(R u113 Z2616 113),Z6112,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3517,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1224 u20 20) u22 22),Z4848,(R (R Z1224 u20 20) u22 22),(R (R Z1224 u20 20) u22 22)⟩,⟨Z2048,(R Z5451 u22 22),Z2048,Z2048⟩,⟨Z2773,Z6420,Z2773,Z2773⟩⟩,⟨⟨(R u1 Z414 1),Z3735,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1477,(R Z5016 u112 112),Z1477,Z1477⟩,⟨(R u107 Z2226 107),(R (R Z5645 u26 26) u112 112),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2887,(R Z6672 u64 64),Z2887,Z2887⟩⟩,⟨⟨(R u16 Z786 16),(R (R Z4192 u20 20) u79 79),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R (R (R Z1672 u80 80) u88 88) u92 92),(R Z5251 u79 79),(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R (R Z1672 u80 80) u88 88) u92 92)⟩,⟨Z2382,(R Z5829 u112 112),Z2382,Z2382⟩,⟨(R Z3073 u64 64),(R Z7675 u88 88),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨Z87,(R Z3311 u112 112),Z87,Z87⟩,⟨Z1140,(R (R Z4771 u26 26) u79 79),Z1140,Z1140⟩,⟨Z1943,(R (R Z5343 u20 20) u26 26),Z1943,Z1943⟩,⟨Z2664,(R Z6168 u64 64),Z2664,Z2664⟩⟩,⟨⟨(R Z297 u78 78),Z3583,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R (R Z1306 u81 81) u93 93),(R Z4889 u112 112),(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨Z2064,(R (R Z5500 u22 22) u112 112),Z2064,Z2064⟩,⟨Z2795,(R (R Z6456 u88 88) u92 92),Z2795,Z2795⟩⟩,⟨⟨Z500,Z3797,Z500,Z500⟩,⟨(R Z1567 u93 93),(R (R Z5200 u20 20) u79 79),(R Z1567 u93 93),(R Z1567 u93 93)⟩,⟨(R u43 Z2244 43),(R Z5701 u112 112),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2952,(R Z6792 u64 64),Z2952,Z2952⟩⟩,⟨⟨(R (R Z906 u20 20) u22 22),(R Z4232 u79 79),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z1756,(R (R Z5267 u79 79) u93 93),Z1756,Z1756⟩,⟨(R u113 Z2506 113),Z5862,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u45 Z3121 45),Z7784,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3351,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1157,(R Z4790 u20 20),Z1157,Z1157⟩,⟨Z1981,(R Z5396 u20 20),Z1981,Z1981⟩,⟨Z2681,Z6316,Z2681,Z2681⟩⟩,⟨⟨Z342,Z3637,Z342,Z342⟩,⟨Z1361,(R (R Z4932 u79 79) u112 112),Z1361,Z1361⟩,⟨(R Z2096 u112 112),Z5542,(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2828,(R Z6538 u92 92),Z2828,Z2828⟩⟩,⟨⟨(R u107 Z554 107),Z3847,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1585,(R (R Z5218 u22 22) u79 79),Z1585,Z1585⟩,⟨(R u45 Z2307 45),(R (R Z5745 u93 93) u112 112),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z2985,(R Z6873 u64 64),Z2985,Z2985⟩⟩,⟨⟨(R Z958 u20 20),(R (R Z4319 u22 22) u26 26),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u43 Z1802 43),(R Z5283 u79 79),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2527 49),(R Z5984 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3188⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3232 u64 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z4571 u112 112),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1863,(R (R Z5303 u79 79) u112 112),Z1863,Z1863⟩,⟨(R u49 Z2579 49),Z6060,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3467,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1193,Z4819,Z1193,Z1193⟩,⟨Z2021,(R (R Z5431 u22 22) u26 26),Z2021,Z2021⟩,⟨Z2748,Z6388,Z2748,Z2748⟩⟩,⟨⟨Z372,Z3707,Z372,Z372⟩,⟨Z1423,(R Z4979 u26 26),Z1423,Z1423⟩,⟨Z2203,(R (R Z5612 u26 26) u112 112),Z2203,Z2203⟩,⟨(R Z2864 u64 64),Z6620,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z685 14) 16),Z3883,(R u16 (R u14 Z685 14) 16),(R u16 (R u14 Z685 14) 16)⟩,⟨(R (R Z1624 u79 79) u93 93),(R (R Z5239 u26 26) u79 79),(R (R Z1624 u79 79) u93 93),(R (R Z1624 u79 79) u93 93)⟩,⟨(R u45 Z2332 45),(R Z5797 u112 112),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u107 Z3028 107),(R Z7485 u64 64),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3262,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1090 u81 81) u93 93),(R Z4708 u112 112),(R (R Z1090 u81 81) u93 93),(R (R Z1090 u81 81) u93 93)⟩,⟨Z1890,(R (R Z5324 u20 20) u22 22),Z1890,Z1890⟩,⟨Z2633,(R Z6124 u88 88),Z2633,Z2633⟩⟩,⟨⟨Z247,Z3524,Z247,Z247⟩,⟨Z1267,Z4859,Z1267,Z1267⟩,⟨Z2052,(R (R Z5461 u22 22) u93 93),Z2052,Z2052⟩,⟨Z2777,Z6428,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z440 65),Z3758,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1491,Z5044,Z1491,Z1491⟩,⟨(R u107 Z2230 107),(R Z5653 u93 93),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z2891 u88 88),(R Z6688 u64 64),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u16 (R u14 Z790 14) 16),(R (R Z4203 u26 26) u79 79),(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨(R (R (R Z1676 u80 80) u88 88) u92 92),(R Z5255 u79 79),(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (R Z1676 u80 80) u88 88) u92 92)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5838 u112 112),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3089,Z7700,Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3316 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1144 u88 88),(R Z4775 u79 79),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1953,(R (R Z5350 u20 20) u26 26),Z1953,Z1953⟩,⟨Z2669,(R Z6188 u88 88),Z2669,Z2669⟩⟩,⟨⟨Z307,Z3591,Z307,Z307⟩,⟨Z1341,(R Z4897 u112 112),Z1341,Z1341⟩,⟨Z2068,(R Z5504 u22 22),Z2068,Z2068⟩,⟨Z2807,(R Z6468 u88 88),Z2807,Z2807⟩⟩,⟨⟨(R Z507 u78 78),Z3813,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1573,(R (R Z5204 u20 20) u79 79),Z1573,Z1573⟩,⟨(R u43 Z2248 43),(R Z5714 u93 93),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2963,(R (R Z6828 u64 64) u88 88),Z2963,Z2963⟩⟩,⟨⟨Z923,(R Z4244 u79 79),Z923,Z923⟩,⟨Z1772,(R Z5271 u79 79),Z1772,Z1772⟩,⟨(R u113 Z2511 113),(R Z5866 u112 112),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u109 Z3143 109),(R Z7795 u64 64),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3372,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1161,(R Z4795 u20 20),Z1161,Z1161⟩,⟨Z1988,(R Z5402 u20 20),Z1988,Z1988⟩,⟨(R u49 Z2694 49),Z6328,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z350 u79 79),Z3652,(R Z350 u79 79),(R Z350 u79 79)⟩,⟨Z1371,(R Z4936 u79 79),Z1371,Z1371⟩,⟨(R Z2101 u112 112),(R Z5554 u112 112),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨Z2834,(R (R Z6568 u64 64) u92 92),Z2834,Z2834⟩⟩,⟨⟨(R u16 Z577 16),Z3859,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1589,(R (R Z5222 u26 26) u79 79),Z1589,Z1589⟩,⟨(R u109 Z2313 109),Z5754,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2989,Z6951,Z2989,Z2989⟩⟩,⟨⟨Z967,(R (R Z4349 u22 22) u112 112),Z967,Z967⟩,⟨(R u107 Z1818 107),(R (R Z5287 u79 79) u112 112),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2531 49),Z6005,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3195⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3237,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1041 u88 88) u92 92),Z4600,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1873,(R Z5307 u79 79),Z1873,Z1873⟩,⟨(R u49 Z2591 49),Z6072,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3493,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1197 u88 88),(R Z4826 u26 26),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2034,(R (R Z5435 u22 22) u26 26),Z2034,Z2034⟩,⟨(R Z2760 u22 22),(R Z6402 u88 88),(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨Z392,Z3713,Z392,Z392⟩,⟨(R (R Z1439 u20 20) u26 26),(R (R Z4986 u26 26) u112 112),(R (R Z1439 u20 20) u26 26),(R (R Z1439 u20 20) u26 26)⟩,⟨(R u43 Z2210 43),(R (R Z5627 u26 26) u112 112),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2868,Z6640,Z2868,Z2868⟩⟩,⟨⟨Z750,(R Z3984 u79 79),Z750,Z750⟩,⟨Z1630,(R (R Z5243 u26 26) u79 79),Z1630,Z1630⟩,⟨(R u45 (R u14 Z2336 14) 45),Z5806,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R u107 Z3037 107),(R Z7538 u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3294,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1126,(R Z4735 u20 20),Z1126,Z1126⟩,⟨(R u45 Z1904 45),(R Z5330 u20 20),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R Z2651 u20 20),Z6144,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z277,Z3548,Z277,Z277⟩,⟨Z1283,Z4868,Z1283,Z1283⟩,⟨Z2056,(R Z5474 u22 22),Z2056,Z2056⟩,⟨Z2781,Z6436,Z2781,Z2781⟩⟩,⟨⟨(R u14 Z466 14),Z3762,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u14 Z1529 14),(R Z5050 u112 112),(R u14 Z1529 14),(R u14 Z1529 14)⟩,⟨(R u107 Z2235 107),Z5669,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2916,Z6704,Z2916,Z2916⟩⟩,⟨⟨(R u16 Z797 16),(R (R Z4211 u79 79) u93 93),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5259 u79 79) u93 93),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2490 49),(R Z5846 u112 112),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3101 u92 92),(R Z7736 u92 92),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3321,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1149,(R (R Z4779 u79 79) u112 112),Z1149,Z1149⟩,⟨Z1962,(R (R (R Z5368 u20 20) u93 93) u112 112),Z1962,Z1962⟩,⟨Z2673,Z6220,Z2673,Z2673⟩⟩,⟨⟨Z320,Z3599,Z320,Z320⟩,⟨Z1351,(R (R Z4924 u26 26) u79 79),Z1351,Z1351⟩,⟨Z2079,(R (R Z5516 u26 26) u112 112),Z2079,Z2079⟩,⟨Z2815,(R Z6484 u88 88),Z2815,Z2815⟩⟩,⟨⟨(R Z511 u78 78),Z3823,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1577,(R (R Z5208 u22 22) u79 79),Z1577,Z1577⟩,⟨(R u107 Z2270 107),(R (R Z5720 u93 93) u112 112),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2973,Z6857,Z2973,Z2973⟩⟩,⟨⟨(R Z930 u81 81),(R Z4280 u20 20),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1779,(R Z5275 u79 79),Z1779,Z1779⟩,⟨(R u113 Z2516 113),(R Z5906 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3176,(R Z7822 u64 64),Z3176,Z3176⟩⟩⟩,⟨⟨⟨Z176,Z3388,Z176,Z176⟩,⟨Z1165,(R Z4799 u22 22),Z1165,Z1165⟩,⟨Z1993,(R (R Z5409 u20 20) u112 112),Z1993,Z1993⟩,⟨(R u113 Z2713 113),Z6344,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z354,Z3658,Z354,Z354⟩,⟨Z1385,(R Z4946 u20 20),Z1385,Z1385⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5568,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2838,Z6578,Z2838,Z2838⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z3866,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1593,(R Z5226 u79 79),Z1593,Z1593⟩,⟨(R u109 Z2317 109),(R Z5769 u112 112),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2993,Z7024,Z2993,Z2993⟩⟩,⟨⟨Z979,(R Z4404 u112 112),Z979,Z979⟩,⟨(R u107 Z1830 107),(R Z5291 u79 79),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2551 113),Z6012,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3200⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33181 ok33181)
