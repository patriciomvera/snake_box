import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s34528 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 218465) (lf 6486178557617188) (lf 3589)) (node (lf 31317118601) (lf 7259544870211600) (lf 31317118601) (lf 31317118601)) (node (lf 5912387943877872708) (lf 24441808942) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 29152811) (lf 16797532219452) (lf 29152811) (lf 29152811))) (node (node (lf 27015844487) (lf 21915301904) (lf 8598065800838182) (lf 27015844487)) (node (lf 63265425) (lf 7262018771392528) (lf 63265425) (lf 63265425)) (node (lf 8389164252632262) (lf 14595394670644) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 34557254353) (lf 7330599735944200) (lf 34557254353) (lf 34557254353))) (node (node (lf 38084233) (lf 24470383662) (lf 8599304362041394) (lf 38084233)) (node (lf 6697699689188502) (lf 14589757518878) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 108231) (lf 7261750335934528) (lf 108231) (lf 108231)) (node (lf 130687) (lf 15965762901004) (lf 130687) (lf 130687))) (node (node (lf 25677344399) (lf 13769707917376) (lf 17623912863812) (lf 25677344399)) (node (lf 17062194719) (lf 13216720650280) (lf 17062194719) (lf 17062194719)) (node (lf 120483) (lf 15352399437844) (lf 120483) (lf 120483)) (node (lf 208167) (lf 17617456232462) (lf 208167) (lf 208167)))) (node (node (node (lf 83595) (lf 209261) (lf 6697971986495524) (lf 83595)) (node (lf 5372024291182269986) (lf 8948669620967440) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 15970888682632) (lf 28476208174) (lf 15970888682632) (lf 15970888682632)) (node (lf 16805829165) (lf 34423815796) (lf 16805829165) (lf 16805829165))) (node (node (lf 19668491) (lf 13426109218846) (lf 6908804147998762) (lf 19668491)) (node (lf 5516420680164066322) (lf 6415121812836382) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 29663821) (lf 32244817972) (lf 29663821) (lf 29663821)) (node (lf 16807945813) (lf 7331424369671176) (lf 16807945813) (lf 16807945813))) (node (node (lf 76435) (lf 51147828) (lf 8598068216757304) (lf 76435)) (node (lf 48590505) (lf 8950595645378590) (lf 48590505) (lf 48590505)) (node (lf 38427) (lf 8951424842508352) (lf 38427) (lf 38427)) (node (lf 8989227831901374) (lf 34408001548) (lf 8989227831901374) (lf 8989227831901374))) (node (node (lf 87715) (lf 14183098522696) (lf 87715) (lf 87715)) (node (lf 21998972991544) (lf 14041878652972) (lf 21998972991544) (lf 21998972991544)) (node (lf 64344805) (lf 16795915315236) (lf 64344805) (lf 64344805)) (node (lf 213303) (lf 8314801699702804) (lf 213303) (lf 213303)))) (node (node (node (lf 39129733) (lf 213919) (lf 17620146364452) (lf 39129733)) (node (lf 14641550861) (lf 16512031156240) (lf 14641550861) (lf 14641550861)) (node (lf 10891856397) (lf 27681397806) (lf 10891856397) (lf 10891856397)) (node (lf 17075330639) (lf 5991119685426184) (lf 17075330639) (lf 17075330639))) (node (node (lf 6316368399) (lf 22591334440) (lf 8386960103603242) (lf 6316368399)) (node (lf 8202250789) (lf 7470927861274654) (lf 8202250789) (lf 8202250789)) (node (lf 32401365649) (lf 7472855227863094) (lf 32401365649) (lf 32401365649)) (node (lf 66973415) (lf 11426502024204) (lf 66973415) (lf 66973415))) (node (node (lf 48049811) (lf 34134096948) (lf 8386962519522364) (lf 48049811)) (node (lf 8740173365) (lf 11842313803816) (lf 8740173365) (lf 8740173365)) (node (lf 128667) (lf 16520087396428) (lf 128667) (lf 128667)) (node (lf 200969) (lf 16383181627404) (lf 200969) (lf 200969))) (node (node (lf 85543) (lf 27700033614) (lf 85543) (lf 85543)) (node (lf 100933) (lf 14041878656044) (lf 100933) (lf 100933)) (node (lf 61197991) (lf 15352405205034) (lf 61197991) (lf 61197991)) (node (lf 220481) (lf 17616920932372) (lf 220481) (lf 220481)))) (node (node (node (lf 52240007) (lf 11839094937616) (lf 17616120341542) (lf 52240007)) (node (lf 6319525391) (lf 16512031159312) (lf 6319525391) (lf 6319525391)) (node (lf 106063) (lf 25786610740) (lf 106063) (lf 106063)) (node (lf 15195757161) (lf 8596275067897864) (lf 15195757161) (lf 15195757161))) (node (node (lf 7258857692533894) (lf 13217267744812) (lf 8597655094587442) (lf 7258857692533894)) (node (lf 5586648824694721558) (lf 14177439082526) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 6128983214411523092) (lf 14594320924730) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 34424344760) (lf 13491046991884) (lf 34424344760) (lf 34424344760))) (node (node (lf 79507) (lf 25812566074) (lf 8390123615475772) (lf 79507)) (node (lf 8740697631) (lf 17477328722984) (lf 8740697631) (lf 8740697631)) (node (lf 52837) (lf 28364526604) (lf 52837) (lf 52837)) (node (lf 205077) (lf 6626088460504078) (lf 205077) (lf 205077))) (node (node (lf 14103629349) (lf 6414432739015696) (lf 14103629349) (lf 14103629349)) (node (lf 8036632797480068) (lf 13767013339180) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 32407670473) (lf 34415141938) (lf 32407670473) (lf 32407670473)) (node (lf 211285) (lf 7329778860313636) (lf 211285) (lf 211285))))) (node (node (node (node (lf 9735) (lf 200035) (lf 7330603494040612) (lf 9735)) (node (lf 24874666633) (lf 8948394743058448) (lf 24874666633) (lf 24874666633)) (node (lf 31325523653) (lf 28476205102) (lf 31325523653) (lf 31325523653)) (node (lf 62248651) (lf 34415148094) (lf 62248651) (lf 62248651))) (node (node (lf 38081157) (lf 11566791020574) (lf 17620146888742) (lf 38081157)) (node (lf 63275665) (lf 7473262444452880) (lf 63275665) (lf 63275665)) (node (lf 8389164117101710) (lf 14183613110324) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 63296209) (lf 7331012052807688) (lf 63296209) (lf 63296209))) (node (node (lf 27955371144) (lf 25812566062) (lf 8601228507404338) (lf 27955371144)) (node (lf 8668436978551958) (lf 7050089782607902) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 126687) (lf 8950600208781376) (lf 126687) (lf 126687)) (node (lf 26267916753982) (lf 12668289180684) (lf 26267916753982) (lf 26267916753982))) (node (node (lf 15281266961550) (lf 14182024780864) (lf 8601232533936208) (lf 15281266961550)) (node (lf 34276212383) (lf 7262021992618024) (lf 34276212383) (lf 34276212383)) (node (lf 117349) (lf 14523743364132) (lf 117349) (lf 117349)) (node (lf 207147) (lf 8177087061991438) (lf 207147) (lf 207147)))) (node (node (node (lf 6836920372497540) (lf 213361) (lf 8316453114640420) (lf 6836920372497540)) (node (lf 31586604683) (lf 13213483686928) (lf 31586604683) (lf 31586604683)) (node (lf 20747787) (lf 13769684058158) (lf 20747787) (lf 20747787)) (node (lf 32408721101) (lf 11700575672328) (lf 32408721101) (lf 32408721101))) (node (node (lf 44906123) (lf 14182426123294) (lf 8597654020845610) (lf 44906123)) (node (lf 32527697042) (lf 7470652983365662) (lf 32527697042) (lf 32527697042)) (node (lf 21271057) (lf 13768341877814) (lf 21271057) (lf 21271057)) (node (lf 13097123361892404) (lf 7331836686534664) (lf 13097123361892404) (lf 13097123361892404))) (node (node (lf 109205) (lf 26886311988) (lf 8177092699136056) (lf 109205)) (node (lf 99001) (lf 7473264323501086) (lf 99001) (lf 99001)) (node (lf 113363) (lf 7473132521691208) (lf 113363) (lf 113363)) (node (lf 67494593) (lf 15968178829324) (lf 67494593) (lf 67494593))) (node (node (lf 7124306437) (lf 16519569137736) (lf 7124306437) (lf 7124306437)) (node (lf 50691769) (lf 23117981740) (lf 50691769) (lf 50691769)) (node (lf 62245573) (lf 14522670142502) (lf 62245573) (lf 62245573)) (node (lf 201017) (lf 6626364143719444) (lf 201017) (lf 201017)))) (node (node (node (lf 51718789) (lf 221565) (lf 17623367602212) (lf 51718789)) (node (lf 14645746189) (lf 6767925729979408) (lf 14645746189) (lf 14645746189)) (node (lf 28105348805) (lf 32244817966) (lf 28105348805) (lf 28105348805)) (node (lf 6597218146260130862) (lf 8172550771186696) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 10615537167) (lf 14044989790248) (lf 8177090820087850) (lf 10615537167)) (node (lf 15718443557) (lf 21220056094) (lf 15718443557) (lf 15718443557)) (node (lf 16520780028048) (lf 8458292531599414) (lf 16520780028048) (lf 16520780028048)) (node (lf 64875241) (lf 13075775757324) (lf 64875241) (lf 64875241))) (node (node (lf 39660169) (lf 13218609922102) (lf 8176268602279996) (lf 39660169)) (node (lf 16793237045) (lf 7259822969346088) (lf 16793237045) (lf 16793237045)) (node (lf 47693) (lf 17482429036622) (lf 47693) (lf 47693)) (node (lf 208137) (lf 34420609036) (lf 208137) (lf 208137))) (node (node (lf 5299825134215644166) (lf 28496951380) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 5840189336935760900) (lf 23117984812) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 60657319) (lf 16383600024618) (lf 60657319) (lf 60657319)) (node (lf 202053) (lf 17617457805332) (lf 202053) (lf 202053)))) (node (node (node (lf 70153) (lf 21915265040) (lf 17616925650982) (lf 70153)) (node (lf 14910510607) (lf 7190825392963600) (lf 14910510607) (lf 14910510607)) (node (lf 14919441935) (lf 32241644596) (lf 14919441935) (lf 14919441935)) (node (lf 25303962933352) (lf 6696456399899656) (lf 25303962933352) (lf 25303962933352))) (node (node (lf 14177456166022) (lf 14041901471788) (lf 8316454993688626) (lf 14177456166022)) (node (lf 25684176563) (lf 17475986548766) (lf 25684176563) (lf 25684176563)) (node (lf 16797136168132) (lf 14045636759610) (lf 16797136168132) (lf 16797136168132)) (node (lf 32831035) (lf 16377276024844) (lf 32831035) (lf 32831035))) (node (node (lf 49624725) (lf 26894700602) (lf 17624984512572) (lf 49624725)) (node (lf 17062723127) (lf 14041341782056) (lf 17062723127) (lf 17062723127)) (node (lf 6381115388755739682) (lf 28369779724) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 203041) (lf 6485625849009166) (lf 203041) (lf 203041))) (node (node (lf 7661177353) (lf 7188488930737168) (lf 7661177353) (lf 7661177353)) (node (lf 54366919) (lf 14041891248172) (lf 54366919) (lf 54366919)) (node (lf 32407669449) (lf 14525359225912) (lf 32407669449) (lf 32407669449)) (node (lf 221525) (lf 8596416264948772) (lf 221525) (lf 221525))))) (node (node (node (node (lf 75397) (lf 201065) (lf 8597240898675748) (lf 75397)) (node (lf 61174441) (lf 11839092578320) (lf 61174441) (lf 61174441)) (node (lf 31325523593) (lf 24442858542) (lf 31325523593) (lf 31325523593)) (node (lf 62772907) (lf 34415151172) (lf 62772907) (lf 62772907))) (node (node (lf 52765321) (lf 26213899294) (lf 17624173435942) (lf 52765321)) (node (lf 32262674576) (lf 14587888969744) (lf 32262674576) (lf 32262674576)) (node (lf 10892384785) (lf 17482160576564) (lf 10892384785) (lf 10892384785)) (node (lf 30729779) (lf 6909074462504968) (lf 30729779) (lf 30729779))) (node (node (lf 47000211) (lf 28505319470) (lf 7331293373167672) (lf 47000211)) (node (lf 7664855593) (lf 8457464676646942) (lf 7664855593) (lf 7664855593)) (node (lf 126615) (lf 14044575602752) (lf 126615) (lf 126615)) (node (lf 34560929519) (lf 16791473513484) (lf 34560929519) (lf 34560929519))) (node (node (lf 33297) (lf 16518487007296) (lf 17624190737512) (lf 33297)) (node (lf 17480567057566) (lf 12530044394540) (lf 17480567057566) (lf 17480567057566)) (node (lf 27576869) (lf 15349719267364) (lf 27576869) (lf 27576869)) (node (lf 210223) (lf 8389842563551246) (lf 210223) (lf 210223)))) (node (node (node (lf 9703941) (lf 200053) (lf 8175853064191012) (lf 9703941)) (node (lf 16103487915146) (lf 17474107497488) (lf 16103487915146) (lf 16103487915146)) (node (lf 53843595) (lf 25802342446) (lf 53843595) (lf 53843595)) (node (lf 31869737645) (lf 13487288883208) (lf 31869737645) (lf 31869737645))) (node (node (lf 10346570253) (lf 16518888349726) (lf 7331291494119466) (lf 10346570253)) (node (lf 7664330261) (lf 11840968480798) (lf 7664330261) (lf 7664330261)) (node (lf 28105874121) (lf 17479207777334) (lf 28105874121) (lf 28105874121)) (node (lf 126583) (lf 8388192490790920) (lf 126583) (lf 126583))) (node (node (lf 14429715) (lf 27691621428) (lf 17623372845112) (lf 14429715)) (node (lf 8202774059) (lf 14589768017950) (lf 8202774059) (lf 8202774059)) (node (lf 114379) (lf 8458844703336520) (lf 114379) (lf 114379)) (node (lf 201607) (lf 34409052172) (lf 201607) (lf 201607))) (node (node (lf 5263725831013024772) (lf 14595952257100) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 67470013) (lf 7190141956287532) (lf 67470013) (lf 67470013)) (node (lf 60132005) (lf 34415135782) (lf 60132005) (lf 60132005)) (node (lf 220475) (lf 6697282644239380) (lf 220475) (lf 220475)))) (node (node (node (lf 3936775) (lf 215423) (lf 6485629070234662) (lf 3936775)) (node (lf 62216875) (lf 7471613176998928) (lf 62216875) (lf 62216875)) (node (lf 31867642573) (lf 13218583964724) (lf 31867642573) (lf 31867642573)) (node (lf 34288291535) (lf 5992631513925640) (lf 34288291535) (lf 34288291535))) (node (node (lf 21378702987) (lf 17477338463272) (lf 8319477576945706) (lf 21378702987)) (node (lf 15719492117) (lf 16513910201374) (lf 15719492117) (lf 15719492117)) (node (lf 109267) (lf 8458842287417398) (lf 109267) (lf 109267)) (node (lf 64869049) (lf 34396969996) (lf 64869049) (lf 64869049))) (node (node (lf 39397512) (lf 14180682603574) (lf 8177093236006972) (lf 39397512)) (node (lf 16794286637) (lf 8948672842192936) (lf 16794286637) (lf 16794286637)) (node (lf 32815693) (lf 15346759126024) (lf 32815693) (lf 32815693)) (node (lf 206093) (lf 5851894829828110) (lf 206093) (lf 206093))) (node (node (lf 12529537205382) (lf 32255047792) (lf 12529537205382) (lf 12529537205382)) (node (lf 28641168005) (lf 7261197895761964) (lf 28641168005) (lf 28641168005)) (node (lf 15194165801) (lf 14524552343602) (lf 15194165801) (lf 15194165801)) (node (lf 214345) (lf 8601224480872468) (lf 214345) (lf 214345)))) (node (node (node (lf 9808650761) (lf 21915268112) (lf 8175715893671974) (lf 9808650761)) (node (lf 14914706959) (lf 13213499424784) (lf 14914706959) (lf 14914706959)) (node (lf 11759150178274318) (lf 14044563013684) (lf 11759150178274318) (lf 11759150178274318)) (node (lf 32409246441) (lf 17614501858312) (lf 32409246441) (lf 32409246441))) (node (node (lf 10876100109) (lf 16515802652716) (lf 7331430006815794) (lf 10876100109)) (node (lf 25684176551) (lf 7471615056047134) (lf 25684176551) (lf 25684176551)) (node (lf 45639) (lf 14595931543610) (lf 45639) (lf 45639)) (node (lf 34157225194) (lf 12941557517324) (lf 34157225194) (lf 34157225194))) (node (node (lf 29577262228) (lf 28496930874) (lf 8319480261300286) (lf 29577262228)) (node (lf 8471211567) (lf 17477328726056) (lf 8471211567) (lf 8471211567)) (node (lf 117443) (lf 31730751500) (lf 117443) (lf 117443)) (node (lf 202021) (lf 8385581955961870) (lf 202021) (lf 202021))) (node (node (lf 44388005) (lf 10877037198352) (lf 44388005) (lf 44388005)) (node (lf 54365831) (lf 14179330202668) (lf 54365831) (lf 54365831)) (node (lf 63296201) (lf 15971286831160) (lf 63296201) (lf 63296201)) (node (lf 210267) (lf 6626366291203108) (lf 210267) (lf 210267))))) (node (node (node (node (lf 75399) (lf 199021) (lf 7331015810904100) (lf 75399)) (node (lf 7931189803) (lf 7259819748120592) (lf 7931189803) (lf 7931189803)) (node (lf 31327621769) (lf 24460160046) (lf 31327621769) (lf 31327621769)) (node (lf 121453) (lf 34420670056) (lf 121453) (lf 121453))) (node (node (lf 71179) (lf 13424767036446) (lf 8315766725174314) (lf 71179)) (node (lf 7395894803) (lf 17474107537424) (lf 7395894803) (lf 7395894803)) (node (lf 29663823) (lf 17482429013044) (lf 29663823) (lf 29663823)) (node (lf 64874163) (lf 8386818101245960) (lf 64874163) (lf 64874163))) (node (node (lf 76309) (lf 34142485550) (lf 17617467242552) (lf 76309)) (node (lf 21448141334568) (lf 7261745772531742) (lf 21448141334568) (lf 21448141334568)) (node (lf 45641) (lf 14182014557248) (lf 45641) (lf 45641)) (node (lf 9024756340350174) (lf 13493731356684) (lf 9024756340350174) (lf 9024756340350174))) (node (node (lf 22051) (lf 26222852160) (lf 22051) (lf 22051)) (node (lf 98881) (lf 23117978668) (lf 98881) (lf 98881)) (node (lf 30722629) (lf 15352403632164) (lf 30722629) (lf 30722629)) (node (lf 211253) (lf 6274108103346196) (lf 211253) (lf 211253)))) (node (node (node (lf 18094597) (lf 199555) (lf 17618535745572) (lf 18094597)) (node (lf 6051088909) (lf 13763241601040) (lf 6051088909) (lf 6051088909)) (node (lf 8247326714725514) (lf 14595931543598) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 16524545464492) (lf 16373517916168) (lf 16524545464492) (lf 16524545464492))) (node (node (lf 9434640309819914) (lf 17480961031198) (lf 8597928898754602) (lf 9434640309819914)) (node (lf 15719492147) (lf 6767240414255134) (lf 15719492147) (lf 15719492147)) (node (lf 28105872017) (lf 8457467897872438) (lf 28105872017) (lf 28105872017)) (node (lf 126695) (lf 17623360262152) (lf 126695) (lf 126695))) (node (node (lf 81559) (lf 32255041588) (lf 6909218880781372) (lf 81559)) (node (lf 5660817894048293930) (lf 17475986585630) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 128723) (lf 8458432923343948) (lf 128723) (lf 128723)) (node (lf 207763) (lf 14319978842124) (lf 207763) (lf 207763))) (node (node (lf 15691170269858) (lf 17482170301516) (lf 15691170269858) (lf 15691170269858)) (node (lf 38467) (lf 12530062748716) (lf 38467) (lf 38467)) (node (lf 29150759) (lf 15349720840234) (lf 29150759) (lf 29150759)) (node (lf 211265) (lf 6627326216400916) (lf 211265) (lf 211265)))) (node (node (node (lf 43848327) (lf 11222518873104) (lf 6626916315456550) (lf 43848327)) (node (lf 62225069) (lf 13213483693072) (lf 62225069) (lf 62225069)) (node (lf 16245767640260) (lf 14592978742324) (lf 16245767640260) (lf 16245767640260)) (node (lf 17487022118094) (lf 6907425195051016) (lf 17487022118094) (lf 17487022118094))) (node (node (lf 27824824975) (lf 12530072972332) (lf 6627330242932786) (lf 27824824975)) (node (lf 8470687283) (lf 21221632030) (lf 8470687283) (lf 8470687283)) (node (lf 109141) (lf 17479207811126) (lf 109141) (lf 109141)) (node (lf 67490489) (lf 12254091692044) (lf 67490489) (lf 67490489))) (node (node (lf 48310408) (lf 16518894641206) (lf 17620152655932) (lf 48310408)) (node (lf 50428588) (lf 13216704912424) (lf 50428588) (lf 50428588)) (node (lf 114383) (lf 34415120392) (lf 114383) (lf 114383)) (node (lf 203023) (lf 8174063404992526) (lf 203023) (lf 203023))) (node (node (lf 15829951136902) (lf 5921851526102032) (lf 15829951136902) (lf 15829951136902)) (node (lf 8036632798268098) (lf 7191378906877996) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 12673603213496360) (lf 14527773581362) (lf 12673603213496360) (lf 12673603213496360)) (node (lf 216399) (lf 6274247689784356) (lf 216399) (lf 216399)))) (node (node (node (lf 9293627404848132) (lf 14182422453264) (lf 17617462523942) (lf 9293627404848132)) (node (lf 45437585) (lf 7472850127589392) (lf 45437585) (lf 45437585)) (node (lf 32132931215) (lf 25802342452) (lf 32132931215) (lf 32132931215)) (node (lf 63299305) (lf 7330049980126216) (lf 63299305) (lf 63299305))) (node (node (lf 4463113) (lf 17477875334188) (lf 8598067411450930) (lf 4463113)) (node (lf 33200369319) (lf 13215362741278) (lf 33200369319) (lf 33200369319)) (node (lf 60999) (lf 32244817978) (lf 60999) (lf 60999)) (node (lf 13378667733366844) (lf 12667215434764) (lf 13378667733366844) (lf 13378667733366844))) (node (node (lf 81439) (lf 42793018) (lf 17624179727422) (lf 81439)) (node (lf 17062196783) (lf 13216704918568) (lf 17062196783) (lf 17062196783)) (node (lf 118467) (lf 14522663851022) (lf 118467) (lf 118467)) (node (lf 197927) (lf 7331287736023054) (lf 197927) (lf 197927))) (node (node (lf 48583335) (lf 11564213096464) (lf 48583335) (lf 48583335)) (node (lf 14114132549) (lf 8951422158153772) (lf 14114132549) (lf 14114132549)) (node (lf 8460291869348008) (lf 14527776202812) (lf 8460291869348008) (lf 8460291869348008)) (node (lf 211297) (lf 8315216164049956) (lf 211297) (lf 211297)))))) (node (node (node (node (node (lf 5637) (lf 220075) (lf 6626916047021092) (lf 5637)) (node (lf 48583333) (lf 7470651104317456) (lf 48583333) (lf 48583333)) (node (lf 5912387943877872648) (lf 15231022) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 28087851) (lf 34415147068) (lf 28087851) (lf 28087851))) (node (node (lf 44372615) (lf 26210269200) (lf 17617730960422) (lf 44372615)) (node (lf 50680465) (lf 8458287431325712) (lf 50680465) (lf 50680465)) (node (lf 7825252091006094) (lf 16519547359284) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 67494637) (lf 8175024672367624) (lf 67494637) (lf 67494637))) (node (node (lf 28089589385) (lf 42759214) (lf 17620150034482) (lf 28089589385)) (node (lf 8668436978558118) (lf 16513910207518) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 126675) (lf 7472856570040384) (lf 126675) (lf 126675)) (node (lf 26267917806702) (lf 16240641856524) (lf 26267917806702) (lf 26267917806702))) (node (node (lf 15277104901262) (lf 13770118172736) (lf 8319482677219408) (lf 15277104901262)) (node (lf 17062190623) (lf 7191378370007080) (lf 17062190623) (lf 17062190623)) (node (lf 124611) (lf 15346766466084) (lf 124611) (lf 124611)) (node (lf 197931) (lf 7331425174977550) (lf 197931) (lf 197931)))) (node (node (node (lf 99979) (lf 205711) (lf 6909078220601380) (lf 99979)) (node (lf 5372023466279846922) (lf 19341007888) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 15970888681608) (lf 32241644590) (lf 15970888681608) (lf 15970888681608)) (node (lf 6561611630829422636) (lf 9776422983688) (lf 6561611630829422636) (lf 6561611630829422636))) (node (node (lf 40705675) (lf 13765814292510) (lf 7331016616210474) (lf 40705675)) (node (lf 24474633362) (lf 11566093717534) (lf 24474633362) (lf 24474633362)) (node (lf 21273105) (lf 17486992433204) (lf 21273105) (lf 21273105)) (node (lf 16807945781) (lf 8175849306094600) (lf 16807945781) (lf 16807945781))) (node (node (lf 55913107) (lf 25786607651) (lf 17617735679032) (lf 55913107)) (node (lf 94903) (lf 7473126884546590) (lf 94903) (lf 94903)) (node (lf 63003) (lf 16518476783680) (lf 63003) (lf 63003)) (node (lf 67501809) (lf 13081949796364) (lf 67501809) (lf 67501809))) (node (node (lf 91811) (lf 14183106911304) (lf 91811) (lf 91811)) (node (lf 25954187961) (lf 14179318130732) (lf 25954187961) (lf 25954187961)) (node (lf 61196997) (lf 16797525927972) (lf 61196997) (lf 61196997)) (node (lf 214327) (lf 8596276678510612) (lf 214327) (lf 214327)))) (node (node (node (lf 43324037) (lf 215421) (lf 8319476771639332) (lf 43324037)) (node (lf 8199096845) (lf 19359885328) (lf 8199096845) (lf 8199096845)) (node (lf 14651005453) (lf 16521157978158) (lf 14651005453) (lf 14651005453)) (node (lf 17075330607) (lf 6624438387743752) (lf 17075330607) (lf 17075330607))) (node (node (lf 10611335695) (lf 26216523816) (lf 17617732009002) (lf 10611335695)) (node (lf 8202250773) (lf 8456090287101982) (lf 8202250773) (lf 8202250773)) (node (lf 32401363601) (lf 8458017653690422) (lf 32401363601) (lf 32401363601)) (node (lf 66973367) (lf 11701380979724) (lf 66973367) (lf 66973367))) (node (node (lf 41758343) (lf 34142485556) (lf 8598068753628220) (lf 41758343)) (node (lf 8740173357) (lf 6767241756432424) (lf 8740173357) (lf 8740173357)) (node (lf 8811378329097370) (lf 17482160601164) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 201993) (lf 34414305292) (lf 201993) (lf 201993))) (node (node (lf 7394316839) (lf 17482447125582) (lf 7394316839) (lf 7394316839)) (node (lf 11428729413) (lf 14179318133804) (lf 11428729413) (lf 11428729413)) (node (lf 64872167) (lf 15971283161130) (lf 64872167) (lf 64872167)) (node (lf 222127) (lf 6697969839011860) (lf 222127) (lf 222127)))) (node (node (node (lf 43855495) (lf 13423421184016) (lf 6627328632320038) (lf 43855495)) (node (lf 14910510631) (lf 19359888400) (lf 14910510631) (lf 14910510631)) (node (lf 10892383815) (lf 27400369204) (lf 10892383815) (lf 10892383815)) (node (lf 15195757137) (lf 17614233421832) (lf 15195757137) (lf 15195757137))) (node (node (lf 14175577117830) (lf 13426112888876) (lf 17616928796722) (lf 14175577117830)) (node (lf 5588619561984091174) (lf 14589757515806) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 32941386437) (lf 16518473613370) (lf 32941386437) (lf 32941386437)) (node (lf 34423820472) (lf 14315683858444) (lf 34423820472) (lf 34423820472))) (node (node (lf 79499) (lf 25787400250) (lf 8601229849581628) (lf 79499)) (node (lf 17062723131) (lf 12529507526696) (lf 17062723131) (lf 17062723131)) (node (lf 54885) (lf 29975139340) (lf 54885) (lf 54885)) (node (lf 210207) (lf 6696457205206030) (lf 210207) (lf 210207))) (node (node (lf 7661178377) (lf 10877019896848) (lf 7661178377) (lf 7661178377)) (node (lf 101959) (lf 8950597524426796) (lf 101959) (lf 101959)) (node (lf 61198025) (lf 34418287666) (lf 61198025) (lf 61198025)) (node (lf 212309) (lf 8174203796737060) (lf 212309) (lf 212309))))) (node (node (node (node (lf 4650039322884967428) (lf 202083) (lf 8175028430464036) (lf 4650039322884967428)) (node (lf 31321313957) (lf 11839089432592) (lf 31321313957) (lf 31321313957)) (node (lf 27030030985) (lf 32241641518) (lf 27030030985) (lf 27030030985)) (node (lf 62248619) (lf 34418293822) (lf 62248619) (lf 62248619))) (node (node (lf 44372613) (lf 13422887981086) (lf 8389845784776742) (lf 44372613)) (node (lf 25814978704) (lf 8458424870280208) (lf 25814978704) (lf 25814978704)) (node (lf 107089) (lf 14595931543604) (lf 107089) (lf 107089)) (node (lf 67494609) (lf 8316174478635016) (lf 67494609) (lf 67494609))) (node (node (lf 75283) (lf 26222821422) (lf 8601365946358834) (lf 75283)) (node (lf 8668436843023510) (lf 7190827272011806) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 114327) (lf 7262025213843520) (lf 114327) (lf 114327)) (node (lf 13449173917031486) (lf 12943168136204) (lf 13449173917031486) (lf 13449173917031486))) (node (node (lf 7824008685366414) (lf 14182435036224) (lf 17623916009552) (lf 7824008685366414)) (node (lf 34275683999) (lf 8458290652551208) (lf 34275683999) (lf 34275683999)) (node (lf 28627557) (lf 15348377084964) (lf 28627557) (lf 28627557)) (node (lf 208171) (lf 8388193296097294) (lf 208171) (lf 208171)))) (node (node (node (lf 68101) (lf 216433) (lf 8386821859342372) (lf 68101)) (node (lf 23130358922) (lf 14587878464528) (lf 23130358922) (lf 23130358922)) (node (lf 5948486421909898250) (lf 14182002491438) (lf 5948486421909898250) (lf 5948486421909898250)) (node (lf 31871310509) (lf 12662652016648) (lf 31871310509) (lf 31871310509))) (node (node (lf 53302923) (lf 14590448019486) (lf 17616926699562) (lf 53302923)) (node (lf 16654588003474) (lf 8455815409192990) (lf 16654588003474) (lf 16654588003474)) (node (lf 15187874321) (lf 14043220833334) (lf 15187874321) (lf 15187874321)) (node (lf 64349909) (lf 8316999112361992) (lf 64349909) (lf 64349909))) (node (node (lf 55913093) (lf 26894700596) (lf 8599305167347768) (lf 55913093)) (node (lf 94889) (lf 8458426749328414) (lf 94889) (lf 94889)) (node (lf 113355) (lf 8458294947518536) (lf 113355) (lf 113355)) (node (lf 34560663744) (lf 16243057784844) (lf 34560663744) (lf 34560663744))) (node (node (lf 13569907237) (lf 26894727240) (lf 13569907237) (lf 13569907237)) (node (lf 67470015) (lf 17477865596972) (lf 67470015) (lf 67470015)) (node (lf 62245541) (lf 14525354507302) (lf 62245541) (lf 62245541)) (node (lf 205113) (lf 17615041877012) (lf 205113) (lf 205113)))) (node (node (node (lf 51726981) (lf 210303) (lf 8601226628356132) (lf 51726981)) (node (lf 10562741395015692) (lf 7049400708787216) (lf 10562741395015692) (lf 10562741395015692)) (node (lf 31863445189) (lf 17486992433198) (lf 31863445189) (lf 31863445189)) (node (lf 34288819947) (lf 8313288260590600) (lf 34288819947) (lf 34288819947))) (node (node (lf 4865508142411944966) (lf 14591120418856) (lf 8317828309491754) (lf 4865508142411944966)) (node (lf 15718443541) (lf 12528165346334) (lf 15718443541) (lf 15718443541)) (node (lf 16520780026000) (lf 14043233425462) (lf 16520780026000) (lf 16520780026000)) (node (lf 64875193) (lf 15962004790284) (lf 64875193) (lf 64875193))) (node (node (lf 48574101) (lf 13426115510326) (lf 8317006091683900) (lf 48574101)) (node (lf 16793237037) (lf 7470929203451944) (lf 16793237037) (lf 16793237037)) (node (lf 64093) (lf 16521161138260) (lf 64093) (lf 64093)) (node (lf 198925) (lf 34421659660) (lf 198925) (lf 198925))) (node (node (lf 5299825683971458054) (lf 28505339988) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 28642218693) (lf 17477865600044) (lf 28642218693) (lf 28642218693)) (node (lf 8671741968485542) (lf 16795916888106) (lf 8671741968485542) (lf 8671741968485542)) (node (lf 206149) (lf 17617726241812) (lf 206149) (lf 206149)))) (node (node (node (lf 5507387911) (lf 26210232336) (lf 6697972254930982) (lf 5507387911)) (node (lf 8468057615) (lf 7261194137665552) (lf 8468057615) (lf 8468057615)) (node (lf 11759150178276422) (lf 32535604) (lf 11759150178276422) (lf 11759150178276422)) (node (lf 25303962933328) (lf 7329775102217224) (lf 25303962933328) (lf 25303962933328))) (node (node (lf 74257) (lf 14044990838828) (lf 8597929972496434) (lf 74257)) (node (lf 24878343847) (lf 12528166399006) (lf 24878343847) (lf 24878343847)) (node (lf 15146928408724) (lf 14595394670650) (lf 15146928408724) (lf 15146928408724)) (node (lf 33355323) (lf 16789594458124) (lf 33355323) (lf 33355323))) (node (node (lf 58030741) (lf 27423184954) (lf 7331843934292030) (lf 58030741)) (node (lf 8740691487) (lf 14591099693096) (lf 8740691487) (lf 8740691487)) (node (lf 118501) (lf 29980392460) (lf 118501) (lf 118501)) (node (lf 205089) (lf 6626363338413070) (lf 205089) (lf 205089))) (node (node (lf 14107824677) (lf 7258857675439120) (lf 14107824677) (lf 14107824677)) (node (lf 60658375) (lf 8950872402335788) (lf 60658375) (lf 60658375)) (node (lf 61197001) (lf 15349992946744) (lf 61197001) (lf 61197001)) (node (lf 210263) (lf 17614509198372) (lf 210263) (lf 210263))))) (node (node (node (node (lf 83589) (lf 202089) (lf 17616119817252) (lf 83589)) (node (lf 61166217) (lf 6767238535206928) (lf 61166217) (lf 61166217)) (node (lf 31327621829) (lf 13218583964718) (lf 31327621829) (lf 31327621829)) (node (lf 65918635) (lf 16246171031632) (lf 65918635) (lf 65918635))) (node (node (lf 27022140041) (lf 21918935070) (lf 17624978745382) (lf 27022140041)) (node (lf 32262672528) (lf 8951418400057360) (lf 32262672528) (lf 32262672528)) (node (lf 21274185) (lf 14596199980084) (lf 21274185) (lf 21274185)) (node (lf 64875251) (lf 7331286930716680) (lf 64875251) (lf 64875251))) (node (node (lf 47001235) (lf 32255041582) (lf 8175718309591096) (lf 47001235)) (node (lf 8739122729) (lf 13215378472990) (lf 8739122729) (lf 8739122729)) (node (lf 16934842764438) (lf 8950875086690368) (lf 16934842764438) (lf 16934842764438)) (node (lf 34560925375) (lf 34406425612) (lf 34560925375) (lf 34560925375))) (node (node (lf 38671498256) (lf 16518473614912) (lf 17624996046952) (lf 38671498256)) (node (lf 34141732510) (lf 23100677164) (lf 34141732510) (lf 34141732510)) (node (lf 30726757) (lf 14525353983012) (lf 30726757) (lf 30726757)) (node (lf 216367) (lf 17623361835022) (lf 216367) (lf 216367)))) (node (node (node (lf 18092549) (lf 202101) (lf 8316590553594916) (lf 18092549)) (node (lf 31451858058) (lf 12526286301200) (lf 31451858058) (lf 31451858058)) (node (lf 61710027) (lf 17480549957678) (lf 61710027) (lf 61710027)) (node (lf 16524545476812) (lf 14311925749768) (lf 16524545476812) (lf 16524545476812))) (node (node (lf 9432437527680004) (lf 21918971934) (lf 8175716430542890) (lf 9432437527680004)) (node (lf 15718443571) (lf 11840970053662) (lf 15718443571) (lf 15718443571)) (node (lf 32401366733) (lf 7050093003833398) (lf 32401366733) (lf 32401366733)) (node (lf 33353271) (lf 8599298724896776) (lf 33353271) (lf 33353271))) (node (node (lf 14433815) (lf 27700010036) (lf 8601229312710712) (lf 14433815)) (node (lf 8471209515) (lf 8951420279105566) (lf 8471209515) (lf 8471209515)) (node (lf 128735) (lf 16519550525512) (lf 128735) (lf 128735)) (node (lf 201987) (lf 14319173532684) (lf 201987) (lf 201987))) (node (node (lf 5263726380768838660) (lf 14595960645708) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 67470009) (lf 7260510700989484) (lf 67470009) (lf 67470009)) (node (lf 118375) (lf 14523744937002) (lf 118375) (lf 118375)) (node (lf 203069) (lf 8315763772384276) (lf 203069) (lf 203069)))) (node (node (node (lf 10228231) (lf 217471) (lf 6626366559638566) (lf 10228231)) (node (lf 31855040165) (lf 8456775602826256) (lf 31855040165) (lf 31855040165)) (node (lf 31867640517) (lf 13768341875764) (lf 31867640517) (lf 31867640517)) (node (lf 8953355324476622) (lf 6274106492733448) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 27821153931) (lf 17480963652648) (lf 17623369175082) (lf 27821153931)) (node (lf 15717386773) (lf 21238930462) (lf 15717386773) (lf 15717386773)) (node (lf 108227) (lf 8951423500331062) (lf 108227) (lf 108227)) (node (lf 67496681) (lf 34398545932) (lf 67496681) (lf 67496681))) (node (node (lf 48311444) (lf 14182432414774) (lf 8317830725410876) (lf 48311444)) (node (lf 16793233965) (lf 22562233384) (lf 16793233965) (lf 16793233965)) (node (lf 58043085) (lf 14522662278152) (lf 58043085) (lf 58043085)) (node (lf 208141) (lf 6274107298039822) (lf 208141) (lf 208141))) (node (node (lf 15829951401634) (lf 32263436400) (lf 15829951401634) (lf 15829951401634)) (node (lf 30788651653) (lf 7472304129867820) (lf 30788651653) (lf 30788651653)) (node (lf 12674084653025352) (lf 15349722937394) (lf 12674084653025352) (lf 12674084653025352)) (node (lf 203083) (lf 17623900280852) (lf 203083) (lf 203083)))) (node (node (node (lf 9291425160367108) (lf 26210235408) (lf 8316453383075878) (lf 9291425160367108)) (node (lf 10629947297647630) (lf 8950044010512400) (lf 10629947297647630) (lf 10629947297647630)) (node (lf 11759150042745870) (lf 14182002491444) (lf 11759150042745870) (lf 11759150042745870)) (node (lf 32409246417) (lf 6485625043702792) (lf 32409246417) (lf 32409246417))) (node (node (lf 4464137) (lf 16518892019756) (lf 8175854943239218) (lf 4464137)) (node (lf 25684176535) (lf 8456777481874462) (lf 25684176535) (lf 25684176535)) (node (lf 61017) (lf 27412961338) (lf 61017) (lf 61017)) (node (lf 16807942717) (lf 15965226028044) (lf 16807942717) (lf 16807942717))) (node (node (lf 57768090) (lf 28505319482) (lf 8600955240108094) (lf 57768090)) (node (lf 8471211551) (lf 12529508576296) (lf 8471211551) (lf 8471211551)) (node (lf 117411) (lf 31733897228) (lf 117411) (lf 117411)) (node (lf 204069) (lf 8597237945885710) (lf 204069) (lf 204069))) (node (node (lf 24874667685) (lf 8947707548285968) (lf 24874667685) (lf 24874667685)) (node (lf 60657287) (lf 8951009841290284) (lf 60657287) (lf 60657287)) (node (lf 63296169) (lf 16246164740152) (lf 63296169) (lf 63296169)) (node (lf 212315) (lf 6696735035905060) (lf 212315) (lf 212315))))) (node (node (node (node (lf 83591) (lf 200045) (lf 8316178236731428) (lf 83591)) (node (lf 6320051723) (lf 7470925982226448) (lf 6320051723) (lf 6320051723)) (node (lf 15970888682692) (lf 17479207775278) (lf 15970888682692) (lf 15970888682692)) (node (lf 16806894157) (lf 16799286225004) (lf 16806894157) (lf 16806894157))) (node (node (lf 3938827) (lf 21918938142) (lf 8597241703982122) (lf 3938827)) (node (lf 15449483827) (lf 6063278089326622) (lf 15449483827) (lf 15449483827)) (node (lf 21274129) (lf 16521157978164) (lf 21274129) (lf 21274129)) (node (lf 65922739) (lf 8597924335351816) (lf 65922739) (lf 65922739))) (node (node (lf 11422411283) (lf 24470383668) (lf 8175855748545592) (lf 11422411283)) (node (lf 50688695) (lf 7472852006637598) (lf 50688695) (lf 50688695)) (node (lf 63069) (lf 8951012525644864) (lf 63069) (lf 63069)) (node (lf 9024756340341950) (lf 15967641956364) (lf 9024756340341950) (lf 9024756340341950))) (node (node (lf 26147) (lf 17480559688768) (lf 26147) (lf 26147)) (node (lf 8740698681) (lf 12530044397612) (lf 8740698681) (lf 8740698681)) (node (lf 30722597) (lf 15972892200996) (lf 30722597) (lf 30722597)) (node (lf 219445) (lf 6485214337452052) (lf 219445) (lf 219445)))) (node (node (node (lf 9710085) (lf 201607) (lf 8177090014781476) (lf 9710085)) (node (lf 14641550885) (lf 14038120556560) (lf 14641550885) (lf 14641550885)) (node (lf 105037) (lf 16520084232238) (lf 105037) (lf 105037)) (node (lf 16317982808236) (lf 34395396104) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 9434640309031940) (lf 11842341328936) (lf 17617463572522) (lf 9434640309031940)) (node (lf 7126927893) (lf 7048715393062942) (lf 7126927893) (lf 7126927893)) (node (lf 32401366673) (lf 13218599698486) (lf 32401366673) (lf 32401366673)) (node (lf 126647) (lf 17623897135112) (lf 126647) (lf 126647))) (node (node (lf 77447) (lf 32263430196) (lf 7331431348993084) (lf 77447)) (node (lf 5660817894048293914) (lf 11842310658088) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 108187) (lf 8458845240207436) (lf 108187) (lf 108187)) (node (lf 209815) (lf 34411153420) (lf 209815) (lf 209815))) (node (node (lf 8033879178167428) (lf 14596220692558) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 101059) (lf 8949360573836332) (lf 101059) (lf 101059)) (node (lf 62771943) (lf 14525355555882) (lf 62771943) (lf 62771943)) (node (lf 213313) (lf 6697694961102868) (lf 213313) (lf 213313)))) (node (node (node (lf 52236935) (lf 13421542128656) (lf 6697285060158502) (lf 52236935)) (node (lf 31859235493) (lf 13763241604112) (lf 31859235493) (lf 31859235493)) (node (lf 16247379040970) (lf 16517131430964) (lf 16247379040970) (lf 16247379040970)) (node (lf 17487022116046) (lf 7329637663262728) (lf 17487022116046) (lf 17487022116046))) (node (node (lf 27824823947) (lf 13424770706476) (lf 6697698987634738) (lf 27824823947)) (node (lf 7664854567) (lf 13215362738206) (lf 7664854567) (lf 7664854567)) (node (lf 15725791765) (lf 13769684058170) (lf 15725791765) (lf 15725791765)) (node (lf 34424350952) (lf 12666410125324) (lf 34424350952) (lf 34424350952))) (node (node (lf 79387) (lf 24470419510) (lf 8319479992864828) (lf 79387)) (node (lf 97855) (lf 14178781256744) (lf 97855) (lf 97855)) (node (lf 130783) (lf 34418266120) (lf 130783) (lf 130783)) (node (lf 204047) (lf 8314800894396430) (lf 204047) (lf 204047))) (node (node (lf 86569) (lf 6062589015505936) (lf 86569) (lf 86569)) (node (lf 7473132551373956) (lf 7261747651579948) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 12674084653010984) (lf 16247773780018) (lf 12674084653010984) (lf 12674084653010984)) (node (lf 218447) (lf 6626091413294116) (lf 218447) (lf 218447)))) (node (node (node (lf 9293627406684678) (lf 14590444349456) (lf 8175853332626470) (lf 9293627406684678)) (node (lf 63265449) (lf 8458012553416720) (lf 63265449) (lf 63265449)) (node (lf 27836386959) (lf 17480549957684) (lf 27836386959) (lf 27836386959)) (node (lf 67494639) (lf 17615038731272) (lf 67494639) (lf 67494639))) (node (node (lf 10876099081) (lf 17480964701228) (lf 17617734106162) (lf 10876099081)) (node (lf 25683650215) (lf 13765120652318) (lf 25683650215) (lf 25683650215)) (node (lf 36375) (lf 17486992433210) (lf 36375) (lf 36375)) (node (lf 13378667731269692) (lf 12942094390284) (lf 13378667731269692) (lf 13378667731269692))) (node (node (lf 16530959) (lf 51181626) (lf 17624985036862) (lf 16530959)) (node (lf 17062196767) (lf 22581113896) (lf 17062196767) (lf 17062196767)) (node (lf 118435) (lf 15352397864974) (lf 118435) (lf 118435)) (node (lf 200999) (lf 8175712672446478) (lf 200999) (lf 200999))) (node (node (lf 44387977) (lf 6415119933788176) (lf 44387977) (lf 44387977)) (node (lf 10890807817) (lf 16515792429100) (lf 10890807817) (lf 10890807817)) (node (lf 120427) (lf 15352409923644) (lf 120427) (lf 120427)) (node (lf 213345) (lf 8385584908751908) (lf 213345) (lf 213345)))))) (node (node (node (node (node (lf 9733) (lf 221537) (lf 6697284791723044) (lf 9733)) (node (lf 44386953) (lf 8455813530144784) (lf 44386953) (lf 44386953)) (node (lf 5912387943877871624) (lf 25786607662) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 62773995) (lf 34418292796) (lf 62773995) (lf 62773995))) (node (node (lf 52761223) (lf 17476662393872) (lf 7331840713066534) (lf 52761223)) (node (lf 63275689) (lf 14038133151760) (lf 63275689) (lf 63275689)) (node (lf 8389164252632206) (lf 26876088372) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 63298257) (lf 8597237140579336) (lf 63298257) (lf 63298257))) (node (node (lf 54862479) (lf 17593390) (lf 8600953629495346) (lf 54862479)) (node (lf 8668436978558102) (lf 21238936606) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 108183) (lf 8458018995867712) (lf 108183) (lf 108183)) (node (lf 26267917806654) (lf 16378081334284) (lf 26267917806654) (lf 26267917806654))) (node (node (lf 15281266963606) (lf 14044585826368) (lf 8600957656027216) (lf 15281266963606)) (node (lf 25954184863) (lf 7261747114709032) (lf 25954184863) (lf 25954184863)) (node (lf 124579) (lf 14522669618212) (lf 124579) (lf 124579)) (node (lf 199979) (lf 17617724668942) (lf 199979) (lf 199979)))) (node (node (node (lf 83603) (lf 209263) (lf 7331290688813092) (lf 83603)) (node (lf 5372024290913567754) (lf 12526286298128) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 104011) (lf 32535598) (lf 104011) (lf 104011)) (node (lf 6561189211801688108) (lf 11288257239048) (lf 6561189211801688108) (lf 6561189211801688108))) (node (node (lf 44899979) (lf 13770109259806) (lf 8175441552633898) (lf 44899979)) (node (lf 32528492194) (lf 6766965536346142) (lf 32528492194) (lf 32528492194)) (node (lf 15187876369) (lf 34124396596) (lf 15187876369) (lf 15187876369)) (node (lf 16807938645) (lf 8598061774306312) (lf 16807938645) (lf 16807938645))) (node (node (lf 55913107) (lf 25812566068) (lf 7331843128985656) (lf 55913107)) (node (lf 50688681) (lf 8458289310373918) (lf 50688681) (lf 50688681)) (node (lf 12182188888462362) (lf 17480549988416) (lf 12182188888462362) (lf 12182188888462362)) (node (lf 67501761) (lf 13494268229644) (lf 67501761) (lf 67501761))) (node (node (lf 84517) (lf 14595423774792) (lf 84517) (lf 84517)) (node (lf 50691773) (lf 14591636564012) (lf 50691773) (lf 50691773)) (node (lf 61196965) (lf 34415134756) (lf 61196965) (lf 61196965)) (node (lf 220471) (lf 17614236567572) (lf 220471) (lf 220471)))) (node (node (node (lf 51712645) (lf 217469) (lf 8389845516341284) (lf 51712645)) (node (lf 14645746213) (lf 17474107500560) (lf 14645746213) (lf 14645746213)) (node (lf 14649952781) (lf 28486707246) (lf 14649952781) (lf 14649952781)) (node (lf 15195741743) (lf 6694807132445704) (lf 15195741743) (lf 15195741743))) (node (node (lf 10615529999) (lf 12529536101416) (lf 7331841249937450) (lf 10615529999)) (node (lf 15719494197) (lf 11840988928030) (lf 15719494197) (lf 15719494197)) (node (lf 16520780028104) (lf 13768355516470) (lf 16520780028104) (lf 16520780028104)) (node (lf 64868023) (lf 12663457324044) (lf 64868023) (lf 64868023))) (node (node (lf 48053911) (lf 24470385718) (lf 17617736727612) (lf 48053911)) (node (lf 16794286651) (lf 7048716735240232) (lf 16794286651) (lf 16794286651)) (node (lf 113245) (lf 8458845508642894) (lf 113245) (lf 113245)) (node (lf 204041) (lf 16248963387404) (lf 204041) (lf 204041))) (node (node (lf 5298136284355380230) (lf 16521171361876) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 5840188786643076100) (lf 14591636567084) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 62770887) (lf 16246161070122) (lf 62770887) (lf 62770887)) (node (lf 198981) (lf 8316450967156756) (lf 198981) (lf 198981)))) (node (node (node (lf 52252295) (lf 21915261968) (lf 6697697377021990) (lf 52252295)) (node (lf 8468059663) (lf 17474107503632) (lf 8468059663) (lf 8468059663)) (node (lf 14919441991) (lf 27669328948) (lf 14919441991) (lf 14919441991)) (node (lf 15195755089) (lf 6274243931687944) (lf 15195755089) (lf 15195755089))) (node (node (lf 14177456430730) (lf 13767023562796) (lf 6697973865543730) (lf 14177456430730)) (node (lf 5588619561984091158) (lf 16513910204446) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 29718055573) (lf 25802342458) (lf 29718055573) (lf 29718055573)) (node (lf 128635) (lf 15964957591564) (lf 128635) (lf 128635))) (node (node (lf 41760403) (lf 26222821434) (lf 17623910766652) (lf 41760403)) (node (lf 8740695599) (lf 22563809320) (lf 8740695599) (lf 8740695599)) (node (lf 54887) (lf 28369254412) (lf 54887) (lf 54887)) (node (lf 213279) (lf 7329775907523598) (lf 213279) (lf 213279))) (node (node (lf 14107824679) (lf 6766276462525456) (lf 14107824679) (lf 14107824679)) (node (lf 20746823) (lf 7262022529488940) (lf 20746823) (lf 20746823)) (node (lf 61197993) (lf 14525090789432) (lf 61197993) (lf 61197993)) (node (lf 214357) (lf 8314941286140964) (lf 214357) (lf 214357))))) (node (node (node (node (lf 69253) (lf 207203) (lf 8315765919867940) (lf 69253)) (node (lf 31317117577) (lf 11839091005456) (lf 31317117577) (lf 31317117577)) (node (lf 31327621831) (lf 32532526) (lf 31327621831) (lf 31327621831)) (node (lf 65920747) (lf 14527778299972) (lf 65920747) (lf 65920747))) (node (node (lf 52761221) (lf 11841668929566) (lf 17623368126502) (lf 52761221)) (node (lf 32262674600) (lf 14175572106256) (lf 32262674600) (lf 32262674600)) (node (lf 21274189) (lf 16520084232244) (lf 21274189) (lf 21274189)) (node (lf 9023792654438608) (lf 17616917786632) (lf 9023792654438608) (lf 9023792654438608))) (node (node (lf 13380115) (lf 27691621422) (lf 17624981891122) (lf 13380115)) (node (lf 94777) (lf 7261196016713758) (lf 94777) (lf 94777)) (node (lf 126663) (lf 7473131447949376) (lf 126663) (lf 126663)) (node (lf 34560931567) (lf 13080607613964) (lf 34560931567) (lf 34560931567))) (node (node (lf 15889) (lf 14594341644352) (lf 17624184446032) (lf 15889)) (node (lf 25819966622) (lf 8458428091505704) (lf 25819966622) (lf 25819966622)) (node (lf 30724709) (lf 14524548673572) (lf 30724709) (lf 30724709)) (node (lf 212269) (lf 17620140597262) (lf 212269) (lf 212269)))) (node (node (node (lf 3412485) (lf 218023) (lf 8597928093448228) (lf 3412485)) (node (lf 31452124834) (lf 16512031153168) (lf 31452124834) (lf 31452124834)) (node (lf 54368971) (lf 14594320924718) (lf 54368971) (lf 54368971)) (node (lf 32408718029) (lf 12937530972168) (lf 32408718029) (lf 32408718029))) (node (node (lf 13904191757451) (lf 14594742986782) (lf 6697972791801898) (lf 13904191757451)) (node (lf 8202250803) (lf 11566111019038) (lf 8202250803) (lf 8202250803)) (node (lf 29663761) (lf 16517131433014) (lf 29663761) (lf 29663761)) (node (lf 64342741) (lf 8177086256685064) (lf 64342741) (lf 64342741))) (node (node (lf 55913093) (lf 27423184948) (lf 17620151607352) (lf 55913093)) (node (lf 8471737907) (lf 14177451154462) (lf 8471737907) (lf 8471737907)) (node (lf 128733) (lf 7473269960645704) (lf 128733) (lf 128733)) (node (lf 199555) (lf 16380497262604) (lf 199555) (lf 199555))) (node (node (lf 5262036981152760836) (lf 17481633430600) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 50690745) (lf 12530045447212) (lf 50690745) (lf 50690745)) (node (lf 64342725) (lf 15349988228134) (lf 64342725) (lf 64342725)) (node (lf 210235) (lf 6486176410133524) (lf 210235) (lf 210235)))) (node (node (node (lf 13491068014725) (lf 211867) (lf 17623904475172) (lf 13491068014725)) (node (lf 45438629) (lf 7190138198191120) (lf 45438629) (lf 45438629)) (node (lf 29717011141) (lf 34124396590) (lf 29717011141) (lf 29717011141)) (node (lf 34288819943) (lf 8383657005292552) (lf 34288819943) (lf 34288819943))) (node (node (lf 4866634042318787590) (lf 22591371304) (lf 8388197054193706) (lf 4866634042318787590)) (node (lf 8201194005) (lf 21221628958) (lf 8201194005) (lf 8201194005)) (node (lf 16520779501712) (lf 8458429970553910) (lf 16520779501712) (lf 16520779501712)) (node (lf 67497705) (lf 16236883745804) (lf 67497705) (lf 67497705))) (node (node (lf 48574089) (lf 13768365740086) (lf 8387374836385852) (lf 48574089)) (node (lf 8740170285) (lf 8456091629279272) (lf 8740170285) (lf 8740170285)) (node (lf 24422989) (lf 17486992439408) (lf 24422989) (lf 24422989)) (node (lf 199949) (lf 34422184972) (lf 199949) (lf 199949))) (node (node (lf 31052354215) (lf 17483244043348) (lf 31052354215) (lf 31052354215)) (node (lf 30789702341) (lf 7050091661656108) (lf 30789702341) (lf 30789702341)) (node (lf 119401) (lf 34415137834) (lf 119401) (lf 119401)) (node (lf 209221) (lf 17620142170132) (lf 209221) (lf 209221)))) (node (node (node (lf 9808646663) (lf 12528860032016) (lf 6909078489036838) (lf 9808646663)) (node (lf 14914706983) (lf 7472300371771408) (lf 14914706983) (lf 14914706983)) (node (lf 11757088458443790) (lf 34124362804) (lf 11757088458443790) (lf 11757088458443790)) (node (lf 25303962931280) (lf 8314937528044552) (lf 25303962931280) (lf 25303962931280))) (node (node (lf 2285640201) (lf 14591657289772) (lf 17617465669682) (lf 2285640201)) (node (lf 24878343831) (lf 6767927609027614) (lf 24878343831) (lf 24878343831)) (node (lf 16797136168084) (lf 26876088378) (lf 16797136168084) (lf 16797136168084)) (node (lf 66975475) (lf 34402748428) (lf 66975475) (lf 66975475))) (node (node (lf 49362068) (lf 27431573562) (lf 8176268870715454) (lf 49362068)) (node (lf 17062723119) (lf 16515252381736) (lf 17062723119) (lf 17062723119)) (node (lf 120549) (lf 28371355660) (lf 120549) (lf 120549)) (node (lf 198949) (lf 7330050785432590) (lf 198949) (lf 198949))) (node (node (lf 14103628297) (lf 7469963909544976) (lf 14103628297) (lf 14103628297)) (node (lf 52792967) (lf 7473266202549292) (lf 52792967) (lf 52792967)) (node (lf 61196969) (lf 14527775154232) (lf 61196969) (lf 61196969)) (node (lf 214359) (lf 6274522567693348) (lf 214359) (lf 214359))))) (node (node (node (node (lf 99973) (lf 207209) (lf 6627328363884580) (lf 99973)) (node (lf 31321313929) (lf 7048713514014736) (lf 31321313929) (lf 31321313929)) (node (lf 28104297097) (lf 14592978742318) (lf 28104297097) (lf 28104297097)) (node (lf 61707947) (lf 16385220598864) (lf 61707947) (lf 61707947))) (node (node (lf 52777609) (lf 26213902366) (lf 6486179362923562) (lf 52777609)) (node (lf 91699) (lf 16512034332688) (lf 91699) (lf 91699)) (node (lf 15187877449) (lf 16520352668724) (lf 15187877449) (lf 15187877449)) (node (lf 65923827) (lf 8175711867140104) (lf 65923827) (lf 65923827))) (node (node (lf 47003283) (lf 42793006) (lf 8316455798995000) (lf 47003283)) (node (lf 8739121705) (lf 8950045889560606) (lf 8739121705) (lf 8739121705)) (node (lf 45653) (lf 7473268886903872) (lf 45653) (lf 45653)) (node (lf 34291441343) (lf 12943973445644) (lf 34291441343) (lf 34291441343))) (node (node (lf 18979) (lf 16518897262656) (lf 17624191786092) (lf 18979)) (node (lf 17480567057566) (lf 14179318127660) (lf 17480567057566) (lf 17480567057566)) (node (lf 28625477) (lf 15349987703844) (lf 28625477) (lf 28625477)) (node (lf 197939) (lf 8390117441460238) (lf 197939) (lf 197939)))) (node (node (node (lf 5511685) (lf 203659) (lf 8598065532402724) (lf 5511685)) (node (lf 88621) (lf 19342583824) (lf 88621) (lf 88621)) (node (lf 54367883) (lf 14183076237358) (lf 54367883) (lf 54367883)) (node (lf 16524545476780) (lf 15961199482888) (lf 16524545476780) (lf 16524545476780))) (node (node (lf 9434636550935556) (lf 26213939230) (lf 8316453919946794) (lf 9434636550935556)) (node (lf 8201201189) (lf 6415396690745374) (lf 8201201189) (lf 8201201189)) (node (lf 28105874065) (lf 7190830493237302) (lf 28105874065) (lf 28105874065)) (node (lf 126707) (lf 17620139024392) (lf 126707) (lf 126707))) (node (node (lf 14429703) (lf 28496930868) (lf 17623909718072) (lf 14429703)) (node (lf 7932237339) (lf 16513913380894) (lf 7932237339) (lf 7932237339)) (node (lf 114331) (lf 17481623730248) (lf 114331) (lf 114331)) (node (lf 203659) (lf 16243326221324) (lf 203659) (lf 203659))) (node (node (lf 5263726381305709572) (lf 16520106008652) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 17618139969720) (lf 7471616935095340) (lf 17618139969720) (lf 17618139969720)) (node (lf 29151847) (lf 14524550246442) (lf 29151847) (lf 29151847)) (node (lf 207165) (lf 8597238751192084) (lf 207165) (lf 207165)))) (node (node (node (lf 10231303) (lf 219519) (lf 17615046595622) (lf 10231303)) (node (lf 49633957) (lf 12526304652304) (lf 49633957) (lf 49633957)) (node (lf 8318658068976836) (lf 14043220831284) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 17487022118118) (lf 6625950216243208) (lf 17487022118118) (lf 17487022118118))) (node (node (lf 21378702983) (lf 23128205356) (lf 17623906048042) (lf 21378702983)) (node (lf 5552520258781471764) (lf 17475986545694) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 124627) (lf 16517134606390) (lf 124627) (lf 124627)) (node (lf 67496633) (lf 11429454825484) (lf 67496633) (lf 67496633))) (node (node (lf 24735459464) (lf 14592999467062) (lf 8388199470112828) (lf 24735459464)) (node (lf 11126791401138220) (lf 12529507523624) (lf 11126791401138220) (lf 11126791401138220)) (node (lf 113365) (lf 14527762571272) (lf 113365) (lf 113365)) (node (lf 197903) (lf 6625951021549582) (lf 197903) (lf 197903))) (node (node (lf 15828072088710) (lf 34134097020) (lf 15828072088710) (lf 15828072088710)) (node (lf 30791801541) (lf 8457466555695148) (lf 30791801541) (lf 30791801541)) (node (lf 12674084653025320) (lf 14525357653042) (lf 12674084653025320) (lf 12674084653025320)) (node (lf 212301) (lf 17624974026772) (lf 212301) (lf 212301)))) (node (node (node (lf 9293624183622660) (lf 13216054804496) (lf 8386822127777830) (lf 9293624183622660)) (node (lf 10633247847107598) (lf 7191375148781584) (lf 10633247847107598) (lf 10633247847107598)) (node (lf 32132931271) (lf 14594320924724) (lf 32132931271) (lf 32132931271)) (node (lf 63299309) (lf 6626362533106696) (lf 63299309) (lf 63299309))) (node (node (lf 10876100105) (lf 23128242220) (lf 8316592432643122) (lf 10876100105)) (node (lf 33201943223) (lf 12528183700510) (lf 33201943223) (lf 33201943223)) (node (lf 45591) (lf 28486707258) (lf 45591) (lf 45591)) (node (lf 13378667733375068) (lf 34403273740) (lf 13378667733375068) (lf 13378667733375068))) (node (node (lf 29577262228) (lf 32255041594) (lf 17623374417982) (lf 29577262228)) (node (lf 17062196791) (lf 6767928951204904) (lf 17062196791) (lf 17062196791)) (node (lf 120551) (lf 67216908) (lf 120551) (lf 120551)) (node (lf 207141) (lf 6697694155796494) (lf 207141) (lf 207141))) (node (node (lf 22726658697) (lf 6063276210278416) (lf 22726658697) (lf 22726658697)) (node (lf 8106588688450694) (lf 8458840945240108) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 32407655081) (lf 16383603694648) (lf 32407655081) (lf 32407655081)) (node (lf 217435) (lf 7330053738222628) (lf 217435) (lf 217435))))) (node (node (node (node (lf 99975) (lf 203117) (lf 8597653215539236) (lf 99975)) (node (lf 14373640747) (lf 8456088408053776) (lf 14373640747) (lf 14373640747)) (node (lf 14320680929416) (lf 25786610734) (lf 14320680929416) (lf 14320680929416)) (node (lf 16806894125) (lf 34421712492) (lf 16806894125) (lf 16806894125))) (node (node (lf 11278859) (lf 26213905438) (lf 17616121390122) (lf 11278859)) (node (lf 5514450355327091730) (lf 11566090571806) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 21273161) (lf 28486707252) (lf 21273161) (lf 21273161)) (node (lf 8813030826419378) (lf 17617454659592) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 18973560415236) (lf 26220194868) (lf 8316593237949496) (lf 18973560415236)) (node (lf 50688695) (lf 8458014432464926) (lf 50688695) (lf 50688695)) (node (lf 47643) (lf 8458843629594688) (lf 47643) (lf 47643)) (node (lf 9024756338244798) (lf 16242520911884) (lf 9024756338244798) (lf 9024756338244798))) (node (node (lf 84643) (lf 17480969944128) (lf 84643) (lf 84643)) (node (lf 17071673) (lf 13217241786412) (lf 17071673) (lf 17071673)) (node (lf 26511909) (lf 16246159497252) (lf 26511909) (lf 26511909)) (node (lf 220469) (lf 6625951826855956) (lf 220469) (lf 220469)))) (node (node (node (lf 18098693) (lf 211325) (lf 8317827504185380) (lf 18098693)) (node (lf 8199099917) (lf 14175560034320) (lf 8199099917) (lf 8199099917)) (node (lf 10891859525) (lf 14596199980078) (lf 10891859525) (lf 10891859525)) (node (lf 16524543891628) (lf 5780013451320328) (lf 16524543891628) (lf 16524543891628))) (node (node (lf 9434640309819908) (lf 13423427475496) (lf 7331428933073962) (lf 9434640309819908)) (node (lf 15717393957) (lf 7189452882466846) (lf 15717393957) (lf 15717393957)) (node (lf 32401365705) (lf 8950049110786102) (lf 32401365705) (lf 32401365705)) (node (lf 66973427) (lf 17624970881032) (lf 66973427) (lf 66973427))) (node (node (lf 93847) (lf 42793012) (lf 8175856285416508) (lf 93847)) (node (lf 5660817894048289818) (lf 11842312230952) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 128715) (lf 14595942033484) (lf 128715) (lf 128715)) (node (lf 220075) (lf 15970863194124) (lf 220075) (lf 220075))) (node (node (lf 15690632610948) (lf 14596229081166) (lf 15690632610948) (lf 15690632610948)) (node (lf 102083) (lf 13217241789484) (lf 102083) (lf 102083)) (node (lf 64869095) (lf 14526160865322) (lf 64869095) (lf 64869095)) (node (lf 217409) (lf 8316176089247764) (lf 217409) (lf 217409)))) (node (node (node (lf 39657095) (lf 11839088903696) (lf 8175028698899494) (lf 39657095)) (node (lf 16243074880676) (lf 14175560037392) (lf 16243074880676) (lf 16243074880676)) (node (lf 16247378252996) (lf 24460160052) (lf 16247378252996) (lf 16247378252996)) (node (lf 17486886587598) (lf 8314800089090056) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 27824823943) (lf 23128208428) (lf 7331017689952306) (lf 27824823943)) (node (lf 8470687271) (lf 13765120649246) (lf 8470687271) (lf 8470687271)) (node (lf 6128983214411523140) (lf 14044563013690) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 34424350904) (lf 12941289080844) (lf 34424350904) (lf 34424350904))) (node (node (lf 15482395) (lf 26220230710) (lf 8389848737566780) (lf 15482395)) (node (lf 8740697655) (lf 16515252378664) (lf 8740697655) (lf 8740697655)) (node (lf 114335) (lf 28362950668) (lf 114335) (lf 114335)) (node (lf 206095) (lf 8385169639098382) (lf 206095) (lf 206095))) (node (node (lf 7661178405) (lf 10877016751120) (lf 7661178405) (lf 7661178405)) (node (lf 8036082504795268) (lf 7472853885685804) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 12674084652486696) (lf 16795918985266) (lf 12674084652486696) (lf 12674084652486696)) (node (lf 201041) (lf 6696460157996068) (lf 201041) (lf 201041)))) (node (node (node (lf 9293627406684676) (lf 14594739316752) (lf 8316590822030374) (lf 9293627406684676)) (node (lf 50682513) (lf 13763255242768) (lf 50682513) (lf 50682513)) (node (lf 32132404879) (lf 14045636759604) (lf 32132404879) (lf 32132404879)) (node (lf 63299281) (lf 6626912288924680) (lf 63299281) (lf 63299281))) (node (node (lf 21242381) (lf 42756142) (lf 8598479728314418) (lf 21242381)) (node (lf 25683644055) (lf 14039999607838) (lf 25683644055) (lf 25683644055)) (node (lf 60951) (lf 34124396602) (lf 60951) (lf 60951)) (node (lf 6849877879488034876) (lf 13079533868044) (lf 6849877879488034876) (lf 6849877879488034876))) (node (node (lf 10066995192540174) (lf 34134096954) (lf 8177094309748804) (lf 10066995192540174)) (node (lf 8470158879) (lf 17477328729128) (lf 8470158879) (lf 8470158879)) (node (lf 124651) (lf 34415123470) (lf 124651) (lf 124651)) (node (lf 202023) (lf 8316450161850382) (lf 202023) (lf 202023))) (node (node (lf 61166247) (lf 11564214669328) (lf 61166247) (lf 61166247)) (node (lf 14112033289) (lf 8953346303516716) (lf 14112033289) (lf 14112033289)) (node (lf 29153899) (lf 16246165788732) (lf 29153899) (lf 29153899)) (node (lf 215393) (lf 8596691142857764) (lf 215393) (lf 215393)))))) (node (node (node (node (node (lf 5639) (lf 197987) (lf 6908391025828900) (lf 5639)) (node (lf 61166245) (lf 11564231970832) (lf 61166245) (lf 61166245)) (node (lf 28104298181) (lf 26862446638) (lf 28104298181) (lf 28104298181)) (node (lf 65919723) (lf 16247776925758) (lf 65919723) (lf 65919723))) (node (node (lf 27022135943) (lf 17480957361168) (lf 8177090283216934) (lf 27022135943)) (node (lf 63263377) (lf 8950868644239376) (lf 63263377) (lf 63263377)) (node (lf 8389164252630158) (lf 17481623703604) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 67494633) (lf 6627324605788168) (lf 67494633) (lf 67494633))) (node (node (lf 54862473) (lf 51147822) (lf 17623371272242) (lf 54862473)) (node (lf 8668024526163094) (lf 17475986551838) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 114375) (lf 13769697693760) (lf 114375) (lf 114375)) (node (lf 26267917802558) (lf 34404324364) (lf 26267917802558) (lf 26267917802558))) (node (node (lf 15281266963598) (lf 14044996081728) (lf 17623379136592) (lf 15281266963598)) (node (lf 34276212407) (lf 8458015774642216) (lf 34276212407) (lf 34276212407)) (node (lf 8530729332999330) (lf 15347303339044) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 203051) (lf 7331837491841038) (lf 203051) (lf 203051)))) (node (node (node (lf 99987) (lf 211313) (lf 8175715625236516) (lf 99987)) (node (lf 5372024291182003210) (lf 19342580752) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 20748875) (lf 34124362798) (lf 20748875) (lf 20748875)) (node (lf 6561611424266754092) (lf 11425696716808) (lf 6561611424266754092) (lf 6561611424266754092))) (node (node (lf 53288587) (lf 14044987168798) (lf 8316179042037802) (lf 53288587)) (node (lf 16654588003474) (lf 7189178004557854) (lf 16654588003474) (lf 16654588003474)) (node (lf 29663817) (lf 13218583966774) (lf 29663817) (lf 29663817)) (node (lf 16807930421) (lf 17617723096072) (lf 16807930421) (lf 16807930421))) (node (node (lf 76421) (lf 26222821428) (lf 8317005554812984) (lf 76421)) (node (lf 50688681) (lf 14040012199966) (lf 50688681) (lf 50688681)) (node (lf 114397) (lf 7262026287585352) (lf 114397) (lf 114397)) (node (lf 34560926401) (lf 14318905096204) (lf 34560926401) (lf 34560926401))) (node (node (lf 7125357093) (lf 16519560749128) (lf 7125357093) (lf 7125357093)) (node (lf 34544647869) (lf 16515789252652) (lf 34544647869) (lf 34544647869)) (node (lf 64346853) (lf 34418280484) (lf 64346853) (lf 64346853)) (node (lf 198969) (lf 17614505004052) (lf 198969) (lf 198969)))) (node (node (node (lf 43330181) (lf 219517) (lf 8600951750447140) (lf 43330181)) (node (lf 14641547789) (lf 12526287350800) (lf 14641547789) (lf 14641547789)) (node (lf 5984586550283113540) (lf 17483234322478) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 17074789935) (lf 7328125834763272) (lf 17074789935) (lf 17074789935))) (node (node (lf 10611334667) (lf 13216730873896) (lf 17618537318442) (lf 10611334667)) (node (lf 7664323093) (lf 8948671500015646) (lf 7664323093) (lf 7664323093)) (node (lf 14390073069712) (lf 7473130105772086) (lf 14390073069712) (lf 14390073069712)) (node (lf 67497717) (lf 12938336279564) (lf 67497717) (lf 67497717))) (node (node (lf 48049799) (lf 26220196918) (lf 7331843665856572) (lf 48049799)) (node (lf 8202775085) (lf 7189454224644136) (lf 8202775085) (lf 8202775085)) (node (lf 47701) (lf 14596210468942) (lf 47701) (lf 47701)) (node (lf 206089) (lf 16798721298444) (lf 206089) (lf 206089))) (node (node (lf 5299825684777029154) (lf 16521179750484) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 5840189336398889988) (lf 16515789255724) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 62770855) (lf 16247771682858) (lf 62770855) (lf 62770855)) (node (lf 200005) (lf 8597925945964564) (lf 200005) (lf 200005)))) (node (node (node (lf 6977933276680327) (lf 26210229264) (lf 8316178505166886) (lf 6977933276680327)) (node (lf 14914706987) (lf 7050087903559696) (lf 14914706987) (lf 14914706987)) (node (lf 10892381711) (lf 28476208180) (lf 10892381711) (lf 10892381711)) (node (lf 15195230801) (lf 6626087655197704) (lf 15195230801) (lf 15195230801))) (node (node (lf 14177456430726) (lf 13770112929836) (lf 8175717504284722) (lf 14177456430726)) (node (lf 5588619561984085014) (lf 21238933534) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 32939281045) (lf 17480549957690) (lf 32939281045) (lf 32939281045)) (node (lf 33356411) (lf 16239836547084) (lf 33356411) (lf 33356411))) (node (node (lf 41760395) (lf 26886311994) (lf 17624179203132) (lf 41760395)) (node (lf 8740695583) (lf 13216704915496) (lf 8740695583) (lf 8740695583)) (node (lf 58983) (lf 29979867148) (lf 58983) (lf 58983)) (node (lf 218399) (lf 8174200843947022) (lf 218399) (lf 218399))) (node (node (lf 14103629321) (lf 7047751441333264) (lf 14103629321) (lf 14103629321)) (node (lf 27038279) (lf 8458291189422124) (lf 27038279) (lf 27038279)) (node (lf 63296229) (lf 15349724510264) (lf 63296229) (lf 63296229)) (node (lf 218453) (lf 8385310030842916) (lf 218453) (lf 218453))))) (node (node (node (node (lf 71301) (lf 199017) (lf 8386134664569892) (lf 71301)) (node (lf 48583305) (lf 6415394811697168) (lf 48583305) (lf 48583305)) (node (lf 28104298121) (lf 34124359726) (lf 28104298121) (lf 28104298121)) (node (lf 62772939) (lf 16246167885892) (lf 62772939) (lf 62772939))) (node (node (lf 44376713) (lf 13423424854046) (lf 17623904999462) (lf 44376713)) (node (lf 32257429648) (lf 8458837187143696) (lf 32257429648) (lf 32257429648)) (node (lf 15187877453) (lf 27412961332) (lf 15187877453) (lf 15187877453)) (node (lf 124531) (lf 6697968228399112) (lf 124531) (lf 124531))) (node (node (lf 40708755) (lf 28496930862) (lf 6697974670850104) (lf 40708755)) (node (lf 8739122741) (lf 7472302250819614) (lf 8739122741) (lf 8739122741)) (node (lf 102039) (lf 8458293873776704) (lf 102039) (lf 102039)) (node (lf 34560931519) (lf 16241715602444) (lf 34560931519) (lf 34560931519))) (node (node (lf 33311) (lf 14594751899712) (lf 17623922301032) (lf 33311)) (node (lf 34141732534) (lf 23099104300) (lf 34141732534) (lf 34141732534)) (node (lf 27576901) (lf 14525085546532) (lf 27576901) (lf 27576901)) (node (lf 216365) (lf 8319473818849294) (lf 216365) (lf 216365)))) (node (node (node (lf 5509637) (lf 219505) (lf 17617461999652) (lf 5509637)) (node (lf 16103487915146) (lf 19359882256) (lf 16103487915146) (lf 16103487915146)) (node (lf 61709003) (lf 16518473613358) (lf 61709003) (lf 61709003)) (node (lf 32408705709) (lf 13074970449928) (lf 32408705709) (lf 32408705709))) (node (node (lf 10339228171) (lf 16514593382430) (lf 6909079025907754) (lf 10339228171)) (node (lf 7664330277) (lf 8948396622106654) (lf 7664330277) (lf 7664330277)) (node (lf 6056784125626454032) (lf 24460162102) (lf 6056784125626454032) (lf 6056784125626454032)) (node (lf 32946899156) (lf 8317823746088968) (lf 32946899156) (lf 32946899156))) (node (node (lf 77335) (lf 27431573556) (lf 8319479455993912) (lf 77335)) (node (lf 8471737899) (lf 8458839066191902) (lf 8471737899) (lf 8471737899)) (node (lf 113307) (lf 8458432386473032) (lf 113307) (lf 113307)) (node (lf 199939) (lf 16792815695884) (lf 199939) (lf 199939))) (node (node (lf 5263726381306497570) (lf 14183643782220) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 34544646841) (lf 7049404466883628) (lf 34544646841) (lf 34544646841)) (node (lf 64342693) (lf 15972892725286) (lf 64342693) (lf 64342693)) (node (lf 212283) (lf 6626913899537428) (lf 212283) (lf 212283)))) (node (node (node (lf 69127) (lf 213375) (lf 17624978221092) (lf 69127)) (node (lf 49633963) (lf 7260506942893072) (lf 49633963) (lf 49633963)) (node (lf 31864494789) (lf 24442858548) (lf 31864494789) (lf 31864494789)) (node (lf 34288819919) (lf 7328538151626760) (lf 34288819919) (lf 34288819919))) (node (node (lf 4866635141830415366) (lf 26216560680) (lf 17620147937322) (lf 4866635141830415366)) (node (lf 15719492133) (lf 13215362735134) (lf 15719492133) (lf 15719492133)) (node (lf 43603) (lf 14180672379958) (lf 43603) (lf 43603)) (node (lf 67497657) (lf 16374323223564) (lf 67497657) (lf 67497657))) (node (node (lf 48573065) (lf 14043243649078) (lf 17618542037052) (lf 48573065)) (node (lf 16794286645) (lf 11842331105320) (lf 16794286645) (lf 16794286645)) (node (lf 32815701) (lf 15346490689544) (lf 32815701) (lf 32815701)) (node (lf 203021) (lf 34423760908) (lf 203021) (lf 203021))) (node (node (lf 31052353159) (lf 17483252431956) (lf 31052353159) (lf 31052353159)) (node (lf 27567426181) (lf 7190829151060012) (lf 27567426181) (lf 27567426181)) (node (lf 15194180169) (lf 34418283562) (lf 15194180169) (lf 15194180169)) (node (lf 211273) (lf 17623363407892) (lf 211273) (lf 211273)))) (node (node (node (lf 9808646661) (lf 13424763366416) (lf 7331290957248550) (lf 9808646661)) (node (lf 14910508559) (lf 8457462797598736) (lf 14910508559) (lf 14910508559)) (node (lf 11759150178276366) (lf 13769684058164) (lf 11759150178276366) (lf 11759150178276366)) (node (lf 25303962406992) (lf 8385306272746504) (lf 25303962406992) (lf 25303962406992))) (node (node (lf 4464141) (lf 14594746656812) (lf 6909217538604082) (lf 4464141)) (node (lf 33200369331) (lf 7049402587835422) (lf 33200369331) (lf 33200369331)) (node (lf 16796195850388) (lf 17481623703610) (lf 16796195850388) (lf 16796195850388)) (node (lf 66975467) (lf 12666678561804) (lf 66975467) (lf 66975467))) (node (node (lf 57750676) (lf 27691621434) (lf 8177093504442430) (lf 57750676)) (node (lf 17062723103) (lf 22581110824) (lf 17062723103) (lf 17062723103)) (node (lf 124645) (lf 28374507532) (lf 124645) (lf 124645)) (node (lf 199973) (lf 8174475721856014) (lf 199973) (lf 199973))) (node (node (lf 14107824649) (lf 8455126335372304) (lf 14107824649) (lf 14107824649)) (node (lf 60661447) (lf 8458428628376620) (lf 60661447) (lf 60661447)) (node (lf 31332864681) (lf 15352408875064) (lf 31332864681) (lf 31332864681)) (node (lf 218455) (lf 6485628801799204) (lf 218455) (lf 218455))))) (node (node (node (node (lf 71303) (lf 209257) (lf 6697697108586532) (lf 71303)) (node (lf 8175441434724488) (lf 7189451003418640) (lf 8175441434724488) (lf 8175441434724488)) (node (lf 31325522569) (lf 16517131430958) (lf 31325522569) (lf 31325522569)) (node (lf 8812479994762410) (lf 34420663912) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 7048438653193348) (lf 12528863702046) (lf 6626916852327466) (lf 7048438653193348)) (node (lf 7933291059) (lf 8953342545420304) (lf 7933291059) (lf 7933291059)) (node (lf 10892382737) (lf 27681397812) (lf 10892382737) (lf 10892382737)) (node (lf 64349875) (lf 8316449356544008) (lf 64349875) (lf 64349875))) (node (node (lf 7400970914441363) (lf 51181614) (lf 8597930777802808) (lf 7400970914441363)) (node (lf 10981929802819624) (lf 7191377027829790) (lf 10981929802819624) (lf 10981929802819624)) (node (lf 23374409) (lf 8458431312731200) (lf 23374409) (lf 23374409)) (node (lf 34290392767) (lf 13081412923404) (lf 34290392767) (lf 34290392767))) (node (node (lf 20003) (lf 25812596800) (lf 17624997095532) (lf 20003)) (node (lf 34141465758) (lf 14591636560940) (lf 34141465758) (lf 34141465758)) (node (lf 28625445) (lf 14527769911332) (lf 28625445) (lf 28625445)) (node (lf 202035) (lf 17623898707982) (lf 202035) (lf 202035)))) (node (node (node (lf 9705989) (lf 215971) (lf 17617730436132) (lf 9705989)) (node (lf 8199099941) (lf 13213483690000) (lf 8199099941) (lf 8199099941)) (node (lf 61707915) (lf 16519547359278) (lf 61707915) (lf 61707915)) (node (lf 8460567284127916) (lf 16236078438408) (lf 8460567284127916) (lf 8460567284127916))) (node (node (lf 4830535838627795972) (lf 17476666063902) (lf 8386822664648746) (lf 4830535838627795972)) (node (lf 8201201173) (lf 11840971626526) (lf 8201201173) (lf 8201201173)) (node (lf 32401366729) (lf 7472305472045110) (lf 32401366729) (lf 32401366729)) (node (lf 130807) (lf 8389841758244872) (lf 130807) (lf 130807))) (node (node (lf 77459) (lf 28505319476) (lf 17624983463992) (lf 77459)) (node (lf 5658706694147429402) (lf 8953344424468510) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 108235) (lf 7473270497516620) (lf 108235) (lf 108235)) (node (lf 206083) (lf 34409577484) (lf 206083) (lf 206083))) (node (node (lf 11842341913732) (lf 27431598156) (lf 11842341913732) (lf 11842341913732)) (node (lf 35395) (lf 8456779360922668) (lf 35395) (lf 35395)) (node (lf 27577895) (lf 14525087119402) (lf 27577895) (lf 27577895)) (node (lf 209815) (lf 17616115622932) (lf 209815) (lf 209815)))) (node (node (node (lf 37556871) (lf 221567) (lf 6486178826052646) (lf 37556871)) (node (lf 62216869) (lf 8949356815739920) (lf 62216869) (lf 62216869)) (node (lf 15146256012484) (lf 14180660309044) (lf 15146256012484) (lf 15146256012484)) (node (lf 16524813913294) (lf 6696318960945160) (lf 16524813913294) (lf 16524813913294))) (node (node (lf 27821153927) (lf 26217572396) (lf 17624979793962) (lf 27821153927)) (node (lf 93751) (lf 12528165349406) (lf 93751) (lf 93751)) (node (lf 108179) (lf 8953347645694006) (lf 108179) (lf 108179)) (node (lf 64344761) (lf 11704333781004) (lf 64344761) (lf 64344761))) (node (node (lf 48311432) (lf 16517144830006) (lf 8599305704218684) (lf 48311432)) (node (lf 50690733) (lf 22563806248) (lf 50690733) (lf 50690733)) (node (lf 113357) (lf 15972884860936) (lf 113357) (lf 113357)) (node (lf 200975) (lf 6696319766251534) (lf 200975) (lf 200975))) (node (node (lf 8104935117636742) (lf 34142485628) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 28642216581) (lf 13217257521196) (lf 28642216581) (lf 28642216581)) (node (lf 6489131342348980264) (lf 15349991373874) (lf 6489131342348980264) (lf 6489131342348980264)) (node (lf 210255) (lf 5992772710976548) (lf 210255) (lf 210255)))) (node (node (node (lf 4758337232222555140) (lf 13426105548816) (lf 8597928361883686) (lf 4758337232222555140)) (node (lf 50682537) (lf 7261743893483536) (lf 50682537) (lf 50682537)) (node (lf 28105870991) (lf 16518473613364) (lf 28105870991) (lf 28105870991)) (node (lf 32409244369) (lf 6907837511914504) (lf 32409244369) (lf 32409244369))) (node (node (lf 21242383) (lf 26217609260) (lf 8386961177345074) (lf 21242383)) (node (lf 24878337687) (lf 8949358694788126) (lf 24878337687) (lf 24878337687)) (node (lf 61011) (lf 17483234322490) (lf 61011) (lf 61011)) (node (lf 13378667733375036) (lf 12254897001484) (lf 13378667733375036) (lf 13378667733375036))) (node (node (lf 57768084) (lf 32263430202) (lf 17623911290942) (lf 57768084)) (node (lf 8471207455) (lf 8949360036965416) (lf 8471207455) (lf 8471207455)) (node (lf 124647) (lf 67223052) (lf 124647) (lf 124647)) (node (lf 208165) (lf 6909075267811342) (lf 208165) (lf 208165))) (node (node (lf 31317118629) (lf 11564211523600) (lf 31317118629) (lf 31317118629)) (node (lf 102985) (lf 14591647066156) (lf 102985) (lf 102985)) (node (lf 61182633) (lf 16795920558136) (lf 61182633) (lf 61182633)) (node (lf 207763) (lf 8174478674646052) (lf 207763) (lf 207763))))) (node (node (node (node (lf 75403) (lf 207213) (lf 17616925126692) (lf 75403)) (node (lf 5370334616419582986) (lf 11839109879824) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 15969948371080) (lf 26862449710) (lf 15969948371080) (lf 15969948371080)) (node (lf 15195216429) (lf 34423809652) (lf 15195216429) (lf 15195216429))) (node (node (lf 11279883) (lf 13216058474526) (lf 6627329169190954) (lf 11279883)) (node (lf 5516420955310679586) (lf 11566092144670) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 15187876425) (lf 17483234322484) (lf 15187876425) (lf 15187876425)) (node (lf 125557) (lf 6909211901459464) (lf 125557) (lf 125557))) (node (node (lf 9716666117399556) (lf 42759220) (lf 8386961982651448) (lf 9716666117399556)) (node (lf 48590505) (lf 13765134290974) (lf 48590505) (lf 48590505)) (node (lf 63051) (lf 14594331420736) (lf 63051) (lf 63051)) (node (lf 9024755801373886) (lf 16792278822924) (lf 9024755801373886) (lf 9024755801373886))) (node (node (lf 85667) (lf 14045667956808) (lf 85667) (lf 85667)) (node (lf 17070649) (lf 13766999697452) (lf 17070649) (lf 17070649)) (node (lf 62247653) (lf 16247770109988) (lf 62247653) (lf 62247653)) (node (lf 210231) (lf 6696320571557908) (lf 210231) (lf 210231)))) (node (node (node (lf 18106885) (lf 212349) (lf 8599302482993188) (lf 18106885)) (node (lf 14645746219) (lf 14587878467600) (lf 14645746219) (lf 14645746219)) (node (lf 14651005509) (lf 16520352668718) (lf 14651005509) (lf 14651005509)) (node (lf 122479) (lf 5850382196022280) (lf 122479) (lf 122479))) (node (node (lf 73231) (lf 22591331368) (lf 8316591358901290) (lf 73231)) (node (lf 15717393941) (lf 7259821627168798) (lf 15717393941) (lf 15717393941)) (node (lf 28105347729) (lf 7191380249055286) (lf 28105347729) (lf 28105347729)) (node (lf 64874167) (lf 11289062546444) (lf 64874167) (lf 64874167))) (node (node (lf 41758355) (lf 51181620) (lf 8316593774820412) (lf 41758355)) (node (lf 96829) (lf 6415398032922664) (lf 96829) (lf 96829)) (node (lf 104091) (lf 8951426453121100) (lf 104091) (lf 104091)) (node (lf 198921) (lf 16245742149644) (lf 198921) (lf 198921))) (node (node (lf 15691169481860) (lf 27691645006) (lf 15691169481860) (lf 15691169481860)) (node (lf 104131) (lf 13766999700524) (lf 104131) (lf 104131)) (node (lf 61198023) (lf 14527771484202) (lf 61198023) (lf 61198023)) (node (lf 219457) (lf 8597651068055572) (lf 219457) (lf 219457)))) (node (node (node (lf 43851399) (lf 11841665259536) (lf 8597241167111206) (lf 43851399)) (node (lf 8468059687) (lf 14587878470672) (lf 8468059687) (lf 8468059687)) (node (lf 16247379040964) (lf 17479207775284) (lf 16247379040964) (lf 16247379040964)) (node (lf 123505) (lf 8385168833792008) (lf 123505) (lf 123505))) (node (node (lf 10877042234502) (lf 26217575468) (lf 8316180115779634) (lf 10877042234502)) (node (lf 8470160935) (lf 14039999604766) (lf 8470160935) (lf 8470160935)) (node (lf 6128138514200037396) (lf 14182002491450) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 33081643192) (lf 13078728558604) (lf 33081643192) (lf 33081643192))) (node (node (lf 81563) (lf 25786610723) (lf 17623373893692) (lf 81563)) (node (lf 8740697647) (lf 22581107752) (lf 8740697647) (lf 8740697647)) (node (lf 47268802640) (lf 29973563404) (lf 47268802640) (lf 47268802640)) (node (lf 198933) (lf 17614234994702) (lf 198933) (lf 198933))) (node (node (lf 5513169417) (lf 10877018323984) (lf 5513169417) (lf 5513169417)) (node (lf 8036632260609156) (lf 8458016311513132) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 63296231) (lf 16797529598002) (lf 63296231) (lf 63296231)) (node (lf 203089) (lf 6907566392101924) (lf 203089) (lf 203089)))) (node (node (node (lf 38081159) (lf 16518884679696) (lf 8386959566732326) (lf 38081159)) (node (lf 63275693) (lf 8950593766330384) (lf 63275693) (lf 63275693)) (node (lf 32132402831) (lf 14183076237364) (lf 32132402831) (lf 32132402831)) (node (lf 63298281) (lf 6697281033626632) (lf 63298281) (lf 63298281))) (node (node (lf 21242377) (lf 51144750) (lf 8388198127935538) (lf 21242377)) (node (lf 33201942183) (lf 14177439085598) (lf 33201942183) (lf 33201942183)) (node (lf 12041175985327126) (lf 7191381591232576) (lf 12041175985327126) (lf 12041175985327126)) (node (lf 13378666925963324) (lf 14316489167884) (lf 13378666925963324) (lf 13378666925963324))) (node (node (lf 25677346447) (lf 34142485562) (lf 17620154753092) (lf 25677346447)) (node (lf 17062194735) (lf 7472303592996904) (lf 17062194735) (lf 17062194735)) (node (lf 120515) (lf 14522665423892) (lf 120515) (lf 120515)) (node (lf 207143) (lf 8386818906552334) (lf 207143) (lf 207143))) (node (node (lf 31321313959) (lf 6766963657297936) (lf 31321313959) (lf 31321313959)) (node (lf 14114132489) (lf 17477865633836) (lf 14114132489) (lf 14114132489)) (node (lf 28628523) (lf 16247776401468) (lf 28628523) (lf 28628523)) (node (lf 217441) (lf 17615046071332) (lf 217441) (lf 217441)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3283a991ec32a0ee84da0e364772aa82e5912c14a117644310885258fdc8b23b6454f0d18d2e1534f973fb8f958eccc161175d672cf8c65758e3e23b65cd70d18ade1535c9f2b78afa31d4ec30f09cd508ee3b20d1822a72d832a08e85ae17485d67509cd6912a4427568b222db83c20d88eda41c8ef20e5838e02a84be1369c8e73ca3f6758423b8ec834608a9cb60ca854a1518d2e08582227599c9e2cd8076169836a3b990463b082398ecc46a91da3b2749647708a9cb61219c6591cc752149646f1f6805191ac13a05d64671db89b61e3645f0d1a45d918c3462ba8afa0eca45f00c8555916c6c21ae95ad915c02e00f83b22bb8555914c222913c346154644b08a9cb601b9c65911ccbe319644336c9d6990fcb422fc643b3388bf190dc0ca0eb64332e48a258e0c0928e0642f34b8549409d06a409642b3028c693a6d0763a664273c38e6a8e94e633988e9a05964230cb85b614f4e5f3978015907cb5631a4f6741a8f650c0c30206f641b3098a85905c76e2cc89b61e463370cea335904c8a62258a853cad0723ca640f29e88b50dec33a2d28379902cb56901c33a0de47c31dd87c1900c0ca28963ff2dd8bf18fec0be0ea63f70528cb58fcc3a20e9802e2ba8465410cb5e0dcc33a0dc4e7739d90418f8d0723bc4efb0ce80962d88379313cb261db807222287923538c4d39ace6a3be4ed74118ed58f6c77a03088fe2e287e98efcc668eecc0e3048a858edcc0a32a63ab0b58a85757cb0e014839e2c38052362828e184437f0ce8b5e34b837e008854d754cef662ad0763c248bf0f8833a41983762b58ada22f5067006801e0ea8aea11750633418c693d3c33a007837d3cbc33a0df4f0730584590dbcf2a41c8f4d08ac36e08aa3da0ac4ea322c8e9531ec33a31e4e731dd80962d887b9396c7760258b621ef4d530ce8b4a0dc48b341c8f050dbc22a0ce808e0db9d5e2d5837d0dbdc6630c808e08aa3da0ce88b273c837e0dba3be2b78b4a2d88b5e0f89d52112888a8ed9d127359d0216d98aa347cd7636f48bf0ea802e11748b31208c32023822a8f69d120ce837e2b78b622d79d52759888a112a3ba5d0444b22f8a5622c422b0ce846a12b84aa1269d5e7499c6673c8bfe04ea3e23479d521dd8b620de83b60f8840610384ee7359d127568b6e08a9c9e1128d521ef823e3964d532c5877626c89ce7598de61628d5241890663988e6a408903a2ec8c4e1fb88761ee4e5b1dd8e5a1f0444b0cc82160889d0219885b61128f0e41a855a3cb8539396c0522ab89c721888b508fc7da210422b7568b1674487762ff9c66749846a08c806a161823e8ea9d0208a88761ee87c227188421f6a37a0ba422b34b813a2ff833205d8e963a88e5a39c8f0640f844a313868a1548d5e638822a2a982e98eadd663799c9e01a813a2ff846a6aaa3aa313a3ef05da3eb40fa3e73fb8ea18eac77621d87c23afcaaa276423f01a877604e8332198821a1128f063968e963af817608f887626c87c1403ce9e3e4d06a3e44d1f719807212b9d5e2228b2a1db84aa749849a73ca3e204e8bfe0cc846a0ce8d1e0de8ade2d79d663798c4e40c903a3968e6a3c18f92112879219889b6740a3b67274d1f719807212b9d5e22284aa1269cf204e846a0ce83e21039cd67568b6e3478e5a8ea4d1f7579c662ca876e04e8bfe0cc9d263c1900e1128ad21988d1e7408552088822a0b663e304e8bfe0cc846a0ce802201580960239d52727876e2ca888a05d8e963a78e5a39a8f063e4844a1e4866226d9d028f09d658f6c4060cea3d2754a3da0dc808e7279c66015801e1db833a2b68b122d58b5e7579d6622289b61e48f9239a8e9e1179cf28f7c13a12081758f6c4068f5c33a0db63d30ce80962d883758f3d03a8f2d06a3b863c72cb80760da446330a815611863c334b85518efe3be727a3c274484060dc836e2b6801e11863c315885967409d662d78d2e15480220df63bf023836e0df84062b78b5e7449d668eec566740a3b708885518ecc75a1ac63af3058c758eace9605d501739a90162b44c7b151854a0088ade0df4c7331c8ada31e63a70cc80aa13083913b1d09a3b141cf29f88ad072c1ca00b81cd8e8c3460b085518e7c0a62db83918e6c1562a163970528c16119639306aa3898e3cd16149638b0af83058dacab28da48132048a256b5cc2232b5ad36b49ad628963871558afa11963831dd89ce2d687c18dfc33a2d8837d307cc1e3068a858dec2c20b180513f1cff62eed0823f14bb72ee8ac22ed63770b381598dcd0823fd4fb721a891139ece7a3ed636f2ac87d22168962241636b1f4890d8d9cd361544cb7308846532cccb62ba8cb18d8c6460ab635f3b3900642a635b05484613eecf8e41d8fb98d5cbfe31163532da8c02324634f18786ba14b85c98d2ca1a04a883d8d1c52e1a085a98d0c76e25389421e2633f3328cc68ad633b0af83098cdc08e0df6333088854d770c32a0d85cb372c806e0189c6172cddc20169cb1) (ReplayFast.packedGroup 6 0x54dc99e1e189b94facdce93c4f3f4268f3d425d6920ac4fd74268fd627f507f35e8d822c34ebf2688ebd3e0cf863e04fb34168fb13b2c70695541a33b281a25a78a96394969a90b909659f967654d831a4fa827a8d8a4fa04882525a2967a5a5a1263538ffa3f2907d59dc2be9565097425967654d50973b281a25a78a9694d96a23738e525a6a42e0c6a4f24fa90964268fc23fca1265a281225a182b1849ca322538abd59dd69e94d96a23739676425909a3f0969e2a5a42e09c82a65a1c25241fa57a59e56832e08bf1068c1a25a1517b02080fe45de37a0b941a390b917645e831e0c895364fa8aba09ca3920a9a38a068a5293b2d68254da42e3b291760c693ea36e8a2235d8d7235a82a60ab967e09480fe59ea3325a583ae5a78d4e89ba12616da2195a0e59e0afa55a59fa42e3b2917609c8dba0a98d6a094968259ea3325a5852e5a78d4e88665a325d890d967d68690ba5363b2831e54da57e966cd7636e5677359967638265970488bf1964ce0a963e5422af56771bf967590bc65290b658b167a0253d1d06e3d1658335c8d6a2c3642f5a1a58290b6587425909a96164ef93b9095961cf721d0657f2ae827295f658394d8aba09c864695fc71e8ce657b353969594dceca35ba5365a18e4a36ea536194968595dcab61c4a33995ccdde3768b0d34ec9aa3768d3995bcb3e2fc49db2688aa6276656b26889d9958caae25a885a22b655f2cf8c69274c9a22745003401900194de5361cc8ab645d917a0c795368e482be09c8306068a52a1ac82d994dc3224fa64ff2f3a4fd90ecb762cfa43941fc23209496962678a2a2704ecb3b2a53654d4ecb95886b641f96a23b2a55e5a18e4a1da968218e967e1b89675958e53654da5629579685959cdd21a28df1958d07e5a88d6e2ad8eca45d8e4a1c4968238d876a34a863a5a7967e59e854a1a4852e872655f41f96a22ad8eca45d917a0c893ea09ca3920afa38a068a52a0b6653741f96a23b28d3e0c7968639296825a786521da967a1c3869294d967d326cc963268b0d41fd07e5a765573218e0d41fcd3e5a0a5565a58dd62a7907e37c869259e655b2ae870a0a283095a4c0fe5a3c1128de507f34f96829559696956968628a8a9e2678dd63b2907e42390824018ff64278fce2af89c226e82325a3953693c967e18ea4f95a3c9162ae82be0b88a562ab968e251878624693ea5a2969206c87d2241655b2a7899e1b1868a939a50e42389e64018fce27082322a7a52e59f831e54d828a19182a5955ceca95596862aa831e54da50b0afa509955caaa2688eca45d917a942825219482c60b082a627582b209d808a01465530af82e58e4c2868e4654f0b381a20c14f4b3e18f49952c69e93965472f88dc1950cff294fd09a425653b35986d2382650b09482e193ccd661c08e093b2d69e19f8d3e3b28aba2ad8ab254d96a25a48a963738df241f908242796821bd8e0e32396753b2ceca5a1a50a90bc31e54d4ecb942953690b96962aa969e59e867e34f917645e968237482ba2a5a53659fa4f25a886f637c907e41e90824268eca3fd909e3f88e0e3828c7e27e89e627b82fa2af8a4a05f88d2245884a242969193cc63a35d8d56392870e3708e3638f8b762a0a4f194dca960ae8dd214b86e694cc6763d6909a41e8df1942c272942652f35986d2943650b34fa33a1ad969e19f8a9694b96861c287125a0967e5a88dd2359a50994bc7321ac64f7359a50d90bd17645ea4f65a1831e0c895364fa82722ae82be8e4a38a068a52a0a982a2191811201489ae90b822d94ac24e0908051949c7d22106523420907d93dd69e5a0867e34fa52293d9535948ca2a3748a9e267865209c82a608c89c2947cfce401908e37c651b14b85a9945c52e19d6513194a5013f2d06e3f2650f373a50b9398e0a941d07e420909d940c2720a963738dc907d93fcd6e2ad8bbe2c38dde3258e3193dc65219f8d3e5a0a4fe5a88d6e93d64ff3748a2a2678a961bd8df241f908e42090064278fce38289c2359823259fa4fb09e82a593dc9b22ad8e4a3708b423578dda1d28e3593cc9a23568c1e2c34ecf4018ecd93bd09a3dc64eb09e8d8618264e73738df121bc86e2a1436301f8361938caaa27564df2a987962754ef303b8ef241c8e7d936cc2232a64d73618e3590dc33e2e4a43591fc33e93585f22898b9291f64d70cf83a690ccd7290c64d32c08aea02c83a9933cb3e31b64cb11a8c6991ec5ba2dca479931cb4e31d64570548a853d9c3469154ee33d98ee1930c73a0bd832592fcaae22b45530d1822215485472be8c6908ec23a0d182b2088854692ec27a8d864b71d886b192ccd6e36f64af30284b992acc02134813e11145570d18555929cb820fea3f9928cd2e9144f0b02a84c20ca8f0a0e48ac22b2835e8fda4893c2c32a3bc8ef641c90763b68f0a0d78ac6922649f33d8e26395649b02e8a25925c222924c346151648f2dd8ca9922c13e1308445921ccf61d58525920cbee36f647f)) (q (ReplayFast.packedGroup 6 0x9b2c11e0ab66c797289b9987cd6699564b72f68b0d8d1c6560aa57ab2d887c108fc2728e24127049823e048812a145577b28882ad55ccfb23ff51c709c82ad470c91a8f1423f5e98a8e28a97ae08f91c292d8bba3fd91c62458abd471d79e5e98a8e28a8be221087d25e8891a2af51c30a8827255c91c22619779470c2a22878be2210423f47091c625e8aae99c8be2093823e8dea61d049c1265e9577b0c69425049d7aa04994262568a8e28a97ae2af8ff62eea52292da6725e78c368d1977a37a66732aba6b1983c27698b634797297ad8cbcc0a31b573b06b81a694aa671049d7aa5ce8126146573b5ea97ae0488a8e28a8abe3fd8faa2eea4b68d182a20ac979e31c8a1e30da60e5ce8dae36c8d4e8cb64b708ca4b58d1c12225f851a1958bee8d166c31c583099afcfb24298e119aee5de37a66b74158cd523ec8fa42966b31ac82ed9abc1ba8e266ab28883099a9c0ae8e266a335b8e559a7ca7a22e669b35d8dc19a5c08a1124f9f94f8f9d9a4c85e2c3668f28f8e0523ecfb2237487330788fa21c668b1f489059a1c18a7c5668321888ad97bc7ca2364fdf2ea8fde40863478d188421e08a1a97b89b999fc08a1ed667b2d38c6941ac28e41a66773f189b999ccaae95882de1e7a37959fcaae59f412725389325e697a20498bee984666f1e1a66b26fa6672eea6633fd8abd997c2be0b74e7b39e905d996c27e01466573738e09994cc36335664f2e68dbd992cb5a1ee664708e855e72d664305f821198fc85a24065e732288e1968cb22770659f0afa4ff2aa82dd08bc27e08b64b797289c139bcc1e32b4ad339b8ad1922cd8638d63f32d187b98dfc0968df63c721388d58e7c0921ee638732186fe38463472fb8845426cdce3b250832d187b141dc7d220d5073020808a275506f02d8a251eac7aa274506b0a08051419cd66967505b391a4fd412c3468e15047187a34540dc5a2979502f2aca5a10d8cb3a0d84f070cf8f05406c3428fc50130d08f05401c32e9224fef12ca4b53fac3ce8e74f870d09065150c32a8f1438b0cb83890cdc336150453f0cd853d14ec33614e43930cb83910e3c32e0e344470cc844510fc33210f44430cc8441113c332113478b1db87891e3c76e1e347931db87910d7c32a0d7436b0ca8369270c99e27049bb26789b90d9c32a0d9435b0ca83593d8cf863d84f3b3e18f39399d006399401741a80153a1d06a3a14fdf41d8fdd397d0763974f8f41d8f8d3b7d0763b74fe741d90353c7d05a3c749ff41b89fd3e9d0823e94fab4208fa93c6d0823c64fdb4268fd93d6d09a3d64f234268f213dbcf6e4124fe33db902d3e6cf6e3e64ebb3fb8eb93a3cfee3a34f574118f553aad0723aa4ad34068ad13f7d0122b44a4b3fa8a493f6cfe22924fa73f98a4927fcfda27f4e673f789fd215cfa62154017399801598ecb6e0e5c32e0e566371168afa115803e91366330afa4fb09c8309938c64693e64ab268a4e1905c07a905644b0cca4a98fec34291263c30cfa3f98e4caba8e4638b2aea3898e5c3428e563670d1a3c13edcab23ed635b0d1a36532dc34232d47b31dd87b11efc7761ef5d030d0a35908bc9ae08b43770ce83750ebc33e0eb43b30cf83b1115c34211543ab0cf83a90e9c33e0e943a30cf83a1275c9a227549df26889dd21cc77e21c47b71dd87b51eec7761ee49072ac89051fac77a1fa44670d08465116c342116445f0d0845d242cab224249032ac8901243cab224349132ac8911390cab63904e332ad8e3138ecab638e5cb708a9cb508ec23a740454b0d185498ccc3468cc43132ae83110c1caba0c1430b2ae830938dcab638d4e3f2ad8e3d34ecd7a34e64a70cfa4a5118c34211848bf12688bd98bc05294a826e0a843172ae83158cecaba8ce662b1f58a25988caae988662708ca619988c2be987c6b20b9661b2ab82dd985c94230da315983e6125e8884220f897e1e0a60e5e766131f48972210660f30da60b213888d981c85a22d66032f88db50c3caba0c365ff2ada5fd5decdd25de65ff0a287168ce65fb28882a597dcab21f48a2597cce023738e5637c8be297bcd3e36f65eb0a982b228880d236f8b9a20265e716585a680a654f2aea54d978c82228965df3f3908d976cd3e37165d72d28bf1974c27a0aa65cf0e1a0f1972cd4e5ce65c72878841970c92620165bf3e087413e8d06e3e865bb09c81220a865b737586ea3598e0996ccd761918dc1935caba1c5a4d526fc99e26f48071f288053c9d05a3c984e996bcd6e36e4e6f0058fee39b65ab0f79cc5969c83a737ca1e0a84fcf4018fcd72fdd6e72f83c27374faf4268fad8ecc3428ec659f1bf85cd95ecdb634ea4fd937c9a293765371e68449415d05a415642f2888db98d8cd722ef8db55a8ca2636d8be21fa45cf0e185cd5a7d05a3c9569b9488f75181c85a2a146031808a2218156971a48df15a4c25293e568b23c81c95a1c1220ab567f8de82dd59ec11203f80513d0c2ba17286763d08f5f4208f5d) (ReplayFast.packedGroup 6 0xe86907a41a955a57c706673545b2ac8aba51695a2061987d615d8560619451a56cbfa31269572ad8abaa55984e1b79599a55cab62ae86c21b195a9a3ccab62aea7a656aa8f260d6353234a351a54c08204b69232e0a921a53c0b20ea694b02c83a1a51c0b2a50cb820ea693f07680a2039693b1fb8989a4ddd62a3e693328c9a05a4acabaa4aa92f1b786d21b195d5a4acab62aea92a65886c257b692b2ad8aba1ae86ce58369279ee8165a48c3aa00e8b0da47e3e6059691b1c086ea57c69172ad8aba60e959e1bd9865a44c0a6a3a690f1b999cda42cb8e0ea44cb132813e11169072ad8aba1b686d61af960da40c0a60e568ff2da8bada3ec0aa137a8e9a3dc0b201468f31b9984da3bd6ae5b086f654e68eb2dc83919e9cab62aea7a5a39ccbea2568e33158b0da37c0aa2db83915c4c9362519711a36cbae3f88f01a35cb8e8f068d301b8359171c586163a059170c5c627e85c1a33c0721e2900e05a68cb0189dc1a31c0ca02f8905a30cb2ea2da3ce31268bf2da8b229fca8b5a2ecc0a2e38ce623c8cada2dc06e77068b320a8e71a2bc0eea2acf9a3a45f5ba2a9f5a166a001a2ac56e15a9f35a29cc8e38348db1f2892623668a3322893223743b32888e3238d8b8e17e83b1697da5e695892669c689fa27858e158a019a27e03615da1bda26c94224c894e6935a5f246893a69768973028c658ddc1b68dd689320b8b4602287bda23ca1e20882a1a22cb3e2d38db5a21ca322498abd051c21e0518051a20ca32a1fca962af672f375a72da1ec932320a87638189e627c8abe55c88d5a1dd0a642a8fb240088d62788abda1cc11209582a1a1bc25293f686b28c894e96468670228b4620b87b9a18c3861bfa0c9a17c252275685b4158ffd82ec6e687d5d071fc9a55732dd060f683c27325d0782e83be7416843a10a04a11c9e4da10c47a11b9dc57fce16277f84867fa5e077819ff277d847676e5ff3120a841781de56814847285a5dcf773847a1219ff1773de0611b9dcda15c4828a96853a14a85685f847a79a685711f849277e685389fa15a1209e45a13c94e24e9369a12d1aa46c852e46e6847798847285d68431239fe1a0fc57a7ea683b891855e81b68373088459a0cc1160418051787c40a8f55def77ba83211d84727876833806848276c5def84c9fda1239deda0be82ea0ca0221659f31a0cc5921639f69a0be1c27d685a6800682b2d583719d9ce3a38f8d8295c4beb2faa765a09ca922af68232a489422af681f2a4893a2af681b06e81b60146817023809627568132b68cada03caaa274680ba028c3a30d9741a02d91e30f9751a01ca3e235680321a80510bbcaaa09682ed9ffe37a91d67fb41f8e3d0b6c2da29782ed9fdcdd237c67f32eba7ef3f88eed0b8c2be2ab82e19facdd696467e7287883d09fc2ca09f83099f8c572172671f9c7878908bc2ca08b67df0af82e19f6cbae9f5c0ee9f4ce8e40a67cf23c8991996c84e23742870a1a6599aaca5e29687129aa871238d67cb3748c3637d67c70b082e19f0cc3a8bb67bf1b884328614f373778e4116ac9c23cd85a99eee3ca3a767b73108df59ecc98621167af023a7ab2d78f2d9e9e79e9e8e7a21c186f257567a356586f6608679f9e686ea1c095999e6c6fa1b886fe583679702487c19e4cf46428a5b5963e58e384678f2a689c1206c81a2894b7f2df8b7a289676f2a389c13b8c35e3b886a9962e76e9e3a58a876678f15c857a817676f827a76e8b4678b2a3895a9646787359a5919e0caba2ad872d9dfc78626f65df977a4e59ded0022af677734ca331700cd2e8cc5ba79dd9c026c8857a6e967779dd9bbe1679b159ddc57215a9b459dcdb4e702856a6f1676f15aa2199dacaae0b94f4b3d290ad3cdcfce3cd651b1a4a5199d9c7d225b88411e8c7a2096a4a99d8c63a35da7419d7cbe220d675b18ea599405c14a014485740588559d5c94e5f1675323c89959d3cc22117641f305a41d9d2cdd61bc8e099d1c78222b6743394a5459cfcc9e240673b35396959cdcb7695c67332dd8b422c3672f1bca5559cae57238c65af392a5ad5a5cdd25a567272fb8dc19c8c70e95c8e359c7cf9a3bb671b2f98dc59c5cb521ee67130b381b60c1670f36a82b11fac7ea289670b3748fd99c1c2664fa8d6627f90a19c0c6763d8cf6242466ff21888b99acc27604b412704982522aaa6b19bec7d224066f709e82ad9bcc2760a8634704182768d166ef04882b199cc84e3f6666f26088b5972ca220a857af195a5fa50957a729f88b55e8cb5a1ef54272f986563704127049a67250997ad5e7ca8e28a893a99b579b06b8051316c85a0938aae95888b631687bd509c2325e697a62a38a2a97289c22ee8ff62af8916254892624e94265e8979e093a6eb2aba562216a6c71ef8b5222d65cb97297a599cc1265e697a62a38a2a5eba6725e7893a1e18abe3fd8bba9b166e7391a6e335b8dc19b7c6569b6c11e0ac66d730c88b99b4c272953a39294a66cf35b8e31))) (q (q (ReplayFast.packedGroup 6 0x3048c65ac3caea3196b0b374925dac1cde68c76b0334a8de16cddb361bd87025236aff1c3a489a27c4ae31c428318086120a0a44d7d0e89e7de9f421579f65abecade2be8c65abdc84e2468c8ea1d8e11abccc8e062a659abbc91aa096aeb2d58f2d5e6c1a65e66ae72d7a405ab8e44e9626adf1f88911ab6caaa2a16ad72ac87d2a836acb9ed869610caac99edcdd29ed6ad334fa675ab3c93a2519495ab2cf6219e67b71a5a7b5ab1c17ea6e6ac337589469646abf9b4a5b9aaecc8ea1d6ab706ca389aaccdce9646aaf2d4a7959e9c7d29e96aab0fd80b204b667724e878699d8abdaa9c90a24487d22666aa3a258f363196a9f24e94f5aa6cd3ea876a971a3aa9310c8679aa3c1022106a8b1bda7e9aa1d0720a8696f1b386c2658692fa4ba96e5836a83322aa7a39e8cd5a9fc94a322aa7a39e8a45a9ecc8a9966a77092825a0146a730b182e584ce13285fa1ea198a27d84cea7285a865a84c6a73199865e8746a6f1de89a62896a6b30f8cd5a99e85e992aa1da98ca5a2a082dda97dd4e8ba83da81b6a5b0b1886a0566a570d1833e1836a5328189aaa93e44e183696f1b0a96da92c84220eaa472d187c1a90c32251f6a3f0c7aa3b0c893e1a8dc3220c793d9a8cc3220c793bd03ed09e3d7867503dc0f600080f99c2c2ba9c26873a17aa1ea1ca649a8bc27a047863e0ab6a2b44b91320146a2709d810a0a86a2309482dda87c2523af69bb25ca6899dfca9a9df696f1ae86c657b69230cfa921a30c48ea3067cb2a8a7c9a46c14a11548732958871a45cc16a6e689b1b4a9199e8e96ea455a5fa269a5d8e1cd668e145c716585c59e7e7a2380a79d99bcaae99b687b2ada879994ca8e99446732d68671a86cdce94e43b303183b18ddc86a8dd5e1f0219e1d9a0caae9a066c30a2a6c10d8c32a0d84f071288f05a85c4a24046807320a8063836803243890a1f8a801a84e1262538ffe38ed0563374d833608d7a95c8c9a38e6a0f2688a25235c9261f288d5a80ca8621cc14e21c69fb09c82ae9539679a77c84e236687b269877a35b8a25965cdd6a1e5bb71a2a7c9490c776a178b062bc8ae235792429bba6da6ed82a62fc8a2236f5c3770da596162859e80d659788aa2c6164a0514dbe9fa47b936e30f93a570de26682585828b15bb73949d6d6cfc52ea0b52431dda85e00a877e2bf8b06269804e0118ae2913aa0211a845e3cb9242a788de2a778c7696586a6144aa0aa838a86a7e9bb66cf857a70d6a0f0b59e05a82c2d278169ef0478bf1965e9e208c93964eb92f6965936da77cafe2b8a9de9478c69965ca8e5e79356a73a9d625c93a6a7b9381947c7761df8aae26088ad497cd4e9475243a80846a1dda85e490926e49f8696374a59649f8a9e2bf8ae23948c6a49da9dea028a2a4978df6250aa079de908d965c6523718dba288a5960ab651f94789c1a80c4fa08c8776a1791de46f91ae47ba9ff2a38a2a35389c23f290865a54dff2a88dfe19f82d9a7ee9fa30d8c4247969fb4da8c3a47569df2aba9dda7de85e2c18ae235769f328aa785a7bc84ea1e685f2aaa85d7f3e5229395d6f90b82a572fdd6e72f83ce0f69fcda7ac65235b8e4a37069e725fa9cd9ade6b642969e3194a5ad4bdcdd637392f5a77c7761df88b9a76e82e7df855e7d1611732a8911822c40a0dd52333228c8248c5d6f75ba1160efa089a75c986a7369d315a9cc9a10c7761de883d7fce8427fc65971098af22b8851296569c70d29e061229dcd4d7cd86a7153474d7891a24e93454d7d35e249933da73c7761de812220e673f25d877e1dea73d9d7c7761dea75da72c9a61de8d76a71c27a28969c319482a5a6fc31a43b69bb1288c6da63cf2e13ba405a3cd30e1e1931d9e9c1a621a89059aece469b3665328a8abd92dca9e9ae89c1291c94a99449cf25b907519cc9ce1ef466f19c8a4619b4bcb2f2a4b5306cb763068b0d37bcdee28d8dfd703c14a9d35b8f1c086f65d65b3753286e652b522f2ad8aba9e9a8f26cda79a1bb996148ad22a48b8b0d6d7cb820f88b4a0dd801a0ea5b372ad8abaa3ca79a9e995ed6c1c456116801e6e35ae706296596afc7be22b5aafa639ace6af848a6b95aa330b8b0d3fac32e3fa5a9f6a89b066cd83ce6a75aa36d79aa20f09aad6d7c3be0f69b5d6e7e7ee2ea5b8f2b683756b4ca0e2848a167039ad16b1db8e6b184766b95b8f11c848e6e35b0f6af9b0e1209b3d6bbdb9e11c9aeda6dc5e2a6ccb820e969af2f98e55a6acb4a106a9a70218375a63e98e12384866ff69a33baa99f3a380e5a66c0eea65ce8e3ba69932ba8c6da63db221249b3d703c48e703698b2848ab63958d0e36f69872ad8d1639569832ad8d06395697f3a8a449a5ee9260da692b2ad8abaa4aa97aa46a90fa439629a5ee92a2ad8aba576997aa5dc6f665369732ff8445a5bcabaa41a96e1c186f257c696f2ad8aba58a86ee673696b6189a4a3239a31a59c31a589696332098813dacb8e0e946ab1aa81668f98f69a55c0be) (ReplayFast.packedGroup 6 0x219c86624466bf247a6bdb50e49292582260a86d3f222a8c1b4ec692497554f556955630d954db4de9960d86d330528465b4be8aa1e26d2b42390029946d2709ca575051c6520ab82a602b808205141ab06a91fe47e8051b48c0860de6a87831a0a211e9ddd3c9d0a60e18f25095c256aa16d1f34b8549ae4c2ba09986e60be49672ab885a259ab91b46c0a201681da03b6d172c58b6e1ff8cce2eb622f2c78fea1e28f8e3bd61c388ba0228758582870622fb45a05a157a22db45c55a15aa039b44d5ee0c694adb1bc2b20ab824e2828a1609dac6db43c31a52950ff43f831a4586c9f0ceac9ea636d0b1a3852e0d3a005b41ecce1cb5bc3b239bc1b40c24e0b648df3eba53e2376cff18d9691b3ee6329f787469406cf70e184e9b3cc02e0ea49d72758d5d7cddf3615fa0390c3c2be0c36cef3098459b3acd2aac98d5d41dc96241d66732a4a671b39c9a2b396ad797daad6b39c9aa3576ce33618e41237c8e223789f29a36cdf28783057dfc6365a14e5f1789f7d057c76e3bd8efe3e38e5e3a3878a05780edb36c05a2c5888ab35c7fa1e25f7f0f983a17dcdf727df859e7cd6cd31948dc1b33c65209ea4ba9388d7696ca75a928a947109a9461836ccb35b8e465096cc70c78125b30c2aeb2fc0b20fd83a9b2ec31a505572b06c9729b10c28e18252934a4ab1b09eab1335d8646a956a7b2f58bc695c696f2a5abc11eacd5a1ea692f247aa79a41e96ea4b487329f88719dbca2a9db67a328aac419dfc896ac4646328ba77d8d8e9069e84c2b30aab193d9c5f63d9a46211956a38d896a1316c96a3166cb70bba7fd9c8cd869c85bb72a89bb5b2cebe622b6caf34b8d5db2ac91622d6ca70fe8525991e89202287be2d68dbd744e6467446ca32d78d5da84cba2a846ba3353aba1497ca9628a925d7f3dfce3fd6c9f00a8b0db26cb4e3576c9737a858a37d6c933738df5b23c9ae26a855594dc97e94d6c8b38489f2a016c87950a8a5b1cc7de2416c27216aaddb02ec26b029a09b09c94eb0965f397ca5459e9ca2ab1c4bd325ca7a52f0cbd22f06c830769d4db1fc6ee6534bc32f08b0db1ec982ae56c772a58df5b1ccd3e9db6c6f8de8a85b1ac9366806c5bb1694ce2569a09b19c8ba112885a2656c637ffa09a1209dd9b17c68e6726c5b254894e5376c572a5a4e5b14cb5a22e6c4f24c99bdb12c85a2426c478dc8df5b10ca8e26e6bc33748c3aaf046072ac8605b0fc6ee1b99449b0ec19254668afa2b8789b0dcf8e4086c3321689629be6c2f361870e38f6c0b253ac09b0ad572a215d5b756a0760efa10db03ec0e4276c2724c9a01b08ca7e0b766bf320a6be8f1635f8d782f9abdca92abd6c1f09482b1b06c78208c89bdb05d9c21b9996d360cd8238d6c13253894267f6c0f3d78679b02c92668b639b2d487c1740dd028e66c0729f988119cc09219c6bb71b3abb5648d9225e7993d992cf6e3c0656b275a64a95a51c33eb91c1b00c08e8f566eb25aa6e9affeb7a069a36dafecede0d9696f1b7a96dafde85a3366bf3023aae5173c2661be85cdafbcb522d389d1afac92a1f28e7b0648c8a39e6be72d48c69af8c71a38d58671bb9865698caea31a5a5b696894e2499a89696da6224c9a596afcaae98682b24258a7e0448ae66af6bd30ae8dd2af45097425a619af7c92669b67474008fce2af89ba245a745af6ca9e4976bd729f82e5af4c6ee10c869630e867a3d88df5af3d002a216bcb2c08c69af1cefa22e65e71f2a5e5ae8c6a6ae86bc31a58df5926c0c29266a8f91baa8dad9c91a66f4cd34158cd19b1c97e21059e70188365676d9daad999e5620e6c622b418762081865176bbf2608449aeee3ea3126bb71b59821aecc85a25a88b5aebcb220da4dff9488dfdaeacc4230d976dae9cb3a0da6ba330e8dedae7c0be06f6b9b1e5a85d9bce86e094a85e0b182c21eb805259ea6f1271caae048897e08484b227181d1a88caa6a886b971acab9331788b539eccda39e88e123ac8ea289488f2a88df628f888d8f6e3da2896b8f1b086ce6276b8ba17aa66094808a0ac69771c0a975ae1c68a51a4beb04a8be998acd8a98a6b832d487b1addc2521e8aa26a178776add6b7f5a68741adec7d225caa49adde37aa1b6b731c8ab6f87d9f9615da06d3e9c84a3e94f7b39a8e9d3c7cf1e3de45db1768a2591bc77a91b6b6b3a68e81ad9c78667a6b633618e31ad7c0929c56b5b3738dd2673639b8e684559edcaa29ed4ef33fa80a63bc6b573a380edab2cdd22a8aac9ad4c91e064aa79ad3ccb6ac6ab4b0b18a85292cfb22926b478279faa15da219ad0e22e166a0397d6df5a80aa1b215d9f719c0e7025a56b3f9f982a1ac3cad6ac3486b1df886a94a61172bc877a2bf877e8456b3b1288c71acdc0ae06f4d7f184860235fa44d5eac0965ea6b331ed80920b66b2f3058465acac08e9016aeb023aae9ac9cada2b78de1ac8c7e22896b1f0e883a6031a431ac6c1561196b171ab8c7138ece3a42263f3209a3f1ac4cb52)) (q (ReplayFast.packedGroup 6 0x194ac6dac2d2ae4ac8aae6568652ac28a7e2a082c20b1967ab1b6b0b6688a2a2a398b60b982de19f8232ac299a9b95caae0afa6d20b76e539bcab76a996e4f23c8cb1b92caaeaf588b9b91ee461bb86f25576e4755187065be482328988220ab6e434fb831a98c9539b8fee3e1bc87061bf954659d96e5b8fd6c250496fa0c686e255796765bb6e3b0d1833e1806cd72c7acd5b8dcace0e56e3307c8165b5ccb7230084c6b5c6e2f8f888b28e98aca4016e2b2838a1e2808b7e10988222fc5f131088bf17c3df0e7f083ce7565f0f0d283da7565c8f7c49c8e1fe9f0d862e18a1fe9cf172cc06672c6e27b6d8d19b88e2ce85d84c683c436f159836db2bcd76191a5b236e8b42b2b6e1f04a82adb86cc8a13a6e17a1e93399abc2769ab6e131e18a2e2a68abe5e78ffa08c8fa297a6e0f157a211b82c03601081c5b81ee06573868a56c6e071a0869e5826e039ee8175b7fcea21116dfb0a8841e0a96b7fadf9bb5b7dc4260ac6df31b9a6c1b7bc0b2a546deb218a529b79c232af66de3572960614b95e5b77c24e0b76ddb05381c5aedebb6b7595d61af9595b75c6ba1b29599403d00e05d6dd31fea8cd4d7cab64d7506f09d906daedc6c2aed6dcf04d81dea5e6dcb222a8cda5ec48e2cba979698cad669859e72cd99e5609d83a56786e66096dafb41a38a1c66d0709e82721c66b433458521ac1eceea0d8e31aa5cd762896a93aa4a33e8a88cc28a96a938aaa2ba333a2c1a50c74a0b6679388ca05e0eea0f19c9ccf2b6d672309482d98c9eb068c95f730f483c67ed50377dc9036ad06003167a0019c0c57287065579558566164a005955e02a15ea1b191fc40e354635b1c38d8693aa35a38d5d63b348b42a7848ff23f81c96f3c6569c9436f18c836e3485bcb018a9027589dc1549c4aa7875523ac785ee91f551f2cb848ea2d48fb323818a23e8e0553ccfae94fa3c627c8e05536c63a35d860952fc27a182547f2b58b82515cd5e36f45cf18885cd50dc3faa5053db28c893a9ed90af8dca8250ebd4be42b94da51f93da18e94f2547a70254995221a494561bca72e42783ae3d79435051c1460c454f342b94da39493da35d863a09e8dbab3494262ef8bce3578d2e18394a30ea80b292e53db52893da9559455528d4a251f94be1b982ba52f90ae536a7025498dd603e94be1a4952114ae79217243af51f94be95593da1bb95221a48dd20ae90ae536a7025498a9603e94a209e83ae42790fa54794f2b41a2890ebcd761a48dd23d7a52219da4e614a857a1598d3e182860e80aa2326f29bce36f83ee0eb40fb14b80fa96d655751f94be42b94da09c967698ca57652886b6549852e96d952242786923d7a55619482a692587568765c13704ab1e84165f33748696aa4655719f9435544c74a1d8875a89154f342b8e52536543742b94da1ab94be50d947e374aa9610c82ba19b93da14badad43ecdce95550f7323884ea1da8a542bd52252fa72250195262a5831e4f6828a8e2868a51586da42b951e373873243e90f635d8646938a4ba093824202b805206d9512a29909e42aa522400a5f2a2194f1b71c9f22396dc303283a9b6dd05a376a6b99c8d47e528861e1ae868a5019526961a61d9c0d0fa43da9ea392a9e22d0a702528a7222bb8d5d9c0ed264f694bea7895222a586e60ae8d3e9b0947d94ccdd294c66c3374852e1a4a701501ea360afa6329b086b652f94a2515947e548861e14b868235badc2547acca5018386b6d8741b70ca96187852e1a087423dc8f763df8f3e94890021709696849838634f94f2501a483195a481b6dcf723cf85c142bd522b6d94a21b490adb6fc8de3fc50af528a61e42b8f8251fadbb1a7861e1d06db71cc8e0232f8e565488d7651594be1918dba9cb868a34f909e948ac55b6cc27604282adb6bd67652864ef93ba5b5b6ae2ca817847685d6da741ca569b68cb3e3716673246a82699c8ff1909e4264014e3f35b8e3d900ce2632c43af2e08d9a0eb85fa90083a9b67cb828f05aa326989aa29b8a726a86d9b2d187bd132cbfe1326d9721f87f61e26d9311a8c6db63ccc6234895db62c5ee0eb69372ba8bf198ac27a98a43af90d83ae0318a25150c5a615061d7a4d8365816c02e007812d7dac29e0b65e078169e06875859e15a9f69816ed8ab63a05a15fa005b63c56e168a021b62df327ce85727d161d77819f5e15e9f8d781c5a616685768755dcf7819dce124847e76b6d87331a959348cd220cd6d832cd85a601d8365b4dc066b4d80edb5fc13e912819e3ae8f11b5ecb220d96d770ee8365b5cc3920038445b5bca820c56d6b91b80520428839b59c6ae9546d6306d8aaeb57e52ab3e6c8b94f8fae32088de0bdac89aa0cc36aa069fb09c82aea7e82060b28305b56c0aea5466b30a9a6b20ac6d57adda6f2a1c6d53534831e4f45f837e0858e15da1c57e0df821579f6db53ea3256d831a51b6d4bb52ad4e7d2856e8096d4f166856a7db6d4b8179f9215da1d9b51dd3a1fea29d) (ReplayFast.packedGroup 6 0xa7390d551ece025018af60cf833a2c090d249c812214391fa32e91823238be272f526f499998608c82728e2817e98c86b69b4944651d8c8e49f878226f8fc23eba53e3838e1228fadc5237d26223682728e2817e0c892669948ff22378c8e51191fa47faabe6035267661825249b926a9b483ad498d9865019266498a6d251e99ae6449406636993266182526498a8e28aa6321ad967662b98ca359a7e9644d40663699326619266498a6d251e82526498a8e28a88da63f82322458946644927e1e089be3f0a53e0c898e659d98ae96d98c9636d4066619266498a6d251e98da98c527f090824e9a0ad69236d986501a6322369266498a6d251e927e64c98db1c499ad633c6560ab527f50188da6619266498a6d251e895209499262a38a3298c86b664b8dce9648d6662b83221c298e5496cd6e95e523b3fc8ff63c88bba13aa76e31f8d3e8f648db6618252664823209ca38a05fa6321ada8863fc8f5a3eba53e2368a4228f923a95d925a652a8a6606525b59da66264898da607a78e97c975548ec2728e2817e6618252664a8863fc8fae236884a28f87ca24988e2a778ff69488bba94f8a3298c86b62ae925a633928649fa61ea729239633ca326618252664a8863fd8bba94882728e2817e3fc8faea7787ca24988e22368a3e212925a1fb82329768d3e27098ce64e6663987a8a660065db661824e09ca38a98c871eac4a6d21918d7692e8dba36f80aea6b812d496d986094999208c940609ca38a0afa87a97698ce34fa662b8291fa4968c8a2aba76ab1e9271998c272a1e99869b4a661633c9c237c98ea1a298cd998e6629a39809998cc7e322a3da63b832252063db35ba3d9976cc7e606927a64e8c8a35ba76e6508d3e8f6ce46b6d8db5661c272a70998563ed256494891a24d98fab959471664ca8e8f65987501a662664998566bc322639599309ca38a0a880ae501a6620af82de2ab8a520a98656071a05a938a956976999266b82722ae8d6e289881e1498e460c894664fc944651d8386246a1119a3c322511666309c82a2080a389664c2720a98656938a38aa55a5da0a894060af8aba63d98a260296ce0e1a66209c82a28e282be986a5ba081a87263898de99f98ea2469991998cd6e60280ae05f81c651b82de81689362948aae28998e263c881ea9fa11239198ed976e4e298c8e021c75987639832251e597394aa9c1656d27a49fa529501d9725018e0209ca63265682a6194871d656d40609ca38a06c81b69aba6321ad8232094a6629a3995a47e926a6618a8e28a865248f8dd69d2a592427895a2548bba49c92529db8e522f8a5d9656e68e9ab82728e281b606ca662094940698c86b694a926e28a8a8e656a592245895a25492769d792559a3d97250182728e281b69ab8aba3588d66a9b923694a666343590d294a665b0afa6198f6ca9664e595b5018dce656619b2eea7a1668caaa094acf965cc2728e281b265c99a265c82728e281b206da6ae938a52a0c890d5842c32251c597398c870a09ca38a06da6ae493924a94aa4e1501d40609ca38a06c997206da6ae95d928266ae52a944540766a940609ca38a06c997206da6ae63d924a94a82a20468d6e01489ae97d59ab50187d209ca38a06c997206da6ae2ae99aa94a82a2046805226b8a2635b99af0c8948966ac2728e281b2668c322434599b18686260ab812a460540709ca38a06c997298c94064a090d21c499870c8924965ce6324a190d61c48322493540709ca38a06c81b69aba6320afa52a65c871297f82a666182a236a8db21958e46a87a9560b78aae266940660298de62896ce63bac5a0e18ba2843540709ca38a06c899a9ab812e022a5fea558322501946651c94464fc948251d838625399931e1a109661c2728e282be2ae8d6ea9882de9b38a528f6597398c82728e281b25228322a5098f5656cdd663558b735d860d60be8863238ff23eba53e235e68e235576f2fb8841579c95296454a72df8bf14acc6daabd52af66a98b619a99724ab92b22a5831e0c895e652982beaafae56a1b998666499a228c8d4e99d50f72b58b763578db5292ca9224690f519aed0e668976e664a662529866a661831a579a51208c979d19aed0e5dba662aea95e609ca576944982e65699ae37582728e2817e66494a625199a22a6899e4ab92b2925ad6606d814a666899232c884e323a19a996a1fe19a8a49b59c242093a52a91ba6ae0428992a926d0f99894a60948aaab43576f99894a62ab976e094ad0fb3e831a579576f668976e579abab998ad0d5dbe78e5db99a9ac2c75685d678f2abad655dbe632656827295d99ae375976e1a598b649782321d282e1998d2ae4aca6629bcab09998d992194abaa62d8aaa66a99a235399a228a99922a4a67666181225a1a6ee2878232093a78ea928bba245a661b97c26e0a96e5b98382adaead8b6b9682e60b7a86e19f86ae08c99a265699aaaea8a9a3748d4e37e908e3f3a76db96d2ae4ac8a7e2a082c20b1967a)))) (q (q (ReplayFast.packedGroup 6 0xafa76948ec51215481a209c86525a1ad26a7085ae925923a47c91f65e597fa5d5a9fa933523b09c9686359aa42373926a479923a473526b09c9686359a6d237391e2472923b2a5a86947bc27249b51eb1bfaaf53c8c842211879e91b455347b91ea154943e3c88a2a2a3923a562827249a977253681265e4a38a98ca5761ad97fe3598dd696489365f8a6ae06d9971536c5520c8943d49ac55250f926a0c8812549ad23a59d958948ec552a1c4f23154943ea3697ee316c252967455349a81265cc97723c8855234f97325dc827a49a812618d8c5a3fd8bba48ea76d316ebfe5f0855234f8a322a3a6765f489b249a81265cc977218d91eea21a65284997e224597f63169abd48ec2320a9455349a81265cc97721548f23b3f97ed154d26a04997325dc8636aff97c215497d224eae11154c9b249a81265cc9772aff91ee47a8aae09e863692ea4e235da75a03f81123c8824245e8dbe1d3923a5368b3e1545733aff97c2b7a958a49a812647b91ea194ae1a5fb8a8e5e486e65cca9e25ff8d66375a86a666573349a8126aff97c219491ea47bae1a5fbaad25f48a8e16b8d3eb4797323f08ff29e8a8861e0a5625f8573349a812619497925d4a53e96d97fe1418e4a068a0ae5cc6ad32a38a3224eaad2b846e1b9bcab89affd26a049865249a8126048ae1a08c91eaadd97eeb98adea56291ee5deae5aaff97e29d097f624ca6523fc8ff62eea76e34fa9e2b2297fdb99c6369bd6e1b048926ab868125b98c12249a8126093ae1b19482b1b7ad26a049827247b91ea9b4a9c1b71c0928fc526b1cc86b247a91ee0c7926a5626db704a98cdb5ac2721c78309b59e8169ea6d0f9149c0235a8db9239cc8e2396cd7053ab35b21c27ab1ee4a21836c3709ea94e0ab6bab09d82adac4cd722ef8dc113ac3861bf8c8e06284e9a9fc2320b66a673cfa34da90c6fe1ba9725a6bc136b8c4d8b2bb8d8a9d5e44e18257fb9d597f9a50c31a50668db0c69589a1cc31a50f6737019acd59a3c7121da666335baa7a37065db7dc9ccd82bc5ae0e1862214ba08a82b657b2eea76d933c52e188a1b9920caae919c97e22d63a335b8e3e9cd8e35842cd6eb6d8dc1822cab63daab1e741ca729b35cbf1788f6966bc0921ed599b14497f5661c296289595b25ba6f964fc886a304f4314b8f4164cc92624697b1649cb3e3388c69648c8827414d231598d21644c1963ae8efd643ec362e959033028cea31b58fb2099f112edccce1ff83de2ed58db2da8bae407a3e21318fe962fe5fa37058b30f38b6e1fe80662caa22e3fa8c3ea3658af3f88bad01ec07a91958a70298b6e0f38395627ea1ea24581320a92655a0c3fa5a058033e68e9203c56d733fa4cd51ec0868225473914a3a20b75407022a7154a1ca1a36d52830168882b35527f36d8d7635a855549bc11e633526b9b482d9499ea661ed52630b6aa621d78e35494c286289523b2ab8052b66a6fd3c8c0fe0448aae260967eb7a9881237cd7696ca43e36e48db18d8d8618444e71f2892e23841ab66188da499923a06a98de494a6d284241ab48e926666181aa60291fa9b4a68d06ad23a06aa5fe4999262661825250182728e2817e98c86b62378036010924a49aae0a48d9686666995a48d923e1a28656460838649b87429948f7224c8f223cf927213985c21408432a12523b06a88fb09ca879237d26666182529b488dea9098e9237d9869b481aa97f9266498823209ca38a05fa6321ad8a2a2a388de23e946a51992822458932246948251d927e1e089be3f08fd23c88f3e3e0928648e93f14a1ecca06a528306aa5fe661a6d2237946651a926623e823209ca38a05fa6321ada6523fd8bba9db8d3e35b926e92093f149bd00a3e08ff23cf8f2248ec3861898742139866217048df06aa5fe499827298c86b68e2817e49889369948322628998608c8ff62eea76e34f8d6e237a4825b348df3fc8f220e1ae1a48e98ed06ad26606a98f60c888dd499c1aa49888da661825208c82728e2817e98c86b659da57662f993e64388de6078a2a2a389362af8ff23fd8f222eea76e34f86520ab812a5b88386b8699463948be237148fb661924a493a6d251b48df66192864a0a6d252241ab498998609482728e2817e23781aa24d88fa63a980a495cc8e382edbe99448fb49881aa24d88da661825298c86b659d88fa38299026298a2a2a3a785382e63259d926206a998609486b609ca38a19482ae04a88fa6648e0923eca3e37598066278d6623e4e0b24d817e38289e63598abeb219801382c9369648e0a28a90a662c98125b5969e323acf523ec93632388fa3848a36a1d41ab23788da09c81aa434924a49486525a141ab236998606a92569b4947106ac8de06a998609c96869b4865249341ab23781aa4998a8e28a926298c86b651b9676519946a3598dd6abda592245926d06ad986090824e09ca38a06aa6d251141ab01181aa43548df49888da237891624c891a24d98fa4998a2a2a3947a49bd26e) (ReplayFast.packedGroup 6 0x43e4e072868841329c6524714c838c3a316330a319213ca9e1a79345013ce06213804e23e92fd213d0f24398ca644e804e2138c82323920d320c9f24ac920d213d0f2013891a4b28c824bd884d320cc8214492ed27cc91a2a489e627c8abe55ca3c544ec04e4b64e070138ca644e831e458484f2a4884ea1d94f23818ff22798abd445c32245048d735988d5439d116329c04e4398ca60c691394a3c97a9d748d732088d5445c04e43c9116458d8424b2511794792eea7992d22498776a1792e69948ff294f8fae1f291164a391624bf88fa0c79139458c6d2a01511794792eea7992d22498776a1792e69948ff22a389a61de986e4d79116b2292fd445c7761dfa9e6a72a4baa8b914a29380d24458a32249a88622b8ffa2608fa24588ba2201597394faa19625cff6abb58931c4a4f9623c6368d6588b105ab29621c2725a153838269e9611ca1a9493c31e0c890b5453c31e45352331c5a4d60a2ad6d19ad67619a515b28aa67544ad88ea0b856615e9f3543fc71e8ce50d72498e092bce9c677341c383f85b688f404f45686520138b0607085ae155924e1dd802a2bf8ae2a178af21ab8f2e357a9e23788ca648c90fe6129b3e43550ff0138b0616b85562848dba1d390d614b9bad329c2724e04af3456924e0708ca644a90fe194804e2c185ae1558af20a4987e4e090d614b94552bccafe2bc915a49381c244a86520138b0616b85562b891c6435852eb27945787092a6800a5554a9e1c2162a55544ac776a7d50ff1dda85e1948b062b8a5020ac987e357804e2c185ae1559e06435d0d60c69129329c776a17915a1948b062b88ca62889455329cafe456a9ea2bc924e07092a63298776a1786520138b0616b855643c8ae2a7093821cb8de23578dbe284984a43f92331b986ea45c50ff2bf804611990fe48ca18287b86628a0584b1df89a6516c2d28ea5383011803a62152a71dda85e1948b062b88e523578dc5456d24e45690f21dd90ee24d831a450a85e4c78a2a4e09331070d24e45681c243b929661b831a45041c349390f22bf89a61de80462bc803a612988a4a9935ea728d7661b9896070846632e9892265945a249893624c94f5624c12a2fba841516dc2a6bd9b8248c84d251652a719490f200a8afe01380462bc803a437893614292ae0c6aa2ab4982724888ca6b8781c648c92a5622d24e62290de00a804e011803a62458973949425612d24e61258930c6a632a8a588b1948b06013827a35da755612c02a013804600e984a437831a622aa29612c6522c1804e2bc803a09e8d760eaaa4d493d15a43c9842493537ba8b937a4ab5387394865235da4e2b0dac869d6537b39486525098a229b2524f4cc87764de930ea799306249a85e4c797d249353832a58dd261b82724a5ae161baa7854dec776a17931e28a899e2468dd299c97d20ae81aa4505347353a52d45ac6261d0515b43c9346456831e45a515b2a587760c7832242da85e456937a4239002a21a6524528916a73537b1dda85e456a73a44a534723e8abaa72873295f53170c883ad4a9c9969a152433758c82383515314b86ba86d50f3490931643c9386a1e827245450f34e092424c590f24a98d76612915143ccdce1dda85e4de8a8e28a92424c5877e1b4a7860c8891643ca4be4d151530c79151623e82ea76856215da03961fc41ab485243194804600e924261f9152622c272621c1c68e2587f0c6924243c587b1dda85d61bcd76612caba0a2aa6d611c232938584319492414d1c916a73934560dca329704c472fe8b2e311a3cea32582b76d9df211d9e39608c4aa4104f6f3db8f155ffe3ba95757fb16499e55fdc1fe1ff80f55fbcb1a1fe80795f8e5c60ab57331269479104c412ab9558b31c8c0a31a8ad62d4a56232b54db0238375488c1aa5cc8a96562870a1c486b648892ae6119896987909e668a5229ce9885488d732536870a4889822512895a5f499a260a57d32a5ad2a9ce52235cc8a9653687121ad99a2488944e61398422568dcea7c52231ad87125cc82728e299a22a58dd21a4a9c219482320938242471925e02b988e488921e01480fa06d8a4296598795f0c6221725793359aab15ccd9a256298921c4989a536870a1ad984a51798326228dd63598a2a9e256bf12ba47d215c2329e947cf1f287ce215558b5af958a61256bf1d28e52194a512562870ab439832142865213fa51209c82ae020a3d65af981ab428551562c70a1ad97325629822987909e2eea512668823261098065dccd4e9db558b5cc8e521d2850a536870a09c86520aba512020a94a13f977256296aa8f5a7915dcc6961a4971d5d4e9aa9e457332a5850a1c2871260d984e5b099a26238a2a94481aa08c852e188869235385a9562c2720aba5b6427a522b158d3e371a71a2f8a6a6a5454db09c94da194a9c2490a6d1536d1fa481870a480834609c91ee194917e536a4ce0ab82068e254db50f82725a18512536986a24c986d536c94e249987d50fc272aad526b)) (q (ReplayFast.packedGroup 6 0xe2846a29c8a6e26a89a62688a021498cfe33c9b8a6e4890230b8b2e6cfad86b828bc26de88764204fef0049b6a66b84226a98a722818d123fb820a929a4726d49b760ef85261d98e36b8fae413fbc0126da8fee66b8d120049b6a10885266a99af266b8d120049b6a10880620e2846a0759ac204da4220ef9b522e0a9b21759b66910a51e0da8b122ce98fa6de651f0049b6a15e8dae6e5644304da925908daa6018838a11aa9269355b9b0049b6a91099af6e199ae9089aa566bdaa601883da9358eee3f88eea3a3a3e62c8838a11a80126daa5566df9b9a6e499ae03b80a20299af26d483f2a3559af33e87ee6b099ae21d816e04d9af2082a75166bdaa61fe9b7a1fb89a266b838d6e6c0126da9aa60188b220f6a4d63ba8e8e3bb8fe29559b7e2da9b9a9479b8a3308ba96e6e5566df80ee02880a66bc9b526e6820a0fc87668e365571ff80ee02880a66bc9b520fca3c2a358b666e48cca2eb651f26887ee1fe9b7a227ab81935c38a11a80126da9dc22cd8b226e58dae6e1642307c9ac13d5daa60049b6a0f68db26e1438b0e29b8a6b0848e458838a6e28f561548de61ac9b6d0e2c0126da9b9a36c9b863418c7290888760e29b7a0049b6a4589b9a9358f562cda5563e58eea40aad822ec9afe1fea51d955e4169cd9afe947c29e6a9438b6e68d069088c720e280126da91629358f562cd8b522278c6a6df8c0a6e48cca2ea90223b7836615e853e6d964d72db8b6a6d49b920fc8cf6146642345883b61465c2b1fe9c29458c0126da8fef1d99b993d5db960049b6a36a9b993b9ccea2b3cc0a32b4ac33448dc1004c01218b438f29d8a520b740130e380126e28fee1868a0636e45bb0c7833706a9565004c3366b09cb26bc838e0049b521868a069298dbd0e3dac201b83360049b5288b9b8a2cb9cb21239af20da8eea3e5a4a6b399b862b58b5a8f09b7a0fdacda6a9433726a858e1579afe9149b65004c61a0e080122c68335004c3ba004838e3b98f5616e462f29d8a520b945bb0e0861a2818a0a14f860e6d985b606a862e1cc871914fc9aa26ba44d14eca6e2688a5262087b50e3c53a0e34013004853b2cd8b226e59b863699b99004c0123bd8ede281861a282838218483360e3ed760e2c06e6b04013281861a282838218483366dd85ba0ee89a20048f2a3b6838a98e83966e18ac2b5d807e0189b7aa249aa50e2c3ba2688002029ad76b5e9aa62ce9b86a249b790cdc55eb239b65004db7691e9b9216e8a061868a0a0e086120ee8a7629c8a6e29480120e3a9021359aa66bc8202458968a6b09b7e07e9465004c53a6db9b7616e8a061868a0a0e086120ee8a7629c8a6e2948ace14f9b660cda422004838a1bc86be1bba4d61d88e3645895ed935ca76282830a576453f281861a2828382184ac8d14edb7616e8a061868a0a0e086120ee89aa26b85821559b66196853a14f8012b8d4fbb0ef8062163a9a2b5d495f1e28fba25764cf2ab88b53efc1ea3ef64af3a681693efc87e3ef641f2dca8fa324e64a32463cf234a3c7a3e8efe3ae819d8eace72afc89d18d6cb6a01883da1ffa7f2770631b0f5a8c18c5c592b8362833458999706c88a706622f2d3ace532acad62b68ca9707c88670761c3254895a6956183268aad954dc03a01181bd28bca2e54d5f8f2868e2e24048f72ac8a0223d8a857d1c14a06f50371c6ab621c945c740d9f461719f3a1649f8d515d456955a1c1515e702515611732aa4da92b60ffb1989997d1d03617185821629f4580ec7ee9c552e730084c64b95d5335d8d6e1ca584330084c604e92e7a449d52111521701681f603b51230fd92e53efdb3e1fd8f923efad8d061c186060ac39433d0ce6109216013831e50f9121610d842433d0ce80e831a448a0af488a63180ed0ce0c89215800c656471478f1fe878d7cdccfa9f35dcf288ad89758c4d2b5f5827aed9825757c06ea5e5cb301badcd70ac06688b52ef01f92ed6e0c05aa4f48db09e88d96cfcb2ab655af71b3add5666cd6e758515b2a491592c6c9ae2c651ff2ce91fd649c4a690757fb0f497f961bcc0a649580f0349cb101ecb3201e43ff0ffa9b5601e116013487329b8871104c08610447ab2a987a95a8e73e0134aeb8f08aea8fe557301396a1545ca2a9d154f3b8e9d5d3d4cc22ad34b1b282aa5118cca9e9ce436f1b7a975002cb1a0db8632002abfa3d451ff01f8791372d4820c681aa5724cd3a7a91fe47e8cd29c99815334d1fa47f865296b8d3e3928d6e758a9ea2ad8cd238c8a723728dda998a5726068d5e6038b7e2a5a12609d8ff69488df219facb54d1ccdaa16a651334e9ea31f9806b4995922e6981a0c6944613e971ea5b8c3a3349089100cb82100a94d4bfcd722e08dc14bdcaae2aa87c14bbcb3a9c783614b9c0b2a4252db8c7a09a0f69d754b4d2d29ee951d4b4c06e22181e205b52cb389ae4d483c57615fa09d458caba2a18a0a0c2513b246951543ecafa2b68d5d43ccb2ea324d7f0a28d7d439c6da) (ReplayFast.packedGroup 5 0xb1b2688a028e6ab82022884122ac882707473f339a8951cdc3eaa5346ab8f9ae3115be91e3c4439728282ad0bac4160de40130049b0a26a89ae22a9aa60e584aa6b09b6e0ba83e210184f26d49b6a9138b1a6d9855a16d81f251942eb26a89ae91380126c2839612a9b6e6d9856e0ba84ae6e29ac229b8a523be9b7a22e888a63186aa19698e21d49b751aaca5229b8efa22e868a647456f0049b0a15b85726bfabf26e542eb0049b0a0e584ae6e284aa6db9ac222a9aa66da82ea6e58de61aa81f250384fa1cf97011aac0126c2839612a9b6e12b9b8a0ba9b963799b6a16288aa6a99ac2016846a0ce8a6e28183c60f79b526e1a4a62e08b4a6bc8c2e6a881da04d968236e8bc26dd87361aa4bc39218e26a6e8cb10bac0126c2839612a8a76294abf20ba43970049b0a2f0904222a9aa60049b0a2f0a7ae6bf805e0ed83e2101840e6d49b6a6e180a62db8f566de87fa03c8e7e8f8839616b85b60df9b653d5c0128df9b092f0c0126c28a062f08f56101840e36f4f57004ac026c24bc322a8a0a0a848ab0049b0a78780126c2840a2f0abf26e58f566da8a6e2688a5212a84ae6db9b8a1628de622a9b8a6b08a6e2949b7a22e888a6474bc30049b0a29d8a522f08f560049b0a281947aa6a8fbf2d78dbd3d5c0126c29e1e0049b0a0a78a762948bc312a82e922ad7aa396882a22d43ff022a3990e2cb220f08b6e2eb40130049b6a0e2829e0e3438b29b8a022949aa666b8fee6df8bc26bc81ea0e283fe2cf8b466e288aa6de883a21f87f653a43ff66b9aa60ff83be6d48b820cf838a0049b6a1088c2e6e68f5636ba75aa6c4c2f33f8cf26a843ff0e28fee6df9aa62f09af207a80a22808a6e24180126da99ae108806293594023ba8926ad5438b3fb9b7e6a98bc26bc81ea02880623ef87ee0e2a99a935438b66b8a023fb8fbe20e8b460e2850229b8bc224180126da84226a98a7226a89a228183be3d59b522e083fea4883aa38d801a32c87c23158c2d3efc38a1408fee6df9aa62f09af207a80a22808a6e24180126da99ae018846a29c8a0636c91626de87f6b4d83be6d483fe5a08e362cf8cb26e28fbe6e451630049b6a66b8dae6e58b362f09af26a980622688b46b6696827c480926d48b766bf83be6e485a68754bc366b9aa6018a4a66d483be029a4d63ba8e8e2f0908307580e52f0daa666ba4a66d483be45880629358eee39d8eea3e58fee6df80126da8422))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(2,1081028049382557896741),(4,55399466),(5,7154040715702963204),(19,105667),(30,22280832846357),(61,18151616028681),(62,1173568190860884732442),(73,25814925356),(81,3501596973138261654),(87,365434437400631317535345871876),(97,14175572082191),(104,23129511976),(106,81460),(112,2198591765834915933747),(114,27690344591),(115,15146256009371),(138,14315832778760),(139,23932512403),(142,14311925769224),(143,81550),(149,29583813765),(159,49888915),(160,8672011196919462),(161,6836922120737924),(182,96404),(184,27563998868),(186,31321311876),(187,55933061),(192,6730611074864262),(193,21381065870),(194,25543128214),(195,49888910),(196,25543126158),(197,13078081645710),(205,23099103262),(214,10277415978813956),(215,10280715588489253),(216,20075359784997),(217,10280715587439108),(218,10280715588487684),(219,13218600484383),(220,30646816933),(221,15691170269828),(222,31316855428),(223,16860746438821),(226,12674084645129765),(227,108180),(228,10351220965264902),(229,55406728),(232,24471752326),(233,30917873831),(234,30914203270),(235,28491950096),(236,17626477186711),(255,16315023723145),(256,61165193),(260,32931924617),(271,10488934797694474),(272,10492234943715371),(273,10492233332577802),(274,31730014916),(275,10492234943714826),(277,45176458),(278,61429931),(279,31452124810),(280,53303467),(281,61429386),(306,10492441772709391),(313,11759150042456590),(314,5444822201351819793),(330,1173496133197724673046),(334,14527779408516),(335,108211),(336,10281891470002709),(337,16731107346604),(338,63532211),(339,32931145362),(340,45152300),(341,32528492178),(347,10523153062433796),(362,548644650502140644844564),(366,23102515244),(368,10911423485731878),(369,8597930790430773),(371,5588619080542999071),(374,4439367421650103987),(384,13081444705446),(385,8811239547181722),(395,108220),(396,26130200688181),(410,16518620176438),(411,11052161512006698),(412,32935873173),(426,14252696100409860),(461,30913940105),(463,16455824417484),(482,11406618723912196),(483,5840366359381545476),(484,11406619798702596),(488,55939717),(490,60140237),(492,15696548434117),(493,14595962014340),(494,15695473642116),(495,15696547383940),(496,15696548432516),(499,276136581428261460399113226),(506,2273100658112850898054),(513,5912387943879447048),(516,4439755275991616150),(518,4439755275993715350),(520,4439755275991609494),(531,4477016615448117),(533,45698329173),(537,16386830994574),(538,14252220426886),(539,4511883240118236299),(540,16453804856975),(547,3510866559788935055420),(554,8318037950503437),(556,199467),(559,44912293),(565,6893260553460683319),(566,17549420490406),(567,4620146100100230824),(569,6021282956211412494),(570,4439966382226251414),(573,8811239142405263),(574,66946719),(575,16450705760399),(576,16383207118022),(577,14321487285390),(578,16383207117966),(579,16383207115918),(580,16383071587470),(599,529828845200978394488836),(601,32400841389),(622,11970670340647492),(623,11969020535539732),(624,11970670340647444),(625,1903714676356559741574),(627,16592586773188),(628,32806906564),(629,8636831934548116),(630,32805067412),(631,32805062804),(636,16000785997),(639,14820741380344854),(651,11970670339856969),(657,12956454058760721),(658,4476809654860847),(688,17625266889400),(691,16524814699726),(692,276136600307031751799606276),(698,11842745355919),(700,16243074091053),(710,8354667478227141),(735,16042700678294),(749,12673878489068041),(750,213845),(754,8530729726726818),(756,27835835019),(762,32400839337),(774,4530145099213014178),(775,8425243860378778),(778,104107),(785,1145719658164695091721),(787,1721931883831507511695373),(790,109215),(796,32274487468),(798,24474638501),(800,4620076147974136400),(804,5318195852086909998),(806,4602202831495201954),(809,50675336),(810,34154340069),(812,34154340046),(813,62740106),(820,34276141102),(839,32810037431),(840,10774465702553106),(846,34289608370),(852,31317905573),(863,6697699686039186),(864,2365785725739809209506),(866,8140671397211282),(882,32250060852),(891,26130208839740),(895,14682070451279949),(897,17004903895688),(898,4475985827241486),(908,17626477227246),(909,17626477227198),(910,26197315604560),(911,34426707134),(912,17557085609150),(918,28506688165),(919,13150294198918),(920,13830484038784004),(921,15102216357055510),(922,203559),(923,2217922837779799710874),(924,27432946341),(925,208749),(926,2039291714448416287),(929,203529),(931,207625),(934,201485),(936,153357),(938,199439),(942,207631),(943,64072340),(944,1921456566119264700936),(945,211743),(946,13449173915688479),(947,219935),(949,204577),(951,201509),(952,1145501828419633041445),(953,32140283086),(956,969752721797568008708),(958,51728549),(961,62215847),(962,938299795181423119),(966,213805),(967,164653),(968,2143576534070954890376),(969,6903389178063245838),(970,199475),(971,30646815364),(973,17556546639550),(974,222005),(975,211767),(976,295535712162958065968365078),(977,215863),(978,196407),(979,30646815371),(980,8812546831262891),(982,211771),(983,213819),(984,195387),(985,25682597543),(986,32125833383),(987,188203),(990,151309),(992,222017),(993,11842745355909),(995,201541),(996,203589),(997,207685),(998,208709),(999,196425),(1000,215881),(1001,14685849613542426),(1002,213837),(1003,211791),(1004,217935),(1005,16383070510219),(1006,923365399136472928774),(1007,16936189915301),(1009,181077),(1010,215893),(1011,219989),(1013,14539266403634198),(1014,14539541818414106),(1015,539384709942891189391394),(1016,208745),(1017,201581),(1018,20217631100425),(1024,220001),(1025,10492233063878159),(1027,11440149518095364),(1028,62216363),(1029,3500820990655270020),(1030,24472539303),(1033,203625),(1035,8495816743920270),(1037,9024411118173854),(1040,32928518309),(1041,5552520602782034452),(1042,12531014640778),(1045,217969),(1046,8988677403673762),(1048,17692776581292),(1049,5588935808879710742),(1050,6838365632402564),(1051,16934842733191),(1052,29583807109),(1053,15970755515076),(1055,8989020060222626),(1056,9298643926649860),(1061,7226152595302545),(1062,13449174318341663),(1067,51160064077),(1075,99886),(1077,4475985826976270),(1081,13449174318350895),(1084,10281332988987913),(1085,9024136789479124),(1086,64345812),(1087,17480564686486),(1093,13426109201425),(1096,62738057),(1098,8597655107217461),(1102,4330713533584284176),(1107,14044987168833),(1108,1755761603621083442741),(1110,15591578185),(1114,11263474171670057),(1117,7753918713498756),(1118,3970006381315302025),(1136,28395928590918),(1137,48316040),(1146,4476534776950319),(1147,44383889),(1151,22276404709925),(1155,9023988832691733),(1157,4758656093816885766),(1160,25954172462),(1162,8530729332963374),(1163,58551359),(1164,17626459618958),(1166,3482842190580051500),(1168,13449172698823739),(1171,26213949505),(1172,1163753533381660511114372),(1173,4474267168955918),(1174,4620674833259783330),(1175,4406441711528468),(1176,8988945827852948),(1177,27432946308),(1178,53835935),(1179,44379281),(1183,17624996079250),(1184,11406962991569417),(1185,34423820487),(1187,32400315075),(1188,25812566070),(1193,4402140566583800373),(1195,32260022326),(1196,4476534776955439),(1202,9058908434169487),(1204,1006808269162559576586),(1206,4620005495206369321),(1209,2001149307240846345),(1211,2678969353654309),(1213,30659676804),(1215,34420388007),(1221,28491950145),(1233,7780092127824),(1239,34280672439),(1243,16520106039405),(1246,13285579874358),(1248,9023439911311405),(1249,16592314658472),(1270,8600288523821),(1274,26267918560799),(1281,16313948932745),(1289,34424349353),(1293,61165190),(1295,54345361),(1301,8597930794108981),(1302,8811376984816277),(1308,63551667),(1310,30646815369),(1311,8672016707186855),(1320,30918135975),(1321,2217814681018653823126),(1327,16930540973746),(1334,15691170269845),(1340,586227236880787430946968708),(1348,25953598520),(1349,7735931637062482005),(1351,20080727443981),(1352,15283958141095),(1353,49629833),(1357,26213949583),(1363,4330644820288884766),(1372,1211199173143649400204422),(1378,16524814669969),(1401,1173570163388641999889),(1437,50687647),(1438,6836920374334601),(1439,7226149638835332),(1440,16524007018663),(1441,27026074769),(1442,16452047937679),(1443,6836921582293638),(1444,55931063),(1445,13378666921752117),(1446,195393),(1447,217903),(1448,34288797329),(1455,62247589),(1461,16317984118956),(1476,7262021993386001),(1482,3104080842330758188),(1484,30646553225),(1486,3736207126436586127),(1492,1211078258491902650513449),(1499,14320680915592),(1500,23381421615636),(1502,64843912),(1508,2292232991239339063),(1510,3735817411837107844),(1511,11428729364),(1512,16864778488452),(1513,16247379040923),(1514,28507736741),(1515,34423001748),(1520,2861373215666866770454),(1524,8601364100661),(1528,15970888675464),(1531,11407790846519817),(1533,18156055973897),(1534,20081805642249),(1535,2217886914535896995994),(1536,11439874102266884),(1537,34154317454),(1539,26349670917),(1540,14389802766980),(1544,32932974757),(1545,13218608610862),(1546,4257883677039548940),(1547,4476536522314287),(1549,22553967759880),(1552,2001149307240847881),(1553,93717),(1554,17209716734613),(1557,3717731396601003535),(1561,4582421288110028319),(1563,32140284588),(1566,109251),(1567,61164169),(1568,3970641080187719812),(1569,27026079377),(1570,16042288302741),(1571,17626462252690),(1572,34276195994),(1573,55857684045),(1575,32810306185),(1577,20217633197577),(1578,201515),(1579,7335808072294633512),(1580,1967268544432590345),(1581,12668992310422),(1583,34420650132),(1587,44379272),(1590,529930735412725432733193),(1600,16455824414892),(1603,11442631629916232),(1604,5315868105148994566),(1608,2217291270726193809933),(1609,32274470565),(1612,7191378908192300),(1615,2021455024766339597),(1622,16593392080073),(1628,28398222344759),(1633,8670639495410325),(1636,55622196),(1638,34426702529),(1640,55935647),(1642,6839052829267078),(1654,7473132532173370),(1657,10281883818543625),(1686,8458845531711569),(1687,16520376848465),(1688,32274501292),(1703,8178121091125289),(1707,16247776430125),(1711,1959109093269444831377),(1713,16247771650597),(1716,8318861773920805),(1717,16524812852395),(1721,3716533751274545679),(1723,17622161185317),(1725,21223472695),(1729,23130362021),(1731,8318859116304932),(1741,8949356799213072),(1743,11407237869474308),(1751,31317905061),(1760,18147314506249),(1763,6415392532355103),(1767,10316731723073576),(1769,8600336512665653),(1773,13378666515169851),(1776,34415143986),(1778,942587290595264055817),(1779,34424328873),(1792,32931145365),(1795,32123213455),(1796,4619510030203386918),(1798,3808369918563359245),(1802,3699591022661129),(1805,4403829692127303733),(1827,2143576213353649967630),(1831,32677140652),(1836,7497411993101),(1837,14311925762056),(1839,16449639108775),(1842,4185614698131509797),(1845,30783661714),(1847,52242568),(1856,4511848055746156715),(1857,34426707155),(1860,7331012052806152),(1876,33202208414),(1878,2143575159334322085929),(1879,3838674940729866),(1880,2002345645007969798),(1881,16524545479372),(1883,34423795860),(1904,10280714513697284),(1907,4151137043749097111),(1915,8315766739854381),(1921,8597929985124405),(1927,45173385),(1987,2143575159334315774473),(1988,8460291869348025),(1997,16452059996303),(2000,4257884226819512373),(2001,11772274744966),(2006,3393193098364350517),(2010,49377929),(2012,3392558803611570697),(2015,13838566894737),(2016,9019867568040485),(2019,8989016565060799),(2035,12428827528575036),(2044,7331291516149805),(2048,44383880),(2062,16313948112969),(2070,13766481745545),(2082,17626459361447),(2091,50675246),(2094,4618383289124414495),(2111,4331774300477556880),(2114,4620674626698703010),(2117,4584117925584132772),(2121,47274309705),(2124,4258096022131628091),(2144,17209721459866),(2146,1921998196476869644842),(2150,55999244868),(2160,8458294939392017),(2165,1025597568283200200196),(2187,64346835),(2208,17689010606224),(2245,4403828994703911461),(2246,1034984974334470408717),(2249,4620287254184906813),(2251,8460705125734572),(2252,32528492181),(2253,30646815381),(2254,49888918),(2255,4259573757019726396),(2256,11407515300694532),(2257,44378247),(2258,17004902058153),(2259,5588619768545176086),(2260,3377775690813640562191),(2261,6561611630827821099),(2262,1035020967604187580937),(2263,13479879285156878),(2264,58556479),(2265,64317074),(2266,16383207117454),(2267,27836912270),(2268,195425),(2269,27827715723),(2270,13353362459780),(2271,51730597),(2272,32936921749),(2273,26267915415087),(2274,41757838),(2275,17689007444112),(2276,41755271),(2277,62215823),(2278,16315023723140),(2279,15695473642133),(2280,4620674075600714914),(2281,10351220562611727),(2282,3970675989001882261),(2283,16317171194027),(2284,31854777994),(2285,17487022119654),(2286,8354875116201114),(2287,2217886738614036568218),(2288,30914203279),(2289,524902932689793821971462),(2290,203557),(2291,524930602805904386298886),(2292,26486067365),(2293,23129574020),(2294,8988814843937954),(2295,9436912354597380),(2296,199463),(2297,207629),(2298,187149),(2299,12847524401648644),(2300,16039743163012),(2301,153381),(2302,31452124815),(2303,8460704588861608),(2304,17693180533951),(2305,30645766788),(2306,31853726340),(2307,17280321822925),(2308,4511953607518947994),(2309,22280833894933),(2310,4241209726855632538),(2311,1035021001272032513551),(2313,1913118077396995599),(2314,16524814698668),(2315,34423795863),(2316,15904050597526),(2317,26757124263),(2318,16455825723560),(2319,8636695169306792),(2321,16317982808177),(2322,20493313791503),(2323,63530642),(2324,63530645),(2325,4511425704497862283),(2326,6414422138189364),(2327,32528492167),(2328,23376050819604),(2329,8318657665536657),(2330,9434640316897796),(2331,7085755747341444),(2332,16518358585488),(2333,55933082),(2334,10351841726713381),(2335,61167781),(2336,16245364200081),(2338,17626477198519),(2339,17487022118121),(2340,47802002),(2341,47802005),(2342,16934842736263),(2343,34556707007),(2344,64317077),(2345,61165199),(2346,55937172),(2347,13832683062039556),(2348,34289602744),(2349,2256100293058013716),(2350,93832),(2351,27971130564),(2352,19799679967247),(2353,16868142848172),(2354,16524545476653),(2355,31730014922),(2356,31585291913),(2358,17487022116011),(2359,28642218644),(2360,93844),(2361,13378805574973500),(2362,17549016264370),(2363,43117213239),(2364,26267917774367),(2365,2292234641038932023),(2366,49888922),(2367,55915668),(2368,48316052),(2369,196477),(2370,29583833247),(2371,2292234781706976316),(2372,50675348),(2373,2898338761752727808538),(2374,2843054472614098266644),(2376,213885),(2377,15970890257032),(2378,13353360888966),(2379,2292234641039718455),(2380,1155014416064855172122),(2381,16248586211985),(2382,26267917779511),(2383,211839),(2384,196449),(2385,17625266885304),(2386,6849948454386434613),(2387,21380014731),(2388,57768095),(2390,25952075418),(2391,16524545479340),(2392,27836909713),(2393,13378666921755195),(2394,7755226541009028),(2395,8460567150432424),(2396,8989294401258658),(2398,55999244820),(2399,34141727903),(2400,17005177570466),(2401,26328300025912),(2402,9023992086743093),(2403,2291987938124275774),(2404,2292129225368444990),(2406,34423795895),(2407,55918228),(2408,10281058111080964),(2409,14320680380552),(2410,4617465615406617124),(2412,67227831),(2413,51304494647),(2414,27019520145),(2415,29764273862712),(2418,64825480),(2419,4618312095880732201),(2420,24744110216),(2421,8460291861991589),(2422,1736990112672211292710),(2423,12006615063509052),(2424,4439755275991592073),(2425,6020790444393520654),(2426,3029668025431459140164),(2427,11757088458445326),(2428,5660923447027194394),(2429,16933231366806),(2430,64843924),(2431,66940575),(2432,17625267692233),(2433,16247379041997),(2434,5984586550283639364),(2435,6836921043587204),(2436,15970754437768),(2437,9023445001364045),(2438,53818516),(2439,26267918564407),(2440,27565054111),(2441,53818389),(2442,15904050614967),(2443,6836919298231428),(2444,97439),(2445,47012011),(2446,10351428197436934),(2447,16383207119558),(2448,27955367951),(2449,8669950958203017),(2451,33081618537),(2452,92318288),(2453,26267918593086),(2454,53821076),(2455,57753236),(2456,4620675308927414434),(2457,45792407632),(2458,3243020975638548),(2459,16593123120273),(2460,4298551735392794),(2462,16868546303148),(2463,14595962014345),(2464,27971127435),(2466,14321487286926),(2467,9024748674707615),(2468,4367592540483716258),(2469,16245767606917),(2470,34420650167),(2471,17280321821380),(2472,34558828736),(2474,17626469597855),(2475,54345351),(2476,7049541388935300),(2477,26334755084368),(2478,34291180270),(2479,2291988142534986814),(2480,1155014416064719907354),(2481,8176888847082120),(2483,34426713326),(2484,13353363516049),(2485,15145852569709),(2486,24740440209),(2487,44378257),(2488,34426704056),(2489,34288816312),(2490,7473339381654148),(2491,27026073745),(2492,14664814118033),(2493,48328328),(2494,16383207118025),(2495,16247378249867),(2497,2292232715553500703),(2498,7444350964144305695),(2499,34558257288),(2500,27824827531),(2501,16313948932740),(2504,109244),(2505,17555874219170),(2506,2365785584796439774370),(2507,26267915417135),(2508,4422058708291650722),(2509,22279223282185),(2512,16937390539448),(2514,26267916727855),(2515,32123213450),(2517,4440069732822756498),(2518,34423800503),(2520,32399262391),(2521,4620674419198098594),(2522,53835930),(2523,45664479764),(2524,9022548977731637),(2525,33199580821),(2526,57603567696),(2527,32274486981),(2528,58556086),(2531,27565316767),(2532,4618313347086972969),(2533,15696548432533),(2534,17475970035247),(2535,24469110335),(2536,45664479812),(2538,32928516740),(2539,32928516757),(2540,8495403621229192),(2541,26130198591021),(2542,150285),(2543,4618382739368599085),(2544,4620002603747802157),(2545,29577259155),(2546,13378666515167291),(2548,185097),(2549,6505733887642307588),(2550,271296174662301883736263684),(2551,29577264788),(2552,1465024077460194977409558),(2553,15969947823752),(2554,2291986700634717243),(2555,185125),(2557,13378666921752635),(2558,2365785303046307806370),(2559,7507628108876932),(2560,2198916836179791387780),(2562,14041888381492),(2563,64072388),(2564,16524812864206),(2565,29583821445),(2566,3735817413582200452),(2567,47267748425),(2568,47274307661),(2569,47267749965),(2570,31854776485),(2572,6837403558417545),(2573,62740651),(2574,4618383715535972915),(2575,4620281182826547732),(2577,9020141349132837),(2578,12530072970796),(2579,16520105992777),(2580,8316593791073325),(2581,2180469415755275064845),(2583,109252),(2584,1755761185668823014953),(2585,31326309001),(2587,109210),(2591,47277453392),(2592,47277449289),(2593,47268798025),(2594,34424347365),(2595,31325523604),(2596,31328406153),(2598,13215379258935),(2599,32274487461),(2600,11759356201164302),(2601,13449173906783279),(2602,166665),(2603,472938924028930770078724),(2604,14389802781321),(2605,10280714513697293),(2606,16455819415183),(2607,1035020965675075127821),(2608,2021455024095250957),(2609,14321487269511),(2610,10280714513697289),(2611,1804118820294498826),(2612,10277415978813965),(2613,32122162831),(2615,10351427123695119),(2616,2236333553466789681826),(2617,16455824414833),(2618,10351839440555526),(2619,8948396605594664),(2620,3826243522003241536),(2621,3500680253165605508),(2622,20218434833935),(2623,6489131755068493864),(2624,10351222039006729),(2625,17479216169535),(2626,32122162822),(2627,4582423495455047223),(2628,10351839440555529),(2629,16524543891627),(2630,45176463),(2633,10312046829900804),(2634,29980978239),(2635,11759356201950734),(2636,7472856571357248),(2637,8460429710954664),(2638,16520780027977),(2640,11839091005471),(2641,4439752661021568137),(2642,24471752329),(2643,30914203273),(2644,7048439326118534),(2645,24471752335),(2646,6561189349643294764),(2647,4582417027366936095),(2648,7256724696522286),(2649,13215378472977),(2650,8951012525137472),(2651,26130208028205),(2652,10492439491008010),(2655,18500448966159),(2656,34556198592),(2657,34552521408),(2658,17693713203384),(2659,30652320388),(2660,8460566881474732),(2661,150281),(2662,5280754788997532676),(2663,14252421624892420),(2665,15691170269833),(2666,31317904009),(2667,9432437393461764),(2668,31320527015),(2670,14252096430734),(2671,13426105548831),(2672,50670740),(2674,58295991),(2676,2143034725444812558885),(2677,32399263377),(2679,22962928652814),(2680,66971841),(2682,66965697),(2683,4331669437106168457),(2687,8601358592532),(2688,2310156276534588028047),(2689,51161116752),(2690,4257390682329872429),(2691,16934843550870),(2692,7779820540457),(2693,121515),(2694,26267918565943),(2695,125141),(2696,55941786),(2697,52766855),(2698,1681505132091699915806),(2699,48059025),(2700,21244183092),(2701,14589773260865),(2702,10877037216286),(2703,21244213313),(2704,11836812193324),(2705,16040145816196),(2706,3826384879207649412),(2709,16929735394966),(2710,27827707019),(2711,4619861871499967529),(2712,128660),(2713,7444102815021820438),(2714,12955629014522413),(2715,33075857046),(2716,57768075),(2717,7507624615810182),(2718,8989294796833954),(2719,96277),(2720,2255781155912834574),(2721,3393192548852849190),(2722,2291986700634715679),(2723,1097511112013444708634244),(2724,4295746327954907708),(2725,15283961556630),(2726,109173),(2727,4330502427351751184),(2728,4602343499995650238),(2729,4331843775197945998),(2730,13766347526788),(2731,16315023723157),(2732,2292234778484711486),(2733,27824827537),(2734,6903989377336906799),(2735,13838695612049),(2736,1173497190724572575249),(2737,14252096430607),(2738,2254513278874835482),(2739,7049400711158326),(2741,8672222461661846),(2743,16383071558791),(2744,4620287660606432309),(2745,32927468164),(2746,31854774933),(2747,47267749453),(2748,6021283025603812881),(2750,32677944012),(2751,17626477200055),(2752,34157226730),(2753,17626476140715),(2754,6803734510729258),(2755,32274501324),(2756,34423033528),(2757,16524537594557),(2758,93859),(2759,15283957354663),(2760,8670639497751687),(2761,66713317),(2762,30645766805),(2763,62215818),(2764,14595962014396),(2765,10877042234505),(2766,32274487467),(2767,15969947822216),(2768,17689007446160),(2769,4620283259334486069),(2770,8811378329097355),(2772,11759356201950751),(2774,17480549725760),(2775,16313948932757),(2777,7261185681686586),(2778,137993),(2779,4618383303241661493),(2780,620171274901664741647744053),(2781,55939746),(2782,3826349694821666948),(2783,1154959845310172526136),(2784,16315023724741),(2785,5075148255553552),(2786,28641956024),(2787,12515685459999),(2788,19661703626254),(2789,4349224923863548093),(2790,55941833),(2791,11497396838026),(2792,13378666517260845),(2793,10278585284708868),(2794,48304263),(2795,10281059185871364),(2796,16247378778769),(2797,24469078591),(2798,4849821353400899628),(2799,16593123117201),(2800,13378666519098925),(2801,8318657665519781),(2802,16524543875235),(2803,57603563081),(2804,2255781977854335519),(2805,57775804),(2806,2256098365818300948),(2807,3826314494729295945),(2808,4620675246247210142),(2809,16524545460908),(2810,3982991493979679),(2811,31869745365),(2812,32927468181),(2813,24273170780240),(2816,23129574037),(2817,3970641080187172484),(2818,8458432407446080),(2819,6903811391202546714),(2820,7191381600936512),(2821,3825820401687100959),(2822,11976244269723733),(2823,55931016),(2824,57775764),(2825,16383072345223),(2826,44987096649),(2827,17626474054327),(2828,31998188233),(2831,6413459796016656),(2832,8668436978558087),(2833,12428689684871228),(2834,16383207119502),(2835,7261189977702458),(2836,8636419751910090),(2837,26130479638588),(2838,8458019004260928),(2839,6763929262123565),(2840,9023439911279140),(2841,4331774299940685968),(2842,3718016172401131537),(2843,4511354096650896520),(2844,15902170780814),(2845,26130210412604),(2846,4440174873483488405),(2847,3465172476057116191),(2848,4618380403299065357),(2850,14539888233848351),(2852,13378805572876348),(2853,6849877878410080821),(2854,32946903764),(2856,32946890917),(2857,16523997564560),(2858,16247378252881),(2859,34415406771),(2860,2217886949581218223276),(2861,14663336150150),(2862,11839089432607),(2863,60378761),(2864,30918397590),(2865,25814915103),(2866,66970281),(2867,67207863),(2868,34424344769),(2869,13971298000521),(2870,11407241090701833),(2871,26751087758),(2872,17557083487415),(2873,64342227),(2874,34157226708),(2875,65886379),(2876,30914203275),(2877,5444222898795205134),(2878,29578575508),(2879,55935671),(2880,96389),(2881,50429591),(2884,8949358699543606),(2885,6489025786398395913),(2886,9293627406424585),(2887,64318643),(2889,66945695),(2891,9330740770671108),(2892,61429391),(2893,665327331016819347974),(2894,4406441711266324),(2895,2021455023155726861),(2896,47801992),(2897,4618595092899598908),(2898,9020142450190389),(2899,25811296308),(2900,7190827289843728),(2901,14663329328273),(2902,7048439326121609),(2903,3970006724915303558),(2904,1912937802376211668614),(2905,16865855625381),(2906,17480564686490),(2908,5378642594998538279),(2910,10281059184822788),(2913,6561154026619312172),(2916,8460567284127789),(2918,16040144767620),(2919,31316856463),(2920,17624997415608),(2921,7755226541009033),(2922,4620002472362014765),(2923,25819966606),(2924,52785287),(2925,52777622),(2926,11267597743451701),(2927,12428825505865230),(2928,30922330279),(2929,16039743163029),(2930,1967092831809968650),(2932,970258182476773200905),(2934,14183496228486),(2935,57750661),(2936,8456777481872926),(2937,2688551820033554485),(2939,7048441743351945),(2940,1155014415858024070682),(2941,31321051796),(2942,44379284),(2943,9471886542001674),(2944,10314249611252740),(2945,21223471646),(2946,27691655311),(2951,27026084502),(2952,4620072841106716719),(2953,2365785408875379393698),(2954,16524007018121),(2955,13689750181400079),(2960,13079286930472),(2961,8948396605595176),(2962,31729223868),(2963,17487022105231),(2964,14663329325700),(2965,14113573518993),(2966,6838434348470404),(2967,48310419),(2969,50687624)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s34528,get4 s34528 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s34528 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d88ca694481aa02b869294a80fa9c48a4269b8936aae591798c86b609ca48e69f99e237593664d8a34aaafaab689ba59161cd9166639a7a2a599e29239a7e0c683ae6bc9a52375851261c9a763b2a5428495917678a48e69f9a7a6459b131bd82ba375a3a9686da1a4c5831e591a48e69f98726c49a79923d9e292396460c79a1aa7a8e4a4d99362666a3a21c3998e61c86eea788d3e69e8a960aea6c2645648f923ad26686648f4d993620c883ae09c823e9b482020a863ab1a480f98d2d3664d88a32aaf9a5189bebde69460bb048a6116c4e0ba31f8c863239a766c49a6d82ecdce4d993622a5827282eaabeaad8e0e6949a6eaf390a982ec6c66785f877e1a0ba813849277260bb122848e7945f877a2a086121a2b56a4cdce35982661c0a4f242790a29488f4637a8df6b25a7e1626df866a48c8a6265f87321a9617e0e8168eaaae63af48f70308a022a188f6b765f770f0a0c57d8dd3a81783da8af5f3f1209d156dadf7680b857686d582b955a14e60a847280d5b1306c8976242902e29facdd64cc29eb69581f607a1c68098592886588f192a6d9607e34a80f857a89b57b70298b6e9f656fb1df96f93c2c5823c24a9b1de877e240804d28bca9a28b577764c97ca24e97b55bec77a013897624156ef115a91a05483055b8cdd610c86f2b03a7495aad6aa5e556db1ba870256c56d3021a9aa9ea8dc55b1d78a1bd95813d3c45a1158ada3d34ce33028ce292356c31bd981d2f0c13a2f0951d5abdf826da9f495aad58e5dd852e82e555f35d8611553c5666c454a314ba1f54fed3fa6239f614fec55e1589f3d4fcc0868f553b3152a4922be803e11751a309f81a1461cb825284fb7209867135fce8e6e0428f1808b8e0a342cf02b81ca07182ce93e470b90ca94d09fc4ee13e8d7e4fe870a4ec827e1d586521d28d26385872e553852e980a9e2a7aa1da8719b6e1609f6eafca025385c756b334d7f0c684ee1c284fe09f874a555895a35fa7225544d7f13b870a55184fa34997d25564d2746893f11cdc1b63ed470b1cd827e1c2874a1d5865266882728e282be2ae84fa13ba602a708ca609380ae04b82e62948e165158d7e34988223704e17afc987e3714d7f5158d5e2b68b4eb4c84b91cdc4ee13f96da09f87125b8870a48884fa4fc8c865b28dd61ad96c63598e1642990565b78a469e396d11b8ca7e297abc50a3c3a60ea8d86b10427f35f876219484fa13f84ee461827e12b849a3bea6320b6ae4a557abf20a3ae421cd954e5aa86e214ba1ca86d858a87c56ab0c693f9553c31a4fd4737551954e84c428f023a4062b586021cd83aa0a3977a182555f023a4522b7a405461d3f20c6953e460918605151a30c6953d09fcd7e19484ee4688e4a5ab827e5aa51a7256aa05468cd7e1d8865213e84fe13b91a2503ae4298c91a60c695461a49559503e21e81096c2164858e8a1a4a27e151a750293b24fe940e0ae909a3758692427a21e8108f5e1578675468ce4a46891a6504831a051955d5b9c69288756c3887a042157a1c935fc6521ab87690a0c282922427f09f828a0c48d7e362a3c138dcd6e38d56afb91a8ed5aad6e65aa96ae1ba96c15b9d6e61bc86e25bb56e75b986fe5be579325097919a1c1120ac667729e8e2a24466636af824e9ba414709c814693e664b1ee89dd8d7c9022418c7e05fa35e3856603152ad1e34c8db9971c64aa0c82b1970c272b5565af09c82a1965d22293e6577789a02611ca139454c61e454634b157856682752d312392d12f7cbde8d25827aed982695d86e21be95f195dec7e576617f85fa5767f9848276f6577123847677e617f79aa06611ca17d955d82a120848e7f7651f35b8e4698064eb18a8741935cc3637b64af02b88f2081a441921ccc2a56645b2ca80721e2644305281c58fdcb5612b947a227a3f5908e4ae3a063f712b8e5a8f4840e210623f2c883da770600b02983be03b5f7f30084c61115b1f11c847a6c75c272b5a991707c13a0ef84724b95c1b2ad8ab232c4ef30168ef16e6ece636d5b972aba6056e4caa698145e71798a256e2cb4a1038bf10c0c0ba0c05b878659e7e11ca07912dcb5612da3353dacf6a88f42833768d860a0ac2e2e383aa00c828e9d55b7f171a4525155b7b85d84be83c5b778a29b768764c9b3768dde326a7f96ddc66685d5b6f08c82b27e0987e6dae03e158a02542bc94242ba7c9275ebf227558c76319ccd236c70e236ac2d6d9ec462af5b638dc8de96d4daa690b4c1b3768e3ea7a999a3065b0bac692b5623c58e80248db18d88da623a4ea08891220ac5aff008812d6bcc27a7df5ac3916ab8e56c5aa72d08dc12f2cab6ac6a9ca2f258c7631a0e16a8d67a0a846cf1b086ce65749d73be8b5e27559af023837963eecb231c4bcb3768dde29c8ab609e864696ca6628428bca2df88dd631c3da7ed4e3b30d8e3a6ed48ab22a9c1a70951636d89b4a0ef9ab13fbc82a99f4f57aee81790f9c3e672f4c2f26a89a69cc4bc38fda971) (ReplayFast.packedGroup 6 0x39ca716817a59a0079705695c8822c7a8cd643dd3a342a2b207d8cfe8af87fe33aa2ce32f94ea220a29e39ca7168179f62007a8be11a970711c845685d4f5732f9d3a3d5a2b23448cfa5c1a2cd615cb16222add15c1e2be2da8b1674e97068a78e728179f621239b9e43c57072da8b161fe990eb364f5707d88863d594ea140850e5ec97061238482817a17622fa0f20f3a47e8af4f5722181f632f805a1ff87f68afa29e33c8e728b3a05e2fe848e2cb8f555c3dd3a79898565c3a2be695a2b2266820a07582da7c080a272cab5e8a75cb3a279d3a1fe9d3a817a9c6b4d9c2711a8c71695de626159b5e5c3a2be74e9a56220a92272ca29d695c7fe07d805a695816a3328e9e8b3a3ca3e492828a78e722d4a05e8cb846a88f5b5f04e8136a64a1755c3dd3a0168b3ea45968285da0f204e80a65c3a2b2266898a08281d62309f02130819e3ab8e9aa6b846a11c9c266e2a05d5c3cb3ea45a17674e81f66d7894224e888253da29e39ca05ea7184725c384f25ef5b5f74e81f62cf968283c80a6a45a17604e805a05a8e9e3a19b5e8a7ab8272cc2ee9c55b5f74e87f603a585774e9e628b2a9f607598568ac820a0b69f026d7a5ce222a29e39cab328e0a39e817824a2b7aae272c65cf8af813674e805a05a8e9e3e48e869cda29e39c9f626e05b5f74ea9f60829f0226288c26d7888ab71a29d6d7c13674e80a2075805a05a8e9e3a58e863aa819e066831e0bda28a6e0a5ce13e875288c83d20f1a05e6d7a0f1973c3b67019c0a92eab1e9739969615e2ca22198568af8cce1ff9a55615da5e245a2ca615846a1238482817a1766e2a91a118ac71615c886a7d81d6016817a3a7a3ca3e4999a8a78e722d1a05e5a08b2e615a8b5a7dc99a8ac81f6221a9f3541894e53a69ef22188828b294068a769e70779f01a77c886222a2b2a76c82a8a769cf8b39c1e83c69c774ea05e7d883be2cf968283c69b71fb898da48c886220a921a68ec020b669938e59f01a5ec8f26b56977b2ba6d9a58df020779e61a56ed468af58570efa0f1064e95a615818206494d5a56d3ca586818a56766c39b09601a51c472798693f448a0f1a48e2caae0a29da47caa2b2468ef5858c36589641b30aa419a38e232817a7920f4912274e68db582a5b657a45472b78545a25cc26378687b78aa02a11ca13da1dde2a80a848e88a687311288ae29fa73da1aebee9cf685b4fca3d602382b1237d2fe2376507941a61da10e37eb5989d1a0cc6fe987682f814855e8746807a018c3a30f9a21a01da463109a1d85bda0a1e19a1d3d2e056796847285b45cf359a3863d285cda00c8b6084886259e67fb194827a35dae66b2ba94696c67f34288f4641967e361f9d395bec04e06c96fa60167db2ae877a1df804ea9b81b22448e2e0c467cf35f8ee99e2c01e9e267b30e185c19e9c6da1b195990ecc3b210b678b2189881247c91eaa06353391a3516f2c3be6f240fb37580f99e1ca9aa0064872c5a4852f0c4762f0478f2c7878d4b4c1364b45f370829f354a9c61a4a944d333284d1773ca0a773645b0f3ad1588fc06288f5b53222a4596cfca226d4599b0199b3d5a2ce4a6664e5f02f8e5d21cca6221c47cf0829689057c05a05747731dc87cd3d0c6e63d0547f2bb947d704dc1670455172a39515636c3ce636610b391a1098d4ca9ab8940fb1ba80f9134c4d28d45f0f0349f0d907c8d2137a41d35ecd7aaf844e732384e59d7c22e6a848ef23b8a25953ec2aa775aa309ca54e6a853631de877e4d8664b362a94d276c9da9926243205812d86de24280b857a86d675701389762a64d5b3568bce36d675333ea2b19d1cc9e9ae52b332389f24ac5a8b30d9a899cfe3ba31a673b2f881229ec673329d8315435cc8e435671f2f889cd9c6c8f62896703187a58552fcd7652f66db993860d9b2c27603f82ad9b0d5f61e195f99a4d36611288b61e6a691993ca2690cadc193be64e3375a672549a653e7e4ee45a48073e7880590fcdba90f8dc1977e5de27066a72cf9681984cba22025367318a8e124ac92a4d965f3117801e0dd65e708382a1966df62068525b191804e3918d6e2ad8be236b905a49689aa924a55700c826e1fa634b2bba3492f2cbca9b3654395ca6cd16fe1b283185be887504729d83053ccc52e41185aa3cca48f27a89e6a9963ab08384498d7d60a1ae95e98d2cafa32b626f1ff97b56d9c9423365a8b2508cd569fe71206e8051139c18a1395a7b048ab7969dcaf62c08cad69bda8a47acd6647a5a53aa98991051d2220515a1b3718d6a3574d830ae8dd61bda35d326cc9a36059e3b3ba6cd18eca9637486926d9428318e8e4a1c385060a053873949385663c646966591702288b95b8cd665b858732968a7a22b539f4e7939a0145647048a9ed4e1e5b22f98652ac493853d8ebc23d8a5f14d9c1929794fbf2d28fbd4d8c9120134ca735b8e41290da1a61c96469239a7e59d998e3599a7a2a599160eba6321ada61e08fa0ae09c99e23759366)) (q (ReplayFast.packedGroup 6 0x150e05e15ba2ca4bb9d3a798806e21d840285b9f0204d81763a7a3ca547a79236b829e8b485427e4616f109820202b814aacda442b0ca95204ba696344a51214952ef8178b2e79892ee802a0f14bbc06215b88760efa8ca3baa3e64bb600b7019c0a773c3fa2e0cb820eaa9b203280c6aa54f7ba3e8f7a05a5d5f3bea29d5b5c46a8f5420702b8205106c83210655070168136908ad1945dc062a49a23d44ec12e02ba9e533bcb2ab72441b33b8419403cb222db838a40790228f88ede0e480027704ce7339a32d3d5c5e28a245f317c8a25204cf56251a1c11e4d13a54146ab330a8fd15bc56e8a788122d486aa403856e8a788122d49e62817879211a84728eba1751e4c56e8a786aaa19a2be1e4882a8ac88120ff8aaa02287762c89e6201b9b5e2068e9e8f29dc20f0a0f20cf80b245d481b059894605d46ab15ba29e1aa881212ba37d1aac56e8a788121aa8791003c05a8f98e8e00381651aae05e7989d3a0168b521dd87ee5b5881a07da2b21aa88262c8a2bd5b5e05e74e846a11c990285da2ce305a396a4596d67c08cbe8af9f622c88b6a72fed1a9f48bad206de626d7a05e01681663a78e968f28e8622ca23e8af881a7c0a4a6802a0f1206ccfea45a1768179e62b46a44a0ed83be0f4a2ce83ca2322dd99020cf9cbe8e8a115204c56e8a787921fb9e628b2881220aa866a77881a1028ef972cc13a2ff9f92312806a8fb481b8afa2ca8ac8cce798a05e5c1a0f27019c0a2069f020fda3c2a559a5709ea4315c1c3c20e2a7ee547481b123806e2c581e24b497060f0a93e8b348138b2879215ba29e79888122068f9711aa37d206c56e8a79e621e4881274e87ee206a2b2209a2be2c58f967c09f368b38cc2693a176636a0f20f88ef9693c49aa464f9715ba29e2d88096798805a1e487eea6b8e9e3a1ad1a0eda405206c56e8a79e621e488122d8809674e805a1fb81f6221817a3a78e8690183b60f89216029a0f1204e05e1239d3a01687ee204a2b2209a2be7d8a23e3baa3e6a6b9f027cda2ce330a8bd204e05e1238b2e74e805a7019c0a07d88865c1817a8b38e9e8f29dc20ed9f620efa8e22dda0f27738da2204456f15b881a3e5a2ca648cb56403c4ae51e4f9715b881a1e487ee798a9de648a2b220ca2be3e5846a7874f976d48f9640f8b2a403a48604da2ce7cd9f01648d92211a848251ea9aa85d8ada8afa3fa7c0990f04d990d648db523e5903e2ca900eb61813a04da2ce85d9f025c3c49a703456f7988792206970e8b2a05e6d7856e11a847285d8c168e596d67c0a2be643a2b2342ab39643c1e25c5456f7988792206970e8b29b5e8178b3a01c87ee40388828ac8d0a20ca2beacea176643a2ce6489f02a58856e91259237019c0a02b99220ed83d60f0a23283ca3c20e885ee90c59233009c0670283623b6a3e222cad72111a0f213383f68f0a9568a285fa90c590f7cd91227c0a0f20f0ae2e3b68361403c07240387895c3e05e01c87eea779b521238f963e6903e3a9817a05d813a04da1767c0970e07ea2b15c3c83292ba2be921a2cd206c792206970e6438d0aa27590f12b878291f88455c3c81a74e9e6201c87921fba2ca2ca888a6d48f963e6902a3a98e924bb846a120a17622fa0f25c3a2be0f38b6eb468bae7c08cc2703a2cd5c3cb4a103837653ac08e0b652ef07c8179206dd3a79880721e487ee8178b3a4bba2ca6d794068ac8d0a70986ab6d7881a8afa23e1aa8ee9206cd0a6d79c067028b3ea45a17653a81663a7a3caa3283b60ef83d283ca2322e09dce368881953ac1d607689927c088f2929a9cd501c1f6220a8cd4bbe05e74e80722229b5212392ee3e69f620ef8ea683ca9ae9299f01081c20604b441b2dd8419499cd4e154441b106a5d5003c00e4854f57a7c8942aa747937988f561e4926633f8d0a6d7a2be8ac94068a797160758f5679887924998d0a8aca9ee33fa2be6d78cea01c97161fc8b1e07889361e29f026938f9a8e5990e3a9a176817847205d52671e48cbe3d59e628b294ea8ac820e3448cfa263a2be8b38bfa643a05e5c39265643c40a021812e02d80ae2449753295abd55c3de62b4f83d67daa23153ae2ca245a9ee53a81d614082027c081365c3a2be346912283c97168a78e7281783c24b457171fc9a555c3ccf2a19a9aa8b3a29e81780722ca848e5c154eba7ba2ca5c3a2be07e94ea1fc92678a7808a499570fa7b8cf2a19a2ce8a780722ca81fa5c1846a123a9aa817570705ea3eab6147933d59e625c1a2b2697a9ee1e4a1c28b2a9f26d782020b6a89e020a05e9c5a29e2cea8ce1fca2be1098b3e90eae2a243570708389991e4cf567988886870a9f208082da7c081361e4a2be33399228a78e7299fa39e8e0a05e0928adeab89d5d1e4c886870a9f20809f0204d8426a19a29e01c8b2a0a4a38a05aa8ce3a7894e3e4971659287920c782f685ba28a13e875210097513d5de6274e970e3d5a2ca33f8d0a6d7a2be8ac87fe07d990e140850e695a29e) (ReplayFast.packedGroup 6 0xda813e15b887681782fe0ed83e674e912283c83c28afa43a1fb882e8a7832a01f8b3a1e2a1763e68ea679884cb11ca16d0f9e05e3028cea03483be7d8a9c683c8b76929a36e32b42ff817813e0da856e21d82fe74e832a85d9e6201b847285b8e9e8f29dc20d88b228a7a2be109882e90e432ba85813d0bfe05e15b887603480620bfa0f20caa2b20f9a176798847285b8e9e3a18f790f9c13e0da84a28e59f02798986e3d5432b034a05e04f856e21d889e8a79e622ce832a85d847285ba7baa32432b04f856e79888a20da8cea7019c0a128a3968ec9f0205497fe3d542ff81780d20da813e15b8b8e3b9885a0bfa8c60ea83fa8af8f0685da94647f42ff04f836a2e38ee633a856ea2e89627989f029a98f5504fc56e21da2ca0caa2be2c59e62401813e0ed83e674e82fe8ac844a3338b628f49732aca846a72ca1750bfc36a0f99d3a448a0f2401808604f83b615ba2ca79888760838cfa0b382fe7c0a17604d84c2120a9723c4a3e68f7817201ca9da44e43e704f83b6401856e0daa2ca0caa2be798887601683ce0f7a0f288ca8d622f83e67c0a1768a284828f78ea2132413f401856e0daa2ca0caa2be7988b1621d813e74e9122102808683c8b6e1c4a2b21128cce2d8a3d25cc846a85d8bfe9098c4a7c0903a08080ae409812e1fb8bad1c4d12283c840a0838cfa0b39f020bfa1762ff848290942ff126851d0b3ccfa08388f21f3ae4e14987120b3413f8b2832a8af9e622c5805a04fa0f20bfa2b233381f689b42ff0caa2be04fa0f22db856e0da9e62016900621d82fe7c08136076816a3a78e6a8e9a176224c49aa0d42ff0da8cfa15ba2ca0caa2be798805a40188767019c0a1f3ae4e5c3a1768f78e9e39a8f923faa73612fa29e8a2889222682fe38a8a8504fc36a8b2832a8af9e6240183e2a3588be7c0a17604f81da6159d5d401c32a8af836a81790067d883c2a4f500715b836a8b29e6201b848e21d951e3baa3e685b817685d813232d441b0348b8e0f8a8d60eaa3d27c0809e8a7ad469cd80663e68e9203b81d607aa752147432b8b2836a15b8cf22dd9e62485832a6e2841a0da83b62d29a4e85d8b7633c9b8a1fb856e21d805a8f78e9e3e49b52757432b48583b615b836a802a0f27988cf28b28876817848e0ef9d3a0caa17612e8bfe85b8e9622c90067c08202147432b802a0f2485a05e0ef9d3a15b836a798806e8b2848ea3883b62dd8cf221d9ad65019f028db80aa04d8bf205d8b463a7832a8a754076b5885a936820202ba97a052852606fa6aa22d521715b836a802a0f27988b7633ca2ca501a05e2d2840e6e29a4e85d9216106dd3a106882e112521715b8876029805a4858e9e8f75a4f1268c2297c52171fb8f923a19b52485a29e209a2b1501c56e0da9e622dd8cf28b28876123806e5478eea8f9a16e05e817685d81366b59f0223c9b928ac844a07da89274e432b01f83294bbc062a328eea3a38f79468c42246885253dec0a6150c1fe039436b15b88768b385420da992274e92ee8af940683c83ce7989b5e0168f7a7c0a396b889c2aa44a29e3bd889e3a6a2b207d81693dec05a0768f79501d2ee8af85420da992274e84ae15b88760f8a3d2798a29eb519b5e2c7a8ce50181d68ac8d0a14752ef15096be0dae05e0daa84681792ee150856e8ec9507054a7693d5e2be15b887674e9f6207695061ffad46227a2b10dae05e15b88760daa2be2c89a4e85d8f5683c83c27989a5785ba7baa2d4f5715091fe74ea2ce30092ee15b88760fd81a20f5a2327989b5e85b8e9622ca44a1119f021338f56a5551ff15b887688f91fe3ba5a4f817836a8af8b22150a2ce8e59f023c1a0f20f0a8fa3bd8edea2d9e610dae05e150a2ce15b88760daa1763009a4eb889e626d7adfe85b5a4f8b3856e21da4a67c0a44a3c491ff8f9a1c10dac54233fa05e4bb8c16957432b3e4a3ca0ca876e2ce91fe005836a08d829e7e452ef150a2ce15b887611a84a23179e6285d9b5e300a16e3a78e968f288b2111a44ab8884ce7c0a28a929a2be2c8a23ea2d9d3a0ed83d6080a47288c45431509a4e11a9e1e4bb5a4f150846a8b3a2ca6959a4e85d84827985a4f74e856e21d88be83ca47e8af83ce798805a6939f0207681363de5a5715092ef8b2a05e2d7c48e79845438b3a2ca15b8876150a2be921903240e88b23e492ee8cb9d3a695a0f22d7a1767df813a7984b5f10297321268b5e2d8a2d28a7a416b009f91695c40a7019c0a22fa1769129f028f09a56a52632f4bba2ce15b8876921903e8f990328f8a32e83c83ce3faa8fab889a4e7c0632f15b887622fa176798813a01681754bbd2ee8b361c3798a16f01ba4694bbc56e21da48640ea3ca8178cc22fe92ee83c83c25479e614bbe05e88f9d3a15b88760fda94a798806ea30abae0f5a232175829eb5245438b285429f89e628b3856e21d805a4bb840e1268d51150e2ca8b3856e21da05e798806e15092ef85d813a05d8e9622ca44aa5c9f02929ae21))) (q (q (ReplayFast.packedGroup 6 0x41aba91c1dec64ee86fe1c169b352b93e61be9461a6bcd6628c95e5a18c9529fa679b0ee9cc5898e09289883d275c4f271bf8c863c945cf4f89532517952a1739485978e2ae3718dba61f9779529e5e25294f6b581959a583a79a3218f6aa18699318885c17bac3861bea0c97b1c7021c15eaf7ba9ec60ee9eada5eca1e0ab69732a48a8e290696f0c695e1a48c6aeb4047a309487a2a4869632aaa551a4fc52e170693314b86928766923a89a379a43c31a56c67c7925a7c692469070c69609a38c946a38478b3758d661e268ff87d8662861679b9e6a79e61367f3241890a1f7a4d96e6c3a6a6cab1e2b58d726e6645f0e983a22bba45d7a7de963799e9d95ee61e353a57a427470751287064f05807099a7f24fa553754d9805a3dc31a52a42ab928a3660aa9aff00c9afda38c95a59268d757295ba574959254f8c8673268cb323a58da31e36e69e62afafca2ae0ac68bb1d5a231a27ca0e0ea6613038a611a26cc869634f273c9a3856a8c93aa20422f08b9aa1973c95a973688b24d9a2d978cd9a9785ccb849894e2e8abf55edcd9e36c8a2690d9cca8059fb20f39ca5411e6523f1a76d0b2cabaa559046ac7422f09c8aba0b2822e0c1854a06c8aee34c97b587bd46a52294829cb9445070cc861bf81c287b68733ff90566a265e75e19782b0c977d547c3c254743ef0fb8b81403c3c240358130229811002c3d600262ab392a2a9569c58256954bf016a9ad1aacb161aa525b19194bd2efcbbe496655709ca5e53ccc6823cc5abf9bb9abd5edc9ae955547f0f397b5461d186a6c4c1b3928c19002c55e0024a0f35c947d23dca0e23d4ef30f38ef18fde3f65ea46e312b86e13eec0a63ee686b13e850648e670f321a70da15e8962a154ff0c894fda11c93668567ef8919c120eea06d9f8ca2a0eb669b1b1a6999f4de0e1239ffd495c93649566cf35b8dc29bbaa628ffa6cd9eeedf614760ab28aa931200c31a52c47732538ba21dc8801678ce46a0d99e14d1c38610ca0a939bc9323229345181caae1818e6d37ed6260c694e1310c95225199fd2a8cc422a88df99ded08e254a779469ca96469a96d9e9c41e37065170aea5159d4dc2270e888a6ba674f0f09ce1183cd7609e8646183436fa41836d9cac7bea1c4173a95a8f605c671730e8c42592670f3838e123738dd6359995d9aac6de9e9669f98c865691c669b1bda69965ed97a71781de722597b07c81e6764436f0dba90e65e669b1bc959d99fc9a2a1a436f0dba89a57665d3191a5d198ae7ca290488f3eaa52222365f3a8686d29c065dfa8782529c345e717a85e5976ca9e9775f3f90ca3c1739dc567cf9ce57a0de8276781f67c55e8307a81da7a065d79759dfe07a9d85975c1da07d9ed9973c942534659b3a38541921cc16128856e31a628f072ab9e053890161bd86e8a345f317b85f191aded611c9ea973adcea716644324e891a680478f019878d90eca1aa22641f04d9175870e41e07ea1c1398ce623a0642735b8db5089c226924641f79381f2749628f8a89d261fea28d73adcea11c9ca9905e16611ca04d903c2be1c85f8f20b808a2fc853a0a48b7d2f9cbe62f8812d6c7c9027e387de9ca5acb0049b1e6b263d707ba3d58fbcb4eb6863eb8139e5211ca165856e042856847279163d707e9d8d8ebcb8eb3ca74d15bcad62b6856e0ea4f6f02180b298a812d134cf6e134639f858a856793638b1fb899935fe8fa35f8efd8cbc1fe8a962af021aae5106cda20a6a5e210647130298711552d54a76381e671662ab35b84faac1626f0f1a229870c1fe716616f296a40d816ca5a9a7600b2dd9ad55e9ca5e5e95f7320ca0597d8caaeaec5f5f2d2a3fd7c0dcea74b84827165d5f2ab9d0fa9c8cb572ce0de85884c68aa5c2b164a2ad701dc06976a0c5701dc060ef9f7280a5c0772a83ba7435b9302fa4416d7cb62025a40613d8f2d693caaeaf588b5631c01a2b583a961bd86e8a487fe748586f1fc87f674a570f569a0061589f39569c55e1639f5d552c1de07c9c85547cb6e2c88baa9fba8b543dd0f663154078608d5d494defa763848e7aa52171239e4543dd0f60f083ce72a51ff06195a544ecb220f69b9e88f50f78139d2a0efa0e141ae19a3fd50078a9a04a1239e4d3dec1360769855086c21a0054f5739c9b923964f432bb90f53c1c46a1164ea31ba87025814e878dfae4932ecaba49443170a18315324c31a5524b872e18cb915bc02e117407b3e4807905ec6429a6417341a860d001c1720018179105c41615b478b0998f411c4c05a03b4303052830115beb2a0b6441b41b812d0f9cbfa907436b22cad710cacb6a2dca0e10bfc7ee1ee41bf07581bd05acb72324a91104fc36a04f82fe64884ae2d59d3a91fa2be05a83b60f3837683c801aa42416b0da813e0bf84ae91fa2be6489d3a15b88767989b5e016841a83c80a60ca889e8ac81f61ff816aada80ed0cac56e21d813e0bf84ae6489d3a91fa2be7989b5e8a7ad462c781f2a3342ff) (ReplayFast.packedGroup 6 0x5d392669db8bba0c68ff650ea88651d509728a8a8e42597ce24e87864568abe34f8ffa3e8865297a5097425a65a561509747991e20c6943a194909551dd4765f7552f9f7ade606a552b8409d4a0f3a2e5520c2bab7c4a370eea0e119dcf723df8f5a4008abe28e8a3619d523b34f8de693b51df2a5aab1476ecf60684f239a58f21306e392b2d42835e28c1a04993160a0958208f817e47791daaafae5606c97ba290a97295397d9306c282560a6321ad827259da0aeb49976a5fc974a96d852e42890aa3d1900230697ba19381a20e1a991193c64eb874c1b47691de0a0958259d976a1c383ae201c952a2085511c3e6d262392390a0c70e5fc82825da82661c08d660c781265e2a5b60c690a20eb8f465d2850614b97c206842830a0831e9fe81250a0c6465e2870e5fc82f25b1831e0c681260eb8e52b9982826bcaa2e5fa80d25f697ba69681a228c88051c3d1de476831e0498e4a520976a1c38c1aabf54830c781265e2974a14b85ae3928652980a1c60c686220eb8506068428347791da2f497ba0a0a4e2a70825e520972d0a0d1da4778bd25ee8a3251d8a4224ea8263fca53e9b495825cb952a0a097f2154a7fa4268e525fa4bd3b6ca6ee2f4a52954ad76a099948347787ee51d8a425daa6ca28ca97224e974a2af8ff23cf850606883a21888386834906639297f151dc96a998544b5629f614ebc81628953abb6a93aa826847e7ff53ab11b848a86a50b30c8831e42c539775c83be84653937b69eca4b99f154e2db4e70c83da6ad52ff0839cdd3b0df0e7568ec272d52bb0f39da94addac66c352436bb9b4d434cf2675f84927ad4f2712284867664ecb76b9df20f59e01217c85e22d48df09ea64a2374e176988b3e5914d8b8dfabbd237c27a55744fb35d827a237ac7a66341c313e81c1201cba22019241321cada1194a0f01389722a649f31dda56201345877d6855b56985861569f311c1c706a6c49d33bea816ab989d1208d2fe0e941c307086131948e1613fcd7609ea4e20908d8ab30861113acd7609eacfe92e8612283a94d09fea7e91841c3070827e20884ea66c94aa13f92ae60c8c869e399964ad92baa48823e09ca512434824227c9a7e66744eb09f81c213f92ae208a78e13a84fe4ab895a9e38eca3c98c360afa4fa82b86b6321a6b69c34f2765581aa66897d22904ecb06a99a265897d266944eb526894213a46afa1ca82113ac1aa668948e5f483ad09fc1c2a3d81c220884ea13f8dce2a592ae54d8eca1ab8652a48827e3c9831a5654f272568a96321831a73295ae575912e57797d2b6ca7fe5784ecb1ab86524f0944a436a9223b290aa400a126525adb28dea4769da83ae52687a3250a65113ac1c2208ad11070c4ea070a78e13f87a23c98d66434c4fe0afa78ea48a4fa82b823e668a5121ada97209090d22788a2a4e593926a58a42a06a6be6a350d33da99f2ab09a813dac95aa264f27359945e54a950a1bf8c866688a92250a7e296347a307084fe9e384ea20895324eb994a4ea9a866a6a92208fa51225199fa925824214ba81a6268cb2264a1fd070c4ea070882259c93e213f966a256a8da42a9002994a9ce59844eb13f90d213a81aa1e882be9e3a92293ea0ae08f99a209ca5121ad8232090a61e42790a642a8bba41590023c997724e2938e2909a7e69b4f272568c869948a4629047a306a82be93e99a294486b60eb823295e44eb43481c220894761ab84e913bc7a291d44eb2a586529e7827e98784ee429969e4158f6a56495caa358c863c984ea291817e570a36e56f4f6b1cb86225b98f6951dc6ae4f193be4f7869296d80fa42782b6948a76a9f293d1434c4fe07088221ab90d252082be91d9475520d5d259b960e25697d2a73966551dc1aa0afa4fa9448232925875651da93267b54772a58a2a353a76e2ee8fca3fd90862af863225699f5434d3e652294ca668a51237486921b8c3ae173c23249741c30c6827e5e482f220886520ed85ce1cb9b36a48a6b2094a4960eb8a2a87b94761ab86520bc84fe54da922434802e00d8276b9680b61ab86521da84fe0ed838654b9eea6d59b5a9da862228986e2522948235ca11607061ef28383a55e4c27e0bc88221ab86525e4872e1da45cf13f85cd5e4c2f22088e5217383b60bc86ae194a922b6c83a21cb90d3434947751894466c4944d434c2f254d9eea188948a87b90d25208c86429a37a415a76a6a2947554bd79254b980618894815e4c6fa5e486221d59ee95e4ca96522979251d4823a488652a7a84ee208a85e094ac1e20ba6b1208c65239286ae09f84fe2ad84ee5a2a9eaa78ace62e0a922a63a79234f8b9a980a68e35b8d5e2bb8b0a2c18bf2950adb22088c7e8de8a1e9da82da08c8292a928916a76a9de4ab8cda4148bba9dba96e0eb69df3928386334862280f856a87169db8349ce20f49fd56d8cc366d8a821a73c6ae9c868f7a3d95e9a71c31a573641b9068465171d45692585c5686da1a3705ec71de877620d53bb)) (q (ReplayFast.packedGroup 6 0xb49956e14a8dd2b4e82321948e4a5a2a6de144a6cd156caae545452b051975616e812639291ae46aa9ea5a2a3a21d291aa051975646b85ba049865206a95660c6941a9b285125d3971ea7a8b9a0b697529c8ad0294aa2aa0a0a37a0568e6e0699745139ce4a236430ba5882ee447911ab9442630bbae51051c26204981460a099a2b3f830a0c6956a55ba5b642790aa9489002139957aae6880655d44e7a878d3e2a495665a585510c2c1460a0a85e1dd8262049acfe0948aaa0c29b8e13991b2507a6f2add988e7e0835206844e709881260518282b3f830a6e3826613994220ae942296d90a23d18d660518282094aa1e2aaa842b47941a14b80fa172867e15644e7359826204981460a0acfe094a85e62381a28f4835246aa84a46e862214a4353094a85e1ddaa1e2aaa6f2addae52ae2ada60bb875e1d18daea97430b0518282a1787760988126b3f99a20948aaa446956a55b93b69bc86eaaddae52b55988e7e0ab8a0bb82261d795661d1ab6d098c1460a087320c8831e0d482620c243530518282a17827a1dd8352446ad564ed435305182820cdcaaa1aca5090c2d56a46c91b6970941d098c552a86909e9488a960518282a878d3e952833506ed7765f4414706e81460498e020c8826255b91be46e942295fa6d2938426337581ba09895660c2956a9388232b4e85510c2c14604986821b18dd69c0a539098c1aa05181261a082be3758a2a3808552af68232938ad6906eecc6051c1460d4973e0d4826205181ba0c6942906ec1ba61181ba92e8112051835214497be47291ce28a80fe8de9266154a5da373867e0c2a76a5ec435306e863609e82a608c9af20988552373a942b4e831a508430b28a8a8e6d8426306e967628a8a8e09893b60c29586256866a2af430b05181ba59da76255d426305181ba59d9af255d41bb05184e606e82625d792ae5d683520c28d620ffce522f8acd10d4c6f25c8430b06e84e609885525d6a656427a52218c9735098c14628a8a8e2678d6609888c2013851247897be5e3a5b61ba90aa9fa88ceaaf9585098ca2a2a382622af8ff294fa5b609ac5125e342630518a8e267891614497be5e397de96d87d2427825ea1a9585097cdd63598be906ec4e605183fe35981ba5e3977e508831a55b825e5e1aa4209889465e0a5e68db8c7e05f8e12429969e235426328a91de154425f3598a2a2a3893609786fea32425f0c6a0ae55b41bb0ff8d661398a2a2a3899e96d86ea42890a642aa7ea3d18fb206e893623393b60af8262097a0ae051942a09c864e50681a21889065097c25e27d83060c2817e2399221098ca8e28a83fe35986ea9fa84e606e8936267a5b642a88ce4ed891a50b8aae051942a43090ba4288732231885227f8326097826a098823e82b8ed2193acfa5068016068a956925ac0214b83520e19fb1233cece09982ba0be88ce39941bb06e943a27094312fac2660ae8fa636049c3051942a96d90a23d186ea5058bea068941a1888386a4f41bb96d909e2ee8a8e28a8d661baa7ea0c6894606e957e5f28aae06aacfa08c926627041bb2a38a2a35986ea9fa89460c6814642f8aae42690968db91e2479958606e81b6b57509b55d91ce472909942fd1d2475957a426e6ae09ca71266a50972a38a2a35986ea9fa81ee0c6a5b6429969eb0c8c7e2fa88d6068acf655848d782b8bea47643ff13992ae46c91b65d6941e0c6956a0ffa65225189365d897669abad6208f43ff37581465d789b23fca53e5c886f2a298e0e5d98c7e25b8e522f8a71eb0c8d1a0ffa525139ca2a2a384e65d69096507895a2af8ff294f88d5425c4e646d91b2051975e425aabe55a50975d68dd628a8a8e2679b8e0ae90962afaa8a3fc89fa3b18fdab2282fa212aac65d9509704891b646c8916250893208497625ce9765139ccbe0518a2a2a38d6613985523739096508a86a55b8702964894224c9782979944a5e150973598a2a256aa4247744e73598cbe0518a2a2a3a5b61ba909e9faa522256894224c855218c941a5d097465cf944ab0c41471398a8e051a1263fca53e425a38696d9725425d75a235e72e5c8470f0c69569139c70e2a3814684984e63fcacba94f909a154470f2a38146849866b3fd8bba59d956615498465dc44e72a381468498ff294f894e15484e659d866a426a72e55b466b5c997d25c744e71548a8e051a1263fca53e3eb84e619a870e4fa95611c3ca8e8498ff294f972219ad09a8e19569139c4e69cba3865d644e75c89222235972a0c341470518512139831a505866a4e1941d19ad41a139850a15481a21889805139ca8e139866a0afa55a08fa0ae14490be431941e359982e1c3943119ac5124ed44e728a8a8e2548abe3fca53e139938655aa5b655b44e72a38a2a2548abe3fca53e3eb82be956823e82b84e619a91b246d97661c3e6ae06d99a919ae832154414728a8a8e47891e6425958619a8d661c3814650e978e1bca861425d09608c979e5f391e61fb8a8e26c8652) (ReplayFast.packedGroup 6 0x4a285b216f46df0d0833e6dea28919ac5aa070826a1d5866a1b5c6a61a392f119ac33a0d1a05e876855e1d4a8b9193c3420d1833e872a12e82c84be481463717285aa070826a1a3833a199940e1d9a289172c5aa070826a1a383420ce834684b9fe2157a13e1d99b7516ac5aa0708b020d0833a2b98c6a06e45bb1d593a916ad27a48f81c209a91fa0d0833a0cf869610ca0a67f8850a46083860ee923618da13d156c2763638daa41b82ad154cad6a04452b13a98ee06a831e57244eb372802a65081c209a927263484ea64da6f2add991a4f6990513ac02a65081aa57298d237482ba070826a49c899e28a84ea64693da99c990664a86522f444eb00a81aa57284ea65192722ab8652392968aa7a845e9b2a3a2093a37a1d2a76913ac31e63b981600a98d21bd99421948dca070826a1a582ba49c96e2ab292ae4de991ab3fa6f6938a7fa13a8aae1d3917912ec02a0d09015117c02a9b282b25a382dd0d4c6863e743371219fed0c2c30a63c81aa0c795cd0c2c652141981a06a95ce0cd98ba1be96de0e198d60c287621d29c110cdc51293885065b79af264299422e8969260681aa5738232093993a642979eafa991e9ba992d0c2c02a49e826206a95ce0c2831e63c8e4a00a927a09881aa573831e63c830a60681c209a85ae14196de8aaa08a4d1430b1b9994a96d90aa428909e3598dd6099993a267999228aa59227f891623387c6097992d013e5b64278f5e1ba81c209a868e14b804e19b82b610ca595013c68e03e403b1ada48a609402b61e802a013803a27c830a290938e4d28a320cd404f00e804e1dd877e1de8972a6e820220e402b26c802a1178c7e00e89f20c28a8e0d4933e4daa84e8499cca3ff919241584f24db8cd50d4ca2a26c802a0c283364d4915a49d8d4e4e9402b00e89f2013802a1df83510cdc45e31f803aa0889423ff9056a9a9a8a336812613c83364d58ba2467445f00e8a9a08293610d4e9ba080ab790cdc03a01389722839ec631f8b9a6d9430b0cd830a013803a43396a25be89762ac877627ca9caa1785121ca92964c3a8f224ea2d61be91410cdc30a00ea9d614493050c2c03a5a896faa75830a0c791490c2c03a5a896fa0c2831e45c430b00e830a5a896fa27c914d0c2c04e00e90ce1b68a329d58c7e5a896fa2ac8a9224e831e9638d66a7291310a0ca32a0740471fc9d4500ecae20a081c200a8f2e1dda85e194804e2ac8afe2c1803a357a9e20cd8046686a42e2f9a55e0c2a9c1011c1c22bf8ae23948c6a1d880450cdcae22c18776a178d5ea7881c200a8f2e194804e2ac8afe0ac82ae5dea42e36f8e52957830b0118de261242830a0830a44590b50c2e9be49382831dda85e0138ab2a7289a61de827223ea33a06a8a2643386b60a08d620c283224c793322a78a2a4778f6a25489464ca93064a3930d0c2c3224ce40472bf804611781b90a0c3ae4439106437884e43b41bb12e8af204941a3068959a61386de60e41a306886d6a5741a358386da57c41471b086be56a41270c2828228a8a8e068814609a81260c8944214a81ba98c8716507861e508852e1a085521ac8d4ea9f85a90c2c26a0cd81b909ac1ba051826a0689442668828228a8a8e09c823e47c91f614aa51208c82420939a7e49997e69db8936999426bb4981bb068814606e826a4ed958e0c884e6049426b06881460c7831a04984e651041bb06881ba1c3941d06ec1a214a814606e93b656383220498652392a9ea980956e6db8552374852e7dbad3a094828106ec1a214a81460c7831a0499442a78942234f85522a59481068c52a051855206e8aaa094a85ea87a8421dd8d3e09aacfab3f988eb4781a215685ba098ab769bc83520c2ab8a1ad875e5aa45bb2a5852a46e948246c430ba178776094ab760c2ad55156c1ba094826a62381a22aaacfaa178776a108146446958eaddad569bc830b0d4ab8a28886b6498426b06e81260c786b20c241bb09a81260c785522a5828214a8d4e06e855a1ac956e374aa7eb4e455b0c7855a14a827297fa7da96e9886aaf823218691ba3cc91b106ec282154852a09a81260c785ba4729576473823eb9581b206e977d16ec55214a8282353915a09a81260c785ba9888aae049831e154852a35386b255b975218c951642345bb14a957a08f81b206e9781156c14647d91f2563ae56aaf97d645697c509ac55214a82823538a96051826a5e586325f48dd24238916b4e90023f382329e8878215697c6048a5a5156c7820518786a2197d695897e509ac4e6154852a0a08d4e28a8a9616e855a52085ca5e0915a5df864ea088269193c52a3fd8bba5dc8232194a6ed172c5520a08a9614a8d4e16e855a5208a2a1728916260896a25f8abe5e397865df8ff23eb892a5c945cb2ab85520a08a9614a8d4e16e855a52091be46e8ab6194a9e25a2a6ca6af8512b398d5e94a824e9ca8546218a465156c52a353899e2a5975a18c97d237482ba41e908e3f68fce212a7a221e855a5d845bb)))) (q (q (q (ReplayFast.packedGroup 6 0x1bec762ac581c209a9da67d584827e946f39d6a4951b0c1c209a8762b184153ac581c209a815277b875a1d8982a157ac61182e0961209dd5054c75a1d286c21bc81c2118874a1be860a1b0845611681522b68afa501460b2858a12182ab16070826a48b9ad11bfdb2e6cc8a851bec1c21d8874a1b084621bc9b4e5ab9b4a51646f3070a8361d88d2a38fa8951b7ca862819aa6b3946db59a8c3e59346c31d686771d8981d193e01281f856680c46177869e2e1579dbd16fc61616f89361e4861724c8942256950116fc7922519a7116ae15689a8482790458735b8d761c7404b16185aa01292924cb924a4b085be2a594825a5913e423a5023f3823209497724c645bf34f85bd161c64e185804a16a8656463861a4cb924a161913eac692920ce834648498061be9336391871aadb464f08c804a16a861a4a4932e49282524c68d4e5dc8fd23cea51a4b0461701285aa195924a185867608c932e094864e4c68c3228a8d4e92d8dd24b0464f08c9322094931a28a97721938bba7d88ff64c48932a1f467708c93224cb930a25082524c686679948fc65dc461716a804a4c886564cb924a2c080262b98616199867636c8dae1b08d4e4c6a4de277930a319a3f2985467716a804a4cb865618586664c8918e2c0833a009833e2b9867682e931224c8ec225f92fe4c28c6620f8c361f0a5de4b6467716a804a195864d199d3224638a960ce833e2bd8ae64c08bf22538ba2a848ec230d930a193a55625a913e484abea4c4461716a804a4c88656463932e49280262bd8ae600d861619993022fc812e276894e2e8820e4c68d4e8c246671958122193d0ea0c6913e91ca631185c29a16a804a4c886564cb8b0a2c08ae636a8d9636b8d5e1858122ab5a4de264930a319a615185d18e00980364c0812e2538ba2083a30d16fcd4ea879319161c5aa01292924cb924a2c2833a2b98346967a6324c68d5e1ad8d4e781867e1b08e464cda506b15404b193858601286660c785bd161c04a08c8666161867e193861619d8dd24978252ac692a919deb1a4a24617161804a16a86b208c866619f864e1858b0a2b986da094867635792e24b5884e5e792fa94792cd1b6c232374925e0c8850209483ad1b0c33a0d1ab45012c5aa0c786c2185804a45b8d6e391ab1aa98abe11b5d51e830404b0128d6e1858e462ae8b0a0098ae600d8272967acca35782a2947812e997943e2949571012c6c20af8322199864e01280260108036442a59e96ea61a4e7935a4dc8d4e45646c3ac68666161867e193a5f20c8831e01280260108036436aa2a50fa5ba08fa59e4a892024a6817e43592a919dc23e1408966b82466716185aa1ac86160c88665161c5864bc864e6c286820ce833e0d1861e14ba1da82ca00686c8db287383c21959199161c58608c864e0c785be0af82520c886764b890e228a977250fa76a2ee92de62592d519dc61619385860c785be0d1833a2b98b0a0948d5e0c8a58a98c86b60af8232374ad3a0eb943e9da9376290870e2928e464e645bf19d9135161c64e0ce834616f858519dcdd208c8252b4e91550d3c3860d39fd519aea1e0eb464f06a86d5185c6161b581aa185c64e2a586161a792ea1b792060c88676438831e44d866a1b287423dd8f7e2ee900284992ce96e823209497724b846771b6a586439464f4bc86172c28b022bd8ae6185864e4e8927a48a9b0a08f817e09c86be1a0861e14b87420c88f724408f3e3d68faeaad85c219b937e131893223889e219d464f18586c21bf864e1bc82be48092ae0c8827208f90daaad817e4a8893224797d24a7aa224aa46f31a286f21d3852e1878dd21a28a960c887423dc8f763cfa522170863237c838634faa1e0eb91ee465474f14b86f248982720c890ca47baab645f921a45a89323dca48e19d470fa87921d1bfc61609c85aaac690fd1bcc6b698c46c306a86170c786c20cf83461bc86b61ae912e361827a18546f3459ae0644985aa0128026010834600d86f2ac6aa2a1bf871a45446ff00d80420128026ac6aa2a36a8656a879112455916a5a686311bcd12616a804a00980420d18036ac6aa2a14b871a87d46c316a804a00980420d1803639586c20c79126ac6aa2a1c894a11b0c6c21b1916d1b7eb1a18792891b5c31e449466b4be864e4a246671409101193cd860cf83461c5828a18545870ce83461619f5918dcd0a06e45cb483a83e7d245bfb528daa78145870ce8346161970d16ac5aa1d8802a16f8b0201285aa1d680260108ae62c2874a53c9236070826a0d0923e9ef91f916fcae62c285be35785aa1d6833a0d182525ab45bf16a875a17285be33f8dc516fc5be16a45cb16a8b022b981c231a85bf00a833a1d683462c0804a1d280260108ae62c294f2070826a0d09dee85f982a16c8566157928a1999ff916ac1c209a85aa0d0834619a86d62c0833a2b985be17286366dda00611d906284c45bf00a83462c28b020ce804a00980420cf8ae619392061b7876650394f2) (ReplayFast.packedGroup 6 0x189cf3a3e7966a189a4e214a8232094965ea7f9605189cf3a3e795a259a92ae1b28fa60c893de9b795560e1862614a869e93a8f723cfade21704fa756886ca08c825214a965e1a7861e5dca5be3f44f9f1cc8d6e2ada5fe98c8272387804a14a8f7e27d8f9e63385253e7c7323df824e012823e0908e6692589f609492ae18782720a780ae270814e149adb6265a6469a085be86e9bda892852e51699da1a7a2213dfc04a98ca502195a4723dacb0608b4f5f01289c13cec7323954f3335c8dbd3b4e0d6747a27289e98b289f477f1df9fda7fe85667f7436b8f883693b3c3c6a444ecba668365098cc22201402b00a8261306c02a30644ef00a84ed3adc02a9a44e8700aa75d399c02aa06422f00a822d05cc02a05c4e1700a9b1d378c02a9d94cbb00a8cb90c5c02a0c54dcb00a936535cc02a9604c9b00a8c9931bc02a8e84c6b00aa1092fac02ab964bd300a97990a1c02a0a14b5f00aae512c3c02a8f64b0b00aa7252c1c02aaaf4aff00aac6d2bcc02ab554ae300aaa792a6c02a6af4a8b00aa6f1298c02a9834a3700aaa75283c02ab2d49f700aa6d127cc02a98b49db00a9679270c02a94a49a700a905924ec02a41f48fb00aa571239c02a8de480700a8b0d014c02a0144753070826a1d89382b1884769f443270b6aaea3a1430b1d4a17678384867ff427f2ee827d09bc65200a826e070826a0c98252093804a9b488069b2a37a9da82e62a2851231c8506a1681ba1168ada2be8d5e6df830a5b2953e5a9abd214a48079b2802a0c9804a94a82d6093825209081c2144815200288fa218a466620820eb1b432700aa6860ac80fe14482da054804a59f426f070826a0ed851209b8326194a4ba9b2977a0ac83a22399c062698806070826a701848611b89da24ea55e3059c520f49df1201c1c209a8326194a6ca0aca4ba0ed83a25de88e609b9c062698512201847a2708c1699ea55e36f49df2b9abc9270dca27eb83c67f749a7269848a2709d160ee9cd9270c3d20efa0cd269c9c226983c6236a035269c9a67f249c372e89a71248805239cfbe53648077129daa0f19db51c3c1c2a68432709b9f6a075851209b820e080870e20188e60c999220ed81c2698a94e27089a62769db60f29da9276c3d60f09ddd270c9c20f59f75270dfb60f2a029269c1c209a847a12189a67f09ea27eb990e305abe67ef49a707083ca4049fdd0c9c7560c948e720185120708e150c9d9220ed81c209a873224e89a623984868189fc67ac84d602a82f604d81960c98ed63ad49a70709a62a53493b0ed9e527729e3611b83ba3b2a48677948e78898a368134807083826e69381c209a826e083880614e8af211882020488512697a2aa9fc453b14e9005201c1c2787470f0838202048826e14481c209a96d21c3a3ee2018c6e640a916304890a6979ff1201c51209b870e0708e16144826e048820e1c383b60708dc6370a5fa19c88e62a981ce20148e78fb9a191c3c1c25b4874e09a453b1c3848a1249dc509bc02a14483b607081521d68762012a85a1de820e0488112080893a239a3aa14ea8922d18aa6b8a964622da80235c8a6209b8a2524ec5121d6876207083b6a16877a04881523718dc297e8672002a3a91dec3b61de9186247e26224783d60f69d19247e5aa80f48fb00a804a29e8a8285ba05a0828092014acee05648e71d68009238ce2632a48db122849276d458b1629c2a812458b160858a81f48d74ab997630d996916ec1c216e8269231c7ee2fc487b9a6986658a46031a9869a5c0428f180839a0a34853395981d205c57e6c69bee15e9ba115fc57e5539b4115fc55e1649bb912dc4b678f857a78444b71578592788400b07085461d884b6b26857e12d81c2151ac9a0028c169578762371400b070826a1d8854612dac9a00288164908dc60548aae070854612dac9a1d897fe0b49d6d205daea11c9b49002c1c209a87624909ffe214854612dac9a86b874a861a15600481520b48aae5ffa452205a57616c8009214c1c215184b6b26876275b44b71d881c2698815212da4dea708a22370a43e141a7b912dc1522a98762070826a12d82d2afba67e31a8c1649048177a4a09211ca1a5201c9a26988b4e9cf8a1290f47932848db91dfc77e854855e84d477f164857a84a477ba76877a0f1a7991dedd1a0efa03d1ddc7561d281c209a874e1d4aa16ac2475f7fd848678247531d4846ea514753817847a776474f1d3a05e7768492826474f1d38b5e8b2474f12284867a5470f81e848679f46db9c586d91bec1c23d3415307086fa1d6876215f81511bec02a054804a07090429eba7aa007802297145971fe8ef115fe47e37145631be856286f857e89945631be8596158a2111bedfa27d985667de415305481c209aab1614aa80a1d8938205481c214aa80aac587621d2a2ee070a91aa0d830e7cba32a0bd84e256446f392aa56a205aa0d1b0dbde1639b01054c152070a636ac581c209a875a60a876205486c216386fa92886f1)) (q (ReplayFast.packedGroup 6 0x13f89e213982f21e8ad4d13fcd6e13989e20bc8b0e0ff804a19f852ab5384fa1c698f238f8e362968a82377aa62b77a86e09098ea3d08a2a32b90ae2f4a8c69ba98e1139c4fe13989e22c381c24388e5233484321bb874a86144ff13989e22c384fe31a874a2ef861a5444bbf144850a2ef4c6b1bb96c12efce520bc831a34994464e186ee9fb44ff1398e52070850a1d68bbd139c26e14a89e22c384fe07082ba0c684e65219446b0f8a963d844ff1d8826e14a81c2278865200284fe094a7fa0c6845a1d2a7c252144ffa70827613f4bbf60890623714b0f0ff98c22788aa309b831a51a43ff06a83fd288ea9a0eb43ff0c783fd161ca22161a339278c1aa0ff47a31ac85010ffc7a21ac95ce56c8dd20ff827a2a5804a19f89e24ef8af25718a2a2c3852a42b95be2a88ff63fea5223e8a7f637d8d3e30c864692e9f62347968603495c22e6983656e4b0f27885024ef49e31e8832256d49a73618ab609e804ab32864631a8e469b98c96663a54630b82aa9b647a357383fe56c81c2b3f826e57193be28a91a64e185290ffc67e278826e57393be2a595b226995d20ff87a2a87ab9a34f95ba9fd8a329de47a326995d21e889e2573826e4ef95b25718a2a469852a0128b0aa7a49a756c87a257395ae35996da995909e42aa522400a7b626995bd278c6b21e8d5ae19f81c256d95ce56c9ac22a58dd21e895be2ab89e25748aa23fd900a9488f829fd8df634f8c3235baa32aec95c228baa1e571867e45a953e1958dbe5648b9a39b4aa3070804a2a895c62a2ad4d2a8c1c256d8aae9948916a8c84b298195c224c8a2f1408529269caae3748a9619f8bba948a7f637d8d3e30caa1e26995c5278caae2a5867ea86a52e42790aa34f8bba9489002a87ac925718c32269ca2a99489165e9844ab0682dd1e8c1c256d95ce56b88761e883fe3fc997257443ff56f8a92012867e0ff95ce56c87a23fda5229fda7ca34f852a35b8e4636d8b0e36e8c9e2ef47a3573804a6a895ba269ab7614095c61e88529269c1c2b5343ff0ff86b11d1c9e2470904d0ffd5b25738dd205495be19f8d6ea788d3e2a8908e3f387465718a2e0ff95b91d1cd6e393804a3568d5632689a61d1a6e143fcb162db83ce2eb50ef37288b93f5ec2222e42870a183053f4ccfe3418dc5384cb1e1fe947d232da323539a291b4d0fe1b4898201291051b4d0fe43b8aae260804a09b8a8a14386d208c82de29fab951b4c67e232962659c95ea598955a1b4a76e3f48f8245a48cb0c79a4a68c997668f8d661c082662678a2a9db8fc22eea53e3f58ff638488ca99451072a28aae09ea4ba191a4e25a180fe9e289c143bd0ee50f90ff593831e09b9a2143bc9762168aae144ab9527fe496928998d097c9fe1f1825d439c26a663446b11aa4293adc46a72749df11a89dd0c9c46a0c941273ad8125362c46a36241c30708125438c46a67850df11a9a61436c46a8eb456f11a856d435c46aa6950cf11aa9a1151c46a1514ce711a8ce5372cdca04950cb11aa73d431c46a4fc4f4f11a8f4d430c46a74050bf11a96ed42ec46a4ec50b711a98f92bac46a2ba50a711aa3b1426c46ab004d5311a8d51425c46a931507f11a9479418c46a91f504311a9041416c46aad0501711aaced259c966049501311aa919401c46a99e49c727181253f1c46aaba4fbf11a90113ecc46aa6a4fa711a9b053e7c46aa0d4f8711a9c0d3dfc46aa0a4f6b11aa7ad3cec46a98d4f2f11aa3353a8c46a8fe4e4b11aa3d1118c46a1184c7b11a8f850dfc46a0df4c7711a8c79315cc5604944af12b812531cc46a3cb44b312c812512ac4aa04944a71298125126c49a04944a31288125127c49e049445311481250dcc46a0dc437711a8375145c46a145451b11a8519147c46a1474503140812513dc4f60494c5f3178125318c46a31d4bdf3188125115c46a11546b311a86b113cc4f204947071a3813d1bac9f63da44fb09e926e191a4e25a184f9148c46a14844ebb39a22eb14426b09a804a13a831a53786ea1becaaa2d7907297746eb09a84ea6918a9614a9a3a35386fa93886e91bec232a7f99c51bad2ae52099c509ac26aa70827619484ff0ac82da01281520028aae0b78a7e64588e5116c31a6cd426b39284ea1d5865209b81c209a81520028aae1168752b00a3368df8fbe2f7ac65116c04a094824eb3b845a1188afe2b688ba22d882a1ef426b0128242093865209b81c209a975213f851e4ee88e69da8c721baa91aa0d86fa694a78616f85391bac2f2a14831a1c144eb13aa6321d584ef13a84ee3df862613a81aa012823e08c824e090825227d8e6668e94de68b89369948ff62ee977269144ef97f8e5513ac6265888e4a1899622070826a59a84ea1a98a9609b93de59b8dce19484ee3a8965e5a4ab9a58192ae58e86eaa6b4ea337381c209a86a6353925eb15823241ea4e294f92ae3a8a61d13bd66a09b93de070826a4578152592a8e21b68c728a9a91e266908e13b9002994965d) (ReplayFast.packedGroup 6 0x43984b28068bfe0cc8b260708baa4088fe68d58d468098fde1649325189d2a612ca01a808861a44a850213d86261938d1660746272da8cc204e8b26221ad8640c903a22c90267df8bb62e99fb272987eeb7b457f186857e33d981d181ce9a52f457f091861a05ba02607088523888dbd05bd2a612c87ce186877e091a01a808912a15f86261818cbe3078bc280786d605b4bc332f813a2ff8bc28098f0e3c58e6a3e48e76313a00e2d188265a09fb21318ece72984260a494a505bc13a05ba00e01ca3dd05bcb46209a3fe13c84262659ca623c805a7a981da05b4c1f1818cbe18682464a984b280686261f3877e04e912a1938cc680781fa1b5816e0168072729a00e1098b467e346d72dd860632f861a09192a612ca01a1f3877e2ffa022070912a15f804a3a78ea63e48e76313a00e2d188520b482d634e8c1e201460718682464a984b280686261f3877e04e8bfe8088b2644a857e1b58bc28078cf2312903e8f98606187859266392ad181ccf20709a1e2dd8cf212c81760b48606016a05a6279ca5189d12a21d888a18946d78088b2644a8f0e3c58f9239d8c4a31386d52f0e44a7df9ea69299fb11f3c49e4a946d721d8627221a00eb71864d164c31e18942474a98592157910a09186d6127a1351b5c61a12d92a612ca316070855e16487ce7428bc237782021b54ddf32f8b2e7b98dde083a2024b48cc60eea216448a0bd377c13a01b81c20598e9e8f28dde7704bc3157859207586d60779ee51b5ccbe1b58bc2377c3b614946d732f855e164852610983f644486d682fa21633384be880a21a4b2a1f11f3c1f204e84b28c583d243c8eea8f98ddd091c61a12d806e4a9910a12ca316157859244a857e127877e04e910e7b982461f39d0a0f4a92643c47cf15785921f384260fd86d6547a0bd1f3c0ae080855e164a9520a487ee7cfa0be0ee97065028be21b54247157859201281d607e81f28809d0a02b89c209182921f3a2164449f3ea549f723fb51130ed83f62f084c682f4fef1fb86d65c1a0bd091c1d62ff827207e81f28809d0a09183b60ee9f3e82f4247020ad3ea30a1fa21d8fee20a8246399898d443c4b28c581de04e806e2cb910e1408d42439c62a18890e64ab510f070910e0f5862a18886d65379492343998d443c13a01b8b2e350510b157859218684b612391068844df737d85921579bbd37ddb461599b1512dc4b637d510751584b21ac94563f48009438c1fa05b504f6ca9bae1579bd53d8d3fa6da4f436ea9bd21579b25153c54e700ae5d39bc65636f4d8781b8d868ba4e375bc9702a7f96fd37dddb21599dd5257c7f201c8b1e220895d23ec8fa3904ddf01b8165361e1065479e6d1b5c55e164a20915dc5767699f9e5479f4d15dc57678986d68834d8324d89460c89a1513fc4fe4964d5b050867e9454d4b8d89c15350e92677045d7175a45d334c1426f09b4a15e9c3d32bc24e270906e2fa4ac701b8ac523acab223a4ac704e84ca3a78e968f288b27708ac61114c9b6f19b4e15e9c411b0c6c26cc4c970dbab712c3c1422c3831e5c096fe5f496f12c3d55a55497d255145cb172a0262c3a21931ac36e1c88c2f8bda06e15ea1f5301e2f681b85a67e54bcb86ea03215ea2552efe0827e685768814b0f1699f6d28bca8a28bac592a2c94625094dd28bc9d6b0ca5ce68749d7275a88a53749e3278895a2549639278d3ce25393dd276c9d60c7895a24c93d5275c95a24c94d5249ec0a0c789d658e892659549d7253893258c49bfa8d83ae0c6961d26de14a897848278d49a70c893c525dc61a1d048df14fa3669138dba36f8ade52947c7048821119ecb5a991ace64eb44ff1c984e739183ffb328d6e2ad804a2f2827a191a5b266389a63258af230ba975099ca9e93941430ff804a2c389e20bc84e605098f61bd826663a8aaab538252a878a8aadda86e117a4e29b78d5627599329038daa36baa5e5b3426713983fe2c389e205098f613f98e219e852a28a899e37582ba0bcad4e097a672639425f2a38a2a26798f60bc897660287261dc98a2359a74a3598266427825e4284773191a4e292eaa2e09088dd19eca2aa088ff294fa72e60244ff0ff84e663c84e627882f21acad4e28b89e20bc84e62c38a8e0ff814263dad4e2ab8a2a26786f63758cbe19e8772395878213e89be6288232099a4f2359a70698690aa47787c629f88ce2458d82639414313989e20bc8b0e0ff867e13f8e4614a98f22a58bbe63a899e28a90ae6388aaeb53867a1dc878226f81429e847730ff867e28a90ae6388aae2678dd22a5a56263989329948ff23fda70a948884a9b58df519ecdd22a583fe19f8fc22ee8fca9c28ff6421884a8498df66378c3291941433508d4a0ff867e28a90ae6388aae2678dd22a592460ae804a08c89b6938845e986a6de6288db20b082c65b386e62769cde9b198de8498ff23fe8ec63d6a70a3e8ab9219e8c0605087712efca960ff804a19faa1e34fa7f64239002849ab7663744ff))) (q (q (ReplayFast.packedGroup 6 0x28aa6321ad82722ae8a9637381aa1a7866a213952eb15a50e2948aae4238d625269002289a826abbaace1f4949d03eca7641b88e5013c14219f86121b88dd601386f60ae80fa52a8a96288907a4238ec694f90029958e0e27e89e627b8c7e0bea87e3f6817e2348916212890a527404f184804e4f0897631683ad25dc04e18494aa1b88a9628893c298c86b637590923e0814209c867e497823294482a625d9491013c6e2050867e96d80fa4278a3a948804e4f88a23050867e288a7f5013c6e2292814201386b1292c61238081c295f46e31b88a4a4f146e3184948e1c086e1292e6321ad86e35318612523814219fa61e427a522b15866b34f8d4e19a4613184814219f94c637386c5184c612375814219f86c7191a4e25a486e1184cf6e0c793e23db86c63758c5a0eb861201286b212c864692e823e2b0a50202b817e517951a0b589c22928c8e053950ab2a8e093dbc6125384f4f1948252a17ac1e97e97ae022a7429ac4a2318c8a212b0c28a9aba4e29c489c122ac9a229b8a5222e8a4222a8a063458ac122ac8aa6b69ae221f9add3d2cf9612a415b0568051208c40e37046ef1bb847a2084f3311b9ab92edcf4a7f984863cc475b1d68fbe070475b070842a3d38142054875a1428cfe3ad8f7e3db8bb688bac9a3048c0e2aa94723708a1251696ad3dbcf4e0548cfe1d6842a3714f4f0708f4e2d58e4e1429c253d3c1c210a83093d2e15a11e8f31318cb023184f338569dfa11b9dbd394db4a6d38a851d9d456060475f3d2875e11e846e7744763a4194c510ac26e10a470f7b89ede3329ed910ac70e10a81c2394851e1d9876227782da9da82c63a94f274239002a1f4ea74ee89c11bbc6ee78a4777b6c89c11c3c42a0708e52709442b0708e521c3876206e846210a87763b39012694477f8199e6a121a27d061c77e06193e11ddc1c21d8870e06e8c221dd442b07087621c381ba1188e5214e842a3e18ece204a68a16f442b1c3876239481c214e81ba3b3842a3a94f2388a848278a4f171fea7360199801087c9ae087a4111c3c1c21d882da3da870e102840e1d9977a39b43cb88ea2e20f2a0f93b3e76a0b184553a9c91616fa36a2044e9b253893263f4e77305a4c9393d4ea0dd4e17437a56d384e22a0f2a0e51c3c7621c340cf2828a0226b80cd286e2b674b83de88a499f79f847a86548db0b6a76a02088e51dae46a1da45d32ab85d1233c8ce780849286848cf11f847a7a247576f99bea3309be11cbc72ea1d43378fa833611e8755208dfde77c848684f47773c181b91dcdbfa6b884866ce476b7619d7e11b9d8d1d5c46e772472f2369e3a121a0351bbddf211b9db510cc462405a45611543370cd9e010d4d0d2494425f5b583720089cd5060c1420978182341813d097c352070825e06a84321a5a90d10cc25e06aa9c5060c1820d481c205081ba14290cd060c35219481820d481c21428fa609781421da8d06345853a10a81ee07e86ee8f541830d481c21428fa629e81aa10c825e1d58f064048f9e3ef90161cb877638c90d22868182062886657046ef3c99d7d139cfc60b644334e1835309781d62c9425f0d488226308a7a06a95b61bb825e63d8e46139acca628871a5b38386704425f208835210c98ea28a825d10cc432050804a00a425f208835263081aa380872656d84322678a8e097877263998a21b98d6696daa8a23390a9349c91a9824823144843310c81aa4ef4433521835251b88225228e4e29e81c2050946a1a586ee10ca28a85d8f4e1dd48232a58a7a0bc835251b81c20508dce38494664fa909e9488e5214286529788d2620883869e49fd61228dea8478d3e3f44e130d4938651b4df70f69b49379d92e1a298c90d4c7320d48b25378c1aa5734b2706aad4d0d4c50e0c78de206a8b26574953e1408142012835256b827a191a4ba5a1811257395ba2ab93da56f4de306a8ba70c795b12c9c1aa2c946871a886866354b27a8c831e06a8ab629e814257384e6391acca56b9b9a54f83862c94a7b29e81aa602831e5644a7b29e81aa5644a7b0c6826e51149039d18a7a3918c9e8d4890290e8ba52c9cb2683c4ac711c8ac51b3c6ce8d74ddf11c9a55351c04a3cc445f012845d0d4c6ba0d44d2f255a611313c4061c34c4b0198e111d4c75206e4c1f048a6c501fc07eae942630d082612f0d00612c4bb742584b12eac5de9dd411304480fe174c8e60b943470d18d2e201422f2c189f694082728ce8e86174822d10ad012070439b0e68f6d106c42a1064ba73858de1003c1f60034b271a88501221cb562d28d1921bc86e201402700780260088f21214c3c273447cf34181b91dfc1d647f81866b940cf03380511b5cc5e112467774e9d7a3799d75189e36a6bfa785182c426080852515fe4aab2844b7007801a07142632dd8261091cdf605b8566091861a1df9106182416f12d92a61ac816d12dd2a6186867505bc61a12d824680892a612ca01a18687ce1df816e805857e8078cc22da8626) (ReplayFast.packedGroup 3 0x89387fa016876e2c7825e89998223da83b60f89f7a83380a60df8ef60578f8e08d878d0dfc0a62db83326298fea16b843a0dfa1be14cc53214d8ad1097c47a88a8f4a8938b1e0508d3e1bd909a0dc96d67de85622b5801a5fb825e3e285ae8f898a60eaa0cd1bdc7fa0ed83e28338b6e2ec81631fe902240a8f8e3a3a73605887111b8c6a6b17461310188210bec4269e9419361f84123704187061869e064426735382650aecdce0ae82fa18486c71b181a9184c69e06a42fb0ae8dce1ccad4e1a786c50aec31e2a587320ae93c2a86909e948ad4e19aa5490aec04ea5883ae)) (q (ReplayFast.packedGroup 2 0x77c847e2ff843678a814231d8532784443b057837e02983ce1fe80661209b520588f9a9168e9285180ee16a81d610a90590dfd82a0df8482124a1423d2a13d0dfd82a78c9df23d2847e3c8425f3c08fe23bd8f8e1fea73630f90fd057d82a8539e3a0cc847a04ea22a05095263d29ce6) (ReplayFast.packedGroup 1 0x978436120a0a20f883722b5a3c23de9ed110dddde0cbc3e20dc98c65b5425f057837e019876e2c5982a0cb8b6e02998b209798a616b843a))))) (ReplayFast.packedGroup 0 0xdfc482124a13d097c15e0df982a))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(1,18427031855117),(2,16524534708920),(3,7298686284197796361),(9,8319482702697093),(10,28637742225),(14,9024756326153279),(17,2143249838917807275016),(18,163),(19,25404964368),(20,11152187264132),(30,27297354648085),(31,20075361884197),(51,3806889842917838980),(62,8670633041662596),(68,15143560356489),(73,2236207099459114714156),(79,67205180),(80,96820),(81,8947705116393019),(84,32265831101),(86,1866189309661987540100),(87,4257883669536206893),(88,3331531247967499196937),(90,1035021001272032513545),(91,4403336421010860594),(92,1163402558148787021877892),(94,34420649641),(96,123444),(97,3717732369415039503),(100,17625267915401),(104,17480558345786),(110,31724754084),(111,10876906703889),(112,98860),(129,7367300248048260),(134,3662869445675231742980),(135,4511953606845737619),(137,47802007),(139,42548881),(145,4401787758883138093),(151,4257883669120702985),(152,16662252603563),(153,13378805566830645),(154,34556928064),(155,98961),(159,28681277053513),(160,92314185),(161,5710815382017156),(163,4602096584595959474),(170,4420577177693662352),(174,9912683102736),(178,12529537203862),(179,16452050558601),(190,34424312457),(191,15695472822345),(192,13148410945679),(194,17617463625773),(197,3428446532183594116),(201,27564001837),(202,8175715895529020),(203,43862573),(205,8175716446294061),(209,16867739158707),(211,2364179405611116288553),(212,8316453123545614),(218,13694354521346087),(219,17480564685887),(220,30645766701),(221,15690632595501),(223,3393192541202438669),(230,2134605538298818797705),(236,1211282291259095947226760),(242,2180901838849315994665),(249,2021525599668948495),(251,16041489551013),(255,34426708663),(261,16042289099429),(262,4205180239271236228),(266,131777),(268,15285306873389),(276,31586063916),(277,44897325),(278,17479212498463),(279,29576210577),(280,53302829),(282,16524814698541),(294,44911148),(295,49632812),(296,62215724),(297,31854512684),(298,49629740),(299,62212652),(300,62224940),(301,27686674053),(302,11770663865476),(306,18427031603725),(308,10527769230595599),(313,31858969133),(314,16865855118026),(315,17693168164894),(316,44376620),(317,63263276),(318,34422746769),(319,16587211760798),(320,63250988),(325,25813917741),(326,32262672429),(327,32256368685),(328,32262660141),(330,62971956),(334,8317830740090925),(336,9294245880138756),(337,32677943853),(339,32931671219),(340,32275024590),(342,17693847168135),(347,15759755529773),(349,1211068854340905466091557),(351,16868803955348),(353,64848031),(354,4402844527002415669),(356,34556928065),(357,1893942731504359945),(366,8316800356930724),(367,16520376819793),(369,8597930795157557),(370,9023990740887605),(371,5251077772703797),(372,14112768199812),(373,24877289639),(377,7825388319109815),(380,7825388317535911),(384,6766952514345512),(385,27012663876105),(386,16523997552265),(387,48063654),(388,34424312485),(389,3429221895360768524),(393,1125845419209259247800964),(397,16589494768804),(398,4405480046753333),(403,2254256258061101460004),(409,8601364097556),(410,9912412563984),(413,4620287248282221064),(414,2273370874226719927433),(417,8740169773),(426,12674016471191592),(427,8605130076237),(428,50428461),(432,4024541883443224629),(433,3302239154811205648),(435,12528183706175),(436,2347084628125394462796),(437,16589365020716),(438,8458289309571614),(439,2365695476518659649690),(440,13202745485869),(442,24470175377),(443,3393192548585730093),(444,1163753714054096768537220),(446,34549875857),(447,2309813509138560884772),(449,17617434470957),(450,7825384286268553),(451,2199349215276430545934),(452,4758337235311401481),(459,8316455813673005),(461,16383070518923),(465,25372274237005),(467,17623910795309),(468,31726064804),(469,4295746328356512312),(470,62232769),(471,8386822678830125),(472,21244213306),(473,8601573464827044),(474,3392699552106568206),(476,8318036898535469),(477,13837353429642),(478,17616925167657),(479,4258096020236303405),(482,2289943735009307167),(484,34423815864),(488,32396901009),(497,27970052750),(499,17693301363876),(512,13213483693087),(513,16661580728482),(516,16520107335761),(517,8599511342073909),(518,9434983906415620),(532,1755435869453462817288),(535,16249395454157),(539,605607847986846455372002443),(540,32131618447),(542,8950045873307195),(545,9023792652591269),(547,7516409657426217020),(548,62740133),(554,8495679841333332),(561,8460291869331529),(562,3826313674523967541),(563,8319477575875117),(565,4330646472777564214),(566,14112768201350),(567,1163919769757494812419209),(568,17693180545727),(569,21783972996),(570,8671807729409686),(571,4439367423132249231),(573,8811238056861839),(574,4602343361617165474),(576,17555867672226),(583,9023166912466985),(585,8458432407485521),(586,11759356200902175),(590,17556679805090),(599,2021312568896004109),(601,32400841260),(615,4258728094459787821),(617,10877021746206),(621,4259573489790382125),(623,14594340364372),(624,21782402182),(625,1903714676354543062060),(628,29583823013),(629,8458431321121344),(630,7261196034040401),(631,32274466349),(632,8458014440858142),(636,11151112998020),(637,21785029265),(639,67200661),(643,28637742214),(646,2180901768476545284137),(651,8460630344376896),(653,14659030946950),(656,28507678796),(664,11152858353796),(670,26670),(674,8457462789478976),(678,7473408096938129),(680,25919252511),(688,27831125151),(689,2677179156548109),(696,17557216400034),(698,11773622951469),(700,28630920337),(703,8811238467388552),(705,27020312209),(706,34288816802),(707,3825820894022377512),(713,50405428),(727,28630917764),(736,16041489551527),(737,17487961642190),(745,21223470132),(746,33200367253),(749,3429362083093314093),(751,4619016621939269685),(752,16868546303165),(754,2254256258061101461557),(756,7294317211491972),(759,31869737516),(761,8495464674823300),(762,12666163236996),(769,4620284083968179253),(774,14662524026513),(775,15970486029457),(779,4620284085851421749),(784,7191381592539153),(786,3947874490261513),(787,25953399461),(789,31871310380),(791,32408705580),(792,16317171189293),(794,1211272958393156921015349),(795,9024754053905570),(796,30644963373),(797,24474634797),(798,11773622946349),(801,60118666),(804,6766965536346129),(805,1211272021292313948530741),(806,9023996784363573),(809,34291178686),(811,4439367419765009034),(814,4438944379712640132),(820,9023995176643748),(824,34154076905),(825,8425382101751853),(827,3840053625231882),(841,11688645605759556),(843,5912704602285822481),(848,923131247139549877252),(849,16799020206264),(850,34418294974),(852,31316855341),(854,5663179370415287839),(860,33213237410),(862,4620675245844556958),(863,3908219319360009),(864,14183642997265),(865,2365369278349193542700),(866,8495679027880493),(882,8530935485383724),(887,3523665670982157),(888,32532510),(889,14166698261044),(893,9021721103585801),(894,13215383746624),(900,2180108992963930257449),(901,8460567142551597),(909,3825819436927176724),(910,2255782805314503227),(914,26485017133),(915,15693317753389),(916,4620497256889529380),(919,13150294198927),(920,9326884411413508),(921,7294318956584580),(923,33081643177),(925,16524543874605),(929,12253851887761),(934,14183085417012),(936,31451848237),(937,12667109059210),(941,32677140525),(944,4186670233074835497),(946,472901669232260212329476),(947,27564004909),(948,292715718191314819145861717037),(956,1894048284620626441),(961,61429293),(962,563654066035870157327),(965,3699591021072902),(969,51169767504),(971,30644972077),(972,7435180704028172),(974,47011373),(976,3807735784515075125),(978,51739301),(979,17624588452496),(981,8317833299724965),(983,39130246),(984,3429221895383317557),(986,32926673453),(991,31853726253),(997,51726893),(999,62740013),(1001,22995356205),(1004,31316054573),(1005,16867599420053),(1006,1803448045188423689),(1007,62215725),(1013,16247378249876),(1027,2021311946119204389),(1028,44899885),(1040,32927468077),(1041,15591579668),(1043,4023908566628858933),(1046,17689007431725),(1048,61164077),(1050,47409310276),(1055,30644965933),(1062,22591908397),(1065,31854498861),(1067,4405823643351099),(1068,21918982209),(1069,4331810448400815149),(1070,24474637869),(1071,22992989229),(1072,4511848055746156077),(1073,22591902253),(1074,2217886738614036542509),(1075,25277057581),(1077,15690632598061),(1078,16446950297133),(1079,32274501165),(1080,4830713963269592068),(1083,2236207099252552320044),(1085,4185966545633048617),(1102,3947878920768009),(1112,9021721387536425),(1117,1893062500639052809),(1121,61165735),(1128,8460285807450152),(1143,4477021050675262),(1146,8737996959279),(1157,3429357877514492453),(1166,3398638934126022139965),(1173,4474267026334222),(1196,8737996964399),(1197,16247771711533),(1198,2996167610654005257),(1211,1804292814123321865),(1249,63275703),(1250,9023172146958377),(1252,295133446826822899487391355913),(1253,4619860218466030117),(1259,4439367422055885961),(1262,48321159),(1311,1034912703361480397316),(1312,2255887530972703263),(1327,18422729284105),(1343,8950593766330433),(1345,27564005003),(1351,3947871134829069),(1354,2254688813903179185193),(1355,2032534157949327682108),(1362,12938356226065),(1425,8460291869319817),(1451,9019867572283445),(1473,2021454954838641165),(1477,3699934612167178),(1492,104124),(1513,31730014875),(1517,163168433442212736184398639031337),(1540,28105083529),(1543,9023991549872181),(1545,25817594943),(1546,8316179056717869),(1557,1967268540397655049),(1563,4186672297880359484),(1564,33743280836),(1590,1035020967602979360265),(1603,7226434788877),(1608,62212745),(1630,13075795180561),(1635,67233975),(1638,22279761463817),(1643,31316855445),(1670,17623384434872),(1683,31730014908),(1689,8458009869066769),(1693,32275012771),(1694,7473339247698564),(1698,25305574333517),(1700,2292234091281279519),(1714,7436844632406061),(1732,4477013123164703),(1743,34419863703),(1748,22279759104525),(1751,63277733),(1759,8601642184296501),(1761,4258728101983330349),(1762,16524007542949),(1764,14179207291023),(1765,31730015949),(1766,17622030176423),(1778,1840990801943611913),(1793,3393192273727485993),(1796,9020280427019302),(1798,63037151),(1799,3908425483557385),(1801,32274487341),(1836,2198916166027973785647),(1839,529875341137308366412297),(1849,4257883673281452552),(1850,3392699551301261832),(1859,32135805099),(1879,32131872939),(1907,31331034279),(1952,8388193296065033),(1959,9023998515247628),(1963,1755761188222988210702),(1984,4258024410770856456),(1997,32132929679),(1999,7825384286268559),(2007,8460704581505189),(2008,31729752721),(2015,10492576661261834),(2017,8319480007544877),(2050,16524813638827),(2070,33750620868),(2090,14595422990912),(2094,31192879761),(2134,3429362083093313581),(2139,33750622413),(2143,8316591373581357),(2157,2253931998887926067253),(2160,14318919776273),(2191,20080191621641),(2192,3591808188923841668),(2203,2180108988971741367817),(2211,4294758823563436175),(2219,32931664037),(2251,4258729331405103625),(2258,32677945038),(2260,8988608282337442),(2274,16520779472969),(2279,4258729339731867693),(2282,16245362598537),(2299,34421983928),(2301,16315022150309),(2309,2143215012097314281997),(2310,7826077119231114),(2311,1893062500639578633),(2312,9329083434669060),(2313,34426710248),(2320,7261750336723520),(2327,24474636455),(2347,16452051345033),(2357,13378666927266364),(2406,14255242344664068),(2411,41756808),(2420,48048264),(2421,7330050775458313),(2423,67480200),(2424,34408059045),(2432,34408066227),(2442,3508707612705854355515),(2451,8670639487536790),(2461,8989291306385038),(2465,24734933637),(2471,32260832912),(2473,16524545200295),(2474,21239726655),(2480,3826243861036168222),(2482,48308871),(2502,1182864577189960341856399),(2508,14525352717454),(2510,32399263889),(2513,34291180239),(2515,4617535984146598408),(2516,17623916841037),(2540,5586648824694726185),(2545,29577276595),(2547,20140179331593),(2561,8458293872984109),(2571,2180108781720246972981),(2572,26267918560815),(2577,3718156909890535441),(2581,2347103807877535061658),(2590,3393192548585467949),(2598,1173497929872745462831),(2599,14593269255814),(2619,3681703568247914526),(2623,4618383304024422971),(2646,4619862287038059068),(2648,55933087),(2652,55679069),(2654,52261000),(2669,14390073040969)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19f804e099aa1e34f85c2584962a2549fcea204267013831a050867e5848532254a372a20411b095816e050867e18f826621593ca576827a33c864635da4ba046812aab988ca39587760948aaaa17ab9a1bc981258589461b048cb04682562ad8e4613b895a19b961e0948aaaae686f1215c266095814298c8c5a2158e4697f8e2665b994e28b97d1215c16e09cadb6316a6321e2c71e33c8646938a4a2b6ca89e18346d31ac84b20af8aba2ab897aae5a16e29b85869c6426718f82562a5816e050867e16b89ba1b48e561e2a63209c8c5a1adadb6215894624d89be373a61e427a52237c8266232892a29049bf6899a3624ac6b2259485798c86b605088563fca53e9879a425f499cd215ca969948abe69096fe27aa61e18890a23d19066616478b2a5814219f962a1ddaa1e34fa4e641ea53e96d95f11ddd61e14c8d4e42390023f3a6529e889361e089ce58646d3050863e391825613b85ae26e895a19b87761ac84b21b4961ea3baa1e094a85e36aad1e3d29f411ddeb9a58786d309c86c519bc14219f8d4e5f4a6523fd8bba948a76e37b823230d95f299699b918fc14218f85ae34e463f0bc804a05b863e0c6ad520b894922abab9a2ad8e4635b827a33c864692ea4e243e867a1dd8bc29bf463f0508d3a0bc8256012816e19f8cf234f85c2391826a2a28c3637b908e400a65202d89bd170c31a01342570958dfa1709a4a18f8256589814219fa6de93897021e29975170c16e391826a1b485c224c894e68ca0ba68345c318f86d29389976050a6de5c0862201286fa68f8256589867e9948ff23b18f3e3d699ca1b9852eae4866e17084c261846d30958df918fc256589816e18f8e4609a8dfa0949a3e28a82321b49a22a08979e3fc9a0e3eba0ba68cab5261846d32ad86d2048a0ba307897e5f89a322878a02211821219589327cf8efa3b097011b4c25268f8a8e0939a0e9baa12668c8ff23eb892a618463f095962605b814219f8e566928dfa18f99761b48bd65c0878b188878a67246d30949a3e34f86d221d915a8e0a73a683463f0949a3e37e827a33c864634f96861b4915a6834257012822e31694e268f8256938a5fe18f9a49095e63265d82561c7463f08f817e01282420938e66618925668c42573169a3e98c86b6012822e09c816e0508e4635b8e2661899ca28b852e9948ff23fd8f3e2ee825636f88560a94257186865617083865c040b709e89a20948aaaa1796922bc935e095863e0a880b68904d3b0c689b9009c122307a53625fa436009a4063b04cf31918d1d2ffea1e26f4bdb13085952f5c11e2ff8e6d2f2c4963c787412d7c41e14548df07096b213d985d21be83a87d48172ad8abaa4a8722413481305b854a34d8d3233c8e31193c36e1c88f61159c24e9a1452b2aa8b5e41cac1d05bce0e12a88de0508da636c912a0b582d210a8d0e3958d3a3668816a62852a12c804aa87824e32b864e5a0ad9a2f2816e1ba856505bc14283fac6605b8f01193cbc62b8886d14ace0e12c842a237804a0508b4a2d08b463b282d63438db2a6288163668bd632ba6fe2f6a0fe14a816f204816e157864d2f6c8de10a8b4a2d08eca36c8bdaa62804a05089f64618bca159c71a609a1b605b855e159a0693c0ec6614a4ecb2d08b4a237814236c9129383c42a1ac48df10a8e0e2ad8d9a36c8e463b28222925a4ba09e84262374ecb36c82a609e822538fcaae3f542df23982dd383cd0e3954bab2eaa5c92f2c27a62d452b050899a2048bc911dc18214a425f6e18476123825d11dddc679f847677f47eb92687e9382e1a675ca3228469c1e82444eb29b84e9375c04e0c78439358e3bab644bb71adace260940c703280c6aa5ab1d213cbb6856457b15e9caa7308572729457b15e9d0a1679cf915ec56a15e9d35208c84e2084bff36797792b4cad22704b1f0c695f12b4c27604198cd292cb3a0298ec928ec9ba51b4a232ab8c32b1949bb52494b253882e21df8a9626eacca4ff862214b86929fd948241e93ca3cfa6321ada7b251449bb52494b253886921df8a96537a7f6520908e4f2900209ca12653386c7b6d85250b8c9ba1b182e126ec04e26ea7220eb49bb2888a390b8d4e65248d6601381aa98ca9621ad83ae2a38a2a538877e373a61e477909e2eea5225dc89ba37a823221f82e128ed49253993ca51b94e26c494b1288d4e209e864651b82a608ca9fe52c49fbb4085d11b1d4b297f94e651b8dd653886921b142e30b894d127bce4638f49b73458d0614e448782084867a149771a686e1214c3220ae484f213a0f60ef9d45213c3da214484b0f683c273648238189fba0f39cad1e3e04a345a05d1dfc66a53843730dc81b91dbdde279683e679546f71df86f6124848a76f46f7485a0411bbc462a1545ab1bba879158e0927f583ce7314537254ac69013c04e539453358a8266587443b01393e510dc04a35c8db50dfdfca82183ce72e425f7fa8482771415f60a89b6057825e73995260df9df211f9e29) (ReplayFast.packedGroup 6 0x55998e0508cd23268b7e0a5801605089fe0558c9a6638cd228982fa09382420b482d6012825e08fa57e39988f60bc87e9097c01609781410bec01627f8156663804a050822e097c71a6098c2d079c01636d8d6e05441571ac84a9054c01666387220db814231a89fe301411f005811e195adf662f411f19582520b482d6005815610982fa2818a1235b843a047ab262a1411f094824e055812a00586561098dc65e882d60128ea60b482fa10ea3ee9bf8ada35ba5b20a4952604793ba21a814e26383062e18d1a0549d52117415701286563a98016633977a6cfa42e5099bce37086120fe824e09487be471977a04c93ba0b583b6012801605090fa3578bc234aa6fe2bf8152055886a053a34a249898a38c82120979d1237581e64e4445f0058656980811e109812a0be8dc62848d6e5e8843a2b6a3eeac0a6fe1b7845e1428151117c016050836e3758616077acd67c2443b0059a190bccae290942676719a461a48475095c6e2630869663c40470118256750422b011822a095e2d61fea2dd011c04674f87fe8b640471fd804508dce9a11d401710a8015063cab223b416f1198cb63cd40df2938a5254840dba5f94bd013dcee1209c61009c232a7f4017005831e05b802626c804e0368e5613b82360378a8ea8fa6de938955a063a652849893258fa0ba596418f0c795ea19f818d037c2360c7814235380de09582f242382650bcd0023f3a6529e889da278878241d42670c7814218c89a5095c142353831e19f82563fda52218ca4d657e425728a8322a08ad51037c1423538256099812273780de2108bba2458ff6994426728a8a9e0508d4e26c82663fd8bba948a7a218ca6c1099e126a08962d095caae9868a7e1ac84b222d8e3e245878241aa65108dc23208d81420c78a2a5dca9fe0c88bba3f28ff6421a652a08aba224c84b257f93c67d895f908dc31e19f823658f82561918266a8e42570c7867e57a83224f8a0ba099965a1958932556a652063d00a3e0818d08dca8e35ba1263fd900a2ee8f829db8d3e33c8e6e57a955a063c6ce45a40db391831e00989b201386b2140832210e404f05ba63209c804e391818e036adb61e2418f391a632938871d036c04a08b823e1ac80da13dad5a92e404f012822e08f827298c82be2ae816e0508e5613b8d6e97f8e1e38986b212c804e063849e12a85261958e6eb7e8ea615382d619ca3769bf814e16f8a861bf87561579bb1063c272265899a9aba712270a659013c272012822e1b14027012804e0c7802613b8e56012816e06382361be8a9609582f234f8daa0999636a208ff6948a5665804267048a6ee5a1a97a30782650bcc16e0c7804a1be825633c95e211782f2a1f445f0c781424028f8211742f30c781420bc845fb6e86ba58042f327989ea0c781423dc8f3e8d39601095c94e24c963682e965108dc026a8d8e562ad804a268aa1e0948aaa977855a41c82dd063c31e598aa1e0948aaa36a845ea8f404f08b8c5a4c54027391816e1e8802601380d9046c65614540db98c8e461c7404f316823e09c82be2ae8cf21918d7692ea4e2b3a867a1ac82d612c88f622a8a25009c7a2391804e1918025013c04a050aa36a8782522aaa85e36aad1e19389d2025a34604640275a4aa35005c04e1ac85021ac84b2012804e1be822e095816e0508e5609a80263538a9e0058daa9b28566239818e036812282ea6ee5a189c609940db03699b63fd915a2ee99ba989a76d063d7d2a7f891608c8a9a9bbac11005c25609a80261ac804e05b8bd62a78142353804a08b867e005812282e80de2ee8fca3fd9086994a7f6b1340df9dba7a208c8782acf40172a7814235384b219f80da3fda5229fd801657c40db28aa126994a82267f9f6224940172a78d4e0758df237ba7f628f8c3666d92c64af96f266e894e8498ba27d88ff23fd8ffa7a399be3eb8bba3e8800660da5ee9db8e9e03780da06382360054027012804e1be822e095816e19f961e6708a963748026681a1263fc8ff63d6a52237c8d3e33c996eb058d59009c256012804e1be99c23748a9608b961e1ac84b205b814219f812282ea4ba68a996eb0589325208d5a34f8f5a2f5907a5bf802698a42670a5a7e68e0a4b1046c8e693f404f095804a05b814219f8a96046826698c8c5a1ada0aa0bc8e4601385c214c8ac2ad685363c98df114ce6321ad8c5a2a5853218f9a1293d996518fc952a20915a3fd8bba948a76eb1582329969a2514ce0aa2a58531170e0aa2a58d3e3538cf214cda4265b9a063738d6657942f30468266316a0aa0bc82562a5816e050867e395826ab168d6e97f866ea1f89ba6709a063fd8ffa37490ae18ea5223e88a4237c8a229968d3e1e0823239b8d2e38d426709581420998d3e3538bfd099c2562a5811a0998e4609aac5a14c863e1708ff518fe1260c694cd170c2663918256046826ab1685322a5867e948a7f620045332a5867e584866e849961e3fdaa1e9488d3e9fd95f1099c11a0958a96)) (q (ReplayFast.packedGroup 6 0x85a813a06e820a8a9820274b80b26fe9bfe09287ee1fd87fe8a5a2b60258b620fb840e7d78376127a0e68b092e636ca26d092c00a795a16a04e81ba0809d2e016820a8a981d66fe9bfe0dc824a8a5884622083ee83980a690880e9092c00a082837206e833a0258b625d482da4bd88b65ea824a103a4050dcc00a06e81d60dca2966938e710dcc00a795a16a04e81ba8a988825c5a8ce8ad82da2cc840eafca2c502cc00a14384b202c85020ea8ad60f78aea0dc43df00284b214380b2a42a2c211684b650da2b68a5a2a632f81d67be88d22579e5502cc00a13a800a02c9d2e116a2968a987f612c80be7be80ca1438cbe0758512140849e3438cf68ad88468b0902e234895e5c2986a68083da0f784e22f244d339c97aa381aa0d116c00a12d845a13444b700284e9116c00a12c850e1169efa1408e4a2ba81b9116c00a02c9d2e8a987fe795805a12c850e32f81d60288502392a05206e83da2c890da03ba2c23a48b6a62b40b300284b20cf850e1168cbe07580b21408202448943608383aa7959efa8b0a2b68a98ad6234907e06e8c7a257a29628387c112cc00a116a0e612d9d2e12ca296a19a2b61438502080820e3929efa8a9a05206e83c2118849e33da2c224288d213796b512cc00a83984b674b84b28ad82020839e567be990e8a944b700284b60f384d312aa2b512dc00a14384b613484b28ad87fe8a984eb345a2c912dc00a019806212d44d300280a61438cbe07580ee3a48fe212ca2b6312838a12de2963bea05112cc00a12acd0e8b2449f002a2c9120e2b6312847f3e5a29511bc00a1fb87fa1eea295116c00a116850206e846299b445f0029269116cd8a140443bad999b910dc00a820a2b211ba19d106c066666a8aa150424b0028a0e092802eaa34383002877212284926ae436f0028765046c652046430f2978a7610c42fb002874d0bcc00a24589b61d342d70029a4d0b4c00a343874d0aac00a0b6425f80ba0ca0f0a235091c7fa8694227b8b8e9652f41e7134a44905cc06e350415313c81c25ac830e0c79539053cfbe21341431cc8b25047c18e07140238e7899e124847e77f40172b78aee2fc400b0088016050acae09e864696c800a047804a92e852aa17882e0aa4143002ad1e008c00a008811e608403377681f273140230028032194864636b81520088cbe12c814e365811e0128016079871a9e0ad061c7a08a316823e43ead320508e328d49d06376aa62063a49a357829e05c89c22c48b5a26381321fb82260919ce28469dea07c9175091c24671d9e9278398da7a642475478e09089ddda731a09a824a07207c9855050c15212c800a0088032194864636b8cbe079871e1c68c5a43e823eb4c811e005a08ab41a7820538d960508c9e33e84b608982a215d8bbe02b812e7769b4a8269ffe07e87ee4eb813a33ba071089c00a00c865219181520088cbe079871e38a871a31690fa08fad320af811e005a08a9e084b20a782d605ca38221caa029d48e5200491626ba9c3a2cb8ddd079c00a36b8646194811e00581e698c9825079cd860e09c1105cc2d60af823e05482722ae802212c814e002803236586521b484ea19c8a2681688f5008c14e00c8652008415304780321948516053c04a0538e8600280323658646194811ea98815200581426088c95054c016af8414f0028032047804aafc829e08b825219486b212c8646609871a0028dae04780160539b9a2088b0e8ba8d86333a2ed053c0163524033005815235b8dc2012800a2d08c6e00c826e08b814e1c641570c79541054c032002811e159aae6012822e09b8016050814e0db872221b414f00c804a08b826e00584fe13e403300280160558032079824e0b582d20908252b3a81522aea63208f827247185861b7871e0538171054c11e00c800a05581e6094acea0b482d609381526088016ac4804a0508dd613f872660988160e98f421858a8607781fa2c39eaeb35814e2fa41e70478032054800a6088156050a50213f864d00cc00a04781c2410801605096ae1d2a632070800a04780160548f4e43e8f064109386055824e00c81e6686a3ee77b982a85fa79e16c845a57b41e72d08d9233f8be6b3992b641b4033070800a04780163d390fa3c1904200c875a1d44157054a6e60128b09054c11e008851e07040330ab8a160e5977a0ac804a2abac1e32bacea2188afd008c11e149400b04780160508022070a9e2194879236e8dc62818d6a354815244a803200282d60b486ee05540330128016008865236e8dc62f38d7205081c20478d52054912a35a8a061e4a9e200c41570919829054c016008865236e8d6a90b998e8cc82a500cc2d60b486ee091a3ba60a4023005998e1ac8156079825e152a60214f82269248ade2bb8afa35a803200884360bcad420be96460548aba10642fb1408be50bcc11e2ad8812289a88e2fc425f0558142079801617241e7055801605089fe6078016055998e0978db635ba57e079425f368829600589fe) (ReplayFast.packedGroup 6 0x2822502cc00a8ad80b20549f6a74b4153002a05200383da0548e7e3a0a3e23b7a8fa88fa0e60fc822614541530029e5681483da6e040b3002a0528ad8b22795806e88a83d602c9d2e07680a20799f8a09280ee1fb815219ca2c5092c00a814a22a0f59e5601b8e823b7ad7a70da4a2a0b41e70f5806e163a7ceb5e4153002a2b688a83d69f397f9032c7ee19c40b3002a22a814800e022882aaaaa0e6875858e70d86727e2408f00283427be9e5604d8c7e003a2a607888d20239d2e02ca2b6aa4895e8a5808a032a22a0f5837283983f603ac62650040cb002808a0039bfa6ff841e0a6862650083c21c2a0e502cc00a0239d2e7be9e568a981e204d840203aa0e5023c00a7bea2a679581e204d808e8ad800a8a99bfa6ff80b20ed83be2e0a0e502cc00a7be9bfa6ff8372773a0e5023cb222da8cca0f687fe72f400f002815274b800e7be80ca8ad9e56023a05204d81d645d800a07980b2146822710aa2c9079c00a003815274b81e6032a2b6795808e814806e06e9efa075822683983f288a9b823a08e8a3b78ed6b5ea82e3d9a4c289f422700282268b2850602c8e55089c00a6fe84f20549d2e02381ba6ff81d60039efa7958136032a2b6092a27e10c8212089849d092c0a213582f66448fe9089c00a0549d2e07980ca8ad800e7be9e5604d80b20758e268b084de06685963bc88c28a587ee2268989054c00a079808e06e800e7be9e5604d81d6083a2a605483f613ca0e60dc8249054c00a083a2a6079808e06e800e7be9e5604d80b2075822683983728b08312054a4d90c4c00a075800e7be9e5604d81e6083a2a6089a0e60dca2c202c831232c81538b2800a079800e7be80b210a8e26146a27e13581510c4c00a2e297522414227002820e8a981e6032800e7be80b2448a94e8b0aa922e488d22439719079c00a032a2b6023a0520039efa02c83b60f583da0f0a22a74ba0e60839122a53a94a8a9aa928b08b9217885ee234890e89f83120bd9655032c00a023a0526fe9bfe0798ad60899d2e0fba0e60fe83a60ea80ca11683d217ca229116c00a07983ee83983fa003808e06e856e2c49e568149efa04d81d605c43ef002822674b81e62c48ada795808e81481ba0ef83ee3b78f06a2d43ef002800e7be9e56023a0520899d2e0ef8e826e043771fd8882b4bad19089c00a023a0520039efa7958136075820e100a2a683982268b080eb03a8371089c00a0039efa100a0e602a820e8a981e62d1a3aa8a58b12795808e814806e02c81d615488c208984d689f88e28b24227220813661d819e3ac8f928d041e7002808e06e9bfa6ff9dce83981e60ed84f21099d2e089824b3e7a2c1089c00a0039efa35f9e55079c00a6ff9bfa773a0e6023a05207980eb0ee80ea88a41e700281e674b820e8a99bfe6fe80b2773a0e602381ba0039efa795813607583728b08b768ff9ad65d4a9b9079c00a0039efa6ff9bfa773a0e6023a05279583be0798d7e8b041e7002808e8149bfe6fe80b2773a0e60ef9e560039efa8ff87ee8b2ad1a3698db23a0a2c670d8ede679419b02a84de8f1408f0029bfa6ff808e2d283ee089a0e5023c00a11f845a79581e674b805a0039efa02883de7e2808e09281d68ad819a089a0e60f8837612ca29612d80ee1fb846e3d5889aaec44b704d8e6112cc05a04d87fa398ad19066c00a11f84b20039efa0799d2e028824a795813602c81d62d88caa8a587fab468e7e3aa819a8b282f6389a27d12cc8c2116847f002a2c20799d2e795800e7be81d611fa0e608984de2d88b4a8a585968ad447f002a2c20799d2e795800e7be80b20f888be85aa2ca10a851a036445b00283de7e2808e02c8552089a0e60f8a405089c00a0799d2e0929e560039efa116849a089a169116c00a0f78f2e7e241e700281e6116824a083a2a610280b224c96b9079c00a075800e7be9e5604d824a083a2a6079a0e60dca2c2130889285a445b002800e7be81e683980aa0929e5604d81d60678eb23ab8e6a62a83922b28b6e8ad8b4a3ec9732111a1690dcc0aa137a3cd079c00a083a2a61029e560039efa07588be0dc912285aa2b68b0aa9207988d2392895e8a54417134a2950f7c00aa9f424b00282da002824a74b987e00283de105a16a0929d2e083a2a60039efa8ad81e68b091220a78e110f7c00a0929d2e083a2a60ed9e5600383de7be4417002824a74b820e8a983b6795800e7be849a0f7cfb2392a2b6643a295092c00a092a2b60ed837283983c688a800a2d284150dcc00a6fe9bfe2e0424b00280d20ed8b9a0f38a1a839800a6ff9bfa54840eb36ca2c9003c00a8b2800a09280ea8149e56082a2a60809d2e02c837210aa2b614687fe0f6a23e0038ee90dcc00a09280ea814820274b9e56016820a8a9ad9e83980a60ef800a36c8da688aa2c6150a9965fe424b092901213c40eb002824a795820a8a9820274b88be126a0e63a880a62b6847e002805a07587f603a8e823e392828ad840e393424b0029e56))) (q (q (ReplayFast.packedGroup 6 0x47e18a86440f7218ab4903ac85ab1c401300280126b2847a3cc40db002a769035c00a04f409f012808f00289f9021ccf690040830f38f1501ecdda35e40770028e4604f400f0029fb683aa0de0039de101cc00a74c9d26716800f2fe993d001c00a9c84003002a2ca10a800a000a2c28b28006003a49e89f400f00280028b0800e1cea22a33d852214983b6108841e0fc84068ad9d2e839a0522db80a6018a5a22c88eda6f2a3e21b28391001c00a8b28006000a2c20039bfa6ff82e2389a27e98c93ca0bd9efa0b88e2698c8a3a09e8e2223f8a2501ac06e9684007002806a74b800a0019efa000a2c201ca4ae0b3840a06e40730029e5607ea2a5001c00a0779e55000c006000807600383e201c4007002a0e6000800e00180730548515001c00a000807601e807274b80068a9840e8cf848101ec00a01c9d2e001a32d01cc00201d800e054840a145400300280068a99e5607e800a02180760039bfa6ff807274b800283983ea0204003002807601c9d2e000800e126840a01ea16901cc00a034808e839800a01d849a01ca169023c00a0219e56001800201d8c7e003849a0f8a4a68f0a16a4fba9562e484ce8a3a27e0a2808e1c58c8e504408f00280068a9a33e8ad800201d8c7e0039bfe500895e98f8415021c00a79580068a9800201d8c7e0039efa04d88d2078819a839808674b80a2758809d021c33a02183ea03a40070548076001800a0798499001c00a85a800a001800e092407b13193ed01cc00a00092e604e9e55001c00a01d800674b8002101840e0f8832a83980a613183923bf8e8e01a80e603dac1e01987ee396a29501ac00a07c9e55001c00a01d840a795800e05485160219bfa6ff82da0019efa081881e0a48a268b28d169a84007002813a01da44a0778f128f98005000c00a01d800e0ed806a7be807a0548516795849a04da16a9128f128f980028a981de001c166001807221da8b28a540039128f128f9813623481e20598002758407b002807601e808e027c49a85a408f002807601a9efa01e9d2e0369e5501ec00a0ed800e145809e3938b4a286406b002807601a9d2e01e8b4a929a0e60f1808e88a409f0028c4d023d88a0aa407b002806a74b8076795805a0ed800e8ad8a1a0f3a0e622fa3c239785d685a8ad689fa1d284c8332300813aaca84ce513844e4829f8a035821a3c3406b00283b601d800e6fe9bfe020800a795807601e83b60038152145849a85a813a8a9808602b812e8399f7e3c4a3e601a8e128ad882e8a5807222090e101ac00a0a79f8a01a881901ec00a795800a0ed80760039bfa6ff8152145849a85a813a01e80838f0839aa55407b00280760ed800e0548516126a16a02b808604b882a8a588328ad87ee8398e127df84120a78f0e8b1807a7e2407701d80820ed8152047408301d808e0278082002822600281e7003905a8b2409f0028b722da8371020c00a7958076023a052003809e8ad8d1292991a2839a22a0208ef63b7a8d20d89c36163a2963ed9f89020c00a88a808e06e814a0209d2ea4085ae16da1d241282220ac409f00281c202381ba052808274b8076814800e6fe9bfe2c8a23e3b68eee8f88fe22ec87ee1fea2ca8a5a282226809e0afa419027c00a052800e7d1ab9e027a0e6a3aa63a13685ae1c6a27d047c00a00381e5020c00a023816a88a829a11d800a054808e32f8082182a2b5020c00a32f8152003a2ca148800a8148b22023816a88a829a0548076003835e3b6a3e23ca85260fda0e60daa47a85aa27e0c080820f79f89020c00a05280ae0039bfa02084ba085822287485b6348a2c6363811d05ac00a7da4077002808e8148c7e003a2a605a9d2e02b83120f081520a7841e0fb8b5e7e2a2b6aa480762c88b6a9688eee3f88bae1fb87f204b808a8a543c300283b681483ee8ad83c2839a4d2b4c81b90fbc00a054800e12a85250dce2b6929a0e50c4c00a0c4a2b605a9d2e023a22a0a6818205486090c4c00a023816a74ba22a0a6a2a633284750a6c00a02ba052a0b858e7e2808208884ba06e416b002a2a6023a052034806205a8312929829a839a22a70192ee2cda2c60dc835aa0b858e9289f890dcc00a029a052018a59a3ba4313002a2a631fa2b6aa48b228d6429b002816a023a052929a0e60ef800a00384aa468416b002a2a6023829a404800a814808e929a0e60ef806285a80f3131a9123bf8e8e30080a603c80e624b895605a429b002a0528a98c7e8adaa922c88b6a0f687fe2eb902a3a397f502cc00a174408f0029efa8149e5606e808e02c829a74b82260028d120038522149aca60eda0e6a3e86063bd429b02c8d120038426054852502cc00a00380b20ed824b05481e78e3a2c902cc00a02ca2968ad8b6a8148b22795800e0799d2e07680a21fead1ab4d8e923f881522eb8cbe14841e7002a2b62daa052795806e07983f60548b220038516149a5a232f9b9d079c00a814a2b6795806e003a0e6a3e8ef63b7a5a2054905a1274153) (ReplayFast.packedGroup 6 0xb9813e16e96126828aaa2ab9a0682a99fea088ff694881aa18c99b516ec13e4c0831a53385ba00a996668185c6637a4e23fd82322ee977268345bb04f9a0e04f860208b961216e99b5180c13e533ac5a0c6961231681aa68197d266d45c704f9a0a681a652b02ac5ab0485a69ba45bb04f8a960c694ce00a9a066378d4e52045a709382a9168c04a58f822e53e459b012831e214822e11e457f0c894f515ec31e58f45730c894f9156c68aadf447b11e851b0c893cd11ed14611e802a58d447b0aa95f608ca9fe56e43ff0c894b50d3c13e680834e58c93420c8822e53b434f04f831e68041c322287fa1814193156888a0fb418f11e85a60704187046859e1669fa9046e09e13f85a27d2407b29a82e501dd9ae0aa401739183fe04f8e4601281820638076005850201e982606181cab6b9f0901ece4635b804a2c28db601e800643e818208fad32b47868e0468e4635b8ab6012a6ba7418a5a9268716270411b33a81b9005c13e01d804a2ad8e4635b8b0a37086566e68db6060811a410869a1a98602005834e618407b04f8e4635b804a2c28dc21958db66d7abf2064857e96b8079063c13e35ba7462408c9e29c89ee1c6ad06063823d0f2c13e251a8450dec13e670869268f425f04f8519005c016020c04a08b401704f8016628831e56b40170aa824e05580160a7825e0de8efa902ab2aab98ad62b7a3320e9813e609871a54a808215c845a16e83ce172408373fa1de8799e1a82da1ea2228081097c2aa005825e0f28db2925864d0f2c25e0aa80160a5829e09081561718d9e18a9a9e1db864a15e83caa748a025ed85727f483ce823464b92582a918ac29690da45e0f2c64a0f245c749f864d097c2aa00582960a7815636a8d9636b9c02097a4361b083cb18b8a25097c76ea748561005c2aa01282529b2808e20585c6005ac9aabe8eb614040170aa8252012881617190fa9b2808e05581ba0978da600581221de425f04f81ba055881a40698261c6825e0f2862a235401743e8b423578016206cf06140481704f82aa093909a0dea2ae978a4b21408e55055c13e5ba815604f96ea462832208b93f5204e7d61aa480304fa9691facae631840eb03aa3b6b12408302980811f3ca5a2a082e51eec13ea5947a36b581b91e4cadaa4d478f7a59f2e0769d751e2c566124a301002c00a61b46370028635053c00a053477700290cd0bbc00a0bb47730029f011dac00a1da475f002875d1dbc00a43d457b00285791d9c00a26d45ab00285a9008c00a0084763002876d1d6c00a1e3433700283351d5c00a23647530029d0d19dc00a19d435300283510c2c00a0c246f700286f51cbc00a1cb474f0029ce91d2c00a3b3473b002a551044c00a04444e700284e51ccc00a1f3432700283251c8c00a3b4471f002a9591c5c00aa9c453b002853909fc00a09f45c700285c51c2c00a54b4707002a1d900ac00a00a458b00285891bfc00a30646fb00297511bcc00a6df46ef0029c051b9c00a72c46e30029ac91b7c00a90546d30029d5d1b3c00a87046cb00295491b1c00a7e146c3002a77118bc00a18b46b3002ae491a5c00aaa4468f002ad4919fc00a6ab466f0029ff1194c00a283464f002a589192c00a6e9463f0029de1189c00a7ed46230029b21185c00a6b346070029e5117bc00a83845d70029e5d174c00a83b45cb002a279170c00a8a145bf0029e4516ec00a83545b30029e49163c00a7bb4577002a271159c00a8a7455b0029d21153c00a857454b002a291150c00a836453f0029ef114dc00a8a645330029d3114ac00a8ae451f0029e59144c00a8b3450b0029efd141c00a7ce44ff002a05d13ec00a81544ef0029fe113ac00a76e44e3002a045136c00a81041bb00281b9134c00a72a44cf0029f5112dc00a78544b30029b7112ac00a6fd449f0029bf1120c00a89d447f0029c0911ec00a7e4446f002a1b10b9c00a0b9445b0029d1d113c00a8a8442b0029d29105c00a8894413002a0dd100c00a79343ef0029c590fac00a81243c30029d250e6c00a7b04373002a0c50d8c00a733435f002a2210ccc00a7bd432b0029ea90c4c00a7634303002a1610b6c00a7b542cf002a0a50acc00a859429b0029df50a4c00a85d428b002a17109bc00a84f424b0029c85089c00a78a4223002a21d086c00a7984217002a2b1081c00a8af41fb002a0f1079c00a88c41df0029d39070c00a8b44167002a28904fc42a002816607081de1a5813d077c00a05981c207981fa07795b107ec16607080d61a981a9079c16600281c22a881df1a9813d059c1de09b876200281de63581c259da0ae08f827265790be05996f6a5583861888652aa1416700281dea5899ea2a38a2a59d995e0af989267e8d6698c86b609ca0ae09b94c6192ae1e1428166a2699f1077c42a0778de2002870607041df09b842a0c6acce00281c2521868e52a852e1b9a1da8a28c76152a7c642e85ba2ab8eb5066c00a54190a5059c95a6994153002a8523e986f5)) (q (ReplayFast.packedGroup 6 0x8682fa392841a1e2452f3438d1208581fe02d447b29a847911bcd021f243af32987c90e1cd6e1f2426b16482690dcc6da0c789bd0b8c32227a42bb0d885421fe85ed002c8460028025095c25625d86850adc98600942a701288e50a8c7fa0094127210802502dc1260a882a602d82ba0c793e502dc0b604982a20a98a9616882e20dc93c24ef93c619a852e1aea5320ad80d90dcc31e04942e304985a200580060eb8a2a0c782a20a993de4f190ae4f442cb0f79771043c10e009414312b844902dc1260c780b604982ca0a940b704982a60a890b20c7a4e202d814208c83aea7f93c50b2c2a221493e5049c90e0a9837204989d20e14127278890e0dc88da0b882a62a58d6e0b28aae0a888f6266827a11ba5f6b0c89621c689aa328abd2049446f27383870aa82520eb97d2206437300582e10b2c99a0b888fe0b28916233891a24088a90b2c2ca24ba4e224942cb08c881a094877e41183ad0a8c46e16b89e20b28272940816a0a842cb08f817e31683ae0b282a608c8242093804a06a85a2399a9fe5dc925e51394ba3f08a3e0058faea2894c10b2c46e0a988520b2845e54342cb31683ae09c85ae06a869e187866a4568026518adb650482ca0e181fa0dc8daa174446f0af82a611ba5fe0b88852532a86e0eb81aa611a9fd11bc9260a9948e1a28dd20afa86e0eb885228a94ae11b870a526446fa1b83ae28a89260a9868a42b80164ab42a7275910251782a654c88ee117950a4ac951a9ab823e06d86010a9c9fe52a88eea8f82725318a0652185a2187852e11ba4960a94a0705a88ee005aa3e9a788ee471aa3d27fe5fe275ea3e23b47d31f48025168c5a21a0869e531457330e857124bc5ae278470b2ab8709233c9d623f895a24b443b0cf801a00b80be0c5404f89483ba8434023002802223387f21ff804e755413f04f8439099c13e099425704f825525dc13e25d49fb04f8d8127bc13e2ed49eb04f8c911dfc13e1df49e704f8b1d0b8c13e0b849e304f8a39182c13e18249db04f8e35275c13e2a2458704f8585274c13e27549cf04fac5921ec13e21e403b04f8039068c13e06849c704fa44126fc13ea0149bb04f982526dc13e40d49b304f9d51269c13ea61499f04fa981266c13e43a451704f8515149c13e149452304f8521263c13e689498b04f9a15257c13e638493704f961524bc13e687492b04f9309249c13e524490f04f94b123fc13e53448f704f93c923bc13e53848db04f94dd235c13e68a48d304f98e5232c13e66f48b704f961922ac13e535489304f9a4121fc13e670487304f996d21bc13e68c486b04f9a3d215c13e688484f04f96cd212c13e5bf483304f970120bc13e630481f04f99b9206c13e51b481704f98e91f2c13e395477b04f9a491c9c13e1c9474704f98611cac13e616471b04f94511c0c13e58846ff04f95d91bac13e58746c304f95f11a8c13e567468f04f9625192c13e58a463304f95b518ac13e1ca45cf04f8719171c13e672459b1be88b5122caae1228a7e036448b0c98c5e22d43270c980da29a97a62458f960c385990c9c0da3148d060c98a6a29d8a8229790c20c2437f1b1876e0df848a212437f1db86c60df84924ae9c4916eca1e99345a3ae19485166c63619b457f32286ae1d19a89044c12200940b302c831e06a811115eca2a99a45731a88001044ee0603540b304f80b206a95b502cc13e2c9804a00a85a663a80b263881126399a7a009851b0f7979d044c13e2c9804a00a98ea28a847602c98e2a088ff23ebab5229e40b304f8b26169804a03680b229d8a6a0b082c609da6ca044a46e2898da2307411304f804a2c98aae04485a602c827663396ce00a8476009a6ea2538ba263987ca39e8a790d6ceda0d6447b29382e50ffc846009412b04a80250d3c85a08be6fa00941b30f09d421968239009c22e005802606c85c658e834e4d386ea15f434f08b85c606ca5fe58e41b3171847a57d8026316823e60f99d605f845e28a99d2a088ff23eba92e0d381b20ff447b146802611e8571146c026146847a15e86ba0c88c5a06a83ae18c969ab6e451b11e8026171851911ec5c6020963e171808211e802515ec5c615e8026577929a166845e1bf997e66089429948ff694899526ed9989166c57a16e949508bc59a00994fe166935a171822e590457b166857a677859a15e9a6a15e80261a2813e32f8e56035457b171a5fe57d85c697f802615e868a37486465a4a4e258d85ce56e457b97f857a009459b00983220c7859a168460327082a9171c31e00945bb0c8802716e801604f802665985c66848602533845e67f943e0d391ea614460304f80266599a1235985c66838c5a98ca0aa1ad91de1178c41009c13e1719a0e66d8c5a06aa4e20099a05171c13e68385ba4c096120c680165339a1200a85a63739a0682a98de17199fe1809966938823249786a614046033538a964fa87023599a9242791de21fa199171caae0368982b0145bb04f9a0e04f85ba58482be) (ReplayFast.packedGroup 6 0x16c80ee019805e05887ee1fe8e16181416302d80ee01981c200940f399080b503bc066017800e016980e000815e058800a14e999a1fd8f9a3a4819206585a20d480a203c80ed065e4a6097852218f83b607580a603b4193000999a3e68e921fd848e07d81920d4a4a609786260ed8711064cb2a03c8375058c00e01680020578066017980e058888a14881d608283520288136064825d058c066148805e01684ea05880d636c872e0f4800e60381d6082835202880e63a08ede5fe8da61754163003805a1b1805e000815e1fe80269f98066035816209783f20ab40f30ed825d019c05a01982f203c415f16c848e13840f3016806600382d200240670038065016c00e03c805a019cd0a33f8009016c0f200385220168196002405b245834a03c8c3201684963c69052017832e18f80a600385b201981d60828312065860610687fa0f380ee39fa3e2a3e8cd5016c0f2017832e016815e065c40e3df415f003800a0578616082852d057cb560098522075820a25f858e0cc839aa458ce616582da1318509016c05e076800e418815e028805a03c8b560cb81de00982b20ae84c2079819610583c60398e7e8f8a8fa11a8529079c0a20f3a8dea678efd077c05e07680b6003906200280f2070c97e70941971018f7d057d92603cc15e0979062003805e0cb8002002815e035816203c87fa1818522082833204d81d607080660ae80a6064c3b690880e503cc05e0cb800e418800203c800a05780d605882ba02985b2152805a0f38522075820a16380e639fa3e2a3e8f9e14d416305885b2150854a14883ce029805a00981d608289723bc881216384d614d808615d41630098522075820a25c81626d48f9a3a481920cc839a0f38711064c13633b41630198312181863e02883ce62c8812135851e02185bd057c00e418800a33e8d16000832e01783e619a8566081821a07e851205886a903cd06203c861a0aa8f6a5de8e6e42640f3057877502ac13604e82d9017c05e1d384e61dc407305f86c9017cfbe0fb800e00081de017800a34585220fb800212384d201c83b6077800e064805e0028d1610a88be0d881d6082824a04d80f214c80aa135845a38985a902ac0aa003a8de3bf8eba065819e0bd88c2021872103cccc2137874a61d4073077800e0fb8002017800a345825d017c48e1348d0e103825d003c05e0038f9606e400f03c85160ed80b6017800208d8cbe118800e0be8d1633d8766079848e0a48071079c4ea07d84d1003c3b60f88406103800e079429302d821a3438d1633d800e18184021ff85a2009995a6e4423703c852107fc3c21ae853d079c29207940f303c850e392832601781ba0be8d0e08d81fe0df800d08dc0f21438e4a01781ba118867e0c387ce86041ff31e856e1f040f303c80920aa40f303c805e07f8e5a1ed821f1d281b907fc05e000804a2c186fa920837103ccaaa01782aa0b98f9629a830ea82405f16e84ce0b381fe2d49c2643785469df89de11aa4ca22787961eb8c0e009805e19c80f21c185066e2842212c866e08785d21bc8235174cbd2242450703c85d2101a4b216a405f0b381fe70987ae2d484ce01780f331c874d017c2ce07f9c261e580261eb88a62278b529df90de133870a6e280f20178062141470b31c85d11c1c0263928792174c66e1ff833516ec1fe02d9c2622786cd16ac7ca03544cf07f85d10b3c1fe2d485ba39687be1ec8056024889e229889639d80f3009866e1d387fe43790b611a83367c487921d7a6a616a83b61b880f20a2c2ce11c863d03cc0f20a684ce07d8fba2cd828a36980d51b8c4ee03c862516ec5ba188c89e11f461707c80b512cc61612c847218846bb07a81da10045bb2d481fe11f88a61ae8e7616e46bb29c8a662a090c916ec1fe11f80d61ae899e16e46bb1e782c60b089de91b976e09745bb3e586e2904447faab82a907fcd0a0c98cfe2c68d0a33f8d0607f8206086847e08581de1ff81f600980b6381850e16e88411a1c83e00945ef15387f60c045d32d48e7516dc97a00944ff38687c90acc2b21fe854d003cd16003441b16c8c4a181400f003841907fc1fe009820607787fe08543e708181de0f381f907fc7ee0028cbe07f81d6140850e392820613f81de0f981f9057c1ba101815d0a4c5d20a4841b1b380b507fc0b607781fe0854293174841a1868cbe2458d163428cfa08181de07e80021448b6e2c585ee13d842e19a86aa636901e0a4a3e2a4085b63ce870519ac7ee1c7832639c45ef2db81de32f851617b913a1d645ef12682926108219174c41a140850e1748d1634289860be8026392871d174c50e14081d61068cbe0028e4a003820607781fa08584fe1ff83e72c8806251f400f14385020028e4a0758cbe33d8d0606e87661b1867e0c3800e3a882aa0b98ada02492f5003c0020038b160f983521ff8762016947d168c1ea07d83110f9c36214c83c20f9824914bc3321fe858d106ccfe0008d0e344821607781fa029852e140850e)))) (q (q (q (ReplayFast.packedGroup 6 0x6aa86622a18c2a73c418b29e8366322818a7a09c99066c19e066411f04889b606840470ff80462558432047428b0a28125121c95606044732e2868511ac89e0bf44632dd88c5115c11292e443319780fd10ac29241b8125106c6821a488310cac7d20b38329105c2b208a401339d8011101c85a07540d308c80d297442cb3438399059ca32456878634f880a2e68cf1009c22a0ac802503fc0fe0c889e6059845e207416703f832217180fe0c889e6316887e251a6523fd8bba0b2882d005c01608a413f1fe868503fc08204f86c205995d692e813e02086c205995d6012802a58080fe044808e57e98465e7413f0c7813d088c292289413f0aa824e08c804a00a882e21f82220f98406207813e5e789c20a4841609a44070aa8232088802a21f86fa2ab80da0238406105c91619985c5101d7a602d88ae31781ae1e0822a23289320d8413f0aa82321718666245813e06980b50f9c256003422300a887e03f8112023979e20741670c881660208221059c32202081661a78ba5059c166012832200a41670f881661878ba5059c1660f882230c79609059c3e20f984066bd831e088816636a95b235385c1101c5ae17343e70f8831e58043e30c88081009c30e1f48025099c4f608ac22a0c882650f6c9a201643d31f481250f3e6ae3d7426b049aa460ca422b020822a099c26a09980d5075c7d2241412f075812d0f1c1d6a6d43bf075a3890d2c1d60d243a70758991071c1d6071439b07585250e4c1d614841cb07581c9084c1d614540b708480b50b4c2d202d42cf0b380b50adc2b602d410304080b5044c11202d438326080b50dfc96a02d420b08280b5083c20e02d437713c80b506bc1ae02d40ff03f80b5069c1a602d420308080b5020c08202d43731af855903eca6a03e436f72383fd053c14e1bd436737988d1086de9e08643632a3857903dcaae03d43572a48d2500ec03a01943532ea977904bc7ee04b434b1fb89950d1c7ee1ec43331fb87bd0cbc7ee1ed402720d80250cac83a009431325880250c3c96e009430720980250bdc82a00942f31e580250b6c79e00942d325f80250b3c97200942bb20380250accbe200942af1e680250a8c7a6009429b2f18025040c102009410b04280250a4c7da009428b1f5802509bc04a2bf42370128be908ac31e1c08592035966a1c0869e11d402b00a80b501fe3ca01f41830609d69089c5624e583da9d341fb3998305079cbee00940c703183a9077c922abc41c32b387a1068de6eb209f09067c19e71781e2722419f07a81f6764419b7c19e660769d41065c5de176404f013a075014c05203d88e635841931218215063c326118a4bd061c10602341838c387fa8bf41638c79d761fea301057ca0a9cc4153083840a145414779c9c6679e88460a8412327b8065046c5ce26e846613685ca16f81322c8817103cdc260be40ef290889221c88d647a8729039c3221ee40ab046818606340a3298ab2227c407301c80b5022c64e02c4073143850201c8d063438d1602280aa1cc90c602840ab02a85021438fa502ac07233d8d1614084623418d0e02280aa080890a1b1853a039800205787f21f18025039c50201c8d063438d1602280aa14e812201c8d06022abbe14081821a686a6271885502ac6c614e800e21180261ff87f202a408b01c8d06140850e392832606e867e118808a3a88ada309830e0aaa1829e5408b03980723458502341850e39281ba19f8326003808a118830e1f3a1821f187b5039c07234185021438e4a06e80e62b68f05039ce4a19f81ba0e084324bd801e11540a70e985e217d836d011c0460ff407301c850214380161c980660548cea33f8d0a053888602940ab718849275540a739290d608a83fd019c06621e81a1028c846008802501cc50214382aa426807208f850240481b901cc2aa11789f62b98b021fa850231940679aa8146068405f1be88ad016e49a28d400f01680e601c805e02980aa0ca81da13b813602880ee019825e0ed800e0fe86261309b8239fa3e23aaa3a6a3e819e2d984fa2308acd003c066097805a039807201780a602a832a07684ee00384e20cd8bda1fe862600983f29f982ad039c0e603b40ab03b80aa039c0660669c2502ac07211c805a01780aa0f683d21b780f209b40ab03b806602a887670940ab01c805e029805a1da800e60380aa03940f336c80d5039c1da9089b81029c0ee8e58072019805e003805a603825e14883b6075820a002866e0fe80e61d786e211c828a029854e17b8a49029c35611c828a15385ee0298882a2b4073019800e01c831203ca4a605840f301c8312003806603c8163002820a14840f3017805a13a863e0ef80a603b80720c4a3960a6800e019980e039851e2dc84c60e48efe3a3908214840e72cf846901cc072017800e16c805a13a80ee019980e02d80f205881c20ed80a22ce80261fe86062cfa6a6108863e08980e639f8e828f88edea3e97fa0d9851e175855e3028b760d184b5058c00e) (ReplayFast.packedGroup 6 0xae830600b80de00c82f22aa89a206e84f60e9805610b833ea1b8ab229f8a823d48911015c05a00c80de13d83062aa86421ce822a02581ba2aa87ce1d485ce26e823500cc05a02980320c4819500cc02e02980560e9889a01e80a6015802e0e9889a01680de00c817a025839a06181ba0bd82e62a08f52057811d029c0a602a80960378ada0fb81b902ac05a0ab802e0e98096037839a06e817a00c83060ae82f629581b62448caa02a81b265e40ab025803200b805a0c182ba0bd80a906dcadab4c41870bd83660c4815e072818505ec1b60aa809603781ba05e80323098c22048802e01682f68e08312072997906dc0960378b5a06e846600782c603687c105ec17a00c8b5a015802e025839a26c8ab601683060ae82f6173862e1798a2617e842d05ecb5a015802e0e68032016830618a87ca05e41b326e8d1e1908399057c7ca35b81e102acab226c85ce389a67606188ea17983b1029c032033802e13d82e100cc0de033805a0c182f602580320158b5a02980aa32f8d16081a3268c79d723118cfa8c840ab345a091029c05a00c80562d68ada03780ce00b82f602580a6b4c8635029c2be2b58cbe13d8cfa345803e1e380aa0ea80a610e40ab02a9dea7a69da2137900d02ad706a2fa121015c05a0c385b632f80de033802e0c182f602587c2006801e0158cfa13d8d16071836a00fa5a23bb8fe20e280aa2c88bae2daa32902acb162eb86aa2d983aa848403300b803211783a500cc05a0c48032065403f7af9cc60769dd900cc2be0168ae60a8803228289ae07e4033057805a0a88b5a2c48ae62b782f603582be03780ce00b83060ae809602a81b232a923206d803e155864e00c81f20c88ee107cc67607c821906dccba38b831506cc09601682f60ae830600b815e2d682a202a8ae60af87360a140ab2b98ade06d8cba0e681b202c80aa8cc864d06cc1b210b85fe98c41b317aa631057c05a0c482ba0658ae60a8815e06c838632e41b31cd88e298c415f2b989ae29b8e6605788e224441979e582a9037c05a2278342037847e0af830e2ac889e2d489a22aaa3bd037c1962278b520d980de01683420c38ab200b83060bd80960aaaaae272833e1c581be0e6a49a367842d065c05a0d0830e2278b520ae8195037c0de18841973198c0a21940df065834201682ba227a86e29f80de244419701683420c3802e0e684a226882f60358ab222783060ae80967cd833e10b8c5aa1b82c611682c206f81b29268d3206585550cfc0be0cf86510d0c02e2278d0a0e942370eba2ea8bc8cc28bb40df2d4873d033c3b600b839a037805a0c182ba0bd809634583b603340df0ed802e01683060bd80960898d160e640cf247938a0d09c2e37d9ab100bc05a0b483060ae82f60aa80928e080ce0dd80de34783a200b8235037c0de0b98a7629a834317cab1d033c05a0c182f6025837603382b7035822603f816f10683fa21340cf025805a0bd830608282d20aaa38202480820ad82ba0e381ba1f289a635b8dbe0338a5266140cf0d08716033816e17985cd0e3c05a0aa82d2094aaad0d9c9a29e5838d0bbc72601982ed016c0960aa80920d981ba10c87161198ada01644332268aaa0cb405b025805a0aa80920d981ba0d0802a0cc43fb1a296dd0d9cb5211a42ef81b9e6e7c2a2ea9079d4d016c4320168d0a0bb80960d981b90bbc05a342843202581ba0bb8aaa0fe4433016889e2268d1233e8d1610c82e6116ca820af89b510cc096259887632f82e606e8a820af82c60478122119816a8bba24681b9e6e8ba8bf68c6405b0d283be227889a0e6845e01641876ba9ab20769af9016c09606e818601680661c980960aa80ca1f285aa00ca2f616780b1061c342061405b02581ba0d08ab20aa80920fe83321c586521b4805ab0943fb2b683ef1c584650bbc2fe0bb83450dade927c981da75c43670cb83460078c850d6c42a194415b23981590cecd7292640fb35c80f9025cb6202592f63be833a1c583372b482a90b2cdc692c87c90acc30e08a427701c8229047c1ca047424b345822907fc45a1fe857507ac7320c241b307a80fd066c1b207f819a197a5d508ec75e0cd8cca19b422308e856a72d41f70ac830e0f441ef12183fd07ae8fe197865a84e405b01289a235b8059011c04600241e30798e6d068c276088406307b891608a8062068894a0789d9e0e6839210283b61099eba7c88cce2c89f2a37784a21c341e308a80620688cc633281e27cb9f1e10982c9078c22a332891601881a2252839a0ed822a0e483f610284a2109870e7ac9d960fb9ecd018c22a24585a207d81ea7a0839a0e48cc633283b67669d9612884ae10883fa9759d7e7629d8201885820da8359068c22a09283663318cca10c81e271b9c6a0e6839212884ae10883fa0ed81a27129c563c29c4d10cc22a3328cc62529c467259c920e6839212884ae0fe83b60689c7a71f83ef1318ac50d9dc720789c99092c3ee0788249068dc520789c81067c0fe07f823a)) (q (ReplayFast.packedGroup 6 0x1738642351401f00e802202a8aae0ed801a0048ab2b12834e98fa60611789561f88bde06f80420198012255802200d803a21d8c827a1a30e01e84a22e7a082377a19d006c012006805605b401b007801a0aa401f008803600e801202581fa07b8072011401b00d803a00683d20a281c1006c01a004803a0078086117a4be21681c9021c03a021401f004895603e803a007808702483322d49b96050401f2ab801d006c01225580fa008803a2688aa61ea804a0218d5603282d622b801e3158dca218885a072801a35c8b8a32e4087004895601287aa26880fa008803600e801202a8d7236d81d201c80f603f83da32d8199007c03600e801261c88ae0db814629f81da067401b006801d01cce26016406f00d803a04a8125008c01205e821200e8162008840a00e816206d4023004817a053803600e83fe008808a2548181015c106027403700d803a0b540370218036004842205b403701580362ab8da6a87a89207380d900dc03a00486ce057801205b806e0158aae05780fe00e8012079895601ca6061288036b1280ea389819900dcaae00e806e9818b3e057801202a8056081845e0368a760b181be00d80ba1f88d722894073014803a05781e601c81fe004895607c818901bc01208484260f94057057801225681fe057803a004a25a07ca08204c9f1a07d80560ed816d015c03a21d9e8601b8056a34413300e81fe8208876929a1120ee820e02a9e8601ba8d23baa3e613281768678132119420f4048435081cab6016415f00e808607f81ba30aa4cd048c03a057812107fc03a004840e0848079073c03a07341fb00e8096129844907dc17a00441f300e81f2085835e369858907cc03a07ca25a80c859e369a25507cc03a160858a369a08107ac2921a141e332fa009070ccbe070407332f8071074ccbe13f41c732f82c906dc1ea08a41b332f83bd068ccbea4e419707d8229063ccbe0e9418732f83ad018ccbe018417b32f839105bccbe0e64163063822903cccbe03c415f1228229053c32608a40eb32f80e9052c76608a414332f855104dccbe18241231b58229047ccbe709410f32f86d9042ccbe26f40fb32f9c19037ccbe75940c332fab0d02fccbeaa840b732fa77d028ccbeabe409b32f825d023cd0a08a408b3418229021ccfe08a405b32f87c9007c01e071405704dae01014c01211781c900ec04a00e803e0218aae00b85a603686fa02387ce29d8a6a0a4805209b81a21a182ea0d48d920224053021802e00e803e0a486862ab85b6021802e0e187ca0a68ab606889aa29b90ed00fc10a027403b2ab808600b801202d834a21688ba2f78c5601280da023801a03e8aae021802e00480b60d2885a22e804a02380da29d87161f3845e3158bde08a805211b803e23ca39612b8039014c01a0d28ab224e80a100fcaae021802e21688ba00484ae128803ea96805201589c202682dd015cce2b09403b00e81be02f8055014c01221d836a0148b9e2e88dde01640b7021802e31786b1021c0120e48d0a34582fa00483920c985b63448d16342815200381621249e92016dc761fe9e75014e18e0919cf5004c012014820e0f9401301480820048382082820e02d804a01687ca0bb405b014820e00b86b23158bde020837e0218ee601680a792e85cd021c05200b86b22f78c5624e80b60dd820e0368aae0aa8a6a29d87ce02080120df82d22bb947202180de023408703f8b8e029810e1ad8086030822605b410f2e299860a340a703f89ba17380a6208816d037c7e63908b960e785cd030c71e38980a707f85c9004c01202980b7014802e12b86b1029c0822ab8052004802e0e082d2083837603682aa1f386b21c58a7629a8b3e1289dce11888c60488af62de805636c8cad015c45a015401300480520e0825e103821d004c0520e082d22288b3e43789de39d88c610380120c289a643282c60cd407b025814101cc5528d28b760988ace0298449014caae16680de5af80b6014807208a807a0dd8e76253866d01ec07a01c825e2ab82aa1be80c222b40df1be80de01e8aae22b82aa0f980c1037c07a01c822a2ab992203682aa1be82c622bab2e08e80c102dcaae2d4805d014caae01482ae01740532ab805216640a702581b9014caae01788960bc82da01e80720208aae1f380da0aa80c20488a7629a82c2277825e014810e0a480b68fda49a26c814d01ec0722ab807a03686fa5e988ae3028b520b680a602d84060409a761d540a729d807270680a60a9407b2ab80de216a60622b8b5201e40df0378072154807b01e82a9037caae01740cf1f881ae24140c300ba4ce2d4808202a8aae1c580da29d8a6a01e834e04480b607480a700d833901ec092032aa1e0cc40672abac4a98f885a28080c21f781be201814a0b180f634d8dda02980fe019807902acaae315885d029ca86387872501ee1e2120866285e405b24e88f9015de6e8bc9d4e841a06e707a18500ccb22377402f033802e00c805631682e1015c09601682f6) (ReplayFast.packedGroup 6 0x1be805a374801a0248112115826ea5e83965de8a4e00e8086ac7807699486ee0de8815016c00e0aa8232012802a01b808221aa65201683623fc87823eb8066017409300380fe0168a32205837a04b408f047810a022c256000408700380ba01b8a923fd8ffe948905637a8146b1d407335b80bd015c00e0c680e6015819a18c40671be82ce0ca8202075405f003868e1d180fa21b405b146800d015e86e1ba403b049802e1a1403341580f5003c00e0168322020803100dc04a00a4033003831e00e400f00d80820aa8232094808e03f800ea7f803100dc322003c2aa024800e08c8036021802a093808e19989160178112a5e815d00dc066024831a02280fe31697d2023401b0038322006800e0208032186800e0068a7a05380fd00cc31e015401f1a280fd006c162367801a007aa1d006c1620068032064862e060817a1f48a260a582a900cc01a003869e0098162064804a00782aa1be8db233c862e082824e090816a020802e6618032270815a114849a031811900cc1ea1f8817d006c00e1a7816236c82aa05a824e002810602a81760658115004c0ba223400f007816236c8d9e003801a064804a019803602e816e00c89a2a038ebe096802e004835900cc01e0588db2003801a00d80ba05b806600c8ff6a208072048809d00cc162195801e36c800e006803602e816e01980323ea819a212813e01c809e1e080b60d588d501cc16a01c409f05a83fd00dc066a878036023401b06a831a18c400f007800e006aa1e205401b024806e9948ff609f809228a86fa0528c7e03488d20548a79003c16236c801e0068102a87808e044800e04a802e0f7866604481560f4809d04ae80e02383de199811224583fd040c01a0588d9e36c8192012801e02e819a040806e04881120ca88d60548729048c122067812a0aa419f00081a21a9802d040c9a2a038652040842a003802d066cd4e02e806e99486663fd823237f416f047819d006c16e06c8199004c01a0048b6206841b301e80ba28c863a03f419b007819905bc05e00d40b704881a22d4816e02d41a3000a312167a079067c6a6000419ba87808d058c0b2035869203f40c70a782961dba43203140f304081e9034c2ce08b401f0aa8dae36a80d211e80f20a7801d03ccdaa365819a0348dae03c816236a8dae365819a0a795220ad41630dd841e01c8161031c3f203140730608071066c612afc40a3028ac99065c3d205040b72d480b603a822d01cc17a00b87d21a1401701c8015064c206005418f0788015062c1c200541870718015004c0120bf418300481b2005417f0058012068417b00580120634177004832d05bc0120d141670618015058c1ee005415f004826903cc01203c8015055c932005415315f8015053c3720054143050801504dc136005411f004811e005410f004810e005414b1ab8015051d23a005413fa848015042c016004810904cce3a005412f42b801504ac012aab412300497a9037c0120378015045c6960054107004a399030c01600480c103eeb5200540bf005801202f40b702d8015028c012028801503dca4600540ef6ed801503ac016004a8e5038c0129e540db8498015034c0128e0409b0268015032cc3e00540bb30d801502bc012911801502ac0121f0409f0048989024c012257408f0048a41022c01224d4087004892901ec93e005406f2508015019c95a00540632e88015017c94e005405b0048855015c01256f40533368015010c05a005403f337801500ec012593402700480160478571008c16e005401f2809ab2708813e70b4017009803a008827608f8c5a06a817e02b801e00f82aa08c824e0a7824204b8416005a89e33ca366183403f01082a9005c0120058e0209d83ca03b86669948802b6f886d009c01200f8a3209d895211d803a08480160088c5a96ba4baa5c80422af83c63fc802694f80e20c88156237a83220c403f004827600e819600f805211d80163808022316a5ae92e82320c880ee1998831014c0125c4403f0048196105803a008827608fa5ae92ea95601489fa00f40531058efaafc83fe1a1824a4a1403f089824a3b0403b008a00200e803e099404708f86560418116940824212e403f102803e052819100fc276254812900ec03e099824a0548039010c2729c483cd00fe002008403b02382f9005c01e00e80161de403b11d80120088c5a00780162248276263894600dc3de199402300782760c6868e00186ea00480363fe8fa23fca53e3eb827624d89461a8801619281dea0c88b61bf80225e780d205940230ac802100dc01209d8936251a65200186e900cc0122a58a92215402708883c1008c27a1f48ab210580260f48d761918d1ea838679007c32209d401b004a039003c6a600340130088122004816e00683b6004801e014806200c845e00f4033008803600e88763209e868c3807a128a08200ca19d00fcaae00e805e010803e195a97a01b404300e802202a801a00d82aa03286fa1f3a4ce0618bde))) (q (q (ReplayFast.packedGroup 4 0xa0401b06981ae18040171be81d5004c31e008400b008800e00980ba007800200b800a2e680de2fd8c16005801a011821604c803e0c0835e36984ae110905216283ea3c3807e004401700380ba007800200280de3058b3e03a802e01b849e12a9dce1b9400b008800e00b80ba0078002030802600c804608584a200e800ab2f83021b9841200584be120403b0038022007802e011844e02e800200984ae0fa8b221288302100813a085804200c803a1e08b5200480ea01c8f761b986b61d083d605c82e20fd86cd011c06e0034033003806e008800e006802e02e801e00080260d7844e12884ae0c084020fa813a0f5806a2c88eda05c88b210f844603b8c0200c908900bc02a003802200b8b9a245813203f402f011802200380ba007800201280ae009801a2c0802e06180f219490f9011c00e02e801e000804a02b8c122c080ea05f805619490fa011405706baadd012c00e02e801e0008b4e2cf80470068185007c01e008403b0f8802100ac322008c02a00e827208f85863168022b7e98ce04d829e102804636f80a206e403b00a8022195804a0aa93ba09388e6015402b00e804a00a808e0dd884e0aa8232276403b003804a00a806e0ed80fe02687ce) (ReplayFast.packedGroup 3 0x448036093800200580a60594003000814203880ea90181ba062818e11c401703580b200580fd006c01a0478089003c27e003401f2a4800d006c0ca00340171a08021002c00a5984003000802a0b3400300a800a0208012459801a005800e01e802631f80022e6801d000c00a0088082004802e0dd811e04380021a695cd00bc00a009808200486fa033a90a00b811e12b955a003807a018803100bc00e00986fa033a90a01e802e018a30679e888a8be809600ccec205a804d00bc00a0208012556402700986fa242402700481a606b800a0aa808245989c1007c0524179002)) (ReplayFast.packedGroup 1 0x2a020801200780020368ff6001800e002400300a801a0dd80820aa87ce))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check2 : (runProg 6 (evenMask 217) (after1,get4 after1 0) part2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z147:=zu 3 0 [2,7,19] (by decide)
  have Z151:=zu 3 0 [2,19,35] (by decide)
  have Z157:=zu 3 0 [1,19,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z251:=zu 5 0 [4,7,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z322:=zl 6 0 [7,4,2,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z542:=zu 10 1 [11,8,42] (by decide)
  have Z545:=zu 10 1 [11,14,42] (by decide)
  have Z547:=zu 10 1 [11,2,42] (by decide)
  have Z548:=zu 10 1 [11,26,42] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z703:=zu 13 1 [12,9,29] (by decide)
  have Z716:=zu 13 1 [9,29,45] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z798:=zl 15 0 [14,13,11,7,31] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z897:=zu 17 0 [19,25,1] (by decide)
  have Z901:=zu 17 0 [21,25,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1045:=zu 20 0 [21,22,4] (by decide)
  have Z1046:=zu 20 0 [21,22,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1078:=zu 20 1 [21,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1169:=zl 22 0 [23,20,18,30,6] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1243:=zu 23 1 [21,7,55] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1246:=zu 23 1 [19,7,55] (by decide)
  have Z1247:=zu 23 1 [31,7,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1257:=zu 24 0 [25,26,8] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1457:=zu 27 1 [31,19,59] (by decide)
  have Z1458:=zu 27 1 [31,11,59] (by decide)
  have Z1459:=zu 27 1 [19,11,59] (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1483:=zu 28 0 [24,20,12] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1559:=zu 29 1 [31,21,13] (by decide)
  have Z1567:=zl 29 1 [28,31,25,21,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1652:=zu 31 1 [30,29,27] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1655:=zu 31 1 [30,29,63] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1662:=zu 31 1 [29,27,23] (by decide)
  have Z1664:=zu 31 1 [29,27,63] (by decide)
  have Z1666:=zu 31 1 [29,23,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1773:=zu 33 1 [35,49,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z1997:=zu 38 0 [39,36,34] (by decide)
  have Z2002:=zu 38 0 [39,34,54] (by decide)
  have Z2003:=zu 38 0 [39,34,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2198:=zu 41 1 [45,33,57] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2640:=zu 51 0 [49,55,35] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2862:=zl 55 0 [54,53,51,63,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2875:=zu 55 1 [54,63,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2881:=zu 55 1 [53,63,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2884:=zu 55 1 [51,63,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2886:=zu 55 1 [63,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2952:=zu 57 0 [56,61,41] (by decide)
  have Z2953:=zu 57 0 [56,61,25] (by decide)
  have Z2963:=zu 57 0 [61,49,41] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3079:=zu 59 1 [58,57,63] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3082:=zu 59 1 [58,57,27] (by decide)
  have Z3083:=zu 59 1 [58,63,51] (by decide)
  have Z3085:=zu 59 1 [58,63,27] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3091:=zu 59 1 [57,63,27] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3096:=zu 59 1 [63,51,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  have Z3241:=zu 62 1 [63,60,30] (by decide)
  have Z3242:=zu 62 1 [63,58,54] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3295:=zu 63 1 [62,59,55] (by decide)
  have Z3297:=zu 63 1 [62,59,31] (by decide)
  have Z3299:=zu 63 1 [62,55,31] (by decide)
  have Z3308:=zu 63 1 [59,55,31] (by decide)
  have Z3314:=zl 63 1 [62,61,55,47,31] (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3355:=zb 3 3 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3380:=zb 5 5 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3384:=zb 6 1 (by decide)
  have Z3385:=zb 6 2 (by decide)
  have Z3386:=zb 6 3 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3471:=zb 15 2 (by decide)
  have Z3472:=zb 15 3 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3505:=zb 18 4 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3524:=zb 20 4 (by decide)
  have Z3525:=zb 20 5 (by decide)
  have Z3528:=zb 21 1 (by decide)
  have Z3531:=zb 21 3 (by decide)
  have Z3536:=zb 22 0 (by decide)
  have Z3540:=zb 22 3 (by decide)
  have Z3553:=zb 24 0 (by decide)
  have Z3557:=zb 24 2 (by decide)
  have Z3563:=zb 25 0 (by decide)
  have Z3569:=zb 25 4 (by decide)
  have Z3570:=zb 25 5 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3574:=zb 26 1 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3579:=zb 26 5 (by decide)
  have Z3581:=zb 27 0 (by decide)
  have Z3582:=zb 27 1 (by decide)
  have Z3585:=zb 27 3 (by decide)
  have Z3589:=zb 28 0 (by decide)
  have Z3591:=zb 28 1 (by decide)
  have Z3596:=zb 28 5 (by decide)
  have Z3601:=zb 29 2 (by decide)
  have Z3603:=zb 29 4 (by decide)
  have Z3613:=m.conC 5 (by decide)
  have Z3614:=zb 31 0 (by decide)
  have Z3615:=zb 31 1 (by decide)
  have Z3617:=zb 31 3 (by decide)
  have Z3618:=zb 31 4 (by decide)
  have Z3619:=zb 31 5 (by decide)
  have Z3620:=m.conC 11 (by decide)
  have Z3632:=zb 33 0 (by decide)
  have Z3633:=zb 33 1 (by decide)
  have Z3635:=zb 33 2 (by decide)
  have Z3639:=zb 33 4 (by decide)
  have Z3641:=zb 33 5 (by decide)
  have Z3652:=zb 35 0 (by decide)
  have Z3654:=zb 35 2 (by decide)
  have Z3665:=zb 36 2 (by decide)
  have Z3672:=zb 37 1 (by decide)
  have Z3680:=zb 38 0 (by decide)
  have Z3684:=zb 38 3 (by decide)
  have Z3686:=zb 38 4 (by decide)
  have Z3690:=zb 39 1 (by decide)
  have Z3691:=zb 39 2 (by decide)
  have Z3707:=zb 41 0 (by decide)
  have Z3708:=zb 41 1 (by decide)
  have Z3710:=zb 41 2 (by decide)
  have Z3713:=zb 41 4 (by decide)
  have Z3715:=zb 41 5 (by decide)
  have Z3716:=zb 42 0 (by decide)
  have Z3719:=zb 42 2 (by decide)
  have Z3722:=zb 42 4 (by decide)
  have Z3733:=zb 44 0 (by decide)
  have Z3735:=zb 44 1 (by decide)
  have Z3738:=zb 44 3 (by decide)
  have Z3756:=m.conC 4 (by decide)
  have Z3758:=zb 47 0 (by decide)
  have Z3759:=zb 47 1 (by decide)
  have Z3760:=zb 47 2 (by decide)
  have Z3761:=zb 47 3 (by decide)
  intro h16 h48 h64 h70 h76 h78 h87 h88 h90 h93 h112 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u12 := (R u76 (m.sepC 11 (by decide)) 76)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u24 := (R u88 (m.sepC 23 (by decide)) 88)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u108 := (R u124 (R u107 (R u76 (zu 43 1 [42,59,11] (by decide)) 76) 107) 124)
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u47 := (R u48 (R u45 (R u43 (zu 46 0 [47,44,42] (by decide)) 43) 45) 48)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u60 := (R u124 (m.sepC 59 (by decide)) 124)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s34528 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 47 4 (by decide)),(zp false [17,24,27] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨Z1025,(zp true [7,19,38] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨Z1858,(R (R (zp true [22,25,26] [] 0 0 (by decide)) u87 87) u90 90),Z1858,Z1858⟩,⟨bk49.2.2.1.2.1,(zp false [29,57] [46] 0 1 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z174,(R (zp true [7,61] [16] 1 0 (by decide)) u126 126),(zp false [18,30,57] [] 0 0 (by decide)),Z174⟩,⟨(R u88 Z1243 88),(zp true [7,37,38] [] 0 0 (by decide)),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z2043,(R (zp true [25,35,41] [] 0 0 (by decide)) u90 90),Z2043,Z2043⟩,⟨Z2880,(zp false [3,24,39] [] 0 0 (by decide)),Z2880,Z2880⟩⟩,⟨⟨(R u88 Z385 88),(R (zp true [22,26] [16] 1 0 (by decide)) u87 87),(zp false [24,39,57] [] 0 0 (by decide)),(R u88 Z385 88)⟩,⟨Z1407,(R (zp true [14,28,41] [] 0 0 (by decide)) u93 93),Z1407,Z1407⟩,⟨bk107.1.2.2.1.2.1,(zp true [31,35,38] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3211,(R (zp false [5,20,51] [] 0 0 (by decide)) u70 70),Z3211,Z3211⟩⟩,⟨⟨Z767,(zp true [31,35] [16] 1 0 (by decide)),(R (zp false [33,53,63] [] 0 0 (by decide)) u64 64),Z767⟩,⟨Z1591,(R (zp true [19,31,61] [] 0 0 (by decide)) u126 126),Z1591,Z1591⟩,⟨bk113.1.1.2.2.2.1,(zp false [9,39] [46] 0 1 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3506,(R (zp false [6,29,63] [] 0 0 (by decide)) u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 53 5 (by decide)),(zp false [17,29,30] [] 0 0 (by decide)),bk65.1.1.2.2.1.1⟩,⟨Z1064,(zp true [7,21,62] [] 0 0 (by decide)),Z1064,Z1064⟩,⟨(R Z1888 u108 108),(R (R (zp true [22,28,41] [] 0 0 (by decide)) u87 87) u93 93),(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨Z2754,(R (zp false [57,63] [46] 0 1 (by decide)) u64 64),Z2754,Z2754⟩⟩,⟨⟨bk1.2.2.2.1.1,(zp true [14,31] [32] 0 1 (by decide)),(zp false [20,27,33] [] 0 0 (by decide)),bk1.2.2.2.1.1⟩,⟨Z1278,(zp true [14,19,26] [] 0 0 (by decide)),Z1278,Z1278⟩,⟨(R u48 Z2063 48),(R (R (zp true [25,55,61] [] 0 0 (by decide)) u90 90) u126 126),(R u48 Z2063 48),(R u48 Z2063 48)⟩,⟨Z2952,(zp false [3,30,39] [] 0 0 (by decide)),Z2952,Z2952⟩⟩,⟨⟨(R u78 (R u76 Z486 76) 78),(R (R (zp true [25,28] [32] 0 1 (by decide)) u90 90) u93 93),(zp false [27,30,57] [] 0 0 (by decide)),(R u78 (R u76 Z486 76) 78)⟩,⟨(R u124 Z1448 124),(zp true [14,35,62] [] 0 0 (by decide)),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨bk45.1.2.1.2.1,(zp true [31,41,62] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3263,(R (R (zp false [5,27,63] [] 0 0 (by decide)) u64 64) u70 70),Z3263,Z3263⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [35,38] [16] 1 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R (R Z1647 u24 24) u64 64),(R (zp true [21,25,37] [] 0 0 (by decide)) u90 90),(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,⟨bk113.1.2.2.1.2.1,(zp false [17,57] [40] 1 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3574,(zp false [9,17,53] [] 0 0 (by decide)),Z3574,Z3574⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(m.conC 7 (by decide)),(R (zp false [17,39,63] [] 0 0 (by decide)) u64 64),bk65.1.2.1.2.2.1⟩,⟨Z1105,(R (zp true [7,25,55] [] 0 0 (by decide)) u90 90),Z1105,Z1105⟩,⟨Z1956,(R (R (zp true [22,38,61] [] 0 0 (by decide)) u87 87) u126 126),Z1956,Z1956⟩,⟨Z2795,(zp false [3,6,20] [] 0 0 (by decide)),Z2795,Z2795⟩⟩,⟨⟨Z308,(R (zp true [19,25] [16] 1 0 (by decide)) u90 90),(zp false [20,30,54] [] 0 0 (by decide)),Z308⟩,⟨Z1318,(zp true [14,21,41] [] 0 0 (by decide)),Z1318,Z1318⟩,⟨Z2091,(zp true [26,35,41] [] 0 0 (by decide)),Z2091,Z2091⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [5,6,18] [] 0 0 (by decide)) u70 70),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [25,62] [16] 1 0 (by decide)) u90 90),(zp false [29,30,54] [] 0 0 (by decide)),bk107.1.1.2.1.2.1⟩,⟨Z1520,(R (zp true [19,21,28] [] 0 0 (by decide)) u93 93),Z1520,Z1520⟩,⟨bk109.2.1.2.1.1,(R (zp true [37,55,61] [] 0 0 (by decide)) u126 126),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3352,(R (zp false [5,39,54] [] 0 0 (by decide)) u70 70),Z3352,Z3352⟩⟩,⟨⟨Z936,(R (zp true [38,61] [32] 0 1 (by decide)) u126 126),Z936,Z936⟩,⟨Z1731,(R (zp true [21,28,37] [] 0 0 (by decide)) u93 93),Z1731,Z1731⟩,⟨bk113.2.1.2.1.1,(zp false [20,39] [46] 0 1 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,⟨Z3619,(R (zp false [9,27,63] [] 0 0 (by decide)) u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zp true [7,21] [32] 0 0 (by decide)),(R (zp false [18,24,63] [] 0 0 (by decide)) u64 64),bk65.2.1.1.2.2.1⟩,⟨Z1160,(R (zp true [7,28,55] [] 0 0 (by decide)) u93 93),Z1160,Z1160⟩,⟨Z1996,(R (R (zp true [25,28,31] [] 0 0 (by decide)) u90 90) u93 93),Z1996,Z1996⟩,⟨Z2841,(zp false [3,17,57] [] 0 0 (by decide)),Z2841,Z2841⟩⟩,⟨⟨Z348,(zp true [21,31] [16] 1 0 (by decide)),(zp false [24,27,57] [] 0 0 (by decide)),Z348⟩,⟨Z1381,(R (zp true [14,25,38] [] 0 0 (by decide)) u90 90),Z1381,Z1381⟩,⟨Z2178,(R (zp true [28,31,41] [] 0 0 (by decide)) u93 93),Z2178,Z2178⟩,⟨(R u124 (R Z3103 u108 108) 124),(R (zp false [5,17,33] [] 0 0 (by decide)) u70 70),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (zp true [28,31] [16] 1 0 (by decide)) u93 93),(zp false [29,53,54] [] 0 0 (by decide)),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1575,(R (zp true [19,22,62] [] 0 0 (by decide)) u87 87),Z1575,Z1575⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [5,20] [40] 1 0 (by decide)) u70 70),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3417,(zp false [6,18,29] [] 0 0 (by decide)),Z3417,Z3417⟩⟩,⟨⟨Z993,(zp true [7,14,26] [] 0 0 (by decide)),Z993,Z993⟩,⟨Z1782,(R (zp true [21,35,61] [] 0 0 (by decide)) u126 126),Z1782,Z1782⟩,⟨Z2660,(R (zp false [24,63] [40] 1 0 (by decide)) u64 64),Z2660,Z2660⟩,⟨Z3707,(zp false [17,18,39] [] 0 0 (by decide)),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 48 1 (by decide)),(zp false [17,24,39] [] 0 0 (by decide)),bk1.1.1.2.1.2.2⟩,⟨Z1029,(zp true [7,19,62] [] 0 0 (by decide)),Z1029,Z1029⟩,⟨Z1866,(R (R (zp true [22,25,41] [] 0 0 (by decide)) u87 87) u90 90),Z1866,Z1866⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [30,63] [40] 1 0 (by decide)) u64 64),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨(R u76 Z178 76),(zp true [14,19] [16] 1 0 (by decide)),(R (zp false [18,39,63] [] 0 0 (by decide)) u64 64),(R u76 Z178 76)⟩,⟨(R u88 Z1247 88),(zp true [7,38,41] [] 0 0 (by decide)),(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨Z2048,(R (zp true [25,37,38] [] 0 0 (by decide)) u90 90),Z2048,Z2048⟩,⟨(R u88 Z2885 88),(zp false [3,27,39] [] 0 0 (by decide)),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R (zp true [22,31] [16] 1 0 (by decide)) u87 87),(zp false [24,53,57] [] 0 0 (by decide)),(R (R Z401 u70 70) u80 80)⟩,⟨Z1411,(zp true [14,31,35] [] 0 0 (by decide)),Z1411,Z1411⟩,⟨bk107.2.1.1.2.1.1,(zp true [31,35,62] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨(R (R Z3236 u47 47) u64 64),(R (zp false [5,24,27] [] 0 0 (by decide)) u70 70),(R (R Z3236 u47 47) u64 64),(R (R Z3236 u47 47) u64 64)⟩⟩,⟨⟨(R Z775 u80 80),(zp true [31,38] [16] 1 0 (by decide)),(zp false [39,53,57] [] 0 0 (by decide)),(R Z775 u80 80)⟩,⟨Z1608,(zp true [19,37,38] [] 0 0 (by decide)),Z1608,Z1608⟩,⟨Z2522,(zp false [17,24] [40] 1 0 (by decide)),Z2522,Z2522⟩,⟨Z3524,(zp false [6,39,51] [] 0 0 (by decide)),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 55 1 (by decide)),(zp false [17,29,53] [] 0 0 (by decide)),(R u65 Z34 65)⟩,⟨Z1078,(R (zp true [7,22,31] [] 0 0 (by decide)) u87 87),Z1078,Z1078⟩,⟨bk45.1.2.1.1.1,(R (zp true [22,31,35] [] 0 0 (by decide)) u87 87),bk45.1.2.1.1.1,bk45.1.2.1.1.1⟩,⟨Z2763,(R (zp false [3,5,20] [] 0 0 (by decide)) u70 70),Z2763,Z2763⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zp true [14,38] [32] 0 1 (by decide)),(zp false [20,27,57] [] 0 0 (by decide)),bk65.2.1.2.2.2.2⟩,⟨(R (R Z1305 u90 90) u93 93),(zp true [14,19,41] [] 0 0 (by decide)),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R u48 Z2067 48),(R (zp true [26,28,35] [] 0 0 (by decide)) u93 93),(R u48 Z2067 48),(R u48 Z2067 48)⟩,⟨(R Z2972 u60 60),(zp false [3,33,39] [] 0 0 (by decide)),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u78 (R u76 Z498 76) 78),(R (zp true [25,35] [16] 1 0 (by decide)) u90 90),(zp false [27,39,51] [] 0 0 (by decide)),(R u78 (R u76 Z498 76) 78)⟩,⟨(R u124 (R u76 Z1458 76) 124),(zp true [14,38,41] [] 0 0 (by decide)),(R u124 (R u76 Z1458 76) 124),(R u124 (R u76 Z1458 76) 124)⟩,⟨bk109.1.2.2.2.2.1,(zp true [35,37,41] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨(R u124 Z3308 124),(R (zp false [5,29,51] [] 0 0 (by decide)) u70 70),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩,⟨⟨Z897,(zp true [35,55] [32] 0 1 (by decide)),Z897,Z897⟩,⟨(R u88 Z1656 88),(R (R (zp true [21,25,61] [] 0 0 (by decide)) u90 90) u126 126),(R u88 Z1656 88),(R u88 Z1656 88)⟩,⟨bk113.1.2.2.2.1,(zp false [18,20] [40] 1 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3582,(zp false [9,20,29] [] 0 0 (by decide)),Z3582,Z3582⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 61 5 (by decide)),(R (zp false [17,51,63] [] 0 0 (by decide)) u64 64),bk65.1.2.2.2.1.1⟩,⟨Z1115,(zp true [7,26,31] [] 0 0 (by decide)),Z1115,Z1115⟩,⟨Z1970,(R (R (zp true [22,55,61] [] 0 0 (by decide)) u87 87) u126 126),Z1970,Z1970⟩,⟨Z2810,(zp false [3,6,51] [] 0 0 (by decide)),Z2810,Z2810⟩⟩,⟨⟨Z320,(zp true [19,37] [32] 0 1 (by decide)),(zp false [20,39,51] [] 0 0 (by decide)),Z320⟩,⟨Z1322,(R (R (zp true [14,22,25] [] 0 0 (by decide)) u87 87) u90 90),Z1322,Z1322⟩,⟨(R Z2099 u112 112),(zp true [26,37,55] [] 0 0 (by decide)),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨(R u124 Z3080 124),(R (zp false [5,6,30] [] 0 0 (by decide)) u70 70),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u76 Z593 76),(zp true [26,31] [16] 1 0 (by decide)),(zp false [29,33,51] [] 0 0 (by decide)),(R u76 Z593 76)⟩,⟨Z1526,(zp true [19,21,38] [] 0 0 (by decide)),Z1526,Z1526⟩,⟨(R u48 bk45.2.2.1.1.1 48),(R (zp true [38,61,62] [] 0 0 (by decide)) u126 126),(R u48 bk45.2.2.1.1.1 48),(R u48 bk45.2.2.1.1.1 48)⟩,⟨Z3359,(R (R (zp false [5,51,63] [] 0 0 (by decide)) u64 64) u70 70),Z3359,Z3359⟩⟩,⟨⟨Z959,(R (zp true [41,61] [16] 1 0 (by decide)) u126 126),Z959,Z959⟩,⟨Z1756,(R (R (zp true [21,28,61] [] 0 0 (by decide)) u93 93) u126 126),Z1756,Z1756⟩,⟨bk113.2.1.1.1.2.1,(zp false [20,54] [40] 1 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,⟨Z3635,(R (zp false [9,29,63] [] 0 0 (by decide)) u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z141,(R (zp true [7,25] [16] 1 0 (by decide)) u90 90),(R (zp false [18,27,63] [] 0 0 (by decide)) u64 64),Z141⟩,⟨Z1164,(zp true [7,31,37] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨Z2006,(R (R (zp true [25,28,55] [] 0 0 (by decide)) u90 90) u93 93),Z2006,Z2006⟩,⟨(R (R Z2862 u24 24) u64 64),(zp false [3,18,30] [] 0 0 (by decide)),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R Z352 u87 87),(zp true [21,37] [16] 1 0 (by decide)),(zp false [24,29,53] [] 0 0 (by decide)),(R Z352 u87 87)⟩,⟨Z1387,(R (zp true [14,25,62] [] 0 0 (by decide)) u90 90),Z1387,Z1387⟩,⟨(R Z2202 u108 108),(R (zp true [28,35,37] [] 0 0 (by decide)) u93 93),(R Z2202 u108 108),(R Z2202 u108 108)⟩,⟨bk45.2.2.2.1.1,(R (zp false [5,17,54] [] 0 0 (by decide)) u70 70),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨(R u78 Z703 78),(R (zp true [28,35] [32] 0 1 (by decide)) u93 93),(R (zp false [29,57,63] [] 0 0 (by decide)) u64 64),(R u78 Z703 78)⟩,⟨Z1579,(R (zp true [19,25,37] [] 0 0 (by decide)) u90 90),Z1579,Z1579⟩,⟨(R u49 Z2505 49),(R (zp false [5,30] [40] 1 0 (by decide)) u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3471,(zp false [6,20,27] [] 0 0 (by decide)),Z3471,Z3471⟩⟩,⟨⟨Z1003,(zp true [7,14,37] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [21,37,61] [] 0 0 (by decide)) u126 126),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨Z2666,(zp false [27,30] [40] 1 0 (by decide)),Z2666,Z2666⟩,⟨Z3715,(zp false [17,18,57] [] 0 0 (by decide)),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 51 1 (by decide)),(zp false [17,24,57] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨(R u88 Z1033 88),(R (zp true [7,21,28] [] 0 0 (by decide)) u93 93),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1873,(R (R (zp true [22,26,28] [] 0 0 (by decide)) u87 87) u93 93),Z1873,Z1873⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [33,63] [40] 1 0 (by decide)) u64 64),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R u76 Z185 76),(R (zp true [14,22] [32] 0 1 (by decide)) u87 87),(R (zp false [18,54,63] [] 0 0 (by decide)) u64 64),(R u76 Z185 76)⟩,⟨(R u88 (R Z1251 u87 87) 88),(R (zp true [7,41,61] [] 0 0 (by decide)) u126 126),(R u88 (R Z1251 u87 87) 88),(R u88 (R Z1251 u87 87) 88)⟩,⟨Z2053,(R (zp true [25,37,62] [] 0 0 (by decide)) u90 90),Z2053,Z2053⟩,⟨bk49.2.2.2.1.1,(zp false [3,29,33] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [22,41] [32] 0 1 (by decide)) u87 87),(zp false [27,29,39] [] 0 0 (by decide)),bk65.2.2.2.2.1.2⟩,⟨Z1415,(zp true [14,31,55] [] 0 0 (by decide)),Z1415,Z1415⟩,⟨bk107.2.1.1.2.1.2,(R (zp true [31,37,61] [] 0 0 (by decide)) u126 126),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3242,(R (zp false [5,24,57] [] 0 0 (by decide)) u70 70),Z3242,Z3242⟩⟩,⟨⟨(R u48 (R u16 Z797 16) 48),(zp true [31,55] [16] 1 0 (by decide)),(R (zp false [51,54,63] [] 0 0 (by decide)) u64 64),(R u48 (R u16 Z797 16) 48)⟩,⟨(R Z1621 u93 93),(R (zp true [21,22,26] [] 0 0 (by decide)) u87 87),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨bk49.1.2.1.2.1,(zp false [17,29] [46] 0 1 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3536,(zp false [6,51,54] [] 0 0 (by decide)),Z3536,Z3536⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 57 1 (by decide)),(zp false [17,30,51] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨(R Z1093 u93 93),(R (zp true [7,22,62] [] 0 0 (by decide)) u87 87),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨bk109.1.1.2.1.2,(R (R (zp true [22,31,61] [] 0 0 (by decide)) u87 87) u126 126),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2779,(R (zp false [3,5,33] [] 0 0 (by decide)) u70 70),Z2779,Z2779⟩⟩,⟨⟨Z263,(zp true [14,55] [32] 0 1 (by decide)),(zp false [20,29,39] [] 0 0 (by decide)),Z263⟩,⟨Z1310,(R (zp true [14,21,22] [] 0 0 (by decide)) u87 87),Z1310,Z1310⟩,⟨Z2076,(R (zp true [26,28,62] [] 0 0 (by decide)) u93 93),Z2076,Z2076⟩,⟨Z2999,(zp false [3,39,54] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨bk43.1.1.2.1.2.1,(R (zp true [25,38] [16] 1 0 (by decide)) u90 90),(R (zp false [27,51,63] [] 0 0 (by decide)) u64 64),bk43.1.1.2.1.2.1⟩,⟨Z1471,(R (zp true [14,41,61] [] 0 0 (by decide)) u126 126),Z1471,Z1471⟩,⟨bk109.2.1.1.2.1,(zp true [35,41,55] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3320,(R (R (zp false [5,29,63] [] 0 0 (by decide)) u64 64) u70 70),Z3320,Z3320⟩⟩,⟨⟨Z906,(zp true [37,41] [16] 1 0 (by decide)),Z906,Z906⟩,⟨(R u88 Z1666 88),(zp true [21,26,37] [] 0 0 (by decide)),(R u88 Z1666 88),(R u88 Z1666 88)⟩,⟨bk113.1.2.1.2.1,(R (zp false [18,63] [40] 1 0 (by decide)) u64 64),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3596,(zp false [9,24,30] [] 0 0 (by decide)),Z3596,Z3596⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 62 2 (by decide)),(zp false [18,20,27] [] 0 0 (by decide)),bk1.2.1.2.1.2.2⟩,⟨(R u88 Z1125 88),(zp true [7,26,41] [] 0 0 (by decide)),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1983,(R (zp true [25,26,31] [] 0 0 (by decide)) u90 90),Z1983,Z1983⟩,⟨Z2830,(zp false [3,17,20] [] 0 0 (by decide)),Z2830,Z2830⟩⟩,⟨⟨Z328,(zp true [19,62] [16] 1 0 (by decide)),(zp false [20,51,53] [] 0 0 (by decide)),Z328⟩,⟨Z1326,(R (zp true [14,22,55] [] 0 0 (by decide)) u87 87),Z1326,Z1326⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp true [26,41,55] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R u124 Z3087 124),(R (R (zp false [5,6,63] [] 0 0 (by decide)) u64 64) u70 70),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R (R (R u76 Z613 76) u80 80) u108 108),(zp true [26,38] [16] 1 0 (by decide)),(zp false [29,39,51] [] 0 0 (by decide)),(R (R (R u76 Z613 76) u80 80) u108 108)⟩,⟨Z1534,(zp true [19,21,62] [] 0 0 (by decide)),Z1534,Z1534⟩,⟨bk45.2.1.2.1.2.1,(zp false [3,18] [46] 0 1 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨Z3378,(zp false [6,17,18] [] 0 0 (by decide)),Z3378,Z3378⟩⟩,⟨⟨(R Z983 u87 87),(R (zp true [55,61] [16] 1 0 (by decide)) u126 126),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1772,(zp true [21,31,38] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨Z2647,(zp false [24,27] [40] 1 0 (by decide)),Z2647,Z2647⟩,⟨Z3654,(zp false [9,53,57] [] 0 0 (by decide)),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z160,(R (zp true [7,28] [16] 1 0 (by decide)) u93 93),(zp false [18,29,51] [] 0 0 (by decide)),Z160⟩,⟨Z1168,(R (zp true [7,31,61] [] 0 0 (by decide)) u126 126),Z1168,Z1168⟩,⟨(R Z2021 u47 47),(R (zp true [25,31,37] [] 0 0 (by decide)) u90 90),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z2867,(R (zp false [3,18,63] [] 0 0 (by decide)) u64 64),Z2867,Z2867⟩⟩,⟨⟨Z357,(zp true [21,55] [16] 1 0 (by decide)),(zp false [24,30,39] [] 0 0 (by decide)),Z357⟩,⟨Z1391,(zp true [14,26,41] [] 0 0 (by decide)),Z1391,Z1391⟩,⟨bk43.1.2.2.2.1.2,(R (zp true [28,37,41] [] 0 0 (by decide)) u93 93),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R (R Z3153 u93 93) u126 126),(R (zp false [5,18,29] [] 0 0 (by decide)) u70 70),(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R (zp true [28,41] [16] 1 0 (by decide)) u93 93),(zp false [30,51,53] [] 0 0 (by decide)),(R (R u78 Z720 78) u80 80)⟩,⟨Z1583,(R (zp true [19,25,62] [] 0 0 (by decide)) u90 90),Z1583,Z1583⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [5,53] [40] 1 0 (by decide)) u70 70),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3491,(zp false [6,20,54] [] 0 0 (by decide)),Z3491,Z3491⟩⟩,⟨⟨(R u88 Z1016 88),(R (zp true [7,14,61] [] 0 0 (by decide)) u126 126),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [21,38,61] [] 0 0 (by decide)) u126 126),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R u124 Z2671 124),(zp false [27,51] [40] 1 0 (by decide)),(R u124 Z2671 124),(R u124 Z2671 124)⟩,⟨Z3733,(zp false [17,20,29] [] 0 0 (by decide)),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 53 0 (by decide)),(zp false [17,27,39] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨Z1044,(zp true [7,21,38] [] 0 0 (by decide)),Z1044,Z1044⟩,⟨Z1882,(R (R (zp true [22,26,61] [] 0 0 (by decide)) u87 87) u126 126),Z1882,Z1882⟩,⟨Z2734,(R (zp false [51,63] [46] 0 1 (by decide)) u64 64),Z2734,Z2734⟩⟩,⟨⟨Z194,(zp true [14,26] [32] 0 1 (by decide)),(zp false [20,24,53] [] 0 0 (by decide)),Z194⟩,⟨Z1257,(R (zp true [7,61,62] [] 0 0 (by decide)) u126 126),Z1257,Z1257⟩,⟨(R u48 Z2057 48),(R (zp true [25,38,62] [] 0 0 (by decide)) u90 90),(R u48 Z2057 48),(R u48 Z2057 48)⟩,⟨bk113.2.2.2.2.1.2,(zp false [3,29,54] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z459,(R (zp true [22,62] [32] 0 1 (by decide)) u87 87),(R (zp false [27,29,63] [] 0 0 (by decide)) u64 64),Z459⟩,⟨(R (R Z1437 u12 12) u60 60),(zp true [14,35,38] [] 0 0 (by decide)),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u48 bk43.2.1.2.2.2.1 48),(R (zp true [31,38,61] [] 0 0 (by decide)) u126 126),(R u48 bk43.2.1.2.2.2.1 48),(R u48 bk43.2.1.2.2.2.1 48)⟩,⟨Z3258,(R (zp false [5,27,33] [] 0 0 (by decide)) u70 70),Z3258,Z3258⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [31,61] [32] 0 1 (by decide)) u126 126),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1625,(R (R (zp true [21,22,61] [] 0 0 (by decide)) u87 87) u126 126),Z1625,Z1625⟩,⟨bk49.1.2.2.2.2.2,(zp false [17,39] [46] 0 1 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3563,(zp false [9,17,24] [] 0 0 (by decide)),Z3563,Z3563⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(m.conC 0 (by decide)),(R (zp false [17,33,63] [] 0 0 (by decide)) u64 64),bk1.1.2.2.1.1⟩,⟨Z1101,(R (zp true [7,25,35] [] 0 0 (by decide)) u90 90),Z1101,Z1101⟩,⟨Z1939,(R (zp true [22,37,41] [] 0 0 (by decide)) u87 87),Z1939,Z1939⟩,⟨(R Z2784 u126 126),(R (zp false [3,5,54] [] 0 0 (by decide)) u70 70),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R Z271 u14 14),(zp true [14,62] [32] 0 1 (by decide)),(zp false [20,29,57] [] 0 0 (by decide)),(R Z271 u14 14)⟩,⟨Z1314,(zp true [14,21,31] [] 0 0 (by decide)),Z1314,Z1314⟩,⟨Z2082,(zp true [26,31,55] [] 0 0 (by decide)),Z2082,Z2082⟩,⟨(R u124 bk107.2.2.2.1.2.2 124),(R (zp false [3,51,63] [] 0 0 (by decide)) u64 64),(R u124 bk107.2.2.2.1.2.2 124),(R u124 bk107.2.2.2.1.2.2 124)⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R (zp true [25,55] [16] 1 0 (by decide)) u90 90),(zp false [29,30,33] [] 0 0 (by decide)),(R u107 (R u76 Z545 76) 107)⟩,⟨Z1488,(R (zp true [14,61,62] [] 0 0 (by decide)) u126 126),Z1488,Z1488⟩,⟨bk109.1.2.2.1.1,(zp true [37,38,55] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3326,(R (zp false [5,33,39] [] 0 0 (by decide)) u70 70),Z3326,Z3326⟩⟩,⟨⟨(R Z931 u90 90),(zp true [37,62] [16] 1 0 (by decide)),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(R (zp true [21,26,61] [] 0 0 (by decide)) u126 126),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨bk49.2.1.1.1.2.1,(zp false [20,29] [46] 0 1 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3614,(zp false [9,27,29] [] 0 0 (by decide)),Z3614,Z3614⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zp true [7,14] [16] 1 0 (by decide)),(zp false [18,24,29] [] 0 0 (by decide)),bk65.2.1.2.1.1⟩,⟨(R u88 Z1136 88),(R (zp true [7,28,31] [] 0 0 (by decide)) u93 93),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R Z1992 u70 70),(R (zp true [25,26,41] [] 0 0 (by decide)) u90 90),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R Z2837 u87 87),(zp false [3,17,33] [] 0 0 (by decide)),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z335,(zp true [21,26] [16] 1 0 (by decide)),(zp false [24,27,29] [] 0 0 (by decide)),Z335⟩,⟨Z1361,(R (R (zp true [14,25,28] [] 0 0 (by decide)) u90 90) u93 93),Z1361,Z1361⟩,⟨Z2155,(R (zp true [26,61,62] [] 0 0 (by decide)) u126 126),Z2155,Z2155⟩,⟨(R u124 Z3096 124),(R (zp false [5,17,24] [] 0 0 (by decide)) u70 70),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R (R (R u76 Z617 76) u80 80) u108 108),(zp true [26,55] [32] 0 1 (by decide)),(R (zp false [29,39,63] [] 0 0 (by decide)) u64 64),(R (R (R u76 Z617 76) u80 80) u108 108)⟩,⟨(R (R (R Z1567 u90 90) u93 93) u126 126),(R (zp true [19,22,31] [] 0 0 (by decide)) u87 87),(R (R (R Z1567 u90 90) u93 93) u126 126),(R (R (R Z1567 u90 90) u93 93) u126 126)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [3,63] [40] 1 0 (by decide)) u64 64),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3385,(zp false [6,17,51] [] 0 0 (by decide)),Z3385,Z3385⟩⟩,⟨⟨(R Z988 u87 87),(zp true [7,14,19] [] 0 0 (by decide)),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1778,(zp true [21,35,37] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨(R Z2652 u60 60),(zp false [24,39] [40] 1 0 (by decide)),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3684,(zp false [17,18,24] [] 0 0 (by decide)),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(zp true [7,38] [32] 0 1 (by decide)),(R (zp false [18,29,63] [] 0 0 (by decide)) u64 64),(R Z165 u12 12)⟩,⟨(R u88 Z1239 88),(zp true [7,35,41] [] 0 0 (by decide)),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z2032,(R (R (zp true [25,31,61] [] 0 0 (by decide)) u90 90) u126 126),Z2032,Z2032⟩,⟨(R u88 Z2873 88),(zp false [3,20,39] [] 0 0 (by decide)),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u16 Z364 16),(zp true [21,62] [16] 1 0 (by decide)),(zp false [24,30,57] [] 0 0 (by decide)),(R u16 Z364 16)⟩,⟨Z1395,(R (zp true [14,28,31] [] 0 0 (by decide)) u93 93),Z1395,Z1395⟩,⟨bk43.1.2.1.2.2.2,(R (R (zp true [28,55,61] [] 0 0 (by decide)) u93 93) u126 126),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨(R Z3181 u64 64),(R (zp false [5,20,27] [] 0 0 (by decide)) u70 70),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z724,(R (R (zp true [28,61] [16] 1 0 (by decide)) u93 93) u126 126),(R (zp false [30,54,63] [] 0 0 (by decide)) u64 64),Z724⟩,⟨Z1587,(R (zp true [19,28,31] [] 0 0 (by decide)) u93 93),Z1587,Z1587⟩,⟨bk113.1.1.2.1.2.1,(zp false [6,20] [40] 1 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3498,(zp false [6,29,39] [] 0 0 (by decide)),Z3498,Z3498⟩⟩,⟨⟨(R u88 Z1020 88),(R (zp true [7,19,25] [] 0 0 (by decide)) u90 90),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1849,(zp true [21,41,62] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨Z2677,(zp false [29,39] [40] 1 0 (by decide)),Z2677,Z2677⟩,⟨Z3758,(zp false [17,20,53] [] 0 0 (by decide)),Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(m.conC 10 (by decide)),(zp false [17,24,29] [] 0 0 (by decide)),bk1.1.1.1.2.1⟩,⟨(R u88 Z1026 88),(zp true [7,19,41] [] 0 0 (by decide)),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1862,(R (R (R (zp true [22,25,28] [] 0 0 (by decide)) u87 87) u90 90) u93 93),Z1862,Z1862⟩,⟨bk49.2.1.2.2.1,(R (zp false [29,63] [40] 1 0 (by decide)) u64 64),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨(R u76 Z175 76),(R (zp true [7,61] [32] 0 1 (by decide)) u126 126),(R (zp false [18,30,63] [] 0 0 (by decide)) u64 64),(R u76 Z175 76)⟩,⟨(R u88 Z1244 88),(zp true [7,37,55] [] 0 0 (by decide)),(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨Z2044,(R (zp true [25,35,55] [] 0 0 (by decide)) u90 90),Z2044,Z2044⟩,⟨(R u88 Z2881 88),(zp false [3,24,51] [] 0 0 (by decide)),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨Z386,(R (R (zp true [22,28] [16] 1 0 (by decide)) u87 87) u93 93),(R (zp false [24,39,63] [] 0 0 (by decide)) u64 64),Z386⟩,⟨Z1408,(R (zp true [14,28,55] [] 0 0 (by decide)) u93 93),Z1408,Z1408⟩,⟨bk107.1.2.2.1.2.2,(zp true [31,35,41] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R (R Z3232 u47 47) u64 64),(R (zp false [5,20,53] [] 0 0 (by decide)) u70 70),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R Z772 u80 80),(zp true [31,35] [32] 0 1 (by decide)),(zp false [39,51,53] [] 0 0 (by decide)),(R Z772 u80 80)⟩,⟨Z1592,(zp true [19,35,37] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨bk113.1.2.1.1.2.2,(zp false [17,18] [46] 0 1 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3517,(zp false [6,30,39] [] 0 0 (by decide)),Z3517,Z3517⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(m.conC 3 (by decide)),(zp false [17,29,33] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨Z1065,(R (R (zp true [7,22,25] [] 0 0 (by decide)) u87 87) u90 90),Z1065,Z1065⟩,⟨(R Z1889 u108 108),(R (R (zp true [22,28,55] [] 0 0 (by decide)) u87 87) u93 93),(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨Z2756,(R (zp false [3,5,6] [] 0 0 (by decide)) u70 70),Z2756,Z2756⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zp true [14,35] [16] 1 0 (by decide)),(zp false [20,27,39] [] 0 0 (by decide)),bk65.2.2.1.2.2.1⟩,⟨(R (R Z1301 u90 90) u93 93),(R (zp true [14,19,28] [] 0 0 (by decide)) u93 93),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R u48 Z2064 48),(R (zp true [25,55,62] [] 0 0 (by decide)) u90 90),(R u48 Z2064 48),(R u48 Z2064 48)⟩,⟨Z2953,(zp false [3,30,51] [] 0 0 (by decide)),Z2953,Z2953⟩⟩,⟨⟨(R u76 Z489 76),(R (zp true [25,31] [16] 0 0 (by decide)) u90 90),(R (zp false [27,30,63] [] 0 0 (by decide)) u64 64),(R u76 Z489 76)⟩,⟨(R u124 (R u76 Z1449 76) 124),(zp true [14,37,41] [] 0 0 (by decide)),(R u124 (R u76 Z1449 76) 124),(R u124 (R u76 Z1449 76) 124)⟩,⟨bk45.2.1.1.2.2.2,(R (zp true [31,55,61] [] 0 0 (by decide)) u126 126),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨(R u124 Z3295 124),(R (zp false [5,29,30] [] 0 0 (by decide)) u70 70),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [35,38] [32] 0 1 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1652,(R (zp true [21,25,38] [] 0 0 (by decide)) u90 90),Z1652,Z1652⟩,⟨bk113.1.2.1.2.2.2,(zp false [17,57] [46] 0 1 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3575,(zp false [9,17,57] [] 0 0 (by decide)),Z3575,Z3575⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 61 2 (by decide)),(zp false [17,51,53] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨Z1112,(R (R (zp true [7,25,61] [] 0 0 (by decide)) u90 90) u126 126),Z1112,Z1112⟩,⟨Z1959,(R (zp true [22,41,55] [] 0 0 (by decide)) u87 87),Z1959,Z1959⟩,⟨Z2796,(zp false [3,6,29] [] 0 0 (by decide)),Z2796,Z2796⟩⟩,⟨⟨Z309,(R (zp true [19,25] [32] 0 1 (by decide)) u90 90),(R (zp false [20,30,63] [] 0 0 (by decide)) u64 64),Z309⟩,⟨Z1319,(zp true [14,21,55] [] 0 0 (by decide)),Z1319,Z1319⟩,⟨Z2094,(zp true [26,35,55] [] 0 0 (by decide)),Z2094,Z2094⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [5,6,20] [] 0 0 (by decide)) u70 70),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [25,62] [32] 0 1 (by decide)) u90 90),(zp false [29,30,57] [] 0 0 (by decide)),bk107.1.1.1.2.1.2⟩,⟨Z1521,(zp true [19,21,31] [] 0 0 (by decide)),Z1521,Z1521⟩,⟨(R u109 Z2328 109),(R (zp true [37,61,62] [] 0 0 (by decide)) u126 126),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3353,(R (R (zp false [5,39,63] [] 0 0 (by decide)) u64 64) u70 70),Z3353,Z3353⟩⟩,⟨⟨Z941,(zp true [38,62] [32] 0 1 (by decide)),Z941,Z941⟩,⟨Z1742,(R (zp true [21,28,38] [] 0 0 (by decide)) u93 93),Z1742,Z1742⟩,⟨bk113.2.1.1.2.2.1,(zp false [20,51] [40] 1 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,⟨Z3620,(zp false [9,29,30] [] 0 0 (by decide)),Z3620,Z3620⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zp true [7,21] [32] 0 1 (by decide)),(zp false [18,27,29] [] 0 0 (by decide)),bk65.2.1.1.1.2.1⟩,⟨Z1161,(R (R (zp true [7,28,61] [] 0 0 (by decide)) u93 93) u126 126),Z1161,Z1161⟩,⟨Z1997,(R (R (zp true [25,28,37] [] 0 0 (by decide)) u90 90) u93 93),Z1997,Z1997⟩,⟨Z2843,(R (zp false [3,17,63] [] 0 0 (by decide)) u64 64),Z2843,Z2843⟩⟩,⟨⟨(R Z349 u87 87),(zp true [21,31] [32] 0 1 (by decide)),(R (zp false [24,27,63] [] 0 0 (by decide)) u64 64),(R Z349 u87 87)⟩,⟨Z1382,(R (zp true [14,25,41] [] 0 0 (by decide)) u90 90),Z1382,Z1382⟩,⟨Z2198,(R (zp true [28,31,55] [] 0 0 (by decide)) u93 93),Z2198,Z2198⟩,⟨(R u124 (R Z3104 u108 108) 124),(R (zp false [5,17,39] [] 0 0 (by decide)) u70 70),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (zp true [28,31] [32] 0 0 (by decide)) u93 93),(zp false [29,53,57] [] 0 0 (by decide)),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1576,(R (zp true [19,25,26] [] 0 0 (by decide)) u90 90),Z1576,Z1576⟩,⟨bk49.1.1.1.2.1,(R (zp false [5,20] [46] 0 1 (by decide)) u70 70),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3460,(zp false [6,18,30] [] 0 0 (by decide)),Z3460,Z3460⟩⟩,⟨⟨Z997,(R (zp true [7,14,28] [] 0 0 (by decide)) u93 93),Z997,Z997⟩,⟨Z1784,(zp true [21,35,62] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨(R u124 Z2662 124),(R (zp false [24,63] [46] 0 1 (by decide)) u64 64),(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3708,(zp false [17,18,51] [] 0 0 (by decide)),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 48 2 (by decide)),(zp false [17,24,51] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨Z1030,(R (zp true [7,21,22] [] 0 0 (by decide)) u87 87),Z1030,Z1030⟩,⟨Z1867,(R (R (zp true [22,25,55] [] 0 0 (by decide)) u87 87) u90 90),Z1867,Z1867⟩,⟨bk113.2.2.1.1.1,(R (zp false [30,63] [46] 0 1 (by decide)) u64 64),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R u76 Z181 76),(zp true [14,19] [32] 0 1 (by decide)),(zp false [18,51,54] [] 0 0 (by decide)),(R u76 Z181 76)⟩,⟨(R u88 (R Z1248 u87 87) 88),(zp true [7,38,55] [] 0 0 (by decide)),(R u88 (R Z1248 u87 87) 88),(R u88 (R Z1248 u87 87) 88)⟩,⟨Z2049,(R (zp true [25,37,41] [] 0 0 (by decide)) u90 90),Z2049,Z2049⟩,⟨(R u88 Z2886 88),(zp false [3,27,53] [] 0 0 (by decide)),(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨Z406,(R (zp true [22,31] [32] 0 1 (by decide)) u87 87),(zp false [24,54,57] [] 0 0 (by decide)),Z406⟩,⟨Z1412,(zp true [14,31,37] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨bk107.2.1.1.1.2.1,(zp true [31,37,38] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨(R Z3237 u47 47),(R (zp false [5,24,29] [] 0 0 (by decide)) u70 70),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z776,(zp true [31,38] [32] 0 1 (by decide)),(R (zp false [39,53,63] [] 0 0 (by decide)) u64 64),Z776⟩,⟨Z1617,(zp true [19,37,55] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨bk49.1.2.1.2.2.2,(zp false [17,24] [46] 0 1 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3525,(zp false [6,39,54] [] 0 0 (by decide)),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z35,(zb 55 3 (by decide)),(zp false [17,29,54] [] 0 0 (by decide)),Z35⟩,⟨(R (R Z1089 u87 87) u93 93),(R (zp true [7,22,41] [] 0 0 (by decide)) u87 87),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1913,(R (zp true [22,31,38] [] 0 0 (by decide)) u87 87),Z1913,Z1913⟩,⟨Z2770,(R (zp false [3,5,27] [] 0 0 (by decide)) u70 70),Z2770,Z2770⟩⟩,⟨⟨bk65.2.2.1.1.1,(zp true [14,41] [16] 1 0 (by decide)),(R (zp false [20,27,63] [] 0 0 (by decide)) u64 64),bk65.2.2.1.1.1⟩,⟨(R Z1306 u93 93),(zp true [14,19,55] [] 0 0 (by decide)),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2068,(R (zp true [26,28,37] [] 0 0 (by decide)) u93 93),Z2068,Z2068⟩,⟨(R u124 Z2975 124),(zp false [3,33,53] [] 0 0 (by decide)),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u76 Z500 76),(R (zp true [25,35] [32] 0 1 (by decide)) u90 90),(zp false [27,39,57] [] 0 0 (by decide)),(R u76 Z500 76)⟩,⟨(R u124 (R u76 Z1459 76) 124),(zp true [14,38,55] [] 0 0 (by decide)),(R u124 (R u76 Z1459 76) 124),(R u124 (R u76 Z1459 76) 124)⟩,⟨bk109.1.2.2.2.1,(zp true [35,37,55] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨(R (R Z3314 u112 112) u126 126),(R (zp false [5,29,53] [] 0 0 (by decide)) u70 70),(R (R Z3314 u112 112) u126 126),(R (R Z3314 u112 112) u126 126)⟩⟩,⟨⟨Z901,(R (zp true [35,61] [32] 0 1 (by decide)) u126 126),Z901,Z901⟩,⟨(R u88 Z1660 88),(R (zp true [21,25,62] [] 0 0 (by decide)) u90 90),(R u88 Z1660 88),(R u88 Z1660 88)⟩,⟨bk113.1.2.2.1.2.2,(zp false [18,30] [40] 1 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3585,(R (zp false [9,20,63] [] 0 0 (by decide)) u64 64),Z3585,Z3585⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 62 0 (by decide)),(zp false [17,53,57] [] 0 0 (by decide)),bk65.1.2.1.1.2.1⟩,⟨(R Z1121 u24 24),(zp true [7,26,35] [] 0 0 (by decide)),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1975,(R (zp true [22,55,62] [] 0 0 (by decide)) u87 87),Z1975,Z1975⟩,⟨Z2815,(zp false [3,6,53] [] 0 0 (by decide)),Z2815,Z2815⟩⟩,⟨⟨Z321,(zp true [19,41] [16] 1 0 (by decide)),(zp false [20,39,53] [] 0 0 (by decide)),Z321⟩,⟨Z1323,(R (zp true [14,22,26] [] 0 0 (by decide)) u87 87),Z1323,Z1323⟩,⟨(R Z2100 u112 112),(R (zp true [26,37,61] [] 0 0 (by decide)) u126 126),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨(R u124 Z3082 124),(R (zp false [5,6,51] [] 0 0 (by decide)) u70 70),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u76 Z594 76),(zp true [26,31] [32] 0 1 (by decide)),(zp false [29,33,53] [] 0 0 (by decide)),(R u76 Z594 76)⟩,⟨Z1528,(zp true [19,21,41] [] 0 0 (by decide)),Z1528,Z1528⟩,⟨(R u48 bk45.2.2.1.1.2.2 48),(R (zp true [41,55,61] [] 0 0 (by decide)) u126 126),(R u48 bk45.2.2.1.1.2.2 48),(R u48 bk45.2.2.1.1.2.2 48)⟩,⟨Z3372,(R (R (zp false [5,53,63] [] 0 0 (by decide)) u64 64) u70 70),Z3372,Z3372⟩⟩,⟨⟨Z960,(R (zp true [41,61] [32] 0 1 (by decide)) u126 126),Z960,Z960⟩,⟨Z1768,(R (zp true [21,28,62] [] 0 0 (by decide)) u93 93),Z1768,Z1768⟩,⟨Z2626,(zp false [20,57] [40] 1 0 (by decide)),Z2626,Z2626⟩,⟨Z3639,(R (zp false [9,30,63] [] 0 0 (by decide)) u64 64),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z147,(R (zp true [7,25] [32] 0 1 (by decide)) u90 90),(zp false [18,29,30] [] 0 0 (by decide)),Z147⟩,⟨Z1165,(zp true [7,31,38] [] 0 0 (by decide)),Z1165,Z1165⟩,⟨(R Z2017 u47 47),(R (R (R (zp true [25,28,61] [] 0 0 (by decide)) u90 90) u93 93) u126 126),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R (R Z2864 u24 24) u64 64),(zp false [3,18,39] [] 0 0 (by decide)),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z353,(zp true [21,37] [32] 0 1 (by decide)),(zp false [24,29,57] [] 0 0 (by decide)),Z353⟩,⟨Z1388,(R (zp true [14,26,28] [] 0 0 (by decide)) u93 93),Z1388,Z1388⟩,⟨(R Z2203 u108 108),(R (zp true [28,35,41] [] 0 0 (by decide)) u93 93),(R Z2203 u108 108),(R Z2203 u108 108)⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [5,17,57] [] 0 0 (by decide)) u70 70),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨(R u78 Z716 78),(R (zp true [28,37] [16] 1 0 (by decide)) u93 93),(zp false [30,33,39] [] 0 0 (by decide)),(R u78 Z716 78)⟩,⟨Z1580,(R (zp true [19,25,41] [] 0 0 (by decide)) u90 90),Z1580,Z1580⟩,⟨bk113.1.1.1.2.1,(R (zp false [5,30] [46] 0 1 (by decide)) u70 70),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3472,(zp false [6,20,29] [] 0 0 (by decide)),Z3472,Z3472⟩⟩,⟨⟨Z1004,(zp true [7,14,38] [] 0 0 (by decide)),Z1004,Z1004⟩,⟨bk107.1.1.2.2.1.2,(zp true [21,37,62] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨(R u124 Z2668 124),(zp false [27,30] [46] 0 1 (by decide)),(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3716,(R (zp false [17,18,63] [] 0 0 (by decide)) u64 64),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 51 2 (by decide)),(R (zp false [17,24,63] [] 0 0 (by decide)) u64 64),bk65.1.1.1.1.1⟩,⟨(R u88 Z1034 88),(zp true [7,21,31] [] 0 0 (by decide)),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1875,(R (zp true [22,26,31] [] 0 0 (by decide)) u87 87),Z1875,Z1875⟩,⟨bk113.2.1.2.2.2.2,(zp false [39,53] [40] 1 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z186,(R (zp true [14,25] [16] 1 0 (by decide)) u90 90),(R (zp false [18,57,63] [] 0 0 (by decide)) u64 64),Z186⟩,⟨(R u88 (R Z1252 u87 87) 88),(zp true [7,41,62] [] 0 0 (by decide)),(R u88 (R Z1252 u87 87) 88),(R u88 (R Z1252 u87 87) 88)⟩,⟨(R u48 Z2054 48),(R (zp true [25,38,41] [] 0 0 (by decide)) u90 90),(R u48 Z2054 48),(R u48 Z2054 48)⟩,⟨bk113.2.2.2.1.2.2,(zp false [3,29,39] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (zp true [22,55] [16] 1 0 (by decide)) u87 87),(zp false [27,29,51] [] 0 0 (by decide)),bk65.2.2.2.1.2.1⟩,⟨Z1418,(R (zp true [14,31,61] [] 0 0 (by decide)) u126 126),Z1418,Z1418⟩,⟨(R (R u107 Z2241 107) u108 108),(zp true [31,37,62] [] 0 0 (by decide)),(R (R u107 Z2241 107) u108 108),(R (R u107 Z2241 107) u108 108)⟩,⟨Z3246,(R (R (zp false [5,24,63] [] 0 0 (by decide)) u64 64) u70 70),Z3246,Z3246⟩⟩,⟨⟨(R u16 (R (R Z798 u12 12) u14 14) 16),(zp true [31,55] [32] 0 0 (by decide)),(R (zp false [51,57,63] [] 0 0 (by decide)) u64 64),(R u16 (R (R Z798 u12 12) u14 14) 16)⟩,⟨(R (R Z1622 u87 87) u93 93),(R (R (zp true [21,22,28] [] 0 0 (by decide)) u87 87) u93 93),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨bk49.1.2.2.2.1,(zp false [17,30] [40] 1 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,⟨Z3540,(R (zp false [6,51,63] [] 0 0 (by decide)) u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 57 2 (by decide)),(zp false [17,30,53] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨(R (R Z1094 u87 87) u93 93),(R (zp true [7,25,26] [] 0 0 (by decide)) u90 90),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨bk109.1.1.2.2.2.2,(R (zp true [22,31,62] [] 0 0 (by decide)) u87 87),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R Z2781 u126 126),(R (zp false [3,5,39] [] 0 0 (by decide)) u70 70),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R Z268 u14 14),(R (zp true [14,61] [16] 1 0 (by decide)) u126 126),(zp false [20,29,51] [] 0 0 (by decide)),(R Z268 u14 14)⟩,⟨Z1311,(R (zp true [14,21,25] [] 0 0 (by decide)) u90 90),Z1311,Z1311⟩,⟨Z2078,(zp true [26,31,35] [] 0 0 (by decide)),Z2078,Z2078⟩,⟨bk43.2.2.2.2.2.1,(zp false [3,39,57] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [25,38] [32] 0 1 (by decide)) u90 90),(zp false [27,53,57] [] 0 0 (by decide)),bk43.1.1.1.2.2.1⟩,⟨Z1477,(zp true [14,41,62] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk109.2.1.1.2.2.2,(R (zp true [35,55,61] [] 0 0 (by decide)) u126 126),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3321,(R (zp false [5,30,39] [] 0 0 (by decide)) u70 70),Z3321,Z3321⟩⟩,⟨⟨Z907,(zp true [37,41] [32] 0 1 (by decide)),Z907,Z907⟩,⟨(R u88 Z1669 88),(zp true [21,26,38] [] 0 0 (by decide)),(R u88 Z1669 88),(R u88 Z1669 88)⟩,⟨Z2575,(zp false [20,24] [40] 1 0 (by decide)),Z2575,Z2575⟩,⟨Z3601,(zp false [9,24,53] [] 0 0 (by decide)),Z3601,Z3601⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 62 3 (by decide)),(zp false [18,20,29] [] 0 0 (by decide)),bk1.2.1.2.1.1⟩,⟨Z1128,(zp true [7,26,55] [] 0 0 (by decide)),Z1128,Z1128⟩,⟨Z1986,(R (zp true [25,26,35] [] 0 0 (by decide)) u90 90),Z1986,Z1986⟩,⟨Z2834,(zp false [3,17,24] [] 0 0 (by decide)),Z2834,Z2834⟩⟩,⟨⟨Z330,(zp true [19,62] [32] 0 1 (by decide)),(R (zp false [20,51,63] [] 0 0 (by decide)) u64 64),Z330⟩,⟨Z1327,(R (R (zp true [14,22,61] [] 0 0 (by decide)) u87 87) u126 126),Z1327,Z1327⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp true [26,41,62] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R u124 Z3089 124),(R (R (zp false [5,9,63] [] 0 0 (by decide)) u64 64) u70 70),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u108 108),(zp true [26,38] [32] 0 1 (by decide)),(zp false [29,39,53] [] 0 0 (by decide)),(R (R (R u76 Z614 76) u80 80) u108 108)⟩,⟨Z1537,(R (R (zp true [19,22,25] [] 0 0 (by decide)) u87 87) u90 90),Z1537,Z1537⟩,⟨bk109.2.1.2.2.1,(zp false [3,20] [40] 1 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3380,(zp false [6,17,24] [] 0 0 (by decide)),Z3380,Z3380⟩⟩,⟨⟨(R Z984 u87 87),(R (zp true [55,61] [32] 0 1 (by decide)) u126 126),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1773,(zp true [21,31,41] [] 0 0 (by decide)),Z1773,Z1773⟩,⟨(R Z2649 u60 60),(zp false [24,29] [46] 0 1 (by decide)),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3665,(R (zp false [9,53,63] [] 0 0 (by decide)) u64 64),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (zp true [7,28] [32] 0 1 (by decide)) u93 93),(zp false [18,29,53] [] 0 0 (by decide)),(R Z162 u12 12)⟩,⟨(R Z1169 u24 24),(zp true [7,31,62] [] 0 0 (by decide)),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z2022 u47 47),(R (zp true [25,31,38] [] 0 0 (by decide)) u90 90),(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨Z2869,(zp false [3,20,27] [] 0 0 (by decide)),Z2869,Z2869⟩⟩,⟨⟨(R u16 Z358 16),(zp true [21,55] [32] 0 1 (by decide)),(zp false [24,30,51] [] 0 0 (by decide)),(R u16 Z358 16)⟩,⟨Z1392,(zp true [14,26,55] [] 0 0 (by decide)),Z1392,Z1392⟩,⟨bk43.2.1.1.1.1,(R (R (zp true [28,37,61] [] 0 0 (by decide)) u93 93) u126 126),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z3176,(R (zp false [5,18,51] [] 0 0 (by decide)) u70 70),Z3176,Z3176⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),(R (zp true [28,41] [32] 0 1 (by decide)) u93 93),(zp false [30,51,57] [] 0 0 (by decide)),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨Z1584,(R (zp true [19,26,28] [] 0 0 (by decide)) u93 93),Z1584,Z1584⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [5,53] [46] 0 1 (by decide)) u70 70),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3493,(zp false [6,24,57] [] 0 0 (by decide)),Z3493,Z3493⟩⟩,⟨⟨Z1017,(zp true [7,14,62] [] 0 0 (by decide)),Z1017,Z1017⟩,⟨bk107.1.2.1.1.1,(zp true [21,38,62] [] 0 0 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨(R u124 Z2672 124),(zp false [27,53] [40] 1 0 (by decide)),(R u124 Z2672 124),(R u124 Z2672 124)⟩,⟨Z3735,(zp false [17,20,30] [] 0 0 (by decide)),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 53 1 (by decide)),(zp false [17,27,53] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨Z1045,(zp true [7,21,41] [] 0 0 (by decide)),Z1045,Z1045⟩,⟨(R Z1884 u108 108),(R (zp true [22,26,62] [] 0 0 (by decide)) u87 87),(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨Z2748,(zp false [53,57] [46] 0 1 (by decide)),Z2748,Z2748⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(R (zp true [14,28] [16] 1 0 (by decide)) u93 93),(zp false [20,24,57] [] 0 0 (by decide)),bk1.2.2.1.2.1.2⟩,⟨Z1258,(zp true [14,19,21] [] 0 0 (by decide)),Z1258,Z1258⟩,⟨(R u48 Z2058 48),(R (zp true [25,41,55] [] 0 0 (by decide)) u90 90),(R u48 Z2058 48),(R u48 Z2058 48)⟩,⟨bk113.2.2.2.2.2.2,(zp false [3,29,57] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z469,(R (zp true [25,26] [16] 1 0 (by decide)) u90 90),(zp false [27,30,51] [] 0 0 (by decide)),Z469⟩,⟨(R u76 Z1445 76),(zp true [14,35,41] [] 0 0 (by decide)),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨bk45.2.1.1.1.1,(zp true [31,38,62] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3260,(R (zp false [5,27,51] [] 0 0 (by decide)) u70 70),Z3260,Z3260⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [31,62] [16] 1 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1626,(R (zp true [21,25,26] [] 0 0 (by decide)) u90 90),Z1626,Z1626⟩,⟨bk49.1.2.2.2.2.1,(zp false [17,51] [46] 0 1 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3569,(zp false [9,17,27] [] 0 0 (by decide)),Z3569,Z3569⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(m.conC 1 (by decide)),(zp false [17,39,51] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨Z1102,(R (zp true [7,25,37] [] 0 0 (by decide)) u90 90),Z1102,Z1102⟩,⟨Z1943,(R (zp true [22,37,55] [] 0 0 (by decide)) u87 87),Z1943,Z1943⟩,⟨(R Z2785 u126 126),(R (R (zp false [3,5,63] [] 0 0 (by decide)) u64 64) u70 70),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z272 u14 14),(zp true [19,21] [16] 1 0 (by decide)),(R (zp false [20,29,63] [] 0 0 (by decide)) u64 64),(R Z272 u14 14)⟩,⟨Z1315,(zp true [14,21,35] [] 0 0 (by decide)),Z1315,Z1315⟩,⟨Z2085,(R (zp true [26,31,61] [] 0 0 (by decide)) u126 126),Z2085,Z2085⟩,⟨(R u124 bk107.2.2.2.1.2.1 124),(R (zp false [3,53,63] [] 0 0 (by decide)) u64 64),(R u124 bk107.2.2.2.1.2.1 124),(R u124 bk107.2.2.2.1.2.1 124)⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R (zp true [25,55] [32] 0 1 (by decide)) u90 90),(zp false [29,30,39] [] 0 0 (by decide)),(R u107 (R u76 Z547 76) 107)⟩,⟨Z1489,(R (zp true [19,21,22] [] 0 0 (by decide)) u87 87),Z1489,Z1489⟩,⟨bk109.1.2.1.2.2.1,(zp true [37,41,55] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3328,(R (R (zp false [5,33,63] [] 0 0 (by decide)) u64 64) u70 70),Z3328,Z3328⟩⟩,⟨⟨Z932,(zp true [38,41] [16] 1 0 (by decide)),Z932,Z932⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [21,26,62] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.2.1.2.1.2.2,(zp false [20,30] [40] 1 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,⟨Z3615,(zp false [9,27,30] [] 0 0 (by decide)),Z3615,Z3615⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zp true [7,14] [32] 0 1 (by decide)),(zp false [18,24,30] [] 0 0 (by decide)),bk65.2.1.2.1.2.1⟩,⟨Z1139,(R (zp true [7,28,35] [] 0 0 (by decide)) u93 93),Z1139,Z1139⟩,⟨(R Z1993 u70 70),(R (zp true [25,26,55] [] 0 0 (by decide)) u90 90),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R Z2838 u87 87),(zp false [3,17,39] [] 0 0 (by decide)),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z341,(zp true [21,26] [32] 0 1 (by decide)),(zp false [24,27,30] [] 0 0 (by decide)),Z341⟩,⟨Z1362,(R (zp true [14,25,31] [] 0 0 (by decide)) u90 90),Z1362,Z1362⟩,⟨Z2175,(R (zp true [28,31,35] [] 0 0 (by decide)) u93 93),Z2175,Z2175⟩,⟨(R u124 (R Z3099 u108 108) 124),(R (zp false [5,17,27] [] 0 0 (by decide)) u70 70),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z618,(R (zp true [26,61] [16] 1 0 (by decide)) u126 126),(zp false [29,51,53] [] 0 0 (by decide)),Z618⟩,⟨Z1572,(R (zp true [19,22,38] [] 0 0 (by decide)) u87 87),Z1572,Z1572⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [3,63] [46] 0 1 (by decide)) u64 64),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3386,(zp false [6,17,53] [] 0 0 (by decide)),Z3386,Z3386⟩⟩,⟨⟨Z989,(zp true [7,14,21] [] 0 0 (by decide)),Z989,Z989⟩,⟨Z1779,(zp true [21,35,38] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨(R Z2653 u60 60),(zp false [24,53] [46] 0 1 (by decide)),(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3686,(zp false [17,18,29] [] 0 0 (by decide)),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(zp true [7,41] [16] 1 0 (by decide)),(zp false [18,30,51] [] 0 0 (by decide)),(R Z166 u12 12)⟩,⟨(R u88 Z1240 88),(zp true [7,35,55] [] 0 0 (by decide)),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z2035,(R (zp true [25,31,62] [] 0 0 (by decide)) u90 90),Z2035,Z2035⟩,⟨(R u88 Z2875 88),(R (zp false [3,20,63] [] 0 0 (by decide)) u64 64),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z366,(zp true [21,62] [32] 0 1 (by decide)),(R (zp false [24,30,63] [] 0 0 (by decide)) u64 64),Z366⟩,⟨Z1397,(R (zp true [14,28,35] [] 0 0 (by decide)) u93 93),Z1397,Z1397⟩,⟨bk43.1.2.1.2.2.1,(R (zp true [28,55,62] [] 0 0 (by decide)) u93 93),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨(R Z3182 u64 64),(R (zp false [5,20,29] [] 0 0 (by decide)) u70 70),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u16 Z732 16),(R (R (zp true [28,61] [32] 0 1 (by decide)) u93 93) u126 126),(R (zp false [30,57,63] [] 0 0 (by decide)) u64 64),(R u16 Z732 16)⟩,⟨Z1588,(R (R (zp true [19,28,61] [] 0 0 (by decide)) u93 93) u126 126),Z1588,Z1588⟩,⟨bk113.1.1.2.1.1,(zp false [6,39] [46] 0 1 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3500,(zp false [6,29,51] [] 0 0 (by decide)),Z3500,Z3500⟩⟩,⟨⟨(R u88 Z1021 88),(zp true [7,19,26] [] 0 0 (by decide)),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1850,(R (zp true [21,55,61] [] 0 0 (by decide)) u126 126),Z1850,Z1850⟩,⟨Z2681,(zp false [29,39] [46] 0 1 (by decide)),Z2681,Z2681⟩,⟨Z3759,(zp false [17,20,54] [] 0 0 (by decide)),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 47 5 (by decide)),(zp false [17,24,30] [] 0 0 (by decide)),bk1.1.1.1.2.2.1⟩,⟨(R u88 Z1027 88),(zp true [7,19,55] [] 0 0 (by decide)),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1863,(R (R (zp true [22,25,31] [] 0 0 (by decide)) u87 87) u90 90),Z1863,Z1863⟩,⟨bk113.2.2.1.2.1,(R (zp false [29,63] [46] 0 1 (by decide)) u64 64),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨(R u76 Z176 76),(zp true [7,62] [16] 1 0 (by decide)),(zp false [18,33,39] [] 0 0 (by decide)),(R u76 Z176 76)⟩,⟨(R u88 Z1245 88),(R (zp true [7,37,61] [] 0 0 (by decide)) u126 126),(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z2046,(R (R (zp true [25,35,61] [] 0 0 (by decide)) u90 90) u126 126),Z2046,Z2046⟩,⟨(R u88 Z2882 88),(zp false [3,24,57] [] 0 0 (by decide)),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R u88 Z389 88),(R (R (zp true [22,28] [32] 0 0 (by decide)) u87 87) u93 93),(zp false [24,51,57] [] 0 0 (by decide)),(R u88 Z389 88)⟩,⟨Z1409,(R (R (zp true [14,28,61] [] 0 0 (by decide)) u93 93) u126 126),Z1409,Z1409⟩,⟨bk107.1.2.2.1.1,(zp true [31,35,55] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R (R Z3234 u47 47) u64 64),(R (zp false [5,20,54] [] 0 0 (by decide)) u70 70),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R Z773 u80 80),(zp true [31,37] [16] 1 0 (by decide)),(zp false [39,51,57] [] 0 0 (by decide)),(R Z773 u80 80)⟩,⟨Z1604,(zp true [19,35,38] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨bk113.1.2.1.1.2.1,(zp false [17,20] [40] 1 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3519,(R (zp false [6,30,63] [] 0 0 (by decide)) u64 64),Z3519,Z3519⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 54 5 (by decide)),(zp false [17,29,39] [] 0 0 (by decide)),bk65.1.1.2.2.2.2⟩,⟨Z1067,(R (zp true [7,22,26] [] 0 0 (by decide)) u87 87),Z1067,Z1067⟩,⟨Z1890,(R (R (R (zp true [22,28,61] [] 0 0 (by decide)) u87 87) u93 93) u126 126),Z1890,Z1890⟩,⟨Z2757,(R (zp false [3,5,17] [] 0 0 (by decide)) u70 70),Z2757,Z2757⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zp true [14,35] [32] 0 1 (by decide)),(zp false [20,27,51] [] 0 0 (by decide)),bk65.2.2.1.2.2.2⟩,⟨(R (R Z1302 u90 90) u93 93),(zp true [14,19,31] [] 0 0 (by decide)),(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨Z2065,(R (R (zp true [25,61,62] [] 0 0 (by decide)) u90 90) u126 126),Z2065,Z2065⟩,⟨Z2963,(zp false [3,30,57] [] 0 0 (by decide)),Z2963,Z2963⟩⟩,⟨⟨(R u78 Z492 78),(R (zp true [25,31] [16] 1 0 (by decide)) u90 90),(zp false [27,33,39] [] 0 0 (by decide)),(R u78 Z492 78)⟩,⟨(R u76 Z1456 76),(zp true [14,37,55] [] 0 0 (by decide)),(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R (R u45 Z2312 45) u47 47),(R (zp true [31,61,62] [] 0 0 (by decide)) u126 126),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨(R u124 Z3297 124),(R (zp false [5,29,33] [] 0 0 (by decide)) u70 70),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z883,(zp true [35,41] [32] 0 1 (by decide)),Z883,Z883⟩,⟨(R u88 Z1653 88),(R (zp true [21,25,41] [] 0 0 (by decide)) u90 90),(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [17,63] [40] 1 0 (by decide)) u64 64),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3579,(R (zp false [9,17,63] [] 0 0 (by decide)) u64 64),Z3579,Z3579⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 61 3 (by decide)),(zp false [17,51,54] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨Z1113,(R (zp true [7,25,62] [] 0 0 (by decide)) u90 90),Z1113,Z1113⟩,⟨Z1962,(R (R (zp true [22,41,61] [] 0 0 (by decide)) u87 87) u126 126),Z1962,Z1962⟩,⟨Z2797,(zp false [3,6,30] [] 0 0 (by decide)),Z2797,Z2797⟩⟩,⟨⟨Z310,(zp true [19,26] [16] 1 0 (by decide)),(zp false [20,33,39] [] 0 0 (by decide)),Z310⟩,⟨Z1320,(R (zp true [14,21,61] [] 0 0 (by decide)) u126 126),Z1320,Z1320⟩,⟨(R Z2096 u112 112),(R (zp true [26,35,61] [] 0 0 (by decide)) u126 126),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [5,6,27] [] 0 0 (by decide)) u70 70),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [26,28] [16] 1 0 (by decide)) u93 93),(R (zp false [29,30,63] [] 0 0 (by decide)) u64 64),bk107.1.1.1.2.2.1⟩,⟨Z1523,(zp true [19,21,35] [] 0 0 (by decide)),Z1523,Z1523⟩,⟨Z2329,(zp true [38,41,55] [] 0 0 (by decide)),Z2329,Z2329⟩,⟨Z3355,(R (zp false [5,51,53] [] 0 0 (by decide)) u70 70),Z3355,Z3355⟩⟩,⟨⟨Z957,(zp true [41,55] [16] 1 0 (by decide)),Z957,Z957⟩,⟨Z1754,(R (zp true [21,28,41] [] 0 0 (by decide)) u93 93),Z1754,Z1754⟩,⟨bk113.2.1.1.2.1,(zp false [20,53] [40] 1 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,⟨Z3632,(zp false [9,29,53] [] 0 0 (by decide)),Z3632,Z3632⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R (zp true [7,22] [16] 1 0 (by decide)) u87 87),(zp false [18,27,30] [] 0 0 (by decide)),bk65.2.1.1.1.2.2⟩,⟨Z1162,(R (zp true [7,28,62] [] 0 0 (by decide)) u93 93),Z1162,Z1162⟩,⟨Z2002,(R (R (zp true [25,28,38] [] 0 0 (by decide)) u90 90) u93 93),Z2002,Z2002⟩,⟨Z2846,(zp false [3,18,24] [] 0 0 (by decide)),Z2846,Z2846⟩⟩,⟨⟨(R Z350 u87 87),(zp true [21,35] [16] 1 0 (by decide)),(zp false [24,29,30] [] 0 0 (by decide)),(R Z350 u87 87)⟩,⟨Z1383,(R (zp true [14,25,55] [] 0 0 (by decide)) u90 90),Z1383,Z1383⟩,⟨Z2199,(R (R (zp true [28,31,61] [] 0 0 (by decide)) u93 93) u126 126),Z2199,Z2199⟩,⟨Z3105,(R (zp false [5,17,51] [] 0 0 (by decide)) u70 70),Z3105,Z3105⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [28,31] [32] 0 1 (by decide)) u93 93),(R (zp false [29,53,63] [] 0 0 (by decide)) u64 64),bk109.1.1.1.2.1⟩,⟨Z1577,(R (R (zp true [19,25,28] [] 0 0 (by decide)) u90 90) u93 93),Z1577,Z1577⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [5,29] [40] 1 0 (by decide)) u70 70),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3462,(zp false [6,18,39] [] 0 0 (by decide)),Z3462,Z3462⟩⟩,⟨⟨Z998,(zp true [7,14,31] [] 0 0 (by decide)),Z998,Z998⟩,⟨bk43.1.1.2.1.2.2,(zp true [21,37,38] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R u124 Z2663 124),(zp false [27,29] [40] 1 0 (by decide)),(R u124 Z2663 124),(R u124 Z2663 124)⟩,⟨Z3710,(zp false [17,18,53] [] 0 0 (by decide)),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 48 4 (by decide)),(zp false [17,24,53] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨Z1031,(R (zp true [7,21,25] [] 0 0 (by decide)) u90 90),Z1031,Z1031⟩,⟨Z1869,(R (R (R (zp true [22,25,61] [] 0 0 (by decide)) u87 87) u90 90) u126 126),Z1869,Z1869⟩,⟨bk113.2.2.2.1.1,(zp false [33,39] [40] 1 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R u76 Z182 76),(zp true [14,21] [16] 1 0 (by decide)),(R (zp false [18,51,63] [] 0 0 (by decide)) u64 64),(R u76 Z182 76)⟩,⟨(R u88 (R Z1249 u87 87) 88),(R (zp true [7,38,61] [] 0 0 (by decide)) u126 126),(R u88 (R Z1249 u87 87) 88),(R u88 (R Z1249 u87 87) 88)⟩,⟨(R u48 Z2051 48),(R (zp true [25,37,55] [] 0 0 (by decide)) u90 90),(R u48 Z2051 48),(R u48 Z2051 48)⟩,⟨Z2887,(R (zp false [3,27,63] [] 0 0 (by decide)) u64 64),Z2887,Z2887⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [22,38] [16] 1 0 (by decide)) u87 87),(R (zp false [24,57,63] [] 0 0 (by decide)) u64 64),bk1.2.2.2.2.1.2⟩,⟨Z1413,(zp true [14,31,38] [] 0 0 (by decide)),Z1413,Z1413⟩,⟨bk107.1.2.1.2.2.2,(zp true [31,37,41] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3239,(R (zp false [5,24,30] [] 0 0 (by decide)) u70 70),Z3239,Z3239⟩⟩,⟨⟨(R u48 (R u16 Z786 16) 48),(zp true [31,41] [16] 1 0 (by decide)),(R (zp false [39,54,63] [] 0 0 (by decide)) u64 64),(R u48 (R u16 Z786 16) 48)⟩,⟨(R (R Z1619 u87 87) u93 93),(zp true [19,38,55] [] 0 0 (by decide)),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨bk49.1.2.2.1.1,(zp false [17,27] [40] 1 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3528,(R (zp false [6,39,63] [] 0 0 (by decide)) u64 64),Z3528,Z3528⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(m.conC 9 (by decide)),(zp false [17,29,57] [] 0 0 (by decide)),bk1.1.2.1.2.1.2⟩,⟨(R (R Z1090 u87 87) u93 93),(R (zp true [7,22,55] [] 0 0 (by decide)) u87 87),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨bk109.1.1.2.1.1,(R (zp true [22,31,41] [] 0 0 (by decide)) u87 87),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2772,(R (zp false [3,5,29] [] 0 0 (by decide)) u70 70),Z2772,Z2772⟩⟩,⟨⟨(R Z244 u70 70),(zp true [14,41] [32] 0 1 (by decide)),(zp false [20,29,30] [] 0 0 (by decide)),(R Z244 u70 70)⟩,⟨Z1308,(R (zp true [14,19,61] [] 0 0 (by decide)) u126 126),Z1308,Z1308⟩,⟨(R u48 Z2069 48),(R (zp true [26,28,55] [] 0 0 (by decide)) u93 93),(R u48 Z2069 48),(R u48 Z2069 48)⟩,⟨(R u124 Z2986 124),(zp false [3,39,51] [] 0 0 (by decide)),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u78 Z503 78),(R (zp true [25,37] [16] 1 0 (by decide)) u90 90),(R (zp false [27,39,63] [] 0 0 (by decide)) u64 64),(R u78 Z503 78)⟩,⟨Z1467,(R (zp true [14,38,61] [] 0 0 (by decide)) u126 126),Z1467,Z1467⟩,⟨bk109.2.1.1.1.1,(zp true [35,38,41] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3318,(R (zp false [5,29,54] [] 0 0 (by decide)) u70 70),Z3318,Z3318⟩⟩,⟨⟨Z904,(zp true [35,62] [16] 1 0 (by decide)),Z904,Z904⟩,⟨(R u88 Z1662 88),(R (zp true [21,26,28] [] 0 0 (by decide)) u93 93),(R u88 Z1662 88),(R u88 Z1662 88)⟩,⟨bk113.2.1.1.1.1,(zp false [18,30] [46] 0 1 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3589,(zp false [9,24,27] [] 0 0 (by decide)),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),(m.conC 6 (by decide)),(R (zp false [17,53,63] [] 0 0 (by decide)) u64 64),(R Z87 u70 70)⟩,⟨(R u88 Z1122 88),(zp true [7,26,37] [] 0 0 (by decide)),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1980,(R (R (zp true [22,61,62] [] 0 0 (by decide)) u87 87) u126 126),Z1980,Z1980⟩,⟨Z2818,(zp false [3,6,54] [] 0 0 (by decide)),Z2818,Z2818⟩⟩,⟨⟨Z322,(R (zp true [19,61] [16] 1 0 (by decide)) u126 126),(zp false [20,39,54] [] 0 0 (by decide)),Z322⟩,⟨Z1324,(R (R (zp true [14,22,28] [] 0 0 (by decide)) u87 87) u93 93),Z1324,Z1324⟩,⟨(R Z2101 u112 112),(zp true [26,38,55] [] 0 0 (by decide)),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨(R u124 Z3083 124),(R (zp false [5,6,53] [] 0 0 (by decide)) u70 70),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u76 Z599 76),(zp true [26,35] [16] 1 0 (by decide)),(zp false [29,33,54] [] 0 0 (by decide)),(R u76 Z599 76)⟩,⟨Z1530,(zp true [19,21,55] [] 0 0 (by decide)),Z1530,Z1530⟩,⟨bk45.2.1.2.2.1,(R (zp true [55,61,62] [] 0 0 (by decide)) u126 126),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3373,(R (R (zp false [5,54,63] [] 0 0 (by decide)) u64 64) u70 70),Z3373,Z3373⟩⟩,⟨⟨Z971,(zp true [41,62] [16] 1 0 (by decide)),Z971,Z971⟩,⟨Z1769,(zp true [21,31,35] [] 0 0 (by decide)),Z1769,Z1769⟩,⟨Z2628,(R (zp false [20,63] [40] 1 0 (by decide)) u64 64),Z2628,Z2628⟩,⟨Z3641,(R (zp false [9,39,63] [] 0 0 (by decide)) u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z151,(zp true [7,26] [16] 1 0 (by decide)),(zp false [18,29,33] [] 0 0 (by decide)),Z151⟩,⟨Z1166,(zp true [7,31,41] [] 0 0 (by decide)),Z1166,Z1166⟩,⟨(R Z2018 u47 47),(R (R (zp true [25,28,62] [] 0 0 (by decide)) u90 90) u93 93),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R (R Z2865 u24 24) u64 64),(zp false [3,18,53] [] 0 0 (by decide)),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z354,(zp true [21,41] [16] 1 0 (by decide)),(R (zp false [24,29,63] [] 0 0 (by decide)) u64 64),Z354⟩,⟨Z1389,(zp true [14,26,31] [] 0 0 (by decide)),Z1389,Z1389⟩,⟨(R Z2204 u108 108),(R (R (zp true [28,35,61] [] 0 0 (by decide)) u93 93) u126 126),(R Z2204 u108 108),(R Z2204 u108 108)⟩,⟨bk109.2.2.2.2.2.2,(R (R (zp false [5,17,63] [] 0 0 (by decide)) u64 64) u70 70),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),(R (zp true [28,37] [32] 0 1 (by decide)) u93 93),(zp false [30,33,51] [] 0 0 (by decide)),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨Z1581,(R (zp true [19,25,55] [] 0 0 (by decide)) u90 90),Z1581,Z1581⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [5,33] [40] 1 0 (by decide)) u70 70),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3488,(zp false [6,20,39] [] 0 0 (by decide)),Z3488,Z3488⟩⟩,⟨⟨Z1005,(zp true [7,14,41] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨bk107.1.1.2.2.1.1,(zp true [21,38,41] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨(R u124 Z2669 124),(zp false [27,39] [40] 1 0 (by decide)),(R u124 Z2669 124),(R u124 Z2669 124)⟩,⟨Z3719,(zp false [17,20,24] [] 0 0 (by decide)),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 51 4 (by decide)),(zp false [17,27,29] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨Z1035,(zp true [7,21,35] [] 0 0 (by decide)),Z1035,Z1035⟩,⟨Z1876,(R (zp true [22,26,41] [] 0 0 (by decide)) u87 87),Z1876,Z1876⟩,⟨bk113.2.1.2.2.2.1,(zp false [39,54] [46] 0 1 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R u76 Z187 76),(R (zp true [14,25] [32] 0 1 (by decide)) u90 90),(zp false [20,24,27] [] 0 0 (by decide)),(R u76 Z187 76)⟩,⟨Z1254,(R (zp true [7,55,61] [] 0 0 (by decide)) u126 126),Z1254,Z1254⟩,⟨Z2055,(R (zp true [25,38,55] [] 0 0 (by decide)) u90 90),Z2055,Z2055⟩,⟨bk113.2.2.2.2.1.1,(zp false [3,29,51] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (R (zp true [22,61] [16] 1 0 (by decide)) u87 87) u126 126),(zp false [27,29,53] [] 0 0 (by decide)),bk65.2.2.2.2.1.1⟩,⟨Z1424,(zp true [14,31,62] [] 0 0 (by decide)),Z1424,Z1424⟩,⟨(R u48 bk43.2.1.2.1.2.2 48),(zp true [31,38,41] [] 0 0 (by decide)),(R u48 bk43.2.1.2.1.2.2 48),(R u48 bk43.2.1.2.1.2.2 48)⟩,⟨Z3252,(R (zp false [5,27,29] [] 0 0 (by decide)) u70 70),Z3252,Z3252⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [31,55] [32] 0 1 (by decide)),(R (zp false [53,54,63] [] 0 0 (by decide)) u64 64),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R Z1623 u87 87),(R (zp true [21,22,38] [] 0 0 (by decide)) u87 87),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨bk49.1.2.2.1.2.2,(zp false [17,30] [46] 0 1 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3553,(zp false [6,53,54] [] 0 0 (by decide)),Z3553,Z3553⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(m.conC 2 (by decide)),(zp false [17,30,57] [] 0 0 (by decide)),bk1.1.2.2.1.2.1⟩,⟨Z1095,(R (R (zp true [7,25,28] [] 0 0 (by decide)) u90 90) u93 93),Z1095,Z1095⟩,⟨bk109.1.1.2.2.2.1,(R (zp true [22,35,38] [] 0 0 (by decide)) u87 87),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R Z2782 u126 126),(R (zp false [3,5,51] [] 0 0 (by decide)) u70 70),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R Z269 u14 14),(R (zp true [14,61] [32] 0 1 (by decide)) u126 126),(zp false [20,29,53] [] 0 0 (by decide)),(R Z269 u14 14)⟩,⟨Z1312,(zp true [14,21,26] [] 0 0 (by decide)),Z1312,Z1312⟩,⟨Z2079,(zp true [26,31,37] [] 0 0 (by decide)),Z2079,Z2079⟩,⟨(R u124 bk107.2.2.2.2.1.1 124),(R (zp false [3,39,63] [] 0 0 (by decide)) u64 64),(R u124 bk107.2.2.2.2.1.1 124),(R u124 bk107.2.2.2.2.1.1 124)⟩⟩,⟨⟨bk43.1.1.1.2.2.2,(R (zp true [25,41] [16] 1 0 (by decide)) u90 90),(R (zp false [27,53,63] [] 0 0 (by decide)) u64 64),bk43.1.1.1.2.2.2⟩,⟨Z1483,(R (zp true [14,55,61] [] 0 0 (by decide)) u126 126),Z1483,Z1483⟩,⟨bk109.2.1.1.1.2,(R (zp true [35,61,62] [] 0 0 (by decide)) u126 126),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3322,(R (zp false [5,30,53] [] 0 0 (by decide)) u70 70),Z3322,Z3322⟩⟩,⟨⟨Z908,(zp true [37,55] [32] 0 1 (by decide)),Z908,Z908⟩,⟨(R Z1674 u80 80),(zp true [21,26,41] [] 0 0 (by decide)),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨bk49.2.1.2.1.2.1,(zp false [20,27] [40] 1 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3603,(zp false [9,24,57] [] 0 0 (by decide)),Z3603,Z3603⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 62 4 (by decide)),(R (zp false [18,20,63] [] 0 0 (by decide)) u64 64),bk1.2.1.1.2.1.2⟩,⟨(R u88 Z1132 88),(R (zp true [7,26,61] [] 0 0 (by decide)) u126 126),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1990,(R (zp true [25,26,37] [] 0 0 (by decide)) u90 90),Z1990,Z1990⟩,⟨(R Z2835 u87 87),(zp false [3,17,29] [] 0 0 (by decide)),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z331,(R (zp true [21,25] [16] 1 0 (by decide)) u90 90),(R (zp false [20,53,63] [] 0 0 (by decide)) u64 64),Z331⟩,⟨Z1330,(R (zp true [14,22,62] [] 0 0 (by decide)) u87 87),Z1330,Z1330⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp true [26,55,61] [] 0 0 (by decide)) u126 126),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R u124 Z3091 124),(R (zp false [5,17,18] [] 0 0 (by decide)) u70 70),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(zp true [26,41] [16] 1 0 (by decide)),(zp false [29,39,54] [] 0 0 (by decide)),(R (R u76 Z615 76) u108 108)⟩,⟨(R Z1545 u14 14),(R (zp true [19,22,26] [] 0 0 (by decide)) u87 87),(R Z1545 u14 14),(R Z1545 u14 14)⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp false [3,39] [40] 1 0 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3382,(zp false [6,17,29] [] 0 0 (by decide)),Z3382,Z3382⟩⟩,⟨⟨(R Z985 u87 87),(R (zp true [61,62] [16] 1 0 (by decide)) u126 126),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1774,(zp true [21,31,55] [] 0 0 (by decide)),Z1774,Z1774⟩,⟨(R Z2650 u60 60),(zp false [24,30] [40] 1 0 (by decide)),(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3672,(R (zp false [9,57,63] [] 0 0 (by decide)) u64 64),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(zp true [7,31] [16] 1 0 (by decide)),(zp false [18,29,54] [] 0 0 (by decide)),(R Z163 u12 12)⟩,⟨(R Z1173 u24 24),(zp true [7,35,37] [] 0 0 (by decide)),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2028,(R (zp true [25,31,41] [] 0 0 (by decide)) u90 90),Z2028,Z2028⟩,⟨(R u88 Z2870 88),(zp false [3,20,29] [] 0 0 (by decide)),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z360,(R (zp true [21,61] [16] 1 0 (by decide)) u126 126),(zp false [24,30,53] [] 0 0 (by decide)),Z360⟩,⟨Z1393,(R (zp true [14,26,61] [] 0 0 (by decide)) u126 126),Z1393,Z1393⟩,⟨bk43.1.2.2.2.1.1,(R (R (zp true [28,41,61] [] 0 0 (by decide)) u93 93) u126 126),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨(R Z3179 u64 64),(R (R (zp false [5,18,63] [] 0 0 (by decide)) u64 64) u70 70),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R (zp true [28,55] [16] 1 0 (by decide)) u93 93),(R (zp false [30,51,63] [] 0 0 (by decide)) u64 64),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1585,(zp true [19,26,31] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨bk113.1.1.2.1.2.2,(R (R (zp false [5,63] [40] 1 0 (by decide)) u64 64) u70 70),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3495,(zp false [6,27,30] [] 0 0 (by decide)),Z3495,Z3495⟩⟩,⟨⟨Z1018,(zp true [7,19,21] [] 0 0 (by decide)),Z1018,Z1018⟩,⟨Z1833,(zp true [21,41,55] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨Z2673,(zp false [27,54] [40] 1 0 (by decide)),Z2673,Z2673⟩,⟨Z3738,(zp false [17,20,39] [] 0 0 (by decide)),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 53 2 (by decide)),(zp false [17,27,57] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨Z1046,(zp true [7,21,55] [] 0 0 (by decide)),Z1046,Z1046⟩,⟨(R Z1885 u108 108),(R (R (zp true [22,28,31] [] 0 0 (by decide)) u87 87) u93 93),(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨Z2749,(R (zp false [53,63] [40] 1 0 (by decide)) u64 64),Z2749,Z2749⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(R (zp true [14,28] [32] 0 1 (by decide)) u93 93),(R (zp false [20,24,63] [] 0 0 (by decide)) u64 64),bk1.2.2.1.1.2.2⟩,⟨Z1275,(R (zp true [14,19,22] [] 0 0 (by decide)) u87 87),Z1275,Z1275⟩,⟨(R u48 Z2060 48),(R (R (zp true [25,41,61] [] 0 0 (by decide)) u90 90) u126 126),(R u48 Z2060 48),(R u48 Z2060 48)⟩,⟨Z2942,(R (zp false [3,29,63] [] 0 0 (by decide)) u64 64),Z2942,Z2942⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R (zp true [25,26] [32] 0 1 (by decide)) u90 90),(zp false [27,30,53] [] 0 0 (by decide)),(R (R Z480 u12 12) u14 14)⟩,⟨(R u124 Z1446 124),(zp true [14,35,55] [] 0 0 (by decide)),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨bk45.1.2.2.1.2.2,(zp true [31,41,55] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3261,(R (zp false [5,27,53] [] 0 0 (by decide)) u70 70),Z3261,Z3261⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [31,62] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R u16 Z1631 16),(R (zp true [21,25,31] [] 0 0 (by decide)) u90 90),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨bk49.1.2.1.1.2.2,(zp false [17,53] [40] 1 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3570,(zp false [9,17,29] [] 0 0 (by decide)),Z3570,Z3570⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 61 0 (by decide)),(zp false [17,39,53] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨Z1103,(R (zp true [7,25,38] [] 0 0 (by decide)) u90 90),Z1103,Z1103⟩,⟨Z1944,(R (zp true [22,38,41] [] 0 0 (by decide)) u87 87),Z1944,Z1944⟩,⟨(R Z2786 u126 126),(zp false [3,6,17] [] 0 0 (by decide)),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R Z273 u14 14),(zp true [19,21] [32] 0 1 (by decide)),(zp false [20,30,39] [] 0 0 (by decide)),(R Z273 u14 14)⟩,⟨Z1316,(zp true [14,21,37] [] 0 0 (by decide)),Z1316,Z1316⟩,⟨Z2087,(zp true [26,31,62] [] 0 0 (by decide)),Z2087,Z2087⟩,⟨bk107.2.2.2.1.1,(R (zp false [3,57,63] [] 0 0 (by decide)) u64 64),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R u107 (R u76 Z548 76) 107),(R (R (zp true [25,61] [16] 1 0 (by decide)) u90 90) u126 126),(zp false [29,30,51] [] 0 0 (by decide)),(R u107 (R u76 Z548 76) 107)⟩,⟨Z1490,(R (zp true [19,21,25] [] 0 0 (by decide)) u90 90),Z1490,Z1490⟩,⟨bk109.1.2.1.2.1,(R (zp true [37,41,61] [] 0 0 (by decide)) u126 126),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3337,(R (zp false [5,39,51] [] 0 0 (by decide)) u70 70),Z3337,Z3337⟩⟩,⟨⟨(R Z933 u90 90),(zp true [38,41] [32] 0 1 (by decide)),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [21,28,31] [] 0 0 (by decide)) u93 93),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.2.1.2.2.1,(zp false [20,33] [40] 1 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,⟨Z3617,(zp false [9,27,53] [] 0 0 (by decide)),Z3617,Z3617⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zp true [7,21] [16] 0 0 (by decide)),(zp false [18,24,51] [] 0 0 (by decide)),bk65.2.1.1.2.1.1⟩,⟨(R Z1146 u70 70),(R (zp true [7,28,38] [] 0 0 (by decide)) u93 93),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R Z1994 u70 70),(R (R (zp true [25,26,61] [] 0 0 (by decide)) u90 90) u126 126),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R Z2839 u87 87),(zp false [3,17,53] [] 0 0 (by decide)),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z344,(R (zp true [21,28] [16] 1 0 (by decide)) u93 93),(zp false [24,27,39] [] 0 0 (by decide)),Z344⟩,⟨Z1365,(R (zp true [14,25,35] [] 0 0 (by decide)) u90 90),Z1365,Z1365⟩,⟨Z2176,(R (zp true [28,31,37] [] 0 0 (by decide)) u93 93),Z2176,Z2176⟩,⟨(R u124 (R Z3101 u108 108) 124),(R (zp false [5,17,29] [] 0 0 (by decide)) u70 70),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [26,61] [32] 0 1 (by decide)) u126 126),(zp false [29,51,54] [] 0 0 (by decide)),bk45.1.1.1.2.2.1⟩,⟨Z1573,(R (zp true [19,22,55] [] 0 0 (by decide)) u87 87),Z1573,Z1573⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [5,17] [40] 1 0 (by decide)) u70 70),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3388,(zp false [6,17,54] [] 0 0 (by decide)),Z3388,Z3388⟩⟩,⟨⟨Z991,(R (zp true [7,14,22] [] 0 0 (by decide)) u87 87),Z991,Z991⟩,⟨Z1780,(zp true [21,35,41] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨(R Z2654 u60 60),(zp false [24,57] [40] 1 0 (by decide)),(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3690,(zp false [17,18,30] [] 0 0 (by decide)),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),(zp true [7,41] [32] 0 1 (by decide)),(zp false [18,30,53] [] 0 0 (by decide)),(R Z167 u12 12)⟩,⟨(R u88 Z1241 88),(R (zp true [7,35,61] [] 0 0 (by decide)) u126 126),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z2038,(R (zp true [25,35,37] [] 0 0 (by decide)) u90 90),Z2038,Z2038⟩,⟨(R u88 Z2876 88),(zp false [3,24,29] [] 0 0 (by decide)),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u16 Z368 16),(R (R (zp true [22,25] [16] 1 0 (by decide)) u87 87) u90 90),(zp false [24,33,57] [] 0 0 (by decide)),(R u16 Z368 16)⟩,⟨Z1403,(R (zp true [14,28,37] [] 0 0 (by decide)) u93 93),Z1403,Z1403⟩,⟨bk43.2.1.1.2.1.2,(R (R (zp true [28,61,62] [] 0 0 (by decide)) u93 93) u126 126),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z3183,(R (zp false [5,20,30] [] 0 0 (by decide)) u70 70),Z3183,Z3183⟩⟩,⟨⟨(R Z750 u47 47),(R (zp true [28,62] [16] 1 0 (by decide)) u93 93),(zp false [33,39,51] [] 0 0 (by decide)),(R Z750 u47 47)⟩,⟨Z1589,(R (zp true [19,28,62] [] 0 0 (by decide)) u93 93),Z1589,Z1589⟩,⟨bk113.1.2.1.1.1,(R (zp false [6,63] [40] 1 0 (by decide)) u64 64),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3501,(zp false [6,29,53] [] 0 0 (by decide)),Z3501,Z3501⟩⟩,⟨⟨(R u88 Z1022 88),(R (zp true [7,19,28] [] 0 0 (by decide)) u93 93),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1853,(zp true [21,55,62] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨bk49.2.2.1.1.2.2,(zp false [29,53] [40] 1 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,⟨Z3760,(zp false [17,20,57] [] 0 0 (by decide)),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 48 0 (by decide)),(zp false [17,24,33] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨(R u88 Z1028 88),(R (zp true [7,19,61] [] 0 0 (by decide)) u126 126),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1864,(R (R (zp true [22,25,35] [] 0 0 (by decide)) u87 87) u90 90),Z1864,Z1864⟩,⟨bk113.2.2.1.1.2.2,(zp false [30,53] [46] 0 1 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z177,(zp true [7,62] [32] 0 1 (by decide)),(zp false [18,39,51] [] 0 0 (by decide)),Z177⟩,⟨(R u88 Z1246 88),(zp true [7,37,62] [] 0 0 (by decide)),(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨Z2047,(R (zp true [25,35,62] [] 0 0 (by decide)) u90 90),Z2047,Z2047⟩,⟨(R u88 Z2884 88),(zp false [3,27,29] [] 0 0 (by decide)),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R u88 Z398 88),(R (R (zp true [22,28] [32] 0 1 (by decide)) u87 87) u93 93),(R (zp false [24,51,63] [] 0 0 (by decide)) u64 64),(R u88 Z398 88)⟩,⟨Z1410,(R (zp true [14,28,62] [] 0 0 (by decide)) u93 93),Z1410,Z1410⟩,⟨bk107.2.1.1.1.2.2,(R (zp true [31,35,61] [] 0 0 (by decide)) u126 126),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R (zp false [5,20,63] [] 0 0 (by decide)) u64 64) u70 70),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R Z774 u80 80),(zp true [31,37] [32] 0 1 (by decide)),(R (zp false [39,51,63] [] 0 0 (by decide)) u64 64),(R Z774 u80 80)⟩,⟨Z1605,(zp true [19,35,55] [] 0 0 (by decide)),Z1605,Z1605⟩,⟨(R u113 Z2521 113),(zp false [17,20] [46] 0 1 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3521,(zp false [6,33,39] [] 0 0 (by decide)),Z3521,Z3521⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 55 0 (by decide)),(zp false [17,29,51] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨Z1068,(R (R (zp true [7,22,28] [] 0 0 (by decide)) u87 87) u93 93),Z1068,Z1068⟩,⟨bk45.1.1.2.2.1,(R (R (zp true [22,28,62] [] 0 0 (by decide)) u87 87) u93 93),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2759,(R (zp false [3,5,18] [] 0 0 (by decide)) u70 70),Z2759,Z2759⟩⟩,⟨⟨bk65.2.2.2.1.1,(zp true [14,37] [32] 0 1 (by decide)),(zp false [20,27,53] [] 0 0 (by decide)),bk65.2.2.2.1.1⟩,⟨(R Z1304 u90 90),(zp true [14,19,37] [] 0 0 (by decide)),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u48 Z2066 48),(R (zp true [26,28,31] [] 0 0 (by decide)) u93 93),(R u48 Z2066 48),(R u48 Z2066 48)⟩,⟨Z2965,(R (zp false [3,30,63] [] 0 0 (by decide)) u64 64),Z2965,Z2965⟩⟩,⟨⟨(R u78 (R u76 Z496 76) 78),(R (zp true [25,31] [32] 0 1 (by decide)) u90 90),(zp false [27,33,53] [] 0 0 (by decide)),(R u78 (R u76 Z496 76) 78)⟩,⟨(R u124 Z1457 124),(R (zp true [14,37,61] [] 0 0 (by decide)) u126 126),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨bk109.1.2.2.2.2.2,(zp true [35,37,38] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3299,(R (zp false [5,29,39] [] 0 0 (by decide)) u70 70),Z3299,Z3299⟩⟩,⟨⟨Z894,(zp true [35,55] [16] 1 0 (by decide)),Z894,Z894⟩,⟨Z1655,(R (zp true [21,25,55] [] 0 0 (by decide)) u90 90),Z1655,Z1655⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [17,63] [46] 0 1 (by decide)) u64 64),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3581,(R (zp false [9,18,63] [] 0 0 (by decide)) u64 64),Z3581,Z3581⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 61 4 (by decide)),(zp false [17,51,57] [] 0 0 (by decide)),bk65.1.2.2.1.2.2⟩,⟨Z1114,(R (zp true [7,26,28] [] 0 0 (by decide)) u93 93),Z1114,Z1114⟩,⟨Z1964,(R (zp true [22,41,62] [] 0 0 (by decide)) u87 87),Z1964,Z1964⟩,⟨Z2807,(zp false [3,6,39] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨Z315,(zp true [19,31] [16] 1 0 (by decide)),(R (zp false [20,33,63] [] 0 0 (by decide)) u64 64),Z315⟩,⟨Z1321,(zp true [14,21,62] [] 0 0 (by decide)),Z1321,Z1321⟩,⟨(R Z2097 u112 112),(zp true [26,37,41] [] 0 0 (by decide)),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨(R u124 Z3079 124),(R (zp false [5,6,29] [] 0 0 (by decide)) u70 70),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [26,28] [32] 0 1 (by decide)) u93 93),(zp false [29,33,39] [] 0 0 (by decide)),bk107.1.1.1.2.2.2⟩,⟨Z1524,(zp true [19,21,37] [] 0 0 (by decide)),Z1524,Z1524⟩,⟨(R u48 bk45.2.2.1.1.2.1 48),(R (zp true [38,41,61] [] 0 0 (by decide)) u126 126),(R u48 bk45.2.2.1.1.2.1 48),(R u48 bk45.2.2.1.1.2.1 48)⟩,⟨Z3357,(R (zp false [5,51,57] [] 0 0 (by decide)) u70 70),Z3357,Z3357⟩⟩,⟨⟨Z958,(zp true [41,55] [32] 0 1 (by decide)),Z958,Z958⟩,⟨Z1755,(R (zp true [21,28,55] [] 0 0 (by decide)) u93 93),Z1755,Z1755⟩,⟨bk113.2.1.1.1.2.2,(zp false [20,53] [46] 0 1 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,⟨Z3633,(zp false [9,29,57] [] 0 0 (by decide)),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z139,(R (zp true [7,22] [32] 0 1 (by decide)) u87 87),(zp false [18,27,53] [] 0 0 (by decide)),Z139⟩,⟨Z1163,(zp true [7,31,35] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨Z2003,(R (R (zp true [25,28,41] [] 0 0 (by decide)) u90 90) u93 93),Z2003,Z2003⟩,⟨Z2852,(zp false [3,18,29] [] 0 0 (by decide)),Z2852,Z2852⟩⟩,⟨⟨(R Z351 u87 87),(zp true [21,35] [32] 0 1 (by decide)),(zp false [24,29,51] [] 0 0 (by decide)),(R Z351 u87 87)⟩,⟨Z1385,(R (R (zp true [14,25,61] [] 0 0 (by decide)) u90 90) u126 126),Z1385,Z1385⟩,⟨Z2201,(R (zp true [28,31,62] [] 0 0 (by decide)) u93 93),Z2201,Z2201⟩,⟨bk45.2.2.2.2.1.1,(R (zp false [5,17,53] [] 0 0 (by decide)) u70 70),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [28,35] [16] 1 0 (by decide)) u93 93),(R (zp false [29,54,63] [] 0 0 (by decide)) u64 64),bk109.1.1.1.1.2⟩,⟨Z1578,(R (zp true [19,25,31] [] 0 0 (by decide)) u90 90),Z1578,Z1578⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [5,29] [46] 0 1 (by decide)) u70 70),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3465,(zp false [6,18,51] [] 0 0 (by decide)),Z3465,Z3465⟩⟩,⟨⟨Z999,(zp true [7,14,35] [] 0 0 (by decide)),Z999,Z999⟩,⟨bk43.1.1.2.2.1.2,(zp true [21,37,55] [] 0 0 (by decide)),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨(R u124 Z2665 124),(zp false [27,29] [46] 0 1 (by decide)),(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3713,(zp false [17,18,54] [] 0 0 (by decide)),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 51 0 (by decide)),(zp false [17,24,54] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨(R u88 Z1032 88),(zp true [7,21,26] [] 0 0 (by decide)),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1870,(R (R (zp true [22,25,62] [] 0 0 (by decide)) u87 87) u90 90),Z1870,Z1870⟩,⟨bk113.2.2.1.2.2.2,(zp false [33,53] [40] 1 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R u76 Z184 76),(zp true [14,21] [32] 0 1 (by decide)),(R (zp false [18,53,63] [] 0 0 (by decide)) u64 64),(R u76 Z184 76)⟩,⟨(R u88 (R Z1250 u87 87) 88),(zp true [7,41,55] [] 0 0 (by decide)),(R u88 (R Z1250 u87 87) 88),(R u88 (R Z1250 u87 87) 88)⟩,⟨Z2052,(R (R (zp true [25,37,61] [] 0 0 (by decide)) u90 90) u126 126),Z2052,Z2052⟩,⟨Z2893,(zp false [3,29,30] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (zp true [22,41] [16] 1 0 (by decide)) u87 87),(zp false [27,29,30] [] 0 0 (by decide)),bk65.2.2.2.2.2.2⟩,⟨Z1414,(zp true [14,31,41] [] 0 0 (by decide)),Z1414,Z1414⟩,⟨bk107.1.2.1.2.2.1,(zp true [31,37,55] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3241,(R (zp false [5,24,53] [] 0 0 (by decide)) u70 70),Z3241,Z3241⟩⟩,⟨⟨(R u48 (R u16 Z787 16) 48),(zp true [31,41] [32] 0 1 (by decide)),(R (zp false [51,53,63] [] 0 0 (by decide)) u64 64),(R u48 (R u16 Z787 16) 48)⟩,⟨(R (R Z1620 u87 87) u93 93),(R (R (zp true [21,22,25] [] 0 0 (by decide)) u87 87) u90 90),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨bk49.1.2.1.2.2.1,(zp false [17,29] [40] 1 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3531,(zp false [6,51,53] [] 0 0 (by decide)),Z3531,Z3531⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 55 4 (by decide)),(R (zp false [17,29,63] [] 0 0 (by decide)) u64 64),bk1.1.2.1.2.2.1⟩,⟨(R Z1091 u87 87),(R (R (zp true [7,22,61] [] 0 0 (by decide)) u87 87) u126 126),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨bk109.1.1.2.2.1,(R (zp true [22,31,55] [] 0 0 (by decide)) u87 87),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2776,(R (zp false [3,5,30] [] 0 0 (by decide)) u70 70),Z2776,Z2776⟩⟩,⟨⟨Z251,(zp true [14,55] [16] 1 0 (by decide)),(zp false [20,29,33] [] 0 0 (by decide)),Z251⟩,⟨Z1309,(zp true [14,19,62] [] 0 0 (by decide)),Z1309,Z1309⟩,⟨Z2072,(R (R (zp true [26,28,61] [] 0 0 (by decide)) u93 93) u126 126),Z2072,Z2072⟩,⟨(R (R Z2997 u90 90) u126 126),(zp false [3,39,53] [] 0 0 (by decide)),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z512,(R (zp true [25,37] [32] 0 1 (by decide)) u90 90),(zp false [27,51,53] [] 0 0 (by decide)),Z512⟩,⟨Z1468,(zp true [14,41,55] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨bk109.1.2.2.1.2,(zp true [35,38,55] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3319,(R (zp false [5,29,57] [] 0 0 (by decide)) u70 70),Z3319,Z3319⟩⟩,⟨⟨Z905,(zp true [37,38] [32] 0 1 (by decide)),Z905,Z905⟩,⟨Z1664,(zp true [21,26,35] [] 0 0 (by decide)),Z1664,Z1664⟩,⟨bk113.1.2.2.2.2.2,(zp false [18,51] [46] 0 1 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3591,(zp false [9,24,29] [] 0 0 (by decide)),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z88,(zb 62 1 (by decide)),(R (zp false [17,57,63] [] 0 0 (by decide)) u64 64),Z88⟩,⟨(R u88 Z1123 88),(zp true [7,26,38] [] 0 0 (by decide)),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z1981,(R (R (zp true [25,26,28] [] 0 0 (by decide)) u90 90) u93 93),Z1981,Z1981⟩,⟨Z2821,(zp false [3,9,39] [] 0 0 (by decide)),Z2821,Z2821⟩⟩,⟨⟨Z323,(R (zp true [19,61] [32] 0 1 (by decide)) u126 126),(R (zp false [20,39,63] [] 0 0 (by decide)) u64 64),Z323⟩,⟨Z1325,(R (zp true [14,22,31] [] 0 0 (by decide)) u87 87),Z1325,Z1325⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp true [26,38,61] [] 0 0 (by decide)) u126 126),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R u124 Z3085 124),(R (zp false [5,6,54] [] 0 0 (by decide)) u70 70),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u76 Z605 76),(zp true [26,37] [16] 1 0 (by decide)),(R (zp false [29,33,63] [] 0 0 (by decide)) u64 64),(R u76 Z605 76)⟩,⟨Z1532,(R (zp true [19,21,61] [] 0 0 (by decide)) u126 126),Z1532,Z1532⟩,⟨bk45.2.1.2.2.2.1,(zp false [3,17] [46] 0 1 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3375,(R (R (zp false [5,57,63] [] 0 0 (by decide)) u64 64) u70 70),Z3375,Z3375⟩⟩,⟨⟨Z982,(zp true [41,62] [32] 0 1 (by decide)),Z982,Z982⟩,⟨Z1770,(zp true [21,31,37] [] 0 0 (by decide)),Z1770,Z1770⟩,⟨Z2640,(R (zp false [20,63] [46] 0 1 (by decide)) u64 64),Z2640,Z2640⟩,⟨Z3652,(R (zp false [9,51,63] [] 0 0 (by decide)) u64 64),Z3652,Z3652⟩⟩⟩,⟨⟨⟨Z157,(zp true [7,26] [32] 0 1 (by decide)),(zp false [18,29,39] [] 0 0 (by decide)),Z157⟩,⟨Z1167,(zp true [7,31,55] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨(R Z2020 u47 47),(R (zp true [25,31,35] [] 0 0 (by decide)) u90 90),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R (R Z2866 u24 24) u64 64),(zp false [3,18,54] [] 0 0 (by decide)),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u16 Z355 16),(zp true [21,41] [32] 0 1 (by decide)),(zp false [24,30,33] [] 0 0 (by decide)),(R u16 Z355 16)⟩,⟨Z1390,(zp true [14,26,35] [] 0 0 (by decide)),Z1390,Z1390⟩,⟨(R Z2205 u108 108),(R (zp true [28,35,62] [] 0 0 (by decide)) u93 93),(R Z2205 u108 108),(R Z2205 u108 108)⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [5,18,27] [] 0 0 (by decide)) u70 70),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R (zp true [28,38] [16] 1 0 (by decide)) u93 93),(zp false [30,39,51] [] 0 0 (by decide)),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1582,(R (R (zp true [19,25,61] [] 0 0 (by decide)) u90 90) u126 126),Z1582,Z1582⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [5,39] [40] 1 0 (by decide)) u70 70),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3489,(zp false [6,20,51] [] 0 0 (by decide)),Z3489,Z3489⟩⟩,⟨⟨Z1009,(zp true [7,14,55] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨bk107.1.1.2.2.2.2,(zp true [21,38,55] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2670,(zp false [27,39] [46] 0 1 (by decide)),Z2670,Z2670⟩,⟨Z3722,(zp false [17,20,27] [] 0 0 (by decide)),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 51 5 (by decide)),(zp false [17,27,30] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨Z1039,(zp true [7,21,37] [] 0 0 (by decide)),Z1039,Z1039⟩,⟨Z1879,(R (zp true [22,26,55] [] 0 0 (by decide)) u87 87),Z1879,Z1879⟩,⟨Z2731,(R (zp false [51,63] [40] 1 0 (by decide)) u64 64),Z2731,Z2731⟩⟩,⟨⟨Z190,(zp true [14,26] [16] 1 0 (by decide)),(zp false [20,24,29] [] 0 0 (by decide)),Z190⟩,⟨Z1255,(zp true [7,55,62] [] 0 0 (by decide)),Z1255,Z1255⟩,⟨Z2056,(R (R (zp true [25,38,61] [] 0 0 (by decide)) u90 90) u126 126),Z2056,Z2056⟩,⟨bk113.2.2.2.1.2.1,(zp false [3,29,53] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z455,(R (R (zp true [22,61] [32] 0 1 (by decide)) u87 87) u126 126),(zp false [27,29,57] [] 0 0 (by decide)),Z455⟩,⟨(R Z1434 u12 12),(zp true [14,35,37] [] 0 0 (by decide)),(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨bk43.2.1.2.1.2.1,(zp true [31,38,55] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3255,(R (zp false [5,27,30] [] 0 0 (by decide)) u70 70),Z3255,Z3255⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [31,61] [16] 1 0 (by decide)) u126 126),(R (zp false [53,57,63] [] 0 0 (by decide)) u64 64),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R (R Z1624 u87 87) u93 93),(R (zp true [21,22,41] [] 0 0 (by decide)) u87 87),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨bk49.1.2.2.1.2.1,(zp false [17,39] [40] 1 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3557,(R (zp false [6,53,63] [] 0 0 (by decide)) u64 64),Z3557,Z3557⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(m.conC 8 (by decide)),(R (zp false [17,30,63] [] 0 0 (by decide)) u64 64),bk1.1.2.1.2.2.2⟩,⟨Z1100,(R (zp true [7,25,31] [] 0 0 (by decide)) u90 90),Z1100,Z1100⟩,⟨bk109.1.2.1.1.1,(R (zp true [22,35,55] [] 0 0 (by decide)) u87 87),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,⟨Z2783,(R (zp false [3,5,53] [] 0 0 (by decide)) u70 70),Z2783,Z2783⟩⟩,⟨⟨Z270,(zp true [14,62] [16] 1 0 (by decide)),(zp false [20,29,54] [] 0 0 (by decide)),Z270⟩,⟨Z1313,(R (zp true [14,21,28] [] 0 0 (by decide)) u93 93),Z1313,Z1313⟩,⟨Z2081,(zp true [26,31,41] [] 0 0 (by decide)),Z2081,Z2081⟩,⟨(R u124 bk107.2.2.2.2.1.2 124),(zp false [3,51,54] [] 0 0 (by decide)),(R u124 bk107.2.2.2.2.1.2 124),(R u124 bk107.2.2.2.2.1.2 124)⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R (zp true [25,41] [32] 0 1 (by decide)) u90 90),(R (zp false [27,57,63] [] 0 0 (by decide)) u64 64),(R u107 (R u76 Z542 76) 107)⟩,⟨Z1487,(zp true [14,55,62] [] 0 0 (by decide)),Z1487,Z1487⟩,⟨bk109.1.2.1.2.2.2,(zp true [37,38,41] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3325,(R (R (zp false [5,30,63] [] 0 0 (by decide)) u64 64) u70 70),Z3325,Z3325⟩⟩,⟨⟨(R Z930 u90 90),(R (zp true [37,61] [32] 0 1 (by decide)) u126 126),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [21,26,55] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.2.1.1.2.2.2,(zp false [20,29] [40] 1 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3613,(R (zp false [9,24,63] [] 0 0 (by decide)) u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 62 5 (by decide)),(zp false [18,24,27] [] 0 0 (by decide)),bk65.2.1.2.1.2.2⟩,⟨(R u88 Z1134 88),(zp true [7,26,62] [] 0 0 (by decide)),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R Z1991 u70 70),(R (zp true [25,26,38] [] 0 0 (by decide)) u90 90),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R Z2836 u87 87),(zp false [3,17,30] [] 0 0 (by decide)),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z333,(R (zp true [21,25] [32] 0 1 (by decide)) u90 90),(R (zp false [20,57,63] [] 0 0 (by decide)) u64 64),Z333⟩,⟨Z1360,(R (zp true [14,25,26] [] 0 0 (by decide)) u90 90),Z1360,Z1360⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp true [26,55,62] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R u124 Z3093 124),(R (zp false [5,17,20] [] 0 0 (by decide)) u70 70),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R (R (R u76 Z616 76) u80 80) u108 108),(zp true [26,55] [16] 1 0 (by decide)),(zp false [29,39,57] [] 0 0 (by decide)),(R (R (R u76 Z616 76) u80 80) u108 108)⟩,⟨(R u78 Z1559 78),(R (R (zp true [19,22,28] [] 0 0 (by decide)) u87 87) u93 93),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 (R u78 Z2364 78) 109),(zp false [3,51] [46] 0 1 (by decide)),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3384,(zp false [6,17,30] [] 0 0 (by decide)),Z3384,Z3384⟩⟩,⟨⟨Z986,(R (zp true [61,62] [32] 0 1 (by decide)) u126 126),Z986,Z986⟩,⟨Z1775,(R (zp true [21,31,61] [] 0 0 (by decide)) u126 126),Z1775,Z1775⟩,⟨Z2651,(zp false [24,30] [46] 0 1 (by decide)),Z2651,Z2651⟩,⟨Z3680,(zp false [17,18,20] [] 0 0 (by decide)),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z164,(zp true [7,31] [32] 0 1 (by decide)),(zp false [18,29,57] [] 0 0 (by decide)),Z164⟩,⟨(R u88 Z1238 88),(zp true [7,35,38] [] 0 0 (by decide)),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z2029,(R (zp true [25,31,55] [] 0 0 (by decide)) u90 90),Z2029,Z2029⟩,⟨Z2872,(zp false [3,20,33] [] 0 0 (by decide)),Z2872,Z2872⟩⟩,⟨⟨(R u16 Z362 16),(R (zp true [21,61] [32] 0 1 (by decide)) u126 126),(zp false [24,30,54] [] 0 0 (by decide)),(R u16 Z362 16)⟩,⟨Z1394,(zp true [14,26,62] [] 0 0 (by decide)),Z1394,Z1394⟩,⟨bk43.1.2.2.1.2.2,(R (zp true [28,41,62] [] 0 0 (by decide)) u93 93),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,⟨(R Z3180 u64 64),(R (zp false [5,20,24] [] 0 0 (by decide)) u70 70),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(R (zp true [28,55] [32] 0 1 (by decide)) u93 93),(R (zp false [30,53,63] [] 0 0 (by decide)) u64 64),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨Z1586,(zp true [19,26,62] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨bk113.1.1.2.2.1,(R (R (zp false [5,63] [46] 0 1 (by decide)) u64 64) u70 70),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3496,(zp false [6,29,33] [] 0 0 (by decide)),Z3496,Z3496⟩⟩,⟨⟨Z1019,(R (zp true [7,19,22] [] 0 0 (by decide)) u87 87),Z1019,Z1019⟩,⟨Z1837,(R (zp true [21,41,61] [] 0 0 (by decide)) u126 126),Z1837,Z1837⟩,⟨(R u124 Z2674 124),(zp false [27,57] [40] 1 0 (by decide)),(R u124 Z2674 124),(R u124 Z2674 124)⟩,⟨Z3756,(zp false [17,20,51] [] 0 0 (by decide)),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 53 4 (by decide)),(R (zp false [17,27,63] [] 0 0 (by decide)) u64 64),bk65.1.1.2.2.2.1⟩,⟨Z1063,(R (zp true [7,21,61] [] 0 0 (by decide)) u126 126),Z1063,Z1063⟩,⟨(R Z1887 u108 108),(R (R (zp true [22,28,35] [] 0 0 (by decide)) u87 87) u93 93),(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨Z2750,(R (zp false [57,63] [40] 1 0 (by decide)) u64 64),Z2750,Z2750⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zp true [14,31] [16] 1 0 (by decide)),(zp false [20,27,29] [] 0 0 (by decide)),bk1.2.2.1.2.2.2⟩,⟨Z1276,(R (zp true [14,19,25] [] 0 0 (by decide)) u90 90),Z1276,Z1276⟩,⟨Z2061,(R (zp true [25,41,62] [] 0 0 (by decide)) u90 90),Z2061,Z2061⟩,⟨Z2946,(zp false [3,30,33] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨(R Z484 u14 14),(R (R (zp true [25,28] [16] 1 0 (by decide)) u90 90) u93 93),(zp false [27,30,54] [] 0 0 (by decide)),(R Z484 u14 14)⟩,⟨(R u76 Z1447 76),(R (zp true [14,35,61] [] 0 0 (by decide)) u126 126),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨bk45.1.2.1.2.2.1,(R (zp true [31,41,61] [] 0 0 (by decide)) u126 126),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3262,(R (zp false [5,27,57] [] 0 0 (by decide)) u70 70),Z3262,Z3262⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [35,37] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R u16 Z1637 16),(R (zp true [21,25,35] [] 0 0 (by decide)) u90 90),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨bk113.1.2.2.1.1,(zp false [17,53] [46] 0 1 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3572,(zp false [9,17,30] [] 0 0 (by decide)),Z3572,Z3572⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 61 1 (by decide)),(zp false [17,39,57] [] 0 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨Z1104,(R (zp true [7,25,41] [] 0 0 (by decide)) u90 90),Z1104,Z1104⟩,⟨Z1955,(R (zp true [22,38,55] [] 0 0 (by decide)) u87 87),Z1955,Z1955⟩,⟨Z2787,(zp false [3,6,18] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨Z300,(R (zp true [19,22] [16] 1 0 (by decide)) u87 87),(zp false [20,30,53] [] 0 0 (by decide)),Z300⟩,⟨Z1317,(zp true [14,21,38] [] 0 0 (by decide)),Z1317,Z1317⟩,⟨Z2088,(zp true [26,35,37] [] 0 0 (by decide)),Z2088,Z2088⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [5,6,17] [] 0 0 (by decide)) u70 70),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [25,61] [32] 0 1 (by decide)) u90 90) u126 126),(zp false [29,30,53] [] 0 0 (by decide)),bk107.1.1.2.1.1⟩,⟨Z1519,(zp true [19,21,26] [] 0 0 (by decide)),Z1519,Z1519⟩,⟨bk109.1.2.1.1.2,(zp true [37,41,62] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3351,(R (zp false [5,39,53] [] 0 0 (by decide)) u70 70),Z3351,Z3351⟩⟩,⟨⟨(R Z934 u90 90),(R (zp true [38,61] [16] 1 0 (by decide)) u126 126),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [21,28,35] [] 0 0 (by decide)) u93 93),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.2.1.2.1.2.1,(zp false [20,39] [40] 1 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,⟨Z3618,(zp false [9,27,57] [] 0 0 (by decide)),Z3618,Z3618⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zp true [7,21] [16] 1 0 (by decide)),(zp false [18,24,57] [] 0 0 (by decide)),bk65.2.1.1.2.1.2⟩,⟨Z1159,(R (zp true [7,28,41] [] 0 0 (by decide)) u93 93),Z1159,Z1159⟩,⟨(R Z1995 u70 70),(R (zp true [25,26,62] [] 0 0 (by decide)) u90 90),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2840,(zp false [3,17,54] [] 0 0 (by decide)),Z2840,Z2840⟩⟩,⟨⟨(R Z347 u87 87),(R (zp true [21,28] [32] 0 1 (by decide)) u93 93),(zp false [24,27,53] [] 0 0 (by decide)),(R Z347 u87 87)⟩,⟨Z1371,(R (zp true [14,25,37] [] 0 0 (by decide)) u90 90),Z1371,Z1371⟩,⟨Z2177,(R (zp true [28,31,38] [] 0 0 (by decide)) u93 93),Z2177,Z2177⟩,⟨(R u124 (R Z3102 u108 108) 124),(R (zp false [5,17,30] [] 0 0 (by decide)) u70 70),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (zp true [28,31] [16] 0 0 (by decide)) u93 93),(R (zp false [29,51,63] [] 0 0 (by decide)) u64 64),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1574,(R (R (zp true [19,22,61] [] 0 0 (by decide)) u87 87) u126 126),Z1574,Z1574⟩,⟨(R (R u48 (R Z2456 u47 47) 48) u64 64),(R (zp false [5,17] [46] 0 1 (by decide)) u70 70),(R (R u48 (R Z2456 u47 47) 48) u64 64),(R (R u48 (R Z2456 u47 47) 48) u64 64)⟩,⟨Z3412,(R (zp false [6,17,63] [] 0 0 (by decide)) u64 64),Z3412,Z3412⟩⟩,⟨⟨Z992,(R (zp true [7,14,25] [] 0 0 (by decide)) u90 90),Z992,Z992⟩,⟨Z1781,(zp true [21,35,55] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨(R u124 Z2659 124),(zp false [24,57] [46] 0 1 (by decide)),(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3691,(zp false [17,18,33] [] 0 0 (by decide)),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),(zp true [7,55] [32] 0 1 (by decide)),(zp false [18,30,54] [] 0 0 (by decide)),(R u76 Z172 76)⟩,⟨(R u88 Z1242 88),(zp true [7,35,62] [] 0 0 (by decide)),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z2041,(R (zp true [25,35,38] [] 0 0 (by decide)) u90 90),Z2041,Z2041⟩,⟨(R u88 Z2879 88),(zp false [3,24,30] [] 0 0 (by decide)),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u16 Z371 16),(R (R (zp true [22,25] [32] 0 1 (by decide)) u87 87) u90 90),(zp false [24,39,54] [] 0 0 (by decide)),(R u16 Z371 16)⟩,⟨Z1404,(R (zp true [14,28,38] [] 0 0 (by decide)) u93 93),Z1404,Z1404⟩,⟨(R (R u43 Z2225 43) u47 47),(zp true [31,35,37] [] 0 0 (by decide)),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R Z3184 u64 64),(R (zp false [5,20,39] [] 0 0 (by decide)) u70 70),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z764,(R (zp true [28,62] [32] 0 1 (by decide)) u93 93),(R (zp false [33,39,63] [] 0 0 (by decide)) u64 64),Z764⟩,⟨Z1590,(zp true [19,31,41] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨bk113.1.1.2.2.2.2,(zp false [9,20] [40] 1 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3505,(zp false [6,29,54] [] 0 0 (by decide)),Z3505,Z3505⟩⟩,⟨⟨Z1024,(zp true [7,19,31] [] 0 0 (by decide)),Z1024,Z1024⟩,⟨Z1856,(R (zp true [21,61,62] [] 0 0 (by decide)) u126 126),Z1856,Z1856⟩,⟨bk49.2.1.2.2.2.2,(zp false [29,53] [46] 0 1 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,⟨Z3761,(R (zp false [17,20,63] [] 0 0 (by decide)) u64 64),Z3761,Z3761⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
