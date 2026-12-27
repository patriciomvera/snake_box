import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s38376 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144050111280365750) (lf 1153035865225297962) (lf 57349)) (node (lf 119307817394325) (lf 15033720928) (lf 119307817394325) (lf 119307817394325)) (node (lf 93696104730989123407855638) (lf 1004417075643023374) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002018649834406084) (lf 1044923083876270092) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 22541666230281) (lf 3244301) (lf 22541666230281) (lf 22541666230281)) (node (lf 55528894308389) (lf 100059182333980) (lf 55528894308389) (lf 55528894308389)) (node (lf 3557138461) (lf 140752454975524) (lf 3557138461) (lf 3557138461)) (node (lf 2056415) (lf 738668411462385678) (lf 2056415) (lf 2056415))) (node (node (lf 17043571204103) (lf 3178821) (lf 17043571204103) (lf 17043571204103)) (node (lf 59926672416811) (lf 98967589650476) (lf 59926672416811) (lf 59926672416811)) (node (lf 1646665) (lf 1004410481794383934) (lf 1646665) (lf 1646665)) (node (lf 1925315) (lf 828755800662409258) (lf 1925315) (lf 1925315))) (node (node (lf 10403094675) (lf 3424633) (lf 10403094675) (lf 10403094675)) (node (lf 32439284441139) (lf 1004379691844468744) (lf 32439284441139) (lf 32439284441139)) (node (lf 1695823) (lf 7231871349203642138632) (lf 1695823) (lf 1695823)) (node (lf 69826438324303) (lf 7674611236765148987428) (lf 69826438324303) (lf 69826438324303)))) (node (node (node (lf 1597575) (lf 2056427) (lf 882802291236175920) (lf 1597575)) (node (lf 1946378259) (lf 927820693310341136) (lf 1946378259) (lf 1946378259)) (node (lf 7010591510958326464662) (lf 1004403881905946644) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827033) (lf 6494019602851450667020) (lf 1827033) (lf 1827033))) (node (node (lf 7379382255801213173892) (lf 3522841) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10847144912192706764834) (lf 12482723868) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 140200551866527) (lf 950356289807319082) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101305045) (lf 792721505279934484) (lf 15101305045) (lf 15101305045))) (node (node (lf 13892706443) (lf 3457359) (lf 13892706443) (lf 13892706443)) (node (lf 7315234829) (lf 8265060173910305767468) (lf 7315234829) (lf 7315234829)) (node (lf 114912455598217) (lf 134154579509356) (lf 114912455598217) (lf 114912455598217)) (node (lf 6778560549) (lf 1071953479075741744) (lf 6778560549) (lf 6778560549))) (node (node (lf 83418980840616371656237060) (lf 10939924496) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 8929061901273753084066) (lf 1004407179635572744) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 53331750412365) (lf 8560081958509419560968) (lf 53331750412365) (lf 53331750412365)) (node (lf 17248936169) (lf 8560118002699601379364) (lf 17248936169) (lf 17248936169)))) (node (node (node (lf 4630683653) (lf 69827243663423) (lf 8560145035292481929272) (lf 4630683653)) (node (lf 10551960965571011592206) (lf 7527172381168909221904) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 101717107974297) (lf 116010423418930) (lf 101717107974297) (lf 101717107974297)) (node (lf 5973385289) (lf 7674674273965792755724) (lf 5973385289) (lf 5973385289))) (node (node (lf 11476787339) (lf 3162407) (lf 11476787339) (lf 11476787339)) (node (lf 31338833174537) (lf 837756396002148382) (lf 31338833174537) (lf 31338833174537)) (node (lf 42336097181701) (lf 140751649718314) (lf 42336097181701) (lf 42336097181701)) (node (lf 12986944728738600517712) (lf 6789203541226405904404) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 10035244958226898321416) (lf 3375457) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 11879637135) (lf 116560447045686) (lf 11879637135) (lf 11879637135)) (node (lf 7181279307) (lf 6789041405042750504968) (lf 7181279307) (lf 7181279307)) (node (lf 15638257831) (lf 101165808058424) (lf 15638257831) (lf 15638257831))) (node (node (lf 2080579607) (lf 1335336) (lf 2080579607) (lf 2080579607)) (node (lf 3825639445) (lf 950350790235832332) (lf 3825639445) (lf 3825639445)) (node (lf 15101206735) (lf 7674701293364533772296) (lf 15101206735) (lf 15101206735)) (node (lf 1990771) (lf 7231916401692590342182) (lf 1990771) (lf 1990771)))) (node (node (node (lf 1543626759) (lf 2105569) (lf 140750642577476) (lf 1543626759)) (node (lf 123705863905425) (lf 7379517368183718068248) (lf 123705863905425) (lf 123705863905425)) (node (lf 34638576115755) (lf 950350791846445092) (lf 34638576115755) (lf 34638576115755)) (node (lf 761931) (lf 1098955282677858316) (lf 761931) (lf 761931))) (node (node (lf 81000834017453136398098436) (lf 3162419) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 10994736881380184383522) (lf 12080021544) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 8412634141899923931268) (lf 950360688390766642) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 942181) (lf 1071946882005975076) (lf 942181) (lf 942181))) (node (node (lf 114909770817677) (lf 3244397) (lf 114909770817677) (lf 114909770817677)) (node (lf 1071961176731369638) (lf 116561923440716) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 59928551661581) (lf 87970057912328) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315742795) (lf 127554087125096) (lf 7315742795) (lf 7315742795))) (node (node (lf 12282159239) (lf 12482797626) (lf 12282159239) (lf 12282159239)) (node (lf 134702591025301) (lf 1071972719187050508) (lf 134702591025301) (lf 134702591025301)) (node (lf 942163) (lf 140746616045576) (lf 942163) (lf 942163)) (node (lf 16443662549) (lf 7231916403891613597738) (lf 16443662549) (lf 16443662549))))) (node (node (node (node (lf 90119) (lf 1693418338862825528) (lf 140748897746986) (lf 90119)) (node (lf 101715631349897) (lf 17047249022) (lf 101715631349897) (lf 101715631349897)) (node (lf 101717107957927) (lf 122605076840462) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002017000365523092) (lf 6272631652368769122316) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 79790579942186610048679940) (lf 3375377) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88255274414891845003001860) (lf 11543085084) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1423169371576303644) (lf 950360687585460262) (lf 1423169371576303644) (lf 1423169371576303644)) (node (lf 1728667) (lf 6789194530728616263694) (lf 1728667) (lf 1728667))) (node (node (lf 9961593089371192508422) (lf 3293509) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 3020251149) (lf 7527109346167288709164) (lf 3020251149) (lf 3020251149)) (node (lf 57729259970569) (lf 1099000917376532542) (lf 57729259970569) (lf 57729259970569)) (node (lf 1597603) (lf 1044928582776586282) (lf 1597603) (lf 1597603))) (node (node (lf 7748434236364146507923) (lf 3539321) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 92487031319405306755432466) (lf 1004392885984198664) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 100949364644900102929465414) (lf 9002758780282980319240) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17114718443) (lf 1153014974101405732) (lf 17114718443) (lf 17114718443)))) (node (node (node (lf 1335443) (lf 17114816699) (lf 1153035865627951152) (lf 1335443)) (node (lf 3959644171) (lf 94567664025616) (lf 3959644171) (lf 3959644171)) (node (lf 9076653869361651826838) (lf 1044951121959649300) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728711) (lf 8560054939110678544396) (lf 1728711) (lf 1728711))) (node (node (lf 900803498022609028) (lf 3359007) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 12282290311) (lf 13422362652) (lf 12282290311) (lf 12282290311)) (node (lf 17114325151) (lf 1004403883382341674) (lf 17114325151) (lf 17114325151)) (node (lf 1810645) (lf 936836693356052500) (lf 1810645) (lf 1810645))) (node (node (lf 7600770206283894702214) (lf 3391829) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 97318390243469) (lf 102266661453876) (lf 97318390243469) (lf 97318390243469)) (node (lf 128107668971721) (lf 720652915320127496) (lf 128107668971721) (lf 128107668971721)) (node (lf 16443547845) (lf 855781796473192498) (lf 16443547845) (lf 16443547845))) (node (node (lf 99516071190661) (lf 10939990040) (lf 99516071190661) (lf 99516071190661)) (node (lf 1482805) (lf 936823495659749384) (lf 1482805) (lf 1482805)) (node (lf 53331750412305) (lf 6789203534629336137736) (lf 53331750412305) (lf 53331750412305)) (node (lf 17248936113) (lf 8560145024297365651492) (lf 17248936113) (lf 17248936113)))) (node (node (node (lf 11074084997) (lf 14093884496544365527102) (lf 1153029269094957112) (lf 11074084997)) (node (lf 86441664369572064459407374) (lf 810731499300290584) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12416630936) (lf 116011228725310) (lf 12416630936) (lf 12416630936)) (node (lf 794713) (lf 1153022669072302092) (lf 794713) (lf 794713))) (node (node (lf 7453250302387237781643) (lf 3326247) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26940786647049) (lf 7527046288075924013086) (lf 26940786647049) (lf 26940786647049)) (node (lf 97926681115941660810297348) (lf 950360688256548912) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1585320401457315920) (lf 9002839851673342902292) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 10035389090457605734408) (lf 3490145) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 16040468623) (lf 112162668904506) (lf 16040468623) (lf 16040468623)) (node (lf 15772262603) (lf 6124985639985762959368) (lf 15772262603) (lf 15772262603)) (node (lf 16577781927) (lf 1044939577892864062) (lf 16577781927) (lf 16577781927))) (node (node (lf 3691175955) (lf 11543085091) (lf 3691175955) (lf 3691175955)) (node (lf 3557072917) (lf 950356287794053132) (lf 3557072917) (lf 3557072917)) (node (lf 14027432137) (lf 7674728314962298044424) (lf 14027432137) (lf 14027432137)) (node (lf 16577896691) (lf 7010591501604692099110) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 10134560903) (lf 3252619) (lf 10134560903) (lf 10134560903)) (node (lf 1008894837821472912) (lf 7379535382582227583000) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 138001528610987) (lf 950356289404665892) (lf 138001528610987) (lf 138001528610987)) (node (lf 1007699) (lf 765699907113009166) (lf 1007699) (lf 1007699))) (node (node (lf 95117487743109) (lf 3309875) (lf 95117487743109) (lf 95117487743109)) (node (lf 12550774955) (lf 12214255656) (lf 12550774955) (lf 12550774955)) (node (lf 5302198343) (lf 1044957721042681906) (lf 5302198343) (lf 5302198343)) (node (lf 942147) (lf 792724804620124198) (lf 942147) (lf 942147))) (node (node (lf 114910844690577) (lf 3162479) (lf 114910844690577) (lf 114910844690577)) (node (lf 1071961176328683662) (lf 123159127523406) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 114912724082885) (lf 6125057697579801018376) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449960491) (lf 140753461575790) (lf 7449960491) (lf 7449960491))) (node (node (lf 10330428896601853558792) (lf 954870335869190202) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1098979476296319124) (lf 122606285078542) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1990867) (lf 7674485122781442850828) (lf 1990867) (lf 1990867)) (node (lf 16443547829) (lf 9002803834970951778346) (lf 16443547829) (lf 16443547829))))) (node (node (node (node (lf 1106053) (lf 1693417238545760312) (lf 8560118009296671146032) (lf 1106053)) (node (lf 6789122479188201341064) (lf 774698303697944592) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 135802505339063) (lf 950349691261059092) (lf 135802505339063) (lf 135802505339063)) (node (lf 680007) (lf 7674584201973245181964) (lf 680007) (lf 680007))) (node (node (lf 84122371432583) (lf 3227925) (lf 84122371432583) (lf 84122371432583)) (node (lf 125906229436549) (lf 1008900880973791260) (lf 125906229436549) (lf 125906229436549)) (node (lf 69823216705591) (lf 1004410480183771174) (lf 69823216705591) (lf 69823216705591)) (node (lf 9224371956932425629850) (lf 8560117990604973473806) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 87420906365063) (lf 3424585) (lf 87420906365063) (lf 87420906365063)) (node (lf 26941055082509) (lf 116559775957036) (lf 26941055082509) (lf 26941055082509)) (node (lf 99135754527523827993837576) (lf 122608700719172) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7852597349) (lf 140748898172970) (lf 7852597349) (lf 7852597349))) (node (node (lf 46731190542357) (lf 3359103) (lf 46731190542357) (lf 46731190542357)) (node (lf 133602945179827) (lf 950356287525617672) (lf 133602945179827) (lf 133602945179827)) (node (lf 131405666967695) (lf 7231889363602151653384) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040911055) (lf 7674638258362913259556) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 872488965) (lf 17248985309) (lf 1098975073887158320) (lf 872488965)) (node (lf 12550627475) (lf 100065222246416) (lf 12550627475) (lf 12550627475)) (node (lf 31339772813337) (lf 116009483894820) (lf 31339772813337) (lf 31339772813337)) (node (lf 2023647) (lf 7231916387398939181068) (lf 2023647) (lf 2023647))) (node (node (lf 2885804043) (lf 3490079) (lf 2885804043) (lf 2885804043)) (node (lf 1035927981061849222) (lf 15033171996) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 581699) (lf 950373881993625642) (lf 581699) (lf 581699)) (node (lf 778319) (lf 140748226986004) (lf 778319) (lf 778319))) (node (node (lf 44531361898509) (lf 3424599) (lf 44531361898509) (lf 44531361898509)) (node (lf 96768634470540) (lf 113261777895476) (lf 96768634470540) (lf 96768634470540)) (node (lf 8560262142083443769540) (lf 7010393326728413020168) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1892455) (lf 97867273175090) (lf 1892455) (lf 1892455))) (node (node (lf 810731505810817156) (lf 100060054863900) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 64325255864371) (lf 122604674187272) (lf 64325255864371) (lf 64325255864371)) (node (lf 53331750363153) (lf 7231952413996934955016) (lf 53331750363153) (lf 53331750363153)) (node (lf 15638077617) (lf 936838889694953508) (lf 15638077617) (lf 15638077617)))) (node (node (node (lf 13221601413) (lf 9445881521099734106334) (lf 8560172060188781084734) (lf 13221601413)) (node (lf 8191075032088930599054) (lf 918817891967795224) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4228341803) (lf 122609506451536) (lf 4228341803) (lf 4228341803)) (node (lf 729113) (lf 7674728317161321299980) (lf 729113) (lf 729113))) (node (node (lf 42333143965709) (lf 3244331) (lf 42333143965709) (lf 42333143965709)) (node (lf 57727112224777) (lf 109961766567966) (lf 57727112224777) (lf 57727112224777)) (node (lf 112713432342661) (lf 1004410480854859824) (lf 112713432342661) (lf 112713432342661)) (node (lf 141302345375905) (lf 792723705108496420) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 88520417992841) (lf 3228003) (lf 88520417992841) (lf 88520417992841)) (node (lf 12819193999) (lf 139650460008506) (lf 12819193999) (lf 12819193999)) (node (lf 8634004080183119200394) (lf 747685508200841224) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7047258153) (lf 936856485370658884) (lf 7047258153) (lf 7047258153))) (node (node (lf 10268893331) (lf 12080021539) (lf 10268893331) (lf 10268893331)) (node (lf 101716973740197) (lf 1004407179904008204) (lf 101716973740197) (lf 101716973740197)) (node (lf 14027432081) (lf 8560226073697495678984) (lf 14027432081) (lf 14027432081)) (node (lf 16846315699) (lf 8560145025396877279270) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 11208351879) (lf 3318163) (lf 11208351879) (lf 11208351879)) (node (lf 352291) (lf 112160387203096) (lf 352291) (lf 352291)) (node (lf 1126004372998078634) (lf 950367284521107492) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1007643) (lf 855771899660582926) (lf 1007643) (lf 1007643))) (node (node (lf 774698310208405636) (lf 3522871) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 129205167038635) (lf 13422362664) (lf 129205167038635) (lf 129205167038635)) (node (lf 6912794631) (lf 1004410481391730744) (lf 6912794631) (lf 6912794631)) (node (lf 1990885) (lf 936839992696242214) (lf 1990885) (lf 1990885))) (node (node (lf 7674638256168252850316) (lf 3178869) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 167129056116776) (lf 139653010145376) (lf 167129056116776) (lf 167129056116776)) (node (lf 121510062301325) (lf 7674584199774221926408) (lf 121510062301325) (lf 121510062301325)) (node (lf 15772246187) (lf 6789149506826970382372) (lf 15772246187) (lf 15772246187))) (node (node (lf 10330573028832560971784) (lf 13690830883) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 34638441930803) (lf 950352989393338382) (lf 34638441930803) (lf 34638441930803)) (node (lf 51132995510293) (lf 747685508469276684) (lf 51132995510293) (lf 51132995510293)) (node (lf 1040503) (lf 855777394937020458) (lf 1040503) (lf 1040503))))) (node (node (node (node (lf 1597573) (lf 8523833403) (lf 8560145030894435418160) (lf 1597573)) (node (lf 7969822190145161576584) (lf 86871082516496) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 100617327796375) (lf 950356288330924052) (lf 100617327796375) (lf 100617327796375)) (node (lf 581655) (lf 6494001588452941152268) (lf 581655) (lf 581655))) (node (node (lf 110510650499205) (lf 3408153) (lf 110510650499205) (lf 110510650499205)) (node (lf 1026919682161262724) (lf 12214255644) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 105015911309471) (lf 1071972720931880998) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510321693) (lf 140747018698766) (lf 6510321693) (lf 6510321693))) (node (node (lf 113810124972175) (lf 3457357) (lf 113810124972175) (lf 113810124972175)) (node (lf 59926672416781) (lf 7600959372857044434988) (lf 59926672416781) (lf 59926672416781)) (node (lf 110514274869385) (lf 127558314983528) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315693637) (lf 882802294725836848) (lf 7315693637) (lf 7315693637))) (node (node (lf 46732801187861) (lf 3473791) (lf 46732801187861) (lf 46732801187861)) (node (lf 102816619585683) (lf 950360685572194312) (lf 102816619585683) (lf 102816619585683)) (node (lf 8781650092566125265038) (lf 6789194527430081380360) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1958095) (lf 6789203550022498926628) (lf 1958095) (lf 1958095)))) (node (node (node (lf 1409392645) (lf 17181917404) (lf 9002839868166017318962) (lf 1409392645)) (node (lf 1946329101) (lf 113259361976336) (lf 1946329101) (lf 1946329101)) (node (lf 3825655833) (lf 116009886548010) (lf 3825655833) (lf 3825655833)) (node (lf 2023575) (lf 9002803818478277361676) (lf 2023575) (lf 2023575))) (node (node (lf 10403029131) (lf 3227941) (lf 10403029131) (lf 10403029131)) (node (lf 57727112241189) (lf 927853678659469340) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663171) (lf 116009886122026) (lf 1663171) (lf 1663171)) (node (lf 1827023) (lf 9002749779680795328532) (lf 1827023) (lf 1827023))) (node (node (lf 26939175837705) (lf 3440987) (lf 26939175837705) (lf 26939175837705)) (node (lf 12819243179) (lf 102266795671606) (lf 12819243179) (lf 12819243179)) (node (lf 8560262142083443769480) (lf 1152998479547695112) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 6912794663) (lf 855785095008075832) (lf 6912794663) (lf 6912794663))) (node (node (lf 954862087049461892) (lf 123158389325852) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 29140480991253) (lf 950340894631034892) (lf 29140480991253) (lf 29140480991253)) (node (lf 114912858316945) (lf 8781478916191355863048) (lf 114912858316945) (lf 114912858316945)) (node (lf 130857454665904) (lf 1071946878650515492) (lf 130857454665904) (lf 130857454665904)))) (node (node (node (lf 7231862348606289805445) (lf 9408965512754617893054) (lf 1044939574403203134) (lf 7231862348606289805445)) (node (lf 8191210140077751713934) (lf 954846689523728408) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 3959840795) (lf 14966587500) (lf 3959840795) (lf 3959840795)) (node (lf 15101272265) (lf 936825695555420172) (lf 15101272265) (lf 15101272265))) (node (node (lf 81000833945388945089052676) (lf 3178801) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 57728185999369) (lf 123155906297886) (lf 57728185999369) (lf 57728185999369)) (node (lf 117111747289221) (lf 116010288775216) (lf 117111747289221) (lf 117111747289221)) (node (lf 9445746397716005126304) (lf 882795697656070180) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 88520417976457) (lf 3211625) (lf 88520417976457) (lf 88520417976457)) (node (lf 16040583335) (lf 116561655005256) (lf 16040583335) (lf 16040583335)) (node (lf 59928820162629) (lf 828750301493657608) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638241481) (lf 1044949473497514064) (lf 15638241481) (lf 15638241481))) (node (node (lf 10671546515) (lf 12215148598) (lf 10671546515) (lf 10671546515)) (node (lf 134702322573477) (lf 1004417075508805644) (lf 134702322573477) (lf 134702322573477)) (node (lf 15101206673) (lf 1153035862943596552) (lf 15101206673) (lf 15101206673)) (node (lf 7852679221) (lf 9003056034351061729318) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 7305658333200028598407) (lf 3293449) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1400995) (lf 139648178307096) (lf 1400995) (lf 1400995)) (node (lf 9224227823600260169882) (lf 116009483468836) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1810635) (lf 87970460565518) (lf 1810635) (lf 1810635))) (node (node (lf 918828891447050372) (lf 3244349) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1417261) (lf 15033172008) (lf 1417261) (lf 1417261)) (node (lf 15503843527) (lf 116010825646136) (lf 15503843527) (lf 15503843527)) (node (lf 1990887) (lf 1098969579281874982) (lf 1990887) (lf 1990887))) (node (node (lf 1543675923) (lf 3309941) (lf 1543675923) (lf 1543675923)) (node (lf 1450157) (lf 122606553030692) (lf 1450157) (lf 1450157)) (node (lf 936861435992506508) (lf 6272640657369000624136) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1639370194860736556) (lf 747687705345048612) (lf 1639370194860736556) (lf 1639370194860736556))) (node (node (lf 101715631349911) (lf 13826023502) (lf 101715631349911) (lf 101715631349911)) (node (lf 34638441930775) (lf 950360685974847502) (lf 34638441930775) (lf 34638441930775)) (node (lf 102762089264516544363790356) (lf 828750301762093068) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577880247) (lf 882798992701292586) (lf 16577880247) (lf 16577880247)))))) (node (node (node (node (node (lf 90117) (lf 7852597305) (lf 1044928579286925354) (lf 90117)) (node (lf 101715094446217) (lf 15033172035) (lf 101715094446217) (lf 101715094446217)) (node (lf 93696104703966975552176150) (lf 1044951121556996110) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8117540287063797563540) (lf 87970326347788) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 40133852274697) (lf 3260685) (lf 40133852274697) (lf 40133852274697)) (node (lf 88253503491431971867082756) (lf 102258474024988) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1423169371576303644) (lf 950352991003951142) (lf 1423169371576303644) (lf 1423169371576303644)) (node (lf 1826971) (lf 1153011674090078222) (lf 1826971) (lf 1826971))) (node (node (lf 43431850270727) (lf 3195205) (lf 43431850270727) (lf 43431850270727)) (node (lf 3020251173) (lf 7527082324569524437036) (lf 3020251173) (lf 3020251173)) (node (lf 44535120453701) (lf 1044957721847988286) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925283) (lf 855777398426681386) (lf 1925283) (lf 1925283))) (node (node (lf 12013707411) (lf 3449251) (lf 12013707411) (lf 12013707411)) (node (lf 92484965266054652776169490) (lf 950340894362599432) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 61028331806735) (lf 7674593206973476683784) (lf 61028331806735) (lf 61028331806735)) (node (lf 69826438291535) (lf 8560054952304818077732) (lf 69826438291535) (lf 69826438291535)))) (node (node (node (lf 1204363) (lf 2056379) (lf 8781532981377116962864) (lf 1204363)) (node (lf 1946378251) (lf 954842291477217296) (lf 1946378251) (lf 1946378251)) (node (lf 9076653869361651925158) (lf 950363984912433172) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777863) (lf 6789167508031340363788) (lf 1777863) (lf 1777863))) (node (node (lf 900799099506311300) (lf 3375389) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 10847144904496058220550) (lf 900822184887795740) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12819292319) (lf 1004399485335765034) (lf 12819292319) (lf 12819292319)) (node (lf 15101305037) (lf 801728704534691860) (lf 15101305037) (lf 15101305037))) (node (node (lf 10671480967) (lf 3539279) (lf 10671480967) (lf 10671480967)) (node (lf 97318390292645) (lf 9371864818334892130348) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107668906181) (lf 134155384815724) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443580645) (lf 1098975076840013872) (lf 16443580645) (lf 16443580645))) (node (node (lf 99516071190675) (lf 13087408144) (lf 99516071190675) (lf 99516071190675)) (node (lf 8929043885775664726162) (lf 950367282642059272) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 44535523155985) (lf 792708308456046600) (lf 44535523155985) (lf 44535523155985)) (node (lf 16040927441) (lf 828752498637864996) (lf 16040927441) (lf 16040927441)))) (node (node (node (lf 4630814725) (lf 69826975227967) (lf 855785091518414904) (lf 4630814725)) (node (lf 10551960982613777399830) (lf 7822320286348798918672) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12416630964) (lf 122607493185586) (lf 12416630964) (lf 12416630964)) (node (lf 729173) (lf 8560117989505461846028) (lf 729173) (lf 729173))) (node (node (lf 13624270987) (lf 3211559) (lf 13624270987) (lf 13624270987)) (node (lf 57728185999399) (lf 10603528222) (lf 57728185999399) (lf 57728185999399)) (node (lf 55531042086981) (lf 140752455024682) (lf 55531042086981) (lf 55531042086981)) (node (lf 12986944728738600517712) (lf 7674647256766074994708) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 10035389073414974177288) (lf 3408225) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 16040468647) (lf 123157516910646) (lf 16040468647) (lf 16040468647)) (node (lf 5167996939) (lf 7674485120582419595272) (lf 5167996939) (lf 5167996939)) (node (lf 16577847527) (lf 1071957877122252856) (lf 16577847527) (lf 16577847527))) (node (node (lf 1677910023) (lf 1597480) (lf 1677910023) (lf 1677910023)) (node (lf 7852204085) (lf 1004393985764278284) (lf 7852204085) (lf 7852204085)) (node (lf 123709085573265) (lf 855758703239348232) (lf 123709085573265) (lf 123709085573265)) (node (lf 8255348851) (lf 7674638259462424887334) (lf 8255348851) (lf 8255348851)))) (node (node (node (lf 2617368583) (lf 3187075) (lf 140751447883856) (lf 2617368583)) (node (lf 88521290481808) (lf 7527091320773662916632) (lf 88521290481808) (lf 88521290481808)) (node (lf 94905178124557991190806554) (lf 1004393987374891044) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1007709) (lf 140746884481036) (lf 1007709) (lf 1007709))) (node (node (lf 95117487743115) (lf 3195187) (lf 95117487743115) (lf 95117487743115)) (node (lf 10994736873683535806474) (lf 900818886352863272) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8412670170696942895236) (lf 1004403883919212594) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 876647) (lf 1098968479770247204) (lf 876647) (lf 876647))) (node (node (lf 114910844559501) (lf 3260781) (lf 114910844559501) (lf 114910844559501)) (node (lf 1071953479747289230) (lf 123158993305676) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 100344237589254090412032012) (lf 1071944681372106760) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315742763) (lf 1071984265401319528) (lf 7315742763) (lf 7315742763))) (node (node (lf 1253401) (lf 13087752250) (lf 1253401) (lf 1253401)) (node (lf 134702322458773) (lf 1098994316951322636) (lf 134702322458773) (lf 134702322458773)) (node (lf 679955) (lf 720654015100207116) (lf 679955) (lf 679955)) (node (lf 16443662517) (lf 7674638261661448142890) (lf 16443662517) (lf 16443662517))))) (node (node (node (node (lf 155655) (lf 1693418338862694456) (lf 1153055656434892842) (lf 155655)) (node (lf 119307817394313) (lf 1008916280780783688) (lf 119307817394313) (lf 119307817394313)) (node (lf 101717107957911) (lf 140752454795278) (lf 101717107957911) (lf 101717107957911)) (node (lf 729159) (lf 6493992581253686394892) (lf 729159) (lf 729159))) (node (node (lf 79791760533807327459983364) (lf 3440913) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 88255274414894044026257412) (lf 900814488306286620) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 173726327210012) (lf 1004403883113906214) (lf 173726327210012) (lf 173726327210012)) (node (lf 2056395) (lf 7674638246268285353998) (lf 2056395) (lf 2056395))) (node (node (lf 87420906365067) (lf 3342661) (lf 87420906365067) (lf 87420906365067)) (node (lf 7315234859) (lf 109962706092076) (lf 7315234859) (lf 7315234859)) (node (lf 57729796874249) (lf 950373883738456132) (lf 57729796874249) (lf 57729796874249)) (node (lf 8929278100447367282850) (lf 93469226663978) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1220629) (lf 3187075) (lf 1220629) (lf 1220629)) (node (lf 92487031319406406267060242) (lf 950350789967396872) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 100948774286038799349235726) (lf 1153012773199069192) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943823) (lf 6789194542823244169252) (lf 16040943823) (lf 16040943823)))) (node (node (node (lf 1597587) (lf 16846315707) (lf 1044931877821808688) (lf 1597587)) (node (lf 10671579283) (lf 7527046280379342618640) (lf 10671579283) (lf 10671579283)) (node (lf 9076653868811560468630) (lf 1044957719029415956) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2023635) (lf 765688909715030028) (lf 2023635) (lf 2023635))) (node (node (lf 1138699) (lf 3408159) (lf 1138699) (lf 1138699)) (node (lf 15503646887) (lf 13690830876) (lf 15503646887) (lf 15503646887)) (node (lf 1144019321196298398) (lf 950363986388828202) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1810637) (lf 1044923084413141012) (lf 1810637) (lf 1810637))) (node (node (lf 1187857) (lf 3424597) (lf 1187857) (lf 1187857)) (node (lf 792728653582860428) (lf 7527109350565335220276) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 119311039013001) (lf 6124949611188743929864) (lf 119311039013001) (lf 119311039013001)) (node (lf 16443547813) (lf 882803394237464626) (lf 16443547813) (lf 16443547813))) (node (node (lf 117108257235077) (lf 10201096216) (lf 117108257235077) (lf 117108257235077)) (node (lf 3825639475) (lf 1004417075240370184) (lf 3825639475) (lf 3825639475)) (node (lf 53331750395977) (lf 7674647250169005228040) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040730801) (lf 855774096402137124) (lf 16040730801) (lf 16040730801)))) (node (node (node (lf 13221568645) (lf 14093884494345342271550) (lf 8560226100085774745656) (lf 13221568645)) (node (lf 88521357615255) (lf 819738698689249304) (lf 88521357615255) (lf 88521357615255)) (node (lf 12416614552) (lf 122608298491966) (lf 12416614552) (lf 12416614552)) (node (lf 6510288921) (lf 7674701295563557027852) (lf 6510288921) (lf 6510288921))) (node (node (lf 1155085) (lf 3457321) (lf 1155085) (lf 1155085)) (node (lf 57727649128485) (lf 98966650126366) (lf 57727649128485) (lf 57727649128485)) (node (lf 97926681115943859833552900) (lf 1004403883784994864) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 123709890896033) (lf 1153029266679037972) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 79724190736521) (lf 3514795) (lf 79724190736521) (lf 79724190736521)) (node (lf 12819194023) (lf 113262180548666) (lf 12819194023) (lf 12819194023)) (node (lf 13758980235) (lf 7674512142180183867400) (lf 13758980235) (lf 13758980235)) (node (lf 15503777959) (lf 104464342941758) (lf 15503777959) (lf 15503777959))) (node (node (lf 2080563207) (lf 11544059948) (lf 2080563207) (lf 2080563207)) (node (lf 7852171301) (lf 1004399483322499084) (lf 7852171301) (lf 7852171301)) (node (lf 114912724066449) (lf 8560172030501967134728) (lf 114912724066449) (lf 114912724066449)) (node (lf 16846332147) (lf 7674674288259443916838) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 11208302727) (lf 3260675) (lf 11208302727) (lf 11208302727)) (node (lf 123156108083344) (lf 7527109335172172431384) (lf 123156108083344) (lf 123156108083344)) (node (lf 102816351084699) (lf 1004399484933111844) (lf 102816351084699) (lf 102816351084699)) (node (lf 679963) (lf 792721504877281294) (lf 679963) (lf 679963))) (node (node (lf 112709673787525) (lf 3359031) (lf 112709673787525) (lf 112709673787525)) (node (lf 11611234443) (lf 12482723880) (lf 11611234443) (lf 11611234443)) (node (lf 6912811079) (lf 116010422992946) (lf 6912811079) (lf 6912811079)) (node (lf 106994141370981130044981282) (lf 801732003874881574) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 6493974569610265067656) (lf 3285391) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1450033) (lf 139651802185806) (lf 1450033) (lf 1450033)) (node (lf 114912724082829) (lf 6272631650169745866760) (lf 114912724082829) (lf 114912724082829)) (node (lf 16846282987) (lf 140753864228980) (lf 16846282987) (lf 16846282987))) (node (node (lf 10330573011789929414664) (lf 1008913531397734458) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1098977826827436180) (lf 950349690858405902) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1728659) (lf 6493920523659648335884) (lf 1728659) (lf 1728659)) (node (lf 16443416757) (lf 1153018273038991402) (lf 16443416757) (lf 16443416757))))) (node (node (node (node (lf 1138821) (lf 2056315) (lf 828759095707631664) (lf 1138821)) (node (lf 7969714099905612644488) (lf 9663905808) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 101717107859607) (lf 950350790772703252) (lf 101717107859607) (lf 101717107859607)) (node (lf 679959) (lf 8560027917512914272268) (lf 679959) (lf 679959))) (node (node (lf 110510650499207) (lf 3277077) (lf 110510650499207) (lf 110510650499207)) (node (lf 810742502000967812) (lf 1144008871808172060) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 69823216705567) (lf 1044951123167608870) (lf 69823216705567) (lf 69823216705567)) (node (lf 1810525) (lf 8560145012202737745934) (lf 1810525) (lf 1810525))) (node (node (lf 9731956871) (lf 3457353) (lf 9731956871) (lf 9731956871)) (node (lf 59926672416805) (lf 123156845821996) (lf 59926672416805) (lf 59926672416805)) (node (lf 99135754527527676485877768) (lf 140751649931332) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7047258181) (lf 801737501433020464) (lf 7047258181) (lf 7047258181))) (node (node (lf 46730922074117) (lf 3383707) (lf 46730922074117) (lf 46730922074117)) (node (lf 102816485367955) (lf 1004399483054063624) (lf 102816485367955) (lf 102816485367955)) (node (lf 8781650092566125297862) (lf 7674611221371986198536) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1958119) (lf 8560081973902582349860) (lf 1958119) (lf 1958119)))) (node (node (node (lf 1409359877) (lf 140754267570396) (lf 140749300400176) (lf 1409359877)) (node (lf 12550627467) (lf 102264245534736) (lf 12550627467) (lf 12550627467)) (node (lf 3825655861) (lf 122606553661476) (lf 3825655861) (lf 3825655861)) (node (lf 1826967) (lf 7674638245168773726220) (lf 1826967) (lf 1826967))) (node (node (lf 5033517067) (lf 3522847) (lf 5033517067) (lf 5033517067)) (node (lf 26940786663461) (lf 17046683676) (lf 26940786663461) (lf 26940786663461)) (node (lf 614467) (lf 1004417077522071594) (lf 614467) (lf 614467)) (node (lf 1040479) (lf 6567779561946705330196) (lf 1040479) (lf 1040479))) (node (node (lf 26939175854089) (lf 3490135) (lf 26939175854089) (lf 26939175854089)) (node (lf 95119165653132) (lf 116560312827956) (lf 95119165653132) (lf 95119165653132)) (node (lf 7969930299079227113608) (lf 7674476113383164837896) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449944167) (lf 1071954578587369522) (lf 7449944167) (lf 7449944167))) (node (node (lf 954846693886673028) (lf 107214866432028) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3557187621) (lf 140746615840776) (lf 3557187621) (lf 3557187621)) (node (lf 12396576851988690042896) (lf 7674674271766769500168) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 17248690353) (lf 1153035864822644772) (lf 17248690353) (lf 17248690353)))) (node (node (node (lf 11074183301) (lf 9445881521099733975230) (lf 1153029269497610302) (lf 11074183301)) (node (lf 8191210140627843104918) (lf 86871619387416) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4228341787) (lf 127557510103144) (lf 4228341787) (lf 4228341787)) (node (lf 15101272277) (lf 882782500026875916) (lf 15101272277) (lf 15101272277))) (node (node (lf 42334217707533) (lf 3260715) (lf 42334217707533) (lf 42334217707533)) (node (lf 31339370061833) (lf 112160789856286) (lf 31339370061833) (lf 31339370061833)) (node (lf 125908377215173) (lf 936845485086998576) (lf 125908377215173) (lf 125908377215173)) (node (lf 9445746397716005191888) (lf 801730904363253796) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 97316511015049) (lf 3260771) (lf 97316511015049) (lf 97316511015049)) (node (lf 16040583339) (lf 7527172404258653405242) (lf 16040583339) (lf 16040583339)) (node (lf 1679437) (lf 765699906710355976) (lf 1679437) (lf 1679437)) (node (lf 7047028777) (lf 1044942876427747396) (lf 7047028777) (lf 7047028777))) (node (node (lf 10671562903) (lf 12080930868) (lf 10671562903) (lf 10671562903)) (node (lf 101716973740181) (lf 882782498349154316) (lf 101716973740181) (lf 101716973740181)) (node (lf 15101206729) (lf 936823496532164616) (lf 15101206729) (lf 15101206729)) (node (lf 9224480056519836713138) (lf 8560172046994641551398) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 13355835527) (lf 3350935) (lf 13355835527) (lf 13355835527)) (node (lf 417827) (lf 113259898847256) (lf 417827) (lf 417827)) (node (lf 1126004372998078618) (lf 1004417077119418404) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 104576584825608356753915930) (lf 882793497424855054) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 918813498284261508) (lf 3391803) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12550758539) (lf 13690830888) (lf 12550758539) (lf 12550758539)) (node (lf 13893181639) (lf 1044936275599712312) (lf 13893181639) (lf 13893181639)) (node (lf 1876163) (lf 1044926383753330726) (lf 1876163) (lf 1876163))) (node (node (lf 7674638256168252850312) (lf 3195253) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1369121227708629008) (lf 7822338331533634011208) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 121509793800333) (lf 8560027915313891016712) (lf 121509793800333) (lf 121509793800333)) (node (lf 1126030764498567338) (lf 7010510435711887654948) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 84122774184073) (lf 13691543628) (lf 84122774184073) (lf 84122774184073)) (node (lf 31339772796967) (lf 1004396184921784334) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327672045589) (lf 765699906978791436) (lf 64327672045589) (lf 64327672045589)) (node (lf 974903) (lf 1153025969620500522) (lf 974903) (lf 974903))))) (node (node (node (node (lf 1138823) (lf 8255332411) (lf 855780693471903792) (lf 1138823)) (node (lf 7969822190145161560200) (lf 837748699420753936) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 135801968418983) (lf 1004399483859370004) (lf 135801968418983) (lf 135801968418983)) (node (lf 974871) (lf 7674593209172499939340) (lf 974871) (lf 974871))) (node (node (lf 110511187370117) (lf 3424537) (lf 110511187370117) (lf 110511187370117)) (node (lf 8412526040113556504708) (lf 900819985864507420) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 140200551866551) (lf 1098994318696153126) (lf 140200551866551) (lf 140200551866551)) (node (lf 6241820749) (lf 738678309751390228) (lf 6241820749) (lf 6241820749))) (node (node (lf 13892722831) (lf 3359055) (lf 13892722831) (lf 13892722831)) (node (lf 3020201997) (lf 7822320301741961707564) (lf 3020201997) (lf 3020201997)) (node (lf 114912455614601) (lf 1071984269629177960) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315693605) (lf 936845490254381104) (lf 7315693605) (lf 7315693605))) (node (node (lf 83417800140907063963435012) (lf 3506559) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 133603213631667) (lf 828737104602660872) (lf 133603213631667) (lf 133603213631667)) (node (lf 8781650092016033906830) (lf 7010555456314998652936) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114718443) (lf 7674647265562168016932) (lf 17114718443) (lf 17114718443)))) (node (node (node (lf 2483134469) (lf 16779215068) (lf 1153025970157371442) (lf 2483134469)) (node (lf 6241361933) (lf 116557896908816) (lf 6241361933) (lf 6241361933)) (node (lf 3825639465) (lf 122606956314666) (lf 3825639465) (lf 3825639465)) (node (lf 9076798002143725928598) (lf 1153018271025725452) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 11476770955) (lf 3260709) (lf 11476770955) (lf 11476770955)) (node (lf 31339370061863) (lf 954875276826345500) (lf 31339370061863) (lf 31339370061863)) (node (lf 1613893) (lf 1071972721200316458) (lf 1613893) (lf 1613893)) (node (lf 2089183) (lf 8560036929110215540756) (lf 2089183) (lf 2089183))) (node (node (lf 44531361882121) (lf 3490139) (lf 44531361882121) (lf 44531361882121)) (node (lf 11879669903) (lf 109963377180726) (lf 11879669903) (lf 11879669903)) (node (lf 8560262142083443753096) (lf 720654014831771656) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040927463) (lf 882806692772347960) (lf 16040927463) (lf 16040927463))) (node (node (lf 954862087250813060) (lf 10940039198) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 64324987412517) (lf 116009215295500) (lf 64324987412517) (lf 64324987412517)) (node (lf 123709085573321) (lf 9002839845076273135624) (lf 123709085573321) (lf 123709085573321)) (node (lf 140753461969072) (lf 140748495093796) (lf 140753461969072) (lf 140753461969072)))) (node (node (node (lf 1105927) (lf 2105599) (lf 8781695118660283990078) (lf 1105927)) (node (lf 88521357598865) (lf 94568200896536) (lf 88521357598865) (lf 88521357598865)) (node (lf 8254873651) (lf 130856850292846) (lf 8254873651) (lf 8254873651)) (node (lf 15101272217) (lf 1153035863212032012) (lf 15101272217) (lf 15101272217))) (node (node (lf 81000834017446539126980612) (lf 3211569) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 89464347826477860678582308) (lf 139648580960286) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 125907840311429) (lf 122607358541872) (lf 125907840311429) (lf 125907840311429)) (node (lf 9445746397715736690848) (lf 936838893184614436) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 97316510998665) (lf 3342697) (lf 97316510998665) (lf 97316510998665)) (node (lf 16040386703) (lf 123158724870216) (lf 16040386703) (lf 16040386703)) (node (lf 44535388872717) (lf 855771899257929736) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108541542600) (lf 114359947591760) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 12282159251) (lf 13087719478) (lf 12282159251) (lf 12282159251)) (node (lf 134702322573461) (lf 1044951121422778380) (lf 134702322573461) (lf 134702322573461)) (node (lf 8265082710607389065360) (lf 1044909887589253128) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 7852564565) (lf 1153049059096592422) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1122313) (lf 3326217) (lf 1122313) (lf 1122313)) (node (lf 1466531) (lf 7822320290746845429784) (lf 1466531) (lf 1466531)) (node (lf 3959857197) (lf 122606553235492) (lf 3959857197) (lf 3959857197)) (node (lf 2056413) (lf 1098966279539032078) (lf 2056413) (lf 2056413))) (node (node (lf 918828891648401540) (lf 3277117) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 26941055131685) (lf 17046683688) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893165191) (lf 1071972722139840568) (lf 13893165191) (lf 13893165191)) (node (lf 1892547) (lf 140748629737510) (lf 1892547) (lf 1892547))) (node (node (lf 1812111379) (lf 3252619) (lf 1812111379) (lf 1812111379)) (node (lf 1450129) (lf 116010288668720) (lf 1450129) (lf 1450129)) (node (lf 990906280989769868) (lf 6494001586253917896712) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 13429720636300764741676) (lf 1153012775078117412) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 101715094462601) (lf 14228414548) (lf 101715094462601) (lf 101715094462601)) (node (lf 34638307680295) (lf 1004403881503293454) (lf 34638307680295) (lf 34638307680295)) (node (lf 102762974726248130400632852) (lf 855771899526365196) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114783975) (lf 1153029268155433002) (lf 17114783975) (lf 17114783975)))))) (node (node (node (node (node (lf 155653) (lf 7852466233) (lf 1071950177185398826) (lf 155653)) (node (lf 119307280490633) (lf 15033983072) (lf 119307280490633) (lf 119307280490633)) (node (lf 93696104730989123407757334) (lf 1044957718626762766) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9003002018649834406036) (lf 1098966279404814348) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 40134926016521) (lf 3293453) (lf 40134926016521) (lf 40134926016521)) (node (lf 88255274414894044227608610) (lf 327708) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 173726729928748) (lf 1004399485067329574) (lf 173726729928748) (lf 173726729928748)) (node (lf 1728715) (lf 8560036925811680657422) (lf 1728715) (lf 1728715))) (node (node (lf 43432789811215) (lf 3227973) (lf 43432789811215) (lf 43432789811215)) (node (lf 24741897609229) (lf 100067101294636) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729796874309) (lf 116011228299326) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990851) (lf 882798996190953514) (lf 1990851) (lf 1990851))) (node (node (lf 12013723795) (lf 3473785) (lf 12013723795) (lf 12013723795)) (node (lf 92487031319406406334308386) (lf 116009215262728) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 61028197556295) (lf 8560036922513145774088) (lf 61028197556295) (lf 61028197556295)) (node (lf 1648386740300103782) (lf 765702103854563364) (lf 1648386740300103782) (lf 1648386740300103782)))) (node (node (node (lf 1335435) (lf 17114816755) (lf 1153029268558086192) (lf 1335435)) (node (lf 3959660571) (lf 1008885487810969616) (lf 3959660571) (lf 3959660571)) (node (lf 9076653869361651925142) (lf 1004407180440879124) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2023641) (lf 7010528436916257636364) (lf 2023641) (lf 2023641))) (node (node (lf 900803497552822404) (lf 3391773) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 88859811120682653817520134) (lf 918836583665713180) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 17114325175) (lf 950357389318963242) (lf 17114325175) (lf 17114325175)) (node (lf 1843421) (lf 828750302298963988) (lf 1843421) (lf 1843421))) (node (node (lf 13892706439) (lf 3244369) (lf 13892706439) (lf 13892706439)) (node (lf 97318390292621) (lf 8265069181109560524844) (lf 97318390292621) (lf 97318390292621)) (node (lf 119310502109321) (lf 17181597804) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638241477) (lf 140749300826160) (lf 15638241477) (lf 15638241477))) (node (node (lf 117108257235091) (lf 878304192119652376) (lf 117108257235091) (lf 117108257235091)) (node (lf 8929061900174174208146) (lf 936823494854443016) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 53331750412361) (lf 8781442887394336833544) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040927409) (lf 9002839860469435924516) (lf 16040927409) (lf 16040927409)))) (node (node (node (lf 9463472261) (lf 14093884496544902529118) (lf 7674728341350577111096) (lf 9463472261)) (node (lf 10551960982613777399822) (lf 8265060158517142978576) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 101717040857240) (lf 116010826072120) (lf 101717040857240) (lf 101717040857240)) (node (lf 5973385241) (lf 828739304498331660) (lf 5973385241) (lf 5973385241))) (node (node (lf 11476885643) (lf 3227943) (lf 11476885643) (lf 11476885643)) (node (lf 57727112241161) (lf 1144001175226744862) (lf 57727112241161) (lf 57727112241161)) (node (lf 46734412128261) (lf 950357389721616432) (lf 46734412128261) (lf 46734412128261)) (node (lf 1585320401457348696) (lf 9002812830075578630164) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 10035389090457605750796) (lf 3440993) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 12819243151) (lf 139650191573046) (lf 12819243151) (lf 12819243151)) (node (lf 5302214667) (lf 8559928836122088685576) (lf 5302214667) (lf 5302214667)) (node (lf 16040911047) (lf 1098979474886524984) (lf 16040911047) (lf 16040911047))) (node (node (lf 3691192343) (lf 113260637044776) (lf 3691192343) (lf 3691192343)) (node (lf 31339638464533) (lf 950352989259120652) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027448465) (lf 8781505937789120135176) (lf 14027448465) (lf 14027448465)) (node (lf 7852679219) (lf 8560081975002093977638) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 4764852231) (lf 3219847) (lf 140753058496616) (lf 4764852231)) (node (lf 123156108132504) (lf 9371765728147973521432) (lf 123156108132504) (lf 123156108132504)) (node (lf 105015911276715) (lf 950352990869733412) (lf 105015911276715) (lf 105015911276715)) (node (lf 761883) (lf 738678309348737038) (lf 761883) (lf 761883))) (node (node (lf 112709673787531) (lf 3227955) (lf 112709673787531) (lf 112709673787531)) (node (lf 90068884532266470469812234) (lf 954862082686615592) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8412670172895966150788) (lf 950367285460631602) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 942183) (lf 140748495519780) (lf 942183) (lf 942183))) (node (node (lf 97317584773257) (lf 3309933) (lf 97317584773257) (lf 97317584773257)) (node (lf 1071961176731369614) (lf 139651667968076) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 100344827939109294114947084) (lf 1098966279136378888) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8255299691) (lf 1099005863165591656) (lf 8255299691) (lf 8255299691))) (node (node (lf 31337759301641) (lf 900827140340645946) (lf 31337759301641) (lf 31337759301641)) (node (lf 828761849185206420) (lf 140751649472524) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1745107) (lf 6493893502061884063756) (lf 1745107) (lf 1745107)) (node (lf 134706483601589) (lf 8560081977201117233194) (lf 134706483601589) (lf 134706483601589))))) (node (node (node (node (lf 155659) (lf 13872483031964266987576) (lf 7010591507102250238000) (lf 155659)) (node (lf 119309428072601) (lf 83572547584016) (lf 119309428072601) (lf 119309428072601)) (node (lf 135802102669491) (lf 116009215361044) (lf 135802102669491) (lf 135802102669491)) (node (lf 974937) (lf 6789140486433576091660) (lf 974937) (lf 974937))) (node (node (lf 79791760605864921497911300) (lf 3522833) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 99517413499013) (lf 918828887084204060) (lf 99517413499013) (lf 99517413499013)) (node (lf 1564735) (lf 1004407181648838694) (lf 1564735) (lf 1564735)) (node (lf 1663131) (lf 7010591488410552565774) (lf 1663131) (lf 1663131))) (node (node (lf 9731956875) (lf 3375433) (lf 9731956875) (lf 9731956875)) (node (lf 59926403964941) (lf 112161729380396) (lf 59926403964941) (lf 59926403964941)) (node (lf 99135754527527676485877828) (lf 1044951125180874820) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1876069) (lf 1071950180540858410) (lf 1876069) (lf 1876069))) (node (node (lf 46731190509587) (lf 3219847) (lf 46731190509587) (lf 46731190509587)) (node (lf 102816619602099) (lf 1004393985495842824) (lf 102816619602099) (lf 102816619602099)) (node (lf 100949364644900102929465358) (lf 6494019600652427411464) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1958123) (lf 7010555471708161441828) (lf 1958123) (lf 1958123)))) (node (node (node (lf 7158066364012550996100) (lf 16846250171) (lf 8781695110963702595632) (lf 7158066364012550996100)) (node (lf 10671579275) (lf 98965710602256) (lf 10671579275) (lf 10671579275)) (node (lf 1515577) (lf 116008409726996) (lf 1515577) (lf 1515577)) (node (lf 1728663) (lf 6567833600744187363340) (lf 1728663) (lf 1728663))) (node (node (lf 1006739467) (lf 3440927) (lf 1006739467) (lf 1006739467)) (node (lf 15503515783) (lf 13825064988) (lf 15503515783) (lf 15503515783)) (node (lf 1597507) (lf 1004407181917274154) (lf 1597507) (lf 1597507)) (node (lf 1826911) (lf 87970863218708) (lf 1826911) (lf 1826911))) (node (node (lf 9346855575561) (lf 3473749) (lf 9346855575561) (lf 9346855575561)) (node (lf 96768634470564) (lf 109963242962996) (lf 96768634470564) (lf 96768634470564)) (node (lf 128107132035209) (lf 6493884492663606050824) (lf 128107132035209) (lf 128107132035209)) (node (lf 15369543845) (lf 936846589766008882) (lf 15369543845) (lf 15369543845))) (node (node (lf 117110136316053) (lf 13087473688) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339638579237) (lf 1044957718224109576) (lf 31339638579237) (lf 31339638579237)) (node (lf 44535388905489) (lf 8560090965708674318344) (lf 44535388905489) (lf 44535388905489)) (node (lf 17248886993) (lf 882795694166409252) (lf 17248886993) (lf 17248886993)))) (node (node (node (lf 10000375941) (lf 141304358953199) (lf 936849884811231288) (lf 10000375941)) (node (lf 88521357615247) (lf 837753097467166744) (lf 88521357615247) (lf 88521357615247)) (node (lf 1531963) (lf 116011631378500) (lf 1531963) (lf 1531963)) (node (lf 729161) (lf 8560145011103226118156) (lf 729161) (lf 729161))) (node (node (lf 15944059559941) (lf 3162411) (lf 15944059559941) (lf 15944059559941)) (node (lf 31338833158153) (lf 100066161770526) (lf 31338833158153) (lf 31338833158153)) (node (lf 117111747322053) (lf 1004407182319927344) (lf 117111747322053) (lf 117111747322053)) (node (lf 123709622460577) (lf 747687708834709540) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 88520417992845) (lf 3539297) (lf 88520417992845) (lf 88520417992845)) (node (lf 11476983951) (lf 116560715481146) (lf 11476983951) (lf 11476983951)) (node (lf 15772278987) (lf 8559955857719852957704) (lf 15772278987) (lf 15772278987)) (node (lf 9076870068535266164902) (lf 1071961175657136190) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3691241495) (lf 11543273516) (lf 3691241495) (lf 3691241495)) (node (lf 7852171285) (lf 950357387305697292) (lf 7852171285) (lf 7852171285)) (node (lf 15101206733) (lf 882780301003620360) (lf 15101206733) (lf 15101206733)) (node (lf 16443662515) (lf 8560118003799113007142) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 13355786375) (lf 3285391) (lf 13355786375) (lf 13355786375)) (node (lf 303139) (lf 7822257240352062128152) (lf 303139) (lf 303139)) (node (lf 138001260109995) (lf 1004403882979688484) (lf 138001260109995) (lf 138001260109995)) (node (lf 1007691) (lf 801728704132038670) (lf 1007691) (lf 1007691))) (node (node (lf 112711552868493) (lf 3424567) (lf 112711552868493) (lf 112711552868493)) (node (lf 15772000427) (lf 927843783054671912) (lf 15772000427) (lf 15772000427)) (node (lf 4899528711) (lf 1004407182856798264) (lf 4899528711) (lf 4899528711)) (node (lf 1892581) (lf 828753601639153702) (lf 1892581) (lf 1892581))) (node (node (lf 7674566190327676371080) (lf 3342703) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 26941055115281) (lf 123159530176596) (lf 26941055115281) (lf 26941055115281)) (node (lf 112713566560397) (lf 6493992579054663139336) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943787) (lf 6272640672762163413028) (lf 16040943787) (lf 16040943787))) (node (node (lf 10330573028832560988180) (lf 13423108168) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1098979476296204436) (lf 1004392886386851854) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1744981) (lf 666609717912698892) (lf 1744981) (lf 1744981)) (node (lf 1103514964915290292) (lf 1153019372550635562) (lf 1103514964915290292) (lf 1103514964915290292))))) (node (node (node (node (lf 1204357) (lf 8523833459) (lf 1153022671488221232) (lf 1204357)) (node (lf 7969822190145161576596) (lf 900799095143366672) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 135802102669479) (lf 1004393986301149204) (lf 135802102669479) (lf 135802102669479)) (node (lf 778311) (lf 738667311950757900) (lf 778311) (lf 778311))) (node (node (lf 110511187370119) (lf 3293461) (lf 110511187370119) (lf 110511187370119)) (node (lf 1026919682631049378) (lf 12080021532) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 69823216672799) (lf 1044957720237375526) (lf 69823216672799) (lf 69823216672799)) (node (lf 6510321749) (lf 1153029266276384782) (lf 6510321749) (lf 6510321749))) (node (node (lf 113809185431687) (lf 3375437) (lf 113809185431687) (lf 113809185431687)) (node (lf 3288702989) (lf 139649520484396) (lf 3288702989) (lf 3288702989)) (node (lf 99135754527527676485861384) (lf 116012436258896) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047258149) (lf 828759099197292592) (lf 7047258149) (lf 7047258149))) (node (node (lf 46732801155093) (lf 3408255) (lf 46732801155093) (lf 46732801155093)) (node (lf 133603213615283) (lf 950357387037261832) (lf 133603213615283) (lf 133603213615283)) (node (lf 8191291231262545068174) (lf 8560054936911655288840) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17114718415) (lf 792723701618835492) (lf 17114718415) (lf 17114718415)))) (node (node (node (lf 2483101701) (lf 17181917428) (lf 7674674294856513683506) (lf 2483101701)) (node (lf 837756402512576650) (lf 109960827043856) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 31339772715033) (lf 116009618112550) (lf 31339772715033) (lf 31339772715033)) (node (lf 2023623) (lf 8560081960708442816524) (lf 2023623) (lf 2023623))) (node (node (lf 80396297311661228071944203) (lf 3178789) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 31338833174565) (lf 918844280247222300) (lf 31338833174565) (lf 31338833174565)) (node (lf 1614019) (lf 1044951123436044330) (lf 1614019) (lf 1614019)) (node (lf 778271) (lf 6789140490831622602772) (lf 778271) (lf 778271))) (node (node (lf 44531361898505) (lf 3359067) (lf 44531361898505) (lf 44531361898505)) (node (lf 96768634421388) (lf 123157382692916) (lf 96768634421388) (lf 96768634421388)) (node (lf 8560226109437932765320) (lf 8559919828922833928200) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7047274535) (lf 1098976176351641650) (lf 7047274535) (lf 7047274535))) (node (node (lf 954862087250813074) (lf 1335324) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 3557187605) (lf 140752454746120) (lf 3557187605) (lf 3557187605)) (node (lf 114912858317001) (lf 8560117987306438590472) (lf 114912858317001) (lf 114912858317001)) (node (lf 140753462165712) (lf 1044925280752042020) (lf 140753462165712) (lf 140753462165712)))) (node (node (node (lf 13221666949) (lf 9445881521099197104318) (lf 936853183346114622) (lf 13221666949)) (node (lf 8191210140627843104910) (lf 837753097467265048) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8254906427) (lf 127558315409512) (lf 8254906427) (lf 8254906427)) (node (lf 14564368585) (lf 1153029266142167052) (lf 14564368585) (lf 14564368585))) (node (node (lf 42334217805837) (lf 3309867) (lf 42334217805837) (lf 42334217805837)) (node (lf 57728186064937) (lf 113260301500446) (lf 57728186064937) (lf 57728186064937)) (node (lf 117111478853765) (lf 1004417077924724784) (lf 117111478853765) (lf 117111478853765)) (node (lf 8302034753247350751392) (lf 828752502127525924) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 114908697059465) (lf 3309923) (lf 114908697059465) (lf 114908697059465)) (node (lf 16040419471) (lf 112163608428616) (lf 16040419471) (lf 16040419471)) (node (lf 59928551710789) (lf 792721504474628104) (lf 59928551710789) (lf 59928551710789)) (node (lf 13282128667113555558440) (lf 107762877825092) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10268893319) (lf 12080144436) (lf 10268893319) (lf 10268893319)) (node (lf 134702591025331) (lf 950367282910494732) (lf 134702591025331) (lf 134702591025331)) (node (lf 123709085524113) (lf 8781587002582412951560) (lf 123709085524113) (lf 123709085524113)) (node (lf 2007157) (lf 1153029267886997542) (lf 2007157) (lf 2007157)))) (node (node (node (lf 11208417415) (lf 3547567) (lf 11208417415) (lf 11208417415)) (node (lf 1351843) (lf 116558433779736) (lf 1351843) (lf 1351843)) (node (lf 1126004372998013082) (lf 1044951123033391140) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1827037) (lf 936836692953399310) (lf 1827037) (lf 1827037))) (node (node (lf 7527046280383705464964) (lf 3178813) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 15772115115) (lf 13825065000) (lf 15772115115) (lf 15772115115)) (node (lf 15503794375) (lf 1044951124375568440) (lf 15503794375) (lf 15503794375)) (node (lf 1876131) (lf 91270203408422) (lf 1876131) (lf 1876131))) (node (node (lf 7674638256168252833928) (lf 3228021) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 167129056116752) (lf 8265096218100487585864) (lf 167129056116752) (lf 167129056116752)) (node (lf 990906280989769924) (lf 738665112927502344) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1639370194860933164) (lf 7674593222366639472676) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 101715094462613) (lf 13691805772) (lf 101715094462613) (lf 101715094462613)) (node (lf 65424767508531) (lf 950356287928270862) (lf 65424767508531) (lf 65424767508531)) (node (lf 64327135043605) (lf 792721504743063564) (lf 64327135043605) (lf 64327135043605)) (node (lf 8523800631) (lf 7674728333653995716650) (lf 8523800631) (lf 8523800631))))) (node (node (node (node (lf 1204359) (lf 2089211) (lf 7674728336952530599984) (lf 1204359)) (node (lf 1269787) (lf 9664004112) (lf 1269787) (lf 1269787)) (node (lf 105015642742935) (lf 950357387842568212) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038938879508502) (lf 8560036924712169029644) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 110511187435657) (lf 3473689) (lf 110511187435657) (lf 110511187435657)) (node (lf 1368103) (lf 918834384642424860) (lf 1368103) (lf 1368103)) (node (lf 12819325087) (lf 1099000915765919782) (lf 12819325087) (lf 12819325087)) (node (lf 6241820701) (lf 747685509006147604) (lf 6241820701) (lf 6241820701))) (node (node (lf 10671480971) (lf 3408207) (lf 10671480971) (lf 10671480971)) (node (lf 7315234853) (lf 8265042159511796252716) (lf 7315234853) (lf 7315234853)) (node (lf 128106595147913) (lf 140753058463827) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852564549) (lf 1044931881311469616) (lf 7852564549) (lf 7852564549))) (node (node (lf 83418980840614172431630340) (lf 3539327) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 133602945163411) (lf 1004403881100640264) (lf 133602945163411) (lf 133602945163411)) (node (lf 1712209) (lf 7231916385199915925512) (lf 1712209) (lf 1712209)) (node (lf 17114718439) (lf 9002812838871671652388) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 4630618117) (lf 17181868252) (lf 1044932977333436466) (lf 4630618117)) (node (lf 10478164980977407000588) (lf 123154966773776) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 3825639449) (lf 116010289201200) (lf 3825639449) (lf 3825639449)) (node (lf 1777753) (lf 7010591487311040937996) (lf 1777753) (lf 1777753))) (node (node (lf 13624254603) (lf 3309861) (lf 13624254603) (lf 13624254603)) (node (lf 26940786663433) (lf 1008922871206674460) (lf 26940786663433) (lf 26940786663433)) (node (lf 46734412161093) (lf 1071979318270083114) (lf 46734412161093) (lf 46734412161093)) (node (lf 1826975) (lf 1153014973027663892) (lf 1826975) (lf 1826975))) (node (node (lf 44533509398541) (lf 3539291) (lf 44533509398541) (lf 44533509398541)) (node (lf 16040468651) (lf 112162400469046) (lf 16040468651) (lf 16040468651)) (node (lf 1663051) (lf 6124958618387998687240) (lf 1663051) (lf 1663051)) (node (lf 16577798375) (lf 936849888300892216) (lf 16577798375) (lf 16577798375))) (node (node (lf 1237015) (lf 13087522846) (lf 1237015) (lf 1237015)) (node (lf 64324987412501) (lf 122606285062156) (lf 64324987412501) (lf 64324987412501)) (node (lf 14027448521) (lf 1153022668803866632) (lf 14027448521) (lf 14027448521)) (node (lf 1153052362061512880) (lf 6789194543922755797030) (lf 1153052362061512880) (lf 1153052362061512880)))) (node (node (node (lf 1006706695) (lf 17249067233) (lf 8560226106682844512324) (lf 1006706695)) (node (lf 123705863954585) (lf 98966247473176) (lf 123705863954585) (lf 123705863954585)) (node (lf 3959775259) (lf 134155385176180) (lf 3959775259) (lf 3959775259)) (node (lf 14564270233) (lf 1044912086612508684) (lf 14564270233) (lf 14564270233))) (node (node (lf 81000834017453136398098442) (lf 3244337) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1400875) (lf 11543085096) (lf 1400875) (lf 1400875)) (node (lf 125908377182341) (lf 1071979318672736304) (lf 125908377182341) (lf 125908377182341)) (node (lf 843877) (lf 1044925284241702948) (lf 843877) (lf 843877))) (node (node (lf 114908697043081) (lf 3178861) (lf 114908697043081) (lf 114908697043081)) (node (lf 16040583311) (lf 139651399532616) (lf 16040583311) (lf 16040583311)) (node (lf 59928820162573) (lf 936836692550746120) (lf 59928820162573) (lf 59928820162573)) (node (lf 1925227) (lf 1098992669026058320) (lf 1925227) (lf 1925227))) (node (node (lf 10671546503) (lf 12482723875) (lf 10671546503) (lf 10671546503)) (node (lf 101716973625493) (lf 116007872856076) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728595) (lf 9003056017858387312648) (lf 1728595) (lf 1728595)) (node (lf 7852433461) (lf 140748629311526) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 40133315338247) (lf 3358987) (lf 40133315338247) (lf 40133315338247)) (node (lf 1351717) (lf 8265096191712208519192) (lf 1351717) (lf 1351717)) (node (lf 3959857181) (lf 1071979317867429924) (lf 3959857181) (lf 3959857181)) (node (lf 1810587) (lf 140748226936846) (lf 1810587) (lf 1810587))) (node (node (lf 1171471) (lf 3350935) (lf 1171471) (lf 1171471)) (node (lf 3288703019) (lf 954873077803057192) (lf 3288703019) (lf 3288703019)) (node (lf 15503777927) (lf 1071979319209607224) (lf 15503777927) (lf 15503777927)) (node (lf 1892515) (lf 792727003643379754) (lf 1892515) (lf 1892515))) (node (node (lf 3422724115) (lf 3375481) (lf 3422724115) (lf 3422724115)) (node (lf 11879686289) (lf 630578720192692232) (lf 11879686289) (lf 11879686289)) (node (lf 990904631520952460) (lf 6567788562548890320904) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1639370194458083372) (lf 6494019616045590200356) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 88520954912905) (lf 14228676692) (lf 88520954912905) (lf 88520954912905)) (node (lf 93694038668630720082395158) (lf 1004407180038225934) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 121510330671253) (lf 882793497290637324) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114783927) (lf 8560226092389193351210) (lf 17114783927) (lf 17114783927)))))) (node (node (node (node (node (lf 548869) (lf 1693418338862825560) (lf 1098971775352274986) (lf 548869)) (node (lf 119309428007061) (lf 17046986878) (lf 119309428007061) (lf 119309428007061)) (node (lf 105015777091763) (lf 116008007073806) (lf 105015777091763) (lf 105015777091763)) (node (lf 9002984002601856041108) (lf 140748226920460) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 40134926082057) (lf 3326223) (lf 40134926082057) (lf 40134926082057)) (node (lf 88255274378863047984037892) (lf 810742494416699420) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 173726729928732) (lf 950357389050527782) (lf 173726729928732) (lf 173726729928732)) (node (lf 2056403) (lf 765690009226657806) (lf 2056403) (lf 2056403))) (node (node (lf 43432789794827) (lf 3260741) (lf 43432789794827) (lf 43432789794827)) (node (lf 59926403964965) (lf 102266124582956) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535120437257) (lf 122608298065982) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990819) (lf 936842191719497770) (lf 1990819) (lf 1990819))) (node (node (lf 12013756563) (lf 3506553) (lf 12013756563) (lf 12013756563)) (node (lf 92487031301390908245950482) (lf 950349690455752712) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 61028197556239) (lf 747672312182259720) (lf 61028197556239) (lf 61028197556239)) (node (lf 1648378493627318350) (lf 8781415881189735350308) (lf 1648378493627318350) (lf 1648378493627318350)))) (node (node (node (lf 1597579) (lf 17114816747) (lf 936845486764720176) (lf 1597579)) (node (lf 3959676955) (lf 1143993478645350416) (lf 3959676955) (lf 3959676955)) (node (lf 9076626847213796245654) (lf 950367283447365652) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777815) (lf 7674611223571009454092) (lf 1777815) (lf 1777815))) (node (node (lf 900803498022609030) (lf 3440925) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 10847144912192639614982) (lf 954865381221548060) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 140200551833759) (lf 950360687853895722) (lf 140200551833759) (lf 140200551833759)) (node (lf 14832804045) (lf 855771900063236116) (lf 14832804045) (lf 14832804045))) (node (node (lf 13892837519) (lf 3375445) (lf 13892837519) (lf 13892837519)) (node (lf 95119232770189) (lf 100067638165556) (lf 95119232770189) (lf 95119232770189)) (node (lf 128106595131529) (lf 5239505895649074839560) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241445) (lf 828760198708920370) (lf 15638241445) (lf 15638241445))) (node (node (lf 117110136283283) (lf 10200834072) (lf 117110136283283) (lf 117110136283283)) (node (lf 8929061901273685835922) (lf 950373879711924232) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 44535523123217) (lf 1153018270757289992) (lf 44535523123217) (lf 44535523123217)) (node (lf 17248936145) (lf 1153022670682914852) (lf 17248936145) (lf 17248936145)))) (node (node (node (lf 10000343173) (lf 14093884496544902398014) (lf 882806689282687032) (lf 10000343173)) (node (lf 10551960982613777367054) (lf 83565568294936) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 101717040857240) (lf 122607895838776) (lf 101717040857240) (lf 101717040857240)) (node (lf 6510288969) (lf 8781478918390379118604) (lf 6510288969) (lf 6510288969))) (node (node (lf 13624500363) (lf 3260711) (lf 13624500363) (lf 13624500363)) (node (lf 31339370061861) (lf 94568603549726) (lf 31339370061861) (lf 31339370061861)) (node (lf 97926681079912863791333380) (lf 1004400585250062384) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457348688) (lf 7674674278363839266836) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 10035389090457605750792) (lf 3473761) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 16040583345) (lf 109963645616186) (lf 16040583345) (lf 16040583345)) (node (lf 13893214411) (lf 1152999579059339272) (lf 13893214411) (lf 13893214411)) (node (lf 16040911015) (lf 140749837697080) (lf 16040911015) (lf 16040911015))) (node (node (lf 2080563219) (lf 139651063988264) (lf 2080563219) (lf 2080563219)) (node (lf 64325255864357) (lf 792710505801580556) (lf 64325255864357) (lf 64325255864357)) (node (lf 123709085556937) (lf 1153025967338799112) (lf 123709085556937) (lf 123709085556937)) (node (lf 8255332403) (lf 1153018272770555942) (lf 8255332403) (lf 8255332403)))) (node (node (node (lf 9597689991) (lf 3227907) (lf 140753461166188) (lf 9597689991)) (node (lf 123156108132496) (lf 102264782405656) (lf 123156108132496) (lf 123156108132496)) (node (lf 105015911211163) (lf 1004396186398179364) (lf 105015911211163) (lf 105015911211163)) (node (lf 680011) (lf 747685508603494414) (lf 680011) (lf 680011))) (node (node (lf 112711552835723) (lf 3277107) (lf 112711552835723) (lf 112711552835723)) (node (lf 10994736881380117200906) (lf 837769590141796392) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1630279) (lf 1044951123972915250) (lf 1630279) (lf 1630279)) (node (lf 942187) (lf 765703206855852070) (lf 942187) (lf 942187))) (node (node (lf 114909770817673) (lf 3342701) (lf 114909770817673) (lf 114909770817673)) (node (lf 1071961176731336846) (lf 116562057658446) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 100344827939109294114897932) (lf 140748226887688) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449960523) (lf 17181180012) (lf 7449960523) (lf 7449960523))) (node (node (lf 31337759285257) (lf 918841538850160698) (lf 31337759285257) (lf 31337759285257)) (node (lf 1098979476296319140) (lf 950340894765252622) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1728707) (lf 6789041407241773760524) (lf 1728707) (lf 1728707)) (node (lf 16443547861) (lf 792727000153718826) (lf 16443547861) (lf 16443547861))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1693418338057388088) (lf 7674674293757002055728) (lf 77978150488493595035746308)) (node (lf 119309428007049) (lf 7822104113566684741648) (lf 119309428007049) (lf 119309428007049)) (node (lf 105015777091751) (lf 122606285127700) (lf 105015777091751) (lf 105015777091751)) (node (lf 729111) (lf 7010501415318493364236) (lf 729111) (lf 729111))) (node (node (lf 79791760605869319544422404) (lf 3178773) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 125906229502117) (lf 927836086473162780) (lf 125906229502117) (lf 125906229502117)) (node (lf 34638576148511) (lf 950367284655325222) (lf 34638576148511) (lf 34638576148511)) (node (lf 2056347) (lf 7674674275065304383502) (lf 2056347) (lf 2056347))) (node (node (lf 113809185431691) (lf 3408201) (lf 113809185431691) (lf 113809185431691)) (node (lf 3288703013) (lf 113261241024556) (lf 3288703013) (lf 3288703013)) (node (lf 99135164195684672269221896) (lf 116011630952516) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7315726437) (lf 1098971778305130538) (lf 7315726437) (lf 7315726437))) (node (node (lf 29139004497941) (lf 3416479) (lf 29139004497941) (lf 29139004497941)) (node (lf 100617462112403) (lf 950352988990685192) (lf 100617462112403) (lf 100617462112403)) (node (lf 100949364644900102929432590) (lf 6789167505832317108232) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17114718439) (lf 7231916400593078714404) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 1089541) (lf 17249034485) (lf 1153049059767681072) (lf 1089541)) (node (lf 12550660251) (lf 7527082309176361648144) (lf 12550660251) (lf 12550660251)) (node (lf 31339772813353) (lf 122605479493652) (lf 31339772813353) (lf 31339772813353)) (node (lf 1827015) (lf 6789194529629104635916) (lf 1827015) (lf 1827015))) (node (node (lf 2885787659) (lf 3473695) (lf 2885787659) (lf 2885787659)) (node (lf 127005875298439) (lf 14227767324) (lf 127005875298439) (lf 127005875298439)) (node (lf 565315) (lf 950367284923760682) (lf 565315) (lf 565315)) (node (lf 794719) (lf 1098966279941685268) (lf 794719) (lf 794719))) (node (node (lf 26939175854093) (lf 3359063) (lf 26939175854093) (lf 26939175854093)) (node (lf 792728653582860428) (lf 112162266251316) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 128107668906121) (lf 6789032397843495747592) (lf 128107668906121) (lf 128107668906121)) (node (lf 1099005867796758692) (lf 1044932980823097394) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 117110136283269) (lf 107212987154460) (lf 117110136283269) (lf 117110136283269)) (node (lf 31339638579221) (lf 116007604420616) (lf 31339638579221) (lf 31339638579221)) (node (lf 53331750395921) (lf 801715507710803976) (lf 53331750395921) (lf 53331750395921)) (node (lf 17248886961) (lf 1153029267752779812) (lf 17248886961) (lf 17248886961)))) (node (node (node (lf 11074117765) (lf 141304358953151) (lf 140749837271096) (lf 11074117765)) (node (lf 105014166282395) (lf 10200776728) (lf 105014166282395) (lf 105014166282395)) (node (lf 4228341811) (lf 116012436684880) (lf 4228341811) (lf 4228341811)) (node (lf 5973286937) (lf 855760902262603788) (lf 5973286937) (lf 5973286937))) (node (node (lf 24740957921293) (lf 3195179) (lf 24740957921293) (lf 24740957921293)) (node (lf 57728185999397) (lf 102265185058846) (lf 57728185999397) (lf 57728185999397)) (node (lf 125907840344261) (lf 950367285326413872) (lf 125907840344261) (lf 125907840344261)) (node (lf 141302345441441) (lf 765702107344224292) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 97316511015053) (lf 3162467) (lf 97316511015053) (lf 97316511015053)) (node (lf 16040419495) (lf 123157785346106) (lf 16040419495) (lf 16040419495)) (node (lf 13893197963) (lf 738678308946083848) (lf 13893197963) (lf 13893197963)) (node (lf 1908841) (lf 1098982773421408318) (lf 1908841) (lf 1908841))) (node (node (lf 3691175943) (lf 13087637548) (lf 3691175943) (lf 3691175943)) (node (lf 64324987297813) (lf 950360685840629772) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709085556881) (lf 1153029265873731592) (lf 123709085556881) (lf 123709085556881)) (node (lf 16577880243) (lf 828753598149492774) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 10134610055) (lf 3293443) (lf 10134610055) (lf 10134610055)) (node (lf 319523) (lf 109961363914776) (lf 319523) (lf 319523)) (node (lf 855786745484361882) (lf 1004407181514620964) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 614427) (lf 828750301896310798) (lf 614427) (lf 614427))) (node (node (lf 112711552835717) (lf 3506487) (lf 112711552835717) (lf 112711552835717)) (node (lf 102815948431499) (lf 1144016568389681192) (lf 102815948431499) (lf 102815948431499)) (node (lf 5302181895) (lf 950367285863284792) (lf 5302181895) (lf 5302181895)) (node (lf 1925349) (lf 882796797167697958) (lf 1925349) (lf 1925349))) (node (node (lf 7674638247921714299016) (lf 3482023) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1369121227708629008) (lf 139652204838996) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 114912724033677) (lf 6789140484234552836104) (lf 114912724033677) (lf 114912724033677)) (node (lf 16846250155) (lf 6494001601647080685604) (lf 16846250155) (lf 16846250155))) (node (node (lf 10330573028832560988168) (lf 13423370312) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1499191) (lf 950350790370050062) (lf 1499191) (lf 1499191)) (node (lf 48933972254741) (lf 738678309214519308) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023543) (lf 828755797172748330) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 1335429) (lf 8523833451) (lf 7231979457584931782704) (lf 1335429)) (node (lf 7969822186296669536392) (lf 918813493921284112) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105015642841255) (lf 950352989795991572) (lf 105015642841255) (lf 105015642841255)) (node (lf 974919) (lf 1153011673955860492) (lf 974919) (lf 974919))) (node (node (lf 84122371432581) (lf 3375385) (lf 84122371432581) (lf 84122371432581)) (node (lf 1026915284114751620) (lf 837769590141796380) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12819325111) (lf 116009617686566) (lf 12819325111) (lf 12819325111)) (node (lf 6510321741) (lf 1153049057485979662) (lf 6510321741) (lf 6510321741))) (node (node (lf 10671497359) (lf 3391821) (lf 10671497359) (lf 10671497359)) (node (lf 7315267629) (lf 7527172396562072010796) (lf 7315267629) (lf 7315267629)) (node (lf 128106595147973) (lf 127557509677160) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852630117) (lf 855780696961564720) (lf 7852630117) (lf 7852630117))) (node (node (lf 46731190509573) (lf 3441023) (lf 46731190509573) (lf 46731190509573)) (node (lf 133602810945683) (lf 828737103797354504) (lf 133602810945683) (lf 133602810945683)) (node (lf 8781650092566125297806) (lf 765686710691774472) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2089199) (lf 1153018272636338212) (lf 2089199) (lf 2089199)))) (node (node (node (lf 4630585349) (lf 140754267570396) (lf 828760195219259442) (lf 4630585349)) (node (lf 1946378261) (lf 112159850332176) (lf 1946378261) (lf 1946378261)) (node (lf 3825655849) (lf 122606687879206) (lf 3825655849) (lf 3825655849)) (node (lf 1630359) (lf 792710507479302156) (lf 1630359) (lf 1630359))) (node (node (lf 9597722763) (lf 3195173) (lf 9597722763) (lf 9597722763)) (node (lf 22542605918217) (lf 954873077803057180) (lf 22542605918217) (lf 22542605918217)) (node (lf 1630403) (lf 1044957720505810986) (lf 1630403) (lf 1630403)) (node (lf 1843423) (lf 7674584206371291693076) (lf 1843423) (lf 1843423))) (node (node (lf 44533509398543) (lf 3391835) (lf 44533509398543) (lf 44533509398543)) (node (lf 11879669927) (lf 139650057355316) (lf 11879669927) (lf 11879669927)) (node (lf 8560262138234951729288) (lf 630578721870413832) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449927719) (lf 140749435043890) (lf 7449927719) (lf 7449927719))) (node (node (lf 7822230218758660702340) (lf 1597468) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 7852171315) (lf 1004380791624548364) (lf 7852171315) (lf 7852171315)) (node (lf 14027448525) (lf 828737105475076104) (lf 14027448525) (lf 14027448525)) (node (lf 140753462165680) (lf 1153049058962374692) (lf 140753462165680) (lf 140753462165680)))) (node (node (node (lf 13221798021) (lf 9445881518900173848766) (lf 1153035866567475262) (lf 13221798021)) (node (lf 8191210140627843072142) (lf 10200875032) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 3959840811) (lf 14161281132) (lf 3959840811) (lf 3959840811)) (node (lf 14564368537) (lf 8560226075896518934540) (lf 14564368537) (lf 14564368537))) (node (node (lf 80999653353768227677749252) (lf 3326251) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 57727649128457) (lf 116558836432926) (lf 57727649128457) (lf 57727649128457)) (node (lf 125908377247941) (lf 1044957720908464176) (lf 125908377247941) (lf 125908377247941)) (node (lf 9445746397716005191840) (lf 855774099891798052) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 114909770817679) (lf 3342691) (lf 114909770817679) (lf 114909770817679)) (node (lf 12819161231) (lf 113263120072776) (lf 12819161231) (lf 12819161231)) (node (lf 42336231399437) (lf 801728703729385480) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638257865) (lf 140750643003460) (lf 15638257865) (lf 15638257865))) (node (node (lf 12282175639) (lf 13087703092) (lf 12282175639) (lf 12282175639)) (node (lf 99517816152213) (lf 950373879980359692) (lf 99517816152213) (lf 99517816152213)) (node (lf 14027399313) (lf 9002947931467330224136) (lf 14027399313) (lf 14027399313)) (node (lf 7852679253) (lf 1044926380263669798) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 13356032135) (lf 3383707) (lf 13356032135) (lf 13356032135)) (node (lf 1368227) (lf 123155503644696) (lf 1368227) (lf 1368227)) (node (lf 1126002723126591642) (lf 1044957720103157796) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1810643) (lf 1044923084010487822) (lf 1810643) (lf 1810643))) (node (node (lf 918828891648401546) (lf 3195197) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 8633913990596238000266) (lf 14227767336) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13490512007) (lf 1044957721445335096) (lf 13490512007) (lf 13490512007)) (node (lf 1925351) (lf 1071947981517602854) (lf 1925351) (lf 1925351))) (node (node (lf 1204243) (lf 3277173) (lf 1204243) (lf 1204243)) (node (lf 11879686289) (lf 8265096221399022469198) (lf 11879686289) (lf 11879686289)) (node (lf 8117504253868195217548) (lf 1153011673687425032) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13429720636300764741676) (lf 8560036937906308562980) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 88520954929289) (lf 13825761358) (lf 88520954929289) (lf 88520954929289)) (node (lf 34638441930791) (lf 1004399483456716814) (lf 34638441930791) (lf 34638441930791)) (node (lf 102762974726248130400632900) (lf 801728703997820940) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114783987) (lf 8560172049193664806954) (lf 17114783987) (lf 17114783987))))) (node (node (node (node (lf 1335431) (lf 2056435) (lf 8560172052492199690288) (lf 1335431)) (node (lf 2080612379) (lf 900799095143464976) (lf 2080612379) (lf 2080612379)) (node (lf 135802505322663) (lf 950360686377500692) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777875) (lf 1153012773467504652) (lf 1777875) (lf 1777875))) (node (node (lf 684626317392527492) (lf 3490073) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 10846928731713944436742) (lf 1144014369366392860) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 17114325179) (lf 140752454991910) (lf 17114325179) (lf 17114325179)) (node (lf 6241755165) (lf 765699907515662356) (lf 6241755165) (lf 6241755165))) (node (node (lf 113810124955787) (lf 3440975) (lf 113810124955787) (lf 113810124955787)) (node (lf 59926403915789) (lf 7600977387255553949740) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107132035269) (lf 130856044576876) (lf 128107132035269) (lf 128107132035269)) (node (lf 7852564517) (lf 96767761547312) (lf 7852564517) (lf 7852564517))) (node (node (lf 83418980840616371454885892) (lf 1597475) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 6863008549520194945170) (lf 950363984107126792) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 44535523156041) (lf 7674638242969750470664) (lf 44535523156041) (lf 44535523156041)) (node (lf 17114718415) (lf 7674674287159932289060) (lf 17114718415) (lf 17114718415)))) (node (node (node (lf 2483200005) (lf 2089087) (lf 7231979461982978293816) (lf 2483200005)) (node (lf 1302559) (lf 139647641436176) (lf 1302559) (lf 1302559)) (node (lf 3825541145) (lf 122607358967856) (lf 3825541145) (lf 3825541145)) (node (lf 6510288981) (lf 7231952416195958210572) (lf 6510288981) (lf 6510288981))) (node (node (lf 10403045515) (lf 3326245) (lf 10403045515) (lf 10403045515)) (node (lf 57727649128487) (lf 819741997224230942) (lf 57727649128487) (lf 57727649128487)) (node (lf 55530505183301) (lf 1098994318964588586) (lf 55530505183301) (lf 55530505183301)) (node (lf 1843297) (lf 792714905525813268) (lf 1843297) (lf 1843297))) (node (node (lf 44533509398537) (lf 3318163) (lf 44533509398537) (lf 44533509398537)) (node (lf 12819243175) (lf 113261912113206) (lf 12819243175) (lf 12819243175)) (node (lf 5302231115) (lf 6493893499862860808200) (lf 5302231115) (lf 5302231115)) (node (lf 15638257863) (lf 1044936279357980728) (lf 15638257863) (lf 15638257863))) (node (node (lf 1677910035) (lf 327715) (lf 1677910035) (lf 1677910035)) (node (lf 3825639461) (lf 1004392886252634124) (lf 3825639461) (lf 3825639461)) (node (lf 114912858284177) (lf 7231979435594699227144) (lf 114912858284177) (lf 114912858284177)) (node (lf 140753059315888) (lf 7010555472807673069606) (lf 140753059315888) (lf 140753059315888)))) (node (node (node (lf 2617319431) (lf 17249067233) (lf 1153035866970128452) (lf 2617319431)) (node (lf 123705863954577) (lf 100065759117336) (lf 123705863954577) (lf 123705863954577)) (node (lf 8254873643) (lf 17181696160) (lf 8254873643) (lf 8254873643)) (node (lf 1008925627771322520) (lf 1153049057351761932) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 81000834017453136196747268) (lf 3309873) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 10994520700901422022666) (lf 918828887084204072) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 7822338331541218279556) (lf 1099000916437008432) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 876645) (lf 90170691780644) (lf 876645) (lf 876645))) (node (node (lf 97317584773261) (lf 3195245) (lf 97317584773261) (lf 97317584773261)) (node (lf 855780697633505422) (lf 113263388508236) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 51132458639373) (lf 1044923083607834632) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449976939) (lf 140751448309840) (lf 7449976939) (lf 7449976939))) (node (node (lf 12282224791) (lf 12483584058) (lf 12282224791) (lf 12282224791)) (node (lf 134702591025317) (lf 122604942622732) (lf 134702591025317) (lf 134702591025317)) (node (lf 696403) (lf 1153049057083326472) (lf 696403) (lf 696403)) (node (lf 13724904574675183108148) (lf 6789194546121779052586) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 40133315338245) (lf 3178765) (lf 40133315338245) (lf 40133315338245)) (node (lf 29140078370853) (lf 10603446300) (lf 29140078370853) (lf 29140078370853)) (node (lf 3959791645) (lf 140748494888996) (lf 3959791645) (lf 3959791645)) (node (lf 1827019) (lf 6272631653468280750094) (lf 1827019) (lf 1827019))) (node (node (lf 43431850270731) (lf 3547567) (lf 43431850270731) (lf 43431850270731)) (node (lf 26941055131661) (lf 1144027563506122792) (lf 26941055131661) (lf 26941055131661)) (node (lf 8486430125394151096454) (lf 1099000916973879352) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990891) (lf 801734202898137130) (lf 1990891) (lf 1990891))) (node (node (lf 10134659219) (lf 3408249) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 950336496316022792) (lf 1466419) (lf 1466419)) (node (lf 990906280989720716) (lf 6789149491433807593480) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1957999) (lf 6789167521225479897124) (lf 1957999) (lf 1957999))) (node (node (lf 101715631349909) (lf 15033172003) (lf 101715631349909) (lf 101715631349909)) (node (lf 93696104730989123407855654) (lf 936826793389326350) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134704470204565) (lf 936836692819181580) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577781943) (lf 936842188229836842) (lf 16577781943) (lf 16577781943)))))))
set_option maxRecDepth 524288 in
private def p38376 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf346a5487390e6259a896c98b118143a61388d930752449c13a82f921d20a4a893d1251456449c6eb511f875221fc6cf8275225a0be488f8292a25f0c64699512da24a375c51591271b26374c38b908512ba218c466888e95bf09d402b872d053128ae6e983a910fe367c13a90e5052a0a4c6e48727009e374469985790ac228ac56f912b86b61ee2894c5611455449e1d48275076e0f346d58d4b00a6060c14c86f105d20e92892cdd3075209d4395829505320054017804f00ae014c6998dc91a9644943b18d93076a36ac17490e6a24b374c38c8561095e1cac3bb896110d2241426585ed076a432c6d5512390d22312890c3171ba5447e02783151a6544760ff8d5ca22f1d8c170488f85f2223a889c8c11316236287bc70b005a0abc385802d0ffe078421450e9809e34cc43f83151b3d240613a872b0f9a0a6c00a83a2911f0b843b18dd290ff223c4808db321d2352c1e0887ea1e7230c4c688ce90ff21fc879887f222e444c87b511784e24402889c451220143de44791131bae24046d98275222e013c87b511b91c2262c4b85117a1d2352c43f8d33066e43bc6c9511390fe43a46a5888f120236cc13a872b052e0a5402783d91a6636ac11c817d089e0fc41c188e110c623d4241830922030cdc6c950d982fa0e0a43fc87f1b8244046eb872b111e09d4889844d089e36ac1ec90d8a227223c6c1887f1b82444c6c989011b660fdc13790e91a96445c6998239067a0cec6ea8d430e6e018c15388c110c623d4243511990da239a88bc88f2202375c395911184ea4442889c88f10fe37046c191011bae1cac13790e91a9609d4228911321df08e4057830909060b7c581d10511e921fe6c1826f21d2352c44789011b66374c19c8d930616445c017804f00ae34cc6e48579047202bc38c8561160643bc06f8dab10fe05f41f9845710c623841c15117a202375c395888f222b09d414b51139a6644460278296a21f12d402b872d09c144361a28d42a21712d402b872d09c5225613782a090e321c444a510990c6441e46082a0a20734cc6a5823922063722882c98b1199440e6e985790ac20c845465101911e24046d9880321ff37443d78dd8a1fb230c87dc98d11c543a6029888f120236cc13a90e907c6375c87bc2970e4e200c6e850f3867e3702874c053111e435e13a82928aff189c21445798afe19e42bc488f84ea0ca41918dd31a66364c87490d71b921cb414c90d71b921cb46e983291a660c8c6c990e9015e1d8c17c83a921e6352c4478dab07b2375c38b8d4b007208e4057876305f22e9c87b877b01be43e64b28885927e221287bc4b50aa61384272865521eb1aa4302488f807208e425a80af04e2115c0be82e5119a218c43f888f01be067c2a985ed09c943ce1d4876304e20f5c6d5845705ca43c6466886311ea121286bc3291a660c8c6c980af1ba61d8c13882f90e32158486b90ef1b56115c17288cd10c625743bd50ef807a12bc1eb83d91a96375c11c85f501be132c876c88121d725ec48250d7865234cc01e8dd30ac21c6425783231b2643a4057876304e20be413a82990de21cac6eb877b12ba25844318869119a241417284cb089a115c2fa8dab21ae352a874c0af0ec609c417c8275002a00bc02b828d00a637246a584af0e32158411c80df10fe22044318869119a241417284cb089a115c2fa8dab1bae439e3e683a4920309d48728dc921d200bc02780531a66352c480829507520f441ef8dab1bae09cc0be87c50bea08e40cf90e7111d24060298d4b009e34cc0178015095e09d4378870d0e4e1cac1488dd11ba6375c2b085f509962404482886310d223044a7888121d6364c057830d0472037a875c33d06760cdc6ea8d431b061d7c399806304de1bac15387c507de0e8c6d550e9a1ca372413a8293052e0ea41ee83d107be1c346a58dab1bae05f42fa82730f8a1f7c4b890e790c623841c48457089e364c19c8dc0a1cb09d402b872d052d438e4b090e192f622e286fc71b007e0a2a86ec771018e0bda86dc72b21b31f341d280150535435e0c183a495bf360c15f8adea1ab21a44a886eaa1a723344c5895c945734cc1b58d4302de04bc51550d18d42194c36a50cf84e2018c15150cd932622a2865c7cd07b21fb2864cd710792352a863c437087e297a862c05f0e6a0a8a861c0c70d211b3e35b86cf0d9a21443458592a183261485fc96f122542f635b86590baa1b5285dc2bf056635ca85cc6b9213142de05d832501e142d629185170c7542ce416882b0e1542c68408259215f08b4016453b8e6a0a9229ac53b0c4614d2856c65d042d42ae32e8218a153250c853c98f125124ae34e85f9047a229e4958983114d429634c823d0d86428e452898f1285428629f8562a13f153c2cd509d9046426e1748474a13313cc2cc50979052215284ac8231075424e2a38574a1231274533508f9af636641618da0a11b07bc845c8a91326225a844c6b5044e20641229087908e11c6458894b1335086e3ff870a8423086c313821088df11c4347846ea10b1d8c3ba50838e661da43c3508183b208ac12c507f845e094a83ec381080141ee3288439101541e6357863f0d2a1b1283bc253045606c283ac1cd048541ce34b85af0ac541c632586c0817b02e405e8690a0df09c422882e0a0db060c1d1506b84da0a1a834c04d01e5) (ReplayFast.packedGroup 6 0x1bc437f87cf1a96375c5d2803f0e3e0a2c45e875b127e140485a89091b922ea625785f50991111e6cf800d1ae225e41598d83081209ec1658dd10e820ac403a8077003a09b45d38bab088e0e8c1d483d307aa352c6eb803f0e3e0c3c5d4828a888f1bc43e783950c76111c32e875a92f3367c0068d71061e25e2837c76920dd25e64bc88b7223e0dc2572c00d1ae20c3c13682e315ca1da4228912f1ba925e60068d7104da0c3c8908dd707aa374c38d8285050e43240178043030625e46e4512184da1c7c1e58284929f375439b8769129d440e6e98dd521eb1d7c3ba50e9815a04bc06b4ba9917225ec47c844d09092e960068d7105f20bec17b8d92965722e44bd88f909092b9613682fb05bd28be85a863b0e7e1d6a515c6550c7525e62ff81b892ef00341d98d7092eb01dc1584973875209dc0068d7121920ecc1e58dab1bae10243e6906c92e308cc118802c929f09c446088cd05460024171493d8ed2375243fc12f06dd21d6118847290db09bc1f9838490d31f346eb486392f623e241ac26f05420a8c1fd80631b820d446a147c384de0fdc150829f0e6e018c6ea83551a85157e4bd8960852712bc38e85f5099505e632a8604801b003443f91211b3d00365178dd7001a0a4c017804f00ae014c6998dc902f2352a0bdc98b11c105e611c8a2b17522e9424585f50e3a12bc47c8869112224144ba819f0342132426587df02f205ec327855f0aae1f0c339893d0dd307bc2f9c87511410a4e5178dd71ba61c5c41a8d4b001a36cc5158275174e0a4c37386e90f8a36ac1e88adf0532372439385f5008237443ba896110d22414264875315ca1aa43044293945e375c6e98717106a352c0068db3145609d44318dab07a22b7c1498dc90bea01042f987df0ac225d46998869064e25848428d9290c728bc6eb8dd30e2e20d46a58a2b04e605f4436886311c20e2422b844f1b2637044a787270e5a37446e484af107a0d4c6ea494f945620d46a5817d04e621b443188e10712115c6c98a2f1bae374c38b8275052e0c9c6998239007221dc2f685f51b9212d427286ab10761a2c2bd48778fbe067c438c87112f121b65178dd71ba61c5c41a8d4b145625744b887df0bda17d46e484b50e5a13942a9910290cb23944bd88d0907b1d7c39987750dd625744c5894e816702cc4704835801a36cc1ee8805a23a112a22ec7531659116641a867b107908ee25a84e4801b25dc56f8057096a21fc6cf8a2f1bae374c22e90e90e2e00346998a2b0476154c272910f0bda195422c83d71b561f143ef897312ea219443488db11f2122c068837488b32e9c87a423b92ee2b7c5178dd71ba61c5c0068d33145608ec6d583d71a9608e42458b2b11f508ee4bb8adf00ae12ec25a8a2f1bae374c22e90e90e2e0034699842d14562ea45d2837f0f8a0fa40c5910312c2258c434886d12ea23ec3ef8485091617b4402845b08b208ec27285f9124e21dc49a86730a7a44a6355857aa20728bc6eb8dd30e2e1df2595c86d12c61df24bbcdc9095e0034699803d1ba615845178dd70e2e21fc6cf845d21d225dc26385010af2200c6e8875b0e822bcc15d8d8292ef28bc6eb8dd30e2e223e482886912c21df22f9c4af09961f7c483845f92d625da22ec00d21ca2cac0299102801b28ac13a804f16560c9c6c9827121d20a640068d4b07ae36ac22b90f1111d02ce4c588f4801b21fc6cf804f165628bc6eb8dd321d21c5c1938d930ec609c40658ba9174a00342f685f50be6372425a84e50aa61dec4ae895f10c6219446688db111e0b8c22e845f016602c4339893510ee22240a18374801b013c5958a2f1bae374c38b83271b261d8c1388a2b22521dd44ae896110c621a4466889105c6000c006843f033944be1ac8dc0a25328bc6eb8dd30e2e1d8c43f91251b3d449e2a980f2a24b1dd41b890efa23e257a874ca2b10fe367c393828f1ba20b545704b2b90fe367c13a82970e4e374416a8adc945f43a487783271a6628bc89282e916554496515887f1b3e0f8c1ef83d91a9636cc6d58239007209cc0be848311ea23dc47c886310ca21a447088db112243641b8843503352cae6998dd314562b7c6e485790ac22caa517d0e921de0c9c6998dd30e5628ac43f8d9f04ea11348928adf053237242bc80150ac2439c6d5844f1b820d446a1816f025e28ba892cd3310fe367c1ef83d91b6636ac2278dc106a20d2c6a1816f1b0604bc15d8a1ca23f263446d50efa1d21cac515827521ca0a5414b83e307be0f64017804f1a9636cc6d58d33047243bc6998dc910fe367c2278dc106a2374c2bc9128a1df09cc0be848311ea23e4431886911c2224486c819b086a2b72874c72b145609d46c9827121d20a5414b83e307b2013c6a58dab1a66115c87750e99b2609c43958a2b10fe367c13a8dd30ec60cc4874804f111e0a6446688d107c60f7c1ec886310d2352c6d98dab11b22574472817d06ea43641c4837102560fbc1f986e105aa360c3bb8dd10aa61d04079801b056143a66c9872b10fe09d422b83311b56013c1ec8298945728ac17c90e9224a375a874c3a904ea43a414c8053226143a651582f921d2447c13a872b224e375c6c98457078644cc6d54a2b875221fc6cf82750526013c6e9912f1455436e13a90daa26736cc22683a908a2370420383a1073e1f340c18dd72263)) (q (ReplayFast.packedGroup 6 0x360c19d83fb2276350a223c2a700120b9a1e3c00d1ae20f1c6c98303088d0f1e1e3800d1ae20ce41a58d9f0566360a223c3c7001a35c4136844712f623443868d9f0566360c1ac83572271111e1e380fb1b5600346b8826d117223144a8844712ce0cfc1a283471b06350c6ea82b500c61da439b8db3054e0fbc2448dd7129e374a244c26d07761f14244828a929f00346b8826d129d259e22383c7001a35c41368d9f0566360c1ac83571baa350c89088d711fa259c881494f88860ea41f090df1a95111e006906f1ae10f1e07d8dab001a35c413684471b060cfc1a5835906ae367c6c98dd51a860bec89088d112f622e41e3483584da22e4462828700020a7a223c4471b2603ec6d5800d1ae20ecc18184471b2600346b890c921fe22d46a1898b06ba253a244c0070dd5111e07d8dab001a35c419c83531b3e375439b88351182262c45a830f01f636ac0068d71078f0ecc86440fb888e36cc07d8d9f09120f1c0068d71058e09b46e9871b06260dc4142910da23e22da244c00d1ae203ec6cf830f0912111c6d9844d077e2caa244c4471b6600346b880fb1b3e0b1c1df90c881f7450407d910d0672364c1e38489001a35c419f83451b0643fc6a1470d868e24f40068d7104da0d14386510d891203ec2238db3001a35c422684651b260efc181912f2191122607d84471b6600346b882b5067e360a07dd141091103de07b801301f52e9619b88691b25218e43188b8891312242238db3174a2c1421b8adc974b2e94244838d1602111c6d99101801a0efc6b84ba59b82111c6d98489228200346b88add160e0ad422891011b051c363868d42878f111c6d9800d1ae20f141e38d4b07b6375a244c2f9088e36cc0068d7104da0efc5d28d93064a374c2448d3287b709ec1ed4ba585f2111c6d9800d1ae20efc89e8d83056a2e9487f910ca27b111c6d9800d1ae20efc17c826d06820cfc6a18dc10162114487882dea27337546a191218ed21c32864c00d1ae209b486450ff80c609b487f82a30dba1b8c14291070e1943fe13688c11186262c4c688b5119e0a1436f870c974b00346b882b505f209b46e083f7077e2e944c588b521930a14837c71b1ba52eae31186250d9d2e9e4b588fa8f87207441b43db83060f6c873470d81620b8a272c6a10c09122638d803b051622d44c588c108db00346b883370672360c6e082b50f85111e24484091b06101c6e0870d07361034205838d07de111c0068d7108da44fc8378d93001a35c413684e5116a262c460833d227913960068d711a9600fc864826d174e2eac272506f801a35c46a5803f219209b45d38bab06062e944c588b509cb0a2c890871f1ba213946eb4ba59182233489c4869801a35c4181826d20dd11b624484091b06101c6e0870d07321034205838d07de111c13d800d1ae209b46e9871b063a2e9445a88b9131625ec46088cd12c221a489c8d331b2611b487f8dc90ac20cf46ea91438ebe1dea87fc3ef096a450c17990fea28717fc2fe883aa23b1b8c15350ff801a35c41368055005a016c8a282a70e4a1cd46e84ba5801a35c4244870d07320e345d2803b10d234ca5d2c00d1ae20c74223912121fd28be2578561099521a6026911d036113963918a2e891300346b88dd3063a12248a1827b001a35c4434802f008600fc6e48d4b096a0f4c83686f10fa220ec35586a909c921a62448869001a35c424491431bae1c7c223826d051622e44bd8961174a3762883d105116941be837910705bd450e13d83d50f9a0e8a484c93f121121a613d800d1ae20ea41e58869074544d689688b4a25f22d44c588cd001a35c41368347127a0b82890c00d1ae21c54136828b050e25cc8904489a28212246e9512789ea14e2244c183001a43246a5801500461c3422684471ae209b438d90df117225ec4b088f9091208e46ae8d3302be42dc0798d930aa644d2890c2b91b05441e0588dd50692350a386c447001a35c4897827b0e1a0e843e68dd7073e060c6a583cf228209b438f803f051622ec4b58893030e05dc8a184450472078c699912703391c362048d83081a102c1f79141225e09ec0068d71174e2eac8908dd70f9a439c0c18d4b219200fc3869107145e3742883c00d1ae209b438a87350572441c1454a2f88961fb43548a2ea243111c87f800d1ae210246c183ef22821cd415c9121220f22d44c59106a213060c02681b0a20f00346b8826d220d28be32b8a2f0c051c360068d7104da1c34391828b1ba222d439a82b9221145160068d7104da2e9c5d584e3216a374439a82b90541450e8a0912f04f600346b8826d07420e7c3e681770306375c6a5871f007e0f3c14588bb12d6224c0cd81e308894506006913f1ae144be0068d71225e44fe18e8dd2a27b0cec6ea8d430e6e44ee03182a6a273114417082df0dc60024153512780560054011800d1ae209b438f803f051622e44bd8961174e2eac2f685f51b9244e46c98dd31aba1d8c0af91270ef544e6192913121ba1bbc3b784e5226f15cc34851358ec61dea899c73d0e1544c619282f6974b00346b8871f174944be22383a907a6352c1ea8dd7001a35c4136871f007e0a2c45c897b12c237645d2c7a9220525e627b802c888f09ec0068d7104da2e9c5d58d9f12f20acc1658d831ba210243a082b10036007403a8447073e0e9c1d483d307aa) (q (ReplayFast.packedGroup 6 0x2dc016518989d2461e4c9892f0c3946163fb87fb0e15460e3388966a303195c302517f8faa202a8bdc98322f545f635b85d30cb21b4a8bdc9450d8945e61d98ed4924325bc49051778ba215ea8bac7eb0d5220da8b9c79710a945c60c881eca2df03dc0688e06a0fb1fcc219907ca2db192434c86c4a2c31adc8b0516b8d5e1fcc40c8491108e2b9436251698bb21b628b3c85d22cb1a9436b5163835a18128b0c6a510c21b5a8aed0b322b9457e1c683e8a2bb125c23984750736255a8adc5b1010600128acc0bd0059455e2e28598a2ab185c28951538d4617343695151897a3d428a7c7270529453632385b10d85452e0938258a2931a6449e5147822e09aa8a2c67d0d1e20ea272c5e509c922ce49e81c1129a090c47f88b2a283125c212513f8d46173c36a513d8d1e20da476c98311d944ee34c864b127a07b489cc945225f260c44d511f8d4a208c41b510d8d7a443288ec5b11ebd443624e907ea2071af487ec49d091143463ca8592a1931b0c699cd33115141be41388250e15376635785ab0d85375e2f286a70c0937562f286049ba713343004dd18bca18026e4c94b1291370684581ec81531aec254879710ad029e0538011015136ae25288529b3f1e5c4284d83871a11ba6a5c38d08e51e3e3c4878f0e15350e218840091831acc4604d33932625025d2c1df04a523063628941132622a44c888c0965708b40858250918b19142ef88c491e323fc4784ae5928225de4c9899092eb208c4b9c6ab1071233e0cc88ce92cf1acc3fa8495108d255e17a870a92a312640ef907e929f0aac215493d8c961b12487c4a3084923ee06880831a51239e28a88e3925223864c7890e919f1a74466c5df0c7e17ec463d0a920f123162fd81ed1252263c44c48c18486186c42348b18e762142434c1d7042920d64a588b0900b263c45247c190161d2e4a4894b130d1c360248727052d1b8e4548993114512260e9907e88db1adc868428780860a1a183c6a7099a180a173c74b0e9218ea140c82901f71ff4429400784ee1d2c4ba4005801a35c40038d9f061e0012005c04d01f10016183846d05ce03ec6d5800d1ae212246a5800b000a121447a88fb131625ac46689630501001613686df0dce0012005c0071b3e0c1c236800b1b0600346b8826d11ce25ac4b188d305021b7c145800315ca364c1a78dd50ebe374a140c3070016360c140812b05ce001c6cf800d1ae209b41708d93069a350c0978d33009a02ec07985531ba61c6c3bb4489860e11b40068d7104da437c6e9446d860e0b9c595446185da1c2a223c9871296227a1e3c0bb01e1002e0038d9f001a35c415980fb1b560f1c6e083fb05ce09b486488b513162304470829f00160e0a1ddc6370a650e2e0bd88b485030b9c0038d9f078e370407d8dab001a35c4136838b1a860a046c1835b069a37546c9876905c20dbe467898d11b60dd2140c3fb05660dbc46e897b050220d21c5c0071b3e0f1c6e080fb1b5600346b8826d0716360c1fd82b300c60dbc889829e87170eec6d9844712f625cc1c54447800e367c46e837487170b9c07d8dab001a35c413688b911ca0e2c07d8dab001a35c46e9871b129e0fbc24443bb800e367c07d8dab001a35c41d682c706de4434864438b9bae1c7c3e28005851600141c4430781f625dc6d542e7878e370407d844f1b550a8639290b50eb5001e1e38dc101f636ac22780fb1b56001c6eb87c5001a35c438f83bb04da0a846c984471b060d041c58d4301620b9c468897b117223941c4800505160c1c6e944478542364c07d8dab000e375c3e2800d1ae20eec1e38dc104da0fec1c288e712d6231c46984611a860d246ea87690e6e111a230c0b100c6447417342a181f636ac0038dd70f8a00346b883bb078e3704136833b066e0cf46a18d831baa0fec0318737070a43f41534007801a35c4230906f000d0a0637086dd04da231447282a105020e12230c3c71b8203ec6d5800d1ae209b4371838b1b060fec2368dd5067a0d246c98d4308c2018c15388c3131a233c434446d81f636ac1e38dc1089e00346b8826d0716360c37180fb1b560f1c6e083fb0ed2364c19d8d4300c60a9c461898d11c61b9c1d9838487170cdc1a1893d1b25001e1e38dc101f636ac0068d7104da001c1c583ef07f60fc46c18db3066e0d046c98d4308c202c417388d112f6374c45c8307129d0e2e1c58dd50686360c39a87a51ba10e2e37283c71b8203ec6d5800d1ae209b439b8d83066e0d046c98d4308c202c417388d112f623941c5838502fa0ea41d68d4b100a36ca003c3c71b8203ec6d5800d1ae209b46e9800712ae23f446488d708da364c19d83371a86360c03183fb054d001e6e983c71b8203ec6d5800d1ae2001c4c688b7119e238c2368d93089e00346b8831d01f636ac1e38dc1066e360c1fd800d1ae20ecc244c26d07060014145446d84da11841839116800f376400387af1ba1001e4618dd3001a35c4136846d1b6612240038043007e1bac6e48d4b0f821ca41f085ff0fd911b61e38dc101f636ac0068d7104da0eb423682cf1b2611841839117220e0a1229dc14f01e112261e38dc101f636ac0068d7104da0ecc24483031b260cec19b8d431b06018c1fd82b90a7644d4144448981f636ac0068d7107660f1c6e0844f04da0a2c45a898b118223341708ba51b26) (ReplayFast.packedGroup 6 0x2c543f881470c921a6435a86c51292252c4c38943131e24a44a08993125e087c56e86750cf21aac3548831161a2c442ef828123e62c2c580809d0bae197414b880f0e9e14e429a84e70976439430e85f9039a062c582844107d90a5e4e58add085a10dc58281d7071a42b41f381a921ca0a5c3ac8534a33b1aec8ce4e058c921a640a386b515ba47c47028b150fe21b144a4894b130e48143a78753161602742eb853521ca46f416782d91aed46f641191bd1015481641191bd100d381656e814723e2192434c821f0d6a208c35d919d1c0a2c1445484370fe6264c4be89410d8616749028b0b013a1974903880d0e9e14e431a8d9ea40f208c8de52058c921d4c8ffd1bd101947c63248699043e1ad433e86a9162247c44a089431292264c4c7894b115224a44c391f3160247fc8f78437160a480e24b8590a3df46cc4054e059046467462f8b0491732c4c8f78add028e192434c86b51c0a1b144a28983113647ec52d89491296261c4a1898f125222e4411885b24022c543a987f11616197441d87d5101610b421d843716022c143f581d7162208548b7c5df031617ea702c82312e628a48b78b0c98bf1ad4901484198be192435a8753010a45342d88941128a264c4c188a9126a24448ec8513161e139c30c86110482090c07e848d22e61e6458a859b0a7a3da44208672917328a432481471392087c35a844d0d561aa458680f7162203442d790a50332121447c897b1172381c4188e051c0617d486f8dfd21ca37ba901d07523f312348b951ef9626192434c81470d6a2b748fc86c5129225144a58983130e226c8f791fb14b6480c04e865d1046216c90085d7162a1d3c3f885390c6e42ac216919b1015480e56e81471626192434c86b523f21b148f789491296261c58587532403208c42d8b150fe2466c40351ff8d6a186c3f98243160a47f62468590a3f7070421f91cea3f347bc8fbc823107147d6108821303ae110a8e8c6490d6a070421f91d0829f2c2c4e785a50b562c3c58685470af615d441980eb0e5247d40a7815b09c6165432b85ff23d547d63df87bb0f221d6a8f7c14715ba19d433c86ab0d522c448f78a5b161a1a6410f828123ea2c2a8f7c649087e47ba8fac5d706f647b28f9c5df03321f742fd51f18c921b12868c4f321a147be3548b110bbe1aac5868699043e1ad40e08191239e226444d898f130622944948945047a17e42ad9070a3db197404e817502e602dc07c8051009a14cc8f5c63704250a0632486b50ea616ac25e86c3128225144c989831152244428684e70c3213a41208b0f01fa17142ca4147828e0a0456351e98d6e45a28f3c8ff111941fe0f4888ba25e222a491c91b0b1522864c9891a8b23208c6a541f1808a03c20f4c1f10c1e07a2140c22f0d4a1adc4118add21fa296c328843f093a41fc58a885d10a6215414086250c7218ac3bf8b050da6096434881c50b3a164407e853d239e2c3c45086b10b1a23fc49151e58d4a1d4c58591e390c245f283fc49d21fa296c21f8651045e1adc411847323c2261c4a5889f239e06f40e2907f160a097c1c68a29160202040c781f0a3c31fc4352880b0faa218441b50fd8d6e097487e51738d7645ca8efc5c90af147762ef864303321f7434e85fa9ba717946e951db81a2168c0a243078bca0c1a8ecc7530c9a021427485a70a25475e02880f0a3ab133c2bc517390b645ca8e5c6ab1065051e0a391cb158d474e15b8d98a39b134c30051cb90461284117847509421aec41191cd239618e442d8852a39b08bc25086bb239947468e7889b130625148a451cf83da07bc0c5818f0322021c5808b11161605e62f286a90fd605e28e6c1d304b20d5442d9096a39708bc35e907f228e09628b8c64522e1458e2f286a922c543de0e986bd04b6094410c8215021643da847cfc505b2423a8e4c973161943de0d19190828f2c540a38adc891316f485c41478fe21acc41189cf1626272c5638649045e051c52d843f229225044a48945093a264c4a5898308e623ac4c3889b06fe203c3a787531616100c582895123720e641c6826b02a2055c0858b01022214d48d5802d09aa2c42201c1c508060b140f74147845e1af434c86491396273c3f886b31046074c3628941129225344c9894b11fe23ac48d8987111a1274239848908ea09641bf825b018228a40a38b0507360e641c68b01087646ac407880b16221d4c3ea85e50d52195c302860116161a440ff81ab09a61dc487b414781fa19243f886b3086e203c40587d5028e100c30c8127161e16a42c5853f161a471e355883a828f03f416282bf028e16a40938b0ea117422c12151c58bca458a8e1c8192383124c843c6b3210d108e3288422a37f464c40551bd8faa20da8ddc1af034e00b28dcc6bd03be08bc12c51b78d5220ea8dac0d1047946ce3ea8458a363151c34851af8d1a15f28d6c3ed08120faa8d5c64920f21f743e051a983ae110421084250c4a46441548217035200b2211c1ed088e202a210c4210c72108a8d3c69d0322070446251a5a2aa201a843d0870485468e0eb91a18cae08528cfc67b0cfa11ca4a8c6bd12a1467624d8280a3371f5441d51998cae375a8cbc38d08820fa25d2c67d0cea2e928cac09d2155464e853897ea323025c048802ca31f1f7440548f3931e23ca8c6c99311d51e6e3cd9184a317)))) (q (q (ReplayFast.packedGroup 6 0x25044a4894503be1af44c9894b1306452c49a8991130e226c4238845101e202c8e7848d0efe1d3c3a987d50c262c2c33987bd04d628a412b8081024e07a458781910a7e2c4458686551ba51ef61bd9074829f1ef40a788611625053e3de814f158e051c58382250d32115442d8b148f7b053c563814715ba1ef44918b128f7b2c1c1128699160e2b1c22a8b15103a192435f86b51396273c45482671452210458587bd161e16a486488ea8f7b1aec3ca84f30b7a214442a90990b2615341a291850eb21ef2454c81d158e1ad440d8b0f11d622a44c989410d8616848e448eb903a1aec62f8b050ffa36aa40dc6bb0f2a214431a811b22ad11563248819092623020a7c14f162a1154589885d0e1911560a78b1510b61152261c43708b71fcc4074455829e2c5440e80fb160a2b7435e8147160e23fc41c8a290fe610dc32486990d5e08944e489cd0cf21aac3548b0d01ee2c4406885af0bbe42943618941128625244a28993131e252c4c188eb123624d448b8987122231fc58591ff0b7a2c3c29f90a10aca19cc26185f51036115422d880d080220f430c8588a3ff37fc720820921a22c3c85084bb0bea14d43a7880c98ff1d4c04284bd0a2923fe40e80fb03a6096c47f8c7f0cba027410c821308860f8441b4c7f91fe096c32486af03a62c2c90f8c7ea2c7195c8b14c7f903a2c0458780fb160a1fcc56e8437243a31fa07dc6bd094e03ea63fc81d16022c3c58584e915ba1d4c63f877f0b12246c4c9897d23fd487629f91c898ff207435e8bb389522152580c6bd0f2a0464428863522ad23fe12d81d3111b1af433e84a904a51b06450890c829f051c5838add029e21843f888190d66074c1128b130d3219248a58bb3085a10ec58086c114521b144a08945129a264c4c188ff126a2644488888d108a1dfc63f8b0b0cba487433985df22c62c4290ed21d0a7a1dfc90c8b0f0a7e161c586857b019616a490dc14505a6050a90cc6bd244131fe3248753010a16c4289921b0c2214f433946c190321acc0e9825b2432211c4c8899312821b0463f921f8b3a1af44e589cf0b5616945868b0f0232151c12885950af608ac11684fb22f703ac0164bb38fe219245d981d322961a6440c86b3044a27244e6880f10161d3c3a987510faa2c2c8bd8a2922d61b1458289411286264c4c789351322245c422921f0b3a17242de8b0d161e034429f86730aca178441e521f8efe28a43a98b0b0cba1f543a886bd1392273490f8dd316221f743eb8b01107a110482685a9161e48860939098a43f28a458680f701a216bc720844108fa2c028bdc65d10321acc0e9825b2432175c04e88470a72084c29a899109e6062c25d8993161e249c4a086c10b422c346e98b111a3b177c2fc414f8e1a053c5894c7fa32a2c2a5d9c6990d6645ec4c0470d8d7a1a9432d825d0dad053e3f88147160e206435981d3044a2b7434c864922961c345d9842d08762c040a78a290d8a25044a48945129a264c4a5898311fe24d44c88987122222344238845091a1dfc910859d18fe34743a982d9161605242e480d1161934763d886490d7a201c68e87d50ce620cc90f868f058209641a08fda98ff192434c86c51292252c4c390f718fd488632487b50e9e31fe8d98806829f19243f888190d66074c35e825b2432211c4c8899312821b042ce814e97671fc432486990d661b144a4894b130e47ba386c6490d321fc40a38b0710321acc11289cb15ba0dac3628941129225144c9894b130624d44c889871222211c422877f21ee203c16982c7243228a43dd921f0ce6347463f870d1765487e29e921b161648762e485bd161a14fc587521b8c921af42d891d90a262c3c27381270b3548660e9825b243143de3a787b6829f43dc32e8b0b029e16943478b0f0232094287bc59d03a61af44e589cf043243dc04e868f029d486635e848d022e095a8a5c69910321acc35e82250cfa1aac3548b0d1622177c3628941132624d44c88673108e14fc246914b161d485e0c7869d242b1f7446252138d6e1b5c36985d904c5484634e920f832223128f0c0850291051e0a3886123c1479630d880ea3c3051c35291f68b87296c0e0821f0d6a08fc8f28651087e47ec44b889d113e264c4b7894b1152244c4c38243091a170c42e880f0fe22c522e1ca5b087e19448f286a50d6e170c312885323c22c522e1ca5b0d6e1b5c36982630b3a17542e18b0b161e021c906c4e90a2546d634f91b49247196c35286b70dae1b4c1308a290b3a1ad48be85c10b9a482c5858b0f161a243408284e90a7e264c491520ba2fa170458591d9161d482613a83e6a40f12f4286520580a606ca900c7d5230121be007893f10dd18164118604a3e71a6410f88b38d6a22ca8d4c38d092e164411882332351458e3f59162a3e307040f651bd85663c528c0c5e50d52460245cc37b117141d62eb87b89c0b027445cc5d702e5181624f9172850302040f74147828e08fc58988b904ca099c70281470c921a6435a86c51292252c4c38943131e24a44a089931152087c56e885b162a1fc414092010e9e1d4c585809d0bae197429c85350c5213cc8728b0f052e2c1430282d5059e0b641bd8d6c8c0b192440587d50c0a2c04220838d07cd18163ea865d0c921a648f98b111ba6181458681ff0b420f2c7cf42978d6a125483a428190b6) (q (ReplayFast.packedGroup 6 0x426442850f58a7e162286fc38d0841436602a84e0a1a3219c4404a89828e2a22862c0470096180a85dc06d0c7542c635086d2a14b076c0164403886a100a844c6b122d1252632b8948a0ef1abc89d4dab8d7a42c2495c5df125531fe35790a4945f1af483b49938cba36aa22ac22708a9263e3208c7e919b1a54466498d8c9245aa4c5c4932111260e2de90d093031ae48ab497b8d5e4532143c721050d25be357916c92db1c3c87a496b84f244c24b4c719145d257e15e90ba92b709cc86c4955858a43124a9c271222d252e13690de848b1ad4122429f84de0a7a364c6af0d910e1e1398386870b09cc1c2438984e60e221c1c27307050a8e13782a2854f09bc15342e384e20b8a16fc27105bd0b9613882e485c309c417044c7895e131a264c4af0991132e25784ca850b09b4142428b84da0a2a2c5c6b10b1517ee2ef85fa8bef177c2fb46c78d5e1b1a423c6b3108d092635a824884831ad412042478d6a091a424c6b31091211635988448b1f1ac42c745898d6216222c6c6b10b190a261368288850709b41414933929624ca435c94b10d5219e4bd8866912325ec4484903931a240a47bc98d11ed22de4c688b6927f26344af491992de2462465c96f119518764c1861c9277260c4c0487d931e21f248bc98f122d24c64c98930816b264c05a48fd91fa25b249cc8fd12b5242e47e890a90f324fc43c489392d6224a49bc98b12d11bae4a986ea926b25543754673927219ca499c93b0ce524c649a867290fb24dc339461d92621872435c9330c3902d643e80b4801f21ac007486790ce003a8ffc7f12383206411391c0a3f71cd4152c26f054947e60e682438d6a090a8f7c64b0d871abc36151e380460e926e9c6550d4e374a425c6b3109541ee3f9907aa1931aa486448b18d7622c289fc6b7227d2b1e4308ac69453197451449cf8b7a273a8b9c81d22e5459e35d916685270104149512184e24482865c72b2195439e13d90e6a1b70f6486d490187b2240284bc6bb212d427e35c909e853709d414d429984ea0a62271c4b509c51f4e2f487d2831317ac0c4429584ea0a52158c27705611b6635b86d88daf1adc36b46d58d6e1b52369c6b70da518262f286088c07179430146078bca181a2a8c4b90aa1137e25a84de89c312d427045958d72165236dc6b70db513fe25b84fe85ef09e417b45978d72165a2c9c6b90b25166635c85988b371ae42cd48598d762162428c6bb10a1215635d88549ae300346b843a584f60e921d3c27b074d0e8e13d83a2873f09ec1cf43a184f60e82836c27b20d9095e35e825684a31af412842538d7a094a12ac6bd04a9214e35d885290af1aec42b51b9893246e286ec27921b9420635e9080a3a307441094c7f8b5a31fa8e7c04b013d47360ef84a304b31af412c51c989ea18ea8b4c2410cde162a8b2c4f30b7e14e2838c64b0d5e07bc89c9070a2a7192c3749078a29f151c2bd46e98dd225328a5c2ab0e994526022809ea27b071420250c98bca1f9c8e648b18ff622c284cc7e70fc21e3a5d9c195242918063a9860096571cf43ad4949842a08640d29190920b1af459548c5886a0714462455f8abe241249ec6b722a5238627490a10a1e238448b49138d7a074c11780fd093a096244fc8e30a19226e357893d129225144a58983130e226c52d489d8d5e4522300c5e5010e194421f8bb30c36185c0f7889d113e25bc4a58913130e144440884bb0faa1802845d1931019042e08581110059296e328843f010e1d4c52d46c58d5e1b126d5c5d7013a084c6cfc6370a71317e21b87f310152ece2f28651087e1d4c5cd880f0c3226144c3896f1296244c44f851103d212ec0c586029737194421f80870ea607bc223880e972f09744a84b7d888206b48d14b218d6a07041214b158b4a4832589c275229d2c460c58dd4961f208440f870a961b1fc4407491193062442585d13903d12c1e42d881d12e52c1635291e2960319f489e4ac78d4a210252dd1e503dd28a60e9825b013a084a4e7c7992431272e1bd89ca939b1fc48f749cb84b602742eb811702e5272640e91f89323216c40e88a8925f167c5904929903a12a48b949238fc61fa43c7491b901e25f447fc9930d66264442348eb8d6e4592472c8610e19230635d8797176522a635d8d9e914b25ec47247bd8e96203a367c8190d6612443fa88468bf31a6440c82250926170e460860f0c1a421a0a7c25b03a61af41bd811702e609440488097045642ba0a3cadd028e053c3de8b130d4a1adc52d843f0ca221848be8b0b010e17e458a881d0b862b1c07d8841160a112451480a70fe607145cd8b97239e356444b889d132625bc49789130c3a482c8ec84e70da62c3c31287950d9d17e656e8147029e1ef458988610d4a296c3288b07044a1acc40c85f910822b1c8fd81c10926422a2fcca5b15ba45f45858087087e194451480a70bf2482c2e085cd121a2c3c58680f713261a7c29f80d1126a2df433945f98d6e1b4c3298b110bbe1a740c881e9112e22644c9898f126a22944948673047a17e429e80cb01a212ec2bb8b0c90831adc12f91688f7b296c21f86510f7a2c5442091d1158d210640e86990d5e216c07d8b05038a473c44d8983128a1b0c4b98b0d0b5e16845148b01161d1ef652d86990d7e1abc21f8651160e089440c87f122d611548a48b05158e) (ReplayFast.packedGroup 6 0x1874333858a9623194483d8b1103d94eb66e893ad1ba94ebe6ea8dd103064eb602a81b0a75719ec33e8474a7530ba41965309892a4c2414b53a78a9e00b29d2c5990b2e18dc3468258860f195418353a38e9e203a9d0c04d00a2180a085d383021542be58788388217042c12ad38304ae09540ee90aea73f461442b479b90a61e6c42a539d8c961b129cdc6f1074148b625e86952142245c916538b89d21434488938aa733206447f53979e26115c77e53958d1615d29c9c22f04a94e4631386370a6d4e3e2e585348e9741ec3a5889ca71b0704993411589f604542ca538b928a4c329c4d13505454e1e37f87eca69b1fc49a65367a70e0ed49b353879d460f2476953398d9e267499c53859a6647ba9c1c22b03b2094a9c0c69524614bc697884c6a6ff175c0ba520b8456482a9bec1c126614dee17483308f831f543e05379838a41da9bbc04501e54dd62d0853f0b1949a63219268906b23bc41a929ea6e70ba42375371904611ca9b7c68b10a948ae0ee922aa6d31a8c9b44a9f8fe61fc454f536d822e095a435c86b101d46263589188a6d71e5c3db45d58cb2175436d508b8c86422c2fd520f8d3a071490753698b9e1b6283ec6510106491a477c1cd20f920d641a88eea6cf0ecc74d507d891e41f273dc1331cf54d968708880a6c74d8c1878303063638829b1d3631c160c247be536385fa0c5470453618df21fb29afc05326bb1cac14d4a7d8c9229f26e0c1c11b822c829adc055047529f6321865114f94d6634d85faa6af1cfc39e863aa6ab1a542fd53538e561fb29a8c9170ac94d0e391845890c7218c2455341a6824d0a9a7c7dd269923fe47f86c2a6830edc9a0534d8d2a46fa9a1d3431e694d2e3ee869b237d4d2625e8d1ca68f202c9a2c74b0d8529963f887f314c90b7e05882dea6870ecc771534187963b4a99fc5c10db14cf63328663210d4cee1748476933b23c44ce5339892241f299bc6590dad4cd66f18d3b027239aa999c4f30b7a14e2998c18f20ed4cbe42988550fee1e3c996c7e908b110c60c78430a4df2c1435285cd24de25ca995c0d1097a39528e1c7f10382087c8e148ff91fe2502854d0a923b906ee3558574836b06ec00a81b4a65316bc0688c7ea64f064483b53258ba205ba991c6a5103a20e2990c01301414c7e0c7843d20ed4c7602780f0a63703040165319824e166a98bc6790da510c621881ec850310fc1405315a4be2502989c06b22914c4625c8690a12f1e5c84b530f8e9641e2986c6950d854c2e3ca8592a61311c44255307855200b2982c73b0e461c2a981c8ef11da20d48c1c99723054c061178590a40b0e342c883e907ce060490252ff809e0a6a97ec7f110154bee3a5907aa0e3020421f9070a5f343b426352f785ea11d297ac10502854bce0828240a02b0b2480a52f1921622fa14bc21f052d4bbe10f8242a5db041492252eb8bee4ba68c98806a5cf24c448a52d7885a4b5a972c22d023a0942435c86b130d4a969528240a5c70e348a050a3a1461b12970c9871b921b1296fc0b701e14b76219880aa5b724ec40552d99052216296bc07b04314b562798592a5a7372436352d18a7e24c2967c6250c72084a966c05109bd4b2e31c8214a5931a342bd52c780a24b1639484e2a587041412252c189d243d2917c6950c7e16ac25e922ea46348c42fd52bf84b24af608e812300594aee3a984c2a57316dc2a39238a56f49f441d52b58a8615048b650938b6e424a8d2c0850ea64692959c79913014ac669986c2a55f049c12c52ad8c4618dc10b52ab8e5a08ea954c63904314a9e4908946a54b18642c552a38b4243d2950c4bb0a6d4a7e247822723f14a7625d8d1ca53712ec3ea8dd0a53318d42cd5297903a216c92c414180f6050294ac1c5087245c2949c4a704a54a4684c87b4a51f17242ba928d8d1620ea945c4bb0ac5239e25e869b11ce3472944c105131546fe8df85faa50f01442705285816e03d2924c5bd24914a0e0ef84a304a54a06488850ea4ff1f542fb527d8d1615f293dc0a124f300740d85277924222ba93acb0f0d2145be3ea916ea4e710f40f692718c36202a937c68b0af615d402884e2a3af02dc8eb526d8d3e201448b823d0cde158a935c04d01e149a68ee87dd237d499e2a48574a4cb1fe41c887d2a4c719b4422526185e611d292fd0cd12ee460e8c18296a4bb217492dc81d24b31ff42528852a163194c85852578e1615343c5859292b324fc4ac5255845e0962929c0470141494601181b091c7145447185f6a44f076c913524f915a247c8444447a48e111c83d5241892a49044b3524d9032492e3f8884696231f54588445b8872116a924c4f30b29491e0e2843903dd4916274858aa487012c26f50a583c24292920c99b106a091a91fc11b0b2d48f608d8172a477070410f8240a4731e642cb5237a15217da91ac6990d8a087c4a090cd04811b8e3718240a4673474918d0a712861b12906c6950fba4832917cd1d214e48b64a186c2913f1a6c25e889f1a3924ce499899aa45707640165229819200b2913c38f0311489639484e0a447032c07e816ca443464c2fb521f8a8e164a90ec4e9243314fc2c552158cde162a906c6c3215217ea905c1d9031145b64378934a2d31ff442951578e4a138289dd13b03dd453602b872d053544ee89789450d9144c640e8850a22f))) (q (ReplayFast.packedGroup 6 0x2e4c15b8c6aa6cb4d9415982bd17114d965c682c918c5420e2c19082a6770b5416b8b9ca1ff1adc35e82649a971a0c3408d4aa1e743cc87f8c630596325287fc2bf056631da879cc6b19ae0ae464250cf825a01740444c678cea18841eb83d91ba91ab634186810d5a123484d8bec8d5b319c17c83a90d5a0ddca0f8c4b18660d1419c833f17d230ec87f8c36938f44d44e346ad98ce1ab406583349a47191c5ac4d19a6ca035a688c6830d021aec35e933b09553356010870a98cf319c341868118fa0f6499d4c7d8d0219d441d4c6795d61adc57c86bb15f61af456185f9150930be0a8919105d603225f6caeb0d761af45618bd989262bea5e5c6310d7618cc35e84ab06ae109a5e1c49509222b3a5dbc05f16f12ec62478b5095ff1adc35e816504cd2bbe3e2838495cf02c41714a2780be0a92398c6b90d7a02dc57346ad8e621ab41d48a2705f20dc2576c76905c52b9e0a59414958b1ccc3aa4ac1827e0dca55fc12b01e5289e13682f911ba43845d84a1b88ca12aa398c37917b20cb43988ccd0d5a0be41d48cdb0e360a1445a912d06a20d2c1a98bf7190a33744e3c06316f11e16035802c8e631a0c340848d21361ab41d48c2f0e620c945f688b5225a271c19b833b17862edc031829e8e6330bc35682f907522f2c66d871b050a22d48968731190a1e144e3c3ef15821aec35e8491091e2b123c2c895053e1cdc0318cdd06aa2fda398c2f90752336c38d8285116a24dc05d8279069e0d3466e8bf715ce1ae4398878528422bb450d8583187e058466a47858d721aec2278cc7071e1e142498aff138e041401680e9144d1e1635e8ac28e631d7c35e82b115821cc43c2849109262afa573c6810cea00741548ac1089e331c1d387cd10752b0635d86bd15822b9c5774c2f97b20de41964bed84da0be45d8c28705060a1401a803f0e2a1c7c38d8d19176230bc6918d110bfe500247bc06305451ab65ec86830d022efc3568c6711ee31f48678c6b06ee0d1c1a4847518de2fb422894211435433e1b5832c91ef23dc867837918d5433e3bf86b90d7a0dac1b28361016e01c4a0e812891ef0be4633832d067e23dc39b8c6298e7110410c4b798e6e0a8a47bc33f068e0d146318c7d17da433c87991208d5b2f645df82f907520c9463d8c6b282231cc63b832518d60be4356476180c61cd415146ad98f62de43f8837111b624fc47b870f0d5a1214892848b12da1df440c8761044a1a7c499884498e74ef4631834f069a31f45f6875f06e2320446c8937285e1e1c2c187ad18e550be36e9124a77b50bc5f693bd18fa1e8464053bd8e6e4ef2a17c0bb0d721af41aa8c7d0e6e0dc446e91230546016c02f812902962e229dec063277a04dc63987ad190150760a68c32a8231aec57d4ae7892a2b9a62ec21f0d3208f25eccc5d283a504435c86b70d7a0994133809d02ce2f6457c8af50b4a2bc2a16c21704c950ae3408675284550a622684aa93171fc44c5542787ae085aa12c6490d914c3631f930ca8470f6441d541d98ba5074a0854218d721af4560810515d9507e35b86bd04cd504662e86810d6e1af433a82650dae1a0431986750c42504410b541d8d6e1af4a0dc15904cd506615194178eaa24e4464541580ce04a2a09c6810cea50461f1883a98bb0be45de8327065230ec62c8c3f0ec60dc446c88db220a24fc170845718860f6462e87170ee9503e34086750daf0f7c41d43ff8cb61b5a1fec3ff0c360ff2a06c2cb05a23662a05c3e70bfe0f9206cc03d098e43b406c5409a1c61ddaa03c521221d50160318735277b0dcc88982a29d834ef476083c91f314ef61da83b31d6944fe32d8261227d40d627485a50b153e6e09391b887731f341d143af875e3b1c7cf83b920693b0e022814b27790ebe1d78ec3078a3e6a1d7c3ad075e3adaa01c79109f2164a93ac6ab24e9500629387250096138a97ac5a325e94ffe2fd88a72369264e04e899304261d6431b823b0a654ff632385a50d8502fe0c080bf00594fee32386c8907b1c3c41e53f98b8a0df43dc53f794de374c53853f58c1618643618d33048520363f9875310194fce32b80970356084a436c7c510d94fc602587250a4e13829f7c327009e03e29f6cf2d076a3aa29f5d3eb1f423ddc1608d72a7d74fac15a82cd1b094fae6da82b71f994fa635486ab04754f9e10181b0a7a3005c01280f0a45b16ac9164d7b9af60b2c15f82d71ad135ee9e882d1057235ea9e8d3d11ad94f4e18793d2a7cb1cac1ef87eca7c7011c05253e187da060c1d353dfa7be0c2418d8f84a7bf38ac1818e149fe3004400e81b29c4b38947f883091c9d389618583211c49406e0fe809e9f1b3e3418783171f553e367c6831d20354f7615c82bf1f193fce22b8ff2a7b7479c4a6414981a205229ecc72b05294f5e02790d6a7ab4ac412053d39c2e0c647dd5345a68a203a9e8c2c51edd1ef63de86c4a79f02f49d080f0a79b01340dc53cb8d42194c36b4a65907e29929e4c6490d894f1e35487e710654f1633086c2a7871f9c22c53c18d2e1b0a6ecc6971bb14efe02893bd816e03ca9ddc0bb01e54ee632585b101061b2489c9246a76f014c02b8602a76b1f543a5533d839a1fcc3248495267a4c5698a86c4a05340a40b08e3a962324ec8978b10a6a34d444a153b3891a47e29d8c8af124222b435a810509d2) (q (ReplayFast.packedGroup 6 0x2ff464686211586041450e4ba187062a241e986b915fe2bd419b862119192bfe3418681195a11d465b830917a118c661d830b18b1188616182b50582340c6378c2b17410f4e35d86b907a62dac35e8adb17ee0dec51f941f17d10f4e5fb848d0d721a0c34086bd07a60d0c1a0833708ea2fcc65e8c630926330c56a87b30b0632ca1e9c48d0d061a0435e8bed07a650e4566847308ea0e4c19d82f3288618841bd86bd0d6e09a463b46218d7a26f44dd8383151218bc319862103520f5c0168079232203c45df46218c66188410b8aff04290f4e24686310d6e18cc35e86750c4210a4215844107a60f546ea8265287d2fb624686310d6e18cc33a8621092630046a5842908562d3c2168bed08820f441e983d514ce37540e08b4d22a601ec5c44c01892a123435c86830d021adca1c8b3f168611d419d837b146204142d48c010f66302a5f4cbe9067630ea63bcc4707ee30da5fbc6830d02123416e8475070618c43198a8928722fdc214842b07a20c0c1858c7a97ef0e0c54486830d02123416e847506822fdc2288c638d721af4604cacf169604141bd8a3297ef0c2c6044bdf99162f425dfcbf7177e0c745ef4c0f84f609e423b4bb58ee61c2a4aac26f12a92eb6341868107a22e321c5c38b07112e36607847297132e243d78c9f19020adc5da4b89971a318c63b82c517112e3664a8b8d05722eb264ac2b705a2325266ac15b26253346035809e999b1a0c3408473069611da654d40f19520c5c1878c7a8e0309e417b87010059332e34b845498fb1cac63e4cc78e56445265bcd0706160c746568c6f01760bdc02786ef222932a6340867519b620ec18e941c99471c9c8884c9d8ed20b82648c7c50711322e1908d06990b1c8c3ad4c6d8efe1ee2633c0d5185f19349164c2b8e4e3082612c6b70c661af4310942c9843012488a4c0f867211da5fbc31b17ed301645e887901112fde1908c7a87070de41c14bcb85da0baca258cd505612e763a382b097272e745e58c6b059a2e4a5e5c2d3058e2e225cecccb18da0b245ce48658a5a028a356c7e30e150e0e35686bb0d7a50f4a15886517962fdc66684ab07de31f46078c0507b20f8c1a5835907052fde61086ad17962fdc607d43506960cb25fbcc210d5a50f4a158bcb17ee0fbc4328c0506960d6420b941307070be41d48c0f188630ec62d817d08ae1da41c182e0984350f44328c4a97ef1aec35e84ab17ee5132602c865179633fc3564bcb98fa0f7c4328bcb285650f435686bb0d7a301422084ab189530162248c05081e312a602cc37056630ca5e5cc3f10cb50aca1e86bb0d7a21945e58c0519992f2e432942b287a1ab434086310d761af45e5827721fe110410484ab28222e843a082c9056231bc0108071051e0f441ef87d30e160bb43c68364983707fc1324c159a320a2a5e5c865285650f435d86bd17963016255844121fd2f2e3568c8d057a2e8410490fe90cb43fc356943d28560ea417c886517ee18bc31986bd0c422f2c4dd89bd180a085ca0f81a328820aa40898078980b1af44de89bb0d0607f49138c2e97ef1aec35e84ab180a33325e5c3a905f21ab4a1e942b10ca1aec35e8bcb17ee12ac602cced05760b4ca184bf78d5a18c43198c0504f60e3c5fb8ced08520b1c16982a918de2e8463383d907ae5104a0089fd1a1230942fa8d00980b18c435d86b70c66188421382770552301410b81a3288226dc4f18a090bf22812602c6330c62109c15482770d061aec35b86750c4207f4913944113c628245028455096a1a5430189fc97ef1ab4319862104f6105c1c7943318ce0f641eb8c9d042e3054a008bf719e20aec6484bcb87520be4356943d2856219435d86330d7a188466684ab179609ec20b838f286a319c1ec83d719be085c60d940119a22fde2fa89fd185d2f2e35e86bb199a12ac3188633084e2f2c1a5835917ee328ca0a8cdc90cb1aec35e8c05199a332c66b84ab05860b641f78c8517260d5c1a58359082e07f45fb8ca319ba331c4328c1a980b1aec35e933b03fa513425583ef19160d5c1a58359082e33f461082d519d232dc6158865180930866108bfb1952338c432c17d2242115c1c1c8650705322ea278c8b057e33daa27c2bb05aa3252a26cced05aa340aa15c6830d020ba423b942b275130be617941e99ff33fc61f544b8df60ab401654498e820ac2a22c06b00ce0d8aa21c3d518f950f63418681091a426ca1c848d287a510a983c2eb260d510e3188633288a31f41ef83d50fd21f8c21582770556510aa23c2ed0659511634086310c6619d4214842504ee0aac1c8883b07b21fa4a21c46106595106341867f0d6e18cc35e862104ca099c6178217035200b4175810d01c60322617c6830cfe0564617543f8d7a29fc56b8a530322303aa1ec6bb0d7a278c5048493137950ee56b84bd15a12fa60828be8a8731aec35e943917862ec65d88adaa8731aec35e8acd168a50de2498b38a86b50cc6658c6b056a3212a19d43318c60b1c645543385760acc6365431991a2e84a17c741284301ac1584d1b8ec60b8a60acc210576305267ecd1b05aa33f2869d08521a64482a0ec3df18d5505689088d3174e12142288457199a105c66353bd8346489a67fcc370576311a64eccff0576327299dd3bd26762eb2a08cba105ae340a9dec2d705a633da9b2d365190a) (ReplayFast.packedGroup 6 0x31caa64c4bd2991532e59d843715e152d629f94b4a993190c34d85f6a3931ffc8e44771820a14fc3b840f5864e03d296dc42d25b5531e862821689371ff424d92d8a98b144403d8210a9870df49bf54c183ae2d0a356c7e90d5926664cc892125d952fe43085c121614bae32192eaa97b1fc42498819290e492c4cb893b29770f0c40354b983160fb23b8c24724ee52d22a8c7710aa152de2d190a0a96b168c2c552ed8b5a14fc976440b881618ea84bc85f093e425a272c65309c952ce147832c92f312dc4bc54b190c220e2a57c653274251fa94dc86108b1204649d891110224a6c28654ad907a1432a55c7fd094a216299fc7990f712eae42f87950b824cfc5d586d2a9531ff442854a7965247fc59b54a58faa10b41f454a38a7e4462a50c8790119504e86689772825467642d919ca93f1f9c41d549d903a216c41c549ba3fe2dc2a4cc3770669525e29f88a11262184487a5495969e124c5b85493809e1ce2a48c3c91f49523e17382b0a80b1bec3828801280946fe32191bea91b166c3d38594a917075c2145489885210843fc83a4a6ff02749bf4a0f94b2021450752ab80ae4aaa536c4bd14d919ce30e8672a90f1fc440c8493123552161ee923d80a60a622dfc5bf24794f869f083e6a907060c1d25481887a51c2a3fc65309ca48945f6547d861e3eeaa3dc27504f20caaa3cc6250c4e109a8abc51f22ad51de0c18424a8eb1fc40e08b9aa8e718943138424a8e30704211546f820a162aa36c067013d120e2418f409d5b1cac194911089073ab40f38d60816702cc241546b855210a2a34c72900a208ea5bac6430c9a2dd2a33d24723214d663ea9358a8cb16849e040f5817603d2a31c7930e991ce639582988dd7100420283890e721baa8c1c8ad2305518621c87f3127623b483d84010faa0dfc1f4545f89f6166aa2ec2e906c9516e3f890c8a47f17143cc923ea8b31ae42798a2aa8af0ba41b0520d8ea61a6c25e920ca8ab1fc45cd54538f321662092c125005951462d090a08f831fc43e0544f8c921a5c3ee9236a1ff16f487f544d851a0cd22bfc6250afd5036a069002a897124c926530786ce4c1c1b25001a0020c2c83152218b7a4882a21c6490d8a251449d912f24e54b763f992dca46f16ac25e92370d855106237840906c12ece21e8bb2a70f1bbc9c3543f84ea0f928a8c5ab22a150f63f98433235550e63ee85faa8671a5c9ce54318e5620eaa16c493273150ae8628212a19307048e04bb3a192186c5d9541f86fe0faaa0ec7d507d52ece34d8bb2a82b125c84e5413a49619c459050df892e437aa08cf3908a23c02a07cf9506063f9a743c7f30fe22d12740ce8106063a1aa06cfef1006401aa02c4b70bce18ea9f7c0e301d200b28e8c657034a4742906c64324194e9e81987ad20554e4e1a1833f10b14d7e08982a924814126824904f0ac239229a8c339066e10a29a6c39326014cee71c85f51bd54c4e37786f70eb54c060e881889f1f3e3c18e9020a597189496552c399e20ac2949c1d500f14a3e1bd85c5247949be14a872b1065491e13d8277084d47ae31191eaa48313dc03c522d8a7214cc392823aa31f190c8c74bfb97f62fe431d51198bbe1a6c43e4c738fb61f5c1c486eba2321baa404c1d718e51836404860d102148863cc92d4a41b4884408516787da0f943e683a6a2a712749c950ff8f3242e287bd3c70f35432632881952695406e0ef84a304ad352e3598977230e19a49254d198d364d225c4cb8926c9203621b880c9a130afca024d078d324c52681c649269910c60e284309a03218493742818ca20a02223c651088d33fe0e6924099fb1aac9474cf78c924832473c64111cd227e320889e99e309dca254ced808e406a436c2cf28190ec61d8886c88b7194422d4ce98ca2491a5f4c72917d1338e05d93ee99bf012486b4cdd83be4a4a4c1c49926010a1e35d898284db09b41434969807a25a25f6c65317d9336e1f1935e99af19548644c6b8b32165c27d93a69457179451545898b4a13a42c445678b5e159c635930c998708bc35e88230d561a4265ec53f206932de7ff82fd204d32ce32986a11ba132b608d859499531fc49cc4c638d1e20e2605c5d718c5257e6bd8c0b12be3ddc1648d84908f124c4238c9f8c36090a64ac019004e03c407c8c8d8ba206ea645c27d063a4f7a233c4670d21320635d85e7096e30063fe8c0098fb208c3484c7b89264b0a63bc5b7037712d425c81ba98df1a5c2d0853f26a24c32635c919128d318e25a84b7013a19742994c3b896a12e4355857c932719744c94c258bae027a605cd7b1b423e4c15b8fc49803075c31d4bfd93ea12f44fe496b817625aa5fbc10f0a9e16525f9c77f21ed2fb6350860297d317fc2714bdf8e761dac3854bd18cb6459a5dec89d15ca1b3a2e1c21f0b852eb6962883a9167198c33888b29743004400d80f48c4318841878bbc8c432eb4635438387a60e0c5448621174231ac5dec31d19b52e861c18a890c422e845d6c31718f52e861c1830f151118c63c9878d0e151886310863095ff2dbc5b68ad7267a2d02318c38315120f4c63e9115009e014c0248c25187e0c545de462187062a2465483d386f60e0c1e983391512507c31843d387a6188467683831512341c5ef831d196e2eb4637462187062a241e986bd06f62bfc5d0833b066e))))) (q (q (q (ReplayFast.packedGroup 6 0x29cc2d08c6f062e3c6a9d7ca5714ee29e42fc8a670fe2192434f86c5128a24ec35493af14de1d4c403949b8faa42529d7c6a914ee29e42fc8a670fe2192434f86c5128a24ec32a95330896470452e880b0faa0edc9d78f26a78f16fca4d8a6710b646749e3549b8b7e121c53b864914e21a7c3628941219a526aa53c48d112d526e94f929714bd43de05e80f8912f207442d90f68b7f07042439099112e14042df869f2936515444d94a72ab5515657c945516e1529e44d84870382555c998953315c1526e0e0916926b3526c5a75169aa02226c2fc8afa9643112c8e08f46912f121c84c91690ca2529c590935915f22d8c5ad8b6d0bae10fc0c88896a6b312343288487113a540c4a190a72aba10b4aaa8aef087e2bcc57b920503224d62aaec21f038222744a090cd048203f44a2912f03de01ec45c54a7890e42648b486512aae529c5b18b5b0bae225c0c5818f02f22cd244bc1c1112e47c2aabc6a910462bbc3f5883aa94f22744a2893b0d5219440e0933120ee062ca53865502f2375459b87d525f9529ea998b2ca2d319440e0955722d25414a538dc1031606440bc95529b83070410f9077292a3702aadcaf7032248ba2abc5572231540ea819537887e2bc28b4c1c1087a4cc423e8b4ea133207424390991642123442d9169278d2c860e0821f164247cc4568af916da44bc21f9170a133121c42d93c721320ea421e9536a78f1124aaa8f46a133216c40e93c70ffa214c428848d23e628145008b35213249943c755599baa182432a910eaaa72dbc8ff8b4caa0b2d748ff8b46a9531a540ca87dd288551d63bf94a8a8674c345b052079676481c5a0481b90b6207440d45bf96ca2d54579947514e1121e243955315322acc8f4933d1561121e24391c10896554c5278a95150a2acc0e091e90fe22ac45cd91ab15522abc2eb8f3d0b7e2aac1838dd303164c3e3ea9470a3832bbc52b843b14b92bbe21e843f15c1121e1d483ef2aa6293c54295051566070432891e90fe247045588b9b1542121c5548823071a23e4452930f0bae47a455887f10382470434b85bf268e2bbc796530f95561aac41d87d50fd6202c9878aae8b7f19440e091e9156250cc2d08945155a44bc0f7807b06f616faaabc1c1087e2bec8ff8aeaaaa74a5caa95555a18e541ea838a56aaa7112442d95051e8d5546788830b1ecd5416a828a4eaa9f3b941598efaaa9b060caa5c053037155260a5832a953b12f454e55478faa55163559094aa870d543dc54e7974e258aa6bc5eb0d21517630192251ba9479624b945c848725044a290cd1276479412152e18f5a3c92157c7ff09fa0abc5c4863a92371fc448d880f0cc64b8248dc7f1123529b602990d69163216c40e88b10eb61c8c4194a6b94da29aa061c02d12e202f434880c302d917fe2eb865d013a075c10986a900b24744411937f1c0a02dc4bc85330bfe20ea4c9c09d0bae22e41bd899302ea0434089917b23d94d360d1934c9327027445c811306f6175c0ba94e729ae03a40d18992a9b325bc4a08943219a201410f865d013a22e41bd937f01fa032c1208c5d037a5362aa0c7ef0c75016632e81ab00b1480e4b89202a28318948a0553f84f609dc215553d82d605d407e859d0b1534ce699896eaa374a5c42d951aa3d31a9443091e8aa77208ca77c6a5296113963f584e4a6bf0e34a7741e1812607849af553984f609e4237553790b6112c7a354e78b96539aa9ac7eb236d54ce35487eb2129472e42d881d239554c61c683eaa567046c9594947a17e251aa97c40906cd54b604e82130316317424080cb29f954ae32185df100e4bac4be8987230e372428186c2aa531d4c54255278472381aa92c42d101d548e49d92dca98b244449d864d0c1a201c2168617298954863a98a568a1f13a42cf850e821f043c91c551f86ca547603882b0aa37110c7a35519965a2b8495d8b26aa2f17145fb551594be341c53c5513a5762beaa88c04d0365543e23f8a88912f1a7c10f8897113243344028241047a03f406580d502e254361be8a88898313048b6550b887e2be2a84c77f2581541e21c8ae8aa0b10fc542528b8a7e4a2aa81ca6f271a2d62a80caeb1136299aa7fc9971276201aa7ed4c3151132f61be817502d6171407e8cbd16cd53a621d94e8a8cf11040eb82112596519aa7dc5d126930dec0ba520d8b562d62846c1c1211a09023f2c7e524c931ce59d929f168d100634d86430bbe07343f986b50ea6483495d948710d625f44bf84eb231a25dc853840124964d2440b8c72a9f3019c01652bb8c9a4aea495c0d1097a24aa9a6c231269953de39387410eb553d62b792cc8b9f173c2365261a4c200b2a79c09127de05c2551c5d10af12a0e5518753150553c638a828a90d3110443446e187121b841454c7b844e31eaa77c49726e553b69d080f280b3135486293a1276e01625d5cbab0f2a170433c867b0b2618d442852c18b3e4b02a70c94129c2421aa75cadf0af153a63a9860ca71f133404e938ea9cf03b40ba54e58cb61b52940d2811289538e385854905ea1dcaa70c6650d894d1e3249346a9bf24ec30652718c1e49c2a6ec79f2955536e7928d6705923b92950c4e7254153660c58212a9af02741bb93ef02e953562219194a9a7168490c5437892a50daa68cb3708662d12a67cb2d299b10ec5784c7382fa) (q (ReplayFast.packedGroup 6 0x173e0ea80c28803043c2118401013a533ca8d4401821e10022a7cb59269606645544401884610041f7844322822642200c85b252e1002243d297168110065938ae9088610ec7a3410f88460ea48b184871036173c4ff8a0316c62db45b88cbd15f2043c5a18495086e1002087c42315f21d4c03d916316da2804502890d0316068c47391910b3a167c5b4854f021d2436211844103ae458c5b6869b097a2dc43f88af90ea64bac3ea807b0c9a0854965862317ee1454486897722be41725fbc44103ae2804502859d0b3e2da45fb9191071e489c21284270d1a0d5c2ca505d96e252549268b4e997b173c211916316da177c2438cbd259e2d0a6a5d0cd12ee352c124884b09ce13a407e877f13022da265ec81b0b9e2dc43f8848716c6108c8b18b6d097a193428084410422062c0d48d1909be24b485390bf12fe32f457c864d0ea6203c286851509d20b4c5b485c520ba417c3d7901c997b167c92445cf9036121c32684230b9e025c0488cbd13ea27cc5b28aab0bf2341c5a49203167932f621191630a02173c04b84df012201ec32685ab0d2e1b0c4a28911197a087c95484bd16de341c8fe52a98c9a14542878f510ea6171457a51fd8c9a1b0c4a2891113fa2dbc4fd8b4115ee1fc4a168753169a144c4b891fd27e932f632686970b561b0c4a2891100f6458c55784bd2a5214522e7c64d0846458c65e8b650b9e481e59e8d071555173e0eb8441042245042e785f925c62d2265ec64d0b561a5c3618945127632f495d8afb1a0e2a1265ec64d0d2e16ac36189451276250c40289411142108c8b18cbd245e062c108842d08823a1c407875315d132f65a084410422062c2e78c5d0196035465e8a88a2831894954481b8846121c8a092070fe607348b18b6d0bbe193435a8af90ea610dc43584e910362da2967caf924c31fcc0e6864d0d6a1d4c21b886b09d249269478b68a40f2d8c8b18b6d097a19345a187fd08824924108807b1036481c5b4891f1222143a924cb430ffa2d8c8b18b6d0c9a062c68c89271142481e40e885b10362144a848b68a283121c3269141043e1a643628941219a481c4e491f8a40f450434c84870c9a1b144a28911127614042119163252e2d0459e922f097a16ac0c58ae90ea61454903921780f6185ca928210a3ff115c7845141890e19342119141155616ac9e08945127645a695d8a84a28345048b185cf042201ec965881d0c9a216c40d88510efe2ab42d284e922d254a428951698b4a243448888a1128a4b04a19514188822a622e7c18b155648bc55744878846458c2e78487013a19745008a051b82264a243c4870b9e53642114c738c921a643628941219a31cc683929f16a131ce5a285f91671173e2e7848708462d6c5ae89ef13da19242fc8d07168e2cec63980970122480a639c6491a0e2cec22085f9168e0e340eb91411011173e63985cea23325c49304dc183a2068c1094c73884602748b185d71322197431a92cf035248b22e7c42322c62d6c5ac90790b7f25048668605252e31ca243c423090e190c8b185bf15661fc42e7934d136a26dc4c98aa896431d3c2d093331559173e24386b51552027432e880915562ac45508a990d36089c40c942d0d9e16844ca8aad2232046c29e92488b7f108c8b189910c4a18d4554809d0bae14e429992cf0eb24d6a243d163155d108e8f484230b9e29742438a770c921a643628943214e477453a8945127616fc5908a790fe23704a909099a976203a6e0c55327ee1f548e0880a9737125c4a745cfa3d2108c5cd8a79090e173c53a869d0c8616fc53b86c52a2a17e44a28a6712760e346e08a6f14f21fc432186ab212a1f54a9088069b83190c34e8a770d8a251449d8943214e29e43f885cb0c861aac84a87d50fd217ec2fb880b031612ec21683e50af2013c076911497372c1c2df4aef903a216c8e5892310a1173e21185bf090e173c53b8aef14f254f42fc8a6695df1fac8e54423a3d2108a2c8cb9b15ed108e24381c115de108ca529217166a47049934423a1320704211945515de16fc35584870b2245a4211cdc10382121c84c8b7123fe2d3c3f88aef16da06442df86ab212a1f54a8584229b832bbc2df86ab090e22746e085918b22526c44e8943214e1a64328874b1682488e0c885fa8b23121c8f9848d0b221a3444e8943214e1a6457786510b7e1aac2e8857b212a15d407587d50fd212ec27185f72aba41de21f8af69b8325148978aef2132121c32881c10b7e554ca8281910b9607ac03d922295df426424386510b7e1aac9ac8aef20ee2cd45b8843d031e1fc4a38949b1b8141de0e08699263e226c5704aef83822bbc5ad8b3516e2374c21e818f0fe24c3a577d31f165a0c1c0c58aef20ed4d6684c81c10b7e1fac6e9953d2a0a4d648b4c48721321a648b4553d8fd6551290bc1c1242d540e23f8b4eaa03032ca9e4b2190b62c8290bc43d242d52965b6931f1665488e0c8869d0382087c4a08943219a2014120922304794f1e5a6848f16814ebe0768c6f166916fe8f485be98df120454445bf8b7e29c49e3848714ee29e42fc8a670c921fc4a8a869f0d8a251449d8943214e295c9d78a7523ba29741c68c6f14de34643a99237031652944074c6f8c92121c34f86c51286429c8ee8a5d14f217e453395150bae125c1bd935f0b222a2434680d52442) (ReplayFast.packedGroup 6 0x6ec06189b51325090e08780c3084601c489f8b5b16b22cec324913f16b62aa468390790b7e2d72087c0c3084601c489f81d7021e027432e91951012084c216818b048617fc5448b07090227fc55845ff81da530a121c4230cba075c04e821303162024038913f166a2ccc324869520f2250c85385fb1a3a1f5425d8cfc821f030c5ac89ed084601c489f8b5b0ba206ec355810f0c4a090c177c80910d2025c04881a3005a152c072857a821f108c038913f16b6030c5ac810f04872cb428a8aa8821f01c4211913f16b62c1c5ae81d708822aa42fc92e3168d030e211865722c601c42e880c3021e027426685330c6e5352087c42300e2030c087913f16b62d7459d86491035043e8e585d10376195c8b186ab0886043c04e84cd07764652087c85b13da22c494840c38846458c0eb80c3085a4654a6740c3884601c435585d103ae4fcc94b80c30fe244fc087874f271e2d6c3248aa90d3217e43628b47128a208c49d917f236d043e21180710d56458c2e881d727e6043c32b913f048602746e984cd23a21f5429985750c1a152c4bf8979100a2804a9689b48487108c03886ab0ba2075c9f9929701861fc489f8b5b0c920bbc55440c38cae281c0618b5c821f195c59689d30187027426691d10a6615d42a5897880e3030c038824323d2043c59a8ab116da1f748ee90a712fe173ea748af8849318b40ea91588487030c038864d0492108c12186a923d22ac45a1821f039a1fcc2a78b71092a4ce45a788230b9e25f48cd92dc8b9f19346a5454f8d525272243c37727510bc623e8b50855f13e431d42498492108c354865703ae4fcc038850128ba069432680c30486458c2f291e9140a280457c8ab116e210ec3a99487169e208ca4f829909c237443f0848115120df419a832d01c64fbc1789191055e1c2a124c4230cae030c5e887fd1902280440e86a9049101c68f480708487458c8f48b348187030c12184870a9e2cf4a1e8b608a9f121c12180c30d7e01c408786490b561a5ca2786c31682251449d854f17ee341c557454f8c921b0c4a0918d11de18145a6448784861afc0388501021e192459785ab0d2e1b0c4a2893b2a31090e06186bf00e2043c2118243090e2d845558515a15241e2243c4230d7e043c03880c3048619242d58697289e1b0c4a2893b090e2dbc3f8847115ed121ea2783ef090d11c63a9843b101d090e3248b2f166616ac34b922f097a1b0c0c589451276244457087530a1a485c28a40c38d7e01c4087864908461aa4061847115561a6412186c488e3030c21186a90d7e01c408786490b561a5c3618243928a24ec32b85010c92546412187d51ba2375456f805509c21bc48369340880345a454c4243a9d24b7457440c388461afc038810f0c92090c0618b65165e2bcc55587f10ea610ec177c6990f79030e34b864908461afc03886a903ae195c08782430802030c3f885ab285a1b0c4a1880527e611c4216843b042a27044e18a8515d6062c4a4882318ba032c06a8a89293e0df41778299065511c632486c3128a24ec3548501101e4d1c3a987d515d63744411890c8187192434b85ab0d86251449d8afb0ea6426430b80c28803192434b85ab0d86251449d86a908462cdc4e989d715c21fc43a9880f018610b427384e91292545c59842438d52195c0eb85e50c921aec3fe8c810c76139c20080c313e62cbc5798aab0876087c34c86c5294e090a061c6490b561a5c36180c31289100640e86a90ea62704124c85b222e20ca061c9110cae204496b851280e3043c211840101862d8c5ad8b71166a2ac404e865d0fe201c45b6864303324d2c216843329820862038c0c308022dc42118b5b013a043c59a8a01140a179435491d100b201c45a181cd26722d3c411865d013a175c22182190c66173a038c0c316b61004038860f08462ac410f8a0106f638142ff80fd292a4174238824880e3108c0618b5b013a335c08786a900b20a6457c91d1166a10045b88a01140a175c1bd937f1c0a47b42ff93ef169e01c46bd94bc81871004087854f0846043c0618a0316412fde7438b6f29a2463a590c09d0bae197422191f5043218dc91680550a65280e06184230cba0274324810f03ae4654109842d0316280c5b28b2f16c21fc49a74a038186043c34b8423013a19740eb8213031646542168649140627fe5578ab3152a1f7468140c38c9227fc061920716c9239e59b8d07164d030e08789ff0846302c2eb86970d52016404e91d10bca19743248443043218cc31b81d50a721d3c3ab88e718e61b144118945018624ec4e084c313b1239e2118c0b0bae1aa402c8cd7013a47442f2865d15662a544da88e7161e030c55049ff88461974324810f03ae27fc5978aab0d321b144a188052a5927fe08786970846027432e81d70426062c32489ff14071b144a1880518ba032c06a94fc93ff108c04e865d15662a544da88e715420dec2ff48e78fe21a5c324942d164252f22a7c64916ba153c4738b3b1037341c554454f8fe22d5459686490846025ca67854f0fe22d5434b86490d52195c40d8aa8921b527c27048e796aa239c5ac8b2d0fba1a5c3248423121a10b4108818b246124363ee87f10d2e4d1c2d0928f16ad239e21181d70fe22d5434b86490d52195c9f98aa9299e206e2fc86c5168e2514411893b10161f54a4f84e11ba1))) (q (ReplayFast.packedGroup 6 0x169451c4be98a12050a5e8c5c90ae92c862f487ec961b0e649804aef8552437a501c27b287d27fe8b18a3a9327046c2dc85470b2d243683d92dd14b923be34a943891cf224c48348b18d2a17da435c37b02dd20ce2a385b70af5206e2e487b890231ae48d8480d8b52041445090cd0ce219b495247bd89b2180a30dc547244104962d880832275048609081248bf718d403c45b585560d9a289c28f0669140e04285128803151c2da92d4877322bc866892112824f142c5427f8b521a5c3618941219a228410dc53f040b041495241f38b6e487a087c5c52615030e27992b280e71d5c29a4071884601c489f80c3040a01cc03d810f140a280459a8af90ea610ec10d827f03e6080c55883b91292152c2e7427fa27e2be421d8753156209fc1dccb6d0fba47748c9860c84ff44fc57c87530d56195c6eb86030faa12ec28184e916d2151c2e7421ba27e03b46378ab0821f108c0398097018601c413f840104fe062c10d82050186193406585fb0b7e1fbc5428aaf152a1d4c34a87dd021d09fe2118073040a09fc22192cb0bf6086c1dc45fb84fe086c10280c300e203b454485fb09022a143a986b5155e2a6434a87dd039a1fcca9545fb8c9a2a544c888e68803140435585d10b9e15e43458be9107509fe13f821b084601cc1dcc0c30a0201c404b86ab0ba2173c2bc868b175909fe061864d019609fc1dc818b0b7d0ee603880ed1512039421181d700e6024404b820504fe3254240847f13a62ca48c88971075f0e640c4421b884601cc10280c30c9a01c4355821b088610041d781f30bf50ebe21180710d56030c326820500e6086c22184010cae025c10a8dd70c06074439c83b9096a17442e785470a960eba200c61b031607cc200461b812e03b486b814b02ba039432b82151bae180c31b81d1077212d42b68595075f46444e989f70b4a0eba10dc42300e60814061864d00e2075c10d818b040610042fdc5010ba2173c0dd85790a8e152c4a484d70dfa274c4e089f70eb61d4c21d85a52095100606580e50b7e26dc4da89488437108c03880c300e6195c03d86ab2346375c301842d0faa12ec10d84010b9f1aac8bb421b897619342a3821b0a061d4c5428af50d3214462d2928127f9140e326860d2182144210dc5490a8e19fc25a85e509ce13a44fb821a8803108c10280c30c9a01c4076827f15121a643628945298a1d4c177c48115c101ce2118071227e08141778b35018601cc5b687dd0b9e108c038913f16da081459a897f214e4774558407380e6108c038913f040a0bbc59a8b430866030c32685010d562be4221875309864984679897d0cd222c44bb896716e101ce0388423227e0bbc5008a050ba20814355840103ae4fcc8e885e502da15ec2bc867f0a9615240168073043510069d78ab085df01c42e882050186193435582ef043e1a643628941128a4334450893b080205b42bd80fd0a7a151c12090350c362cc42388af488030bbc34c80c30c9a1b144a2893b040a01c421180cb01da16fc5448b07031612041088ae1166e10b43a98b0c85df01c42e8827f2691086e0eb865709ae18ec3fc821a84ff01c42e881bb040a030c32686ab01da03940758b07152a26d45428a8921ae2acc3a9827f297a2a8441182ef155a1ae42a38115005a25c4a6b42ef8b4a3b6a102c0c30c9a108c038913f0d6a458c10282ef16862db457c81cd0fe6177c3a9843710d6139c2748b690b72151c65642ef88460bbc10280710186025c8b185010d561744281857b0af2152c27184010fd2472c84a8c728a0717440dd864d0d56039420086990d8a251449d8b0718e64d3484a91910faa270440689d8880317440dd91630d6a2a6455789b508022a140e687f30d2a46444be8753269a25dca958aa10faa1b3c8e58ab285df108c038913f05de458c5b685df040a2d0c96780c285df01c42e89349040a108c0388b071d0e030c32686ab01960bbc34c8c730b7e1b1484a818b128a1f5496d821085df01c41028423160e3a1c8b180c30c9a1ad454c8aaf039a0bbc0c584010d2a177c4be897f130e461c8538dc91a3a140c98642ef8846458c0388aaf0d2a081454c81cd160e2acc74380c30c9a1aac35a8211150a10b43a994872a56526c5504205884601c489f85fb0f7a2814500844103ae458c35585d110360bbc072815b0c4a08148c8838f244e109c212868d0aea0d64a0087b88f7b108c2fd80c30c9a140403888110f79206e2bd84b90d1a152c40d4811812e458c35585d1037620442bd85790d1a152c27186f510370bbc8c88205244d204622080cb01da03942df818b28ce0e3c1f28cc707d11ef6211916300e22abc34a89b5136e17ec061864d0d56174417786230c4a08145778ab30fe21ef42bd868d0a96489ca3347bd936e03940a59467269a489c550868d285a16542d28aac8bff12949c984288bf7108c22082110352068c0eb9141248e202431180710ba206eca7d80e5005a044c12145bf8d32428c62e424385524a4a087d2e90bf5030e06180710846174408782430b7e197404e844323ea465431b81d10a6613440dc45bf8846090c32e809d021e01c42e881bb018644fc6e085bf160e17fc50089928bff3a1c211865d013a01c435586490d3231cc3629095128a1f5449d880b100e10b43a78d9f232916fe21182430cba02746e080710ba2) (q (ReplayFast.packedGroup 6 0x52f64018f08a977034c51d54a786420c2478554a585f203da473c8e7034152562fa804110ef05f43e283bd10ed52461308070a90f097ca37541f8316507aa3fd2bd1b552c460e28b108b7719642dd931725a951c632a80a6924f249c68c546f822e406aa33c26b04ce074c92a54558106169c0a1543fa45618eaa1ec4e90a7e5404850458f89d2169c2c75265903e499297dd2fb27914dbe0c88d1ca58309942114927924e228496052238d3a488a42bd36f10ad44e60c8864522714bd6068821b11124bd2a1cc0450142006c07954338d3a064411e542d8b4e4912a15c69f01a252daa09d1bb1ba94ffe3548690a7ef433497753f583a6127492a53df8cb61a9436a51e186da47828cdd19b0d8d22360e9825d11194f7610d88a2a03b12f480e53db822e454a9eac68d0cfa172c26880eb0aed4ade35592b6a697074c9a551ed8e5647b29e7c27b04ee10826c9cff50a12364a9e2c6a7099a15d29e0c4a9024e2164345868f0b3618dc12c53bfa6c60cac54453b1a57a0d449c14b0b96161b120f5c12d03d54ebe13d827908f14e3e2f483a4921743048ec487b9bea04b46aa408b921621ec0454fbfa1da037a06cc50901b1300635d8c00982b4f747df431f863e1c6c60a537f84ee09e41b1424983a209229adc22d04a14d663f894ff28953ad675a83cd29213e661e58f98a26b0edc7d248e38b5a12f4471478b8f164b5236dc25d0db507e610681f90c75289e01a8a27226a41aa87ac8a112ee43d430b8844817f189405f5355845e4d52446c88d07fd4d5624e909ca697097432d934b1d914d3e07e901aa69702fc12950ab83aa025485541ed838a10e40f64d9f8c5a17ac34282590aea15ec02892bc9a03173443086a510721164680868b1b3d144632384e90a214d26862945ca68b1a84862947ea673039c077802ca667077c5da51478b424f043e18940976b094c8a382588dcf3b5418e8f4087171b7c373838b0515290e2f385e90d0a1a1c5da4a2394463a941e18eae94470f041e68f44941f283c51180870102290a507ca0f14f54c4639284e295cf1d8c573530f8ab2141c26346db8cb61b6a2d9c5830b65312e313841325d131266258c490c751b8646890e1114a1b82781c44f08ae3c0a985c76305c94bae3a092e9800e0ac403a863aa1c7438c14549c78a4e4b42144c9c705114b8e5ad85a716d13e7600d801301453b167ce83c907960ecc7624f9da5c60ed41e68f9ca5c73acc1db8eb8a5b704c46fa52d98036004c04f4e09a7be0c841858e0889971f243e783ea833f132c0cf52d7882a0a82464c01305d64452171c71505110a8e15a82888013232446b82a300120b8a969d3bf1d8614ca2eac25f0ba94b46392875aa59f196436952cb84c20ffa954c65d12f200b404a8532a54b08ac1285299824e09ac80d421b9142433410f821a8223075412d811104a121c60be85f50f8a067443887de8997239c265419b82fa066a948c2b705923f1a943c729250d4a3e2a6859aa503060411a52738d2a1a5c34c8abaa4c70af46ef46e38b7e183c37152618c924d12371c21f0dc63172924c69918ba20144a186c6a47b087c324869927a948c63249234a45b45a48cdd3db0289463e8c7919a870f1b941c3521f8662435a05fc219042a019c02380bea42f012490ac7270531481e0698c2ea4074b2c21251fd8cae06aca1543a18f9a0e8207dc81d10b603ea8f6c3e32479475638989551207131c48188c29c2b082404f4e0b9c2a382a8e8c0850b5a00328e2c657238940e63f584588edf1dbc17b4fa59f4a3e741df90389f4b0eac1d98fa48b1b22844bb858ca36f00e411c80d6a3630f7c39c51a59f163e8415f8f70a3373b4476a82d51db9464e11c8a8c9c2b0c3c18e831b1c6d382e70a83170642382a70acf95062a38528c7d18f05960b1c79f518f9e3a0b3c78a517f903a1a9442e8836a2ef0de431887b6a2d31a5c2d786c68f871ac434b92d08c231aa43e145858c22161443e458d8b1e163430b9262a2bf18dc12849938f32264a764c1d304ba095a4a9c30b12a53ad676483cb1d6945660e0931ea2831a644c6513f8d321b12330cb4b09262daa123c2471282198289dc63f26a92c361188b0c916318fc4584b758c922dd268cc6411a312f2e13b8bca962310e458851398d3a4ffa88bc5e5279d42a632691a4a147194493950898b4e4ec2471c64111c523862cf88e090af4a6442b4e058a921dca423c22712ee433440c88468d9307347024661820a16a484486c90cca1984305824524ee51ba57ed25f15f942662d893faa11316a436382471281421e3d685788cff19fc31d4c9f89ea14c21dcc5a9020a191c4bd84e912820ee445090889097127c96c4849a19a25dc424884b0ce2327a57ec9410d8d288e511808315f941ee89c81ea9d170ba41bb83309bd337a409c8e8aa0db17ac2f483a2a0bb172c8ea504b85e603220f7c08103dd22ce32581c1092a1fd498a88b30cca421a702c7f5210d10d6969899a83df10d40f74d9f8e5215d267fc10519fd091e45090cd020a091c1228619242923be32488ee9af722cc0e086490fe2504ca704d4b8c6e10a2491c81d2956248c41d4d03a8920d9a663c759198d03d602780f499e7189c2154cc78eae1c2a65ec0fd206932b641d87e30e161fa441d4c818bce4c42639ca3518df16a45ab4bf78b62) (ReplayFast.packedGroup 6 0x26f407f87d913c506fe0e981be8fb31f644cfc6a919011f663ec8627045e1afc4fc84b90bce330c4fa89fd093a42745da910d151219744d1920713dd1f664cf860513f2192435e89f5136e27f4a328943128a429c89791dd13ae260ca0281d30fb226b24cfc4b90bce330a4c5c44121bd23ae31c8bb48fb34a544ed47c393ca12f44f347518d6e12e42f386a518f9091610f82448c27117c78f45e3813a42b22eac2d5059e35b22c5c37923c912b64a691e70285108e2ef863f228d091e40c849111fd070e12d81d3038508a612d81d32329070e254936c837f096c9b641b1896a00640158bed19661fac0d841bb8ba203b42bc41938cae1aa430140ff8846268c4e189f9003212e401380ff140a16a43248247141220643f8819311d625044a18945127624448ec89ef0cba26dc112847f0d322a241bc81bb13fa06fc4fa80f30b16451c0689347100e0b545e341bf8b924f120ddc2250bbe1f0c4fa85c90375064e3f888190c92268c2d489c3133e12d42568019096e00844d6809f087e0204a128941128a25dc49d8911225e2114405880f23b20a040f487830f021d3c3a889ef0c26070c0df80050a6e172432a89f513fa451c3eb8193045245b2123c929048d162e3ea8917100a12d411291b52856062c2fa8e0881ff03fc226953c81ff108c4d189f9141220644db8225160a03fc4f742478846268c4e189f9137a04142ea89ad048e28142c5898b1411162e226858a848f04142ea89ad0bce12dc2d48649048e23ac249848f128a28244ed89111802476432e89ee8bab194421f8b168847108c50285e30baa26f43ec8b0513dd1f66a4889ad1386006437d86f3004214043a980870eb6029442e8dde8bab217412f89c3096a006437d86f300421f642ea9369279626b44f7875b014a2ff43a980871b95178e2118a0514122b1c3f889bd292243244d64423938627e42118a090bc641d44de85f9136d41d6a9690748bc716842f1507594121fc440c864911fe1b0c2488941128a276c4bb893b28de211412d877f135a10fc44d837b101e27bc3a790748847108c4fc4bd384b651ba211c929137a108c4f784e90c92323442d881d13ea51944a090cd11424a7c951947513b5108e49489bd1816108a475d52d0d851f6632d826111d5178e64689f48847108c2f0c6bf04c9162e35d86a5103a217438694bc89831f6441e40ff89d226dc095899f0d6212d42568019004e17344fa80f30a7e168c068869f25ce2fb40c591b511462284a4b89310b161e0c3c085e10bc62f4c07f8103097e1302973c9f50d3e14fc35889fd17fa177c973942aaa7b1aec40e86a5125252f2a96c699136d48de31f92369f4b3c0c7944e098c0e27f2645cc8b1c113e667d28f9907863e92a95c2b106d110d621a86cea5634ac49774fc785a60b047e35529992a30ea640c823190117362e681baa9c3195c3014c818d7a08bc64054c18cae5382a5dd4bb2981549634386810c752c563238b1498c719f46314dd18d523742a90c16101ed546e35286d2aa3323f446b41098ebe0422a8bcecb04723952a8ac3231841542e0978d288d83354c22b8d5685f738bc70682fb1c45143e27484bd0a7e143c360858a923324642b151a1835a4682572c81924962b949e4550987be11629cdd39b05310e0624887f507021b3a9edc25f27b554163ea911e92f314e429a84d112f1540609392b8a9ff218449e54fd86aa164aa7dc2b5202149963f192649a871a740c891be933b1a342ba4381933a0e025d5c85f17550e060e283811a8553860d68606a2ab1d4c8aa84708bff1ff42ff510d83a6096c88652f58b464bd22b2c9150ac953660e9811704a1458632d9160a2a7049c8a95089a112187433592f2a7bb087c9ee91b49f971aac8494fc38cf61dca7bacf75201e3f2c1598f9e9eeb3f0c7c882bb1ee93f0e15a82c71f85535e6cc8d7f056635ba4abc95706c945e68bc8f26a4f7011c93d5069816e41a2907c439241d1e263c48772a9ab3f341658fbca9a312f447054cf9d9a0b2c77954c585923b327b9c2cb1ee507be32581c503dd07d610381f50c7552f6013802b046a3202a47c6f90eb5423604288e38d36238a58ed3d908b128be32a8dd11baa13545174b178102089c846492f962e16944974b17963a168458b4771839a1dc28abc56f22ad221e31d8415291d042639b858302121e1c47e88868117017401b87190a0e4c3c09a808a90e31c644385417889a0e9a787c6571ba13c161628eec920f0b144834e9f808a056c96f445f8616117a483c7350a121c64a0b895488bf52ec17c8ecf120e1404a628f051e1e3c046f9804f062e3bf422f90d707ba3a7a787d4bb1d9e533c78782f91be6328ca5e445f99463c24020845ea99f0be43959115009e37ca5d4c04117515316a5d8ecf29870be48724907a9763b3c17c89071e12328c6f94907a9763b3c17c890700a6336c86b8f0f07ba200c7804907a986354ca5d8ecf05f243947828509006e531474f8df308bf43947828719009e3ab486b8f0f075217d45d4890708be1f7c40187c51e020f4477f54c3a986531618b8efca98752ec76782f9009237cc0ad8f9d01e1239e14980410bea239aa53c06903f6027aa0cc2b90e6a018ca0c4c9182fa324229dc0b70a7537cea538df30616380aa60cecf06163b7aa5dc31d06063c2a55dd4bb1575)))) (q (q (ReplayFast.packedGroup 6 0xea465f82e319690d261a4834119762edc64147338da230e21e2c37707090a7e2f2829e86bb0f141ae46e58d0e19dc41d46618bce17ac13b806b005a1a243428cd5013e054c06443f79c2a30e21e2c7350e66320c1a18cba875b14247e643859fce2a22171c5e90bca289a142c2091871015602a8ca1061e0b1c14288b711b60dc4650428580aa3284163830f077e0b8c142435d8eaa1ecc2858cb080ab0154641833f19561a2434384750c5a0d0412c8bf10c521a141a1859b197618ac9c98c0906ba2b0c1678cb50f5e33021aec661092630e42c18105196205a451f42a3808a18a430f80a5013e0574298429f8a0214242858caf29ea32c2144c05d026602320d9c35b197505ee1d68cb480ab0efc171817b00aa0d1415a827d19420c3c1968adc8113056461c4055854602241f98ca50bd20fbc2f583a7089a22ec5d3805519420c3c2424055856a0a8c02a8caf00862fc41448cbb068e05ea044c2a3116a44b40bd82b5112a0a7c39b806319760d745f84055917e24e445e887902f60ad42f285eb070a2f1401d8055036602245c741b38bca500465a873503660f142808754878b1a142f2867707ed06ce34385e50cee14845d6408980be1b941e28089182e078c0d946e5825a1b9202ac17b056a012c02a8b8f182e017c0f383c51f8a1b9609c8bf1068a32821fbc57b09bd0e1645f8939117a21e415a85e500a20e1465a940126222e3c280803500be023c5fe81e3180a305a1d6c803197d0e162f280510e6a1d542808803258a32fa151c2e3054505ee0bd82e38e3632e20bdc17b118622dc315842d0c5a0a7421483ad05470a8c0178035007e2e3c60b82a5a19e30e20bdc62b085a18b414e8429075a32ac1fb82b50bca0e140bd88b505c647ec1528cb50dba0a8c0218035195e50045c742e3856a1794000805f05460b8c5c78721196a500465743ad87520eb48368ca4870b32ac1fb862b085a18b414e8429056a1a2434385e90bd60efc23a83a7194a225422786e50709444e02285e70bd602dca7c50cf8bca17ac0fe81b2a1333f9c63c830b18c93f9e18e8303197130162f285eb2a212e4660c81e717210f1615b8035078a079c60282a28b6704d42d94e2ba7ee2502084c131021116ce2ac85b29c4338847f3831705fa38aa7f3c3151c433f9c190830b1c413f9e71b83091fcd342e2b08d0aa11f15746875075885a085a7cccf991caa417c2ae90609f333e64831855b1cc53e662ac85611cb5296e49d912f14b53ae67208eb91c893d462e682669d73156471f4eb5a26a3e62513c7230fd9249675a83c1077e0f0c75c44698e6e289a233c46908cd042603181088b673d4428390eb124a16ca084c0ad021140de3fc91329897060c0d94305a67638c217dc2fb060a3e2c17f8f7e860b0c441828fde90c7218c14549598e1e1ccc4b689590ea9185631c8c4a863f00ec18f45858c2a16127e6c03723a9246e324891a824b193c092426d808609b27e2c031219d23ee17e88fa938718fc4e141ed8ca207b22f0c23f0bc11c7638e94948f13209c3c446458c8a4dba7bbc65326893d4638c930e9c2b059470a4ecb8d2e48da573c30115cd32461de8c909ce71914911478b8a9a1e2a5d4c71d1751382602491b08aa30ca465140c7818e154263bcc7701fd1bae30c86ea995b1aac6564ddfa6fe4c1a6c2c1c528c135fe24b94408acf1a5c2b344718c9a11c2659c0ed29312f463558bd097371ffc5cd4c958d4252ba646c6a9293d31fe7a38f2505a631f4a178d6698fb3c947a382bb1df530ee34c92b0985f16bc9164c0b855610a2600c1d327e6042a5fec1e7011d25a63b1890912ca1dea447c7130ac2223c4b4426d8e424bc41364be980a60f7486b4bc78e3641aa5cbc2bd0576535a3dec6a70f790fee81b83fb20852c5e58b8b97211e0b541698d84972f2c5c6bf8fbd05ae3f3258bcb17172e0af415f8db4972f2c5c6cc82c520212c5e15d82c305823682505cb171416469415d82c31f252c5e58b94d5058e0b3c7e24b179ee23dbc16a8f7694170acc15c94fa93f30a5486b86ef00260bda4f5cf5b0ac23d424f4c65d0136084a4f3ce331c220c4c72c48df91be0dd24d2c3712226225247dc76908ae0b8242ac85b265d1f663cf93c08f87207442d88548ea303b42e881bb0f7250040b744879b924262066c69d019a065c11e41b1a6be445207fc9b70f861d4407f81b10fb200643798a05151218142438a09267a276c9af82988fb306c410f875101fe08fc4fc84b50972009c0108129140a268c13387d90c921a6408285a91ce639d43558c3b17a225d436187ad019627bc4a68e7723ce2fa23e1c751036227e417c87c3136e087ca9487d9940a27d44d1864904fd1f0e4db8c8d13ea0be464a823f01aa1f0c60585d7140a16841328dfe8f871f0c2d0859f14151f0e06a821f047e12d40388a0513de09943248c2f18fe27f40c581928ea354ec07f45cd8d4a1b64a8d865b04c503fe07f89e2836323ec4f380ff0ea226944d987d913d606c44f48191003200ac0d984b51d96173458287c291f703fc3a887d910c227aa3a8c7d9140a26f411787508143006401080a1004e03cc4d689f5136e268c47d89ee93cf26f435e81d313ce2c5c5e3865b172e50125e3c7d914092c5e49489bc93cf26f43ec80ff11ca27aa4f2c3d112bd270e0c893808fb3) (q (ReplayFast.packedGroup 6 0x13c65385e50bd62e3c02d81b7182e079c1e08a5c80b717942f5862d0c3e06e410b40558bd217ac1d28ca5006a31942f2805507560edc0a98ca680ab023c5e28055171e00d4632804f0066328490a8cb505ae016a0bdc5e50c52187c29b85390ade4aaa02ac03518ca013c90b8055194e00d4632873902f5023e019803518ca032c0478b8f0092487a047c0cb0bd217ac1d28ca5006600d4632808f034206cc1988be8836700cc65083150196305c11c8331150d068603d803518ca18b430f8ca70342305c10b823903ce29220d0c5e50bd6552a0a9d3e5197d016e65a807b006a3194314861f15be32bc29b850915c500ce01a8c650d121a1c2f485eb00b600cc1e883a50746101c23a403380b600d463286870cee1b5c01a8c65006632940478cb906522f14342867715be32bc2be8561165d023e01a8c65076a0edc60b91ed197d016e34386771076329c02d8b8f006a31940198329178a00c417c862d0c3e47b460b8217078208e40f38a49148e0f641608ca51906066c1a0889317e2220c096808e8067016c5c7803518ca18b430f803319b6305c75693d9178a0f7c11c8ca7042e079c5274033997e00cc01a8c6500a632fc5f49115194e1c9c0d04033806a319460b8153194e43946578033196a328c5898bc507a2329411c871c8067305c01a8c6502a6329c8728caf0bea016c5c780330c52187c3a785090a6e06cc0f1826d178a013c86b8cb907520f444388ca484db179458d86850cee032c136857d16e509b606a8ab6836718a430f805b0e9e14dc5c78caf0a121a142f28677141e30e40af8169178a32c42bb855b16e5054e02d8c170c5a187c216821700b62e3c0f3803518ca09d42f290e5195e17d452c82c105b2320c65a87270e820d7202dc05b00aa00d4632804902a60d146558c1704ea444c5e28ca70d121a1c315862d08ea08e4372873907b2329421283f1089e2a5a0a9c05b00ce054c6768c388343200c65a405b806a319402d8089a3da1b9202dcbf100aa329c01a8c65009209d434486850bce17942f5862b0c5a305c04482f906522f140648cb9015a00e411c802d00b601ac641826f0dca1ce41ec8427194a0fcc0be8a811362219c1618881196a037ca008561195d022602a8ca7006a31946108c2b0e5605ea02ac03518ca01248d886e4806b00d41448c16806b30e40d08bf1007e022465a81b3006a320c15c873500c64e241714035806a059402a8ca70412029c04486290c3e198402585310d1218b419f82590e3e09a20d9c055194e00d410481a117e200fc0448cb5070a09f4650832b059601140ac82e3116a44b43b08cd1190506860448035070a0154653827d00ce068461c820903660a8c19541b380aa329c01a8209195e09f41c2828500ce022465a82f9014e0a8c2808bc50682320c15c826d0ac232e20d0c055194e00d40d08cbf00ce00fc2f2804b258a14041fb8089196a1c5465082cb05c622fc152893919062b140d9428582a655220d0c03503420a140a88c38850b06841c282f9007e022465a8715079e0a2c45e8909006a0a141978caf17521414658816718710cbe01a83850d121a142f385eb00960a94641827700d64fbc9144285878a06861c282f9007e022465a8715079e0a2c45a912d034232bc142834719050a960448cb50e6a0ae401a804b117e24e445a912d070a09f42f288f717e20cbc271850105490cbe37a9113065d0d1e0448cb50e6a0ae41a388f717e10d1e01a804b068d0a1601a804b00aa329c0358285013d0a9638a82b90e6a1d520d0c38505f200fc0448cb50e2a0f3c14588bd121222ec44980350bea0a4c5d485010aa617940d08a3a81130a240448c168343029c7ce81e3034203449bb8bc4851300d402382a48113022401a8055194e0a24658852d050a029a144c38504fa0a24196434780aa329c142946c85130e1417c80350bca500465780430e420f2414588bf10e632bc17c8cb90ab2450c3d28cba811f02b48db4089811230e413e8385006a05941954089811200d2046c501014d00d634286290cee187c5c7808d011e32c41a38bf1026a0d2401a8725197215d465785330ab2141c5204035811a2e3c01a82b719061d0413b828919420d763d28a42806b0d240478cb1171e0d1c5f8813500ba18a4342859506ba00d41718a21144a22f42d294a086930e14144837719410d1e5c7828919420d0464182b7006a0d22047c08d05121ec4650408d971e0e1413e8cb506e632d45c7803505a20b8c45f89390e2a02345628cba811b32d4046812b171e00d416882e3117a21e41448ca106ba1a24316873317e201740478c3903c609a41a382588e670a246508cb5171e00d4168834985c622d48968348811b2e3c01a828919420b4417188bd10f222d4896838504fa02341b9c29f06650236046805d06922fc2144cb8f006a0e1417c82c905c622dc46d8289158232c2144cb8f06d60a241b9873285132e3c1448733996a1eb46604289859200d417188bd10f20a245f888bf127222d48968715158a32ec1ad895519050dce1c2827d053e0cba1aec35d06e62e3a38fc6d119810dce650871f196204fc01a82c905c622dc46d838505f20dca1aec35d171d1c7e3998cc086bb00d465c871b0e3e32d416882e3117e24e41ae8cc08e3f19dc30f87af0f621b4a171c38505f241ac141871f0e2a) (ReplayFast.packedGroup 6 0x12e42c980fe963f2c7c59182fd062e3e12591cf9506163df258fc30f063a503a43ac8751c5e0c5c722487586420c548094393872621d258dc0bb0ede20e2512c0bb14492c6605d82f68997208c1ca87e309961f4a584c27915892c0e56287b694d729ac5344ae38f761cec3df492f925e2c9458f85ab16312b2625b859501fd2b163cc80ff0c611ac635894a295832b0415f82bd1a692b0669582d71c392ade55b8e8505ae34f255bc2bf057a351254bcd2d1c320b1471a4a878046005407c4a818bca4ffa52cc7070ff200b41ce87d29493553c79245958b8a16520dcc017005206e2523c0bb0e01290695e8254944f195c3b04a25808a03e2511c45f1e15283e09380fe93d7151ca0147618d521d82304c6a90c1126c60eb82170c4a10920c3c187046926969ab875a92cb0b4c7d1495985ce4d5c50549558046005407848f7a3c60bda464c72b25fd22fe1b5813f026637a245dcf611eaa14147ad484b87be4f623cec79d0ff6212a45bc48516064c2a351c6a329c91cce3998996916b22f445a88b707b622ea45ac8b5117b22fc1d588bd077e0f0c76991ed1e6922fe7939179076a0edc75291ed1e8922f679383c11d45047e08f909e917722ec76a83c91d4922ee1df83c11d3522de45b83cb07863b5245bcf45077e3b8a45ac8951446439c00a851e912b014ca4186f1053122467d28f0308a23bfa441c6a9212921fe411911890f321e416682d31f2521e680882c91f4115de32e916482db1a3433e80eb0b7204642bb804b02d9218e06791e090a7251449d8943214e191c4588509100d12b6256930c904f085c10881d304cd1d869db90d68e6744bc6c2818b03d91c7e05e800a8dc3051c54346d78fba2332330c1df09464afa28fc3d90e710ffe38c803d098d0fde1f8800d1cea04cc78d43f187e204dc09f8d3a87e3355409a8e6a879f3c6c6ae81391bfd0f1642c87a910a50e2e1cb87d2870b27ac6ff4377904a209c3c7939e86e72494a418eb486e309dc13c836086bb004493c434981da15ea1a3c199031e29d2197c01324a10cae75a81ff1d8906560ca8aae863f005405143118d3225ea17fc25d07fd0b960de9330854b014c90a42a383be045c12c429f8bd64e3a145c4a326950a2624e92be84db09b46858d1485071c6c871877683431c6ca04894a8337110410b417b8a42490a059c695268d00d633b8687006a20ec3ea86870bca2a1457b823929de233457c403b9a2e34844018cf8806b0c5401a82bd05660dac06586850bca19dc01d8c1102f62e1c63c94010afa31c42b08335232500ee18a8035057e0af415d8283034200cc13c80cb0bce17ac0db8c1f19f633e45cc8cf5007208e40248c2b01b633bc38c805d12ca0bac442802d21d2019c5fc4035862a02cc01d80cb0d0a179433b80352556442c06d857b1926148416b8b8a806b00ec64b80b3182600e41418c9901960ea43428677191e15f438c856100ba25844b290eb112222141498c9b04720f6487480e1151a321c5f78139051a066c5c58035186902ce01d8c1300720a0c64c83a90bca318418882cb0592324c5c59401191e1c8414588bf10e6325c02ec75f0ac21dda01dc03b01960dac19a8315151100ee0d08033007609e41d483150472017437283d907be1cac4648289172a2e64059834b173d0a262f385eb00921e1202ec6870cee0b4c16b883b04720c5401c80cb07b20f7c6708cf504e605f41a680db17f233bc056805d21d212bc86840db8d0a179433b92ab2216147c2bd403b87520684019803b05061a1c33b80db17060b4c36b8c1e81b709e406586890d0e1a142f385eb0c5618b433b804900d600b41a6834b05e60bac42c825918464394616829f0afa0c645848ac909262c8a01dc5e50076304418882cb059230a45c1834d28022f9c61380ad025e1c8414588bd110a0a7c06d4283834200cc151828918220a0c15982e485070a8c01d828918220c441528be707520a0c45b88db10fd0b961a78c12854b06841aa8032851306840198355051105ee159817a85130684019823905120a9415181a100660ea4056812f069e318418f8c96854b0d3c5f74289834200cc3b682790d0e19dc14482a300760c540d0803304f21db415282b307520a0c45b88db10fe300c38a83a910c50a9618a8beb21d2220489182a518ea0b8e15f8760854b1a1c33b8289851220ea151c1a100660c5454482790bd2179c1478630853f30b42b08c26851317a42f39304850b282c56e403b807600e4608426d8ab6423a0d0c0cb05ba0bfc1b5805a82f70afc63a415391a22294648408f87161b84172405585aa0dc201ac1e302a500ce04780550066328401a8c6504ea1a1c33b8cb9062e09b46538a89051e20ec41c83d903420a1465a82d5051205ec5c7829f15e10a2665a803518ca013c13a85e70bca17ac314861f00d600b49f780a301ce1404a34853112b21e9c65d42858f421d0452140b387e2113c059895a84db015401a8c65036f1a1c33b86d6836708e40f38a468343329c6528033194218ac3168c83084e0aec1f98ae882a70544a36408f806632845e2831500b70cc45444055806a31942f285eb2a9617ac2f486870d12015423b83a307de11d420384171906016c5e28ca7182e0f0411c8a9480b700cc6508ca7057600d46328cb9062e016c90b8cb50e6a269202dc03518ca))) (q (ReplayFast.packedGroup 6 0x1fe492b419b83ae066a3fbc7f711510dde25483769f4348ac7814f9b818e11d23ecc7fd0fb12c360d28b0c9f0b0de429d499f8356075c2518cb503a606ac0d281ff28fe0aa4a4443078b920c1c9e242af8d721ffc15743078a960c1c26685c9034a4aa244bc22f105212849d7899f112d3cd629f8f349efb06bc6ea4e158de61c1470a479b896e12e4630437786ee1e6a7aacb0f29dd3d16174879492af2b144ab43498ba20d2249ec2e912793cd62cf92448f7b06ac3de4f0b897652da781c22f093a4ebc95f4e85834a06ac95e4c238b42308c9ba44d589aa181a681c7af1a05387612d94d898474a9c3634ac980ae14d21fdc3fb1f9d134e269860684671a9c08b8233093a0dec5649255210207741af802d218a308a1afc27704f20d7a287c6410b3e143a145c44105150b961728c089c331f548a2478b8b7a1e2ca0186ac9a17342c1f34e15958a12e498c80fe9c27189c60444f190ce43540e784f10c393616174828d0659340e3d08d028ad715ac07b4d458fea4c2269ec0ed256d34d60e984a3084a10a41c782a928fd34ce0d48d2b851a0fb2685d16f07c933ee117849d213532c609393f49943128c9994c09845e12745da45ff89d2167c45092188a27499440e87fd248e52ac2ff85130b212b8e021828292571904495493daa3e515a3c7c93d0f1e1f0a44fc4e90b3e227a49ec82910a923b684083a29183207442c4479894208bc23c45658b461592456cee91e3a0b146aa488b865a2fac1984795865a524c198478f8f2a03fa2c8c79f01fe1e3a223c68904a110163569094832b1ee436887b6815329d460480a9080a06545a0859127b628ec4308b0516b2020ca8284468b232dbc5a686cf132e44bc5828ac716b241f451d419594ea521c51d859120ee3e6c8dc8b6701fa2c149aa898316b22a2459980830b4e033c0ca907f02851646a4381df13fa27ec53a86b7169a21845828b5908fa543c68094ef16660de465886871042207c22c932d0d5a45dc57186cd26ad10165b78a7515ae07043f88b050b2102a642f8bab24b62d9c5a0840509522304054867b0d1e189431c917d108224f412c8b5914762d8407e80d120fa222ca2a440590be496c5a084390fe6071484b8b4d15ae4f1c94f88ad127644bc476845b19d210141628af69813342c67d8a7d14ea2db45b78c09168232845a6849d045e29d45b68699279225148978c09168224ec22d8941231a1fc4411847306fe100c57b4c0996da1a649e48943128225dc45087f11812077c2518bb5043a08bc5a6881908fe2114544877f1a56095ca3780fd024e28ec5b38585296934ae1bc84a303be2ed41158b6d13fa29d4135824d1bbe2bdc074889b16b2175c04c816e9a1724a467dccfb147629d45b68ad718121a642d781c120e22bda2c8c59116b133ee9608ad699db4f544b84cd58a9a1dca668c2d7098533063fc8424997f4eec1964c7ba5da49dc63d456581a21a7c29f821b0ac932ee2d6800499632d8451d80d10106381ca1c8d66985f0344617415f82d2057c72d4cab8cf21a2c41b4ca7824e406a604caaf0b9f3024a878b611812173c6538cb1160e2dbc40c89fd13f611f45999265195628ec4b787f1128225144bb89112a020de44228b670efe2bdc8ec8b590b921ee4663882119730bb47024cb5a7064af412b4cb1981232c45b04cab8ba20df40dd80ed04b632ac1984cb196821a644c68b0716dd32be23e8b32994f2d846048ca7089a32bc35d881d0d5652f44fd847d12462cca653cc091682329c56b4caf994a2b5a655c17502e25004aa14ca79a664a7a650cbbd16dd173e53a8c0919422d0494b8c0916c229d435f8ca11682329456b889d128225dc23e84a3266608b4115868d2a0203fc22689fb16662dbc40c87f1108a1dfc2e7826b08fe406c54492bd06f2326a2e7c4a306f6045c2e7875106ce0d9407582a90e0132962fc8b6e994322744a090cd177a4a7c5b7892915ad30266048aae9933096c4a84c0998122d32638c5d1029d08ce072854b046604348254c09981231c464c4c9b81de513264cc6990d7e2b5c881910d093a4d54a338a3b151203f409380cf16ce16a48cd8c8386da2bda638cc0916c231c44fe89fb03ae32646418b329933208c24b838d173611bc17a8cac9907125c2408a8906f255149b990cb275131d62e887b898e318145a0933d16dd31961e083cd25f931862cd80fe987352cc3854c09955e2d3453a8c0916c21aac8ce90950faa22744a2893b0c962dbc83b92fc9847045c9928c1781ca45ea608c56f066930265b08aaf14ea2d045a686ab276a4252431c94d23ce218a2bbc09d0aed2ff6a5a92a1214121ae435831d0642384a435ce5d06363ed21a3c86b068d2fae027921490d71e6408c85c50b2e12244c086790d1613e4642883a868f2fac2e2834702ca4cfa1a3c5c5068e057c99f4347823217144354195868e06545274bf98b564fea5f7c49d17dd2fc62ae8eb897df1e649d24b0b8c962c2a5f5c799023217142cb89810d1a457a5f3ca8727992f1633e8476976f195c1019348975b195c5cfc5e5274243da5ccc7c910012e565ce835e971f1bc4a474b8b81fe2b2435c811929792e1e008801b01f12e0e4118476959312e45644b738e825472592cac506c12c8e5918fa71f2e0b4c6bb4b23964636f41638da696470b3480a4593896e) (q (ReplayFast.packedGroup 6 0x52e24c9c993229d21c632b9306846b02e411a430798ee0c1a1dec3bd10e12c562208b1481af10e489e40318062035a638c37926f52ff61bc93a8905b0dac41644dd8fce1372513c14b23f520a68b18a268c2b18cc30a46eb8e1220a22dac5a317f912c625886ea86bf0d7c2da499f835a267a611c4411a69179e2f38d9e92d31e6c6ef430d861a25a2560c697184529663828a58952f2b0454b4b97905231c245ac3a9116911a615b8468905b0a745cb4811a28a4aba2dcc12701fe4af2116c82d25ed05b63a7874c822b151c2dc8115102208b4115816d0059453e35592b90b6e3f2c8eb914e925b197449644dd89ba182298ec929147d4c663138dd4a62316742d289f7029d4c3e0df848d17a627b45a38b5d1d0e053c40c930ea40703b42e89236a3df16a45af4b1583ae068c1c79202928f169458a894723dd46be33e91ae817f4f3c05f8428a61f167447f530da21a28fa75fcebf204217d48184d238c7e348a984c5f51e3111e613d827908f2277a906d20d0b9d134e3ea84d2a58308fc96052c585aa0aec77944d58caa1352269c65509a545963f9916483db2c9c0f68a5c925b11040eb81a90136085a2ffc5ff12292466496866f123123b68dc88ec9a27206435846418c824b125f2cd131a4a15845f24dcf9b9e34e42b08de0a60f07f49a4524f844e2a82844c4e90c9a1ad40e687f32112493a982cb65249a2d22923cb650d9e2cf23c2d2470f0a037297fc1a326012e561af8b9500594be60828acca5e33c8c4018f1ca18f078c86352e780e2294a96fca670d9e297a964c21f159d4b1e0f38d5497b3355478e82d11da12ec65618bd915d51e763ce8bb116892f0e51d87dd14591e76a1b879c94831d3ca6f493da70629023cecbc31599127e3ce849f127944f63f9913ca58b1a6ca6852b19aaa3c642848f1c9a4f04dc09e8d269bcb04ec6f24f059ab23c1479f52a98ea62aa2510caad1426168c5554a1f943e122451052a58a021d6a951c1c10c9648d23aac4130ea94a868418b62834f069c0bc5083a10616ac2d08b56a517168c2d78b68846b255411a4495892a2b6293ec049053101b6036853083b3076495250ef80364c821cfc015073d420e5ad859f16d10c66316821680bb1c6418c812f00ba43bc1ba477d8a5a53da2fbc5f723ba45ea0c9d1b100ae0f7c8f681928ef3546484140f18022006c07846df8ef21b7c3be45fb8c7217ea93dc15926ed49e605d8327263949de2ac8776a4b70ca498e50bb80d242ea92bc0490e71495617c80f0933b19f44ce4293a1d60a4a928cadf0fd64aaa922c67b24f948de33e92c8a45b1a2c894522983a6096289bc56d226d488e13394ba92071c1425c85911205487e40f934317bd44b6284871481b3006489640ad815a04b406c4fbf8ac23efa896c02718ee03ca0fbc20b03ee18ea630c3d10fa52f1e00d801301491cd613a873496f31af4a1f40e1a456096206ed0a5084d000e06e800301c1064e9f281930895146e035804502ba146a481c4b718c11c8628084e081bf02bc18680de80bf1c8402182b700be141c4818b788e6b1cac5624313a88a1cd2000c2b306261c6c8a1895d12c244b48708b7900022f1a49cc20327c5221e035873490cb08241354755882a18ea28dd4a70146146c29588868e6b01140ae886480131cd43aa89390011486601e813d0ab64be40704fbf807a3efc26350ed807a0c642b083ff21da038206cc70f0ac2036206bc0ad025a035a90ac5010bb5481e5b18b6d097a2d6a24acb71092a2d0a8fdc04528d947965508ab309222a624c0d23f02361e644c086790c46484a8f1ca0d14de021452b44939542124c55942058a7e08128eacb6509262d2248ed43b15a522ae56184371599081635a887d1156247410251a585f2425441d876f163d46562ec90b0a3270af47bd4c0b8ffe302a8bdcb2f097a2cb28bcc0cf01aa28da183c7bd060d2e561758b9506c91b2624a86c8905717944155177810228740438a348103020c0408af0992b32541978d389217242ca7448a98b7a22a4a2c516f8946074c5d291fd196945962199268a2bf0344579515780a215d289ac0ff124544ce0ec822b176944661e89117a28a2e0a881c18b18b9438e1338f46a1ab451484e50d19e8a19f4a0a4f459e8a4252867d4470d5920ce3558fcb080220cc963883aa18b24ec95d509f83460e3c9054289845e0a2265cccb90d5921c60208870a13703dc3539116a12f17142d9508fa936202a530ca61097a298a83fc69d0d3e2d8283bc8610b821732764c7d52535283e25193cf141d396e82f92cd1cb5283e7648a0f269541c62e98530a0db53cc0b9506ba55a14ca65ac1d3094632d2825d28b17d93dde32994fe992b49ec7bb432f8ca61a849d080f3065e3252600c25b180140562d193dc9fcf1cdc3c34c6b8b2631aa0a7c829029d2fbe37693608b67049c5f74037806e16ca70ac14d25bd185631686148437168c10d4829896e385223cc82908f122561eb889487ff15841ff42a389460a8a322c69d0c891ef632b87bc9f9b01448ab46eb8c2e1baa7e2c59f2879367e33b8d9e9f4f54e488c4855903a2152124c63304913e9642d9322911f0c64447475186fa1d4238ac7152831255e13c93b090f74cd443d81332a1520ae05e94ec8b6b2b142da89568c6342cc31894e28fcb20ac3f248a98c6a) (ReplayFast.packedGroup 6 0x5c13a89fb13da138c0ce84ef13e6062ca0e8eca833b17444ce8e1c821700bc0e184ed033a192401781d304b6241422686991c3a3a1c33e868d0d1e08ac5c591910b2a062c0d4810b091a48fc98793110cce4e649178b6e8b2b00bc0ce8e1d0d1a3a1c324825b0d3208448f5842d0b2a199c74386990d7e420c70c93468ccf2d5459e8b5f16ca1694123459582321652308c1b9029d163e23e89d289df27b491789f289db2e5c01744eb88fa28b226ccb27086e2b8226ac47d1659129e3fd881d12e6471c4268cb889431a64691847988fa116e59b916b164d10c6112802f05f6100c4cd8dc920f227fc8da85ce8807089425081ec85f7228c4028977128607b48b4924685cb09ec9044253997e0cd20f7c2250d3208f406591b5248e173c94e92b683db28fc3678a30833b2f4c0174141828208420a4c6990b62218c4bd40998092459a03fd5271d6100be04c819d031e00bc03f91c104a501fe0f6881d01321afc03f826b12a2337410e81490c96063c44e847d128a28cc49d912f21464ca43ea91c7169107b601781ef238202640f6818f04a71afc17241ef805e1afc03f826b013207b44a881df031e1a6444e847d128a28cc49d912f087a52a48518b0b01521f5404186a9168e128c51741ed813200bc53c864912de1fc44a08943128a25dc853893b23ba29d435484032382423c96f4099805e297403f8a2d113a25148978099164e07bc570409981f600bc52e889d128a44bc49d864b13a6275c03f8a2d0d7e09ac59b8253164e02640f6890d27724a540c587d5165a2ccc24e84d51279094e0178a5d113a250c853894112ee22844e989d700fe28b435f826b0d32077c4a88b29044a11fc40c8a8915ca1fc42468845174a094c12b868d01fa4a6449e8b310b0a52d459780ef0afa12ec26c864516650bc684083a4839f1e048b681cf09de1872119d523128901fe03f802f0d7e08cc8e0819d031e0b9623e933126f206f46048b3880ff00bc52e807f04662c9c44e8945225e4a54599874b0faa216c308423381f601fa0e2c1670a6101fe03f802f0d7e08cc325889d128a44bc0e2847d08622ce48e082e4838b00bc119807f113a251489786990d7e2c9c04c81c5238207b499392fb03162ccc3ea86a91c263752119c02f14ba11f45339097005e297403f8a5f08fa299c411822f0d7a1afc848837b181242743138a89238211148b28a750d522a043b08233018e2e7c17d409994ba2cdc5938bbd165101fe0ef86bf1812100c34c86bf0132063ca2187d500fd0266017840305e222744a2893b128225dc32581df0d32275c4e98b291032045c1bd84a30fe221143bf836723822b84154880f113636ac3a78b2d0132175c0b780510a69100e0ef86bf181200bc0a48a5c85e30bc459b419d805e297423e8a6726aa2a24017848114b9052623e8a66805f00bc9aa8149033a299c59c864b113a1fcc21c874b128225149bc87d5231a24ec897818b08b607241bf840315d5072622483e8833b24a40a4802f033a22744a28e8706f21bac0e484a701521fac3549535228a204c23c8b45147e2c449dc865516b911e634c86bf177a2b9423c89d9091a048c08e8bb523764c62253c89d128a44bc4a190a7100a25044bb8225138606443229433252a1f5425d80cb14624adc250d1b5248d0726375802f06f205240ce8e87113a251408b81c901521fac3549535228a204c23c8b45162219545ae8a5b15f511e644e894112ee00bc34c86bf177a2b9442289d9091a1dfc5da83650c4e07741759412839322744a2912f1286429c402894112ee089435789c30c8a50cc94a87d509762d1469e88190aae491a0cec1490d32297c4c68a7882930524533819d0d7e01fa0cec7d50fd6270c5a6414983be1afc0a484a70ffa54fc65087d90cfa44d20a4c225005e1afc2518ca106f21bac34791452a6a1f5453e80a90bbe270c4d48a79103205241359299127a29cc64d819c82931a340a4419da28e29c20a4d203247e29c48a38a7280fb443c19a402f805e01f422684a108f21e3a017c07d045e1afc375849d1812328489995390c4e06f40ee802f10fe06740a480a8833b22744a2912f22e2431ca83402f8d7e01f460481dd0c4e1274a9c9133045e328411686eb14f22994324896f128a24ec411887f08ea11cc1ca819d005e29d40a4c7eb0d523df2017ca8914e20354017896f129a479c4a18917128219244d589a70c6e06f431386eb0d321abc2ef918707f229bc4e78cc714e614fc2d08563039212ec22c8531272224042eb807b144a4f4c0a48a0c87f31a6491784bd0b563b2c27584ed031a158c3eb87db256907265448a7101aa18dc31386eb0d32273c6638a730a7e16842b184bb0a624e443d98a250092382a0cec22f1942297caa287d518be295a03ec07d0d321afc44e89452a1e067405486a903922ce45888655168e226c57541c98fd601fa0cec89d128a44bc35f89c3252a1f5459c807fa28a328203eca8908fe299a007c96f128a24ec4a1880512822284324869900fe04cc03e90350b1e19bc33387670a8a1e0c11e918903920fe4437800f24e2203c4498711033a1f5c49a513d8dd61c2c56282ed065a0cc41b2828d019609342dc823d0316489a660c3911981377ea598ac499a303442d78649185e33440a14d9fa79e0fb41f4828d071e16e44b44d358faa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6e608c8099168e1a649e4894512222d340dc95011692263c57541b981321a6408c93c9128a24440e141198132277c0178699146604540dc89e303a6096c4ef8905129210b432b86a90fe22d1c1a38b4b27fa16945cb837b1282250c9a38b49176e228448b87d51f8a12ec6e84115822a06fc08c8a3b145a2f0c46741bf813200bc5198b4d165245945e98b38823344340174115805e0454658802f022a4d34411822f03a603fc08c865d13964fd424e828908e611d41168a1d0352026c1ca833b069a331c4f282168233260c017910d13fe28c451a9079037e251208ac099005e074c34c89e314662d3412d890513962d1c0f7811904a219f4344868d0d1e08ac08a919116923b2c91787d503162c048f5948c83df2d2c12d8b4727fa51bc4a28b39218a2baa0e1cb4716964764575411196ce173c90e8b58821708bc0e9825b120a32649f98949022200b49a6844281f74c345a840bf924e2fcc44f4099817e163c05f80fb0c921aa404c949d0d3211e204cc0fb013202fc35e802f060e042c66b86a912de250c48b88050bca197411281d30d3247240e180d1236a1bac23e818b1152180c7858b30838711f4597410b821613ac05fc0bf01f71924085802f0d3203ec13d8025002e09d413c89fb12de11f44a189d3214e11fc6858a8908820ccc4ec80f322822c1c50340fb81f607bc49481c281f707bc04c8225045203ec4b7847d12862ccc5978b3710321ac44e78b308453026408582250d321abc2a985c90b9e177c07d84eb12de11f44a0894d166e25dc8f388190fe2211423f89310efe2a2429e89cf06f244a4598881b15c2032c2d485870e9e486c93041ef83de08a4123892912de251449d8943122e25044bb86490132042c11286990862491c06885af139e0bec8a08b6f15f62dac62f85f521410bee5a08b451a262cfa123c2290d3225bc4a1847f151225348f389451276429c4a081ef0c9202641128553160e173c2ef82470196273c1bc82fb22822bec62f84c30faa1d3c67e91c71036133c40f8ac485f73a1c4bb86490d5e2d145748b3f103216a449888450efe161c40d921b2745091e2e491df245a12ec93f91c6845307bc324810b0d3228c48b5931c83df00bc04c81ed8dd603320e1c69908fa2ccc31f845a819b24b484f81d30946308c2dc947f0c6a025412140998132163c0e1854f0d320334324809908f1070e066809912521282066c47d038607b42d886eb12de2514488893b005e033404c844d133e46043ea90a915c107b604c84d4819b11f407d80990d32042c27584d50b6225bc4a1880508fe251448890a7122e25044bb8649044a2ccc4ea89d1166e033440c87f1108a07b4597917b0bee03442b387d707f252b20f6d5011662476457041c38132042c2754099821600bc34c809904f609d44d089ed0c8e0c444a18945214e24ec0e18a031a1606b44fd41c38882276495d89c0837f24ec95d8a1c8133026405fd163005d026649480991a46042c1128699037e3a1c0e180bf0d8a0bec4a0847f12ee100c92381ed16de45045a041ed81a21a6436289451222250c48b86af0bbe033425e8ecb131e063483985670fae1f6c25985410a861dd44b08ae9137e13c20e1c699146a28fc5188a370b56091a0dfc6991a4608940178441037e1b144a0894512ee24ec488847f1512070c2e7920d16b22dbc99484a306f220643f8818b15ee2114854877f0faa367a0e1c1bf24ca1a6469186c51286201423f8a89005e110411281d3038607b4994818b0946302c1bc913d051e1fa41f641ed8d32348c3628943100a11fc544809924ca25044bb802f0882042c112844d03a64c142468c0b06f244f414787e91a66094a0e1c1bf0d32348c362847f151202644a08977005e110411281c301a216bc994818b042201ec9a784ac83871104375844d03a64c14246893d18160de414690cf1a6506fe01780991a46042c11281d3146a28ec51f8a371d96177c40c87d5228e128c4088a3881332c1c69180992a02042c34c86c5128225dc0f680bf128a24ec0df86990d8a25144889141167e476457440999a46026434c86eb005e427c22086c51286201411281d30946302c660847f15120de464d913d257e1bbc3478cac81332c1ca808098817f2d748a08b3a813302fc74386990dd6154c2e78d23021600bc0ce86c31282250c4bb8805214e07b423f8a8906f2326c49e848d15ca2d740e18099031644ec3ea81ee838710b4930875315f502663618945127611341088099091a2b945ae81bfaa262d1204cc93d270602620cecbf718e502fe01795010882074c07f84a3196a406c94181a9017e08441a0834d008a01249df410b805e042c0ce8a29035a163c0dcc5d7029d0676017810b0cae179432481d30d7a06741a381bf0386007c37e89d313da27cc4fb84ff037251920e1c10b0a9e00bc085819d068e03fc600848d0c92113434c8bd31d0e4c3c988939908fa2cda0dfc02f033a0d1c08586570bca074c35e869909da007c37e89d313da27dc27f93fd037318ec4a287ef127611c44e0419d805e458c085c02f0216175c5148611005e042c514822907c2451470e410b82160674276827b0dea09d438389d303721fb4762419d805e070c0858caf005e096c1a38649089a1a64a3781bf261e4c447438667091a513c9cc8b36821700bc085827b0dea) (ReplayFast.packedGroup 6 0x2edc10485531866316462d8c37000230fa088c7ff03ae044422ec2ab084d0446155845d0ffe1bf437d86f90dee075c32b916308521374663888b08ca0f6c088821702b2468a26ec7ff086218bca3144d1958a1d3222ec6a922c6116c19a443180b2179432b81d723921ffc31d84fd05ce4d5c37e86fb22c61aa42188335065a02ec0168b0d034a517407680a312be2a14570847d15d510c68b186a908b50bbe177812f026e3902177ce8f027a379a0cec19d2541016602c86a90cae4edc9d082ee86fb3d44430826685df0de419a40598356137435480590bca075c32b837d134a4edc9d09163151221ac21882ef150910c6954848108b90df635481d709a210b48fe86b70d7a06ac8c087d50d52195c9db93a100b21ef4133837d177e163a1bec6a906fa10c22c7c6b90d761adc0a3892f151a2a4c54886970fe24d1a2c6d4790335161e1858e7e8ad315a418e831b1c0515a66f783211dbd159e30982fd1445158e1608df08aaf155c187831d1e3d155e76883171dbd1506190903289e337d41878dee89a3195c26844ef9e2a0b5c6ac43c79c160f1c58f41c5838a14da276c33d06761e6a268c1ab298d131685388052866155c32244b38d32170a1d5cec1077e0f041d58eb28283062c11c8140895b1c647df43b39b520ecc6b744a19eee340224cc6a9215d11e6343868126ae2c3a230ca17001e291222dc65715be4edc39c8f0e88634edc9d083348807204ca7744018cc61b221fcd4c91a6a48ba1f0c1a503110e7e1f6818307cd0d1e399924a86630b0c774431f8d2e4d1a188c69715c90c1e2c8885885f70e7c9cd42899fe640ea123c5a9157106fe5ec81bf1a9e0b5c76e422987ba5562111ce9d057e3aaa110c22304424a448c94223844235dc1598d8a8443369c9488f9683df041484441eb803a0e8a0e1c2bf1aa106fe5ec82cb0592357a0dcc64b03821ba49ce41458c96070483d939c820f041c433411187b6439c088821682332c243dc4115866a0cc414784608223007418f410b851e0a34562870b12d20bb459283310552462a07dc945225e250c4028941219a087c0c881c1247607aca1940cd8de6240a04cc12112d100be1628e1a801f00bc04c8cb1013203ec44b8099045e033401780fb001e1af45038b3716d619244b78823150225044a2853d114224ec0df8b5d060e031c44187d525ba2d1424c847481330264007892916a103ee49480cd001e2dbc28a8b36819b24a40668099001e2d440178913001e2bec007809916a2260c5a2896f129a479c4a2893b0c92317c66887d52a8a2d92066c02f0132003c49480fa801f046400780cd005e08bc08586bd10462a044e7849d1f35042e4118c0f060d033601781191962042c0178119019a173c9aa93f5151203f46418c2e819b042c83c811910460334017800f0d324d549fa8a8901fa033c24081110b5e30bc256836d00f62b84117849d275e4fd407e8943122e250445080ff0cba11cc1168af5072a331c2da411196be16a48cd836d15e5033608c802f1962154c2e7810b20f204643558c81104625348f3800f045e00bc0e986bd019a4d549fa849d151203f408e93af019e0514256836d00f617242f38cc30a920bbc2e4865d269a55144bc93570d5903363558c8120f2251449d8943214e18fc01785a9019a2cfcaa287d518be2bd2066c9f7019a4774598410b823200bc0dc8114801f04640178cb1001d00a60cc922e801f00a40958119045e00bc35e869901fe0674363894112862534450891723ce208c007865722c61aa4540853d26aa4fd424e8a890ec2426c07e93af019e0514742836b0c0612ec8398111021650b45aa41118ad2279a085c6bd001e00a40958119033a208c354802f0cae20ac35f85db045e2a0429e91630d321b1c4a2893b1286245c5ab8b5f1662191c06888830ac637fc3ea87f110e24bf440385092201003e014812b033a1a64363894d23ce25044508119005e078c35f935527ea127454480fd019e044425681450216176c07b8e4b0386163442181ef206a3cd425989f109022cbc0078983167907be9aa8a890d321b1c4a691e7019e00bc9fa80fd028a0db457841c3819e2d5c5af84bd062e159a085c029023204ac0ce935515121a64363894d23ce033c01793f501fa05141b689411142048c24e882301fe042c57890350a7a330c18b830f0bd62f747d3804f18f1042e0148119025606749aa8a890d321b1c067802f27ea03f44a088a1022212b45ab87f12a8e214a014c119005e32c408c802f03a603fc41180290232208c07f822f005e1af434c81151502042c29e8a3514724ff44a088a1037f32f49fa41b9a21a2682014c01700523c0a08cc099005e1a644ef87f102324f244a181b903862d348b18b29060e2d242d780d1037e1f549a3843b15d5070e0dc80990386273c5a541cf88021aac7e585470f22133c3c58b0f1075070e04c869902324f244a190a723ba2ca42ef81b9128a24ec48b894112ee1fc432489df13c627844ee802f03a61abc2d480cd167207bc3ea87db0fae070c5a4942b098a17d499486710446088487a8783039d07be3248c5f15d5070e2e486ab19fa451441d84d1099e204c410881f245a492c6638ac5091a1ee47c282588373026434c93c9128a24ec3f8802f168e06e48b18b2908e22baa0dfc657230237440c584bb24d9)) (q (ReplayFast.packedGroup 6 0xc2c7f48fdf10063f923deccdb0e56308410847ab884215fc1eb88688b2343949eb859089a31db43084019803213421f0c01907c111e600c84788133006404c44998032126208ac0190229048600c81208f37006499c4791803230e20e7c019039d042e00c810a894f0064253478580321e123c7c01912791e2e00c8b948f07006490f40dd803203723c0c01916f1038600c80e08ecf00648b7437780320dda1afc01906bd1d8600c906c8e9700647aa47458032267a318c0190c611ce600c947e85170064145440580321012399c01919d91cc600c91a88e17006460b466180321982384c019257d1c1600c90368e03006442a46ad80321ab237ec01924551bee00c89568493006412446f38032331a375c01912451ba600c93ee8dc3006485246bb80322f7a35cc01924e91ade00c897084ab006412a46af80322c3a338c019232119be00c91ba8ccf00648c24663803241ba317c0192165184e00c8daa8c230064385402d803200b22fbc2fd2819036681580d92025179e18e85e71b6e0ad46c345e7859a0adc7e745958b2a3ed418190028b2b0c741858f82865b0cb418e83211c21164e39280cc8b234914937458f8b1e0c3c18e902a8b1f3ed418b8f9289db0c2c7f244b9a0560c8471a44b786163f8225ac30b062e3f8a174c2e9151110f618e83211c1910be542842f15310f6e8058ebd0bea3fea1e3c3c71c2e0c847dd43c7863a0c6c731432d9f620c6c72c4287869a05aa07bd20b0b7101de14389d300ee26a421e89b5001e4df44dd4077850e01dc143864913a609d413d89b512de251449d81470faa4b7419689bb050e1afc503933d13b203dc4da896f128a24ec32492fd085a125c9e7432da52e276214dc32d15110a1e1438a01136a274c352847d23ee277a143c861140106c613a827901fd043e13c827528f64d8c54440ff865a2c7c54440cd8cf64e52050c01904f24c6a015c0711595009e86b804f00b500861ed94830fa220ea00cc4b701fe4acc00c8027019a00ac3798021021e0284380953309da0a6c1e340a18032009c63b80f301fe0334a5f84b9244231c4375826701421fac2ca89b68143033435484b51e1e0282087c019004e31dc079810f06f2016a087c019004e31dc07986f3222a0cca06cc803206103364db80d90dd6033400c86f3140a26f450489fd0d3225bc2fc86490a2a4cf44a1810f13c6275c4ed90a7071a11040d88d0a81b303fc2e0858e819b033438287090de6164400c802b0e1216e43cd40cd850e03644dc881d0c0a26bc4d9822701fe1c243cf80cd0b2652ac07e859d284a25048668241039a276a143cbab01fd036606c89fc821f281400789bd0c8626b496080fb1345036607f84b5097212dc42d8c77021e0a1c4fa80d913464cac4f745c39b46142481045b5863a3e5a2cac9d708fa278a02dce2100b50cae1958feb061640ca2c7c7990b250f1e1e38a8888bb2d345a384bd16910cce199845c89bb125c6c1427384de09cc1fe44d1892e302c8ae447b8c7e512c4ca8997214e24ec63288ee88d31a5c9e4443184d6095a1f0c2f31f410cae17e831720110abe28c85250c75064e0c98fbb06163e220c9c303063a40220a3c32b268103de5038a01136a277c00785f9137501de00789b480b301dc3aa400181ee016427a86f90df61bdc37e8cc700021ffc37681470f56452a0a3cac50f6903de37c800100b213d437d86f70dfa331c3ff87a92295016621880f722c61aa422d81930cae17940eb82af0df21bdc02c9483074a460401187d512aa0bdc6458add028e1b845458a8f1216284202cc6fd0df21bb40008ac505561ffc37d80590d52208c58684971f4e13f43a687af107103de0eb87ff129e11ec000819308620ce425186fd0df21bb456281d70ffe0f8420791630d52116c02c83ef0cae134441c952509fa028c07b84a104ce3b947b48efb1ece359ca5d871b08d1134637e86f90dda2b1432b88610f5e1d3431784d1105e426a268d1630d52116c133934129761b8223dc00108620ce48b186a908b611766458a8888630de400043e18ffe075c22e4285890211ec550419386f60002088c0e5017b152c89440018ffe1be437b81d70cae458c2f28001105202f41558429084e04449ab8285163e119447b4111855650d43108adc817b0aac00088290cae17940eb82af0dfa1bec37c86f70d5202f434086b70c4220e40a38add171243cc10487ad198e2a2c5488a8f0b4a314205ec00110521ffc02c81d70cae1aa42f291c926ae18ec3a284fd017a382c56e895f014631d45db40bd80b200042f2865703ae47249ab87ff0c7613f40888745017a20bc3db40bd80b200042f2865703ae4d5c3ff863b09fa1d1437e86fb0d5202f45d6802d034a180c2b787b8822320a437686a923023c3c0d2820321b2257c56e86fd0df6382c60b83c680031ffc37e86fb0df21bb40eb865722c61aa42f28001212a4604787883b034a520c340952523920b9c27e90d9084e4ce4a42833480031ffc37e86f90dda01648b186a9086218bc0888193066a000420483e109a21cc435b86bd0cae1bf437d86f90dee01648b186a9198e3d141ed945d23ea03b413343e18002102420383670dfa1be43768ac480030cd43ca868303ae1ffc155842b07c21bf405d86fb005a18bc37c86ed06a22b1412180950c5e1bf437d802d0486) (q (ReplayFast.packedGroup 6 0x4cf43f88b2703ae2b842bb842d0bc62cb43a988070faa460484a8b330cf2319c91f8b308aef1fc40c5864925fa203c3ea874f0ea646045968b330aee17d4a288b308bff2a54516837b0bb21284563826110c22c14597919513022cb42ff80a90fea2cc25d5c6f70cd12e967b3831d1dc92e8606380fe90a70ba44294a81899a374c5e88cd70fc21524308461d839a1872157c6ef055d1636220858c87c309e41f0437387520dca0f7c5a703dd1ef642587bc8c5f098459a44d184f21342172c2e500ed12c62d08753097a19249c5422d892e54e43178473045a0e6c308427b84f61f34308427384e612c2102c5a30409002615f8008939327248f2435f892e0d7a2ffd2ab259a0cd2287c5a3097a143c09c81330bfe42823fac4bd150119ae39387b48cd31abc41c450f8a1e04bc320461d8c3a19ac33486c88c3b1acc3fa861d23052e7e1e38378866b382c19a4b9586f204525c5d357224d2e1e33d8bc49703014492a4b7f80662de617e830b19b12ddea618578964b0bcc01649f980f200b24f1cadf13c615e2429c497279e214c4fc846e963f45dc8f14b1d963a3dfc18e8fee963b0c0c1858fa296370d4c3dc4a118892137422542ef85de31a418b8c7885df0c3c18e8cd882630bbc7178e890262403a45fc0670141127e24f88bf1bc604f473548bf826e4b6a1f8c3f11e3639d40998d5c825b04b400688bf14212c665558aa9142647445424ae38ab22b8a508ca111a7d2a4e78d8f1f0ab23c62547c799152617044308a8e9627284c5558aa9150a2c3e0428cba8e7704b40028a110e7634fa585cb0b204d28266a081371b3104b60968a088bcf4fac58785e7058a0b647b84b0f8bce4fac6b782c31ad12c365868317063a35b2586cda3061e35d2585c31d1f212b7657885ad15e513c656e831509e12b76278831b1da12ae66a88d550566353a549c33b0f32170443087ba9523396418b8e32951f16642cb8623262d2a360078a8495171adc23b48bf8e7622fc0064a8996fe2e043484a878c4a33ca18cc61f06311cee45f8d2689a31cec2684a818b3e417a4d3c285165211fc54a471f934e1c7a539cb43001e2a62536ca3d001e284a532c3a92381269e35489a6934b1c8c4d24921a1ce0eaa457d0cd128222bc49094650c16534a52dcfff1c4e15847fa4a47857e3dca522c501014928be0fe826a945314146d94a25858e3682511cb61147616bc2d18b76942304dc0988d2c825b04d40964a099bd204fc6f24a0590f228141688f8a8b9f173c5b64939808e24e41018c24940f1cec3a08360940b0b5c43c449f9e3637fc0978e748937126c24f4a039dc23b647328d4f006e3b6a0d2c1a5005927fe0078a94825b22fc6f4812d1c6527f63b682f693f30e64016477ba1f21dea4fbd535221527ce117849d26e127c637e82508ea3540c55842af8dee152435c41bb86a60382088c5d113e603b491681172a1a05bc4f881bb04ea1af4355811122521bf4342854915be54d441d875122161ab43a182ae87032a645598a4f152a0e0455049f393e6174408b89f113eb1aaca618871019a50c24f9c6ab0ba2530c2bc80cd1d5a20ea4f8c04f009205ba4f7c7270f71279e1ee83d12415231e17580c89163231c45848118d5e20ea17cc2f91021212e17c884a8f7b0be43de49e585f22c622c8c2f90b21009e17c802693c70be49eb49db85f2291a04cc09915111e6e3cd8a888f231e44544434986922a22129c253151127666088a888217042c54444a7894e2a2203ec07d1511275e17c928493ab377c544499385f2264a0f8c2f903e1127e24f8a888f171e2c54449d385f24f42078c2f901e1274617c8ba0939f0be4888423585f208d22b5c2f90ad5272e17c8a6c90530be441449bf85f249aa4ded0d1151126ee86a8a8893733d1454449b798e22a222c5c58b15111d863b08a88936b361454445138a262a224d9cd2b151126be6998a88935b33ec544488b91162a223cac795151126ae17c90f6934f0be45f349a385f22a1a4cfc2f9170d263e5fe8a88931b326c544497985f22c6a38fc2f90e3d232617c88c892ab0be44aa497185f238524b4c2f913f1255e17c8be88ea31d44544495185f254820ddc1bb1511253e17c8b1c8a770be429d494985f2308249ec2f91d3d24d617c914c925f0be4589492785f24f623b7c2f90edd248ea2b8a88922732cc544490d85f24d72482ce8b1511240e9b98a88920325a454446e98dd22a2247bc2f9185523be17c8ca2919f344454448a997962a2244fd3f91511225e17c8cde91270be466d400b85f2002a444c2f921b9220e17c90da90ff0be4480428d851a2a22193c32715110ca61948a8881df03bc544432386462a22192c32515110bb61768a8885d70bac54440e781ce2a2214ac2f9052921c617c911490df0be486b437986f22a2207cc2f901f10bde17c82f6866b0cd4544428f851e2a22071c0e3151103a60748a8890d71a2c41c40ed81da2a2208ac1151511159610d8565020a222418b91da90c74d545444855a6be2a22429c49728d5210e9ad802c9057068c016481ba34a02ec07f481182b607c23fec6a510751fce18a83171cb91fbe6fa83171c050eb669c8e551c3e0eb472f47d99c0e0c847b344ed8fb213b481547d985fa0c5c8014305860a0c5418b8e531cc217d46f643059d7e0c8418247d781b2) (ReplayFast.packedGroup 6 0xc8c6648c19199e33645e48b910ac208e452840658cee1a2450b86e507be18b403090ad0c3e18a4299800907b21a1c019847700ca12b40b489f880cb332460c8cc517922e4422b823914990186372872b129200244dc806100660c8c5d68c19199e33645e482390ac22aaa030c501142e1b94004804907be0f643ea83a9137209d434486870bba09c416e8477015e3ab48898cc918322dec6678cc519b22fd40be8041095e115c38c80b12616234445290eb10ce256c1c484c9098e019403083f50f8e17c42f785550ce608dc55040af8d0e1a2416e84770752140402d8101179a2ee45ee8457154208dc5a480af061a0594519430d8bca2d342f5913914ce025401680ab116d0406344868705ba11dc08082e3984e339411c810282031a2434382dd08ee040455a8ceb0207115c55041018e32158418683fe8013285c37283df07b20ea428082750d121a1c2f5836b1406157c0198477176a2de4598800904ea1a1c34285e90de61cd43b9400986d62de40048c29183e307422b8102801309d48898101023e33946738ceb190e1c4c3b18008823f18a4315862d0c3e115c08f8c0302062fea08fc45705be2344452912312b6047c08182e31911047e67a83f31925040613a9113009217ac314806b005a047c6868ce7180612bc0208457020228ca08fc11f19ca33ac67087130ec60b54892411f8c5218ac316861f08ae28cc0818cef17f612bc020810082070b54575410182fa02ac13882df11a22294433895b0202040c1f78acf16962e7408f4bb58abe0dac02d455f9406285c01a86e507be1cac5d68bcf17722f745ea80410a0217a4314861f062e1c645da853117ae13442ac8be1098e157c8a14bb58a5a2f6c16a8a850bae174c57c8bbb001e099a501ca17006a1b941ef86890d0e1a143168677215a280c5d68bcf17722a2416981e714ad280e372861f0c5214cc29b872b04ea280a5d6c9b919c52cc604986e8965f14cc3d88536956b2f7411c8c2c942f17a42f293530dc92856175802c94071e8c4ffc757148527e613586d1107112b628080af9776315c6268c0d015e08e425649b98b921a1433b85748c371794590445f8c3649e422f8c5693030cec9fa45dba51e176a4bdc6e3073e060c75a802a924b249455a85b1142d24962d785ab142924862049420922f0fac762802a915f2484015486b8ffe352c3a647f5855a1d322eac2d90ba91b8e1f68925005518be049865f2175186e62b831d18610c6e7d5831b1c9d183e6c3830b1af117fe1eb94828bc73d2c1908dfa8b7742ec04f459b8bc63d022b1c59b11de16ec2b185e3864237e22ddcf411dea0b046b0459b9e0a158c77a82c31ec1158e22f832124f2158c694458b8c5a18a42f589f88b0f188c31380788a833a0418e854086070c0c185831d1f010c0e7ff83031f6115de6b5830b1ae915062c38e808a1b52946f944e780a621c225fc4bf1c520c8480144bf86160c2472e443da00a0c0c7dc40379c8a391c6f38e3f1a5e00dc72043b9887a391418d8fa2859f0c2c7b64027804e03fa026c045009a084214bc5411c7509065018ede82871ec419a402b82862cbc1208b290d5600ac13fc379137100ae0a18b2f04822ca441186ab10761f5413f8b3709422cd43248a9512de251449d92fd085a25348f3802b001e2b2c09582671326033c59885bf15c24704082836d028109fe0a18b07165d09060a18b2f09422cd454a800f15961a6422a8b07166d050e120814310c22cd20a1c14313fe2b2a0a1ca9504fe050c07e90ff165a1e640159169129a479c4a090cd0d2e16bc06882cf164e0a5c94f8b370c0a2ca2167c02b252e2cdc22a8b290b1647845704143847e00ac8b4894d23ce16bc35f812b152a099c06892a3247a1b8c0a18a5d037a062c03d82130cba15dc596427f805645a44a08b3104362a52120c02b152a0b3c59a800f1596087c1208b31020a0ee4597827f115e183c97943b9952a0b3c59a800f0056090459885a90256099c1dc8b2d0b923d7a1dcca95059e2cd40078acb005609045988699077207345939297166e11544ba8b28848300ac09582cf152a2cd4007826704822cbc2db861b223a2cb2120c02b02560b3c54a8b35001e099c2d782410b7a3d7a120ca9500560b3c59a8799001e2b2c10f8699165a25ec4a090cd097e139c30c824101fa166c281c67910d512fe54a802b059e2cd40078699165a25ec4a289110c8e03442d7812b04ce154c0958e071ed252941bc8f670f6e3c943af874f0a06143425f9124859f2a5401584a1165e034416785c10f3242c42dd8b33165a45ec2d68e5a859f2c1459884a1165e2a5459682cf0bc61c3456545e380564bd42bbc08515c10b3e5968b31152a00ac2508b2f01a204ac52e80830c823254599402b8aee2cd41678a2d152a003c0154577859e47a451642cf945a0b3c59a862f04be15dca9d8b288aef2b2c52e945b1f4a2cda167ca95001e2b2c4b78941219a0b3c59485f9253e2cdc94b8b26859f0b3c3028b36859f0b3c51682e9152a003c565837b267a2c9c24b93ab13710b3e2ff8a95166a003c1328acb0d3228b41bd864912de251449d8577165e2c1c3558b3708aa1fc459490950faa249c57092fd100e0cd416a82cf05b205646b64577952a25bc4a2893b1286245c324800f15961a6451680d50b7e269c0c58605166e)))) (q (q (ReplayFast.packedGroup 6 0x2c744e780ae854f1284153431983260de2070c33906760382186c339067610c2171c5f516c10b462168036859f1e74712429f8cf23f0a0f3c31b06420c7470741dd84ce15a20a4c26b0ad1050656e8a1c81a7099c0d9804d886e29ca01bc04d06f60de401b81490942034c0a087b30f5e09b458e833906760cdc0ee82690dcd077621881dd2292179c08f414181a61aac4ba829f08b1034e35580d30f6605020a4c037009a0dec1bc81e710c20522153c37b294a0de20f3c37b03ce0de214fcead12f22c72081c19d0205079ea52826b0b3500de1bc837b009a079c01b82a712ea1ecc14f80d3036609b437342a7960e0de41bd81e7054e099c3ce84ab1e710a9e1bc8993160e0dec0f3811f14da0a7c22c89a70ea21f548b1800f15662abc55685a901650a7e1bd83790f661ebc069826d163a0cdc05d81f10bcd09b602789f481a72ddc1dc403786f20dec02681e7294a034c3d487b3077202bca61833906760cdc15381d314e64fd412c8969228a1fa443f894907f60c8401b40d386f20dec02681e704da034c8718981053d034e026837906f652943a880d3054f099c2cd40d386f20deca528a6d001e2aac0698e48853f12749d5426d86f20deca52804d028108de0078750844f0f9c01541e790c212840a4c6a5294a050605783b9011320e422c872b10e2208c009876e809b0dec1bc9555009a287404488610cb61284352951b05fe2bcc2e088ab150a159457a408995d20dec1bc8af90366047c561933d15f61e5c3e18339160e1432026c43706f20dec0f3802b2aaa458c1b58a311682190c54c80cf044e2d0c539814904ce2b34a65865d215641e42df894d0316479c026821502821ea43d9863701fa1664044404d9c0e529402689552aa225d44ed4227953228c443084a10d4a0bfc83b8b3d159a159459f41e7890210ba0dbc43b08662ba20d9c267023f2a3457c4103814e2c7c00241018a6a2c62059c7f10165037e97185b118dd036e35585910f66278a06ac59501aa0b4415c860e81ab035416782c50aed03567bc8fb5058a35d2057c0af06420c2c71140af9fde0c247224089a5f22cfa032cf8b23a63ef2031c76d01fd00f6033802c8077089c40c893328950066004803b0032056c7ce925a803300ec19481010d0e19dc00c80d50631006601d8329009e09d400c830b00660cdc05d833b0b15006601d8c050aa2006408085e50012442c6878cf91a2e2ebc616850903ce29ea01dc0190bca002488585e50d0a19dc2be8b6100761ecc5f2403b84da2f545ee855917ad006601d86870cee508c2f585e900760e8c14f810104ea1a2431686e50e56006201dc03d19d6040467c85e50012442c68786850cee00ec2be862b0c5a02240198337084e325c1f98063156a2a7454d4063866e325c0808cf90646224c03283f3067a0cec68f8c070e6e018c15388c321f60ec419c844f1a0902266758bdd0bca00248858d0f0d0a19dc2be86890d0e0b7422b84771a4a1ecc1368d1516a614143d78d16807b19dc01d86870112036c19b8033015e1a1c34484770d0a19dc2f28009221615f401e81b317a900f62f280092216047c01e810319c900f63b18719007a15843bd80de823f1794004910b0472309c08f8c1c81ab224c41d40898112035206dd1ed1075035634286770bca0024885803b0afa0404344868701aa1b943959515006611dc06d82e317a9036e0d985610c5618b421381b7183e338411c80da836f2aac11c8b3d18260fcc60e41b38bca2f3408fc45708b9035634286770bca0024885803b0afa0404344868706320354191803308ee047c5ea8bcf17722f34544845703ce29aa08fc03b0d0a19dc2f28009221615f406a86e50faa1a24343832308ee00cc080862b0c5a109c08f81b3184e2e8c0f38cee836715842f28aab20fe064459e88c515e5047e33b83190d0a1794004910b0afa047c2b08a70823f33945d18c8f19de115c1608a5481ab040418c862b0c5a109c34486870d0a19dc08f81b3036e0fcc06a83211772079c54440d58bca00248858a4b14c6298406a8bd4836f0c845e741b386422f3208fc321178100ee08f8329036600cc0db8893061604042a8803a836f06cc019855102021794004910b036e0c6411b8d0f19f230b46758d17175e14240f3845714d108de1858328836f0ca475683e9112d06ce194804f04ea0cdc05d896b06761bbc4a4858a823f1a243438b8c820306dc50b40db88ae2a92032cbe306423482004c065020200242f292ab0e5a09d434380db12e61e844ff406580ca0c3400480570bca4aac13a86890d0e1a142f586290c5618b430f81b30a72040411b912922260c9c3cd80e7006601ac04a949323da147c1d484770f0a555460f8ce1023e33220d9c0650bca002495585c70b9614842b7830d0c5a0e241f190ad04d631145c28c531776303416c81b287131794004872d16410c362f285e927c908de2f292ab0d0a19dc194857a81b70c9c06d4101a9860022032c0090bca4aac34391c68013285c00483e30dc901860308bdd062e2f22030c31502010026372872b00ca273c032800900c22f24080c32119b10186030861f0c522cba057c30b06122f72032ca170dca0f7c3168061215a00241ec86890d0e01945d68ead006611dc6648cc51722115c5334065942e1b941ef862d00c242b400489b900ca) (q (ReplayFast.packedGroup 6 0x358c6a88d611a7604246944101a986012444b80a7013e0e3427b8a870a6103c619d833d298622242cb92790af203c44a492d90dde0bda078c5350205022e0ef830c80ff01fc04587930f520de401782750d4a253c99686688033530c47b8018811703c403fc07f005e0dec1bc801108b2253c395889307be0f647568949011604d2078c07f005e0de407880110cb611644a7872b112625240cd40f186f601fc58280a7002203c43d8805f805e09d41bc86a508b2253c39583df0cd20aac02f886b0946484a078c07f00220de401794c306f61ed4335892f2a3611642e684270c4e0f7c1ec890e81bf00bc13a801300461984008407f8f5e1ecc017837b06f201fc43080df002203c4080813584d637ca080c0f1097e530c2bc875104ea37cc13381ed0946003c71289251506114452d8aaa81e309b4a5240df89ba0042069c12118d5022e2c6833f136101fea61802b13c6225c240810080db10f4185831d1f0d00be045837901a600ac0178443036e2c72017c0d300ee022c09a83790f5e1ecc181807f00da00bc1bd81d7294a255407892232a02128c06f873881a704d43d9808b00fe01b4017837b06f2034c00881d703ce08d413b833f0552488c8e686130cfa1a348ab423586f20dec017807f0022079c09a87a9011601b41b484a32445079e2208341068a02dc49e857f137e066a0a4c3ab07ca00aa09ac319011701fc0f1802f06f60de419e833b066e02ec0a4808b0f5e1ec45c0813480f3490403c873f25a1022e01780bb06f20dec92a805102920cdc19d83b900fe00bc05d837906f6495402894a502920cdc19d833d00da1ecc35583f527ea099c04582408293052401741dd80021fb20cec8230edd02be1ea842a80ff01b41bd837900fe02bc1348ba4829302ec17c837881a70de41bd94a5005d02be008807f005e0dec1bc80af0d1e25cca5240af80da328203fc06d005e0dec1bc87b30f5e02bc03f408b81160c7445d40af80f609aca5d90b700a214d458f407f80da00bc1bd837901e209ac8a4807e81170c7473c8ef50e2a3d8203fcd4f063a3582036c2a7005d017e3128623229500be1bd8379173e1ea43d98333065a0ce419d802f029207740e98259274a48dc5108a6d001e00de9458b62805f21845cf401b8f32049c2cc40198092029c04f85d30cb201b2008c0110de21bb41bd8379006e017c3d7886110b6110c224880107a61fa48a280190e5e006c0ee8011006e017c22486ed0de2216c400844307a61fa48a280190f5e1cbc00d886106f60de4a5295450469006e1bd8379003648a419d811d17020cca00dc1d30dda0dec1bc8339068a0ccc84c8251294a03c40fc8993099e13fa00cc0110dda1bc437a803700be110c3f4914508920f4c42d880110c21ebc3d987a90dde0dec1bc827d29860064148895707a20ec4980801b03a61c242dc833f18d6094443281f90a6a13fc0788b77033a29b408f8b131ae2033c017401b8032530c255879d00fe0cec17b896b18d6006c0458535015d022e43285e280ff12ac167826d13a2275ca95405fa65a110a008c37900221ecc02f82952a1200da02fc0110f66017c5cf40118022216c04540118116218403f833b0672017c1d18379006e110c00893f5245245141ef81e7046e4792008c08b006e110c1e987af00fe0cec19c833d04f2017c1d1837b06f20774a618019129221c41ef83d10a6a0044009914506360ec43ce82f70dee1bfc40080af89fe07e42f1408b8746022c32d951a8117017c1bc83c706f20dec1d1805f08b20a541ef87bd01a60e2203fc05f07460de419994c3052a2524438857905a2014c05783df29820fec7cc8b6107b601fc1a187a506120eb203fc37900be0ccca6183fb01160a5416880af07be21c40298f9920020ea42bc83a303c60dec1e28b6300fe003c1238460884f189431a85331655022e1fd837900be0ccc14a82d1015e0f4413a83a30db6196c36986790cf62e1c167879701150b3e25582ce87f721841bc805f06660a5416880af07a20f7c88b87a9078a0de402f833329860fec3d789490a6a15e41bd83790ea2216c255800f16250fee1bc805f06660a5416880af07a211bc71283fb0ea2003c4e443fb86f2017c199829505a202bc438801300220f4c00c83a306f604a41b4800705621d240fc8df2878b0de402f8333052a0b4405783d107be09d418d8345024e11bc712879d078a1a2ca018662878b0f1466a8666863748e42cc868b0a9a18d427c87d30c21017e1bc837b0636017c3d787b306f20e8c1bd80370886274ca5280f113261aac1fd909507aa0ec434691570d6d0feea5286ab01e225544e9844322c60f4c4e7823503a60fd484c830301be00b405c854b29761ae42ba8865041a2e2c27140df808a014429a80df14d90fd6a5290b71112455a11ad4a513a6488c133823512d6117c15743f38cc6022e3c4866710a1017e1bc89cf0746078c1bd8193067a0cec19b80bb294a42dc0f8855300a20ee43d8808b1f76419c7ee906120c6017c6f0413581163eec6f090671d323f748309063026a141c2c182b7143d022e18e8faf1f663a0c0458d7687730ee418e8de11d323f74832912d20c10ee67db8faf1ef635dc4838fba87634dc419c8b82805f00bc72b407f84ce01fc7588f5711ce3daa1d1c449006d0e2682783211c910c6e25094a4815f) (ReplayFast.packedGroup 6 0x178e25488eb10b1177619a89e501fd173627e87f483d710240f582b08b973f6c2848fd4848f091ca974541869e03fa01bc0370b5e47ba181caab001e2d8a036c5410606160c03645c783a2068c10b45b5a032366c28490168b3709d413c84908ab7156c11c8d1c8b2b411482685611d71164673083171c7115a62b4947c8afb003402d43798afa0de46d1457d86160c5c6c6457786be368a2b8c57106422a422b8d027062a3962230c4610ad30c5c2da433f867e27922b2c6af12e5158e5ad800f1551157e0078b688a8f074401644a78a8e500c1c48832860f20748e387e30fd2129c18341e9a2c607a42214555887e293a0eec6ed0df207722a8d4e70909153627e863b00ea1d32286c3c907823e7a27fca95001e2cd227dd34d0ce113e641287f680773e9401d404d809a047a275c65728e1136627d80a323d50f563cb83d489a723bc19344c98e4609ea263c15d280e0cd2262c04928421bb443844bf99c6155a256cea1258e3c5223ac4750923003407f44758436529405d925500a211d406691c6891f099c2ab447584360034a528571103511867dd830f2065089e75a822688bf07fc135445d89461e3a21ecb6d16ce16845b04433859220b47b8430d940a0c32218c00d26d510ae6db8db10ac234ba200c1bd20ea49c205bd2a717f100f602280b700790fee3bc912086df0dbc57343f58e8a07a48c0425786aa0d4c12b43e184ca044413543db9fa615847eb43d5801a1eea0dbc1b709b10f4e37c86f1078b1abc8e3429784a20a5a1ddca85086e2a621dcc3ad0f390ec600e82b0875b47940078a7316e212445a7432d865a3ea21d5c7230d750e8e52b8ac315f62be44598ae887273bd418b8ee887131f843f38610859b0b341648964859b404c1668f9486f70c5469b435f862e0c84696434586be0d121bcc2fd1b2d0da63eb83170bed0d161a2903086bf0c5c17e9006868b0c2c7f44341a5fe00b219fc6ef139d0cee19d8f1f062a380a19dc3210fdd0ce61eb954c865b3f44159901886373ae42ad8bf1208d0c663cc889e861b36d44368d6e8007000c36f4309801e2aba143c337050d0b462e482d085e32bf4332840083770d540dd42d18caa2a042668757193d0b3e527800f14ed0a9e1a59080835706ac11292c88357493c53f41a58356069214ac7190ac21ddc001d0f900050a4654c8aa1106a29fa134d1b905e1094618a83171cc5091e2038a1a8483457c50e4237845e12741c983e108e900662d18018846b1bf4384421b801a0cd20f6c0c5218507a63f387e1000218420f3c00d16050796370842a826b034434f892b1a3212f448c4121a48a25ca084ce73114e50ca06fd0950041022e5858317061e3ec202fc0df147600ec51e8a3f1426022c133869914321154519805f2792192499e8945146224ec5be8a2d0d52208c41d87d525fa10ec50e40df81be28b401d8a3d20f2250c85391dd1425037e01d8a3d0c7e1a5451f80df14624c5408440df80be00ec51e8695147e037c51984550213022c50c40df942600ec51e8441269a2684007826701be06a45778b2509b9037e1c6844110d2125ca39403b8076037c51d403b8076128451b403b947e284c34e85df0d4a022c50c86b320ee218451c853f007647dc51940f58242517c01640df80be284c8b18a2d08fa079a02fc05f011729b447280f51466037c0458a6c81eb54ec53640df94da217438680de81e31204431408b90c2284c5068a3f0d4a03c499b93cb1476064427580f51d62022c7f8889924a604246b381e51e8d03c651f8a0d04d6194450984eb020628ec045897f01e22732084ca0d085a07a48be8b1e80bf286451f87f1141a43245198651142607b451e805f267a1a649519159128a28c407e8a2d127644bc09a8a1d147610fc44d87e523e24bf451a81090316134a0f6ca3f0fe243240f3d53b146504d60e085ed1af6270c993848d0faa10b49024109801a0d7a06fcfa50c0a037a07ac44d01be040c07a8a3a82071fac94d40f5941a064434e844d01be03d451f87f1143a10fc76491be81eb283442e881d22fe45d43ea8a3b01e2484206fca0d142628f45368a1901be28ec9c680f1887e287206fca13146628f45068a6d143213ac34c8455147e1aa44d091f3091e1bac51840db84ba1d9a045d0a7100a206411286b3098a50cc7398645146e032c03fc7d509764ada02fca1312de28f2017c2f72a19006634f80d1202a086c0c58915209500460248ac8801b003403f833706720de401794c306f600644b4801103ae1104210857f26a21eac44a8635042e252447b86ef05ee031406f8f9d20e2099a00cc01100fe0cec00693f5066e0de4017837b03ae262c078802b112e21bc00c826713d2253c06d87b309022c6200cc379005e249c94d400d80fe0cdc19d8339067a0de4017837b01160e8c00c82f52372098c006886100bd00363d787b1001903c64ab90df1395006603f802f06f225a404583370672006421083df253500661bc837b005e01fc19c833b066e022c00c84a101ea49744b483d101e2220c1318101a28a4732078d01b0ac62ec42f1408b80fe00bc1bd83790022022c13480f124f21f62006d4c304ea1ed433588f7125e1c141c6800d150e0eec21540f180220dec03f808b04d20cdc19d8339067a0de401794c30f661ebc07881010a6a003693c8b1f001a))) (q (ReplayFast.packedGroup 6 0x142474b45cb8b96362a29bc537019d0b3e1678a528c57338c19546298d56067441d46258b92033a310c26b067508a61ef82288c3f355c6a986c11aca3584307c7630461023e058808e893f05c424f803a8b830d449df416b82d61702143c287069a170643d803a8b2b11249f045638c4e1b84975455183a611aa29dc1a3088221a41c79478888f052c0ec80450d7a038c37486fd088e42ea241c317090512de25b90208913175c067446b83b2210a233c8d3174e0ea424242a5a42e0a9410b43f987f2033a208c4f3019d0eb62f2804509d616ea1a2c04f10e21bbc3f4909513ca0d1202fc79d09563e3201dc03b00bd0c6e24e890280bf017c51e8649142624a450c9297146206be0e681ae85ff196406742f9a59e033a118c3b70e2e15443ba422f835a066a106c31b0b29056e07f815b0665030e54780c28327014419a40c3818612420c0c00d267d052612e94e481e700343dc835500b5030e00680c30b824cfa061c5c1094200343cc8a8f00b603cc24484f30cb2030c96940f3951e1e64006827501e60bfc1b140f389420034547805b0f32170413a804f01a6008c08d80f2826b088404040d5a0a6141c82b40b984ee09d403640798b5a04d200ad485002a0a648d883d1244e4c040e4406d92be020202cc00d0ac61a3c02c9237066a17244fb893480b300345838563094201442b794c301fe035402c806d0f721804117822b0bba276c37b89c7022e08bc0b9824f1f1a0d9c15483ac80db03fc05c89fd045e180202cc56301aa020400694c301fe01b402c835500f1016600694c301aa01b40288b9700b225c42ab40798cfa1a3c028824901fe02e44fe834f04621adc338807912bd016600694c30ac62c1c2b780d500da19f434780510492064c04080ff01721a0c34484a10f721c9402c8181250219c423581730402306c4ac8227190a42d43e4863080b31ee407f86830d120be411886b708d619c40a4891702e601e4106874100b22e6497442f99f1a1a0c34485dd030e1e741b386f725ae05220c9c0ff01721a3434186890cfa0d4c23384ab0f72177494081870dee052420882a081ab158c05c8b8080db09d413c81b1002e009413b85630d1a0ccc2b781930f5e1ea429d82f90b2e01b406a89c48c0309942ab45f78dc233022b1c5632986086a2f8c1b10f9620bc3df86bb0f75158ea618563001a03fc05d819c8ac7158c004800d05dd00262f280092215158e2b685730d220e0c49a800d0c41157e2af8ee3079a3a6a2afc3cb07923aba11bc303046e033a27ccab3001e2dc226ec09d019d13568a287e90fc62c2224dc535019d0fce3cb9131293a10c427c87fb0cf24d0c30882ed07e50e8e42a83a288731e5c24d415f82be40a2202d2d5019d0e665058080845b125c0f08733045a4174385839926e10e8e4db898f092e524c4dd432f8ca61a84184c6010101021e043808085ff4c4c5c787410e4e1842140c753010109ce5398439059d08de90384bd061106ce2af8aac82830214040411f851a0cd2084c9510aad03c68ec8080819f033c078953b168d03ee3ed827281e303c456880fb146a047c5ae87f1019e4a2483b8b5681e3033c07888e5021103c65548b2d01e208da08fc0cf10ba06ca084caa914de033c08f8109168e050488f898316b21f549078b3a8213047c08440fb819e03ec5638ad081f7033ca4880fa846f11f45a341b3a646033e5548b5b0ac62b4432480cf1676073499e8b5d035f216c8b9848d07aa167461d40cf96b62aa434c856315a2033c5a38455252e2d72067c0cf03ae06bc596838d13da06cc24b82f51736467c20241b3835e137459641af96b62aa434c919d16ba4f244a2893b0c9214545ac88230d5220ec3ea94cd25f90426554822514de033c07d84a10d4a2b445aa8841146a034426a84590faa1fac0848b588283139441181af046d047e43080ce81f7033c43080cf01f62d1c7d28b5d0fe2208c3528aa914de20dc3ea811f16b245d4596818f2901047ea9b91a681f7033c5378aa928b62d7442e881d24b245fc59d87d508fa10e48d38b2d22ea2d62067c56304ca29bc5548b5b0ac62b4444e8945225e07040388a3505022bc2040c0cf010218145754081819e2a14040811f15f225bc4a090cd15864a7c94b8ae8819f033c52b8081023e2b0c57c8afb267a2ba4542896f1286429c324869908aa2bac4e0882301f62bdc8ee8ae108820e3468584970e6221548cf81b30f7a20ea07dc081023e2b0c57c8a850d322bec22a8aeb10464cf457480cf14ae27048b186a90002116c41d838905ea1242067c081023e2b0c5428af903c6192c0e0889d23e64b0498f8943143a2b8440280fb15ee05041d18bb110aa033c62e818b0fd61824a6195308283192c44e8a1d01f62bdc951810515ea47cc24689450f3e1aa440e88c129ba18940a04241838216a49c292f282832c445744081950a050457a82ff160a2bc4327860f03c6029c50e808109422bcc120869f0c82238457b84bb0ca637443f5832f089647046974135832204d20a0c60f160a050417f81e3014e287404085c100090506250814085ff183c50e85f114ae196c2508af3160a2bc435288610da60bfc2e08ac315ea31ec2fb460f8d4a183c52b88612595183e54285f1158e2b0c8e185f7aa762baa2f8cfa515f517be79193091d41179e02280490669) (q (ReplayFast.packedGroup 6 0x9e18a800d01d60394013835f0c51009e006802686d742544d3435f921a155a18ac00d06750c2e8328de10a124182008c01110e1091e126824f0c2503661ec890c80e32aac2d78ab080a7003435486ab01b24aac03880530616091c06782590a0a057a12cc7f30971091e355807101b21aa49558053060a091c352830b0676054402d859d0cfa0274328826516360962185c6ab00e2036435492ab00a60c141238ce302b2159a182c59d0a6a033c1408ce3061613b2140c15f0a0e09462bb835f06f5057e0af831506424082029c0d911ee1c9c12386a90d564aac038859d0d4a23bc438829702de014c418811b060a10f2123c6a90d56036495580710b3a1a9401d94a5048e033c00682970c4220c432e825111ee1c9c29984f31446139c18242518076091c06794a50b3a4aac00686210cba14c42798036848f16c42d68b6281b30364006846081b320c423a883101b201c42ce86ab0cf619dc33a800d066a06c400580ff1346267c0a681590e3e02ec0168b0d00a20c3c4d38507019e14d442d86e3122e1e8422182470736119447640d9801a155a038c0710196094406c83c70f660cd206cc00d00e2032c352829710621aa435592ab04a21eb41408315064203642e180cf0bae45e455d830508be3c7a140d2ab065a175c19080cf062a0a049d3432d819645e455d8305145e0cea128c071019600342b840718d5601c4a52800d046e058425f8566846f022c671836a80e3003435486ab066a4aac038815f9c620c5c72940718d4a1aa41f285710bae2dd406786ab0d2608dc903891d0d8601c44a1815f065a20140c5825118ba2aaa1f2c03b07ca0fdc71d43e580761a942b8862103c61aa43558335255620c42c887ad07ca38dc1fbc36d01010f9619a83171c6238d44018e2f077a00ac3ee8481155d0ef61e883dd1c5a0ef46f5439d8c5611821b5c4b5196d09469178ecb03161f54128432d82be062c35286a9155e2db4007924915ad057e35286a9065a057c1b5800f16d90dae196839c82bf0cb40af86a504ca0dac1cec6a9155d0dae3548ad70d4a1a4c10f8b6d0d8e2504866847f169a120459991970d5227ec56b86a515fe2d049d98700865b057c00682518d521aac19a92ab0609057e355883102be0dac2b4862b04a10986130803a81af23c42f980d7057a33a218ec2ed01fd0c663fc8049003a008c1ce80dd1c1249f4a428a590d1e489a0e0c00d163504960e081e3258200ec092830d887e020217ace6b07ee3bf478f87a70e2e434c79042cd9da2353c0998e64855f359473d8f22854702143a991b311c5095e8d98eca83b319740674187865a291c60a414f851e03fa06ac0d51b8d042607f800b05d90296040830d0baa21e45128d7280c71ab422c405f80c6017c3d080ff066a02ec00580ed24f60d3c524808080bf017c19a815d0f764b0400580ed00c64fc43a780ff017649ec0d8838302121f5439180a501262cac41795350cbe18bc2238c4d18ae313c2ac8ad2814b0204960833501da3b0c0ae80ff017649ec07481b10dd202940ec90b915a62b6456a8a930c921684a328edb128a0b1ca6f4109a5821d3c0768ec302ba49ec074838302121ba405285eb03b225ec28e90b90a5e2b4c56c8ad5085a112434b85a124c21b84aa04109a58201ec00e809318d6033c8a289f115a62b6456a8697128e4b9a031c335001603b40ae80ff017649ec07481b10f72018c37e825680c70cd40ae805f25821ee400580ed1d8603fc05d927b0256018c73a8f591e3634241a78ef080c72b64005833501da2b4c2d0831915a9017e19a800b01da3b0c0ae80ff017649ec0d88761013a068c031805f24864a1c8c0406381fe0cd405d800b01da49ec761815d03621d840d185eb01d202442a881d1013a13ec1c1818707ca0fac10789a509aa1ee202fc335001603b476180ff017649ec0ae81b10ec2068c9808397277a017c3dc806316121e4c356872e80bf0cd40768ec301fe02ec93d81b101d202442a89449013a033c07f8335017602040ae927b00e22b4c56c85ab15263bc41598eda80170cd407f800b161a02ec25b81f08017017c07f83350176067403d81b1001601644ba91c7061e1fa43f18109019e1724039863082131424283858f0f5a022a005c335021201ec19a80ff017603e4028830f00be002c26581b10116141c067853505ea1bca032c43300c9017e07f8335017606c44fe82a3055e529400589a322ce0b343dd885b00be053c22442cd866a03fc05d82af01f2014418794a50bae033c284858f0f5a1182157c0ff0bba1bdc377888905de06c41c180590aca0abc4ce830f17a21eb406785090b1d0a8e07f88890bba0bbc0d8838301020a8c02c82af133a2f442e880cf010a00ea151c0ff066a02ec0ce94ef2a6a0a8c16687d5085a110419a94a501fe02ec4fe87510c0229f4939946f12a21b143dc8a4112890b3607f8335017603e4a52807b0102177437b86ef059a0c5c18e8f8b087e1754160858f1ede1d6c1a68b05125a22e43a885e1059d0a8e07f83350176002ca52819d228a1ff437182a30882180225bc1590aad0c3e7c783171f1e0c3c7d642fd8a1212dc17e83171ff10c2e28585051b9a0c2c6c846538c92190c55e46518c6e189ca6188f70a61193e34a92328c9701644894645a05a142481145c38b8640aa316cd471d2a) (ReplayFast.packedGroup 6 0x4254340881f0d5e17fc27a9127145605fc0258327160a175c01d906904d60abc04082f50c3e04cc16b82d31d21012e27a8a2b0caa449c03086d102d601bc02540618caa449c2eb87a70a9a09ac025405fa556443c32a80570e5a4fa413a801124a2116441d86af0eae1ecc8934053a556015c39680528097016c050816a803f3c4c1db8f228023012c008801f0e5a4aac029d3e922c6116a017c50d00a60efc75b401f8022012c00f802f2449014e2868ec6803f0044025801f22c6137c017c00b005d007e008804b0016007c017c09d001a094a00fc01124861aa45db801f2301008e59b85f91595007e06f822680234fc4025800b0022007c011823b09be05ec3948525036a00bc96c82eb02b500be017805324f6059419a40538102014c005950c805f01dc005825326ee0ccc017826b0abe00aa017d1450d4a1b5407082628047007c00893f10016008c0ad802f02b20c9404080538896463a017c0110046002ca86833480471aa400f801100164b6427591cf29da00741ae8333275a112c17488ae803f0044025800b003e13849218c8d1046012c27086ef24862f1c053815b005e01f402f84c702b211b200fc3830022012c2928519003e19dc35486a527d21fa4011844900c20fac7f8809f001a017a00fc0110096007c11d80530892012c00885250a32007c11d80530fd220ec343838300c20fac0448ff1239d0226006833502b242f402f4061881a102a029c7e900470f9c62583ec803f1464292838300224fc42f28cd7207254d43f58823103e007c172940b27c21abc8e487ff08320e643d4874c803f54d40bc8cd70bca14941c180110016007c049815b04f2008a00fc04b003e16ec22487ff0d5d007e00f91ce8023443c955872d04ea012c005800d0022014c0498299034e1ba2029d251001a0044025872d27d2501c955827527e220ec34086af075a1d0c3dc4011a21e4aac025872d27d209d4005805b0022024c92882992ab2008e175866e8023443c025872d27d2501c955800927e2004470480230fd64702011c03b01e604c2008c65504ea20ec34086af24fa00ec114946d0b7604c43ff95548017002c006806129860cd2005c00d00c20cd400585e700a60044922883b0e5621c2008c00b001a018419a85e710e20034030805b066a002c00880530e5620ec0ce802319ae20a48774023801a018402d8053066a1cac41d819d02be002c47b82590046004401d808b01024b641b681e3011221841968e3710060ef443a408b80a60daa044c591064240c2030c0610176002c00881f080c3002c00685e7002203fca5292552986152c5e88f9c808301040cf4023801a014c41c8823004625e41954023801a0a5a009cd55079e04ec6fa400b801a014c009800b1072208441189e50655002e00980110016529493c800b002600340298379004620ec3ea83451191002e4308013001a002c015848105de004401d94a5050a123c55880591f96330c0d9856b0b52022a011c00d11de13b434594c317a20bf40674013801a016c19a805301120034128801300b2057c8ef9087019e142412c401390c2014c00681b1293a016c19a80110076188441480b302221d44324927300c220ec8a28813033a004c01180c1025a21ec2ce82672452003c330848d153e23fc5594061801a016c19a886100221884029949d105202cc088888907064aac030803b112620bc3f183df0d221cd49568211104e031407582670cba0bdc12685da82230044029909511260f641ef89f304ce0842059c861002200ec029802b134e120484a807115662abc55887d519ee0f0405940eb8ae20a040679221006d03963f1845881b3364c282850b1b21031e7fe8ff70a0e3652039c6451b49009e125824680230034039833501ca1cac07580270bae0042013c0e5001a01cc14b882f29de03940068073066a249c0068073066a23dc072805301d60a5c417889301b2016c030802707060f7c3f592ab022205bc08d80c70d220934132865d20d504462eb80eb801a01cc19a80e501b2009c067910f02be044412c800d019e0cd488788f7050215c402980eb0f5a20e2075c00d105e0a5a072c00d00e6016c19a802700a620ec0ce80132986057c07280cf022203ac12c41118a0a14242b8816704a10396006807300b6014c41d819d00260cd407280eb8e4e21c2072c00d004e01cc02d914508b2014c41d8821103e0674009802301ca0cd4a618861038a18dc2eb805b0182008c00981b102de027413287b906a61c22072c1b10c4e196432e82650e12175c3798b1a81b301cc006833529862a8a039c027001a058406c807304da03fa039c0d900e6009c0b0826c80e7036432580d901ca06740138159001a002c586816101160c3c28380cf004e05644d3805301b2058400681b129625274168802b00e608b4240842f1d0e2ac48d58aae81b3009c0ac814d02c20034029823701b202ec0ce8ce301f2002c5868051061e141c06794b1005643fc2408ab1155a168455540d980a6003407f804f16fe009c0ac899f01b2269c1c189ab02c208dc1ce882f11de0c141b482292555009e00680270acd036600680ff0362014c411909501b22a2a013c315004e003425f4027862a00340728027001603ac088835f0c520f7c449821125ce120c256435f801a159a075c00d004e002c18a815d04d9))))) (q (q (q (ReplayFast.packedGroup 6 0x2a844b79231128225140de8619039a4334450893b29a62ce41228b49091a08b40d78b4d03322ca42208cc118160452116c65723321f5420041a593be062c0ff81a5035e2a9c46686d70faa2ca4136882a835f25bc9188b4d1282186445094d300fe2d220bdc649035e2b3a0b2c41128a5004600882fd02ca2d24008859d02f62ca4040830700f62d3c3238bf9128a24ec488915482cb0c0c0084097801603b48944029a9d60cd2008c011060e01ec550802904c205440ac835d169d00a600886a302f62ca45508b4f116a080c18386470aa6020489f8945127600a42e791990faa53a2014c19909020aba008c011169e09849ef40118d7e0c1c3238b490b5605ec59480971542003c56780110196506c2df818b07920f349f68edb0a3e3d72008cb4902f62ca41838aa100522d342d580110cae0e140b281fd066a495c303417b860e025c03d8aa102f609840a8816702b22d3c1ae8b4922c616ac5a6822d245e12f411c8e5086bb0d7495c8b4a86bb1a6428884bb0af105ee5508081060e0d745a78647227e251449d836b169a0d7c0ae8303169205ec91784bd047237f21afc30701020d745508b4f0c8e44fc4a2893b06d6025c1b4835e86d72df495d8b3886bf0d7c5a6436986ba2d3c55089df060e0da42d28b4b02364ae21b4c091012e002c18280ed02e237fc0868239005a068c754435f969208b48a8435d85fa4f7a1a4c26122c10d163948232867f051c31d432d83b20c1c10942af81da01fe466807f055d0cae42784aa86434aac19a431580c200ec08b82648257049c8e640a38256028a135c12b2429027e095809e825304ac094408d82560232133c12b04cd098e095826a82eb04ac131403b82ea00ea0b8c171007505ce0b9803a861f122401d4093812600ea183c4dd007503b6076803a860b543401d43038ba200ea180c5c50075055e0ab803a82c3058401d416982d200ea0a6c14d0075058e0b1803a82cb059401d42fd8bb200ea0aac1550075059e0b3803a82bb057401d411b823600ea08bc1170075097e12f803a8297052c01d4113822600ea071c0e3007503a6074803a82b3056401d4091812200ea12dc25b0075025e04b803a821b043401d415182a200ea17bc69f0ab50bd600583f2837709e40dd42ef801a10e2172c30106dd0b46005830684ff002c13f4287866e0a1a157c63f0c9d0a5e34d850e85231c0c5d5428580162632140c00b136509b600589ae8113003c0444259867e0c9a129c7cb0755094600589b6849b002c4c7424b8016240a123c727290908de00588628147140405142338a02138a116c50109bd033e29c80ce845314c406741f18a66033a0f0c5bd019d073e29080ce8397133406741c78a46033a0e2c519019d06de28b80ce83671d5c06741a7899e033a0cfc759019d067628e80ce832f14bc06741798a52033a0b7c527019d05b629680ce82bf14ac06740938126033a04ac095019d026e04d80ce82b71954067414789ee033a09dc4f5019d04b603b861082170034085409986e2026208ac1b10229044600589bc820f002c28940f585d211da059d4db0f5a06fa044c05f0d7e1aa404480b3212a54cc3ea864912de08cc56540898c0a1afca998089005503ae0ed83ae81c3171c01640df832229c206ec47d09fd03161818ad2816b174c06740b394e62b3204ec021088249940eb808b12de250c853894122c60ea4324800b0bf2027405989df13c227745a6848d0bbe302c0068b95018a032c2df818d032e121447c88f5220a02d43d08ac513aa0d3c1478398816b002c11f92650882075c2468c0b172a032c2df818b0bf2087c34c86b5014e03f491a81cb10ce02d443e853d0a8615148ea8b4b0d56073c1a481f30b6e0df426c40b58cda205c17080b48167458c04585f9013a2d344ee89e113be49944b78941219a002c1d48649048a4bbc259884901fa072c0e388130efe0034059814f00b60d8c06582ab0b7e18440cb848519aa23e40838b4a8167022c4b78943214e17e404e8941219a0914424800d018a277c07e877f014e12cc3f88441128a24ec005834b05da0bac05993bd071e451406e87ff0d5903168b18b4d0882002c4c6828d125a0fe45a440b3a2c62d344ef8649005a020405987d50d5a201c27e87ff02d902ce4ef802d102620ec8e38679169203d45a5880d096200ec0f080ce814f0034220926503ae002c1b28c0b05da2e543568327135e0e7c480409d80162152045d16300162acc557933d0d2a2a6422a885515410086015885b0042022454c933d156502260448e870c9208fc4b78515128a2bfc49d86a9212a1f540db880a811308fc0d583b9052225bc4a090cd23f22d144238b388043216c015802100be02244b7851512822d344238b6e81132a84557847b1565017e00583a28043002c1d1885b0002195c354802b00ee01f402f87d51ba2460441d80210d5e1cb40a3407d92fa261c6e4896f1542211c559405f90b600ac324807d08fa017c5a8407d8c922acc02fd2fd08760202029c9050075012e02592ab00ae1cb49f4822915bd012e92880570e5a4fa441d910f009609d4410881f0de5012e025925108b1012e92882750e5a015c9f4805f0022012c41d86af0e922c5c040404ba556015c39693e9221e017c02980090022012a037c12d00c305bc01d404baab209d432a800b1076) (q (ReplayFast.packedGroup 6 0x2bb40c8c8d710e61dd20bdcf4105aa3d82064c179031e159c0c88001092e233c003835906ae09dc0cc806b28421bb43a480c9277e0114545844903f6083ca9240c980d609dc0248a8b0d6e1a1c345817b0192005401641998ace05ac0df804f2362187c16b8f2f1ec63d947b08769046105e60c785670322000424b8357285e066403a8d3b05be119c2214075831e125ca248075285e0d5c0d282c9010a0fc416681790e4e52141098a10834b063c24b8357285e05cc07f87410e4e4a9418741998ace22f40d282d3033239ba0d2cd3b033343c416f4191831e0d5c22681450556115c02a416586ae063a0a2c18f06ae0594000814508ae39a20a2c165031e159c4678001272e0644360813305a60b5c16484571e123b3c0a28f0083230004a1791ff00020b540c884571e010646a1783590002016c22b8033806605ee28d87b882cb063c1ac856700024e5c77f8f3306ae39b402a80b102ca05ec89082ad0e82355c6fb88d51e5e04bc44282d502e246dc79389391d45063e448818988de00020bdcc43188205946ab806b285e2e747978f3307f60b54796851b1e4d059609982d305ae0b247938f2f1da605163a08727290a18540a240559cda3c4c02a8615081e50846ab813301020b5c1648f2f1da61c9ca42814588924a94196405586963bfc736856706b23ccc890910511b23c4c79380551e5e02047898eff1cda0b4c6ab805b110e3cb4798813705c904961a68001024a3cbc06d834b1e510496092834f028a3cca092c125010105167368f13028a37dc09781710efa050a0a2cf1304b2221c76985571e623cb438d875f026e0dd407688db27e224fc93b8f2a824b3c4c6ab816b0592096476940db891a224419b844f1e261d3c246889100160d3c1a680db05560aa404082d705960b546ab8ed31e4e0124704861512021ee449c8105a28a062206dc44f1e261234448834d089a09dc04082d70596355c7698049284209543a489910f3902fe7a48ed705963c5a04ec4150812103c2099525189202743aa8689188211cc043409d999a310c043c44f000101fe31287b880b302d417c400180b22d3c00081e315421a640078acf04ca06ac95180fd00fe021c0068165169609040b9807b061a06e2043c00100fe01645a781e3010e02348ad4087954200340008087031e01fc02c8b4f001e2b3c95180fd03c609940b8800b01da2d242d58f1b06ea237446c90e1220a0b7c7838ce31eb6252c76d407f80b200045a78aa1001e2b3c092807e810f01645a7800f159e1a640008087028901fe02c8b4f154200040078acf25460c3c0f08105169501e600580ed0af101664308059216202d4197800080b312845a4805900022d344308aa100f20bfc05a951a80b3030c5a584a11692000400682fd154201645a6819110c202fc17f951a80b30bf443090b0803301ac051400194ce01645a780c3169600645a8885f000249744468b39159e07bc05a83d4803301fc02c8b4f016a02745338059169e2b3c00c8b390002030c2018cff169502765338059169e1a940a4407f94ce01645a7807f169613a400c8b39107e00042508b49013a2b3c3ce8770813b299c02c88e5169d01fe02c80c3169d00665338059169e1fc455084a10186100c5a48b4b00322d342ef809d04ba01fa04eca6715421a7c0008acf0356081200cca6700b22d3c55089df0002006406d8ace80ff299c02c8b4f13be283c1458767085a2ca49348b4c80b3299c35f800102f62b3c02c826700fe0664550896f128620145a8809d1ace075c040808503b220241098b290316145462e8b4d01961aa422d821a83332b3c5a8933d1671016602c817b801e2a8202cc05900ff4a5c0bd40598d7e0004133817b16a21fc403f842d0882080c1078b2923562d34006819916921a9c8cc860308b6077426b8059063a09ec9b341998b5e480418f407f80021afc56782670c9205ec0eb89df116a2ca45be8b4d010206640ec8095042a062c0d1807f16922a840d5932880ff002c3cd807e83331afc5a69079128a244449d8b5102f600042d890a90faa027422c417b96721afc550800f159e073400086990c924cf49188b5101fa04140d28b4b0f3e216c42b411ba17618ec05181c4820f485c19a407d805a1b84a3b4011861e126a000c01100160d245a78305023601f40308001167202042ce9425128a24ec95d830e80032a84008800b060a046c03e816b06922d3c030859d284a250c853825b159e277c0838b2923ba2d34000929716a202749e18498820f00440058305023601f40b5834904b62b3c0bd8b49020e195c117417b8022002c182811b00fa0c0c03041078016020422081d7169e277c0bd8199020e2d420ccc83f013905ee2a98b4d088205ac5918321051a05ec10091ed035e0bac5808cab019105ee0cd9517097a076203ec349169e1924008800b019603b45a4817b16a22a840078199159e062c99e807d1672319404e8b290336195c0ec8257169906be22081d7042e171c0c5802d245e051c121417ba52e0d245a78b391542003c0bd41a5969e123425484a5159e2ce40e686c51c562a820ccc00f0b7e2b3a08dc199022e2b3c08d8b4b01fa002c1828aa106922d3c008800b12de48c44a086191142534c5a480ed060600ea0ccc349169e045c567811b1696044c08680fd0022002c182814d034a) (ReplayFast.packedGroup 6 0xd341ab8165008e50441698d5308a2356a020c00702d6007c7e6803309a61c9c4e780390f5a3c447b38e7d1eae1d8c5738719032100e600380330e4e00e40208e6b02d6007c4e784d31f9a3c7c77e8f190ec602c438c81911a35011642a80008083001c3a0834d06ae5474020818f00020e3408840398066001c3a0942f11ee485c42a80010082134c1a581151e2e0e4401c40419dfa4e5c22884171e2d00ce07f8007069a00cc0a1849e8067001c1a68741006650840204033869a00cc020c0b3003d00ce154827700160bb41a7834b01760d3402289010dc2001c3a0827700821c8c2648705254a00cc212404192f6102448b8203148a00ce0cb819d0139007e1f88172800f001c00f808f299e03fc2ab834b017e00cc07f85570081023e15f82b31db9010617480398002113c0924033803e06fc05589210696102437c87490e8e02fc17483a7270623043ce401f811e010400f80070156036c01c8327031e0d6420788cf019200ca01cc0db0156023c020801f000e016c035804904ea00e40758a148073016ca10834f069a0ba41a586ed00020494a42844f1d4e3d246fd8f4b1e9a39c401c823912da43e487440eb80b638241748413081e016c0008125089e3d3c1db802b07ba041206dc08f0082007c00380ab01b60a1c02d40db809e0c9c8d8861f05ae3d847b28f2f02a63c22047c041000e0db42b3834f067602ec3dc804f060603e2020c0070082036c18b8393057e3d82020c0ab000e007c0208e09011e05540758f2e82ab0afc77580eb876e00aa06dc0ab000e007c0208e09011e01241ee828f044603ac15f8eeb1dea054c77383271be208e438e8eef0ea64fa406d804a82a7115c30740eb9ec23cbc07583271e12115c0a9895281d73d8438b80491c0200e411c871d10ee3d4c2f693e9009608cc06dc83b039e48b200fc00701560f4402380411c12023c44b801e811f3be415f8f64803f02ac1e88007003e016c047840905d20bea047c7d507a22b7c0208049011e3d847008f530ac24adc06d8eab0c120b8a06dc18327cd023e15f8df11dde3bd444785ed0bea0ce4111401f81560f44003804f05321bb400f808f0083010416b81c2811f1bc437681ea80833bcc15e8d5e803f001c055801f1242088c1e6802a803f080c884400781563c7400388ad1dd20ae47688e091e461c4400f83d1112e49f43788f1f00823bf40438763089a0644170404195be3c6479182e9064e22541d28df51d4217bc0bb856104720f34020401f801602ac00388ad1e3a3ba415c8ed11c123c8c78f801f011e3c4c3e2826f05d200042278f1706a63c843dc883d095e3c643a981ce811f159c77e939702bd021e1e8800105f611442038f16800f02ac0478007008f10241e88442800f02ac78980070002021c227840f1e2d001e0238ea11e260ed40478f1d0156113406d800712060ba41ac8efd1e421da478f802b04620f7c7914007800e1314a6192b10a6e076422440db889a3a8478983b507de103c4ad890311d2530c42589091e323c8c3a98ba8811f011c13b8f1d015606fc035808f0812103c789818f017e113c000890305e613c402286b701d600b2047cea11da20f2401f806b187a30fca108b9d0df23c8404780db074e06141738145841e112206dced1089a036c00582e881b7159c77e94f1220e3272047cea11da20f2401f8f1302fa021c226824b06960d5c2b38efd011e39aa043cf1300020514227834b1e2d011e0558087037e080c22480ab010e06fc035804704ee10242078f13017e113c00086b726e1021e4ab80db0812103c7898f171206021a06dd4850dda0f7456f80072842111495882070a6d02ae0ae80ab1e3a3c5416c8d5501b605520aec15d258a3cfc15f8eec82bb3c741988f1481b702ac8c7804900d6027c05181d901b63c540ae818f0a3e4bc20afcf1f21e2254a0aec04900d6027c0518efd1e3a05741ab83591cd63c841fd91211e36235c0e788731e321c4c8428f1e81b7463c0ae80ab1e3a0d2c024806b1e2e036c0eb81d1069a1e2a06dc21505d2000444a80da82bb012403581b1098a0cec2b3886f069602ec58a802c82ab02ac78e8f1505b235541618ee902aa0cec2b3834f02ba1ee20aac0ab1e3a3c5416c8d5505863ba4035918f009205543dc8753061d05565ce8359069e063c78b805b035e3bf2055d18f02f6057c16a82bf09de3bb4055815506b60d3c73782e51e0105563dc8f4302aa05741818e6f1bf2501c02e8f3a8157463c0af82d509de012415f8eed00d63114623817b0e1e0c5c04f80a303b2069437686f90e8e0b9c7a181d703a21d7c96188a90156066478041a582be0b5415f8eed02f60c5c8c781a5064e0d346fc812f1cdd06960bd815f05aa463c27782bf1dda01ac024809f0146076415881d7042a1c3c18b8f01210a2574882805f15ce22540b28e6e82bf05ec18b918f03623cfc16982bb1abe3bcc035804902be0ac40d2809f0146075c0ec821523da3d941e1802b10aa0f5c0d180011e5e00b422b82eb1e1106960248317034a0d641a78f49031e016c78481af88a2106c20c80e310a600020d2c7b9034a3d8a0afc0490e8e1ee47b1815f034b05540ae83031cee3804a03805d1ea5057e3a38f630ebe1ee437c86ed00d6314c62a809f0146073c0af8f5305ce1c640eb81d1258622a40558f090333))) (q (ReplayFast.packedGroup 6 0x21548ee8a5c80f701544d480748047008c02a8a77059e29d404480010bf2153c53c406b83aa0cfa034c2370001008e0118b6d00d21aa48b1827e80d3008c5b6800122c601a201cc07b03ee00e40404053801603b40294067818a17e45b24023801e008c00080890c0a017c57f4023801e008c56b89fb00ea3292011c96f128243348b1802300ce003c0354023a2c6003c011406b88fa2b2a011d297004602240354067a53e11f4593405583c6019c0078054810f00045728adb00eb216c17a406b88fa0002033c06715b224a4040806715b208dc00084f9103203740f1843f0fe201ac8a28ca114e60ee4224834680d71f543f58d4316d901a623e8b3480cf078c11f805584ca0052021c00d000d01060ff8262807f16c45b4403d8276033a01dc79901a500de555859f155900ce35286d8802b0034009c081000f001c01980150ace00e403d8037007a00fc00982bd1dce3bc409f803b01d22fac8d88ef507a23be40a98eea802700fc0038039006e00f403d8015002601045f58043000100fe0038039006e00f400a8567007e0104000888b00870f7c88c4041802a3bf401e8039006e11340439396807f00e401982bd1dea00cc0038039006e00f41238e9d002a3b9c2b3888b00b60ea41ef83d11f9a3be47758eef0e2e17d422b87c50fbe446c648403d807200cc01e82bd05a63bb201ec03900663ba41608f14807300542b38033000e00fc01e8d53007235546a8804305762fac6ac8d6107be0f446b281531aad00f600a8033000e01043d0805b007a289c1b1404983621abc70287910f920f4a01ec007002a159c44580ff0bce016c0d887a100660e0c1b08363288a052c01e9113014607440d1934d0a76065c0ce82150c76279c1954041806629240039217002a159c7888f67008238241e88f6b02a63cda01fc015000e1e8c3d6805b0626359a00ac033000e005401c84d3007e010c3d68d66808734a46aa803b027a357201fc015000e00cc01c84d3007e3ba46f8813900761eb477d403f857a005400380330072134c9708013802600ea01ccab9006f00dc15b82bd1da100de01994c51dd100560198007002a002c01c80370c46065c01f8eed041e02345248033000e1eb43d08ef1066a3bd477b8a2701da399c2cc93f10b063bbc2ac8b5e807f001c01b81970c4600540058069041e023401f82b300921eb43d083351dbe289c076806b0b322e8201fc0330086292201bc015001600fc02a8069006e010e0038ed100ce1eb43d083351e3e3c843af80430aa64fc45494043800e0a0c0d080431d423c6410193f102de0234076406787520f2422582031d4100de0038055002a00fc3d6800b05663b6c3d083350bce3b7c770875f10c2019c9f88ed90e3215648a1895d126e3f9c2c085831cca00dc0a54067817603b409b8e6500ce028c0ce81f30df604a2035cee11db64fc47618ed91cca165c2ac858316bd01a601c91bd1da9015600a804980662922023c0bb157d00fe00a8033149200cc003803f0f5a3bc201fc007002a00e40198eed1d9a30dc61a827900160cd42f38ef501761e8477b875f007e112c22483a90dc24d5c4e38ae31ddd00fe61b8c35040607ec74e9357079200fc4e382830ab23bba01cc03300723ba41638ecc80730aec15a8ed0802b00cc00a8047007230d461e82bb1889011e00a800709a6485c0248033032e01043d6849f00ce22fc52281a30cae196c29d94010af2011c21b8ea51bf2083411c8aaa808f15e459e8b430b560e12020c03318f900e60039217070601243938039008e01540eb804080ab001c2698049242e005439383830072011c01a88bf093e1eb463f4047800e291403480408073005400392170706134c47b80490e4e09e4019816f02da127c03388bf006a027c01c817f26ae0154023955480ab3c547a08f3b1bf20ffc48488de8073001c90b80150092134c0b6849f117e00d40b788f704f201540ed803880ab001c90b803502da05bc1c188f70e4e00cc9ab8039008f0c6408a4039aaaa3c547a08f3b1d4a37e479e87190472486201ac1a303a2085200ac007242e01242698727048e00e401a8145008e06740b6849f00ce22fc06089e708920054183868d29fa04a2023c049008e07ec0348a44808f485c1c1872700834d5c9524035987a00d45dd40398092001c8d880390f5a116201cc007242e0f4412380492362134c24f88bf03b60412019c0070e8200cc3938041285e012403592170072011c2078441031e4a9404f84d3069a0c3c0b84039800e00cc0209217285e499400380330082023c01c8741285e01d420b817906b23c341ab8e6900aa107420f921707520fbc47b80490e4e09dc308875d013a221c78381370b060dd407188dd11b21e14452893702ee0e1c3c3409d800e1d0401982770082485c47b8b9480eb01d40c7408fa42e23dc3a08049285e09dc269834b05d617dc08a4075a42e23dc3a0942f04ee0e441c784170215010604e8033000e023c0b584d30082000401c8047019201d46a9409d800e00cc047816b09a600e404e81791e020b4c6a9409d800e00cc047816b17d6134c027804100021c9c3a08277072a147c308809d06b20a7c408409d800e1d04019808f02d60104000804f0a3e134c13b872727562042047c0410002001c3a0834d06ae54742b38d831115010601c80330082) (q (ReplayFast.packedGroup 6 0x2c07780e701da010435584a100ee0e241a2899d293a00ac0c0803f04fe000405787cd2196520c87383a1005e0074204808e815f1934062407d801603bc02080bb00ee1c8c35789730f4202bc264838900fa08cc4ce80f4815f002c1768e0480fb000403b87230d5e25cc3d084a10082002c32680ef01ce03b4355949d005602ec2648389094e08cc4ce80b1007f169c01f40418faa1284015800b00ee03443a7819f0c361abc4b980cb0f5e13241c4812d111600a43e4832701da0304040843b0c1a25f44bb86ab017612840ec8077033e1abc4b987af0052002c077824901a6039c076949d04fe01040db8781016501060ec80ef01ce03b44ce81f1028e1e6c98080130082099c05784a300f9034e4e3819d0cfe15d2068c00f0d56527405d800b00ee00343dc80d101de524c3ca827f01020d3c1a9895f0732061c22584430926082422e8a7e81a3003401440cb81761aac9c381cb24cd00a605d80288067002c01940c984c6005205dc00f010202ec3ea8a950876128431283030b6e1d4c306890b130e121c5b440c1801e2a540da80c0818b01dc05840c184c64d9a05fc1d90cae08ca05dc625001e020454a91cb001e0c0c2db8ab3155a1fc48ec90c108e102c60078ab1155e2acc34a845519ee1fc49cc8a7f031612349058234815f003c00091e5249a2aca054c2630025023e051806c802f013c55f400f802e003c015847d00f354ec00040178016005a02cc09b00f1005e00b800f00871a94430805880670c941948490802f023c0408033002e02a40d68175008502a601984e5001d00ce0478017001e00cc56b80c309422b5456980d102821902019c033011e003c040808501524bd4061886105462d9a054c0810ea6003c94d800f1f4a2d9432687d50fe24d64403800112fa215492f8b3c813b0c1419a408f8016023a04cc0e9023d023e182800f004b06c417e929b10c200943dd825329dd00ce250800e802f005c007825f006501e604a802c802f003c47280170206003a00bc00f10c2003c250800d002e01e401240898dda1bc45ca402581ca4cb40f34017804a005c55f810e80f3003c94d874f001e128483f80a900f21f5439183771d0e1a9402c80812aaa423406f908a810f0ba400040798946077c007806790c200343528459265a0a440d886ad0ffe302c15580ae8067218417e803280ab17ac3428689118e00b2029c1d325ca07640298dc1042606a455f85b902d5014e0e992e503b2026c04a8abf0f1e11ac01685c113ce00d2007c00f004700340d88074801f002c02a8023011e027400790791286429c033934d10460ba442a800d049a09440a781b1136a020400382672836014c0a680e3011200b40ea8079228a027c07a8395158a0d8c3b98cf10c2101e62f687d50fc60f8c9f294c903b2085a033c09d000201e4033800f0356008c83c894112ee023c00580550d3a00340d880b1088202ec3ea914504da4ef405f808715b6123440c87f10846211456a877f013102fe04780b100aa008c04e800f000201e403380bb0faa45149de92650882075c00681b120f2250c402800b017e12346058b950216032c88183ec817f023c058805500460274007800100f2019c05d87d5228a4ef493281d7001a06c40d590791286429c4a090cd0c7e0e0c005869d048a03f405f818b1a3a16fc9948d1901960bdc2b081d9061e016c5ca90551a2a4d5c0e040bf888209b4932800d0362002c1f683e901020a3c0038ac504ce029c20b836305d60bb4016861109fa024412140bba0f2250c85388cd2992062c0ec88690336099c18340b1801a06c40008023013a41e44a090cd001e1a741dc8ae50162021a03cc09d001e008c0068079013e020405d800680f300343ea88b1097601e4059c267002501e6181807881634a7c5a2409f8cf24a3204ec09f16e202740008a01011e0154059897d017e123492689950162020205fc055011e28045b8809d0002027c05988a312fa0034932844103ae089400580230d3a302c5ca8081019602c411e89950316512c56c909f02160c7435683ec81670034932844103ae20643f8800b12ee211c926884515b212343bf909f1816029c08585b9063a06a435682808163008c2ef809d000208945b888190d3a1acc43e853d214e003404f8a01011e015400380b316c61ac45b48799017e02c420240bf88823464a64818b0faa0fa48a2826d071e04ac01d8267060102ce01185df0d3a2dc4359887d0a7a00343f886431402015414280b30ea6201c3ea9145277a198405dc2670606025a059c00d050a1aac9328a010016015401180b1012e15d413381a70946427c56285b91201027e5b8809d0002206411280230c862804047800b0d3a2d0c1dc86cf132a265c40288f3127600340408c5f2576130c3ea874f013e0a3c05887b903021e4c5b483c50d622d8a058c62503c22d8c3588b68813f089407f833505ba032c231941f04790276011864316e2023c005823710aa2b645a18495043e497c9818d450d9218744be88a30eca205422680230c860ea434e82510196020411e8c5f086e063407d408f8046023c59a916508fa2d0c02fc05f0001023e01190791286429c8ee802a8113008c31f869d018a2d9498a8b3c80f70204182800680ab008c34e805514ee0b3c31f90791286429c005807b14f21154683800114be) (ReplayFast.packedGroup 6 0x1ae00580ed060a01962bc80350669007e00680130f7202040098097006a0c7405e801f27e208ec39085e5038e06dc059806504ee184403580bf0c66158c17580fe817f09dc2f282a12a4a0e0c5c9844b088610240f487d280d71c143e787c9122e089c2fe8449238a110a032c1b7038e00d418e9365036203fc30886af05d6019431d87c927d220ea032d3650c721b84032806b0a8d0196aaa80038892019400140b3817a004c04b801f0e4206ca00fc0bd016602040098097006a007c95282330e821cf44f585e5066a00a40768383007e021408c8f75000a02fc0fd811a803f00d407f81b1017a02cc0408013012e0c740e3816f036e033c0d98611066a03b42b685730d5e046412480e10d7a2e241a6801e81c318ec34887c92289033e2f481b30c2102f601a8192816712840598013012e00d40d981930e4102ce009809703621d2a050c5b9014202cc089401f84ce007a04ec11d05d60d9204bc7250f7101461a18540802700d40098051012b05840b483348027004c028c00d006a2764023401380a2058c0094051806a0272023c33501fe0144023407f869e01b203dc0a90629012e06885a501a500d656f80350095015e06285a301a500d6250800980120f8401a807a809347b41ec920a807b0ca40544035819200263968275007a01240e78095001207f4a4281a3006a1e6c05e400984ea00f4024809502de0c1c0e784a100fe0ca43cd872d00ae02fc1c1800903a2046c3dc87430e5a015c05f8383001209d43df86af109a44dc11591c7283621a45cc407f807a01240e786ab04ea48b42bd92370a96016497f83d9238d00f6250803c80931cb402b8128807b1aac3968057017e0e0c0048275007a012411981150222171c3cd802d03da15f2024c03d012e015c39680bf0706002413a862500921ea43d0802f019e016c31b814701da44dc08f802704cd0126312803d012e015c355872d017e012419483230f5e15ec702854b02550126312803d00ae1aac1c1872d001209d403f81b301c248dc193824900920a82070c383001209d43488549014b1ab48e3403d812e015c39680bf04ea029409682330c4a48b4194803d00fe06cc357403d80ae18949168329064e1cb405f82750f421dac01e882f07a61e4204bc0570e5a02fc13a8097014a04b41198625245a0ca407087830f7d04b60d681150422085c0e9826681c3015c39687bb0252189204bc0570d561cb405f8383001209d400680e10f7600bc02d80ed049244dc08f8267049e025c1e89426805f0c9c01740e180ae1cb405f8383001209d42b7862500b608cc0f6811502220382095c275019e00f431a81470c2200b42e38125a362318201ac72d00ae02fc01a81248253458c11941258e5a015c05f8275005a075408f8059046604548d0411f8426521410c411984c6001a08ad1b1290a375a088c0570e5a02fc0ea91c5035a0f7c10b40a581da0c0c916404f83b20bfc1324003801a029400181111b65000e02780ff000628241a68119009f36dc6cc8317000604f4697804f064e363c05287271b320c5c08a8db905320ea408f8dbb0a3e36a447d845721e1047e38b908501b7539c06d40a5800602946d98a09010244ac58b40c7818e126a052c0a51b6a020406ccd991b6e0c5c6de87a71b721d4c4b6896112c643ac5d380db07522b7c6d884af07fe34bc19394931b1e36ec13884c08007002c08f8db701b2000c697411f823e36dc06c8d2f0aa615742158db30e5a015c092411f801a0cd406cc00b01b2363c176800b01b2363c6db8325064e029408a8db90ebe35bc38d877512c62e9c08c8741023e036a08cd4d70101036600580d9001a04546da80a5023204a4076845900961e9c6d88a29002104a616e857c82330364006811505ba03fc3ca83d9010236a458b845700020d6423740d9801a0b7402d82dd1b6e046406c814d1ab104666dc81191b661da446b887311fa35640a68d410b061e1c36e87748233003408c82dd00b50496390830e823f35bc1e583b3099236ea08cc1611ab104563d08dbc82231eb46de40d99a82363c8908db8818f0364063402181a20084057405d8ebe040a01bc5b520b2416c8288e4d00ba3a4a007c00f006d022e007808a8217003c3294071801e01c2082c00f0aa9040e00782948007003c00140fb801e0eea07cc00f070103d600789c8815b003c0564031801e00c2075c00f21d9037e00791e481bb003c38e40db801e122a069c00f155903460078ab08197003c54c40c5801e2aaa060c00f155d02ee0078a4e8163003c55940af801e29fa04bc189051211442278fec811f0c6c000406f8e760182017c35500dd00a605d808f2252140c01787af005100be05d808f005e1be4376800d0232016a047c0bb005e00cc04781b3012d023e05d802f0066002c07780ed0dda12843558077011e2fbc30d85f10192077412486570f261ee43a0935717d602042219434811f002c077802f0dda02ec8e380cd04662b7c04740978f261ee2047d1c70d021a1caa28033005e1be4376802b017612441b98b090f721cfc39e844b03ea4662017c4a101761aac0058077005e471c04f9145102248b4066809709b61cb439280e7006612443dc807d837601061338014805f02ec03b8041005e15e4894854907120d1402b821a805f02ec019807d0f721e3405d803300fa)))) (q (q (ReplayFast.packedGroup 6 0x3c009800d001202e40058021003e004404c81950f7205845ca805b05d6020403a8753004a0074013825b01a2022c0574025805a33c42fd85cc801f00240ab814d01e5002600681b10026002c010800d010200243d08ac5029e0a3c1a7822080130084005801f0006003401240038012067c009830f084e06cc3a780210706003400581b1013200a403780e300062b14308810905da1abc13e8a4306c60d943b9848d0d1a003c01d91cd05520d04132403b853a020407d92e90c7a076402785e31d0e203c4be8985131225dc465924d05b62d1406b8a78801f105c1d894168007004c0058009061e00340d9819f084e00a403780e3004202640d8874f00060dfc1c887d10f9a0e5c07d802d028e07c401e863d009e0a7449480f510763a1c349880f12fa261c8c68dc907fa1b145a140038dfe004c0058009061e00340d9819f084e00a403780e3004202640d8803b001e03fc00181a30d5a245a001c01d0102099408286fd0c26128c15380028077002c071802d028e07c404b803d02b60aa4a8886ad0391003e00680130016008404c800f0092207c1c5400f84ca013c00740298042003404c81b1002604340898117029a00b4132804f172a0cd41cb800f8b8e4bfc34781248013004c005802901c603a40a6874f004200340d88009003a003c013825b034600ec1c7858c807705340b080130046037ca148d0301a9009e003864d04ca1bf40138613239a123425482731d0e203c4be898712ee37249268b651bb22dc2007c01d001a06c4010800f04ca009c8e69448801f1d0400e81a3254a1d041478723235a0ac2004c00d0362004c005802901c603a40a68021005a00fc00782a9254a1bc41478723017a002408e400f802600a40a6800b01d2038c00681b1007e058401d8021001e0994952800b0de20a3c39181010239003e003800b01024a94378828f0e4600240078f74801307fc2208008807b17ec01e403f801a1e4c39f87410e7a00fc1b140298026002c010800d021e022402d92a50e7e1d0439e802905d6026401fc0a1005a00f62c5858725261e0413240298e7a1d0439f80210026003419a8081070617ac01487ad007a012422c403d8bd61cf43a0873f04ca07e401e8dcf1f8e412201ec007018900a6003805b00f601840fc8351291603ec10680c48043002c01e803f0052023c08887d1004100fe003803d0056299401f825f022e008c068864909f2031407c8697239a4f243e09144807f00f401180bb0162516c057403d800e01dc12d8261007a01d406280b1015e332c068403d84c2096c0058001016202bc068933d00be032a01cc0c501620c440684033816202bc06882f1019500a603c82648043045c04780190229004e011800d02b2043c0a88167066a016c2f380290f260d4c1a780330f7e004c0058087006a0bac37080390afe108421486350ff208a45ca80a904d200745228261004100e6006810f0412112c1e88b950ff20792009c159001a03ec009803910e9004e07d800d02b2054401180290f2600cc02d834f06a6059c043803901be004a01cc209089100ce003805b069e0d4c2f38335021e4fc439388f709a24a9404382eb060e024c0169081063203bc2249555201a410c81f80eb1c7900a60038159001a016c19a802302a2059c3dc874f27e223dc043802901be50bc1b3942904be096c1398449041a2d9448d8b62805300340b387bb02b20cd44f787b900b623dc17685e7001a05640878705020e0e0c0a8886124ca184439f874106ce128c132809100aa00e2009cfc91d1a403482081311a110026a0b83ea800f001c00480330af2002c0598333067a007a004c4a10016001c03280e7005226342cd806b00121ee43c687930d5a0294357914500fa053a004c00b000e01942508b0700522634355859b00d6004c0048327133a00f42ba80cd2126458c933809f014a042c28f8a070366012c06880c10162013424686951951004e250800b000e00a44c683830d5601ac08480cf0f261cf43a081b313d6007c0408085007e15d408c80051eea1a1400940cf8b3600a400380a50b261aba009c20f019d001e00980810066001a08ec44d0b2900061778000823711341fa40f9889a03e208ac8ed000104464d6800081ef454c00040f5889a03d2077c44d0f39037e22680de81db11343a240e599620002070d3f50001036e2d98000817f43f400040bd889a4f82055c923000102a62269488814735fc000404d88ee000200cc49d0001001e005806b0aa6001c01483a9009a18943d6808500323782026c0290752002c03585530c4a02143a98ddb0033036c36f40078942002c0098029036203bc035811922c6001c11b8001009a042c2db86250032028c3a9812301521eb43d3836706c6123425183271d0e0e64216880f12fa26144bb90bf249a47645b540a98016004c07780e70dfa00a463180e512e64cb44f881e7041611e2026c02909520b42003d41b000d004e005801302424adc014804d001a1eb419a83df0156020204dc09b01510136250806b04c6099c05f87ad001a043c0058335002646bc922862500d6471c0149163050a02f486583df009203dc04086610ea601347219011025e3a42067d0bb014502fe0058013024102f601483e3256d02b681790251c7602b46d3406b860601aa059c0350af1025e0ec830703e1) (q (ReplayFast.packedGroup 5 0x11c4015400f800e03140688697000a008c05880af08aa017c0194005800e000403880c300ad000e0008003000a034c061841100360102002c003000200140218040800b001c0628003000200144cd8dc9008645a40684005802e008c058800504ba052405f867d0d9e4a0c06540058046003c4a080110efe0012008c0070162031487a881900d1003e00380d108d20312002c007018a034400b800d0016008c058800501961b3c0708019015603f45b98010800b001c4a1800d00160314068801703a6000c0ec84a3013a00140708045010e028c07e829b054a0042002c0071142031406886970a7e005c001800d004602c4359859b0002206400280fd29a6182c30b858508a64e62002c4a3239a420410e8059126200145ff813319a5000e00380010016031400a80d100822fe44a088a112ee0074069853f0b12003c001401d804602c43cc80db024e1b3c9d284a30195000e00380c5002a03445fc894112ee0004020800d002e008c058859b0006007407e80c101c21b3c06580ed239a19f4a704015800e0004006800b002e031406180d3002a0074060846d17da07f45878080803b0a5c80e4017800202ec00b8083000a023400040178002010c0644015800e00340008035008d004e00380ff002e016a007c77f003d002611f8032800702dc79a4001802a002c00180130016000c00080cb001202c4007933d015d004e0228020802331b4560400f800601a2004c0d100f2000e0058011000600340108009063a1be438380628007000c00782750e4e002437c874a80070074007800d0026000c01a8134803b003c0088741004209dc00486ff00c5004600787a1003e2184001400f8026003c00680110f720034028806c80230254007c00d006a004c00880090de2009c0b0815700521e9c0108081003a2a5c00785c300e61d7c081901f1b3a0b147e0401d804e004c0ab81610012007401487a700420204006805b006a00441a5802d07220f4406f80370b6a0b5416b80d8805b009c009815702c2002400e80290f4e003402d834b0042020401a801124ca037c2da802d005e34c46e2805d1b7d00be008800d0b6a0b5c726905b00ba4142016c02d05ae40f42279058805b36bc2278dc2801f003454b8ab7162e0f7ca4283d1006a003c016803105ae22041ed8fd31d760a4c7ec402d9afa36046c480dd1a91003e01a8d09057a003a014c00d00b600d4008862d0f6e0c2c1a780ad0b9634249318080804f00343df8861006a004c00e800d0f7200bc0638451004b001c01c401d90b610c2007cddd1b5a372c06e8d4c8013003400980210016002405c800f158a053c147807e801f) (ReplayFast.packedGroup 3 0x2064012801305da046c0608453084500660038005000602d4007825d01761b2c36680c5003200ac5d983090181006625181df00cd003e00792830d1e53bc003859b001e11740ef800d002a0014001800101a209ac04d80190ece014c0ec8213018200ac0c58cf680330324000400f801e001c062801501a6000405780050006005e05a92ed123e244407840158002030c00a8263002e329c0074017800e030c000801504c6001400181e1018a03445fc894112ee008c05880cb00661b3c07b4015800e008c05887f10f32001400181e1018a030c0688bf9128a24ec34b86470b36003c07281272732037c24680a70102))) (q (ReplayFast.packedGroup 2 0x34434b84350046002c002800900d202ba005c007002a034c0028003018a0004007800b015e005c133400b8016001c0118005002a034c00c8001018a03448b4894100221dfc251800d013a006c04380128037001c251800d0046001400a80d30032003c00080c501a245a44a080110efe027405882630b36) (q (ReplayFast.packedGroup 1 0x34057899912cd00360348009001a239405d400d804602c400580cb0d9e265c89780050006002405a907d0001002600380c5004602c400580cb000a) (ReplayFast.packedGroup 0 0x70002008c06280b1000a000c00a80d30016032c0048403016a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38376 : (runProg 6 (evenMask 217) (s38376,get4 s38376 0) p38376).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5894 := (m.poolC false [17] [40, 46] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [40, 46] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [40] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 33] [40] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6345 := (m.poolC false [17, 63] [40] 0 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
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
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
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
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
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
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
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
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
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
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h30 h32 h60 h64 h78 h84 h87 h96 h118 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s38376 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3047 u124 124),(R Z7622 u64 64),(R u1 Z3 1)⟩,⟨Z604,(R (R Z4570 u32 32) u96 96),Z604,Z604⟩,⟨Z1383,Z6148,Z1383,Z1383⟩,⟨Z2202,(R Z6927 u16 16),Z2202,Z2202⟩⟩,⟨⟨Z158,Z3375,Z158,Z158⟩,⟨Z898,(R (R Z5076 u78 78) u84 84),Z898,Z898⟩,⟨(R u30 Z1536 30),(R Z6348 u64 64),(R u30 Z1536 30),(R u30 Z1536 30)⟩,⟨(R u109 Z2320 109),(R Z7078 u118 118),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z305,Z3632,Z305,Z305⟩,⟨Z1099,(R (R Z5433 u32 32) u96 96),Z1099,Z1099⟩,⟨Z1837,Z6604,Z1837,Z1837⟩,⟨(R u113 Z2516 113),(R Z7322 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3860,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1255,Z5956,Z1255,Z1255⟩,⟨Z1996,Z6799,Z1996,Z1996⟩,⟨Z2801,Z7417,Z2801,Z2801⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u126 (R u109 Z3139 109) 126),(R Z7669 u118 118),(R u65 Z27 65)⟩,⟨(R u45 Z625 45),(R Z4792 u84 84),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1407,Z6196,Z1407,Z1407⟩,⟨(R u107 Z2227 107),Z6959,(R u107 Z2227 107),(R u107 Z2227 107)⟩⟩,⟨⟨Z189,Z3439,Z189,Z189⟩,⟨(R Z958 u23 23),(R (R (R Z5138 u32 32) u78 78) u96 96),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1614,Z6402,Z1614,Z1614⟩,⟨(R u109 Z2356 109),(R Z7176 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u87 Z342 87),Z3684,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u30 Z1115 30),Z5483,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z1876,(R Z6694 u118 118),Z1876,Z1876⟩,⟨(R u49 Z2532 49),(R Z7340 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z485,(R (R Z4010 u32 32) u96 96),Z485,Z485⟩,⟨Z1302,Z6000,Z1302,Z1302⟩,⟨Z2051,Z6824,Z2051,Z2051⟩,⟨(R u120 Z2871 120),Z7448,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3226,Z7743,(R u1 Z44 1)⟩,⟨(R Z746 u16 16),Z4868,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1442,(R Z6250 u16 16),Z1442,Z1442⟩,⟨(R u43 Z2244 43),Z6995,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨(R u65 Z232 65),Z3498,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z997,(R Z5197 u84 84),Z997,Z997⟩,⟨Z1744,(R Z6446 u64 64),Z1744,Z1744⟩,⟨(R Z2456 u64 64),Z7238,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R Z374 u16 16),Z3758,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u87 Z1180 87),(R (R Z5666 u32 32) u96 96),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u45 Z1898 45),Z6738,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2605 113),(R (R Z7358 u16 16) u118 118),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u43 Z519 43),(R (R (R Z4274 u32 32) u84 84) u96 96),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u30 Z1319 30),Z6046,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R u120 Z2083 120),Z6857,(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨Z2893,Z7505,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u126 (R u120 Z3304 120) 126),(R (R Z7829 u64 64) u118 118),(R u1 Z99 1)⟩,⟨Z821,Z4993,Z821,Z821⟩,⟨Z1477,Z6294,Z1477,Z1477⟩,⟨(R u45 Z2299 45),(R Z7032 u118 118),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z273,Z3553,Z273,Z273⟩,⟨(R Z1064 u23 23),(R (R (R Z5342 u32 32) u84 84) u96 96),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1780,Z6494,Z1780,Z1780⟩,⟨(R u49 Z2492 49),(R Z7304 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z394,Z3813,Z394,Z394⟩,⟨(R u87 Z1196 87),(R (R Z5762 u32 32) u96 96),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z1962,(R (R Z6775 u16 16) u118 118),Z1962,Z1962⟩,⟨(R u49 Z2687 49),(R (R Z7388 u16 16) u118 118),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4515 u32 32) u96 96),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1349,Z6090,Z1349,Z1349⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z6880 u64 64) u118 118),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u126 Z2978 126),Z7571,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R u60 Z3074 60) u64 64),(R (R Z7629 u64 64) u118 118),(R u1 Z8 1)⟩,⟨Z608,(R (R Z4588 u32 32) u96 96),Z608,Z608⟩,⟨Z1388,(R Z6156 u118 118),Z1388,Z1388⟩,⟨Z2206,Z6933,Z2206,Z2206⟩⟩,⟨⟨Z162,Z3392,Z162,Z162⟩,⟨Z907,(R (R (R Z5092 u32 32) u78 78) u96 96),Z907,Z907⟩,⟨(R (R u30 Z1544 30) u62 62),Z6362,(R (R u30 Z1544 30) u62 62),(R (R u30 Z1544 30) u62 62)⟩,⟨(R u109 Z2324 109),Z7108,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z323 u23 23),Z3639,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u30 Z1103 30),Z5456,(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z1853,Z6624,Z1853,Z1853⟩,⟨(R u113 Z2520 113),(R Z7327 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z455,Z3864,Z455,Z455⟩,⟨Z1279,Z5972,Z1279,Z1279⟩,⟨Z2017,Z6804,Z2017,Z2017⟩,⟨(R u120 Z2815 120),(R Z7422 u64 64),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u109 Z3147 109),(R Z7677 u64 64),(R u65 Z31 65)⟩,⟨(R u45 Z638 45),(R (R Z4803 u32 32) u96 96),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1411,Z6214,Z1411,Z1411⟩,⟨(R u107 Z2232 107),Z6966,(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨(R Z193 u84 84),Z3460,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u87 Z979 87),(R (R (R Z5148 u32 32) u78 78) u96 96),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u87 Z1618 87),Z6412,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z7182 u16 16),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z348,Z3708,Z348,Z348⟩,⟨Z1133,(R (R Z5598 u32 32) u96 96),Z1133,Z1133⟩,⟨Z1880,(R Z6715 u16 16),Z1880,Z1880⟩,⟨(R u113 Z2556 113),(R Z7345 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z499,(R (R Z4082 u32 32) u96 96),Z499,Z499⟩,⟨Z1307,Z6007,Z1307,Z1307⟩,⟨Z2058,Z6829,Z2058,Z2058⟩,⟨(R u120 Z2875 120),Z7463,(R u120 Z2875 120),(R u120 Z2875 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3235 u64 64),(R Z7753 u64 64),(R u65 Z64 65)⟩,⟨Z750,(R Z4908 u78 78),Z750,Z750⟩,⟨(R (R (R Z1464 u84 84) u96 96) u124 124),(R Z6262 u16 16),(R (R (R Z1464 u84 84) u96 96) u124 124),(R (R (R Z1464 u84 84) u96 96) u124 124)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z7000 u64 64),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩⟩,⟨⟨Z244,Z3506,Z244,Z244⟩,⟨Z1001,Z5214,Z1001,Z1001⟩,⟨Z1755,Z6454,Z1755,Z1755⟩,⟨(R (R Z2460 u16 16) u64 64),Z7255,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R Z379 u16 16),Z3762,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u87 Z1184 87),(R (R Z5709 u32 32) u96 96),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u109 Z1924 109),Z6750,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2616 113),(R Z7372 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u43 Z528 43),(R (R Z4329 u32 32) u96 96),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R u30 Z1324 30),Z6054,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u120 Z2087 120),Z6863,(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u113 Z2921 113),Z7523,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3322,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z828 u96 96),Z5003,(R Z828 u96 96),(R Z828 u96 96)⟩,⟨Z1507,Z6302,Z1507,Z1507⟩,⟨(R u45 Z2307 45),(R Z7055 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z285,Z3560,Z285,Z285⟩,⟨(R u87 Z1070 87),(R (R (R Z5353 u32 32) u84 84) u96 96),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u43 Z1789 43),Z6516,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2502 49),(R Z7308 u16 16),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z399,Z3818,Z399,Z399⟩,⟨(R u87 Z1200 87),(R (R Z5769 u32 32) u96 96),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z1970,Z6779,Z1970,Z1970⟩,⟨(R u49 Z2694 49),(R (R Z7396 u16 16) u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z586 u16 16),Z4532,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1356 u94 94),(R Z6108 u16 16),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6895,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u126 Z2990 126),Z7576,(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R u60 Z3078 60) u64 64),Z7647,(R u65 Z19 65)⟩,⟨Z612,(R Z4753 u78 78),Z612,Z612⟩,⟨Z1393,Z6174,Z1393,Z1393⟩,⟨(R u43 Z2216 43),Z6940,(R u43 Z2216 43),(R u43 Z2216 43)⟩⟩,⟨⟨Z172,Z3415,Z172,Z172⟩,⟨Z929,(R Z5097 u78 78),Z929,Z929⟩,⟨Z1585,Z6376,Z1585,Z1585⟩,⟨(R u109 Z2328 109),Z7132,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z331,Z3654,Z331,Z331⟩,⟨Z1107,(R (R Z5467 u32 32) u96 96),Z1107,Z1107⟩,⟨Z1861,(R Z6640 u118 118),Z1861,Z1861⟩,⟨(R u49 Z2524 49),(R (R Z7331 u16 16) u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z472,Z3880,Z472,Z472⟩,⟨Z1284,Z5982,Z1284,Z1284⟩,⟨Z2032,Z6811,Z2032,Z2032⟩,⟨(R u120 Z2819 120),Z7428,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u126 Z3196 126),(R Z7683 u118 118),(R u1 Z36 1)⟩,⟨(R u109 Z663 109),(R (R Z4839 u32 32) u96 96),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1416,(R Z6234 u16 16),Z1416,Z1416⟩,⟨(R u107 Z2236 107),Z6975,(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨(R u1 Z206 1),Z3465,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z986 u84 84),(R (R (R Z5152 u32 32) u78 78) u96 96),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6426,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7187 u16 16) u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z357,Z3719,Z357,Z357⟩,⟨(R (R Z1145 u94 94) u118 118),(R (R Z5610 u32 32) u96 96),(R (R Z1145 u94 94) u118 118),(R (R Z1145 u94 94) u118 118)⟩,⟨Z1884,Z6723,Z1884,Z1884⟩,⟨Z2575,(R (R Z7349 u16 16) u118 118),Z2575,Z2575⟩⟩,⟨⟨(R Z506 u78 78),(R Z4143 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1311,(R Z6016 u118 118),Z1311,Z1311⟩,⟨Z2067,Z6841,Z2067,Z2067⟩,⟨(R u120 Z2885 120),(R Z7475 u118 118),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3258,Z7798,(R u65 Z68 65)⟩,⟨Z772,(R Z4913 u78 78),Z772,Z772⟩,⟨(R u30 Z1468 30),(R Z6272 u16 16),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u60 (R u43 Z2252 43) 60),Z7016,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩⟩,⟨⟨Z262,Z3521,Z262,Z262⟩,⟨Z1005,(R (R Z5268 u32 32) u96 96),Z1005,Z1005⟩,⟨Z1770,Z6468,Z1770,Z1770⟩,⟨Z2481,(R Z7295 u16 16),Z2481,Z2481⟩⟩,⟨⟨Z384,Z3769,Z384,Z384⟩,⟨(R u87 Z1188 87),(R (R Z5716 u32 32) u96 96),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1939,(R Z6765 u16 16),Z1939,Z1939⟩,⟨(R u60 Z2643 60),(R Z7377 u16 16),(R u60 Z2643 60),(R u60 Z2643 60)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4429 u32 32) u96 96),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1335,Z6072,Z1335,Z1335⟩,⟨(R u120 Z2091 120),Z6869,(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨(R u113 Z2937 113),Z7541,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3326,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z5013 u32 32) u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1514 u94 94),Z6322,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2311 45),(R Z7060 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R Z294 u78 78),Z3579,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1077,(R (R (R Z5373 u32 32) u84 84) u96 96),Z1077,Z1077⟩,⟨(R u43 Z1804 43),Z6544,(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u113 Z2508 113),(R Z7314 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z403,Z3842,Z403,Z403⟩,⟨(R (R (R Z1223 u23 23) u32 32) u56 56),(R (R Z5782 u32 32) u96 96),(R (R (R Z1223 u23 23) u32 32) u56 56),(R (R (R Z1223 u23 23) u32 32) u56 56)⟩,⟨Z1984,Z6787,Z1984,Z1984⟩,⟨(R u113 Z2726 113),Z7401,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4557 u32 32) u96 96),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1361,Z6118,Z1361,Z1361⟩,⟨Z2173,(R Z6918 u16 16),Z2173,Z2173⟩,⟨(R u60 (R u43 Z3005 43) 60),(R Z7608 u118 118),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u45 Z3121 45),Z7662,(R u65 Z23 65)⟩,⟨Z616,(R (R Z4774 u32 32) u96 96),Z616,Z616⟩,⟨Z1400,Z6186,Z1400,Z1400⟩,⟨(R u43 Z2223 43),Z6947,(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨Z180,Z3433,Z180,Z180⟩,⟨(R Z933 u84 84),(R (R (R Z5128 u32 32) u78 78) u96 96),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1610,Z6390,Z1610,Z1610⟩,⟨(R u45 Z2333 45),(R (R Z7169 u64 64) u118 118),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z335,Z3675,Z335,Z335⟩,⟨Z1111,Z5474,Z1111,Z1111⟩,⟨Z1867,(R Z6676 u118 118),Z1867,Z1867⟩,⟨(R u49 Z2528 49),(R Z7336 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z478,Z3884,Z478,Z478⟩,⟨Z1292,Z5990,Z1292,Z1292⟩,⟨Z2047,Z6819,Z2047,Z2047⟩,⟨(R u120 (R u87 Z2823 87) 120),Z7434,(R u120 (R u87 Z2823 87) 120),(R u120 (R u87 Z2823 87) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u126 (R (R Z3208 u94 94) u118 118) 126),Z7695,(R u1 Z40 1)⟩,⟨(R u30 Z688 30),(R (R Z4861 u32 32) u96 96),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u60 Z1423 60),(R Z6242 u16 16),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u107 Z2240 107),Z6980,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨(R u65 Z225 65),Z3491,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z993,(R Z5165 u78 78),Z993,Z993⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6434 u118 118),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7200,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z365,Z3737,Z365,Z365⟩,⟨(R u87 Z1176 87),(R (R Z5653 u32 32) u96 96),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1888,(R Z6730 u64 64),Z1888,Z1888⟩,⟨(R u49 Z2591 49),(R Z7354 u16 16),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4172 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1315,Z6034,Z1315,Z1315⟩,⟨Z2079,Z6845,Z2079,Z2079⟩,⟨(R u120 (R Z2889 u118 118) 120),(R Z7483 u118 118),(R u120 (R Z2889 u118 118) 120),(R u120 (R Z2889 u118 118) 120)⟩⟩⟩,⟨⟨⟨Z87,Z3263,(R Z7808 u118 118),Z87⟩,⟨Z776,(R Z4946 u84 84),Z776,Z776⟩,⟨(R u30 Z1472 30),(R (R Z6280 u16 16) u118 118),(R u30 Z1472 30),(R u30 Z1472 30)⟩,⟨(R u107 Z2273 107),(R Z7023 u118 118),(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z269,Z3545,Z269,Z269⟩,⟨Z1009,(R (R Z5272 u32 32) u96 96),Z1009,Z1009⟩,⟨Z1775,(R Z6478 u118 118),Z1775,Z1775⟩,⟨Z2485,(R Z7300 u16 16),Z2485,Z2485⟩⟩,⟨⟨Z390,Z3794,Z390,Z390⟩,⟨(R u87 Z1192 87),(R (R Z5755 u32 32) u96 96),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1955,(R Z6769 u16 16),Z1955,Z1955⟩,⟨(R u120 Z2666 120),(R Z7383 u16 16),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4474 u32 32) u96 96),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1342,Z6080,Z1342,Z1342⟩,⟨(R u120 Z2095 120),(R Z6873 u64 64),(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨(R u60 Z2950 60),Z7559,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩⟩,⟨⟨⟨Z139,Z3357,Z139,Z139⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5020 u32 32) u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1518,(R Z6334 u118 118),Z1518,Z1518⟩,⟨(R u109 Z2315 109),(R (R Z7064 u16 16) u118 118),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R Z298 u78 78),Z3601,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1095,(R (R (R Z5377 u32 32) u84 84) u96 96),Z1095,Z1095⟩,⟨(R u107 Z1827 107),(R Z6554 u118 118),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2512 113),(R Z7318 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3848,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u120 (R u87 Z1231 87) 120),Z5894,(R u120 (R u87 Z1231 87) 120),(R u120 (R u87 Z1231 87) 120)⟩,⟨(R Z1992 u118 118),Z6793,(R Z1992 u118 118),(R Z1992 u118 118)⟩,⟨(R (R Z2758 u56 56) u62 62),(R Z7407 u118 118),(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩,⟨⟨Z597,(R (R Z4564 u32 32) u96 96),Z597,Z597⟩,⟨Z1366,Z6130,Z1366,Z1366⟩,⟨Z2177,(R Z6922 u16 16),Z2177,Z2177⟩,⟨(R u107 Z3041 107),(R Z7614 u118 118),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u60 Z3067 60),(R Z7623 u118 118),(R u1 Z4 1)⟩,⟨Z605,(R (R Z4571 u32 32) u96 96),Z605,Z605⟩,⟨Z1384,Z6150,Z1384,Z1384⟩,⟨Z2203,(R (R Z6928 u16 16) u118 118),Z2203,Z2203⟩⟩,⟨⟨Z159,Z3376,Z159,Z159⟩,⟨Z904,(R (R Z5077 u78 78) u84 84),Z904,Z904⟩,⟨(R (R u30 Z1540 30) u32 32),Z6350,(R (R u30 Z1540 30) u32 32),(R (R u30 Z1540 30) u32 32)⟩,⟨(R u109 Z2321 109),(R Z7081 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z307,Z3633,Z307,Z307⟩,⟨(R u30 Z1100 30),Z5435,(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z1838,Z6612,Z1838,Z1838⟩,⟨(R u113 Z2517 113),(R Z7324 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3861,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1275,Z5962,Z1275,Z1275⟩,⟨Z2006,Z6800,Z2006,Z2006⟩,⟨Z2804,Z7418,Z2804,Z2804⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u126 (R u109 Z3141 109) 126),Z7670,(R u65 Z28 65)⟩,⟨(R u45 Z627 45),(R Z4793 u84 84),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1408,Z6202,Z1408,Z1408⟩,⟨(R u107 Z2228 107),Z6961,(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨(R Z190 u84 84),Z3451,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z959 u23 23),(R Z5139 u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u87 Z1615 87),Z6404,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 Z2357 109),(R Z7177 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u87 Z343 87),Z3688,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1122,Z5487,Z1122,Z1122⟩,⟨Z1877,(R Z6696 u118 118),Z1877,Z1877⟩,⟨(R u113 Z2550 113),(R Z7341 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z488,(R (R Z4012 u32 32) u96 96),Z488,Z488⟩,⟨Z1304,Z6002,Z1304,Z1304⟩,⟨Z2053,(R Z6825 u118 118),Z2053,Z2053⟩,⟨(R u120 Z2872 120),(R Z7449 u118 118),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3229,(R Z7744 u118 118),(R u1 Z45 1)⟩,⟨(R Z747 u16 16),Z4870,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R (R Z1461 u84 84) u96 96) u124 124),(R Z6252 u16 16),(R (R (R Z1461 u84 84) u96 96) u124 124),(R (R (R Z1461 u84 84) u96 96) u124 124)⟩,⟨(R u60 (R u43 Z2245 43) 60),Z6996,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩⟩,⟨⟨(R u65 Z233 65),Z3500,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z998,(R (R (R Z5198 u32 32) u84 84) u96 96),Z998,Z998⟩,⟨Z1748,(R Z6448 u64 64),Z1748,Z1748⟩,⟨(R Z2457 u16 16),Z7242,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R Z375 u16 16),Z3759,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u87 Z1181 87),(R (R Z5667 u32 32) u96 96),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u45 Z1899 45),Z6742,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2612 113),(R Z7359 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u43 Z521 43),(R (R (R Z4276 u32 32) u84 84) u96 96),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u30 Z1320 30),Z6048,(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2084,(R Z6859 u118 118),Z2084,Z2084⟩,⟨(R u49 Z2898 49),Z7506,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3318,(R (R Z7839 u64 64) u118 118),(R u1 Z100 1)⟩,⟨(R (R Z824 u78 78) u96 96),Z4994,(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1492,Z6296,Z1492,Z1492⟩,⟨(R u45 Z2300 45),(R (R Z7033 u64 64) u118 118),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z276,Z3555,Z276,Z276⟩,⟨(R Z1065 u23 23),(R Z5343 u84 84),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1781,Z6496,Z1781,Z1781⟩,⟨(R u49 Z2495 49),(R Z7305 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z395,Z3814,Z395,Z395⟩,⟨(R u87 Z1197 87),(R (R Z5763 u32 32) u96 96),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z1965,(R Z6776 u16 16),Z1965,Z1965⟩,⟨(R u49 Z2688 49),(R Z7389 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z565,(R (R Z4516 u32 32) u96 96),Z565,Z565⟩,⟨Z1353,Z6094,Z1353,Z1353⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6885 u16 16),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u126 Z2979 126),Z7572,(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R u60 Z3075 60) u64 64),(R Z7632 u64 64),(R u1 Z9 1)⟩,⟨Z609,Z4604,Z609,Z609⟩,⟨Z1389,(R Z6168 u64 64),Z1389,Z1389⟩,⟨(R u43 Z2212 43),Z6934,(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩,⟨⟨Z163,Z3394,Z163,Z163⟩,⟨Z908,(R Z5093 u78 78),Z908,Z908⟩,⟨(R (R (R u30 Z1545 30) u32 32) u62 62),Z6364,(R (R (R u30 Z1545 30) u32 32) u62 62),(R (R (R u30 Z1545 30) u32 32) u62 62)⟩,⟨(R u109 Z2325 109),Z7112,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z328,Z3641,Z328,Z328⟩,⟨(R u30 Z1104 30),(R (R Z5464 u32 32) u96 96),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z1856,Z6630,Z1856,Z1856⟩,⟨(R u113 Z2521 113),(R (R Z7328 u16 16) u118 118),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z459,Z3866,Z459,Z459⟩,⟨Z1280,Z5974,Z1280,Z1280⟩,⟨Z2018,(R Z6805 u64 64),Z2018,Z2018⟩,⟨(R u120 Z2816 120),Z7424,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u109 Z3150 109),(R Z7678 u118 118),(R u65 Z32 65)⟩,⟨(R u109 Z657 109),Z4805,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1412,Z6216,Z1412,Z1412⟩,⟨(R u107 Z2233 107),(R Z6967 u118 118),(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z194,Z3462,Z194,Z194⟩,⟨(R u87 Z980 87),(R (R (R Z5149 u32 32) u78 78) u96 96),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R Z1621 u96 96),Z6418,(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z7183 u16 16),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z353,Z3710,Z353,Z353⟩,⟨(R Z1142 u94 94),Z5600,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1881,Z6717,Z1881,Z1881⟩,⟨(R u113 Z2557 113),(R Z7346 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z500,(R (R Z4083 u32 32) u96 96),Z500,Z500⟩,⟨(R u30 Z1308 30),Z6008,(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2060,Z6833,Z2060,Z2060⟩,⟨(R u120 Z2876 120),(R Z7464 u118 118),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3236 u64 64),Z7754,(R u65 Z65 65)⟩,⟨Z751,(R Z4909 u78 78),Z751,Z751⟩,⟨(R (R (R Z1465 u84 84) u96 96) u124 124),(R Z6264 u16 16),(R (R (R Z1465 u84 84) u96 96) u124 124),(R (R (R Z1465 u84 84) u96 96) u124 124)⟩,⟨(R u43 Z2249 43),Z7010,(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨Z247,Z3512,Z247,Z247⟩,⟨Z1002,(R (R Z5237 u32 32) u96 96),Z1002,Z1002⟩,⟨Z1756,Z6456,Z1756,Z1756⟩,⟨Z2476,(R Z7277 u64 64),Z2476,Z2476⟩⟩,⟨⟨Z380,Z3763,Z380,Z380⟩,⟨(R u87 Z1185 87),(R (R Z5710 u32 32) u96 96),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u109 Z1925 109),Z6758,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2617 113),(R (R Z7373 u16 16) u118 118),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4330 u32 32) u96 96),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u30 Z1325 30),Z6056,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2088,Z6864,Z2088,Z2088⟩,⟨(R u113 Z2924 113),Z7525,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3323,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z829 u78 78) u96 96),Z5004,(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨Z1509,Z6304,Z1509,Z1509⟩,⟨(R u45 Z2308 45),(R Z7056 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z286,Z3572,Z286,Z286⟩,⟨(R u87 Z1071 87),(R (R (R Z5363 u32 32) u84 84) u96 96),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u43 Z1792 43),(R Z6518 u118 118),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2505 49),(R Z7309 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z400,Z3823,Z400,Z400⟩,⟨Z1201,(R (R Z5773 u32 32) u96 96),Z1201,Z1201⟩,⟨Z1973,Z6780,Z1973,Z1973⟩,⟨(R u113 Z2718 113),(R (R Z7397 u16 16) u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z587 u16 16),Z4536,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1358 u94 94),Z6110,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6905,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u126 Z2991 126),(R Z7577 u64 64),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3105,(R Z7648 u118 118),(R u65 Z20 65)⟩,⟨Z613,(R (R (R Z4758 u32 32) u78 78) u96 96),Z613,Z613⟩,⟨Z1394,Z6178,Z1394,Z1394⟩,⟨(R u43 Z2218 43),Z6941,(R u43 Z2218 43),(R u43 Z2218 43)⟩⟩,⟨⟨Z174,Z3417,Z174,Z174⟩,⟨(R Z930 u84 84),(R Z5101 u78 78),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1588,Z6382,Z1588,Z1588⟩,⟨Z2329,Z7147,Z2329,Z2329⟩⟩,⟨⟨(R u87 Z332 87),Z3656,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1108,(R (R Z5468 u32 32) u96 96),Z1108,Z1108⟩,⟨Z1862,(R Z6650 u64 64),Z1862,Z1862⟩,⟨(R u49 Z2525 49),(R Z7332 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z474,Z3881,Z474,Z474⟩,⟨Z1286,Z5984,Z1286,Z1286⟩,⟨Z2043,Z6812,Z2043,Z2043⟩,⟨(R u120 (R u87 Z2820 87) 120),Z7429,(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u126 (R Z3205 u118 118) 126),(R (R Z7684 u64 64) u118 118),(R u1 Z37 1)⟩,⟨(R u109 Z664 109),(R (R Z4849 u32 32) u96 96),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u60 Z1417 60),(R Z6236 u16 16),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u107 Z2237 107),Z6976,(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨(R u1 Z213 1),Z3467,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z990,(R (R (R Z5156 u32 32) u78 78) u96 96),Z990,Z990⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6428,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7191,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z359,Z3722,Z359,Z359⟩,⟨(R (R Z1146 u94 94) u118 118),(R (R Z5611 u32 32) u96 96),(R (R Z1146 u94 94) u118 118),(R (R Z1146 u94 94) u118 118)⟩,⟨Z1885,Z6725,Z1885,Z1885⟩,⟨(R u49 Z2576 49),(R Z7350 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4148 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u30 Z1312 30),(R Z6025 u64 64),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R Z2072 u56 56),Z6842,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u120 Z2886 120),(R Z7478 u64 64),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3260,(R Z7802 u64 64),(R u65 Z69 65)⟩,⟨Z773,(R (R Z4927 u32 32) u96 96),Z773,Z773⟩,⟨(R u30 Z1469 30),(R Z6274 u16 16),(R u30 Z1469 30),(R u30 Z1469 30)⟩,⟨(R u107 Z2269 107),(R Z7018 u118 118),(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨Z263,Z3522,Z263,Z263⟩,⟨Z1006,(R (R Z5269 u32 32) u96 96),Z1006,Z1006⟩,⟨Z1771,Z6469,Z1771,Z1771⟩,⟨Z2482,(R Z7296 u16 16),Z2482,Z2482⟩⟩,⟨⟨Z385,Z3771,Z385,Z385⟩,⟨(R u87 Z1189 87),Z5717,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1943,(R Z6766 u16 16),Z1943,Z1943⟩,⟨(R u60 Z2648 60),(R Z7378 u16 16),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4430 u32 32) u96 96),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1336,Z6073,Z1336,Z1336⟩,⟨(R u120 Z2092 120),(R Z6870 u118 118),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨Z2942,Z7547,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3328,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z5014 u32 32) u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1515 u94 94),Z6328,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2312 45),(R Z7061 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R Z295 u78 78),Z3591,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u87 Z1082 87),(R (R (R Z5374 u32 32) u84 84) u96 96),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u107 Z1815 107),Z6549,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2509 113),(R Z7315 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z404,Z3843,Z404,Z404⟩,⟨(R (R Z1224 u23 23) u56 56),Z5790,(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨Z1987,Z6788,Z1987,Z1987⟩,⟨(R Z2731 u118 118),Z7403,(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨Z593,(R (R Z4558 u32 32) u96 96),Z593,Z593⟩,⟨Z1362,Z6120,Z1362,Z1362⟩,⟨Z2174,(R Z6919 u16 16),Z2174,Z2174⟩,⟨(R u60 (R u43 Z3009 43) 60),(R Z7611 u64 64),(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u45 Z3124 45),(R Z7663 u118 118),(R u65 Z24 65)⟩,⟨Z617,(R Z4788 u84 84),Z617,Z617⟩,⟨Z1401,Z6188,Z1401,Z1401⟩,⟨(R u43 Z2224 43),Z6953,(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨Z182,Z3434,Z182,Z182⟩,⟨Z934,(R Z5129 u78 78),Z934,Z934⟩,⟨Z1611,Z6394,Z1611,Z1611⟩,⟨(R u45 Z2334 45),(R Z7173 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u87 Z336 87),Z3680,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u30 Z1112 30),Z5475,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z1870,Z6680,Z1870,Z1870⟩,⟨(R u49 Z2529 49),(R Z7337 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z480,Z3885,Z480,Z480⟩,⟨Z1293,Z5991,Z1293,Z1293⟩,⟨Z2048,Z6821,Z2048,Z2048⟩,⟨(R u87 Z2828 87),Z7438,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u126 (R (R Z3209 u94 94) u118 118) 126),(R Z7711 u64 64),(R u1 Z41 1)⟩,⟨(R u30 Z691 30),(R (R Z4862 u32 32) u96 96),(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u60 Z1428 60),(R Z6244 u16 16),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u107 Z2241 107),(R Z6981 u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨(R u65 Z226 65),Z3493,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z994,(R Z5166 u78 78),Z994,Z994⟩,⟨Z1731,Z6438,Z1731,Z1731⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7210,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z366,Z3739,Z366,Z366⟩,⟨(R u87 Z1177 87),(R (R Z5663 u32 32) u96 96),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1889,(R Z6732 u16 16),Z1889,Z1889⟩,⟨(R u113 Z2602 113),(R Z7355 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4214 u32 32) u96 96),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1316,(R Z6038 u16 16),Z1316,Z1316⟩,⟨Z2080,Z6846,Z2080,Z2080⟩,⟨(R u120 (R Z2890 u118 118) 120),(R (R Z7485 u64 64) u118 118),(R u120 (R Z2890 u118 118) 120),(R u120 (R Z2890 u118 118) 120)⟩⟩⟩,⟨⟨⟨Z88,(R u126 (R u120 Z3292 120) 126),Z7809,Z88⟩,⟨Z808,(R (R Z4956 u32 32) u96 96),Z808,Z808⟩,⟨(R u30 Z1473 30),(R Z6284 u16 16),(R u30 Z1473 30),(R u30 Z1473 30)⟩,⟨(R u107 Z2275 107),(R Z7026 u64 64),(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z270,Z3546,Z270,Z270⟩,⟨Z1011,(R (R Z5276 u32 32) u96 96),Z1011,Z1011⟩,⟨Z1776,(R Z6480 u118 118),Z1776,Z1776⟩,⟨Z2486,(R Z7301 u16 16),Z2486,Z2486⟩⟩,⟨⟨Z391,Z3800,Z391,Z391⟩,⟨(R u87 Z1193 87),(R (R Z5756 u32 32) u96 96),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1956,(R Z6771 u16 16),Z1956,Z1956⟩,⟨(R (R Z2678 u84 84) u124 124),(R (R Z7384 u16 16) u118 118),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4476 u32 32) u96 96),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1343,Z6082,Z1343,Z1343⟩,⟨Z2097,(R Z6874 u118 118),Z2097,Z2097⟩,⟨(R u60 Z2960 60),(R Z7560 u64 64),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩⟩,⟨⟨⟨Z141,Z3359,Z141,Z141⟩,⟨(R u113 (R u65 Z876 65) 113),Z5023,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u30 Z1524 30),(R Z6336 u118 118),(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R u109 Z2316 109),(R Z7066 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R Z299 u78 78),Z3602,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1096,(R (R (R Z5381 u32 32) u84 84) u96 96),Z1096,Z1096⟩,⟨(R u107 Z1828 107),Z6558,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2513 113),(R (R Z7319 u16 16) u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3854,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u120 (R u87 Z1237 87) 120),Z5907,(R u120 (R u87 Z1237 87) 120),(R u120 (R u87 Z1237 87) 120)⟩,⟨(R Z1993 u118 118),Z6794,(R Z1993 u118 118),(R Z1993 u118 118)⟩,⟨(R Z2759 u62 62),(R Z7410 u64 64),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z599,(R (R Z4566 u32 32) u96 96),Z599,Z599⟩,⟨Z1371,Z6132,Z1371,Z1371⟩,⟨Z2178,(R Z6924 u16 16),Z2178,Z2178⟩,⟨(R u107 Z3042 107),(R Z7617 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u60 Z3068 60),(R Z7627 u118 118),(R u1 Z5 1)⟩,⟨Z606,(R (R Z4572 u32 32) u96 96),Z606,Z606⟩,⟨Z1385,Z6152,Z1385,Z1385⟩,⟨Z2204,(R Z6930 u16 16),Z2204,Z2204⟩⟩,⟨⟨Z160,Z3378,Z160,Z160⟩,⟨Z905,(R (R (R (R Z5078 u32 32) u78 78) u84 84) u96 96),Z905,Z905⟩,⟨(R (R (R u30 Z1541 30) u32 32) u62 62),Z6356,(R (R (R u30 Z1541 30) u32 32) u62 62),(R (R (R u30 Z1541 30) u32 32) u62 62)⟩,⟨(R u109 Z2322 109),Z7090,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z309,Z3635,Z309,Z309⟩,⟨Z1101,(R (R Z5444 u32 32) u96 96),Z1101,Z1101⟩,⟨Z1849,(R Z6614 u118 118),Z1849,Z1849⟩,⟨(R u113 Z2518 113),(R Z7325 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3862,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1276,(R Z5966 u16 16),Z1276,Z1276⟩,⟨Z2008,Z6801,Z2008,Z2008⟩,⟨(R (R Z2809 u23 23) u56 56),(R Z7419 u118 118),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u109 Z3143 109),(R Z7672 u64 64),(R u65 Z29 65)⟩,⟨(R u45 Z628 45),(R Z4794 u84 84),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1409,Z6204,Z1409,Z1409⟩,⟨(R u107 Z2229 107),Z6963,(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨(R Z191 u84 84),Z3452,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z960,(R Z5140 u78 78),Z960,Z960⟩,⟨(R u87 Z1616 87),Z6406,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z7178 u16 16),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨(R u87 Z345 87),Z3691,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1124,Z5489,Z1124,Z1124⟩,⟨Z1878,(R (R Z6698 u64 64) u118 118),Z1878,Z1878⟩,⟨(R u113 Z2551 113),(R (R Z7342 u16 16) u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z489,Z4080,Z489,Z489⟩,⟨Z1305,Z6005,Z1305,Z1305⟩,⟨Z2054,Z6826,Z2054,Z2054⟩,⟨(R u120 Z2873 120),Z7451,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3232 u64 64),Z7748,(R u65 Z62 65)⟩,⟨(R Z748 u16 16),Z4878,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1462 u96 96) u124 124),(R Z6254 u16 16),(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨(R u43 Z2246 43),(R Z6997 u118 118),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨(R u65 Z237 65),Z3501,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z999,(R Z5207 u84 84),Z999,Z999⟩,⟨Z1749,Z6450,Z1749,Z1749⟩,⟨(R (R Z2458 u16 16) u64 64),Z7246,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R Z377 u16 16),Z3760,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u87 Z1182 87),(R (R Z5671 u32 32) u96 96),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u45 Z1905 45),Z6743,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2613 113),(R Z7360 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4286 u84 84),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1321,Z6050,Z1321,Z1321⟩,⟨(R u120 Z2085 120),Z6860,(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R u49 Z2902 49),Z7507,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3320,(R (R Z7845 u64 64) u118 118),(R u1 Z101 1)⟩,⟨(R (R Z826 u78 78) u96 96),Z5001,(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1503,Z6298,Z1503,Z1503⟩,⟨(R u45 Z2301 45),(R Z7053 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z277,Z3557,Z277,Z277⟩,⟨Z1067,(R Z5346 u84 84),Z1067,Z1067⟩,⟨Z1782,Z6506,Z1782,Z1782⟩,⟨(R u49 Z2496 49),(R (R Z7306 u16 16) u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z396,Z3816,Z396,Z396⟩,⟨(R u87 Z1198 87),(R (R Z5767 u32 32) u96 96),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z1967,(R Z6777 u16 16),Z1967,Z1967⟩,⟨(R u49 Z2692 49),(R Z7390 u16 16),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z573,Z4520,Z573,Z573⟩,⟨(R Z1354 u94 94),(R Z6098 u64 64),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6889,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2982,Z7573,Z2982,Z2982⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u60 Z3076 60),Z7644,(R u1 Z12 1)⟩,⟨Z610,(R (R Z4741 u32 32) u96 96),Z610,Z610⟩,⟨Z1390,(R Z6170 u16 16),Z1390,Z1390⟩,⟨(R u43 Z2213 43),Z6936,(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨Z164,Z3399,Z164,Z164⟩,⟨Z926,(R Z5094 u78 78),Z926,Z926⟩,⟨Z1572,Z6372,Z1572,Z1572⟩,⟨(R u109 Z2326 109),Z7129,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u87 Z329 87),Z3652,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1105,(R (R Z5465 u32 32) u96 96),Z1105,Z1105⟩,⟨Z1858,Z6634,Z1858,Z1858⟩,⟨Z2522,(R Z7329 u16 16),Z2522,Z2522⟩⟩,⟨⟨Z466,Z3868,Z466,Z466⟩,⟨Z1281,Z5976,Z1281,Z1281⟩,⟨Z2020,Z6806,Z2020,Z2020⟩,⟨(R u120 (R u87 Z2817 87) 120),Z7426,(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u109 Z3151 109),Z7679,(R u65 Z34 65)⟩,⟨(R u109 Z659 109),(R (R Z4828 u32 32) u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1413,(R Z6218 u118 118),Z1413,Z1413⟩,⟨(R u107 Z2234 107),Z6971,(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨(R u1 Z195 1),Z3463,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z981 87),(R (R (R Z5150 u32 32) u78 78) u96 96),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1678,Z6420,Z1678,Z1678⟩,⟨Z2382,(R (R Z7184 u16 16) u118 118),Z2382,Z2382⟩⟩,⟨⟨Z354,Z3712,Z354,Z354⟩,⟨(R (R Z1143 u94 94) u118 118),(R (R Z5608 u32 32) u96 96),(R (R Z1143 u94 94) u118 118),(R (R Z1143 u94 94) u118 118)⟩,⟨Z1882,Z6719,Z1882,Z1882⟩,⟨(R u113 Z2558 113),(R Z7347 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z501,(R (R Z4084 u32 32) u96 96),Z501,Z501⟩,⟨Z1309,Z6012,Z1309,Z1309⟩,⟨Z2062,Z6834,Z2062,Z2062⟩,⟨(R u120 Z2883 120),(R Z7470 u118 118),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3242,(R Z7755 u118 118),(R u65 Z66 65)⟩,⟨Z752,(R Z4910 u78 78),Z752,Z752⟩,⟨Z1466,(R Z6266 u16 16),Z1466,Z1466⟩,⟨(R u60 (R u43 Z2250 43) 60),Z7011,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩⟩,⟨⟨Z258,Z3517,Z258,Z258⟩,⟨Z1003,(R (R Z5248 u32 32) u96 96),Z1003,Z1003⟩,⟨Z1768,Z6464,Z1768,Z1768⟩,⟨Z2479,(R Z7293 u16 16),Z2479,Z2479⟩⟩,⟨⟨Z381,Z3764,Z381,Z381⟩,⟨(R u87 Z1186 87),(R (R Z5711 u32 32) u96 96),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u109 Z1930 109),Z6759,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2626,(R Z7374 u16 16),Z2626,Z2626⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4331 u32 32) u96 96),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u30 Z1326 30),Z6058,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u120 Z2089 120),(R Z6865 u118 118),(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R u113 Z2928 113),Z7526,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3324,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5006,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1510,Z6312,Z1510,Z1510⟩,⟨(R u45 Z2309 45),(R Z7057 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z289,Z3575,Z289,Z289⟩,⟨(R u87 Z1072 87),(R Z5366 u84 84),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u43 Z1793 43),Z6540,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2506 113),(R Z7310 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z401,Z3825,Z401,Z401⟩,⟨Z1213,(R (R Z5774 u32 32) u96 96),Z1213,Z1213⟩,⟨Z1976,Z6781,Z1976,Z1976⟩,⟨(R u113 Z2720 113),Z7398,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4554 u32 32) u96 96),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1359 u94 94),Z6112,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2155,(R Z6913 u118 118),Z2155,Z2155⟩,⟨(R Z2996 u124 124),(R Z7587 u64 64),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u45 Z3117 45),(R Z7651 u64 64),(R u65 Z21 65)⟩,⟨Z614,(R Z4759 u78 78),Z614,Z614⟩,⟨Z1395,Z6180,Z1395,Z1395⟩,⟨(R u43 Z2219 43),(R Z6942 u118 118),(R u43 Z2219 43),(R u43 Z2219 43)⟩⟩,⟨⟨Z176,Z3418,Z176,Z176⟩,⟨(R Z931 u84 84),(R (R (R Z5117 u32 32) u78 78) u96 96),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1591,Z6384,Z1591,Z1591⟩,⟨(R u45 Z2330 45),(R Z7157 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z333,Z3671,Z333,Z333⟩,⟨(R u30 Z1109 30),(R (R Z5472 u32 32) u96 96),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z1863,(R Z6658 u118 118),Z1863,Z1863⟩,⟨(R u49 Z2526 49),(R Z7333 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z475,Z3882,Z475,Z475⟩,⟨Z1287,Z5986,Z1287,Z1287⟩,⟨Z2044,Z6813,Z2044,Z2044⟩,⟨(R u120 Z2821 120),(R Z7430 u118 118),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u126 (R (R Z3206 u94 94) u118 118) 126),Z7691,(R u1 Z38 1)⟩,⟨(R Z665 u78 78),(R (R Z4859 u32 32) u96 96),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1421,(R Z6238 u16 16),Z1421,Z1421⟩,⟨(R u107 Z2238 107),Z6977,(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z218,Z3488,Z218,Z218⟩,⟨Z991,(R Z5157 u78 78),Z991,Z991⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6430,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7192,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z360,Z3733,Z360,Z360⟩,⟨(R (R Z1147 u94 94) u118 118),(R (R Z5612 u32 32) u96 96),(R (R Z1147 u94 94) u118 118),(R (R Z1147 u94 94) u118 118)⟩,⟨Z1886,Z6726,Z1886,Z1886⟩,⟨(R u49 Z2579 49),(R Z7351 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z508 u78 78),(R (R (R Z4150 u32 32) u78 78) u96 96),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u30 Z1313 30),(R Z6028 u64 64),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2076,Z6843,Z2076,Z2076⟩,⟨(R u120 (R Z2887 u118 118) 120),(R Z7479 u118 118),(R u120 (R Z2887 u118 118) 120),(R u120 (R Z2887 u118 118) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3261,(R Z7804 u118 118),(R u65 Z70 65)⟩,⟨Z774,(R Z4941 u84 84),Z774,Z774⟩,⟨(R u30 Z1470 30),(R Z6276 u16 16),(R u30 Z1470 30),(R u30 Z1470 30)⟩,⟨(R u107 Z2270 107),(R Z7021 u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z267,Z3524,Z267,Z267⟩,⟨Z1007,(R (R Z5270 u32 32) u96 96),Z1007,Z1007⟩,⟨Z1772,Z6472,Z1772,Z1772⟩,⟨Z2483,(R Z7297 u16 16),Z2483,Z2483⟩⟩,⟨⟨Z386,Z3773,Z386,Z386⟩,⟨(R u87 Z1190 87),(R (R Z5753 u32 32) u96 96),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1949,(R Z6767 u16 16),Z1949,Z1949⟩,⟨(R Z2651 u56 56),(R (R Z7379 u16 16) u118 118),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4431 u32 32) u96 96),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1337,Z6074,Z1337,Z1337⟩,⟨Z2093,Z6871,Z2093,Z2093⟩,⟨Z2946,(R Z7551 u64 64),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3339,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5015 u32 32) u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1516 u94 94),Z6330,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2313 109),(R Z7062 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z296,Z3598,Z296,Z296⟩,⟨(R u87 Z1083 87),(R (R (R Z5375 u32 32) u84 84) u96 96),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u107 Z1818 107),Z6550,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2510 113),(R (R Z7316 u16 16) u118 118),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z405,Z3845,Z405,Z405⟩,⟨(R (R (R Z1225 u23 23) u32 32) u56 56),Z5802,(R (R (R Z1225 u23 23) u32 32) u56 56),(R (R (R Z1225 u23 23) u32 32) u56 56)⟩,⟨(R Z1990 u118 118),(R Z6789 u118 118),(R Z1990 u118 118),(R Z1990 u118 118)⟩,⟨(R (R Z2756 u56 56) u62 62),Z7405,(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z594,(R (R Z4560 u32 32) u96 96),Z594,Z594⟩,⟨Z1364,Z6122,Z1364,Z1364⟩,⟨Z2175,(R Z6920 u16 16),Z2175,Z2175⟩,⟨(R u43 Z3018 43),Z7612,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u126 (R u109 Z3134 109) 126),Z7667,(R u65 Z25 65)⟩,⟨Z618,(R (R (R Z4789 u32 32) u84 84) u96 96),Z618,Z618⟩,⟨Z1403,Z6190,Z1403,Z1403⟩,⟨(R u43 Z2225 43),Z6954,(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z185,Z3436,Z185,Z185⟩,⟨Z936,(R Z5130 u78 78),Z936,Z936⟩,⟨(R u87 Z1612 87),Z6396,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 Z2336 45),(R Z7174 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u87 Z340 87),Z3682,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u30 Z1113 30),Z5476,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z1873,(R Z6685 u64 64),Z1873,Z1873⟩,⟨(R u49 Z2530 49),(R Z7338 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z483,Z3886,Z483,Z483⟩,⟨Z1296,Z5992,Z1296,Z1296⟩,⟨Z2049,Z6822,Z2049,Z2049⟩,⟨(R u87 Z2831 87),Z7442,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u126 (R (R Z3210 u94 94) u118 118) 126),(R Z7723 u118 118),(R u1 Z42 1)⟩,⟨(R Z693 u16 16),(R (R Z4863 u32 32) u96 96),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u60 Z1429 60),(R Z6246 u16 16),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2242,Z6993,Z2242,Z2242⟩⟩,⟨⟨(R u65 Z227 65),Z3495,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z995,(R Z5178 u78 78),Z995,Z995⟩,⟨Z1742,Z6440,Z1742,Z1742⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7226 u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z369,Z3741,Z369,Z369⟩,⟨(R u87 Z1178 87),(R (R Z5664 u32 32) u96 96),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1890,Z6734,Z1890,Z1890⟩,⟨(R u113 Z2603 113),(R Z7356 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z512,(R (R Z4216 u32 32) u96 96),Z512,Z512⟩,⟨Z1317,(R Z6040 u16 16),Z1317,Z1317⟩,⟨(R u120 Z2081 120),(R Z6847 u64 64),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u120 Z2891 120),Z7502,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u126 Z3293 126),Z7818,(R u1 Z89 1)⟩,⟨Z810,(R (R Z4981 u32 32) u96 96),Z810,Z810⟩,⟨(R u30 Z1474 30),(R Z6288 u16 16),(R u30 Z1474 30),(R u30 Z1474 30)⟩,⟨(R u107 Z2277 107),(R Z7027 u118 118),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z271,Z3547,Z271,Z271⟩,⟨Z1042,(R (R (R Z5317 u32 32) u84 84) u96 96),Z1042,Z1042⟩,⟨Z1777,Z6484,Z1777,Z1777⟩,⟨(R u49 Z2490 49),(R Z7302 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z392,Z3810,Z392,Z392⟩,⟨(R u87 Z1194 87),(R (R Z5760 u32 32) u96 96),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1959,(R Z6773 u16 16),Z1959,Z1959⟩,⟨Z2681,(R Z7386 u16 16),Z2681,Z2681⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4513 u32 32) u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1347,(R Z6086 u118 118),Z1347,Z1347⟩,⟨Z2102,Z6876,Z2102,Z2102⟩,⟨(R u60 Z2962 60),(R (R Z7563 u64 64) u118 118),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨Z148,Z3361,Z148,Z148⟩,⟨Z883,Z5042,Z883,Z883⟩,⟨(R u30 Z1525 30),Z6340,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u109 Z2317 109),(R (R Z7067 u16 16) u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z300,Z3613,Z300,Z300⟩,⟨(R u30 Z1097 30),(R Z5384 u84 84),(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨(R u107 Z1830 107),Z6560,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2514 113),(R Z7320 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3858,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u120 Z1243 120),Z5953,(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R Z1994 u118 118),Z6795,(R Z1994 u118 118),(R Z1994 u118 118)⟩,⟨(R (R Z2760 u56 56) u62 62),Z7411,(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨Z602,(R (R Z4568 u32 32) u96 96),Z602,Z602⟩,⟨Z1381,Z6140,Z1381,Z1381⟩,⟨Z2199,(R Z6925 u16 16),Z2199,Z2199⟩,⟨(R u107 Z3044 107),Z7618,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R u60 Z3073 60) u64 64),(R Z7628 u118 118),(R u1 Z7 1)⟩,⟨Z607,(R (R Z4586 u32 32) u96 96),Z607,Z607⟩,⟨Z1387,(R Z6154 u118 118),Z1387,Z1387⟩,⟨Z2205,(R (R Z6931 u16 16) u64 64),Z2205,Z2205⟩⟩,⟨⟨Z161,Z3390,Z161,Z161⟩,⟨Z906,(R Z5089 u78 78),Z906,Z906⟩,⟨(R (R (R u30 Z1542 30) u32 32) u62 62),Z6358,(R (R (R u30 Z1542 30) u32 32) u62 62),(R (R (R u30 Z1542 30) u32 32) u62 62)⟩,⟨(R u109 Z2323 109),(R Z7103 u118 118),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z315,Z3637,Z315,Z315⟩,⟨Z1102,(R (R Z5454 u32 32) u96 96),Z1102,Z1102⟩,⟨Z1850,(R Z6616 u118 118),Z1850,Z1850⟩,⟨(R u113 Z2519 113),(R Z7326 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3863,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1278,Z5970,Z1278,Z1278⟩,⟨Z2012,(R Z6802 u118 118),Z2012,Z2012⟩,⟨(R (R Z2810 u23 23) u56 56),Z7420,(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u109 Z3145 109),(R Z7674 u118 118),(R u65 Z30 65)⟩,⟨(R u45 Z634 45),(R Z4798 u84 84),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1410,Z6206,Z1410,Z1410⟩,⟨(R u107 Z2230 107),Z6965,(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨(R Z192 u84 84),Z3454,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z962 u23 23),(R Z5142 u78 78),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1617,Z6410,Z1617,Z1617⟩,⟨(R u109 Z2360 109),(R Z7180 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u87 Z346 87),Z3707,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1127,(R (R Z5588 u32 32) u96 96),Z1127,Z1127⟩,⟨Z1879,Z6713,Z1879,Z1879⟩,⟨(R u113 Z2552 113),(R Z7343 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z495,(R (R Z4081 u32 32) u96 96),Z495,Z495⟩,⟨Z1306,Z6006,Z1306,Z1306⟩,⟨Z2056,(R Z6828 u64 64),Z2056,Z2056⟩,⟨(R u120 Z2874 120),(R Z7452 u64 64),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3234 u64 64),(R Z7750 u118 118),(R u65 Z63 65)⟩,⟨(R Z749 u16 16),(R (R Z4905 u78 78) u84 84),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z6256 u16 16),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u43 Z2247 43),Z6998,(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨(R u65 Z239 65),Z3503,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1000,(R (R Z5212 u32 32) u96 96),Z1000,Z1000⟩,⟨Z1754,Z6452,Z1754,Z1754⟩,⟨(R (R Z2459 u16 16) u64 64),Z7251,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R Z378 u16 16),Z3761,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u87 Z1183 87),(R (R Z5708 u32 32) u96 96),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u109 Z1918 109),(R Z6747 u64 64),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2614 113),(R (R Z7361 u16 16) u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u43 Z525 43),(R Z4312 u84 84),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1322,Z6053,Z1322,Z1322⟩,⟨Z2086,(R Z6862 u64 64),Z2086,Z2086⟩,⟨(R u49 Z2911 49),(R Z7511 u64 64),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3321,(R (R Z7850 u64 64) u118 118),(R u65 Z115 65)⟩,⟨(R (R Z827 u78 78) u96 96),(R (R Z5002 u32 32) u96 96),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1506,Z6300,Z1506,Z1506⟩,⟨(R u45 Z2306 45),(R Z7054 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z283,Z3559,Z283,Z283⟩,⟨(R Z1068 u23 23),(R Z5352 u84 84),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1784,Z6514,Z1784,Z1784⟩,⟨(R u49 Z2499 49),(R Z7307 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z397,Z3817,Z397,Z397⟩,⟨(R u87 Z1199 87),(R (R Z5768 u32 32) u96 96),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z1969,(R (R Z6778 u16 16) u64 64),Z1969,Z1969⟩,⟨(R u49 Z2693 49),(R (R (R Z7394 u16 16) u64 64) u118 118),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z579,Z4524,Z579,Z579⟩,⟨(R Z1355 u94 94),Z6102,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6891,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u126 Z2989 126),(R Z7574 u118 118),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R u60 Z3077 60) u64 64),Z7646,(R u1 Z18 1)⟩,⟨Z611,Z4745,Z611,Z611⟩,⟨Z1391,(R Z6172 u16 16),Z1391,Z1391⟩,⟨(R u43 Z2214 43),Z6938,(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨Z165,Z3412,Z165,Z165⟩,⟨Z927,(R Z5095 u78 78),Z927,Z927⟩,⟨Z1584,Z6374,Z1584,Z1584⟩,⟨(R u109 Z2327 109),Z7131,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z330,Z3653,Z330,Z330⟩,⟨(R u30 Z1106 30),(R (R Z5466 u32 32) u96 96),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z1859,(R Z6638 u118 118),Z1859,Z1859⟩,⟨(R u49 Z2523 49),(R Z7330 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z471,Z3875,Z471,Z471⟩,⟨Z1283,Z5978,Z1283,Z1283⟩,⟨Z2021,Z6808,Z2021,Z2021⟩,⟨(R u120 Z2818 120),Z7427,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩⟩,⟨⟨⟨Z35,(R u126 Z3185 126),(R Z7681 u64 64),Z35⟩,⟨(R u109 Z660 109),Z4830,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1415,(R Z6220 u118 118),Z1415,Z1415⟩,⟨(R u107 Z2235 107),Z6972,(R u107 Z2235 107),(R u107 Z2235 107)⟩⟩,⟨⟨(R u1 Z200 1),Z3464,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z982,(R (R (R Z5151 u32 32) u78 78) u96 96),Z982,Z982⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6422,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7186 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z356,Z3716,Z356,Z356⟩,⟨(R Z1144 u118 118),(R (R Z5609 u32 32) u96 96),(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨Z1883,Z6721,Z1883,Z1883⟩,⟨(R Z2574 u118 118),(R Z7348 u16 16),(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨Z505,(R Z4124 u78 78),Z505,Z505⟩,⟨Z1310,(R Z6014 u118 118),Z1310,Z1310⟩,⟨Z2064,(R Z6835 u118 118),Z2064,Z2064⟩,⟨(R u120 Z2884 120),(R Z7473 u64 64),(R u120 Z2884 120),(R u120 Z2884 120)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3244,(R (R Z7765 u64 64) u118 118),(R u65 Z67 65)⟩,⟨Z753,(R (R (R Z4911 u32 32) u78 78) u96 96),Z753,Z753⟩,⟨(R u30 Z1467 30),(R Z6270 u16 16),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u43 Z2251 43),(R Z7012 u118 118),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z261,Z3519,Z261,Z261⟩,⟨Z1004,(R (R Z5258 u32 32) u96 96),Z1004,Z1004⟩,⟨Z1769,Z6466,Z1769,Z1769⟩,⟨Z2480,(R Z7294 u16 16),Z2480,Z2480⟩⟩,⟨⟨Z382,Z3765,Z382,Z382⟩,⟨(R u87 Z1187 87),(R (R Z5712 u32 32) u96 96),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u109 Z1931 109),(R Z6764 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2628,(R Z7375 u16 16),Z2628,Z2628⟩⟩,⟨⟨(R u43 Z532 43),(R (R Z4332 u32 32) u96 96),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1327,Z6062,Z1327,Z1327⟩,⟨Z2090,(R Z6868 u64 64),Z2090,Z2090⟩,⟨(R u113 Z2934 113),(R Z7527 u118 118),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3325,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5012 u32 32) u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1513 u94 94),Z6320,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2310 45),(R Z7058 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z292,Z3578,Z292,Z292⟩,⟨Z1076,(R Z5372 u84 84),Z1076,Z1076⟩,⟨(R u43 Z1802 43),Z6542,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2507 113),(R Z7313 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z402,Z3830,Z402,Z402⟩,⟨(R (R Z1222 u23 23) u32 32),(R (R Z5778 u32 32) u96 96),(R (R Z1222 u23 23) u32 32),(R (R Z1222 u23 23) u32 32)⟩,⟨Z1982,Z6783,Z1982,Z1982⟩,⟨(R u113 Z2725 113),Z7399,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4556 u32 32) u96 96),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1360,Z6114,Z1360,Z1360⟩,⟨Z2170,(R Z6917 u16 16),Z2170,Z2170⟩,⟨Z2999,(R Z7593 u118 118),Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u45 Z3119 45),Z7660,(R u65 Z22 65)⟩,⟨Z615,(R Z4760 u78 78),Z615,Z615⟩,⟨Z1397,Z6182,Z1397,Z1397⟩,⟨(R u43 Z2222 43),(R Z6945 u64 64),(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨Z178,Z3432,Z178,Z178⟩,⟨(R Z932 u84 84),(R Z5127 u78 78),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u87 Z1609 87),(R Z6386 u118 118),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u45 Z2331 45),(R Z7166 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u87 Z334 87),Z3672,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u30 Z1110 30),Z5473,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z1866,(R Z6674 u118 118),Z1866,Z1866⟩,⟨(R u49 Z2527 49),(R Z7335 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z477,Z3883,Z477,Z477⟩,⟨Z1290,Z5989,Z1290,Z1290⟩,⟨Z2046,(R Z6814 u118 118),Z2046,Z2046⟩,⟨(R u120 (R u87 Z2822 87) 120),(R Z7433 u64 64),(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u126 (R Z3207 u94 94) 126),(R Z7693 u118 118),(R u1 Z39 1)⟩,⟨(R u30 Z677 30),(R (R Z4860 u32 32) u96 96),(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u60 Z1422 60),(R Z6240 u16 16),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u107 Z2239 107),(R Z6978 u118 118),(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨(R u65 Z221 65),Z3489,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z992,(R Z5159 u78 78),Z992,Z992⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6432,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7196,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z363,Z3735,Z363,Z363⟩,⟨(R u87 Z1175 87),(R (R Z5616 u32 32) u96 96),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1887,(R Z6727 u118 118),Z1887,Z1887⟩,⟨(R u49 Z2588 49),(R (R Z7352 u16 16) u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z509,(R (R (R Z4152 u32 32) u78 78) u96 96),Z509,Z509⟩,⟨(R u30 Z1314 30),Z6032,(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R u120 Z2078 120),(R Z6844 u118 118),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u120 (R Z2888 u118 118) 120),(R Z7482 u64 64),(R u120 (R Z2888 u118 118) 120),(R u120 (R Z2888 u118 118) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3262,(R Z7807 u64 64),(R u65 Z71 65)⟩,⟨Z775,(R (R (R Z4942 u32 32) u84 84) u96 96),Z775,Z775⟩,⟨(R u30 Z1471 30),(R (R Z6278 u16 16) u118 118),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u107 Z2272 107),Z7022,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z268,Z3525,Z268,Z268⟩,⟨Z1008,(R (R Z5271 u32 32) u96 96),Z1008,Z1008⟩,⟨Z1774,Z6476,Z1774,Z1774⟩,⟨Z2484,(R Z7299 u16 16),Z2484,Z2484⟩⟩,⟨⟨Z388,Z3774,Z388,Z388⟩,⟨(R u87 Z1191 87),(R (R Z5754 u32 32) u96 96),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1950,(R Z6768 u16 16),Z1950,Z1950⟩,⟨(R u120 Z2660 120),(R (R Z7382 u16 16) u64 64),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4432 u32 32) u96 96),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1341,Z6078,Z1341,Z1341⟩,⟨(R u120 Z2094 120),Z6872,(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R u60 Z2949 60),(R Z7557 u118 118),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3341,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5016 u32 32) u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1517 u94 94),Z6332,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2314 109),(R Z7063 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R Z297 u78 78),Z3599,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1093,(R (R (R Z5376 u32 32) u84 84) u96 96),Z1093,Z1093⟩,⟨(R u107 Z1819 107),Z6552,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2511 113),(R Z7317 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z406,Z3847,Z406,Z406⟩,⟨(R u87 Z1230 87),Z5838,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z1991,(R Z6792 u64 64),Z1991,Z1991⟩,⟨(R Z2757 u56 56),Z7406,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z596,(R (R Z4562 u32 32) u96 96),Z596,Z596⟩,⟨Z1365,Z6124,Z1365,Z1365⟩,⟨Z2176,(R Z6921 u16 16),Z2176,Z2176⟩,⟨(R u107 Z3037 107),Z7613,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u126 (R u109 Z3137 109) 126),Z7668,(R u65 Z26 65)⟩,⟨(R u45 Z622 45),(R Z4790 u84 84),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1404,Z6194,Z1404,Z1404⟩,⟨(R u107 Z2226 107),(R Z6958 u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨(R Z188 u84 84),Z3437,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z957 u23 23),(R Z5137 u78 78),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u87 Z1613 87),(R Z6400 u64 64),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 Z2338 45),(R Z7175 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z341,Z3683,Z341,Z341⟩,⟨Z1114,Z5481,Z1114,Z1114⟩,⟨Z1875,(R Z6690 u118 118),Z1875,Z1875⟩,⟨(R u49 Z2531 49),(R (R Z7339 u16 16) u118 118),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z484,(R (R Z3934 u32 32) u96 96),Z484,Z484⟩,⟨Z1301,Z5998,Z1301,Z1301⟩,⟨Z2050,Z6823,Z2050,Z2050⟩,⟨(R u87 Z2833 87),Z7447,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3211,Z7741,(R u1 Z43 1)⟩,⟨Z724,(R (R Z4867 u32 32) u96 96),Z724,Z724⟩,⟨(R u60 Z1433 60),(R Z6248 u16 16),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u43 Z2243 43),Z6994,(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨(R u65 Z231 65),Z3496,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z996,(R Z5196 u84 84),Z996,Z996⟩,⟨Z1743,Z6442,Z1743,Z1743⟩,⟨Z2435,(R Z7234 u118 118),Z2435,Z2435⟩⟩,⟨⟨Z372,Z3756,Z372,Z372⟩,⟨(R u87 Z1179 87),(R (R Z5665 u32 32) u96 96),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u45 Z1892 45),Z6736,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2604 113),(R Z7357 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u43 Z516 43),(R (R (R Z4273 u32 32) u84 84) u96 96),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u30 Z1318 30),Z6044,(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2082,Z6856,Z2082,Z2082⟩,⟨(R u120 (R Z2892 u118 118) 120),Z7504,(R u120 (R Z2892 u118 118) 120),(R u120 (R Z2892 u118 118) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u120 Z3298 120),(R Z7822 u64 64),(R u1 Z91 1)⟩,⟨Z812,(R (R Z4992 u32 32) u96 96),Z812,Z812⟩,⟨(R u30 Z1475 30),(R (R Z6292 u16 16) u64 64),(R u30 Z1475 30),(R u30 Z1475 30)⟩,⟨(R Z2294 u124 124),(R Z7030 u64 64),(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z272,Z3550,Z272,Z272⟩,⟨(R Z1063 u23 23),(R Z5319 u84 84),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1779,Z6488,Z1779,Z1779⟩,⟨(R u49 Z2491 49),(R (R Z7303 u16 16) u118 118),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z393,Z3811,Z393,Z393⟩,⟨(R u87 Z1195 87),(R (R Z5761 u32 32) u96 96),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z1961,(R Z6774 u16 16),Z1961,Z1961⟩,⟨(R u49 Z2682 49),(R (R Z7387 u16 16) u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4514 u32 32) u96 96),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1348,(R Z6088 u118 118),Z1348,Z1348⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6877 u64 64),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2971 u62 62),Z7568,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩,⟨⟨⟨Z154,Z3372,Z154,Z154⟩,⟨Z894,(R (R (R Z5063 u32 32) u78 78) u96 96),Z894,Z894⟩,⟨(R u30 Z1527 30),(R Z6345 u64 64),(R u30 Z1527 30),(R u30 Z1527 30)⟩,⟨(R u109 Z2319 109),Z7069,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z304,Z3620,Z304,Z304⟩,⟨Z1098,(R Z5402 u84 84),Z1098,Z1098⟩,⟨Z1833,Z6564,Z1833,Z1833⟩,⟨(R u113 Z2515 113),(R Z7321 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3859,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1254,Z5954,Z1254,Z1254⟩,⟨(R Z1995 u118 118),Z6796,(R Z1995 u118 118),(R Z1995 u118 118)⟩,⟨Z2787,Z7413,Z2787,Z2787⟩⟩,⟨⟨Z603,(R (R Z4569 u32 32) u96 96),Z603,Z603⟩,⟨Z1382,Z6145,Z1382,Z1382⟩,⟨Z2201,(R Z6926 u16 16),Z2201,Z2201⟩,⟨(R u107 Z3045 107),(R Z7619 u118 118),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38376 ok38376)
