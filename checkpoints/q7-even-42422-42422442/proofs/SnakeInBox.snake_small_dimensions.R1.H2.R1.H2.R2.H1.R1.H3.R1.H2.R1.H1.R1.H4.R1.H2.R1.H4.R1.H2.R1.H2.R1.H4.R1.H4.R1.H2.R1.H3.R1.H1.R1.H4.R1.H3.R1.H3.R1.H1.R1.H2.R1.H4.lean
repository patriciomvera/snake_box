import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s21250 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864791188308672536) (lf 57349) (lf 57349)) (node (lf 3825655833) (lf 122606687879206) (lf 3825655833) (lf 3825655833)) (lf 942181) (lf 3178765)) (node (node (lf 3288457225) (lf 9371765731446508404766) (lf 3288457225) (lf 3288457225)) (node (lf 1663171) (lf 855771899257929736) (lf 1663171) (lf 1663171)) (lf 1117024664621465800) (lf 3391829)) (node (node (lf 6778298373) (lf 123156845822036) (lf 6778298373) (lf 6778298373)) (node (lf 100948774286038799349235726) (lf 1071964474192019524) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16175194349) (lf 107214597963800)) (node (node (lf 16040468623) (lf 139651802185806) (lf 16040468623) (lf 16040468623)) (lf 1728663) (lf 8389615723) (lf 107215269298240))) (node (node (node (lf 9597689991) (lf 16643981336) (lf 9597689991) (lf 9597689991)) (node (lf 21207416893) (lf 1044957720103157796) (lf 21207416893) (lf 21207416893)) (lf 1990819) (lf 3490079)) (node (node (lf 2080563207) (lf 9150503881753393463326) (lf 2080563207) (lf 2080563207)) (node (lf 6912860231) (lf 7674638242969750470664) (lf 6912860231) (lf 6912860231)) (lf 13429788193594314408036) (lf 3514795)) (node (node (lf 7046832167) (lf 123157516910646) (lf 7046832167) (lf 7046832167)) (node (lf 5436465225) (lf 8707718983484380266544) (lf 5436465225) (lf 5436465225)) (lf 9224480056519836713138) (lf 900827138461597726)) (node (node (lf 1450033) (lf 9150485886046581620800) (lf 1450033) (lf 1450033)) (lf 8120901657) (lf 16980549869) (lf 1135017068199903304))) (node (node (node (lf 1638537) (lf 113255335444504) (lf 1638537) (lf 1638537)) (node (lf 1432213955031851062) (lf 1099000916034355242) (lf 1432213955031851062) (lf 1432213955031851062)) (lf 16443613413) (lf 3227955)) (node (node (lf 10671579275) (lf 12215222326) (lf 10671579275) (lf 10671579275)) (node (lf 128107132035269) (lf 720654015100207116) (lf 128107132035269) (lf 128107132035269)) (lf 9298240007368015970476) (lf 3482023)) (node (node (lf 163830118498314) (lf 9372026953419035902006) (lf 163830118498314) (lf 163830118498314)) (lf 132505178595533) (lf 2023543) (lf 12214362166)) (node (node (lf 1515699) (lf 9298086866831360507980) (lf 1515699) (lf 1515699)) (lf 1826971) (lf 17114800369) (lf 1117015863829921888))) (node (node (node (lf 1171471) (lf 1144052852273938456) (lf 1171471) (lf 1171471)) (node (lf 1441187619047702576) (lf 1044957721713770556) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 1908841) (lf 3227973)) (node (node (lf 8191210140627843104910) (lf 16644407416) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 13893197963) (lf 7674674275065304383502) (lf 13893197963) (lf 13893197963)) (lf 17114718443) (lf 3375485)) (node (node (lf 130304812916909) (lf 131954818023496) (lf 130304812916909) (lf 130304812916909)) (lf 12544200349672429731908) (lf 66528306077753) (lf 15033983072)) (node (node (lf 93694038668630720082395158) (lf 1004407179635572744) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 778271) (lf 1144052860462170336) (lf 1008893184392282136)))) (node (node (node (node (lf 77978150488493595035746308) (lf 100061195714584) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8120705081) (lf 122607895838776) (lf 8120705081) (lf 8120705081)) (lf 106994141370981130044981282) (lf 3457297)) (node (node (lf 5435924489) (lf 10603888670) (lf 5435924489) (lf 5435924489)) (node (lf 55531042086981) (lf 1062937482117349384) (lf 55531042086981) (lf 55531042086981)) (lf 7315742763) (lf 3539285)) (node (node (lf 1368103) (lf 1117015864433901664) (lf 1368103) (lf 1368103)) (node (lf 131405666967755) (lf 1099008062188847212) (lf 131405666967755) (lf 131405666967755)) (lf 16175177961) (lf 1597464)) (node (node (lf 16040583339) (lf 16912449620) (lf 16040583339) (lf 16040583339)) (lf 1630359) (lf 17114816755) (lf 1116999922857476160))) (node (node (node (lf 11208351879) (lf 1080969471201902616) (lf 11208351879) (lf 11208351879)) (node (lf 12953559213) (lf 1004399485067329574) (lf 12953559213) (lf 12953559213)) (lf 7315726437) (lf 3227941)) (node (node (lf 12282159239) (lf 8855364983772758523934) (lf 12282159239) (lf 12282159239)) (node (lf 13490512007) (lf 7010591485112017682440) (lf 13490512007) (lf 13490512007)) (lf 139104127639757) (lf 3228003)) (node (node (lf 3825606693) (lf 139650191573046) (lf 3825606693) (lf 3825606693)) (node (lf 53331750395977) (lf 8560226106682844512324) (lf 53331750395977) (lf 53331750395977)) (lf 68727329415253) (lf 1080971123556745246)) (node (node (lf 7583834161) (lf 9371864829330008408128) (lf 7583834161) (lf 7583834161)) (lf 136354476007624) (lf 14093884496544902398014) (lf 1080976073842098252))) (node (node (node (lf 2885804043) (lf 131948912214040) (lf 2885804043) (lf 2885804043)) (node (lf 17114341567) (lf 950367285326413872) (lf 17114341567) (lf 17114341567)) (lf 15369543845) (lf 3227961)) (node (node (lf 1319053) (lf 1008906383632629814) (lf 1319053) (lf 1319053)) (node (lf 8560262142083443769540) (lf 792721504743063564) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 62129856929871) (lf 3228021)) (node (node (lf 1342130965958639626) (lf 112163071557696) (lf 1342130965958639626) (lf 1342130965958639626)) (lf 123709085556937) (lf 8121147447) (lf 12886237248)) (node (node (lf 2007219) (lf 9372081008709192351820) (lf 2007219) (lf 2007219)) (lf 1663131) (lf 17114734785) (lf 1135039060579942512))) (node (node (node (lf 43432789794823) (lf 918828892587393054) (lf 43432789794823) (lf 43432789794823)) (node (lf 12953575609) (lf 1099005867393450088) (lf 12953575609) (lf 12953575609)) (lf 8121098345) (lf 3457353)) (node (node (lf 15100813471) (lf 109962706190408) (lf 15100813471) (lf 15100813471)) (node (lf 59928551661581) (lf 936845490254381104) (lf 59928551661581) (lf 59928551661581)) (lf 17114718415) (lf 3506557)) (node (node (lf 8707709976289488486564) (lf 113263388508236) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 729111) (lf 13872496543862660726840) (lf 16644333688)) (node (node (lf 105015642841255) (lf 1062972116733624328) (lf 105015642841255) (lf 105015642841255)) (lf 1826975) (lf 1144050660901912768) (lf 1144001175226662936)))) (node (node (node (node (lf 1597579) (lf 1144014369366392856) (lf 1597579) (lf 1597579)) (node (lf 12953526455) (lf 130856850292846) (lf 12953526455) (lf 12953526455)) (lf 1876163) (lf 3408153)) (node (node (lf 1225023082331226124) (lf 138549069316126) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 125907840344261) (lf 8560027915313891016712) (lf 125907840344261) (lf 125907840344261)) (lf 15906726091) (lf 3359067)) (node (node (lf 127005875298439) (lf 1144046258291196016) (lf 127005875298439) (lf 127005875298439)) (node (lf 8781650092566125265038) (lf 8560081973902582349860) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16175177905) (lf 136352529055768)) (node (node (lf 16040386703) (lf 138553498501216) (lf 16040386703) (lf 16040386703)) (lf 5973385289) (lf 68727732084797) (lf 1144021520621748288))) (node (node (node (lf 1677795335) (lf 1008916274136809496) (lf 1677795335) (lf 1677795335)) (node (lf 16980091053) (lf 1044957720237375526) (lf 16980091053) (lf 16980091053)) (lf 7315693605) (lf 3457321)) (node (node (lf 10330573028832560988168) (lf 1134993975838146590) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 57729259987013) (lf 7231979435594699227144) (lf 57729259987013) (lf 57729259987013)) (lf 139104396091565) (lf 3260781)) (node (node (lf 7046897701) (lf 9150503894947532996662) (lf 7046897701) (lf 7046897701)) (lf 6510223437) (lf 68727329300565) (lf 1409187)) (node (node (lf 132504104607917) (lf 1116998268757901376) (lf 132504104607917) (lf 132504104607917)) (lf 680011) (lf 17114816759) (lf 1135019269370642508))) (node (node (node (lf 1155085) (lf 1080987063388209176) (lf 1155085) (lf 1155085)) (node (lf 17114325151) (lf 1071979318672736304) (lf 17114325151) (lf 17114325151)) (lf 7047274535) (lf 3244351)) (node (node (lf 1302559) (lf 1144014372453990454) (lf 1302559) (lf 1302559)) (node (lf 8560262142083443769480) (lf 7674638245168773726220) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 69826438324303) (lf 3408249)) (node (node (lf 130304007577771) (lf 131954281152576) (lf 130304007577771) (lf 130304007577771)) (lf 1080978823360118984) (lf 16712130743) (lf 13423108168)) (node (node (lf 2007225) (lf 1135043453861691476) (lf 2007225) (lf 2007225)) (lf 6510321741) (lf 16980582593) (lf 94568603435032))) (node (node (node (lf 10671480967) (lf 1080958479173025822) (lf 10671480967) (lf 10671480967)) (node (lf 12953526449) (lf 6789032397843495747592) (lf 12953526449) (lf 12953526449)) (lf 136904835915977) (lf 3440973)) (node (node (lf 319523) (lf 112161729445964) (lf 319523) (lf 319523)) (node (lf 130305886822541) (lf 855785095008075832) (lf 130305886822541) (lf 130305886822541)) (lf 62129856946257) (lf 3408255)) (node (node (lf 12819243179) (lf 136353133035596) (lf 12819243179) (lf 12819243179)) (lf 974871) (lf 16712114393) (lf 16913031292)) (node (node (lf 9076653869361651925142) (lf 1004393985764278284) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1585320401457348696) (lf 3252619) (lf 113261241024536)))) (node (node (node (node (lf 4630618117) (lf 13825064984) (lf 4630618117) (lf 4630618117)) (node (lf 136352328261814) (lf 1004403882979688484) (lf 136352328261814) (lf 136352328261814)) (lf 1892515) (lf 3522841)) (node (node (lf 2080579607) (lf 9150485867354883948574) (lf 2080579607) (lf 2080579607)) (node (lf 125358017388738) (lf 8560036922513145774088) (lf 125358017388738) (lf 125358017388738)) (lf 62129722712141) (lf 3408225)) (node (node (lf 2617548809) (lf 109963377180726) (lf 2617548809) (lf 2617548809)) (node (lf 53331750412365) (lf 8560118003799113007142) (lf 53331750412365) (lf 53331750412365)) (lf 8892402629997261095088) (lf 94568603738142)) (node (node (lf 1071953479747289230) (lf 139654083887216) (lf 1071953479747289230) (lf 1071953479747289230)) (lf 8120967257) (lf 14020088513050138345532) (lf 1008916280780783688))) (node (node (node (lf 598025) (lf 1080976068271767576) (lf 598025) (lf 598025)) (node (lf 35738356211743) (lf 1004403883382341674) (lf 35738356211743) (lf 35738356211743)) (lf 15906709733) (lf 3260715)) (node (node (lf 2080595987) (lf 9150666011339979096094) (lf 2080595987) (lf 2080595987)) (node (lf 99135754527527676485877768) (lf 8560226073697495678984) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 130307497500845) (lf 3285391)) (node (node (lf 7046832137) (lf 1080963973643927606) (lf 7046832137) (lf 7046832137)) (lf 7583965257) (lf 16980582645) (lf 139649520787582)) (node (node (lf 1378164161762451490) (lf 8265060189303468556360) (lf 1378164161762451490) (lf 1378164161762451490)) (lf 1007643) (lf 17114833145) (lf 136350381572180))) (node (node (node (lf 11610988683) (lf 1117024657037197336) (lf 11610988683) (lf 11610988683)) (node (lf 35738356260913) (lf 1004410481391730744) (lf 35738356260913) (lf 35738356260913)) (lf 15638257863) (lf 3440961)) (node (node (lf 10551960982613777399822) (lf 13825835086) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 7181295691) (lf 792721504877281294) (lf 7181295691) (lf 7181295691)) (lf 16175194343) (lf 3506553)) (node (node (lf 103915728511141) (lf 112163608428616) (lf 103915728511141) (lf 103915728511141)) (lf 696403) (lf 17114783927) (lf 13826023502)) (node (node (lf 1098981675520901284) (lf 1004396184519131144) (lf 1098981675520901284) (lf 1098981675520901284)) (lf 8389369933) (lf 16712081633) (lf 900806791724777496))) (node (node (node (lf 927828394254614662) (lf 100066161770526) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1597507) (lf 7674485120582419595272) (lf 1597507) (lf 1597507)) (lf 9150666052579048063176) (lf 3440975)) (node (node (lf 1368227) (lf 1135019267827138636) (lf 1368227) (lf 1368227)) (node (lf 1062962225558880396) (lf 936852087324147772) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 13577312605488510795824) (lf 3539327)) (node (node (lf 11879637135) (lf 123159127523406) (lf 11879637135) (lf 11879637135)) (lf 2023641) (lf 9187586568371679461560) (lf 17047249022)) (node (node (lf 1515577) (lf 122606285078542) (lf 1515577) (lf 1515577)) (lf 15101206689) (lf 3326211) (lf 136350985551896))))) (node (node (node (node (node (lf 155653) (lf 900819985864507416) (lf 155653) (lf 155653)) (node (lf 8120639543) (lf 122606956314666) (lf 8120639543) (lf 8120639543)) (lf 876647) (lf 3244301)) (node (node (lf 5435940873) (lf 105563719991326) (lf 5435940873) (lf 5435940873)) (node (lf 1613893) (lf 882793497022201864) (lf 1613893) (lf 1613893)) (lf 1117024664621449416) (lf 3424597)) (node (node (lf 1315106069256880132) (lf 136350985551956) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 100949364644900102929465358) (lf 1044949473497514064) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16175194345) (lf 286744)) (node (node (lf 12819194023) (lf 15033172052) (lf 12819194023) (lf 12819194023)) (lf 1827015) (lf 8523833459) (lf 1008913531800387648))) (node (node (node (lf 10134560903) (lf 16912449560) (lf 10134560903) (lf 10134560903)) (node (lf 173731159212093) (lf 1062972118612672548) (lf 173731159212093) (lf 173731159212093)) (lf 1597603) (lf 3522847)) (node (node (lf 3691241495) (lf 9298077834343338311710) (lf 3691241495) (lf 3691241495)) (node (lf 5302181895) (lf 8560081958509419560968) (lf 5302181895) (lf 5302181895)) (lf 13429788191944845590604) (lf 3539297)) (node (node (lf 3825524745) (lf 131953610063926) (lf 3825524745) (lf 3825524745)) (node (lf 62128917192783) (lf 8560226095687728234544) (lf 62128917192783) (lf 62128917192783)) (lf 2007157) (lf 918841536971112478)) (node (node (lf 532529) (lf 9298059838636526469184) (lf 532529) (lf 532529)) (lf 15101272265) (lf 1139548161054703804) (lf 1135017070347386952))) (node (node (node (lf 1138699) (lf 1117005965339246616) (lf 1138699) (lf 1138699)) (node (lf 12953575607) (lf 1004403883784994864) (lf 12953575607) (lf 12953575607)) (lf 15906676933) (lf 3277107)) (node (node (lf 1319067) (lf 900819992575541302) (lf 1319067) (lf 1319067)) (node (lf 128107668906181) (lf 6493893502061884063756) (lf 128107668906181) (lf 128107668906181)) (lf 9298240007367613317292) (lf 3506545)) (node (node (lf 163834346430498) (lf 9372062982216054931510) (lf 163834346430498) (lf 163834346430498)) (lf 123709085573321) (lf 8121147507) (lf 13087719478)) (node (node (lf 16443187379) (lf 9298239989218691383372) (lf 16443187379) (lf 16443187379)) (lf 1728715) (lf 17114800353) (lf 1117015865977405536))) (node (node (node (lf 2080497671) (lf 819749700785061918) (lf 2080497671) (lf 2080497671)) (node (lf 1441187619047669808) (lf 1044957721847988286) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 66528037642343) (lf 3260741)) (node (node (lf 8191210140627843072142) (lf 16912842876) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8634004080183119200394) (lf 8707800029585975410702) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 140203773452495) (lf 3391869)) (node (node (lf 130304007577741) (lf 136352864600136) (lf 130304007577741) (lf 130304007577741)) (lf 12544308438262711230546) (lf 13872496543863466164312) (lf 16107462768)) (node (node (lf 93696104730989123407855654) (lf 950373879711924232) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1843423) (lf 1144052860462170304) (lf 1080950779503951896)))) (node (node (node (node (lf 1138823) (lf 1080963973643681816) (lf 1138823) (lf 1138823)) (node (lf 66524816023577) (lf 122608164274236) (lf 66524816023577) (lf 66524816023577)) (lf 1892581) (lf 3490065)) (node (node (lf 5436219405) (lf 123155906297886) (lf 5436219405) (lf 5436219405)) (node (lf 46734412128261) (lf 6125057697579801018376) (lf 46734412128261) (lf 46734412128261)) (lf 7449960491) (lf 3359063)) (node (node (lf 10847144912192639614982) (lf 1135030262943416416) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8781650092566125297862) (lf 1099009161700474990) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 132507057856721) (lf 109962102112280)) (node (node (lf 16040419471) (lf 17046683732) (lf 16040419471) (lf 16040419471)) (lf 2023575) (lf 17114816747) (lf 1135012670153392192))) (node (node (node (lf 11208417415) (lf 1116998268757737496) (lf 11208417415) (lf 11208417415)) (node (lf 139101174472877) (lf 1004403883113906214) (lf 139101174472877) (lf 139101174472877)) (lf 7047258149) (lf 3162407)) (node (node (lf 1261038683667218440) (lf 9150512888952648220702) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 15503843527) (lf 7674674271766769500168) (lf 15503843527) (lf 15503843527)) (lf 139104127639725) (lf 3309923)) (node (node (lf 3288637449) (lf 9150449851752004452406) (lf 3288637449) (lf 3288637449)) (lf 62127843418185) (lf 68727597867109) (lf 1134996726899245086)) (node (node (lf 12953460909) (lf 9150512907644345892928) (lf 12953460909) (lf 12953460909)) (lf 761931) (lf 14093884496544365527102) (lf 1117004868713644108))) (node (node (node (lf 9597722763) (lf 136347495596056) (lf 9597722763) (lf 9597722763)) (node (lf 12819292319) (lf 1004410480854859824) (lf 12819292319) (lf 12819292319)) (lf 9003074085041038983332) (lf 3178813)) (node (node (lf 12684894349) (lf 1080963977670688822) (lf 12684894349) (lf 12684894349)) (node (lf 7969930299079227113608) (lf 828750301762093068) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 69826572574823) (lf 3277173)) (node (node (lf 11611234443) (lf 113262583201856) (lf 11611234443) (lf 11611234443)) (lf 132505178579145) (lf 8523800691) (lf 12885450816)) (node (node (lf 1548473) (lf 1117005965339295822) (lf 1548473) (lf 1548473)) (lf 2056347) (lf 17114603713) (lf 1144046259834699888))) (node (node (node (lf 10671480971) (lf 927836091842150430) (lf 10671480971) (lf 10671480971)) (node (lf 12953575585) (lf 5239505895649074839560) (lf 12953575585) (lf 12953575585)) (lf 7584161865) (lf 3539273)) (node (node (lf 15101075617) (lf 1135017068803883080) (lf 15101075617) (lf 15101075617)) (node (lf 100344827939109294114947140) (lf 1044931881311469616) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 9372026984762366017742) (lf 3539325)) (node (node (lf 8707709976289488486540) (lf 13690896460) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 778263) (lf 13872496542763149099064) (lf 16643981379)) (node (node (lf 100617327796375) (lf 1099000913752653832) (lf 100617327796375) (lf 100617327796375)) (lf 1843297) (lf 1135043461647171776) (lf 100067101294616)))) (node (node (node (node (lf 106663500660870) (lf 12885426200) (lf 106663500660870) (lf 106663500660870)) (node (lf 16711622839) (lf 134155385176180) (lf 16711622839) (lf 16711622839)) (lf 1876131) (lf 3424537)) (node (node (lf 1225023082331226120) (lf 139648580960286) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 112163609419970) (lf 6494001586253917896712) (lf 112163609419970) (lf 112163609419970)) (lf 15906726059) (lf 3391835)) (node (node (lf 1035927981061849222) (lf 1135043457082949752) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8781650092016033906830) (lf 6789194543922755797030) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16175145169) (lf 138549404860440)) (node (node (lf 16040583311) (lf 139653010145376) (lf 16040583311) (lf 16040583311)) (lf 8120901717) (lf 68727329366077) (lf 918844288233209928))) (node (node (node (lf 1677795333) (lf 1117002666804314136) (lf 1677795333) (lf 1677795333)) (node (lf 2072765) (lf 1062972118746890278) (lf 2072765) (lf 2072765)) (lf 7852564549) (lf 3162411)) (node (node (lf 10330573028832560988168) (lf 1144001175227105310) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 57729796874309) (lf 7674701293364533772296) (lf 57729796874309) (lf 57729796874309)) (lf 132507057627309) (lf 3342701)) (node (node (lf 7046733833) (lf 9298077847537477845046) (lf 7046733833) (lf 7046733833)) (lf 7583965261) (lf 13724936103172250681444) (lf 1597612)) (node (node (lf 131954281685164) (lf 1135012667535818816) (lf 131954281685164) (lf 131954281685164)) (lf 679963) (lf 17114816751) (lf 1144026468625399884))) (node (node (node (lf 5167489035) (lf 1117015860944044056) (lf 5167489035) (lf 5167489035)) (node (lf 1144019871287656606) (lf 1099000916437008432) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 7449927719) (lf 3350935)) (node (node (lf 34636696870927) (lf 12886310976) (lf 34636696870927) (lf 34636696870927)) (node (lf 8560262142083443753096) (lf 7010591487311040937996) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 69826438291535) (lf 3424633)) (node (node (lf 95119232770189) (lf 136352327729216) (lf 95119232770189) (lf 95119232770189)) (lf 1080987069898670284) (lf 17114783987) (lf 13422362691)) (node (node (lf 1548453) (lf 122606285029384) (lf 1548453) (lf 1548453)) (lf 8389402717) (lf 16980517089) (lf 819741997224149016))) (node (node (node (lf 113810124955783) (lf 1116987276192055326) (lf 113810124955783) (lf 113810124955783)) (node (lf 12953526433) (lf 7674476113383164837896) (lf 12953526433) (lf 12953526433)) (lf 132506789388489) (lf 3457357)) (node (node (lf 352291) (lf 1008918478260535372) (lf 352291) (lf 352291)) (node (lf 1062963875027697860) (lf 1044936279357980728) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 62129856946225) (lf 3441023)) (node (node (lf 11879669903) (lf 138552156323916) (lf 11879669903) (lf 11879669903)) (lf 103367511432038938879508502) (lf 136905641238713) (lf 17046683683)) (node (node (lf 9076626847213796245654) (lf 1004399483322499084) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1585320401457348688) (lf 3260675) (lf 11543412760)))) (node (node (node (node (lf 4630814725) (lf 688152) (lf 4630814725) (lf 4630814725)) (node (lf 1548349) (lf 1004406082002976804) (lf 1548349) (lf 1548349)) (lf 1990891) (lf 3359007)) (node (node (lf 1677910023) (lf 9298059819944828796958) (lf 1677910023) (lf 1677910023)) (node (lf 1630279) (lf 7674611221371986198536) (lf 1630279) (lf 1630279)) (lf 68727060930661) (lf 3440993)) (node (node (lf 7046750245) (lf 112162400469046) (lf 7046750245) (lf 7046750245)) (node (lf 62127843434573) (lf 7674674293757002055728) (lf 62127843434573) (lf 62127843434573)) (lf 7852679219) (lf 13087522846)) (node (node (lf 1071961176731369614) (lf 138555109113976) (lf 1071961176731369614) (lf 1071961176731369614)) (lf 6510288921) (lf 16980599021) (lf 1080973874818842696))) (node (node (node (lf 4899151881) (lf 1117004865827602456) (lf 4899151881) (lf 4899151881)) (node (lf 69823350956087) (lf 1004407181917274154) (lf 69823350956087) (lf 69823350956087)) (lf 16443580645) (lf 3326251)) (node (node (lf 2080595979) (lf 9298239963929923944478) (lf 2080595979) (lf 2080595979)) (node (lf 99135754527527676485861384) (lf 8707800026287440527368) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 139104127393965) (lf 3375473)) (node (node (lf 7046897673) (lf 1144014369366638646) (lf 7046897673) (lf 7046897673)) (lf 7584096337) (lf 16712114405) (lf 139651064365182)) (node (node (lf 1378164161560985618) (lf 1080973869248577608) (lf 1378164161560985618) (lf 1378164161560985618)) (lf 104576584825608356753915930) (lf 17114833137) (lf 138551552344148))) (node (node (node (lf 13758472331) (lf 1144046255204073496) (lf 13758472331) (lf 13758472331)) (node (lf 35738356228145) (lf 1044957721445335096) (lf 35738356228145) (lf 35738356228145)) (lf 15638257831) (lf 3506497)) (node (node (lf 10551960982613777367054) (lf 1409108) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 13893214411) (lf 936836692953399310) (lf 13893214411) (lf 13893214411)) (lf 140203907735759) (lf 3539321)) (node (node (lf 97318390243469) (lf 113263120072776) (lf 97318390243469) (lf 97318390243469)) (lf 1728707) (lf 16577781943) (lf 1335380)) (node (node (lf 1499191) (lf 1004399483054063624) (lf 1499191) (lf 1499191)) (lf 794719) (lf 16712081601) (lf 918821190502694936))) (node (node (node (lf 1006739465) (lf 7084369466302363254814) (lf 1006739465) (lf 1006739465)) (node (lf 565315) (lf 792721504474628104) (lf 565315) (lf 565315)) (lf 1117024664621465828) (lf 3457359)) (node (node (lf 1400995) (lf 1144026467081896012) (lf 1400995) (lf 1400995)) (node (lf 1062963875027648652) (lf 936856485370658884) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 13577312605488242360368) (lf 138551552344099)) (node (node (lf 16040468647) (lf 131955220676686) (lf 16040468647) (lf 16040468647)) (lf 1777815) (lf 2056315) (lf 900827140743299136)) (node (node (lf 4362543159) (lf 1004392886386851854) (lf 4362543159) (lf 4362543159)) (lf 1013431976446263456) (lf 3482023) (lf 138550008840216))))) (node (node (node (node (node (lf 548869) (lf 918834384642424856) (lf 548869) (lf 548869)) (node (lf 66524279136281) (lf 122607358967856) (lf 66524279136281) (lf 66524279136281)) (lf 942183) (lf 3375377)) (node (node (lf 5436219407) (lf 109961766567966) (lf 5436219407) (lf 5436219407)) (node (lf 46734412161093) (lf 936836692550746120) (lf 46734412161093) (lf 46734412161093)) (lf 1925227) (lf 3473749)) (node (node (lf 15369347237) (lf 138550008840276) (lf 15369347237) (lf 15369347237)) (node (lf 100949364644900102929432590) (lf 1098992669026058320) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 132507192074417) (lf 1335320)) (node (node (lf 11476983951) (lf 16107044948) (lf 11476983951) (lf 11476983951)) (lf 2023647) (lf 17114833147) (lf 1080971125838446656))) (node (node (node (lf 11208302727) (lf 17046683672) (lf 11208302727) (lf 11208302727)) (node (lf 12953559213) (lf 1099000915631702052) (lf 12953559213) (lf 12953559213)) (lf 8929278100447367282850) (lf 3178789)) (node (node (lf 10671546503) (lf 9371864810638310735902) (lf 10671546503) (lf 10671546503)) (node (lf 13893181639) (lf 8707655911099364409352) (lf 13893181639) (lf 13893181639)) (lf 13429788193594314358860) (lf 3162467)) (node (node (lf 7046897703) (lf 136351656640566) (lf 7046897703) (lf 7046897703)) (node (lf 6510223439) (lf 8707800048277673082928) (lf 6510223439) (lf 6510223439)) (lf 68727597867123) (lf 107212987596830)) (node (node (lf 7583834161) (lf 9150503900445091135552) (lf 7583834161) (lf 7583834161)) (lf 16711950553) (lf 2089087) (lf 1144024269602144328))) (node (node (node (lf 1006739467) (lf 1144027563506122776) (lf 1006739467) (lf 1006739467)) (node (lf 106115691372703) (lf 1004406082808283184) (lf 106115691372703) (lf 106115691372703)) (lf 15906676901) (lf 3359031)) (node (node (lf 10805797005) (lf 918834391085056054) (lf 10805797005) (lf 10805797005)) (node (lf 128106595131529) (lf 6789041407241773760524) (lf 128106595131529) (lf 128106595131529)) (lf 1957999) (lf 3391859)) (node (node (lf 1342130965958639626) (lf 9372080996614564446262) (lf 1342130965958639626) (lf 1342130965958639626)) (lf 132505178595529) (lf 8523817079) (lf 878307492667850806)) (node (node (lf 1466533) (lf 9372026965513663807564) (lf 1466533) (lf 1466533)) (lf 2056403) (lf 17114800321) (lf 1117024659922944112))) (node (node (node (lf 5301854223) (lf 11544018974) (lf 5301854223) (lf 5301854223)) (node (lf 1441187618913452080) (lf 1062972120357503038) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 66528037642341) (lf 3342661)) (node (node (lf 8191210140077751713934) (lf 17047060606) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1679437) (lf 8781587005880947834894) (lf 1679437) (lf 1679437)) (lf 17114718439) (lf 3416479)) (node (node (lf 130303739076749) (lf 138551887888456) (lf 130303739076749) (lf 130303739076749)) (lf 729159) (lf 13872496543863466164280) (lf 16107724912)) (node (node (lf 93696104730989123407757334) (lf 1004417075240370184) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1827023) (lf 1144052860462039232) (lf 1116979577059786776)))) (node (node (node (node (lf 1335431) (lf 1116992771199516696) (lf 1335431) (lf 1335431)) (node (lf 8120639513) (lf 122608298491966) (lf 8120639513) (lf 8120639513)) (lf 1925349) (lf 3522833)) (node (node (lf 5436219401) (lf 131951999451166) (lf 5436219401) (lf 5436219401)) (node (lf 97926681079912863791333380) (lf 6493992579054663139336) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16040960235) (lf 3424599)) (node (node (lf 12282290311) (lf 1144037462198173792) (lf 12282290311) (lf 12282290311)) (node (lf 8191291231262545068174) (lf 6494001601647080685604) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 132507057856689) (lf 10939432984)) (node (node (lf 12819161231) (lf 131956428636256) (lf 12819161231) (lf 12819161231)) (lf 9076798002143725928598) (lf 1144052860663513322) (lf 1135014321366990912))) (node (node (node (lf 7305658333200028598407) (lf 918844280247222296) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16980123837) (lf 1004406082137194534) (lf 16980123837) (lf 16980123837)) (lf 7852630117) (lf 3211559)) (node (node (lf 1261056275853262856) (lf 1008893184392724510) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 13893165191) (lf 8560117987306438590472) (lf 13893165191) (lf 13893165191)) (lf 130307900154029) (lf 3178861)) (node (node (lf 7046832165) (lf 900819986669961270) (lf 7046832165) (lf 7046832165)) (lf 5436448841) (lf 68727597867093) (lf 1135014319085289502)) (node (node (lf 16174686381) (lf 9371873836529263165504) (lf 16174686381) (lf 16174686381)) (lf 1007709) (lf 14093884494345342271550) (lf 1117004870861127756))) (node (node (node (lf 11476787339) (lf 138546787287064) (lf 11476787339) (lf 11476787339)) (node (lf 17114325175) (lf 1044957720908464176) (lf 17114325175) (lf 17114325175)) (lf 1892455) (lf 3244349)) (node (node (lf 1548429) (lf 1116992774689718326) (lf 1548429) (lf 1548429)) (node (lf 8560226109437932765320) (lf 936836692819181580) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 62129856897103) (lf 3252619)) (node (node (lf 15772000427) (lf 12885590080) (lf 15772000427) (lf 15772000427)) (lf 132506252353741) (lf 8523800631) (lf 13087801408)) (node (node (lf 1515685) (lf 1117015860944044116) (lf 1515685) (lf 1515685)) (lf 1126021966727823514) (lf 16980582641) (lf 1135043458626453624))) (node (node (node (lf 113810124955787) (lf 94568603877406) (lf 113810124955787) (lf 113810124955787)) (node (lf 12953559217) (lf 720652915320127496) (lf 12953559217) (lf 12953559217)) (lf 8121032777) (lf 3375437)) (node (node (lf 123158188531870) (lf 1144024268058640456) (lf 123158188531870) (lf 123158188531870)) (node (lf 100344237589254090412032012) (lf 1062946279820984368) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1974385) (lf 3359103)) (node (node (lf 8707709976289488437388) (lf 123158993305676) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 974919) (lf 136905775554793) (lf 16644595832)) (node (node (lf 7010591510958326464662) (lf 122606285062156) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 12986944728738600517712) (lf 3187075) (lf 1409048)))) (node (node (node (node (lf 4630585349) (lf 13422362648) (lf 4630585349) (lf 4630585349)) (node (lf 136902151184567) (lf 1004393987374891044) (lf 136902151184567) (lf 136902151184567)) (lf 1990887) (lf 3473689)) (node (node (lf 1225023082331209736) (lf 900806792530427934) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 1026932878649893058) (lf 6789149491433807593480) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 9224444023324234301610) (lf 3318163)) (node (node (lf 3288653861) (lf 1144050656337707128) (lf 3288653861) (lf 3288653861)) (node (lf 1712209) (lf 8560081975002093977638) (lf 1712209) (lf 1712209)) (lf 16175145137) (lf 139648916504600)) (node (node (lf 855780697633505422) (lf 136355548954736) (lf 855780697633505422) (lf 855780697633505422)) (lf 5973385241) (lf 14020088513050675347548) (lf 109962102210632))) (node (node (node (lf 204809) (lf 1144024264971190296) (lf 204809) (lf 204809)) (node (lf 16980091053) (lf 1099000915765919782) (lf 16980091053) (lf 16980091053)) (lf 7852564517) (lf 3195179)) (node (node (lf 1261056277933662216) (lf 9150593953745941037086) (lf 1261056277933662216) (lf 1261056277933662216)) (node (lf 99135754527527676485877828) (lf 8560145008904202862600) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 139104127590605) (lf 3211631)) (node (node (lf 3825606665) (lf 9371864823832450269238) (lf 3825606665) (lf 3825606665)) (lf 62128917192777) (lf 16712114419) (lf 131952939393136)) (node (node (lf 1466419) (lf 9298276011418640646208) (lf 1466419) (lf 1466419)) (lf 1007691) (lf 140204578824383) (lf 123158389325908))) (node (node (node (lf 5167489029) (lf 1135030259721961496) (lf 5167489029) (lf 5167489029)) (node (lf 1581121) (lf 1004406083345154104) (lf 1581121) (lf 1581121)) (lf 16040927463) (lf 3375425)) (node (node (lf 10551960965571011592206) (lf 13423181896) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1663051) (lf 7674674273965792755724) (lf 1663051) (lf 1663051)) (lf 13503584176538450182222) (lf 3449251)) (node (node (lf 130303739125925) (lf 138551351017536) (lf 130303739125925) (lf 130303739125925)) (lf 1080987069898670280) (lf 16577880247) (lf 13423370312)) (node (node (lf 2007229) (lf 1004392885984198664) (lf 2007229) (lf 2007229)) (lf 6241820749) (lf 16980517057) (lf 10603446296))) (node (node (node (lf 13892706439) (lf 1135001674701570078) (lf 13892706439) (lf 13892706439)) (node (lf 12953460897) (lf 720654014831771656) (lf 12953460897) (lf 12953460897)) (lf 136904835899593) (lf 3490125)) (node (node (lf 417827) (lf 1080976072298594380) (lf 417827) (lf 417827)) (node (lf 936861435992506508) (lf 1062950677867495480) (lf 936861435992506508) (lf 936861435992506508)) (lf 62129722695729) (lf 3473791)) (node (node (lf 16040468651) (lf 139651667968076) (lf 16040468651) (lf 16040468651)) (lf 1827033) (lf 16712016057) (lf 17046986878)) (node (node (lf 9076653869361651826838) (lf 1004403881369075724) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1585320401457315920) (lf 3285391) (lf 123156845821976)))) (node (node (node (node (lf 1006706695) (lf 15033171992) (lf 1006706695) (lf 1006706695)) (node (lf 21206925373) (lf 1004407181514620964) (lf 21206925373) (lf 21206925373)) (lf 1925315) (lf 3440927)) (node (node (lf 3691192343) (lf 9371846796239801221150) (lf 3691192343) (lf 3691192343)) (node (lf 5302198343) (lf 6789194527430081380360) (lf 5302198343) (lf 5302198343)) (lf 68727060930637) (lf 3473761)) (node (node (lf 3825606695) (lf 113261912113206) (lf 3825606695) (lf 3825606695)) (node (lf 5436465229) (lf 8560118009296671146032) (lf 5436465229) (lf 5436465229)) (lf 111830139851395719213236274) (lf 878307491057238046)) (node (node (lf 1071961176731336846) (lf 139654620758136) (lf 1071961176731336846) (lf 1071961176731336846)) (lf 8120901705) (lf 16980598973) (lf 1117002669690388552))) (node (node (node (lf 1122438) (lf 1135019264605519896) (lf 1122438) (lf 1122438)) (node (lf 69823350956063) (lf 1044957720505810986) (lf 69823350956063) (lf 69823350956063)) (lf 15638241477) (lf 3162419)) (node (node (lf 1302683) (lf 9372026940224896368670) (lf 1302683) (lf 1302683)) (node (lf 128106595147973) (lf 8781587002582412951560) (lf 128106595147973) (lf 128106595147973)) (lf 9298240007368016167116) (lf 3441009)) (node (node (lf 10920940896786848202760) (lf 9298167919530025418806) (lf 10920940896786848202760) (lf 10920940896786848202760)) (lf 114912858317001) (lf 16980549861) (lf 12214255651)) (node (node (lf 16308953267) (lf 1117002666804412488) (lf 16308953267) (lf 16308953267)) (lf 1827019) (lf 17114833121) (lf 1080987066810892384))) (node (node (node (lf 112711552835723) (lf 1135043453861691416) (lf 112711552835723) (lf 112711552835723)) (node (lf 35738222010417) (lf 1062972119954849848) (lf 35738222010417) (lf 35738222010417)) (lf 16040911015) (lf 3522881)) (node (node (lf 8191075032088930599054) (lf 15033794656) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 15772262603) (lf 6789194530728616263694) (lf 15772262603) (lf 15772262603)) (lf 16175194319) (lf 3187075)) (node (node (lf 130304007577765) (lf 13422461000) (lf 130304007577765) (lf 130304007577765)) (lf 1990867) (lf 2039929) (lf 1597524)) (node (node (lf 34638441930803) (lf 1004403881100640264) (lf 34638441930803) (lf 34638441930803)) (lf 778319) (lf 16711950529) (lf 927828389891653656))) (node (node (node (lf 3288457229) (lf 819741999237611550) (lf 3288457229) (lf 3288457229)) (node (lf 1614019) (lf 828750301493657608) (lf 1614019) (lf 1614019)) (lf 1080992019110461640) (lf 3539279)) (node (node (lf 1466531) (lf 1008919577772163150) (lf 1466531) (lf 1466531)) (node (lf 1695823) (lf 1044942876427747396) (lf 1695823) (lf 1695823)) (lf 13577312604388730732592) (lf 89620801110040)) (node (node (lf 12819243151) (lf 136353267253326) (lf 12819243151) (lf 12819243151)) (lf 1728711) (lf 8523849851) (lf 918841539252813888)) (node (node (lf 35737953558553) (lf 1004403881503293454) (lf 35737953558553) (lf 35737953558553)) (lf 843877) (lf 3514795) (lf 139649520484376))))) (node (node (node (node (node (lf 90119) (lf 927841584031383576) (lf 90119) (lf 90119)) (node (lf 4362543129) (lf 116010826072120) (lf 4362543129) (lf 4362543129)) (lf 942187) (lf 3440913)) (node (node (lf 3288440841) (lf 112160789856286) (lf 3288440841) (lf 3288440841)) (node (lf 55531042054213) (lf 1044923083607834632) (lf 55531042054213) (lf 55531042054213)) (lf 7449976939) (lf 3490133)) (node (node (lf 125355869642914) (lf 139649520484436) (lf 125355869642914) (lf 125355869642914)) (node (lf 100949364644899552838074382) (lf 1062977066146562152) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 16175194321) (lf 548888)) (node (node (lf 16040419495) (lf 16643981396) (lf 16040419495) (lf 16040419495)) (lf 1826967) (lf 16980599027) (lf 1116998271643877440))) (node (node (node (lf 13355786375) (lf 918839882200645656) (lf 13355786375) (lf 13355786375)) (node (lf 1581245) (lf 1004396186532397094) (lf 1581245) (lf 1581245)) (lf 1876069) (lf 3195173)) (node (node (lf 12282224791) (lf 927828390294700062) (lf 12282224791) (lf 12282224791)) (node (lf 15503794375) (lf 7674647250169005228040) (lf 15503794375) (lf 15503794375)) (lf 132507057873069) (lf 3195235)) (node (node (lf 7046750217) (lf 138550679928886) (lf 7046750217) (lf 7046750217)) (node (lf 7583965263) (lf 7674701319752812838968) (lf 7583965263) (lf 7583965263)) (lf 66528306159701) (lf 1008913529518686238)) (node (node (lf 925745) (lf 9298077853035035983936) (lf 925745) (lf 925745)) (lf 16711885001) (lf 14093884496544902529118) (lf 1008918479804039244))) (node (node (node (lf 2885787659) (lf 123151745450008) (lf 2885787659) (lf 2885787659)) (node (lf 12953575583) (lf 1004407182319927344) (lf 12953575583) (lf 12953575583)) (lf 16443547845) (lf 3424567)) (node (node (lf 12684894363) (lf 100067101540406) (lf 12684894363) (lf 12684894363)) (node (lf 128107132035209) (lf 7674485122781442850828) (lf 128107132035209) (lf 128107132035209)) (lf 69826572574827) (lf 3178869)) (node (node (lf 1342130965958639626) (lf 109964048269376) (lf 1342130965958639626) (lf 1342130965958639626)) (lf 132506252353743) (lf 8121147495) (lf 12885426211)) (node (node (lf 16443138213) (lf 9298276018015710412876) (lf 16443138213) (lf 16443138213)) (lf 2056395) (lf 17114734817) (lf 1117024662070427760))) (node (node (node (lf 43432789794827) (lf 900814494077878302) (lf 43432789794827) (lf 43432789794827)) (node (lf 106115691389089) (lf 1062977070374420584) (lf 106115691389089) (lf 106115691389089)) (lf 66528037642313) (lf 3424585)) (node (node (lf 12953329823) (lf 927851485944463432) (lf 12953329823) (lf 12953329823)) (node (lf 59928820162629) (lf 828759099197292592) (lf 59928820162629) (lf 59928820162629)) (lf 16040911055) (lf 3441021)) (node (node (lf 6936768500368374268044) (lf 139651399532616) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 974937) (lf 13872496543863466033208) (lf 16643981347)) (node (node (lf 105015777091751) (lf 1044957718224109576) (lf 105015777091751) (lf 105015777091751)) (lf 2089183) (lf 1144052859925168320) (lf 1134993975837704216)))) (node (node (node (node (lf 1597575) (lf 1135007169977434136) (lf 1597575) (lf 1597575)) (node (lf 11511308769138242404376) (lf 127558315409512) (lf 11511308769138242404376) (lf 11511308769138242404376)) (lf 1990885) (lf 3375385)) (node (node (lf 1225023080049508360) (lf 136350046027806) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 97926681115941660810297348) (lf 7674584199774221926408) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16846266603) (lf 3490135)) (node (node (lf 15503646887) (lf 1117024660526923888) (lf 15503646887) (lf 15503646887)) (node (lf 8781650092566125297806) (lf 8560036937906308562980) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16175177937) (lf 136350381572120)) (node (node (lf 16040583335) (lf 136354475212896) (lf 16040583335) (lf 16040583335)) (lf 6510288981) (lf 2072701) (lf 1144019869408149568))) (node (node (node (lf 1122313) (lf 109956800512024) (lf 1122313) (lf 1122313)) (node (lf 1548461) (lf 1004407181648838694) (lf 1548461) (lf 1548461)) (lf 7315693637) (lf 3260711)) (node (node (lf 1261056277933662230) (lf 1080950779504394270) (lf 1261056277933662230) (lf 1261056277933662230)) (node (lf 1646665) (lf 7674692286165279014920) (lf 1646665) (lf 1646665)) (lf 132507057823917) (lf 3244397)) (node (node (lf 3825508361) (lf 9371846809433940754486) (lf 3825508361) (lf 3825508361)) (lf 62128917192781) (lf 66528306045013) (lf 1144021518340046878)) (node (node (lf 16174817457) (lf 1080969471202066496) (lf 16174817457) (lf 16174817457)) (lf 761883) (lf 115457101795695841518534718) (lf 1135019267223158860))) (node (node (node (lf 7453250302387237781643) (lf 139646433132568) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 140200551833759) (lf 1062972119417978928) (lf 140200551833759) (lf 140200551833759)) (lf 7449944167) (lf 3277117)) (node (node (lf 103364831690892) (lf 1135007173199233078) (lf 103364831690892) (lf 103364831690892)) (node (lf 8560262138234951729288) (lf 6789194529629104635916) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 69826572574799) (lf 3375481)) (node (node (lf 97318390292645) (lf 123158187999296) (lf 97318390292645) (lf 97318390292645)) (lf 132506252353737) (lf 17114800375) (lf 13422362659)) (node (node (lf 16443187365) (lf 1144046255204073556) (lf 16443187365) (lf 16443187365)) (lf 6510321749) (lf 16980582625) (lf 1144052856904466556))) (node (node (node (lf 13892706443) (lf 1008900885134966814) (lf 13892706443) (lf 13892706443)) (node (lf 12953559201) (lf 6493884492663606050824) (lf 12953559201) (lf 12953559201)) (lf 132506789404873) (lf 3391821)) (node (node (lf 303139) (lf 927853684967718988) (lf 303139) (lf 303139)) (node (lf 100344827939109294114947084) (lf 1098975076840013872) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 62129856946281) (lf 3383707)) (node (node (lf 11879669927) (lf 131955086458956) (lf 11879669927) (lf 11879669927)) (lf 581655) (lf 16712114409) (lf 16912449603)) (node (node (lf 9076653869361651925158) (lf 1004392886252634124) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 12986944728738600517712) (lf 3219847) (lf 112161729380376)))) (node (node (node (node (lf 2483134469) (lf 13690830872) (lf 2483134469) (lf 2483134469)) (node (lf 16711688377) (lf 1004399484933111844) (lf 16711688377) (lf 16711688377)) (lf 1892547) (lf 3490073)) (node (node (lf 1237015) (lf 8855337962174994251806) (lf 1237015) (lf 1237015)) (node (lf 125357748953282) (lf 7674593206973476683784) (lf 125357748953282) (lf 125357748953282)) (lf 1941613) (lf 3375457)) (node (node (lf 3825524773) (lf 105565330604086) (lf 3825524773) (lf 3825524773)) (node (lf 44535523156041) (lf 7010591501604692099110) (lf 44535523156041) (lf 44535523156041)) (lf 16174948529) (lf 94568603475998)) (node (node (lf 1071961176731369638) (lf 138554572243056) (lf 1071961176731369638) (lf 1071961176731369638)) (lf 6510288969) (lf 14020088513050675216444) (lf 109964249694280))) (node (node (node (lf 4899151881) (lf 1008918473160097816) (lf 4899151881) (lf 4899151881)) (node (lf 1564735) (lf 1004399485335765034) (lf 1564735) (lf 1564735)) (lf 6778560549) (lf 3244331)) (node (node (lf 1269787) (lf 9298167906335885885470) (lf 1269787) (lf 1269787)) (node (lf 99135164195684672269221896) (lf 7674728314962298044424) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 139104127590573) (lf 3244399)) (node (node (lf 7046897713) (lf 1008906378532257846) (lf 7046897713) (lf 7046897713)) (lf 6510223433) (lf 16980549875) (lf 131954482970736)) (node (node (lf 1378131176212152338) (lf 9372081002112122585152) (lf 1378131176212152338) (lf 1378131176212152338)) (lf 614427) (lf 9408965512754617893054) (lf 131954482479188))) (node (node (node (lf 1207006482449645572) (lf 1144037459110920216) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 35738356260921) (lf 1004407182856798264) (lf 35738356260921) (lf 35738356260921)) (lf 16577798375) (lf 3408193)) (node (node (lf 10551960982613777399830) (lf 13691617356) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 5302231115) (lf 7674701295563557027852) (lf 5302231115) (lf 5302231115)) (lf 16175194347) (lf 3473785)) (node (node (lf 130303739125901) (lf 139650862661696) (lf 130303739125901) (lf 130303739125901)) (lf 1080987069898653896) (lf 17114783975) (lf 13691805772)) (node (node (lf 2007205) (lf 1004393985495842824) (lf 2007205) (lf 2007205)) (lf 8389369941) (lf 16980385985) (lf 864777994168942616))) (node (node (node (lf 13892837519) (lf 1144008873956327454) (lf 13892837519) (lf 13892837519)) (node (lf 7121298999747529801888) (lf 6493893499862860808200) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 136905372803273) (lf 3359055)) (node (node (lf 1351843) (lf 1117004869317623884) (lf 1351843) (lf 1351843)) (node (lf 1062963875027697804) (lf 1098979474886524984) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 13577312605488510992464) (lf 3506559)) (node (node (lf 12819243175) (lf 13825114190) (lf 12819243175) (lf 12819243175)) (lf 1777863) (lf 16711884985) (lf 17046683715)) (node (node (lf 9076653868811560468630) (lf 1044957718492545036) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15101272225) (lf 3293443) (lf 131952938975256)))) (node (node (node (node (lf 2617368583) (lf 16107044888) (lf 2617368583) (lf 2617368583)) (node (lf 173731159212093) (lf 1004410480049553444) (lf 173731159212093) (lf 173731159212093)) (lf 1990851) (lf 3473695)) (node (node (lf 2080563219) (lf 8855355976573503766558) (lf 2080563219) (lf 2080563219)) (node (lf 6912811079) (lf 6936768480020026228744) (lf 6912811079) (lf 6912811079)) (lf 68726792429645) (lf 3490145)) (node (node (lf 3288653833) (lf 12214501430) (lf 3288653833) (lf 3288653833)) (node (lf 62127843434569) (lf 7674692308155511570480) (lf 62127843434569) (lf 62127843434569)) (lf 16443662515) (lf 900809546275553310)) (node (node (lf 1071961176328683662) (lf 139654889193596) (lf 1071961176328683662) (lf 1071961176328683662)) (lf 5973286937) (lf 139105067180221) (lf 1117002671837872200))) (node (node (node (lf 13422895238) (lf 1144026463994478616) (lf 13422895238) (lf 13422895238)) (node (lf 69823216672799) (lf 1062972119015325738) (lf 69823216672799) (lf 69823216672799)) (lf 15638241445) (lf 3195187)) (node (node (lf 1269899) (lf 9372062969021915398174) (lf 1269899) (lf 1269899)) (node (lf 110514274869385) (lf 9002947931467330224136) (lf 110514274869385) (lf 110514274869385)) (lf 9298240007368016167084) (lf 3457393)) (node (node (lf 10920940896786848186376) (lf 9298239977124063477814) (lf 10920940896786848186376) (lf 10920940896786848186376)) (lf 123709085573325) (lf 1135043461982863588) (lf 12215148598)) (node (node (lf 12416606373) (lf 1144024264971288648) (lf 12416606373) (lf 12416606373)) (lf 2056415) (lf 17114833089) (lf 1080987068958376032))) (node (node (node (lf 13758734477) (lf 1144050653250650136) (lf 13758734477) (lf 13758734477)) (node (lf 1441187619047702584) (lf 1099000916973879352) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 9076870068535266164902) (lf 3547567)) (node (node (lf 8191210140627843104918) (lf 16107536496) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13758980235) (lf 7674638246268285353998) (lf 13758980235) (lf 13758980235)) (lf 140203773485263) (lf 3219847)) (node (node (lf 103915728511117) (lf 123158724870216) (lf 103915728511117) (lf 103915728511117)) (lf 102762974726248130400632900) (lf 66528440295481) (lf 15033720928)) (node (node (lf 34638307680295) (lf 1004406080123928584) (lf 34638307680295) (lf 34638307680295)) (lf 1040479) (lf 16175079617) (lf 86867055984664))) (node (node (node (lf 5435940877) (lf 9297978755151535980574) (lf 5435940877) (lf 5435940877)) (node (lf 1630403) (lf 846764700003172360) (lf 1630403) (lf 1630403)) (lf 1117020816129425608) (lf 3375445)) (node (node (lf 1351717) (lf 1117005968829251662) (lf 1351717) (lf 1351717)) (node (lf 100949364644900102929465414) (lf 1062957274937262148) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 132507192107241) (lf 107212987154456)) (node (node (lf 16040583345) (lf 138552290541646) (lf 16040583345) (lf 16040583345)) (lf 2023635) (lf 8389615731) (lf 105564055699520)) (node (node (lf 66524816023607) (lf 122606553661476) (lf 66524816023607) (lf 66524816023607)) (lf 876645) (lf 3547567) (lf 12214255640))))))
set_option maxRecDepth 524288 in
private def p21250 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1455980ef0206189436e862b0c66050c2fa8a9b152e05cc0ef85ff14f1001e003810a800b011c0028a9a808f041c547817103062a8408a8a96800b041c54780ef000a1b3431b86ad1542045454b818f031a17b2002c02b154e041c54786290d52011c066817702fe2a5c55e81170916114c55581c901de146c0028102819b011c3208629020e2a3c0778aa1025204545558a97031e063455e8a7902c218ec32986b3019a2aec0e1815f0393074455f415f8b26072c55740cd80562a9c0838a8f01de033455f851b0203040c00181ba819b041c54780ef0532040a023c107151e10d455f8431157610dc55b810107fe03bc5ae82e505e229cc02384c2800b0014204402b820e2a3c0e08aab005604a4550402b805607045558107151e045c0bb8a9680572acc0158aaf0392057a015c1c11556041c5478131157200ac0668abb0a1a09b40d941c984ea2a120afc1c1155600ac12b88d2828b14340a0c43908b611ea066c107151e10c40e08aab01de045c54b817914f205bc54d84890092051431b86cd0c520334081402b82be0704555802b0d922a6a015c1c11556041c54786b103822aac0838a8f155e03bc0bc817714f22acc0248257028218cc36e864b0056087c53981631576164c0e48abe8bdb2af453c8161891627920afc161152e278c54d817702bd05860e08aab020e045c547415f820e2a3c077816102be2aec2f68a728c9f1ae432749e5809205124f1c1c115561b260838a8f02de1ac608b8a9689e7041c54780ef09e51abe201810a8c3303bc5b844f389e618640a046ad820e2a3c077817f09ea050a331c0ef020518660248abd030229e22f6c489008e17b401545ff803e042a2fac17b02de2af42798a9a844713bc11145f18552004a2b6c64d0441147e0778049028218dc3668629020513ce2458b2a819b005c0668a72853311040838a8f0036005c55b829914e5070e55d8abd09e6121c2504147828e18a2015c047020e2a3c00b80ef0c4a00ac0a283ff020500ae3128107151e005c55980ef0c6e17c4320802b152e040c2008435022e2afc55581c3154e077c0dc402b8c4a041c5478017156617d455c85ff00562a9a15ec573155507ae15e847c8057116c07c8107151e03bc4f189e50206109c2188435086e2aec55f8ab70a3e09f421284a708f611f42b682bd03d600ac08945ff8bea2ae422d8625020e2a3c00b80ef020610042138431086a10dc0dc8abb157e2adc0ee8aab0ae62d74259847a8beb18940838a8f002e03bc21581028bdf03cc12c8b6a800f001c0a245338c5a17bc31a814089eb122c55e429984fa0bc414c44a58166113e2ff86188447121c22784a108121ab436e86a4820f041c0e68aaa828f17c4326821c820f2db45398223020e055454d80f303a62abc0a38b731541128e13e8298844713d413e8107020a088c17282988447051c55081d3155e09740eb8abf1576164c0838105085a088c326864f0be217d436486b10946129420385328cc31ac42fa866289eb051c55081d3155e075c55f8abb0b26041c082842d16da29cc55b827b00320ba40e28aa70a36198414682af0d5e17d435884a509da13d42798ab90d97115423e46af9576075c55f81471542074c557825d0b26198e327821e8cc3075c55f81d3155e2aec2c9842d028e2a8433086630be217d435786cb094a14ce29984ed09ea13cc2ae8ab908aa11ea5b6c1471542074c557825d03ae2afc083815302ca2a6c55d80f30b262db40a7c14f043d041e0a38aa101ee041c21f813715712dce12e8b6a8bdb17b4319814496e312240a14b6f891e12441e64111884a004c08884250026156c05481f496db2db40a18a730912059455d4b6d808e050231ec63d0bda192c10e4b6b808e08740a0814f829e192a5b4c0f7020d2d9e31685ef0c6a0512363c27d08920a520adc27d08920a5a0a7c6dd0c65051e0a780f7028e2aec222810682b318b436f863e828f051c53980c91509051e0a38a9b029e03dc08381cd155610fc55c812502de2a5a0a3c047028e074c557414f82ba2aec0ac8aaf02b629cc0a78a9b008e051e24480f3039a07140eb8aab154e2afc21685930a36051c31986370bda17c432586c70c82087c29981ff0371130e0a386330bda130a301c6030d9a1982300c6cd0c51130e3008056898317c43548408881b130420684c28b3f167c0b084be96cb18145b1c6ef0c352006101820d100117f62a2856904c61b4c36a86588907120c44c8469112d17ee36b86d90bf617f4334861705720dbc0584b618d8219a2241c46b08da22e2240c5130817120c20584809523048408a8a9096930f8c19f82db0619292e05e80dc85870f945a442bd85860af41c64a49949629241c64b5f81ca0b4e0608012859b0b4c1bb82cc96bb09f4223829896b71a645acc6e50d012d5e060804e96ab1b9434c4b5385ae0bb25a8c2e106252d3e128898a86d70dc41b585a8969b0f9415282db067a0c325a5c3e306862d261528310968f0a941f1834306192d165498a9d024a2a8a5a1c61b0dde183a5a0c5a9167f188435086f6896b10ec23c44a9895212d42124b3d895612dc2124b3b874208142b34b3984722cca59bc3db071e0f3c1f84b35817a037a599c0a301ad13ce55e8abb09e62a82598c3db06760e6c1fa4b2f87a20f6c1988b2d87360fb2595c0f30285) (ReplayFast.packedGroup 6 0xc4a2dbc3e70b6d2a9e0158aa681c70fa40714b3587d22cd206ec3e901b9037e1f480de81c30fa40704675874619d2122c0e7048918fe2a2863e96eb02f45b9c0a7049603961f480e496db03541db830096cf0274596c39b07b602cc2288b2c96ab0e6c5a18b36968b0b6c17b4b43894a1a8a5a0c6270acd278e21d853f082a11ea34fc02f05060b2a33ac3e306920fea32fc6a10ce9184e32f86e8836f0f6c0db869f0d361a8436a86d90c26278a334c6c106da19a415c49e38742083401d846d13c50fc61ed83f0967f080c2a48566966707bc2cb4abf816601242b44abd867e0bca55dc3e10132035a559c01f04c52abe1e585a28ccf1b543334a9b88a202aa4f1c9e301652a5e2b486cf0ddb1bbc1ef86ed0b512a3e0778568828b05141b483670c791a0e01c868294f3080c539c5490ad127960488135011d0d861ac8360819b0f8406649e386e215a2341c68301261b8e33386d50c0d1b2614e82b88d7f02d430246b989fa1b4c36a86bc8d2b07ec322c1a504c5186e11e854504120f8404c83a10c8a186a2fbc0090d2a17da249c3e109251ace04c80ae8d6300d405946af87c208fc599436386b20d8a202c2a508091a1e5b086148cbf1a84343460d8cbe1832356c0ab0cef113430340b58dde19da055c0b506d202aa354c1c90d751a2e22686588d0711b41ce8039053a0c8415c46818d46185c132467b8d821afa32ec4690ad1191e32a826282772c5409d8b448c8b1bbc32a86cf0c1e098c2b48139016507be0f786e28c7b0f7c31e46438c5a159a0cfc3df033d1906028808e8b170f6c1e9857d0b15186e30d86ed01ae0ee42d4463387ae18ca31fc0490acd07be37286d083db07b41c581ee8c6715f42a28359072614b4319463d9682035a31dc3590a5a0d8a066c0d7019a098a31ac01f04c118ce1b186810d0e1b9435086d10de21ba42b185a70c5f13bc2ca462d96b21b420acc54502b118ae37786448c531b442b3462783921b3a312c6ef0d160dca311c5530aae1092310c29904c518661dc81b88c2f197c32e45ff8dea17d6360867a8bdb00dc059443187c208fc218458b8b52077c1f84533873a119c2b4450587c603a42824245817a09121f6c397066a0fb228dc3370a1b00dc0004505814e092c59a44f58afa06e2279c36f0159138601b80ac886315f42188b3289870e5c19b83ee892706dc04c86a301ae122e32f862289131b543234453815e114634d844d8daa184a218cb3f037110ae24b84cf09f1109e37286e30b31101e32a865b0dde1a8430d869f01ae0ebc1f8417b847605ec0e1401f803e1bb2202c4db06150af615e861a8807162c2c4842484db1884136826088031a8434f43ff968602ba1fec4e109ca1092178c5350a7610920a2c3df02890af63778696848b0fa412280a701bd05161f886970dde186c376814482930e541ac814885331a7c136c6a10cb505460a88680843f15f459b81b903bf1a5c0e4c6ef0dd9070e1ef854d047616a20ddc697166d06e61ef854d047e16a20dbc39b07e1067e2d4817b8dda1bbc32a825e82f30a9416841758dca1b8a0b9c6d50d0505be1ac838f06c6057e5ad8b3682b30f7c2be80050b521b8c0a8c6e50de105261b180af028f1a043728610828b035c1b885a882872d54371410b80ca024a081c6a10c4103be34f86a10db1033630d801f8dde1952002c57d0b2d000e10583a10165000608580cd155600040158aa7020e2a3c07780050376000c0818435039100160158aa70a360722000c00115420014559801f155e096431e410b800a2acc0008aa1003e2abc12c81468203053421240cd80022a840838129151d012636c80478d42185a00fc0011542041c54781cb02522aaa003c43908f500060158aa700022afc28d8107151e10d407780471536001c54b8179019a29e402481490c6e1b3431486410201001e0238a9b00562a9c0008abf0a36041c5478005156603bc0ef81b90c861ae43178639003e29e40c08abd0916114c003401f8092007c3578148808f00ac5538001157e146c0838a8f000a2acc077817302de05d453c8a97157a077c00f8453037205640854001820e2a3c0a18001084e10c42158abb1572143402381510926168425f4047828600040028ab300562a9c0838a8f1536051453c8179152e13cc0ef86370d9a10040778046828b00140af8107151e050c000842b157210c455d8061033e15bc0a2415f828600041fe8005156600ac5538107151e03bc0ba817b03022a6c54b8a7903be007c0248b670215050e0028ab300562a9c0838a8f01de100c0668a9703be050c55e817503022a6c53c801f009214cc0854143820e2a3c07780cd152e100c0158aa7000a2acc0ef848b153605cc53c801f021618b436f863f080e06e2066c16f02f613d454d4001800a2acc0158aa7000203340ee815e819b11340838a8f019a2af40bd8a9708a22ae421d8505022e0af423d40cd880a00ac5538107151e03bc2298a9702de05e454d8a790092052431b86cd008f19040dc4001819a2aec0838a8f00021b7c31386350c7e186454d802b154e0014559816f152e077c0838a8f01de06dc0018102800318b40a18ab90ade145421d8005156600ac5538107151e03bc23d845b152e077c0858001008d050e0a1815f83a22aaa0a1c10702622a3a066c299008f00ac5538107151e)) (q (ReplayFast.packedGroup 6 0x303c04e857d0a9a2d54312858b0b4e0a7c0ee84c7050e14a429884f3081213bc325821d0b3118664698149036e0ea42e28619166d087e43388c311d6087c476451d871603920dbc51d0fda0524464890511d20f4c0db48c991a605240738b370d36199c2268a9f1192219a54fc33b1731243601b8467172114760a487f50a3a1fb2463c10d00251476486851d11b6234c07383cf166e1a6434d8b590cce113419d86c1182a219c10a8551006e2a7c1b146c1966e1a6c226809909c2235228ec8d301ce0cec598869716c6072446383cf163e1b02143c35902ea2d641af85970a3a0a1c600821c963f2cc430cc697118207245b1861911c92a7e2918b6709e5243646989098b8a23820a4c8d3029223743f683a711c2236c07388c910c905260a488dc919f1bcc30c41498292233c3f648fd8a8a159a467c8db11a6174447088c911a6039c43248c9879e0cec46448c7920e231c30c886c9193026446441498292236a464c035041a2cb20a4c8e30fda052446e486f806a09bc10686d9008e02ca137c20d08d215aa0a4c8d304ea09bc59b869916b205241eb87f5119e21bc464836291e701945f08302919314b4470486f966e1a7433d869916b20cec1eb83630aa2148c2bc8bdd034e00d42c98a9f058e2c7a360cc1304021b020a4c3d711a609d41358c0d1192039c04e886f11e624342e289090a5a08140a448f389da15f427a823f08622e1c37883b700c2019433288fd169a10344798333093a0bbc03e8b20982b039c43946c1806a2cb436080991827039c4314c0f81ce21da606cb370d36113446987f5181e3032608c06501a9303e100803501ce218c04c80ac981b2cdc34d844d121700d4055490196b20f5c1b147f58fea1fcc1cd89008feb0e541c787f4919f07e446787f312022cc4073869b10da240e22686b2919f240c0fc8211119e1b6448584010a5a2cdc46487f5006a2e6a467c1f9042211a42b58a790a5a233a481c1f9042e24243fc890301ce21cc605c0991811242e46787fb12160274604c03516a9138e01a86c089bf138c26f84248183030403680dc97030f545a98b8106bd197e32f86f6980f18b42b14c0585060be25f3cbe701a9300e156807516913006260864c97ff10041f84bfd854a0c2a5fdc3c905ed2fe61e7838f06520a145bf4b8397060d8a5fbc29708860bda5fac0e517e701ac038801297e30a743534bbd977a168a5f7c2bd07dd2fb62a68b7a97d70b6c1894be98bea1a725f3c36f06012f962678be3860a0c0c1b78be1876e03525efc2a506a52f7623081a709f92f6e26285b6973300dc5cc40df849e037a5ecc64306c52f5e2fb84630d212f5622983ee97a713142d34bd18c2616522fcc3df013a15342fc86f70b4d2f3e17f85ff0b4d2f362268b9c979701cc5254bc9869e0e8c1fd4bc7817a2f16053824b01bd2f0e14e806517862e7236ec6dd06c52f0e33382b897830bbc1da8594977f08742f9c64f0be52ef61e382f89777156412785b6977300bc1674bb7804200fa5dac57d175b15145d64bb381321a9e03286a6976317d430f4baf86e2159a5d6c4cf0b4d2eae0a380aa975315540de8520974f0ed42d34ba5877216a25d1c60f0d5f2d8c0e486198c321aba5d0c5f506052e7e2a285a6967706e43138b3a97232e3c0248a72896b113c37c4415887612d420a853e80b7016c5c84b9d8c3a19e43534b9b971e012459d449b893616525c3c23f170e06e25ccc39b08ce13ce27982b8972f125c27c4b958a8a16a2539c20514e52e4e11985a297230b7c17a4b8f813a08140594b8d8a8a162a5c5c29d06012e260548012970f1bdc08180da96b72d6c1af4b8586c22e0e5ac869907e12e06339868496ff0d845ac869907dd2df62a28b7b8afa16a25b8c49d09f12db61cd83f496d70dec5254b6788c215e25afc2db061518a61ca852d07ae0d8c0a48b5906e218a2548c3a507f5200616b83008ddf0edc18046e587de2d6c1b146df8bee1a42015c02b020e076236ec14701590ad615a85628dab14b459d42b586da0ad2369cb630d2e0fd2366c2d705fd1b1615282c88d8308045b346ab804e0e32353c3dd16d91a0e1908682880f0f6c20345fb873e17ea079c0f316d5167e1f48b5e82df0f3c0b74405868a1012261c3db0985123e247859e8d4b082440046a1823e2a42349c0f316e103661f080d887eb0f6c1fa428d84f60a32147c27b051d0c061ee830086bf0d641af43f387b60fca2d4c3df0b5103561f080d481b70f8406d45ab87be16aa2d3c3df0b4d16be1ef85ae860f0f74183430587ba0c1217fc3dd05fd0c0e1ee83028bf31a842fc460b8d42182a324c6cd0c911a3e36f868e8ce71b0433946098d821822318c6c10c610dce36a83728d1b1b54369451d8dca1472337c6e50d191996372866e87771bbc1dd46538ca61992204c6dd08111476362851c88131a9420446918d561022347c6a708110eee34883ba8d1b1a4c1dd43738d1a0dca2fcc68f06e500262fc80088be717cc00443ed87b60fb25bcc0a301af0f8406b4b7787360fbe1ed83ee8b5b0f7c2d64b3b8a922cea59cc3e116710586079816094970fa45254b5187ca2d4214bc27d052d14861ae8520822703e408943fb87c60fea171c28105c50a4e13e8292852b09f414a430d87ca0c32187c3e5061d0c2e1f2830a86230f94188431387ca) (q (ReplayFast.packedGroup 6 0x291c129822f0ae631cc0f1843718d1006e2b981c118ce006c639851e803731d40e0857318ce08bc6278c7703c631a40878183031a07a40b481d9000e12cc5ae8a1f003627fa63bc22f03ae296263ac1c118a9319e1f383e904a6319c6374c73845e313c2b98c4d038231d46398a0c98eb313c2b98c5e98e7041407b83bf021e060c0c781d717521d341df83bd07ce0f8c2128495094e2cf42f3451f845e15cc0e081e318d2319c639843783d215bc0ec401b825210dc00d8a390a3e27f2639ca57025228722b9cc4f038208bc2b98a5907ce0fa41098c768ae731cc0e083e707d2073c63a82130ae6094c531812d143931d60e78c4f18e6070463a4c7784a6283263ac21918ea079c5064c75940204544ff4c73989e281252cca591895319e1f383e904a6291c52b811d026a319a638cc711456048452d4c71823a04dc5184c6f94ae04dc5314c5f98be2812636c9d3025627fa099ca1713b604cc5264c6b804a00f2285c38306ea116c28582cb08fd312e1f183e70bc9070611781c1046e313c62541c198a208dc1178385070e1d340e081f503e203e40868c6b038a0324009814b02cd31ae11783c1019e016400941c1845e0f041c28387189e033c0e0805903ee03e44634c398296231a52cc3bf07ce0f8c524cc390b45287e1c18385070e0dd450f8a4902522962628c3e707d231446358c4712ad31ae628891698d331a45218a17022e28a2634cc69142a04a45154c69823a045450c4c67945e2784632c45b004a044a55fc099157d198e09c89d4802f005c3314c6384e62812630c2671409317e500811d141128d652f811d146931762c98a4e98b3317462c89e698bb04e409a8a5a98b7316c08a811f13a9316e4eb812b1429316609b813913b9315e1358a0894d328cc2c98a3494cf299c2c98a688c9f193c62b8a15025a28c262bc121022a2882327ca17149a046c51446398c72193c10e49fb80fa27ea62acc4f141931461f48c5118a708f411d887898a30f9c49483e707d208e44494c4f87c60fa40764c4d9416281412e8a089897282c5028259141931260078424988f08fc4414c4584a605dc0f94c43877e0f9c1f185e70bd214e42d14c3787ca0fa461b4c4187ce0f8c2f082170bcd30fe1358a04987b06c42f0445588aa0f941f3848d09fe13aa61dc4ad084930e625885e8986f012c611421f871e087a611c02100f1078e0f18a5b148604b450c41e383c629340988a1683c704a409b8a2083c3078c1b881e09843019419286d301b1305e24684bc858b0b1421e8296872f0e5c6104429872e0fd2111c42904452fa619184cf182e169c1b3836d07de2fa417f4c178dea1bdc2fa840105fe0d941f74b0d8a8a305a546c399151a0fd2549c67b0d392a36611869c95172a34096812102722a2a546ca8d0266046c5494a8d961a2a3261ac44516d11b961c786e4986718343514bef80fa022c5f780d4986329d42b44b0d824e2c32617c39908d22a3c1f84c2d86620cec41c4c2b8b32086c614c0e705a5309e18183ab07dd30961e883ee851f0f4419783ee80db01cc03680128013002414748e9814615241cc823f11d2102620483f0984719ec27c4c2187a60fba60fc61f0bea18741f08c1e8d0f0e84233803701661a1c15d4c1f80ca0a741b983b1060130761d080ae921b0e844864c1b876a0bfa60cc0e307920e24189465f85ae133c177865f0b4d305e2b386270b4d1246170801285c7124417142d3817a033a052c0e301c202941694c1580a21866199861898270e6c1f841b5836a2de2607c3cf17052f561e7838f06622f52606c31918030b5c1814be1814a004a5eec393073a20ba321c52d0c852f6603b80e08c87190c1af43ff81460ffc5bc4b998a92232222cc39908b12e0604c83ff15752d061d683f083bf16b40ef83ee9677028c04e87e488b30e4c1d0884688af116422b838c896b12d4058419383260c32418cb2d139a0e641d0839d10612cb61c78395072220c24e6c84b073627320c9c19306151b5636a83ee9643114c5974b1f813a02ba560c5451191184e1428360800b184c0024aa78afa2d042d44a9f8ace29d607783ee921715142a48810920b14b45ec48ed87421a34226856906e202ba475c285170123a61d783ad0c7923261c988c38a5a0f5c5ec47f5958229d40438ad88e330cec1f9471789460b2236ac6ed0d2d1b06106890a8d63113434d8b368ca714b42b340098ca60022026c04d0025192e26282db0c4b01dc1894619893a0bba0a4c8d301d60522143c57d167505260a488d3050e175446f44ef841a1ac226dcb3708131abc34b43a986820c3a143c7f5050e0ea43f688dd11b6238c59b869b0d1a238429688e50a8a08342b343a98292234c2e488de86f31b540778b36857b00e4049429f8d461834049428791a605242ed88de843f0f3c1f741dd89b60c2a0dac2bd166d052646980eb11ba1fb40a481b516621a6c226866711aa2a7c47041b591a617440da88dc836f14b45cd41b58fda234c0a481b707521fd40ee88db042a039c1bd837909da2cdc34d86a30d3a199c306867b06761b044338037048607c40da804108d6069c55382bb09fa02541ab83550506125c02882db05f1077646d88d301ce05240db83a907b61fd41ac83cf166e1a5c34c869b039205d4333844d0b8a0cec10f80370c3221d438b87191826) (ReplayFast.packedGroup 6 0xee4249401b89b2135c2124017805e0252003c017000e234a00bc0f307d20f9c12a812d04a6006c10981e7002e0efc1f185e501fe07440e681130b4503fe12a83e907ce04b4129801b04260f8c2f280f3002e0efc28881d10b4503ce1f483e704aa04b4129801b04260f8c2f4401b84aa04b400b8007077e0e141ba801b189a03cc0bb80ff022e2da40e384450b4615e40a040ff825a095400b801b189a03cc11b800701fe04ba08bc11b0252288408b8a30825304940988a14823728ac52d811b1431005e00b80cb0252282410380070fd9050612a8c4a825f0f9c1f48a0d13fe2824129811703d22802094c007025204ba099c681166d04be12a800707ce0fa4097825304261fb447083e707d2239430d8864825f005c0658a0c82530f9c1f48128825b095400383e707d23154094c8e5022b08f443241138a12193a07fc43f16d1005e00d801681e70e141f3838707d23112014c23d110d006e12a8c4e802f09541e080cf0466074c0e581d513fe282400b81291409005e1c283e707c60dd42f285e70a2a15e2003c0070356313c00d817d13f2001c0d58c4f003605fc0b88a0314220584003822f035606b46218163189e05741f183e70bce17a429c86370c0227b450989ff086a005a00dc01b000e06ac62a401b845e006c00381ab035a0e141f383e3070e31440fa81f1037a043c07c8c430bce2cf4627874d1412095c505401b8036001c0d581ad07ce0f8c2f4821318a2283200dc0070356313a003c01b005203cc00381cf022a09cc636400781e6006c0148217042208bc12a80ff022629145298007025a10ec0aa81e3146d04b6014801b02263182003c9db142e04cc08c8a2918c22914003843a822703cc00d8029042e08bc0898455025a05b2089c0ff01e6006c0148211045e0954097814101ee04140df815302ae04e4089811f145a289c5198a69029d044e1c283bf0a42006c0148217042208bc0c18a6108b6044c23d800f086e10920c1c385077e148407f801b005208440c18a671882116c21b8c490225060e07f801b005208442508185030609a45324185803600a410884a11476099c501418384aa053a0abc9df13d627640e089e88283316c0b48183028204ac4ef89e113d60e0c4f441419436055c50e412f81e6006c014821702ca04b662d812d08b610e423d850b0966128a096c12d13ce04ac510412d825a198a07fc029003608bc1df827304d2168c0798217140a03fc003812f0272274a097c0f304d604ac4f3400788b6001a07fc029003608bc1df82690b4603cc62d80ff028209ac090813913ad03ce07981158036318c01440f3822a163c00d8029042206141178269188207340794115803600a4108818518ca045409783bf045e09a413981950b4605044ff4195803600a410884a1141906160c2802904d2006a0c2c115025e09ac0908195030a31ac5174195845e31ac5164185822a04bc00d8029042208bc0c28c3702ae06540cd802508ba044a0abc3bf02a6055c51285a30706288a0c2c12f022a09ac090842d08aa193c4f7818513f511560e68028885b31ac4f885ef144d09ae00d8029042208bc5108a6114c610b40aa816504d510b61df8a670b46128208ac01b0052084407f827313fe04540968a0118ca283a097c1d1005103ce63285090a0605b461b819c80530e141ba80f3025e00a40eb857884d7198451e402988aa09ac00d80290486116c216811288ab006c61f802884d7006c1358029825e006c1c280f30ba208bc1c3856f005207d42b98141087611fc2508a57023a28ba21dca4714a60e0c527414182aa11540cb4029845e006c079856f025e041407b83850ba20efc12a845b18d605042b98113001e00a40e28521084a12140a6819b08aa12542508487087512565238a57026a27821c1c5930941063616b857d17d105060978385070e1252079c0f3025f31a4635812e800f1424003412f8282063450b812f13b5063609a812913a905065218a1902562772079c01b045e147c2b9838302aa05940798639147227d40a08c7100fa27f40c685ef18dd050662b81408cc317bc4fb414188aa14240a081968c73147c31c820d04061ffa31cc51f124a080441040f3870605940aa822f0a3e15cc00d8255146e03cc4f9438383ae0e0a243c63916550e0e117801b020a147c1c183bf0b4615cc61f84870cc2249c62b82031335121e216811304d709ac62f442d84d6282462f8135004a274a1c1c3bf0b4615cc12a83e707c617842168693090e12845238a5718de04742818383145d121e2438c5d14a5121e23f80250706140c62c447f946a29a42c9811d14b90e0e1de838306ea00940148c590336144c23f815305960bdc251442d89da1364216848709421986330859314ba04dc08e8a6708b628ca330ca5f146a04dc22d8a6689430f9c1f48927133e08fc448448794ae31bc08e845b145d10b65298a4f14a2164c21684870cc21282349c1130d2631c45218a29024a2932349c3e507d2140c0cb819d029601e22b9ca4514aa04dc09a811d14c2277c6328a2c8a3f006c1c28387048612560e281f0887729042c98a3e886f0efc1de84d70929078e07989f302ca293c0e0c593029f053c349401b845e07042b9801b148e10dc52c81d714b20fa41f3825303c631a421d810f030611ec2848168886f0fa41f381c10036)))) (q (q (ReplayFast.packedGroup 6 0x2b6a405c5a317522cf23dec61b13251dbe369820b0d9d165e29685968d9f1b3c4c846e5845e237229ec53d0a6e0ff2369c157129d1b3e31489828d530e8411e84850c1e02ba242cb630392121205fc0bf07991a4e2fa86848d1f08e4490466187860c4a23dc411082e11ea0a0c41f083a0a040a046338822105c23c450788162c0a20cc413083211ea207c3130a0e0c32163c67f0d0a07243398b9503a30ed41764157881e175c0ab840f1046074431980eb04e219841d183fb08d2083401a8af3058e29f2330c4ed0aba102c234820d15e5074631980eb0cc20e8c1fd81a708d200d40e88aea8cc301040d3803514f518ee142881a8c67175c2ef8996881f103c40e462d8ace1b3c5b181c9174a2aea207c40f0b7e083412a850b132615142348561806a115223fc02f08c21152207c157132107461638a7a805b01d4016415d81ee03ec0b3415782ae103c0e8856108fe172c24e822702ba18b40d5852d041a1fca316c0eb15e915860e8856108ff07e410885cb0a5a127423f884f10120ccc0d3846909ea1aa427e447f8a5a18b423f823f123d18b6296893b0b3b00d423481e68ac307442e584ed05ca163c20682290356057223fcb7d0de61134316415d81d614b424e8277046e11fc2b0859d16fa057437a462d87421aca23fc1a7066611fa313c6270a65103e0ab852d03a212744238469013209ac30a815d8666069c0ae428789fa19ec30a4157850e055c20780eb03a209c40d38aee82af103c07581d1093a2c240e8840f044e172c27682e50b1e1034075849d07b21a8411b815715ee0834412459d841a213a207c0eb03a213b42c782e50aba103c4f1849d0da511061c9863a850f0f640e884591306207431d862d03d107461ec825501a219840e881f90d2618cc143852d0422212449c85cb0a9202644e784f5047e1bcc3de868d09121672143c1d104aa0344330869303f208442e5828683a3095406886610bbe1b9412a80d10cc203ac34782290bbe0744220820d04060674405468f8d26237a220c25501a219840758af683a3095406886610b960744113825501a2198407586930d1e237a143c441119221244e7828712711a3e1ec876f035618cc13b8237041a2124347885a8edf1dbc0cec1ab03391ef6307861103922d645be863b139d1dbe22088c913091a4e12a80d10d251cb603283008e57008401e41578afa055a372c52d13091b4e2348b068c670e4c1d0884888831524319440f881e1102362c0991821055e0ab8b7c8d6b0e8420dc09910dd103e207841b09791a860d582768d27177c330c50b11161f542b2c565165d074e29181d28b3b072c058812703c906e611f81b88a171454330850b0b3a1754411459d8a161672330c81d0a2a19844c1820d0c511a3e5be81510c75099e01a82668883110429f46818c3a233a331c2ad062519862ea89908c7f18fc13543ed87da0c4432fc0750025193e34d8639889a071e01a81c68c6f16fc411459d8b3a206a1e0c3450781129e2538424835f06bc13b419d848609da0cdc19d1872066a300c69b089a148221bc345086d145628a860112a118ce2a289408c0318043de87bf0c63039c309c2271852091c16746018c02184c1cc8849040a02745904613848a24e2300c5fd103e081404e8bd48bfb091449142cf817a0b3c59a45ef8662138a167c0e100962f82166c2cf17be0b322cec39907a20fc434c8b590c7515ce11788d28adf14b459f432986520a145ad83ee8acb1a6c22686c08a870c3c18982a506ad148604c826a8a3f0cc46124515911a207c4c6850b8132140e59784ef8d361366226826a89af03cc2d444a3847224a2250cc5311250e0e24e83d90d7a1b9c08b83830b2905e61d1834302f110d657883f9164d04fe11e849106d217f209ec33301320e8401a846910de09ac22a860f0c2a0db42a3854316c602d4318867b176604f409f84fd09f603c421a849d093213543b7868f0d6911fe23f8ae6890f2d8c0e4848687ff0264105823d09222df437986f7089a040c001808101b506e604e80af07fe183c1dc81c90371125657683f9164912462a2823d04c6033432a83b90dd9121e11e8485972a0ee455d447f87f22c6a22ecb63039203641dc8b9488b70e84105856888ab0e8455f41ef83de1652223c0bf00b2033a222c27f06b60e32027c0bf05c2013a0f9c0fd01f207ca21fc3cb0b3a033a21dc2d1059610f425144398aca0d9c2b5443789ba2ff2216c545080b133c2d685ff1801046e1c9811a87db01bc5a843df8e561cb400943c189ba0b0a1c3c3a306860fea1c2c49d10e10e0e2bd8bda86eb0ddc1fd426f87aa184a135c3a109dd099e1d08b9a83d30e8413741e787422e420f1c0a3170d075611d8c4683a70f3c37241cf88b227320e5c3a114e5071e1d08b8e8383111c14b41bf8afa070a0cac3a117b9037e05380de830b0f9c202418387be18ca0bec38f079e2dfa0bbc4cf183616aa0b8c57d047a05120b1c311061e0ab4248416187da0cd434e815d8cf613f20abc6f102ab05d42ca41538636197a0a7c27d05022af20a0c58d0799046e296811a825715f43b84119951604643508b0f02562a62098c37101ad04be2c283e7025b0a041ad80bd079904665458aa31622046458a41298416307208dc3d717a20d8a08bc33316e1044e1a286c481ff1b4c06d40f3875a) (ReplayFast.packedGroup 6 0x2a8a180c39906020ffa16cc39906760fd434d844d0b4a095429082d8899b0e64180c33b0c020fd216cc39906760fd434d868d0d3205d434b80b516c6208c381870710320f4c032824101aa1a9c47983b906da1aa4317424180ca0f4c1cc833b07ea1a6c346869902ea1a5c05a836f06e2028c1808305076e0ed416c84cd184218bc12085250a561304328444980be12e40b6844905f118be317856287ff0ffc192833712f62584507c4e91415283601c82b894170b6c19e8bfc87ff0e641fa869b089a0ffa504c0370125281619283d107de1a5c5b180b514070b5c0328be69403035447983af016a1a5c5bb49ff8c3e2d8c2fa8697184d077616d834103b9061616d8184927f11a449f49fd878e27324fdc585139927e6603836289ef118427b49f788d229e24fac5230da527ce5ff865a93e3151454b44a98952168a31dc63b102d1a0e1cc86550cb60724200868293df03f407c81f6894708f425149ed952613ea4f5c67b13d120b609e882c93d311a40d284fa93cf08d422349e3853a0c5c15b467d8cfa122c06a49e1888612fa4edc3890875240e1e983990a16127419783ef08aa1a620a8cb7d02a21102367c3c9019d124e1e984928ca70e4c329413f8a5a04fa341cb411729000e34180030c36208a35ccbf705e91ac611c80a301991a0e3418003133e000c12a8823008e171c4b98675132e259423388230aba102c01d8041150d1a0e001868313211a7e5b280928d07000c34183990006208c4c486b10d651a3e04683f48d07082c411456b866e0252283c6010eed000e28380030742082c3bb89030d35000e10580030d9d141e0018427903a106e1cc83d30eee1a6435c881a882b13bc3bb43ff8a42207a158c1a904c101261a683fa8007000c1ff80030d3e1bc45ac84411035000e21386750006171c0ca88250132262c4b3852d041600ec23680488007109c12a855d0bc619d40ca841500060ac4296841a856319d42ae895d08ce0ce428340038416026433a8961130a00dc1eb852d0006183c308844f16c602d45ac86db06be15ac15882b31766276c4bd4415903614b440f86750d06157420a88148d07207c33a833f102a20640d480650d05141e3478507067e25da4edc4e913b511763458264882b0ce42338b05082a2c0a213c45d084e082c40b442788ba205c314896a84db109c32b40d784da035a4efc3fd1399121e1cc823d0a8a026424380f312831a5c4a0863c93bb0e643bb444187ae11024edc33f06ea2d7a4ecc33f07f5275619b842892830ebc1f8480180be033a3dec4b300be0bda3bbc3d307e11b661cc8a9e8d1f02644a0463f86d22eba2f8c4e9139911761f5813c880b026406a413f865604fa18cc31910010e0e11f8916827f0f541428467027d0ad611788e283a319fc34281c90ce607442d4415780ca0b5c1c1413f873a0ad209ec1570d1e04f42de85f1008e04fc31f8209104a08f440f81a904c619542a2881508ba101209fc5f1008e18fc1048825103e06a4233813e8c7f174c09e4405903e101440c445d8a8a072422e87bd0b5910161998065080904f6023813d10450e0e06d8bb10c7d0ad61af868516b22d8436882b4827b011c35485f1008e1ddc10486d91036207c1c981a9027a207c2ac824d07061a34482c469087104f609e85490ffd1dde2e385f1008e1b6640d86d910491dce11787ec8e2f06a413246d987b21a7c37886b996b21102354c52d10351a7e11e8b7c8d0f08240d182628c7f0c7418045f1808e204a2b6c3a3054a0d0c165456784fe17c22a3c44d046e274a297c32d012912660e5868088ab19940ba8bc0850f1814049413d87aa2412023c13d008e159c2de820b0b1e02640d484911316082c04c81a909221dcc3bb81a90666082c04c83a104d611a44378035050e1134297852708aa126432c8547098215b413245678ba6186c2de8998808f0834023447f86860a941d18716808f04f4119894d0ba6254402385bd12ad011e19980990a8a011c4a584cf00ca300433e85f509161bd406a83b90b4d011e2a280990c7e251c1d1833307aa0a941a186870c3a1bcc3388681122e1aa402385230b462ea424b8567076e0bac14182c908fe0b2a2b3c7490e9a035403088d31696139c59e40478742159c36886d916b2011c1af869f01651aa62bd83c7173e13145fe468787421a3422685690166118401781788c7f0ccc1428686827b18fc10586b90d5216942e38997035204f249cc20b01322752354c6b90c7e082c04c86a9133d1ae631f80991272171c35c852d130a0ccc0d4849d050f09ac23482868d73275c24e8333034a11a435c81e893af082c314898493ab152411c88ce93a7196413149cd8ab209342db4941806e019414e8bcd000524e630d898b041618a2024c56b0092000a316c20b0742151411e862c909301645c443ed854a0fb231fc63f12a91ef603084c5169518fe04c83a10c7e171c4a689510a5a21ba334c0b308aa19a430a463f929a14b41068099074218fc4ab476f8afa255a369c54903fe159a347c68f103912262328bd68397082c346844d0912072a347c8490ede1b4c10580990d1e1ef42dd8921131a15240d488cf84c6195432c862b0d1a11340e5c1e50396049c00148498ede1b4c0ab80d105ca1ef42c2824d0b7615642db84e901da0d4c4c68979066606a40328ae90302)) (q (ReplayFast.packedGroup 6 0x15f408b86bb016a0724366836d0b4d28ee19783f2947328246144a37848e039c13b4a3587322e32519c6c30d2d28c617e8002943f029c479451d8496287a057c09d040a02ba0bdc1fd02f5067e2a2820b033d07061a581c0858314742db429585820a52517c00b007928b60fe8b1e9457028c06d45ed873e17b2514c22900be30a2512c24717b1287e0538077143b02f40724a1b85ca0a141498a8294332eac1374a1594220b341ab4a11874e0e941ab442d863610b2507c3991861282e61980908f7b0b6c1a087bc94130324167412d87d204b24ffc3710dd927861cc83f48d8702d40e483028c5b14b431643ab817a03820f2c54d03c90bfe35d86c3016a10041f983f507560d9417f467d866e2822181c30506060db45d345af81d22f221b7c69b0a8a027411d81ca860f0c943b38697142a19f206cc0db01b20dbc1b883b707720c1c2ff85ae91e703a459a4831847a20c2437c4bb046a168a418c1c916c628423b5c957099e25423b3c0b516c60282396c1a305791bbe30f89ff0bea0d94182467d87e60fd41d5867c8dbb0f4c1f946b7847a17de19284a38ca21a5c39642a1842a0fac06880ed0b8a0fac06880ed042a16fc15044a18946128226ac38f09a909be1c8826e89e70e7c279453d874221ba0b8c3d302e114a61908c1e836f0e4c0db44c986422fc2204c3950db90a8e4f082f485430bf44cd83d30812085406883eb01da172450c89950542283c4be42a18d321a5c05a8b630676266c3b58767073602640328bb311e6035435b82a30542132405d80b9006617dc294898688130bf44184215943a14f450d8215104a266432f8b30842b03441f580ed1416206c40f838f079e2cdc19d84090d2e1a8c34e87ff16c602d4306867b042a0b643778818941703441f580ed0866289419d8a1f0eca1d8c4918985169a282c10a8551166e131434b8131046e01bc0c8809e944b0e6c32f83f4943f0cec192897a9437287450f8a1b0d361134512882512ce02641cd84e0944b14f406883eb01da17445128a1d143e286c34b80b516c6207c16c881910360e3c351860d0d36199c0e488230afa0b6c40a8a271447069c2358093057201845114a2780722052512ca1d143e197c50d4a2385360db45e98312944301040004a1f86760cdc4b04a1d81a20fac07685db0a79286e4ea83f50736205229ec2fd0a7a208432f8a188a7b03441f580ed0baa14f250cc8211662265229ec53d07d6178229ec2fd0a7a0b6c21b890110630fac41883f11042285c35b453d85fa25f4192853d0cbe208250bc963006e2082502c23d099e04c2396c065064a28141fa83af07560d9406c8bb10e5919f61b4867c942b0ebc1f9467d80ca19f4181424180ca0c9450283f3046e1a5c2db8b63016a131412049ef8d5e27ba509c4b305f1284606c80db07720daa502c32507e6194434b46ed8dda1952098cb63039216ac2d683b902610586235816093df1a5c1f9445388a62cc24f2c28104fa0be24efc57d0b312506563808715bd24160fd826282ef16b41b68176920715f42d5463d8c1e11345b1869b0c7924061e983cf13a11a4601a869090170cec27146df8802040c31ecc13075e2aea219c39b013208fc2a6840901e60ebc31e40158866005436f46ef834e2d34505833d07fe01840c08b1b00a22792348c201016514a648085290a621a4235bc0990d0f1a6c22680ac8cbf0e6c04c869b089a00d40564651816a2d8c03280db01b20dbc37746378132036a317c39b0eed14f61fa83f307360f4c42e44e58ab209344f789de890b03cc04c83990a8a12144a044d38b0a273429e84e5101511ce341868680cf019c26986de88df11cc23784248c0307fc11c82628b031ddc59b89888aff12cc17b456384122412295c2f905f60b6c1aa45258b4a17a2290c2db061d142e19d83f48a0f1a6c34689f689df0f4c3bb81430b3113561e7835e899b06a446542fd81a20fac076805380a60bf220dcb3710350bf617e841b104512261a5851885fb014c1cc850705f90ea616d83a885fb026417e898888c702d45b183b9076a2f9a029c5d508c6014c40f446380a6118a232c4c505362faa231c099130a0bf62778b3685b301945f2427591d22182029c053099a0bf43ff84cd05b230b41cc83f504861a7433d870904ea118c38281a708d213ec3f684c5099e066c180881888c7014c2668824860301bc32f42d980a615741f582d90b1e178217ec8e910490b66266882306760b640e9881a85b3206c1cc833b07ea1a7433d8227034e11a427e84970b460f1c0648c0502f90906180832511e502860328be2813f2e240fa4055841a30ba029c24105fa0b642d283eb0a16148431b839906760fd434e867b0d361a3434c8175102e0f44383870304aa0fac24e86a9120616540298055077216042bf809f17de13f408b846308ca130435b84d4813f0dc4050809f0912158a290c3eb05b21334285c2550a15090616c825507d60904285c50b12dd09061cc833b07ea1a6c22685bf04821484411424187320cec1fa869902ea199434b80b516c6169412a83d3099a1c0c38388171032127450282d704821a9c47983b9017602e417782a3054213242ca80550a4a14ac36f43ff85b60cf450582f7098a2e5a180c36f06090b661ff85bf0aba0b642748a0b06022054233881504ea010420581a70072) (q (ReplayFast.packedGroup 6 0xb2e1f5827d04fe003c165444587d609f413f800f088a0b2e1a988c50eaa0e9c16544458bde1d643ab874d10ea1a5c34d81c90cce1d741c788710e8611141d387090eaa00dc4f14871837e1bbe2e087788bdf1d5c1e982450e8617bc384418d87a20632247c76d07d61d6413e828106b60044208800f064a21dc3b288c50eaa21cc34b869b16c602d42268709119e01e438d80650dde026416c887118221de43a680ed016e0ebc1f381a9079a282c56c805105f2123c06748cf874e111453c87429197133c2a685a6918b0fac3ac82af06aa1c241578325001e00dc53048778ff61cca43ac32510e7087c3ae4871899e17143bc46c988d61b22436c03514b91bbe04c8065064a1bbc500486b846e0892434c5d70281219e5dc80b08f4f09f413f800f07460d3c16547278e4e04f43d34863814e2872165c03d05951fee13e828100be284a194c38f06511fe605b84928fef0fa41ad80bd0b9e170c0a047f184fa0a0417947ef80be279239cc20b0a8a194a366c39914c911162a883e9014e11121dfc3c5077e0e32313c0351049187e04c8a92894f12bc25344ff82d213fc08c460180fa29b224cc77706ce2dea0f3c323099e28ca0e5c8e30396079c07481550bae234c2de85d30b9e12622d6c09d0d9912663f685ad093213342fd88de8b5b13343fc890f122a02740d4823b0d1513360fe81ff0ff112662a685491229079e0e5862711c6079c46980e90b9e23340aa85d30b7a232c46885450fd6082c2fd41e78bae238a0e5c1e701d6219431388e30396230424c85d30fed126646984cd0932174c2de89108933152411c80a3093113362e785ac8397234c276873903961fac2668a590b7a23420e5c8d30b7a072a248c61f0cb1072e0ff85490472028c0d48601092219640e587fc8e77081c345c2630d1617b239cc5cf11c11b3601b839f03fa1b0e4e980b28c8f06a411d81770c8d14a6102809d0a9208ec46741e791c6189c3f68155055e173c01b852910e6218c0f385d310cd14a62e781550bae174c2de88d30d8614a44918669119914a604c86af03fa14a2361c91511a21ff448689108c4f238c31385bd11c9189e31388e28c630a7418f84cf18362e7a2fdc03708ce0ce42fd85328c4f1fb42eb88d30c4e174c2e788df11c206a452c46278d9a14de0748864813714dc04d45ad8ba6243a2a3c5450416189c52741bb826206ea294c60f0bd9125611d86af03fa191a1c2c327070905de0e480b5099e0c9c0bb428780ca133c0d38327050d0e1611e80d9899e0c0c03280d8859f0ccc0d4849482ab23540aa8529059e19d43f783a311a60e1c3f881a90a8e1fec51e87fd0b861fe41c28a3f0fd607fc2a488c90fe5151e1fd83150fde0fac2e785bd0ff21ff409e8545099e16b44f586f4859f14a433a83a302aa0fac1c383fb0c62173c2de88d711b2234c18a81a90d861cec39c8915027a082c1d08877178e234405e8233019e0b3c2a38a2c8e6f06040bf83aa8d871cdc36185450a9a21a239bc09900ca08f418180da8d871b0c32a84cf035216b437a85f51802018439b8263041607f4434c873178e23322d6c5ad04762304366cbc710c91b0e26780b50392281436186cd00c20db42d68737846e0eac432473580c208dc1d5463191c60e8c33a88d711a606a4276840d07f60c5424e849583661252294cbc911bd0e1600187d082ab23542ef81550b96175c33a85dd048a0e141c388f7118a1fbc47c88fb11ea23bc1d082050afa133c586852d11e111565da82d7099e054c51e86f500fa2e821c2c1550746175c2d7838707f60c5447183850e6a1cdc31843858bba238412285cb070a1ff44688549040a089c483845518510e1646c85450afa12741ec8bb502a61bc40288175185505562eb86750a5221d443485dd17920f641c3887310e20e142e5886b10ee2ed42be886d0de214b40aa45298746175c33a852911f217745e4838707f623dc47a85cb11de0c5447d8065176a0c0c37a85f517c914a62eb83eb0bba2f2409e83870b962454489890f11fe0ece0d38a3c86e714a41b983b3182113861cf84e0952f0194190829d01322f342f64a93873e00dc5e1486790e221cc2338866951702742f64a7987361a4604e86908ecf0194143c767050d051e0a380b0920b114451645178a2e17aa37cc1a3120919a604c83a10416119c19c80370cd1187e2a481ca8b3f2fcc2cf448b8b1e28c2098c23d02610c0e24586f90c3e17d403284cf060529ce11e81310c8d29a61b380b294cf00dc190808e860b0a741908304946728cc10f4587872614b42a28aa68137161c5d4401d803a026c0564a658a5a303a094c20b0c7e04a2531c68b01550ade14182b6844b08943504a61807e000252fc33f05e929760d1809285130a241754a5b855e0a14196829315f5280e18e8a0291d70e7429688ea9417282c1f949e3850a278a2b5c0370ad5296604c820b0921274e22689d28c17182c32d41d3862a074a52bca11061928e61238a3894ab12ec5de4a538d9e0be2528c0fd01f207b2527c5450b5929362a28a0e948f0bf409e4a4584a201dc2db83c707960c4c1c480e482b30f5c296815894872a6c1f84a4196b2110222ac05108a928fe05e80de88ab0f5424e86530a5a11543684603959201ec53d40578c06015a0ccc0f901f606622b0c469041a158251ec4cf064e) (ReplayFast.packedGroup 6 0x23e61ec89de8ed700d44094491892225d22adc88d133208f44a84491847a2522222c94d12a614b44aa41218ab6048218dc4cf06350ec63b5894a873b15f44ce42b9863e0e7c2a684cf053a0ec2092c467073a0ce42a28125088a0a74248866701020ae247bc247144a01dc60c48eb8b76237a22dc46108b51226259848890cf16142f846db83fe0a62360c5450d8211a422786db08b5124623384908feb219c0244631846e05da248c4cf09f61aec05a81c90c61058e04e849080d3190c0b1401b84fe006a033c06900cd187e1578a1a87db190c1f64317862e23aa301c3210c3d18063fa8603010218022b3c56705a1219e0d684b310cd1afe46286bf14cd231616b88c48037104420f801a91eb09fc14084ac91e3025c05648ef806a29f2468c1fd024708e409148cf866227ba462c317171517e611d85f88a1b0ce428648c3806a081c05948b78aa2084c2bc48b5861a014a456c21302190f2e1e58a488c4b08f4447459f8476248200dc01b05021894029411388ee0e9c089410d849607d4086859e82f707f40bd4875867e2d7a438cb6709f900160028362857711ac15d445d897230ea1c5c33f168907a60fe845d1459029612880e300a60292071c25103d201dc1c580e28d931b242db43fd89d2014c1fe40c1818201cc009457f869a15fa434c23b0b59182e305809090cf0fe428c46ad8d5a023a428c9cd0d9316142f5431b86363002335c46904d60dc422d44a58d9200ec252866a906f148c5b341f18aaa07c222ac8a70a8a0ccc24e857d07b211523fbc60901291e9e23489848ee3150c1a94767899e1d9a0d7c247035d0496267812485330e6414c4759840e0992377c3c705e9021e0438ae681df03bc36944ad8626014a02ac26b06e201520a6c4ad029a05aa12fc54f0b6d05ee11d839b04be1bbc0bd468f8736070c0fe85f9013a1bcc37b844d08021a3c05946ef875a27ca14cc50b053219122fcc1c303fa2aca1d8cbcf076217e2364c39f00761b2233cc39b1485190e13f82810616014a31ac63b102917fe04c8b5480371374029801a814b2fcc05245b1834202340408940853f0cec14f8b308b4f0cec27e452b897614aa2a3c3fb074a178a299c3d70afa082c2a2852d1666194a24cc1c908021262275c63516f9133610484ea8947128c26688cc89d7081c0fd880c89a7029c1258bf489a32f845e5801288b3117405941cf839e11641c7839510a5065e07c80fb032d050e0a1859485470a8c2064295887a0a52251c20b099a1faa247c2af008105fe0bf8312887320c434b438386660cec4dc4329865a2ada00fc263003e16aa182c9a3050a26ca16cc061143904de1eb813683370f4419440038b1e000a0b2c1651869053e0a7805280cf134403341998332066a118ca510221050611884d282770c9c16c4139872627e209bc3930c8504d61ad8140824f08f41c141258b4e17fc182412383521ac413183af0cb6100438c4121821e07d208ec11d024204ec09b81351531048608e8a95162604e458c411d823a048c08f81211559048e08e8a9d024e2c7208ec11d024a048c55142f3985a21441998836859722b445b852d116907a62748a44815f09442748077148a16c416040798a5a10e2029c0af059601e417981e90bae014a0f4c2cb00f207a4179855d091e03ac2f0448f80f20b2c05782f30bbe014a179c1e90ef201e4057875905e6175c2ea87610eca133c18342f3859602bc03c81e905e61d0c3bc8771091e177c3b08a35046e08441128732891f07a420e877905961d6420b876509d6133c3b8855d083e10443ae853f0a5a2c2a179c7790502107420f835b11d21d841f185d70ee2163421880b7079907a63ac82cb00f2172c2df85c90e121d843b2832307321dc41e983ef0d361a343ae852d03d1014e029876080f31d3405780d105961d64008800f00f20bcc3b0832509460c1c11e8239098a1de43a189cd0b0a28c2179c74d01a21c241058a970eaa1e9c3b28385064e1de42de800307f20bcc43840af85961c241d080af0ec21c6c05e80e9025a123c3a6820b0a66161406f87710e861d742a488c28a670b2c384848f0e9a082c38d80af0ec204b42bd80bd07420fa43ac827d06b609fc3bc81410a660dec04b80a70ba61d0c3b2823b0386133c4f886f30a8e118422688670ea914ce247874d05961de42a2835b0e360fa405e80af0ec20504384820b025a15ec074875911e6037411b8061172a1bcc34685d30eca14cc21687550cea1d5a247c71b015e1d8405e83e906b6172c43444458cf21bcc31840af8e3611143ae8b370d3611341658709073202bc1228742888b1d3438482cb006a11141e7875c888b082c1cc8a4285971114165871a888b123c222876d0dde170c3bc42f384fa0a0420e841105e60bd425fc05f097d1bbe37784450eda17643b246ef870a1d6206cc32701b10c0e193830285970b2c3b087f70ed9191e0fe8646891f1db422285dd0e9911161658760885310a409886968597123c3b68759059621d437783250e36128c11e844490eb1d6443a80650e3521d643a83eb06a6003c00880790eb20c9420e84170eca16e42758ae5099e1de243ac3eb06a6003c00880790eb20c94438c411083a12f43ab87710e361d94032849d15c50b2e3b6848f059511162ed874c859711143b885cd059517be35186170df1))))) (q (q (q (ReplayFast.packedGroup 6 0x1e44c780b111721f9401a81a704360104205848304e22a8a10dc0eb0cea0e1c45085cb115628f445f40b180f2265403c8569131e02c44c380eb0436010450b89630c3e25c210dc0eb070e172c4be899d076625c2058c07903f215a44c7882101d62cec114805f100219d405b83c9142e1ae419f8987072a02c43078b630d8a25f203cc65310f2194c4918569027a01e43b3893d127e24cc0d3821a8ecf04f449181f90f4e18a449b81a708d2086e10d80eb0ecd1e9e04c896b0ee714b429e4079924607e4407880900f2290436847598bf62252329c54903f2194c44888c91111194e2a486530eb21dcc0dbc035036d1dce2b089968eb315844c2465383f2208c5cc881a8ad315a448083eb039e12661f8869b089a12622b4c1f907d6073c2b487ff123e302c43c45698a921d643bb869b0d1a194c3d385688ecf19d420547598e2e265a27bc33109ed1c5e1cc8469151e142a374c4510eed1236246885e8dcb0e541b1468f90a62154423858710ad09d613a885c8cdf0f4c53a866e8d0f0bf432987de8cdf27dc28a883883df15142be852d03de194a32ec0350c05086e139821a8c6b220409e89348c070e6c04c8b431825157e1cd80990d0e304a29fc5c9124514d61f88697111e1abc492410182da05ac08281008a5f223402a888e89ef0cec44f44f393da0fc2252c5230b2613dc2bc449b8072288a15ec1a7057906164bf818512c9031620880c480f3203c234807882230c040cc409b8136049c25d814d02da05ac082814b02211086298849a857700e415d41d981fa03dc0ec441381fa104c07b84210a7e0762250c035034e0a7a0f8c02f053d06f60de81f08933208453c892487ef29e449443dd84761a3a015c12700550dce10383f683b3049c0ec401b8846006a086c1f302190ad61cf84a4833323d40cc423385ca296a117c07700a62fca10dc27115d5049e11981270569075626e88f6824f08bc0ea877307361ddc35186170436049a158c6e109321ba2151c20d0cb900ee01d833508d613ca132c535175108be06386e4844f0d641eb866e833f093c43140e381c60d4a0acc13d1041049e0d18758822b00dc29740df8942049a06bc29d06420f741d0809900ca2a5c3018b9d0abe0dca013c0271691032e1938766818f07543b9822f0196031c2e1821b04ca2382065c22f022a237a063c22f11ca08cc063404f8296013a063c0df02b2244c06b822f044e16942f187d1047a0e9410d890d103e27bc4ec833f0196031c15140d7844e16940ac85e3045e244c1d280df04360ac41fd8865033e0cfc06b42b182b208bc48980df04360fe406580c710ca067c15180d791be035c24e88d6833f0ac446f415982b218d206fc0df01d20034157822f02a9056638b821b045e072c2be87f302b2067a3f9c23d13711c5e2ae85a50e2d0036006800f007d1c5e05e80e9044e037c1f182330bc604d45e4800d807e241c006802109591a9e41485d91055042e193810a8ae713a44fe830a891b1fa409e883e87ef1a94100892a83ab089c2b9408794fa021c565412792ae049c0ea40df844e037c2b941d583aa21ea1b6c339006e2aaa167c20711dd037e48987f3059e27cc06f83f907ee1dcc06380cb045e163c10d850d11c2082c38b86550cb22d8c05a868d01d2219446a8a4701320db446b82a30d4e236206fc22f01be1fb2240c82100061f5206fc48d017a244c2c782550fe60b3c2f180df13e608bc10d815509460abc38b84810cb2119c2268a8b1199123648982cf045e219400188e0859f08bc489858f0fe6170c16789f314020fe406580e9018e0a8c3fe82b113020c9c01a800085470f8c16d838b054612344ef8b6e940308bc3b98a0102a91ff648687fc85632194136c38511b1035e2be81a9047a026406b82b1075e09b2167c22f12261fcc4f9858f081a235c24e8255059d280612a81a9006e27e60d98a7a93e71fcc11788de8d4f0c9c3534481867212024f1c0a703e6030406e4915893a278a42cc91510b123e624e88f893df27cc40b4261893a27bc13049f3856212744f7c65702ea23e24f5c3270ca1278e01b8a8893bf0df45af4481806e2a142408a868d7b1af427e49158fc604f441c445b917604f44e1436d85360db422d82d0921b1f5440f83851031017616f805d0afd23ce28086428fe708bc4868115822a18d62ec822f11c114ce032897c822b171c08a822f11c904564898115122a2f2410d822f11e60d3431a853311b518d610487f30a8a18d409b48f391e608dc0ac857d033f067c3f949d38a0a249a4dcc7d50a662222002c3930a5a0f5c002491581d20456117811489d702140458a6a822b244c2e384eb11ca086c2be8115033d13ae3fe821b0fa208f40d184ea922708bc0e5482781122b0a3ebc8270fad23ce07488f306f60fea2cbc3d70b2d24460748b6b07f511661d0820b013211621bac3750621243e4d0832d134924362ef88d2916b09fc14088b4920f002c01f46ab806e29fa011c0230d550ff601c89a2818b107c14083fd01890e0e19c8382895b2f8452540e597c20392146c2af06a1031613f84ac80af03141e640198032015c146482d905a1f622cfc59f13251cde39b8312906702f4057482d905a20ca47fc8ff1115209e413813d105523fe4b6813d131d23ee11f80d884cb06a410582650cb219ae346844d0cd5) (ReplayFast.packedGroup 6 0x21c2ee880d00aa021c1f580b10249054e4b5813d10f904963e9813d100902c602a80870162017c11481ab02ba15f407586750bbe248c22387011006004c0928c03100d02c602a80870b962042043c1af010e01542ee899b0162021c02a85df0b96054c1d082050a92058429788ba82c306e44cf41538bbe03ac1f58675070e116c448813d139223ec4e040b19046021e02a80b10bba172c043815302c2223c04e84f50de61134270896282c317744ce4153810e01540588161074208142a485df173206e43ac88ae81c708dc071408780aa02c42e5808700f2177c2ee80eb04520e1c0da899d0a9a15f40d58277046e2fb437a85f5042e228445c88ab07b2127418d821b00fa054a10bc53303c506d602a80eb070e02c404385df040a0e840b08b99037225ac22a88ae82c302c410280550b96021c1f58b9912d604f44594087845203ac02f8801079202dc33a85df0bba172c043839d133a10c444c88b9057222ac19f86b8810f08a4075805f013a01e410283a102c206ac13b8087046e00bc25a8bec82c308a407582050742152433a85cb100202dc03c85df02c221ac5c04161917a17ec44e40b180aa02c42e585df0bba03ac1f5848d10b205843f2883b09ea1bc437a8b590bea212c0da8843070e09bc41641b580ca0c6a0b0c0b100aa0fac40b813d0fa902c602a85cb0bba208407585dd00f2177c33a82290162200405b81ab04ee08dc0a884310fbd02c641a885f10b6119c2a4884f07ae14b409c4055835e06d449381b5124206d402a80b10bb61ffc43c892307361ddc34e867b0d2e02d45b1825502761d0439e891d123e0d64112891b042e248c48d849d0afa0f4c1ed84a1034e058403080d3022e24641dd84c505860b543b84225845201e402f82a1044a033c11b87f8816306d40588928842f15f41e9839b07e21a640ba86650d2e2d8c2498637076e02e405d8063042d06d60d7823f036a02c44458983072a0fa211fc81d036b06bc11f81b5112108fe0da81af0faa0e6c108c7770d36113453c41b5816206d41088433133d08460da80b107a610cc609869b089a0fda0dac82300aa176c0d580b104220f4c1148079042a200413b80b7046e10c45bc81b516c61a5c1f9833b139d085e1e7832f093a1664175821d051617ca058c5c500ab01544c780b1035f08a403c81ae8163015449080550162085c13386390d02264a10bc7e110ae08fc101868e816301544c7824900aa248410b805504ce172405842678596099a10bc81d00ab01e402a8229035f06ac51b4055835e015418e41cf8a6a250a0d7c055039e039c1148079035e17820e7c1cf04ea085c17e82bd10fe1b3443e42bd813a081415e8c0911610af63278776842f015413a81cf045201e410b85e1036209dc11b82bd128a121443f42bd846e28d44944217842e08dc31c861d0d3627741f88b37075e2aec45842758ffe015448581cf045209d41e983f10d361a3415e821704061a1a10bc079042d0af611b8a35104909d613a87e680ab0154124c0e70491015602a81cf1202126202ac24905fa015443f87e711620a3e04e8205181101560e787770d36113414781c70a7e0f4c02a428f8492073c3bb869b0d1a0bf43e9856f0fbd050e24e8143051d092603c8249044909c603c819c84d30ce415e4217987a09da071c6a100f3085c03c85d501c608a41798079039a08a4073826904e2166c1d5816901f608ba179c0e705a604b4179424787a21b62071c0e30baa01e20cbc3d1079e25aa071c21700f2175c071888b032e091c07181f904aa223c1b283b38a2a227a1b2c33b08d213643ed87e907a22932071c0790bae038a139c0350c3d038e123819703f2095447f8273132a038c410427387661c5c1b8854508a62092123c27300f212ec02f8229100209c4123431d930e26741c783cf0a69091e55781b783ae05b20cbc5bf00f301e40db80e7036208a400d82470c260eac07c80f701f6065c39584fe836f085c0db415781320c7432881570c1e0d94059421187a620943ff88cf102d06de0db899b036e22440db84190422267c03c892711d2177c4c844198b9201e20dbc079042207e40db438390420bf43ea41b7836e0e0c2e484190bbe263a20cc4190bbe222a20cc3a10bbe0fa6490899317461a421c1c5df103906de1e981b707361ddc34d844d006a29e43018878836f20843ea87ff11d217244124079842e01e2071c09908a501e6114807907d202f41c1807901ce038c0db87c50f8e184a0dbc07901ce038c13483ab00c206dc25087c30f82184a0dbc7110e1e184a071c079017a0fa41148383036e01e451482550ac201e4514846901c506de03c80bd07d208a40db83838b9630a409a82f3839a039c13482710756282439580f9083204620dbc2f300f228a412a83830bfa14540db896a87070bcc03c8a290875038e0d380e704d2038c1d58b35062a0e0c395837b13b510ee23481a7006a039c13482710756018439584a10ca60ccc4b642f384aa01e41228a29039e0bcc2b440e381ce09a413885e107562cd4395837b0712038c591843b0815038e07380e28ca72a8c550847b083201b41a945698ffe19bc40e4079842201e2229c39b08a5158628a89c28a5f17ec44d44d996621c5c34d837109b1120e1e986e90a5d0ece28a896e816326342a4856080f301e4492899b0ad2)) (q (ReplayFast.packedGroup 6 0x47c06d80610276148208fc10701c608f408f412b91ba038c08385d90396163c2068111035209540958095006a01040d984f1154904ae0d4812a8223041c07181a9013208f4088811f01b60184161813b898a04ae1038a72823f2d8c32a820704c50446083826d01c5041e46e853711ba05541578865001a041c3f688dd0bb2055412a803711be06a44fc410781ce2382071c0e311c9039e07188e50fda082c46e81cb11b618b42c382370476219450f88c081c71fb446e85c711be23740e5810711b6038c469852d0b86039c35a8864820f23742e188e081cf03a451f84a311c2072c46d8b991181038e2e588dc81a708f404c873a8163101c34a409b8a46164c438408b873602740fe81e504c6047c0594087810e01f40428ad4810f2b840458ac480f30f4c2be82b10b29011602285d1008a175c04380e700f2263c03c888f008a021c2df8821042a065c0924079808a02c403c81ab0486034c52888ff0ec2026a069c0790162090c0438045035617542df825505fa038c17e80d30fa9038e52883b30e52026a069c3990a16038c34d85450d1a034a071c2fd0e5e08341b28a510137017c04d40b1810e039c07180b110f1038e04380b101c6039c44740e3810e039c07180b1008a16742ea888c81c7021c05880e70fa902c60588087008a16fc07180eb131d038e04380eb103a0e841f440b181a2021c02282fd016220341cd82a112620f442df81ce8163021c06882fd008a16fc4ce84330705021e02285d1008a175c0228087035e02c2069c3a1054502c611581ab016223fa043c087035e223c022822b00f2175404385bf035606740d782770162034c11b825507d617541d984f708d2038c101887881c715141cc8a0f075a27c2069c4f71102229445e88bf07a20e6428383ee810f01142e88079008a08ac0ce80450bae021c069898e810f034c04380d10639034e02285d701a6248402285d501a6248c115833b07320fd434b81c9020e1ffc2a280e309ad041e06980871251034e022822b010e175412a80d30a2a263447489c500be12ec400843f0b462fec0e989ce81a7011411580d3027a06ac058896c81a70cec1cc850713c102c602f84bb087e06dc2d140878b7e011202ac69f0c6d011603c804500aa08a4075819c808b015412280b1112201540588087048a01142ed888e808b02c402a82451116063402a813b0aa202c4122822900f20f4c1cd81610356090c1f886990d3a05d433d804501a60a04029872f0e461ca409584f7093a23e42ca81b1020b018425040d394a215440dc809f0016052c0b58167007a041460b8199022201841a984a111520c9401a8106813f294404f4095806a2882022c18d07360f4c02a822900f20fc434d844d048606ac09d80b1048a017c0a680450e5222bc01a81870a46034c44b83370129034e0c180d2830f0f4c5c140d3874e01e452885510af211c421288f103790116058813b031a058402f839b07a60154114807907e21a8c306869b0cce1a5c0e482430356091419d8045050209f4029872f02560bd419e849b0e41011619d805f07360f4c1f8869d0cf629442a88893012a011425081a700c20ffc0c3842b114d025602f814d008200d400080d306a901162be83d307360fc434c817508421a7433d86a30c1a2d641d382af06760b945288551006a12840d38061012a061c0228019092e135441b85a681a70b6c22480d2831b02c402a82450fc2015409d85510162091403c8161036a090c52887e30fd21bfc3ed818d041e1f720dac0550aa20914114807900be1f8c3f486ff0dfa0cec2be81ab04861b7434b869b0d461a740e486670c1a19ec3ef838f034e06d43ee82db07fe126c3ec41b583ce133c03084f9092e061a0b0c5c50277021c02a8245111e02c6058876100aa058403c82430bb629442e28551027602c40da820f8602013c04f41b5836a264a0dcca5100b2212446381f4809f016402740d394a215440dc86cb09ce0bc421280d30af106e65288110836b263401a828712f1060e29d8105052212e423a844a82c302c4043898e827702c440e40d386f606f2058c0b101a604ec4b983d1024904ee02a822900f20a840ce40d38162208a04fc8c7013d02c60b08183016201542a883d307c2021c0ed822900f209540d58243033a176c5288215185a1b7434b86990d3a2d8c05a81c902ea19ec412857d1036207c38488170276127447c88190b2a087432686490602066410781b1098a0c2416a85ab15c2034c11341b18a861314252837714ad061e0b581990296061c04f41838b8a02c6058816187a6049632f8c1281632084043c0b11322021c17e80b100aa091444840b180aa049405882450aba23fa0a9c20d0c7e09aa092c08705fa015412286cd111102c6058805f0aba01541148079082606ac121814d0bc212cc3fd816d02a605aa058c0550162091444580b10b92207404c898d0ee6260a058c05f00aa08a403c80b1024a06c425987fb02ba05b40b58243029a054e0a58105118e08c45c4855503e904962ae85e0816317241cc808705fa157402a824509060e0a043c055045209c202ac1af00aa021c2ee8925010e249c02a8087016204942ef89230b96054c0c1891e82a72204497809909c218445ac84411275049602a85df010e248c2e580eb07d619d431a818302a502c6043880f00aa) (q (ReplayFast.packedGroup 6 0x4ec022805f00a600ec02b805506760c5432184c509ba1e1439487cb03761eda02ac03b008a015c02f80770ef204ec3a6875d01de06ec34b84c500aa20c203bc0450e3500ee01d801c808b0114074808f00a60a0413f80770e6d023e022801d0822105c047802b00a603a42e98479017a08d4096828104fe003c03b831301c200fc0c4818f0b3605a40e6811c808b0074022805f0056006c2f440c5817a03a4067408f80a60a04211822f168d017e2c2805307ca0d6c14083cd016e04bc2de85bf003a017c01d805680bf1c6c029842309d2031432189cd00c20c54439869716c6035402f80a30e89017e59c874280af00ac39387c2805700ac02b87608057176401540578056006c01581050276015c3bd8709006e017c1e9855f0e39015e384839b00be044c3bb80570d46183401581050276006c029828104fe103c03083eb001e00fc13e80ed0e4200dc19b88770a36023c54187230a1e0ba4544411380be04ec08983d3005604143848053050209fc3d28791006e0cdc1cb86970d462d8c306840f00c219f400d872f0c06096c31b41138b8200aa02fc05f0056173401585c10f9d017e015805300be0d0432185010fe1017e015805f0b9a1ec202fc05f0056044c00d872482271c241f5800f0056041401f813b04fa044c01b82851506006c0764113805604142e687a2820b014c13e811280bf1c2409d874d00af0e6c11e86df01e61bdc2d584c50c8623d418a806108720fd202ac06111e900ee25d87ee80571c2401585c30056014c1f2803b017a173c09a403b82761d3402f802b0076014c1d283e50502107420f835b00aa173c1fd81390b1a015a02ac1a904fa014c2b6841d08220c5419f85cf07f212f408280351512015411e87b3093a1f3a02ac053050209fc53d8055150201840bf41058022003c3908723122a0f7a02fc27d00a600ac01d856d0276105c20887850f3600dc23e805f040e0cfc3d48a190f6d017e13e80530ada1e6c1d2828104fe0fec2e180e90f961ca411e819300022ac41598ab48077003c01e402b8eca1d741ca87610676142c34e867b0056125c0d384f9098a23d40308035053d00ae00e87ef034e1d843ae83950a161a8c30683cf067609f4007805f098a13cc230802b0126018445a803d142900ae3b0833b0eba0e541e7805f098a13cc230803b0a161a8c306802b04fa00bc01b82cd142a1e4c45a806101220ba40be405f8ec2041447a403b8ec21d741ca850b0d3a19ec19d827d0b4e13e423084c50c8623d450a806103e100ae1d3813b00561e143c187810ef60f3c261869b0cce113401d402b874e00ac3cd87b70f7e0f3c01b82070cf100ae1d3801d0276014c13f81a9029a03b40a9802b0f320cec59b869d0cf6055402f89e5092e192c27c41558846284411788b480570e9c09d814d01da003c01f837b003a00dc19c8155142215c42bb802a82ab108c13e805f0a5604b411780530502107420f827f062628742da858c82a7014c140827f0f2e1ed401b833916620a7c351869d00c2183433d8313116a15ac262835700a213e424b89e4829b003c1d3803f0aee0b3a0a4c57d0bf1050e093811e8277011400e40cf818e033a09cc107018e014c20e8411116a190c2e784dd0316060425e811f82d60072083c05304fa0a0452f40ff80be0072077c19707e503ae26e864280830e6407789dc803b1fb400e88d301d6041c122886512120264020839b003a234c08385bf082a238a00ec01d013203fc0208111873618f4461401d803a23940758111049e219207fc0410736047c04c80ff02571a6c22688c2823f08dc088c86501d603fc351860d0d3611343468041014e2874030811111be0cec4364111803a23942dd88e311b604442e088e0822314b40a940ff803a2394020839b0eee2cc447588e28103020404680fe81eb241459b40eb820e03ac46988c100820e6c07a88e302221dda07ac5bb00820e6c46f8905166103c607880f503c1041e00e88e481d7007447288c101d6236c02083790b7e238a075c8e1003a1714472401d803a236a069c3dd06de2d0200ec01d020e034c469804110ca02f43f6808b178a230200ec7ed00820e3c1e780d311a60fc434b81c9047a047c1b580ea802b157c00e816f002a0d82092c127019d047e02080d311a608f407987ec820f041c08f87eb01a6234c11d8041071e0f3c2f783f081170e3c1e783f10d46185c34d844d0d2e18ac11d808a823f041c020838f079e0fc4088c69b089a010453c88c0820f010406983eb01da034c020838f079e0fc435186170c1a029c46980410fda081c0d18263046e147450e88d900c20c9443640eb80820e3c1e783f10d36113406988c311a5034e12a814901a5039e1c783cf0285034e0698041079e1fb4092804081a7034c122886481c7026c2ca40d381a6010446088df09b6219407181d511b1038e020832500820f3c27187ec81a7230406988e30afa01041c783cf0676136c1f788650d2e02f40e48a2511962362069c7310e66010411684db14722192020c8dd0396010446980eb02aa034c46d852d07ae038c2a2846d0271034e46e804111a61774470404181ce23843f688dd01c6041c2ec804101a606a446f40d381a60552020c04107f22372020c8dd0bb2237c08380e3070a044408f88e70082143208fc12b0352041c04c80e3047a) (ReplayFast.packedGroup 6 0x1cc4b9862d102d01ce01285d912e101762ec8962801b003407485d90b5e01743ce808902b9017603f800d0b8e04ec02e85af010e1e54039408792ce00160a8800504ae2b0203fc00d0ba604ec2d787a100e708bc060400d80e6174c09d805d01d217642d78025001a01fc42e89c704e6274203fc5c70ba6031402880250182018403f896b010e2132060c5d3018a03a42ec8059018101fe028806100fe1ebc3898087865a021a03fc06100a20384036823700fe0f54196826f050a021c163886080ff20f44e08321010d01ce2e385d30276017406280e90bb20094039839100fe14b4220868916b2113c368808901fa031c09a40fd882607e447e863f0bda1c52063c06100a20384036823702a225d41968317010e211203fc073027616bc074800d00fe03a42ec8025068e244403682330f5501fe04485d301d2176401280c100c201fc3d5822e8183292c09a80a70432104a044c059018901ce06280590112031402880e90bb216bc01287b9020a04d403080c100e502262e3813b00ba031402880e90b5e0094063800d01121aac105803701561854304860f039225ac08a825915022df45a74089818a03a4012896b0e1a213c0708105026a151411b806116f61bd42fa80c1118a2102043c03704161ab203fc26f0cfe02d44628273108501ce42589bd12d61afc4e5405d8bb201742e989b50bb201744d880e90bb2009402e89a507b216bc4d08787121e031402884ed04de0a1414986850ce62d4c02c89ab026a0d1c03986a7007e00dc55b405d8bb2031402e858f00fe021c0a88ac1046e07e420980e0810f009404385c71351021e062805d01d2021c02c85c70f1e04b44d6408780fe031402885af062e251a03fc0c501d21dfc02c815c80bb01742e989b280bb01742e985c7136d01762d789470a8a031402885af004a174c0d789a70f160f54137828501c208dc0e8404982c6098a012c34d004a0e8c0dc815b01fe05d417d4025804a0424063834d01fe05d417d81b9039a071402e8183009203a42ef85d909da05f408f8089058a308c0cb818903da021c03f408981fe0d340ba82fb0372056c0e681d701ee063c16e83c700ba012407485c70bbe17642768088804b03fc1a6817505f606e4063815b01ee017400981cd03ae07140c782dd078e012407485c70bbe1764276817d023e0094044c56701fa2ea4043825301be2b4c5548089086900962e385d909da0b140128197031207b404380df162d06e606380ff02ea05f40b64087899a1a9404341af934e0cb44d1408786e61a9a03fc087159e2b7403f8b1a811b268c4d3830507fa0ca2042c08d000202140dc8a76811b06bc046401b89ba0d1c00d830f05c20c4415680fb0025072e067838c803701d400d41b98b6213aa013c953129e0bf44414021855e0cfc286803f0042009a0dbc10b0c0a2d8c05a84c8810b021403f8a6e835f020c0d7408d9282023441341b586620ccc4c641b3932a258c1e0897c83630a7415b41af8b62250403d8ad081bb041406e415f82be13520d6c0bd031b049c0c641ab81fe05841c5419d8caa1be200ec9e70039013e027801c82a7054c00e405d80ba00720cdc3cb00390666244801c832f1fd400e412f825e00720c7c57f00390636400801c820f041c00e418794aa00720c1c7bd00390606437801c81d703ac00e417f895600720a5c14b0039016602c801c82fb06b400e4175896600720b6c16d003905ae25b801c82d312bc00e416782ce00720b0c4bb00390406080801c82bb08bc09a41558d9217a204fc551019e07d2007c00f013d054e00781b88203003c080414f801e0c020a6c00f095101b6007806c8283003c456413f801e278a09cc00f118d04d600784ac81cb003c072412f801e1172086c00f0219030600780c0825b003c268411d801e134a089c00f17e9041e00784a6820b003c5f040fd801e11ba077c00f09c903ae007814081c3003c50440cf801e2e22058c00f09bd028e0078622811f003c2014013801e004a03bc20d03dd015e258801c80ab1dd439f80538ab203e407e824f014e07da026c15d003901160b4801c8077111c00e402b81d2029200dc00f01f60132008c0a304720e3c058400f801e014c008801b068e23ca00dc011082200ec20e801b09790046007802b029e011402a80110c650156007814f0822014c23f8755001e053c022803b00561d5c13e80570f9a1eec3e48467050a0cac02a8b2880af00ac3b2876d027e1d72022c045001d006e007803b083a10440a784bf020d0046208800f0056014c23d847e801f00ec0158053050204ec02b808f001e1e343c487810efa14b40cd877b086e01da007c08f00ae014c007807700361374321831501de1a8c306801101c2122c06740e180a6137447a80610c860c54140843700561cb43cf401180ae023c00780770036004401587ad09161c8a008c053050210dc070400f807600ac09d85eb0076023c3d886fb0f7600ac3e6805700a609f413c82810022003c00d843709ba0f7c3d18643148e066c14285271602143c2898aff04462bf2070c0570eaa066c3ae40cf8a5a1c92047c87700ed015e015803b027617ac43b8057003601de015803b00bf04ec2f5405587f22bf2022c05500a500ee029803b008a01561a380ea808b017c3bc813b0e9a01dc015876d0eca06a452c87088077)))) (q (q (ReplayFast.packedGroup 6 0x5b402680250316066401fc15b039a08bc076401b8036012c01f817d0089066e0be85190316050a09dc13b0335047e09d811e829b04ec0a640278276009a06fc13b01bd06be09d8444832b04ec2ad418f827612420c6c13b0761062609d8850808f04ec02340ed827603b20bcc13b129505a609d894c82cf04ec4a9416582761d2a0a2c13b0e8d04fe09d8916827304ec4a4412b8276204a08cc13b129d043609d874881f304ec2f240f78276220a057c13b04a5023609d895680ef04ec4aa407582762542025c0f7068e1374034403f8a121444025810d004a00fc0bc86c7009603142e985d9092e04ec00285c7068e00941f580af00020cb44ba896b003e1f5c0468077121d012e01f851102ca046402580f900ea004a090c13b043104661a3850101920dd207cc0f9023100fe0b48347004a140423f803f176e0ab4188410d8036059a003c13b000d02be09d818e812b04ec441820b0fa9021e33a8004805304ec0128546802b1b8c1344005810e005404a810d017a021c0148015035e1704057800512c504360148884810f021c4b04029810e25840d7802912be00542e08963091602562dd8964805300542e1802507d600a2043c815012a221400a81af010e257c2e185bd12c606544b24087902a06bc043809d020f07f422940f3820e2db204ac0951029021e0438918812b06bc043809512be234448c4095802a170c4b181af0352021c49c8918810f021c00ac01512cd021e0d7808701e60434001848b12be04844ad8815064e0fe404a4121835e021c079810d0916257c09e8959067e0b6c07f86b881e703cc086c053110903ce07985c312c503ce40a81af12be021c049c39b0c5e0264095408792ca021c2dc8962810f259402980870e3e03aa043c9650b7a16e42c2895f09da0bf42f8840b12b60d542348323160500560c6801512be173c4b1808709da024c0d78189102a074c29481c0810f00544af81d1035d00560868087102a0e6c0d7874f0ea6257444283cf166e08f431e86df01e606ec0a286970d321bdc2d484c7099602e405d883116b2152c00a410d810e043440a839b035e024c05e8b310d2e1a6c2268a2d0ea2246409c8551042608dc09f8120821b04ec04384ed07d61492043c1af07d6021c4b1810d12c106360de818d12c2205444281af035207520c6c965037a024c0d7818d0afa06242fc81c1978e24620c6c13b038203140de85a50126151c38580ff0319070609d81bd0b4a179a0dec1bd021b05f408641bd835e007c0e0410d835e007c4af81bd012625745968815021a2464109820715cd06f60d181ae80e7154410980a703e601ca0c4c1af03522582049c1af0346024a0a9c207006a0332090c17712b5024e0d781d701d2257c05e88150736024c0868918812720544af851d16e6256c0308189064a024c6198b6c80e7092c0a98121037a01ca0ebc885035e20540eac207035e20540c480cc83a706bc4428a591029074600f8960838b007c40f41c1810e258a0d7c13b128d01e624f853100f101f603e8116831b06341a840878aba16944af81af12be1d44239823b023a2462002c8850276021c002858f0aba1792043c005010e2464029c0530239021e4af80410a5a2572002c005110a082c4ad8195010e2e644df801f0c8e26ea043c0870a0a24b20cac0e9147e24641058b9912b900160ca882f0fb214b40748005088220d45ac8a3f0da21b4c401414b88d60ce4506410d83fa0432072c0bd01c901ae02c806b02962d5a0aac13b12460cec492820913c20a6438b869d046e150433d89e9098a05520c6c04f01d204b2093c23701c1020604c839b0102180c12e81c4818304ec07f818d02c207340608bfb038217a207dc12701f504e60938138829b049c0a64073824e01ca01dc1270075061e0938186809b049c02641cf824e1b3a060c127018107360938a5282db049c0b64167824e059a022c127008907160938a7e817f0b7c05f41b9824e2be20d9c13b0bc506be442896312ce121c40a40e38caa1aec37080e304c5067636189ff04c5066e3b78954832f10f40f54113814616da082c105022503ee07b80fb0089053e0a786630025063e3b5801f0c4d01a60a78068823b02f408e4189806a289a0abc0ff05f1038607080c482a303fc062414d815e09442c283e70b46125c54684c50d920b041bf85530aae01ac1e6814d05c504e607082d2826f04ec28b411f8346069c4d74115804600f2086c23b04c6195432d81c908022d040e14109847a1abc0ce410783fa1882071c1f901c504061e88a3a81fb298c13140cd813208f413180cd0caa19641dc81c9089a29a42d4409f94a2027a03bc3d700ed031e1eb842080df0ce415d404f80de013a060c13b0335022618f82b480ff03e409c405d814e0432014c963027a256200fc00d0052174c2ec808900fe030400f817d018d007e2ec85d313362084014857d01321da40fc80350346055c00f868b12fa131402e834707d9031e27688210132081c01a81a302ae2a74345872b036503062ec85d300520224447807f87d604f43ea820b07d604f403f8890811300a42e985d9047a18943ea88910a8a082c1ec80350346222439c81ef026e1b5c17482e70fed01fe2c3888880e7041c0be810080530034012896b0ba6176403988a111461f6c10580290b0d01ce012896b0ba6) (q (ReplayFast.packedGroup 6 0x1b43ea40af8082209440c80af01a6039440d40af8082209440c84cf02560c7c057804903520bfc23584fa815f20640208825025603fc05740d380b2010427680d303650396267812b0092004419181e70376087c3ff80610faa1a5c05386311439034e02088250256075454880e903a1010606988230082170c41080e50506206c09583d70a5a0e4c1af8b590da2158a072c04101ca1f5406988230b86208407f881b01e6125c07a82f508820b6c33f881902360194193846281eb010407280d31046170c1fc811081e703fc1c582f905f6206416a831503aa019422086931715010609580110ffe156407287d501a6208c024848b10421c14126804081cb03940a8804881cb04ac38283eb002204743ff40d381fe016402480a31035016609585bd104a016440b81ab01fe2064057c0c503a1016602c85cf1041022608487fe80b316f4412807107d61c1409e87d5018a03a402c813500c210b40968818810304ac0d4882504c201c6382812b046e08f407087d48083084c08f800f01da00ea008c0490102022400888210d520102008c0af00ea06a4024833b01120204038881b166e1a5c0e481bf104a1a7433d86a30c2e1c1400886f90faa08dc069825f098a13e42c9816e81a702f41e3806b020902be04480810092206c59b8697039206fc045c5c11049022604080890091020604088230092022c4c44081809201c4057807501020cec38187070442193406988250a9a08ec40d86db071e0f3c59b882103be1b5434c8539098e132c1da857b0b0619940c08b930982205c24b828881a70124040870500ea06a419d85b910420e640ff89e102461a6c3ea868d017a27d40a640af8b9a16ec02480af104a208411d86830df102be2e685bb0092022c024839b1316034c4c340a382de06642918283030d022e1c780f480e307ec045804900e2206c4c4808102f616ec4c5408b809201c440d8089806a03ca038c049034604ca024c08b0ebe2074044898f009216ec03a859d01d62482024c089009204844c880af01c901264c880e5014601c402440e58112263c08c888b01da000a024c00b0112263c08c881d0346022c3af80e5033e08dc0248920814700f40448119103a081c01a81a3153a05f402f40898232207410380350346022c2a78089111603b404c8983072a1b0c11b82391242084c1678a2f001d022604480af1241022605e8119103a022c3af82510b8202240518104820f067413183670dd9022e08c89930116222c40e80f18346054a045c11901e202bc490881d011607ba078c75f023204742cf40af8ebe0472052c5c100e902262d28081014a263c4b6807500c6222c0fe809d106616e44bc899105ae0f640448671006a1134059808b872a260a024c1fd0091022604089930116020403a806311160ccc0d481fd013a08dc2dc8833132225e41a9849d05d60a0c044814113060e5434881bd0c2a018433d8a1d09fa0e2423081e4814b167403a408b80ea06a40fe803501f9018e0d481fd01a208e435884950b5a098c1d783b70caa195c0b18b6313d6199431b8061001203b44c9898f12f216e4274804b13222fac189896d182a073a004c239035207f4131865516c618dc03180610c5603c432c844d0cae19944f581630d6202ec05c83b7075e16b424a80d103b61acc07e83950066020c03d8009014a03fc0ea8ad7011602ba004c2ef05da10bc13d8008814b25d42e189708117170c4be84e900960c42040c09d020e01d60ae89990102248c40f80a5131a01d40458984810302043b1811c82bb0204029815c83df07f404e803503461b0a0aec081103e248c41980a5131a25ec192812f94f211445b640a5903e0204074812f0ec60574052801d036504be04085cf0b8614144918075130a0e54516860f0392266403a81bf132d028e16f806a81270d8c291812e810301d40408997111a028c4c68093103d028e03a80810146265a01fc175007d047e2a8811e83330e3c0cc413b8b4a04ea0f6c2af06a907ae1578296800b0b4400241e5859200120f0c33d000907661a2800483a70afc00241cd88ee00120dac29100090656154800482bf0a9c0024141874e001208fc0a702810446240812a8147207c05185c313ae2652079c62f073602740fe8b42814701d40d1881f006a081c0518395010203cc45d88bd0afa06540ce40f380ea207c0d18035040e03344cc40a380ea207c44689cf023e054a040c0750102266405185cf111a265430d881e814702040ca888d103e0264088898c810322342c285b90b7a263440f815f172605840b5817f01da1d8c4ca896f0146082c0da83d103a6180c491802f04720204079415f8b42148c2de881f0b72161444680ed02be26344b78995036a0f4410582470a8215240e9892282bf148c4c680ff039a0a0c0af898483af0df4330416d869e00120b0c16102d907561a4800483a709042f8897a808f0fac4ba848d1126011c4ce41d1870a1f520e0c3430009051e1ca814706c106f6461867710d900b6156802c83330f3c5c2418b869600120b6c5851725056e0bc816700ea04e4216808c825b00ec096412f8426076445b812f05060d82097c0ff0dde0bec02d82f504ca04bc06783c308ad050e074803b02b901363108b6c80970a9400240458746001201fc02501fe01340b6804508ee00fa022c0ff0286) (ReplayFast.packedGroup 6 0x9c04c84850182140c0c7401d80b6007c03b8167021a174c01080f701d203840d6801d046e04d4030812d02b500862e9807507d6023400b813d027206ac0bc818d0606035c19380a100d217d41dc86f51759007e02d8021009200ec00f80750352011c02f8769006202f407480c501c206b400e8051046e25c406e833300c202443028177025a25f202fc0210092005c01d801f0d8201d2023c0171336296429489d3112100ee00b802100921dd44ce805b133e00ec4498099008e009403a81ab13020e8402bc065064e06f201dc20b017a003407480c501c201d40d6803b00a208dc0d4897501ba191419980610c15008600b8021133a082c01a80170cf20f3c4c54021802e008403883eb002224943b4811c80430fac008801700b6121c02b889101da03042b2802080af005c10580570a8a1c5a02bc075017a005c10583eb00220e6c0be805f00ae03ec08e891f166e1a5c34d81c90d1a23f42918b930af60f1c5ca806b046e041202fc0bd002e0fac008805b124e14745b9897f00c20c940398b6c80b7016c02f40738d461834436407181e2223a02dc07100b601d40068025003e011a038c05b00ea059c02f806787d6003401280f7027a04e202fc58f01f1016e2c784ed036500c644780f1002d00864438bc71235004e276858f00be004c0018031002e00844b880730cd2019c02a832712d1008619980310042004c1f5813d002e261c1ca8017013201544be80650379015602581c10ae5008600983eb027a005c04c84e10c222d641378986802700c40018055110e223c03980170666016a001c0550006223c00b809500e1000e01884ed0026000c03f81a9004101fe2c7805e8043005c04c8087006e0082039c49d0062015400b8073110e06a404c80350a7a164c22c4079802e082c0384073802e00c4105805500e6000c0384073802e00c41058055002601c6314888880cf00c400b805b835219ac23486bc802701540768017013200c40d48013006e19a4010c1b7004225f2009c04503aa0324061806700e20bd41e1805b002615641f381ca8027016c0ca801280cf0f9c0da803300e2019c1be815f011e02fc00940718b1e005c3ad84130ed207e43144067850600c400b80990ab20f9c00982df05ee125c03883cd0af616242d9808f00ce043c22f846100e6261c103803507ae051a039c1a9002e082c08d88ed12ee181c01a810a80e30e041ae83c501dd019e058830a806706d42ac83e7015206541df838d06ba03ba018c05502ce03dc0338049027a04e400b809902ce05140b2858f02d206bc1eb8441081219fc0b98037006600c45b186e700d20ee405c80bb177e165a034c01701321b1406a817900c2012c5a4406789da163c1f5805e80b311040b440558b4a13b42c781db00aa093c070805e808317dc19281b904b22ba201cc4c5022500b601c833907f20002014c0ff0145005e0148049002e208c02c841a802f005c0208820802f005c03a808b0052012440d812b00ce2cdc34b87d5002e01d40168817037620c4262806107521adc40c40678052005c03a812b002201cc3ff402d8052012400b8075005a208c2e688210732147c02cc01700ea00a42e688210b76209402b812b00221ffc38286970d36072434680590a462e4c2bd8b95047a04743ea4059825600a400b80750b7620942e6882100920e6410488fc808300a4213402d805204ac01687d500221ffc382811c805b00a402483d10e0e1c0c095848b10420104412823d02e202e440d838f166e06ec03c858b0d2e1a642a5883116b200b4033828b06c100b60958029002e01d400887ff0e0a206426e804f002601fc0678069005a123c0ec4041802e0292014c01700ea04ac1f5800d038a00943ea8825102e170c0ac40178e0a005c01481430fa900a600b8059104604ac1f58029102e04f441085c3104a02041d2849d07b20f8c3828041098a133c40c81a906660224027857d047a15440718b6303922dec1b880db00c201fc00980cf03ae008c0164041802e0164411812b07d600a440b813d1042170c412823d12061bd433d81a5022d005e0148817002e206409580110ffe01241e887190d2e2d8c05a80710faa280c1c283070082209426289fb104501c600b88190052205c02483d102561c6434b80b500221ffc27680bd014e2dcc030831b118a0c646068825053613142ac8bbb031205041df4017825600443ff80170a3a1f5200bc12b002e208c00887ff0092122c4108551042601040b88825049a01b6027800e80830124095848b1042206c1c78029102e040434e867b0d32199400887ff0426154424e832f07a20edc1dc82eb01ce13bc31d8141034a026a00bc12b00221ffc038804101da007409581a90faa01240148817065e206c10f86a30c1a1a5c036804b00221ffc3828831026201842628313039e004c067807f00a2005c016407190ce2092036c0490052205c5fc881a808304ac008851d0ffd00a6095806d00221ffc0148049066a02bc16d8041104a1c1428e87d508521314027814e80db03fc01480af067e0b6c17a8b45088607aa014c0af05b60f94020882509da012c0f08b5f061a1314030806d00b201c402288230052240c0d980e90de21bdc3ea8b590206206c51580db07ae1ffc1b4809280db209402481e100962d7c26282db061a1c14095881b0376))) (q (ReplayFast.packedGroup 6 0x8dc0648361001e002c021803d07f22aac538836d06660062006c0171316033444440078006000400b8007001a0cec03a85cd002a00443514015802e0e6c2c04011802e0004103844f015500361cd81a3040e2db4026869b0d4608dc226860d118621b404b82d8800f0fac00180170002081c076800704260014167848f0281001e0048017123e17fc43c4005800e081c2a88213059e281c08a4001800201240028139002e0f4401a800d0abe03da006c003001204fc109855100b900060028139002e00d40018009027e15441f185c3074a023400685d90b9e01d403b8333034e28f40bc8001091e012c395803d061a0f0c011400d802e00d4006801b038201d4247846b002200b45434011800a0a5400681c1000a04e4008828502d1004600b8035001a070424783f91505003600185c3011a001409c8179001a05b403a81a7147a173c03b400d800600142ec828c800b005c01a800d0092009403a81a701fe031407b8099000a075419f81b702f1001600b800d009203fc06280f7004a01d40d380030b8602341f18035001204fc2a880cb02f20b6c17a800507120df402582ab032e123c19c846b1571001607f8003001a01242e1808d004a01d40d38017018a03dc01a80cb02f20b6c17a8283074a002409f88751692064c0308005073e0054037400583221cac0028575009e027a006c0170006003400889d50d46183403084a10cfa01d40d0803e8023003400b848f0a360fac4ea869d0cf61a6c333833701fe0e6c01a8009027e004400e8075030605d40bc81b102ad007627681a708d6052c0f6846509f5003607f83eb002e00d40018009027e15440068075034e1284598833b00c21a8c34e860d0cf6004400e81e102f2042c5ba80f6803b01d40d380030282005c01a8009027e000417b82f5092e074c27c803d061a00cc0c640118792073c5b980ec801b050407f81cd02ea062c0be819b05ee02141e183bd0229002600180170012004400e800d009217341cd821100ed00760088003002e03dc00e85c30b72012403b83d30402197200ec01101ee005c046801d0866012200ec0090027176400140118012000c2ec80108013000c00980110b8600240ed8017003a007c06f8889072a07ba00fc003002600442e18075002e173c07481a9133e2a443238869038225fa00ec003002600442e1800900ea005c0d481491126262c00b8395003a1a242278a2c803b0f5c00b8395000600442e181fd145a07a4372860f089a16440e486590386098c3ba81268027002403a810d01ee004c0a180488027005c19d812e801301d400b8003001201240088433011a16e403b83d31015002603a801701a2076c00185c301be002404686af01b219b435d81790026070402585cf00ee04ec21881e3075e0edc0308b49062204e4262807d0c31004e00b80090006170c04686af0c1e02742704003802e007c013800300220fac009806300e9004e00f80210007009c0098003003e007401485bb124e122c024813d004a246a014c01f0052004c001801d002e16f401589268053000c00f81550091009e00b801f0026082c001801d0052009c493873f0b7616142de8075009206a419d8b3105321a6c11b868d089a04a42918b93092e05ac0bf80391519009e00b801f0026082c0088549005e003403a81a90bf60114013402f803e0044014801d0b7a2242014c01f003a00a401785c7002100a6014802f802e007c00180130057082c314891e805301d400b859d0025009e10580c501d201441fd8315038e185422686090cb2024439a82628027000c00f801d0ed2249400880130056223a009c01f00062494009801f00062494010c0110b8e0072009c07500220fac031801680070084013888f000625c400f8017002601241e882070cb9004e013801d0b8e16f403a80131335009e001801f003a005c105802900ea16ec01780490062122c01389728063007c010801d005201d42dd8079112100be00e80290b8e01d2014c01d005216f400e8029003e005c1d080030042012401788870a3e0cbc34e867b13f613144f4402f802e007c10580170132114c0244029803e004c00b820b000600844b98891027a009e1e8865c800700740138049004a16f403a80130006266a009c0130039000e0138049004a01d400e85bd0042007c00b83a10006224404c866900aa015c4bf402787d6007c010801d01da00dc014801300ea062c013802f111e25f40be8040805f007c24580788053008401b801d007600c434d868d089a03fc03083eb002e03b400f801d008e00bc041807b0c022b3409b81610052148c0948986808f007c00b839b008d00de00b801f073600dc4ea869b089a011e05580ad04160264447403b87d6005c01080ed008e00dc19b89d50d4600ec3068640808f0fac01080ed003a00c407f803b8d361134346869716c6007c00b801d024a02dc202888f112204a429181608063005c1cd850b16da01d419285bb03090086029801c803f008403b801d003e0434075402780960772010c167003a007c009807500ce01244ee869916b2016200fc167027e007c0b4828f002d007e09f804902ce007400b82050a9216f403b88c902d1007600b801d0092007c0b3820d006a008409f809d16aa05a2010c01f0042043408e4021803a012402d801f00ee02340b3801701ee) (q (ReplayFast.packedGroup 2 0x68c00b820700120e5400589290aa2084c00280e91126026405986c30c2a08dc304810b00da2602005c0070092000c1d280010346005c1038009001603a4002873f024e03f2005c0010346005c0038049002601d410380cd072a0044375868900060e9400488790aa2084c00285cf11220f5c2be8107018e) (ReplayFast.packedGroup 1 0x17006a00040d18017040e002400180070092170c1d2800b123e003407480048017001c024801300ea000c1d285c30002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21250 : (runProg 6 (evenMask 217) (s21250,get4 s21250 0) p21250).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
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
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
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
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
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
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  intro h8 h16 h20 h22 h29 h64 h74 h78 h84 h87 h90 h93 h110 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u10 := (R u74 Z459 74)
  have u73 := (R u90 (R u78 (R u74 Z491 74) 78) 90)
  have u76 := (R u90 (R u78 (R u74 Z497 74) 78) 90)
  have u66 := (R u90 (R u78 (R u74 Z502 74) 78) 90)
  have u106 := (R u90 (R u78 (R u74 Z504 74) 78) 90)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s21250 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4992 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u20 Z1421 20),(R Z6240 u16 16),(R u20 Z1421 20),(R u20 Z1421 20)⟩,(R u49 Z2492 49),Z3372⟩,⟨⟨(R u8 Z359 8),Z5257,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6771 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R Z2679 u84 84),Z3708⟩,⟨⟨(R u20 Z899 20),(R (R Z5494 u22 22) u106 106),(R u20 Z899 20),(R u20 Z899 20)⟩,⟨Z2018,(R Z7380 u16 16),Z2018,Z2018⟩,(R u128 Z2868 128),(R Z4076 u76 76)⟩,⟨⟨(R u87 Z1184 87),(R (R Z5737 u29 29) u93 93),(R u87 Z1184 87),(R u87 Z1184 87)⟩,(R u107 Z2234 107),(R u45 Z3113 45),(R Z4568 u106 106)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z5009 u29 29) u76 76) u93 93),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29),Z6332,(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29),(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29)⟩,(R u113 Z2519 113),Z3465⟩,⟨⟨(R u43 Z530 43),Z5289,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u43 Z1801 43),Z6823,(R u43 Z1801 43),(R u43 Z1801 43)⟩,(R Z2756 u22 22),Z3763⟩,⟨⟨(R u20 Z996 20),(R (R Z5658 u29 29) u93 93),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u8 Z2056 8),Z7663,(R u8 Z2056 8),(R u8 Z2056 8)⟩,Z2942,Z4220⟩,⟨⟨Z1201,Z5758,Z1201,Z1201⟩,(R u43 Z2252 43),(R u128 Z3195 128),Z4614⟩⟩,⟨⟨⟨(R (R (R (R Z193 u66 66) u72 72) u76 76) u84 84),(R (R Z5036 u76 76) u106 106),(R (R (R (R Z193 u66 66) u72 72) u76 76) u84 84),(R (R (R (R Z193 u66 66) u72 72) u76 76) u84 84)⟩,⟨(R (R Z1594 u23 23) u29 29),Z6444,(R (R Z1594 u23 23) u29 29),(R (R Z1594 u23 23) u29 29)⟩,(R u113 Z2553 113),Z3557⟩,⟨⟨(R u109 Z659 109),(R (R (R Z5443 u22 22) u29 29) u93 93),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1875,(R Z6885 u16 16),Z1875,Z1875⟩,Z2784,Z3830⟩,⟨⟨(R (R (R Z1063 u22 22) u23 23) u29 29),Z5704,(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R (R Z1063 u22 22) u23 23) u29 29)⟩,Z2078,Z2999,(R (R Z4471 u29 29) u93 93)⟩,⟨⟨(R u90 (R u74 Z1336 74) 90),Z5821,(R u90 (R u74 Z1336 74) 90),(R u90 (R u74 Z1336 74) 90)⟩,(R u109 Z2321 109),(R u128 Z3295 128),Z4698⟩⟩,⟨⟨⟨Z300,(R Z5056 u76 76),Z300,Z300⟩,⟨(R (R Z1649 u16 16) u64 64),Z6584,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,Z2628,Z3635⟩,⟨⟨Z774,(R (R (R Z5461 u22 22) u29 29) u93 93),Z774,Z774⟩,⟨(R u109 Z1931 109),Z7131,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u87 Z2828 87),Z3873⟩,⟨⟨Z1136,(R (R Z5721 u29 29) u93 93),Z1136,Z1136⟩,(R Z2177 u10 10),Z3067,(R (R Z4536 u29 29) u93 93)⟩,⟨⟨Z1381,Z6000,Z1381,Z1381⟩,(R u45 (R u43 Z2395 43) 45),(R u128 Z3311 128),(R Z4932 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4996 u76 76) u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z1431 20),(R Z6256 u16 16),(R u20 Z1431 20),(R u20 Z1431 20)⟩,(R u49 Z2505 49),Z3395⟩,⟨⟨(R u8 Z366 8),(R (R (R Z5262 u29 29) u93 93) u106 106),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1748,(R Z6775 u16 16),Z1748,Z1748⟩,(R u49 Z2688 49),Z3715⟩,⟨⟨Z936,(R Z5500 u22 22),Z936,Z936⟩,⟨Z2025,(R Z7393 u16 16),Z2025,Z2025⟩,(R u128 Z2877 128),(R (R (R Z4080 u29 29) u76 76) u93 93)⟩,⟨⟨(R u87 Z1189 87),(R (R (R Z5741 u29 29) u93 93) u106 106),(R u87 Z1189 87),(R u87 Z1189 87)⟩,(R u107 Z2239 107),(R u109 Z3143 109),Z4580⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5017 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u78 Z1559 78),Z6356,(R u78 Z1559 78),(R u78 Z1559 78)⟩,(R u49 Z2523 49),Z3491⟩,⟨⟨(R u107 Z558 107),Z5294,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u107 Z1819 107),Z6840,(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2768,Z3769⟩,⟨⟨(R u20 Z1000 20),(R (R Z5662 u29 29) u93 93),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z2060,Z7818,Z2060,Z2060⟩,Z2952,Z4240⟩,⟨⟨(R u8 Z1221 8),Z5767,(R u8 Z1221 8),(R u8 Z1221 8)⟩,(R (R Z2294 u76 76) u106 106),(R Z3234 u64 64),Z4636⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5043 u76 76) u106 106),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1607 87),Z6466,(R u87 Z1607 87),(R u87 Z1607 87)⟩,(R u113 Z2558 113),Z3583⟩,⟨⟨(R u78 (R u74 Z708 74) 78),(R Z5449 u22 22),(R u78 (R u74 Z708 74) 78),(R u78 (R u74 Z708 74) 78)⟩,⟨Z1884,(R Z6920 u16 16),Z1884,Z1884⟩,Z2790,Z3845⟩,⟨⟨(R (R Z1068 u23 23) u29 29),(R (R Z5709 u29 29) u93 93),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,Z2086,(R u43 Z3009 43),(R (R Z4514 u29 29) u93 93)⟩,⟨⟨(R u90 (R u74 Z1343 74) 90),Z5837,(R u90 (R u74 Z1343 74) 90),(R u90 (R u74 Z1343 74) 90)⟩,(R u109 Z2326 109),(R u128 Z3299 128),Z4716⟩⟩,⟨⟨⟨Z318,(R Z5214 u22 22),Z318,Z318⟩,⟨(R u128 Z1658 128),Z6684,(R u128 Z1658 128),(R u128 Z1658 128)⟩,(R u20 Z2646 20),Z3656⟩,⟨⟨(R u78 Z807 78),(R (R Z5475 u22 22) u106 106),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1962,(R Z7337 u16 16),Z1962,Z1962⟩,(R u87 Z2833 87),Z3878⟩,⟨⟨Z1143,(R (R Z5725 u29 29) u93 93),Z1143,Z1143⟩,(R u43 Z2214 43),(R Z3077 u64 64),(R (R Z4542 u29 29) u93 93)⟩,⟨⟨Z1397,Z6016,Z1397,Z1397⟩,(R u109 (R u107 Z2421 107) 109),(R u128 Z3315 128),(R Z4936 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5001 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u90 Z1440 90),(R Z6284 u16 16),(R u90 Z1440 90),(R u90 Z1440 90)⟩,(R u113 Z2509 113),Z3433⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R (R Z5266 u29 29) u93 93),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1769,Z6788,Z1769,Z1769⟩,(R u113 Z2713 113),Z3733⟩,⟨⟨Z982,(R Z5505 u22 22),Z982,Z982⟩,⟨Z2047,Z7429,Z2047,Z2047⟩,(R u128 Z2881 128),(R Z4112 u76 76)⟩,⟨⟨(R u87 Z1193 87),(R (R Z5745 u29 29) u93 93),(R u87 Z1193 87),(R u87 Z1193 87)⟩,(R u43 Z2244 43),Z3165,Z4588⟩⟩,⟨⟨⟨(R u8 Z146 8),(R Z5024 u76 76),(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R u90 Z1563 90),Z6384,(R u90 Z1563 90),(R u90 Z1563 90)⟩,(R u49 Z2529 49),Z3512⟩,⟨⟨(R Z589 u10 10),(R Z5301 u106 106),(R Z589 u10 10),(R Z589 u10 10)⟩,⟨Z1840,Z6856,Z1840,Z1840⟩,Z2775,Z3814⟩,⟨⟨(R u20 Z1004 20),Z5684,(R u20 Z1004 20),(R u20 Z1004 20)⟩,(R u8 Z2064 8),Z2963,(R (R (R Z4326 u22 22) u29 29) u93 93)⟩,⟨⟨Z1242,(R Z5776 u106 106),Z1242,Z1242⟩,(R u45 Z2306 45),(R u128 Z3238 128),Z4644⟩⟩,⟨⟨⟨Z247,(R Z5047 u76 76),Z247,Z247⟩,⟨(R u87 Z1618 87),Z6484,(R u87 Z1618 87),(R u87 Z1618 87)⟩,(R u49 Z2579 49),Z3609⟩,⟨⟨Z724,(R Z5453 u22 22),Z724,Z724⟩,⟨Z1888,Z6976,Z1888,Z1888⟩,Z2801,Z3859⟩,⟨⟨Z1125,(R (R Z5713 u29 29) u93 93),Z1125,Z1125⟩,(R Z2098 u72 72),(R u107 Z3035 107),(R (R Z4518 u29 29) u93 93)⟩,⟨⟨(R u90 (R u74 Z1349 74) 90),(R Z5860 u106 106),(R u90 (R u74 Z1349 74) 90),(R u90 (R u74 Z1349 74) 90)⟩,(R u45 Z2331 45),(R u128 Z3303 128),(R (R Z4922 u22 22) u76 76)⟩⟩,⟨⟨⟨(R u87 Z343 87),(R Z5218 u22 22),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u128 Z1669 128),Z6721,(R u128 Z1669 128),(R u128 Z1669 128)⟩,Z2662,Z3674⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5482 u22 22) u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1988,(R Z7354 u16 16),Z1988,Z1988⟩,Z2843,Z3882⟩,⟨⟨(R u87 Z1176 87),(R (R Z5729 u29 29) u93 93),(R u87 Z1176 87),(R u87 Z1176 87)⟩,(R u43 Z2224 43),(R u128 Z3090 128),(R (R Z4548 u29 29) u93 93)⟩,⟨⟨Z1409,Z6048,Z1409,Z1409⟩,(R (R Z2458 u16 16) u64 64),Z3322,(R (R Z4959 u22 22) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R (R Z5005 u29 29) u76 76) u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1464 u76 76) u84 84),Z6312,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,(R u113 Z2514 113),Z3439⟩,⟨⟨(R u43 Z519 43),Z5282,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R Z1782 u66 66) u106 106),Z6801,(R (R Z1782 u66 66) u106 106),(R (R Z1782 u66 66) u106 106)⟩,Z2737,Z3759⟩,⟨⟨(R u20 Z992 20),(R (R Z5654 u29 29) u93 93),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z2051,Z7526,Z2051,Z2051⟩,Z2889,(R Z4195 u22 22)⟩,⟨⟨(R u87 Z1197 87),(R (R Z5749 u29 29) u93 93),(R u87 Z1197 87),(R u87 Z1197 87)⟩,(R u43 Z2248 43),(R Z3182 u64 64),Z4604⟩⟩,⟨⟨⟨(R u20 (R u8 Z160 8) 20),(R Z5032 u76 76),(R u20 (R u8 Z160 8) 20),(R u20 (R u8 Z160 8) 20)⟩,⟨Z1578,Z6412,Z1578,Z1578⟩,(R u113 Z2549 113),Z3522⟩,⟨⟨(R u45 Z631 45),Z5307,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1862,Z6869,Z1862,Z1862⟩,Z2779,Z3823⟩,⟨⟨(R u20 Z1008 20),(R Z5694 u106 106),(R u20 Z1008 20),(R u20 Z1008 20)⟩,(R u8 Z2068 8),(R u90 Z2985 90),(R Z4366 u22 22)⟩,⟨⟨(R (R Z1276 u26 26) u29 29),Z5791,(R (R Z1276 u26 26) u29 29),(R (R Z1276 u26 26) u29 29)⟩,(R u45 Z2311 45),(R u128 Z3291 128),(R Z4682 u106 106)⟩⟩,⟨⟨⟨(R u78 Z281 78),(R Z5051 u76 76),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1627,Z6544,Z1627,Z1627⟩,(R u113 Z2604 113),Z3616⟩,⟨⟨(R Z748 u16 16),(R (R (R Z5457 u22 22) u29 29) u93 93),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u45 Z1904 45),(R Z7056 u16 16),(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R u87 Z2820 87),Z3863⟩,⟨⟨Z1132,(R (R Z5717 u29 29) u93 93),Z1132,Z1132⟩,(R u45 (R u43 Z2103 43) 45),(R u107 Z3044 107),(R (R Z4528 u29 29) u93 93)⟩,⟨⟨(R u90 Z1355 90),Z5980,(R u90 Z1355 90),(R u90 Z1355 90)⟩,(R u45 Z2337 45),(R u128 Z3307 128),(R Z4928 u76 76)⟩⟩,⟨⟨⟨(R Z348 u72 72),(R (R Z5247 u29 29) u93 93),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1678,Z6742,Z1678,Z1678⟩,Z2675,Z3683⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5486 u22 22),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1994 u110 110),(R Z7364 u16 16),(R Z1994 u110 110),(R Z1994 u110 110)⟩,(R Z2864 u64 64),Z3886⟩,⟨⟨(R u87 Z1180 87),(R (R Z5733 u29 29) u93 93),(R u87 Z1180 87),(R u87 Z1180 87)⟩,(R u107 Z2229 107),Z3102,(R (R Z4552 u29 29) u93 93)⟩,⟨⟨Z1413,(R Z6108 u16 16),Z1413,Z1413⟩,(R u128 Z2481 128),Z3327,(R (R Z4963 u22 22) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4993 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z1422 20),(R Z6244 u16 16),(R u20 Z1422 20),(R u20 Z1422 20)⟩,(R u49 Z2495 49),Z3375⟩,⟨⟨(R u8 Z360 8),(R (R Z5258 u29 29) u93 93),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1731,(R Z6772 u16 16),Z1731,Z1731⟩,(R Z2680 u84 84),Z3710⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R (R Z5496 u22 22) u106 106),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z2020,(R Z7383 u16 16),Z2020,Z2020⟩,(R u128 Z2871 128),(R (R (R Z4077 u29 29) u76 76) u93 93)⟩,⟨⟨(R u87 Z1185 87),(R (R (R Z5738 u29 29) u93 93) u106 106),(R u87 Z1185 87),(R u87 Z1185 87)⟩,(R u107 Z2235 107),(R u45 Z3117 45),Z4572⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z5010 u29 29) u76 76) u93 93),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),Z6336,(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,(R u113 Z2520 113),Z3467⟩,⟨⟨(R u43 Z531 43),Z5290,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u43 Z1802 43),Z6824,(R u43 Z1802 43),(R u43 Z1802 43)⟩,(R Z2759 u22 22),Z3764⟩,⟨⟨(R u20 Z997 20),(R (R Z5659 u29 29) u93 93),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z2057,Z7673,Z2057,Z2057⟩,Z2946,Z4224⟩,⟨⟨(R u20 (R u8 Z1218 8) 20),Z5759,(R u20 (R u8 Z1218 8) 20),(R u20 (R u8 Z1218 8) 20)⟩,(R u107 Z2273 107),(R Z3209 u110 110),Z4616⟩⟩,⟨⟨⟨Z194,(R Z5039 u76 76),Z194,Z194⟩,⟨(R u87 Z1603 87),Z6456,(R u87 Z1603 87),(R u87 Z1603 87)⟩,(R u113 Z2554 113),Z3559⟩,⟨⟨(R u78 (R u74 Z698 74) 78),(R Z5445 u22 22),(R u78 (R u74 Z698 74) 78),(R u78 (R u74 Z698 74) 78)⟩,⟨Z1877,Z6889,Z1877,Z1877⟩,Z2786,Z3831⟩,⟨⟨(R (R (R Z1064 u22 22) u23 23) u29 29),Z5706,(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R (R Z1064 u22 22) u23 23) u29 29)⟩,Z2080,(R u43 Z3002 43),(R (R Z4472 u29 29) u93 93)⟩,⟨⟨(R u90 Z1337 90),Z5833,(R u90 Z1337 90),(R u90 Z1337 90)⟩,(R u109 Z2322 109),(R u128 Z3296 128),Z4700⟩⟩,⟨⟨⟨(R u8 Z305 8),(R Z5210 u22 22),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R (R Z1650 u16 16) u64 64),Z6612,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,Z2633,Z3637⟩,⟨⟨Z775,(R (R (R Z5462 u22 22) u29 29) u93 93),Z775,Z775⟩,⟨Z1939,Z7159,Z1939,Z1939⟩,Z2830,Z3874⟩,⟨⟨Z1137,(R (R Z5722 u29 29) u93 93),Z1137,Z1137⟩,(R Z2178 u10 10),(R Z3073 u64 64),(R (R Z4538 u29 29) u93 93)⟩,⟨⟨Z1382,Z6006,Z1382,Z1382⟩,(R u109 (R u107 Z2409 107) 109),(R u128 Z3312 128),(R Z4933 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4998 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1432,(R Z6260 u16 16),Z1432,Z1432⟩,(R u113 Z2506 113),Z3397⟩,⟨⟨(R u8 Z369 8),(R (R Z5263 u29 29) u93 93),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1749,Z6779,Z1749,Z1749⟩,(R u49 Z2694 49),Z3716⟩,⟨⟨(R Z962 u23 23),(R Z5501 u22 22),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z2043,(R Z7395 u16 16),Z2043,Z2043⟩,Z2878,(R Z4086 u76 76)⟩,⟨⟨(R u87 Z1190 87),(R (R (R Z5742 u29 29) u93 93) u106 106),(R u87 Z1190 87),(R u87 Z1190 87)⟩,(R u107 Z2240 107),(R u109 Z3145 109),Z4582⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5018 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1560,Z6364,Z1560,Z1560⟩,(R u49 Z2526 49),Z3498⟩,⟨⟨(R (R Z586 u10 10) u16 16),Z5295,(R (R Z586 u10 10) u16 16),(R (R Z586 u10 10) u16 16)⟩,⟨(R u107 Z1827 107),Z6842,(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2769,Z3773⟩,⟨⟨(R u20 Z1001 20),Z5669,(R u20 Z1001 20),(R u20 Z1001 20)⟩,Z2061,Z2957,Z4246⟩,⟨⟨(R u87 Z1229 87),Z5771,(R u87 Z1229 87),(R u87 Z1229 87)⟩,(R u45 Z2299 45),(R Z3235 u64 64),Z4638⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5044 u76 76) u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1615 87),Z6468,(R u87 Z1615 87),(R u87 Z1615 87)⟩,Z2574,Z3598⟩,⟨⟨(R u78 Z711 78),(R Z5450 u22 22),(R u78 Z711 78),(R u78 Z711 78)⟩,⟨Z1885,(R Z6922 u16 16),Z1885,Z1885⟩,Z2792,Z3847⟩,⟨⟨(R u87 Z1071 87),(R (R Z5710 u29 29) u93 93),(R u87 Z1071 87),(R u87 Z1071 87)⟩,Z2087,(R u43 Z3011 43),(R (R Z4515 u29 29) u93 93)⟩,⟨⟨(R u90 (R u74 Z1345 74) 90),(R Z5840 u106 106),(R u90 (R u74 Z1345 74) 90),(R u90 (R u74 Z1345 74) 90)⟩,(R u109 Z2327 109),(R u128 Z3300 128),Z4720⟩⟩,⟨⟨⟨(R u87 Z340 87),(R Z5215 u22 22),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u128 Z1661 128),Z6713,(R u128 Z1661 128),(R u128 Z1661 128)⟩,(R u20 Z2647 20),Z3660⟩,⟨⟨(R u78 Z819 78),(R Z5479 u22 22),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1964,(R Z7338 u16 16),Z1964,Z1964⟩,Z2834,Z3879⟩,⟨⟨Z1145,(R (R (R Z5726 u29 29) u93 93) u106 106),Z1145,Z1145⟩,(R u43 Z2221 43),(R Z3078 u64 64),(R (R Z4543 u29 29) u93 93)⟩,⟨⟨Z1400,Z6024,Z1400,Z1400⟩,Z2435,(R u128 Z3316 128),(R (R Z4954 u22 22) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R Z5002 u29 29) u76 76) u93 93),(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨(R u90 Z1443 90),(R Z6288 u16 16),(R u90 Z1443 90),(R u90 Z1443 90)⟩,(R u113 Z2510 113),Z3434⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R (R Z5267 u29 29) u93 93),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R (R Z1779 u66 66) u106 106),Z6794,(R (R Z1779 u66 66) u106 106),(R (R Z1779 u66 66) u106 106)⟩,(R u113 Z2714 113),Z3735⟩,⟨⟨(R Z986 u84 84),(R Z5506 u22 22),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z2048,Z7502,Z2048,Z2048⟩,(R u128 Z2883 128),(R Z4114 u76 76)⟩,⟨⟨(R u87 Z1194 87),(R (R Z5746 u29 29) u93 93),(R u87 Z1194 87),(R u87 Z1194 87)⟩,(R u43 Z2245 43),Z3176,Z4592⟩⟩,⟨⟨⟨(R u8 Z152 8),(R Z5026 u76 76),(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R u90 (R u78 Z1564 78) 90),Z6388,(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,(R u49 Z2530 49),Z3517⟩,⟨⟨(R Z590 u16 16),(R Z5302 u106 106),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1849,Z6857,Z1849,Z1849⟩,Z2776,Z3817⟩,⟨⟨(R u20 Z1005 20),Z5685,(R u20 Z1005 20),(R u20 Z1005 20)⟩,(R u8 Z2065 8),(R Z2968 u26 26),(R (R (R Z4328 u22 22) u29 29) u93 93)⟩,⟨⟨(R (R Z1253 u72 72) u84 84),(R Z5777 u106 106),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,(R u45 Z2308 45),(R u128 Z3239 128),Z4648⟩⟩,⟨⟨⟨(R u8 Z251 8),(R Z5048 u76 76),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R Z1621 u93 93),Z6488,(R Z1621 u93 93),(R Z1621 u93 93)⟩,(R u49 Z2588 49),Z3613⟩,⟨⟨Z738,(R (R (R Z5454 u22 22) u29 29) u93 93),Z738,Z738⟩,⟨Z1889,Z6993,Z1889,Z1889⟩,Z2804,Z3860⟩,⟨⟨Z1127,(R (R Z5714 u29 29) u93 93),Z1127,Z1127⟩,(R Z2099 u72 72),(R u107 Z3037 107),(R (R Z4519 u29 29) u93 93)⟩,⟨⟨(R u90 (R u74 Z1350 74) 90),(R Z5968 u16 16),(R u90 (R u74 Z1350 74) 90),(R u90 (R u74 Z1350 74) 90)⟩,(R u45 Z2332 45),(R u128 Z3304 128),(R Z4925 u76 76)⟩⟩,⟨⟨⟨Z344,(R Z5219 u22 22),Z344,Z344⟩,⟨(R u128 Z1670 128),Z6725,(R u128 Z1670 128),(R u128 Z1670 128)⟩,Z2666,Z3675⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5483 u22 22),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1990 u110 110),(R Z7357 u16 16),(R Z1990 u110 110),(R Z1990 u110 110)⟩,Z2844,Z3883⟩,⟨⟨(R u87 Z1177 87),(R (R Z5730 u29 29) u93 93),(R u87 Z1177 87),(R u87 Z1177 87)⟩,(R u43 Z2225 43),Z3093,(R (R Z4549 u29 29) u93 93)⟩,⟨⟨Z1410,Z6056,Z1410,Z1410⟩,(R (R Z2459 u16 16) u64 64),Z3323,(R (R (R Z4960 u22 22) u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R (R (R Z5006 u29 29) u76 76) u93 93) u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1519,Z6316,Z1519,Z1519⟩,(R u113 Z2515 113),Z3460⟩,⟨⟨(R u43 Z521 43),Z5283,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1784,Z6812,Z1784,Z1784⟩,Z2745,Z3760⟩,⟨⟨(R u20 Z993 20),(R (R Z5655 u29 29) u93 93),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z2052,Z7646,Z2052,Z2052⟩,(R u49 Z2902 49),(R (R Z4212 u29 29) u93 93)⟩,⟨⟨(R u87 Z1198 87),(R (R Z5750 u29 29) u93 93),(R u87 Z1198 87),(R u87 Z1198 87)⟩,(R u43 Z2249 43),(R u128 Z3186 128),Z4608⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z5033 u76 76),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1579,Z6420,Z1579,Z1579⟩,(R u113 Z2550 113),Z3525⟩,⟨⟨(R u45 Z633 45),Z5308,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1863,Z6870,Z1863,Z1863⟩,Z2780,Z3826⟩,⟨⟨(R u20 Z1009 20),(R Z5697 u106 106),(R u20 Z1009 20),(R u20 Z1009 20)⟩,(R u8 Z2069 8),(R u90 Z2987 90),(R Z4368 u22 22)⟩,⟨⟨(R (R Z1279 u26 26) u29 29),(R Z5803 u106 106),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,(R u45 Z2312 45),(R u128 Z3292 128),(R Z4688 u106 106)⟩⟩,⟨⟨⟨(R u78 Z282 78),(R Z5053 u76 76),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1630,Z6552,Z1630,Z1630⟩,(R u113 Z2605 113),Z3618⟩,⟨⟨(R Z749 u16 16),(R (R (R (R Z5458 u22 22) u29 29) u93 93) u106 106),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u109 Z1918 109),(R Z7062 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2821,Z3864⟩,⟨⟨Z1133,(R (R Z5718 u29 29) u93 93),Z1133,Z1133⟩,(R u109 (R u107 Z2139 107) 109),(R u107 Z3045 107),(R (R (R Z4530 u29 29) u93 93) u106 106)⟩,⟨⟨Z1360,Z5984,Z1360,Z1360⟩,(R u45 (R u43 Z2383 43) 45),(R u128 Z3308 128),(R Z4929 u76 76)⟩⟩,⟨⟨⟨(R u8 Z354 8),Z5248,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6767 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R Z2676 u84 84),Z3684⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5487 u22 22),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1995 u110 110),(R Z7377 u16 16),(R Z1995 u110 110),(R Z1995 u110 110)⟩,(R Z2865 u64 64),Z3966⟩,⟨⟨(R u87 Z1181 87),(R (R Z5734 u29 29) u93 93),(R u87 Z1181 87),(R u87 Z1181 87)⟩,(R u107 Z2230 107),Z3105,Z4556⟩,⟨⟨(R u20 Z1418 20),Z6112,(R u20 Z1418 20),(R u20 Z1418 20)⟩,(R Z2483 u110 110),Z3335,(R (R Z4964 u22 22) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4994 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1423,(R Z6248 u16 16),Z1423,Z1423⟩,(R u49 Z2496 49),Z3392⟩,⟨⟨(R u8 Z363 8),(R (R Z5259 u29 29) u93 93),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1742,(R Z6773 u16 16),Z1742,Z1742⟩,Z2681,Z3712⟩,⟨⟨(R u90 Z927 90),(R (R Z5497 u22 22) u106 106),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z2021,(R Z7386 u16 16),Z2021,Z2021⟩,Z2873,(R (R (R Z4078 u29 29) u76 76) u93 93)⟩,⟨⟨(R u87 Z1186 87),(R (R (R Z5739 u29 29) u93 93) u106 106),(R u87 Z1186 87),(R u87 Z1186 87)⟩,(R u107 Z2236 107),(R u109 Z3134 109),Z4576⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5011 u29 29) u76 76) u93 93),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u90 Z1556 90),Z6344,(R u90 Z1556 90),(R u90 Z1556 90)⟩,(R u113 Z2521 113),Z3488⟩,⟨⟨(R u107 Z556 107),Z5291,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u107 Z1815 107),Z6825,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R Z2760 u22 22),Z3765⟩,⟨⟨(R u20 Z998 20),(R (R Z5660 u29 29) u93 93),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u8 Z2058 8),Z7674,(R u8 Z2058 8),(R u8 Z2058 8)⟩,Z2947,(R Z4232 u106 106)⟩,⟨⟨(R u20 Z1219 20),Z5765,(R u20 Z1219 20),(R u20 Z1219 20)⟩,(R u107 Z2274 107),Z3211,Z4620⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5041 u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1604,Z6460,Z1604,Z1604⟩,(R u113 Z2555 113),Z3572⟩,⟨⟨(R u78 Z699 78),(R Z5446 u22 22),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1879,Z6891,Z1879,Z1879⟩,Z2787,Z3835⟩,⟨⟨(R (R Z1065 u22 22) u23 23),Z5707,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,Z2081,(R u43 Z3005 43),Z4476⟩,⟨⟨(R u90 (R u74 Z1341 74) 90),Z5834,(R u90 (R u74 Z1341 74) 90),(R u90 (R u74 Z1341 74) 90)⟩,(R u109 Z2323 109),(R u128 Z3297 128),Z4710⟩⟩,⟨⟨⟨(R u8 Z309 8),(R (R (R Z5211 u22 22) u29 29) u93 93),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R (R Z1651 u16 16) u64 64),Z6616,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,Z2639,Z3641⟩,⟨⟨Z776,(R (R (R Z5463 u22 22) u29 29) u93 93),Z776,Z776⟩,⟨Z1943,Z7160,Z1943,Z1943⟩,(R u87 Z2831 87),Z3875⟩,⟨⟨Z1140,(R (R Z5723 u29 29) u93 93),Z1140,Z1140⟩,(R u43 Z2212 43),(R Z3074 u64 64),(R (R Z4540 u29 29) u93 93)⟩,⟨⟨Z1385,Z6008,Z1385,Z1385⟩,(R u109 (R u107 Z2419 107) 109),(R u128 Z3313 128),(R Z4934 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4999 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z1433 20),(R Z6264 u16 16),(R u20 Z1433 20),(R u20 Z1433 20)⟩,(R u113 Z2507 113),Z3399⟩,⟨⟨(R u8 Z372 8),(R (R Z5264 u29 29) u93 93),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1754,Z6781,Z1754,Z1754⟩,(R u113 Z2708 113),Z3719⟩,⟨⟨(R u87 Z979 87),(R Z5502 u22 22),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z2044,Z7399,Z2044,Z2044⟩,Z2879,(R (R Z4098 u76 76) u106 106)⟩,⟨⟨(R u87 Z1191 87),(R (R Z5743 u29 29) u93 93),(R u87 Z1191 87),(R u87 Z1191 87)⟩,(R u107 Z2241 107),(R Z3153 u93 93),Z4584⟩⟩,⟨⟨⟨Z139,(R Z5021 u76 76),Z139,Z139⟩,⟨(R u78 Z1561 78),Z6368,(R u78 Z1561 78),(R u78 Z1561 78)⟩,(R u49 Z2527 49),Z3500⟩,⟨⟨(R (R Z587 u10 10) u16 16),(R Z5298 u106 106),(R (R Z587 u10 10) u16 16),(R (R Z587 u10 10) u16 16)⟩,⟨(R u107 Z1828 107),Z6843,(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2770,Z3810⟩,⟨⟨(R u20 Z1002 20),(R Z5674 u106 106),(R u20 Z1002 20),(R u20 Z1002 20)⟩,(R u8 Z2062 8),Z2958,Z4248⟩,⟨⟨(R u87 Z1231 87),Z5773,(R u87 Z1231 87),(R u87 Z1231 87)⟩,(R u45 Z2300 45),(R Z3236 u64 64),Z4640⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5045 u76 76) u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1616 87),Z6476,(R u87 Z1616 87),(R u87 Z1616 87)⟩,Z2575,Z3601⟩,⟨⟨(R u78 (R u74 Z714 74) 78),(R Z5451 u22 22),(R u78 (R u74 Z714 74) 78),(R u78 (R u74 Z714 74) 78)⟩,⟨Z1886,(R Z6926 u16 16),Z1886,Z1886⟩,Z2793,Z3854⟩,⟨⟨(R u87 Z1072 87),(R (R (R Z5711 u29 29) u93 93) u106 106),(R u87 Z1072 87),(R u87 Z1072 87)⟩,Z2089,(R u43 Z3018 43),(R (R Z4516 u29 29) u93 93)⟩,⟨⟨(R u90 (R u74 Z1347 74) 90),(R Z5854 u106 106),(R u90 (R u74 Z1347 74) 90),(R u90 (R u74 Z1347 74) 90)⟩,(R (R u109 Z2328 109) u110 110),(R u128 Z3301 128),Z4724⟩⟩,⟨⟨⟨Z341,(R (R Z5216 u22 22) u106 106),Z341,Z341⟩,⟨(R u128 Z1666 128),(R Z6715 u16 16),(R u128 Z1666 128),(R u128 Z1666 128)⟩,(R u20 Z2648 20),Z3671⟩,⟨⟨(R (R Z828 u72 72) u76 76),(R Z5480 u22 22),(R (R Z828 u72 72) u76 76),(R (R Z828 u72 72) u76 76)⟩,⟨Z1965,(R Z7339 u16 16),Z1965,Z1965⟩,Z2840,Z3880⟩,⟨⟨Z1147,(R (R Z5727 u29 29) u93 93),Z1147,Z1147⟩,(R u43 Z2222 43),Z3080,(R (R Z4544 u29 29) u93 93)⟩,⟨⟨Z1407,(R Z6040 u16 16),Z1407,Z1407⟩,(R Z2456 u64 64),Z3318,(R (R (R (R Z4955 u22 22) u29 29) u76 76) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R (R Z5003 u29 29) u76 76) u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1446,Z6296,Z1446,Z1446⟩,(R u113 Z2512 113),Z3436⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R Z5279 u106 106),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R Z1780 u66 66),Z6796,(R Z1780 u66 66),(R Z1780 u66 66)⟩,Z2731,Z3756⟩,⟨⟨(R u20 Z990 20),(R Z5507 u22 22),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z2049,Z7507,Z2049,Z2049⟩,(R u128 Z2884 128),(R Z4118 u76 76)⟩,⟨⟨(R u87 Z1195 87),(R (R Z5747 u29 29) u93 93),(R u87 Z1195 87),(R u87 Z1195 87)⟩,(R u43 Z2246 43),(R Z3179 u64 64),(R Z4598 u106 106)⟩⟩,⟨⟨⟨(R u20 (R u8 Z158 8) 20),(R Z5028 u76 76),(R u20 (R u8 Z158 8) 20),(R u20 (R u8 Z158 8) 20)⟩,⟨(R u78 Z1565 78),Z6396,(R u78 Z1565 78),(R u78 Z1565 78)⟩,(R u49 Z2531 49),Z3519⟩,⟨⟨(R (R Z591 u10 10) u16 16),Z5304,(R (R Z591 u10 10) u16 16),(R (R Z591 u10 10) u16 16)⟩,⟨Z1858,Z6858,Z1858,Z1858⟩,Z2777,Z3820⟩,⟨⟨(R u20 Z1006 20),Z5686,(R u20 Z1006 20),(R u20 Z1006 20)⟩,Z2066,(R u90 Z2976 90),(R Z4354 u22 22)⟩,⟨⟨Z1254,Z5786,Z1254,Z1254⟩,(R u45 Z2309 45),Z3252,(R Z4676 u106 106)⟩⟩,⟨⟨⟨(R u8 Z260 8),(R Z5049 u76 76),(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1625,Z6536,Z1625,Z1625⟩,(R u113 Z2602 113),Z3614⟩,⟨⟨(R Z746 u16 16),(R (R (R Z5455 u22 22) u29 29) u93 93),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1890,Z6995,Z1890,Z1890⟩,(R Z2813 u23 23),Z3861⟩,⟨⟨Z1128,(R (R Z5715 u29 29) u93 93),Z1128,Z1128⟩,(R Z2100 u72 72),(R u107 Z3041 107),(R (R Z4520 u29 29) u93 93)⟩,⟨⟨(R u90 (R u74 Z1352 74) 90),Z5972,(R u90 (R u74 Z1352 74) 90),(R u90 (R u74 Z1352 74) 90)⟩,(R u45 Z2334 45),(R u128 Z3305 128),(R (R (R Z4926 u29 29) u76 76) u93 93)⟩⟩,⟨⟨⟨(R u87 Z345 87),(R Z5220 u22 22),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u128 Z1671 128),(R Z6732 u16 16),(R u128 Z1671 128),(R u128 Z1671 128)⟩,Z2668,Z3677⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5484 u22 22),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1991 u110 110),(R Z7358 u16 16),(R Z1991 u110 110),(R Z1991 u110 110)⟩,Z2853,Z3884⟩,⟨⟨(R u87 Z1178 87),(R (R Z5731 u29 29) u93 93),(R u87 Z1178 87),(R u87 Z1178 87)⟩,(R u107 Z2227 107),(R u128 Z3096 128),(R (R Z4550 u29 29) u93 93)⟩,⟨⟨Z1411,Z6064,Z1411,Z1411⟩,(R (R Z2460 u16 16) u64 64),Z3324,(R (R Z4961 u22 22) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R (R (R Z5007 u29 29) u76 76) u93 93),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29),Z6320,(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29),(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29)⟩,(R u113 Z2516 113),Z3463⟩,⟨⟨(R u43 Z522 43),Z5284,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u43 Z1789 43),Z6819,(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2748,Z3761⟩,⟨⟨(R u20 Z994 20),(R (R Z5656 u29 29) u93 93),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u8 Z2053 8),Z7647,(R u8 Z2053 8),(R u8 Z2053 8)⟩,Z2916,Z4216⟩,⟨⟨(R u87 Z1199 87),(R (R Z5751 u29 29) u93 93),(R u87 Z1199 87),(R u87 Z1199 87)⟩,(R u43 Z2250 43),(R u128 Z3188 128),Z4610⟩⟩,⟨⟨⟨(R (R (R (R Z188 u66 66) u72 72) u76 76) u84 84),(R Z5034 u76 76),(R (R (R (R Z188 u66 66) u72 72) u76 76) u84 84),(R (R (R (R Z188 u66 66) u72 72) u76 76) u84 84)⟩,⟨Z1582,Z6432,Z1582,Z1582⟩,(R u113 Z2551 113),Z3553⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z5309,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1866,Z6871,Z1866,Z1866⟩,Z2781,Z3828⟩,⟨⟨(R u20 Z1014 20),Z5700,(R u20 Z1014 20),(R u20 Z1014 20)⟩,Z2076,(R u90 Z2990 90),(R (R Z4469 u29 29) u93 93)⟩,⟨⟨(R u90 Z1284 90),(R Z5804 u106 106),(R u90 Z1284 90),(R u90 Z1284 90)⟩,(R u109 Z2319 109),(R u128 Z3293 128),Z4694⟩⟩,⟨⟨⟨Z283,(R Z5054 u76 76),Z283,Z283⟩,⟨Z1636,Z6556,Z1636,Z1636⟩,(R u113 Z2614 113),Z3619⟩,⟨⟨Z772,(R (R (R Z5459 u22 22) u29 29) u93 93),Z772,Z772⟩,⟨(R u109 Z1924 109),Z7108,(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u87 Z2823 87),Z3866⟩,⟨⟨Z1134,(R (R (R Z5719 u29 29) u93 93) u106 106),Z1134,Z1134⟩,(R u109 (R u107 Z2140 107) 109),Z3052,(R (R (R Z4532 u29 29) u93 93) u106 106)⟩,⟨⟨Z1361,Z5992,Z1361,Z1361⟩,(R u45 (R u43 Z2393 43) 45),(R u128 Z3309 128),(R Z4930 u76 76)⟩⟩,⟨⟨⟨(R u8 Z356 8),(R Z5252 u106 106),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6769 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R Z2677 u84 84),Z3688⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5489 u22 22),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1996,(R Z7378 u16 16),Z1996,Z1996⟩,(R Z2866 u64 64),(R Z4054 u76 76)⟩,⟨⟨(R u87 Z1182 87),(R (R Z5735 u29 29) u93 93),(R u87 Z1182 87),(R u87 Z1182 87)⟩,(R u107 Z2232 107),(R u45 Z3108 45),Z4560⟩,⟨⟨Z1419,Z6132,Z1419,Z1419⟩,(R u49 Z2490 49),Z3337,(R (R Z4965 u22 22) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4995 u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u20 Z1430 20),(R Z6254 u16 16),(R u20 Z1430 20),(R u20 Z1430 20)⟩,(R u49 Z2499 49),Z3394⟩,⟨⟨(R u8 Z365 8),(R (R Z5260 u29 29) u93 93),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1745,(R Z6774 u16 16),Z1745,Z1745⟩,(R u49 Z2682 49),Z3713⟩,⟨⟨(R (R Z932 u66 66) u84 84),(R (R Z5498 u22 22) u106 106),(R (R Z932 u66 66) u84 84),(R (R Z932 u66 66) u84 84)⟩,⟨Z2022,(R Z7388 u16 16),Z2022,Z2022⟩,(R u128 Z2874 128),(R (R (R Z4079 u29 29) u76 76) u93 93)⟩,⟨⟨(R u87 Z1187 87),(R (R (R Z5740 u29 29) u93 93) u106 106),(R u87 Z1187 87),(R u87 Z1187 87)⟩,(R u107 Z2237 107),(R u109 Z3137 109),Z4578⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5013 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u90 (R u78 Z1557 78) 90),Z6352,(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,Z2522,Z3489⟩,⟨⟨(R u107 Z557 107),(R Z5292 u106 106),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u107 Z1818 107),Z6833,(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2764,Z3767⟩,⟨⟨(R u20 Z999 20),(R (R Z5661 u29 29) u93 93),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u8 Z2059 8),Z7742,(R u8 Z2059 8),(R u8 Z2059 8)⟩,Z2949,Z4236⟩,⟨⟨(R u20 (R u8 Z1220 8) 20),Z5766,(R u20 (R u8 Z1220 8) 20),(R u20 (R u8 Z1220 8) 20)⟩,(R u107 Z2276 107),(R Z3232 u64 64),Z4632⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5042 u76 76) u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1606 87),Z6464,(R u87 Z1606 87),(R u87 Z1606 87)⟩,(R u113 Z2556 113),Z3575⟩,⟨⟨(R u78 Z700 78),(R (R Z5448 u22 22) u106 106),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1882,Z6895,Z1882,Z1882⟩,Z2789,Z3842⟩,⟨⟨(R (R Z1067 u22 22) u29 29),(R (R Z5708 u29 29) u93 93),(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,Z2083,(R u43 Z3007 43),(R (R Z4513 u29 29) u93 93)⟩,⟨⟨(R u90 Z1342 90),Z5835,(R u90 Z1342 90),(R u90 Z1342 90)⟩,(R u109 Z2325 109),(R u128 Z3298 128),Z4712⟩⟩,⟨⟨⟨Z315,(R Z5213 u22 22),Z315,Z315⟩,⟨Z1657,Z6676,Z1657,Z1657⟩,Z2645,Z3654⟩,⟨⟨(R u78 Z806 78),(R Z5474 u22 22),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1955,(R Z7333 u16 16),Z1955,Z1955⟩,(R u87 Z2832 87),Z3876⟩,⟨⟨Z1142,(R (R Z5724 u29 29) u93 93),Z1142,Z1142⟩,(R u43 Z2213 43),(R Z3075 u64 64),(R (R Z4541 u29 29) u93 93)⟩,⟨⟨Z1391,Z6012,Z1391,Z1391⟩,(R u109 (R u107 Z2420 107) 109),(R u128 Z3314 128),(R Z4935 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5000 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1436 u26 26),(R Z6276 u16 16),(R Z1436 u26 26),(R Z1436 u26 26)⟩,(R u113 Z2508 113),Z3432⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R Z5265 u29 29) u93 93),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1755,Z6787,Z1755,Z1755⟩,(R u113 Z2712 113),Z3722⟩,⟨⟨(R u87 Z980 87),(R Z5503 u22 22),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z2046,Z7406,Z2046,Z2046⟩,(R u128 Z2880 128),(R Z4110 u76 76)⟩,⟨⟨(R u87 Z1192 87),(R (R Z5744 u29 29) u93 93),(R u87 Z1192 87),(R u87 Z1192 87)⟩,(R u43 Z2243 43),Z3158,Z4586⟩⟩,⟨⟨⟨Z141,(R (R Z5023 u76 76) u106 106),Z141,Z141⟩,⟨(R u90 (R u78 Z1562 78) 90),Z6372,(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,(R u49 Z2528 49),Z3503⟩,⟨⟨(R (R Z588 u10 10) u16 16),(R Z5299 u106 106),(R (R Z588 u10 10) u16 16),(R (R Z588 u10 10) u16 16)⟩,⟨Z1837,Z6850,Z1837,Z1837⟩,Z2773,Z3813⟩,⟨⟨(R u20 Z1003 20),Z5679,(R u20 Z1003 20),(R u20 Z1003 20)⟩,Z2063,Z2960,Z4252⟩,⟨⟨(R u87 Z1236 87),(R Z5775 u106 106),(R u87 Z1236 87),(R u87 Z1236 87)⟩,(R u45 Z2301 45),Z3237,Z4642⟩⟩,⟨⟨⟨Z244,(R (R Z5046 u76 76) u106 106),Z244,Z244⟩,⟨Z1617,Z6480,Z1617,Z1617⟩,(R u49 Z2576 49),Z3602⟩,⟨⟨(R (R u78 Z721 78) u110 110),(R Z5452 u22 22),(R (R u78 Z721 78) u110 110),(R (R u78 Z721 78) u110 110)⟩,⟨Z1887,Z6972,Z1887,Z1887⟩,Z2795,Z3858⟩,⟨⟨Z1122,(R (R Z5712 u29 29) u93 93),Z1122,Z1122⟩,Z2092,(R u107 Z3031 107),(R (R Z4517 u29 29) u93 93)⟩,⟨⟨(R u90 Z1348 90),(R Z5859 u106 106),(R u90 Z1348 90),(R u90 Z1348 90)⟩,(R u45 Z2330 45),(R u128 Z3302 128),Z4732⟩⟩,⟨⟨⟨(R u87 Z342 87),(R Z5217 u22 22),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u128 Z1667 128),Z6719,(R u128 Z1667 128),(R u128 Z1667 128)⟩,Z2660,Z3672⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5481 u22 22),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1967,(R Z7341 u16 16),Z1967,Z1967⟩,Z2841,Z3881⟩,⟨⟨(R u87 Z1175 87),(R (R Z5728 u29 29) u93 93),(R u87 Z1175 87),(R u87 Z1175 87)⟩,(R u43 Z2223 43),(R u128 Z3089 128),(R (R Z4547 u29 29) u93 93)⟩,⟨⟨Z1408,Z6044,Z1408,Z1408⟩,(R Z2457 u16 16),Z3320,(R (R Z4958 u22 22) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R (R Z5004 u29 29) u76 76) u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u90 Z1452 90),Z6304,(R u90 Z1452 90),(R u90 Z1452 90)⟩,(R u113 Z2513 113),Z3437⟩,⟨⟨Z512,Z5281,Z512,Z512⟩,⟨(R (R Z1781 u66 66) u106 106),Z6800,(R (R Z1781 u66 66) u106 106),(R (R Z1781 u66 66) u106 106)⟩,Z2734,Z3758⟩,⟨⟨(R u20 Z991 20),(R (R Z5653 u29 29) u93 93),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z2050,Z7523,Z2050,Z2050⟩,(R u128 Z2886 128),(R Z4193 u22 22)⟩,⟨⟨(R u87 Z1196 87),(R (R Z5748 u29 29) u93 93),(R u87 Z1196 87),(R u87 Z1196 87)⟩,(R u43 Z2247 43),(R Z3181 u64 64),(R Z4600 u106 106)⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z5031 u76 76),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1572,Z6404,Z1572,Z1572⟩,(R u49 Z2532 49),Z3521⟩,⟨⟨Z618,Z5305,Z618,Z618⟩,⟨Z1859,Z6863,Z1859,Z1859⟩,Z2778,Z3821⟩,⟨⟨(R u20 Z1007 20),(R Z5693 u106 106),(R u20 Z1007 20),(R u20 Z1007 20)⟩,(R u8 Z2067 8),(R u90 Z2979 90),(R Z4356 u22 22)⟩,⟨⟨(R (R Z1275 u26 26) u29 29),Z5788,(R (R Z1275 u26 26) u29 29),(R (R Z1275 u26 26) u29 29)⟩,(R u45 Z2310 45),Z3263,(R Z4680 u106 106)⟩⟩,⟨⟨⟨(R (R Z272 u14 14) u22 22),(R Z5050 u76 76),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1626,Z6540,Z1626,Z1626⟩,(R u113 Z2603 113),Z3615⟩,⟨⟨(R Z747 u16 16),(R (R (R Z5456 u22 22) u29 29) u93 93),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u45 Z1892 45),Z7010,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u87 Z2817 87),Z3862⟩,⟨⟨Z1131,(R (R Z5716 u29 29) u93 93),Z1131,Z1131⟩,(R Z2101 u72 72),(R u107 Z3042 107),(R (R Z4524 u29 29) u93 93)⟩,⟨⟨(R u90 (R u74 Z1353 74) 90),Z5976,(R u90 (R u74 Z1353 74) 90),(R u90 (R u74 Z1353 74) 90)⟩,(R u45 Z2335 45),(R u128 Z3306 128),(R Z4927 u76 76)⟩⟩,⟨⟨⟨(R u87 Z346 87),(R Z5221 u22 22),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1672,Z6736,Z1672,Z1672⟩,Z2671,Z3680⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5485 u22 22),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1993 u110 110),(R Z7360 u16 16),(R Z1993 u110 110),(R Z1993 u110 110)⟩,(R Z2861 u64 64),Z3885⟩,⟨⟨(R u87 Z1179 87),(R (R (R Z5732 u29 29) u93 93) u106 106),(R u87 Z1179 87),(R u87 Z1179 87)⟩,(R u107 Z2228 107),(R u128 Z3097 128),(R (R Z4551 u29 29) u93 93)⟩,⟨⟨Z1412,Z6084,Z1412,Z1412⟩,(R u128 Z2480 128),Z3325,(R (R Z4962 u22 22) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R (R Z5008 u29 29) u76 76) u93 93),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R (R Z1541 u22 22) u26 26) u29 29),Z6324,(R (R (R Z1541 u22 22) u26 26) u29 29),(R (R (R Z1541 u22 22) u26 26) u29 29)⟩,(R u113 Z2518 113),Z3464⟩,⟨⟨(R u43 Z525 43),Z5288,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u43 Z1792 43),Z6820,(R u43 Z1792 43),(R u43 Z1792 43)⟩,Z2751,Z3762⟩,⟨⟨(R u20 Z995 20),(R (R (R Z5657 u29 29) u93 93) u106 106),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z2055,Z7654,Z2055,Z2055⟩,(R u113 Z2928 113),Z4218⟩,⟨⟨(R u87 Z1200 87),(R (R Z5752 u29 29) u93 93),(R u87 Z1200 87),(R u87 Z1200 87)⟩,(R u43 Z2251 43),Z3193,Z4612⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u72 72) u76 76),(R Z5035 u76 76),(R (R (R Z189 u66 66) u72 72) u76 76),(R (R (R Z189 u66 66) u72 72) u76 76)⟩,⟨Z1591,Z6436,Z1591,Z1591⟩,(R u113 Z2552 113),Z3555⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z5311,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1867,Z6872,Z1867,Z1867⟩,Z2782,Z3829⟩,⟨⟨(R u20 Z1015 20),Z5703,(R u20 Z1015 20),(R u20 Z1015 20)⟩,Z2077,(R Z2993 u106 106),(R (R Z4470 u29 29) u93 93)⟩,⟨⟨(R u90 Z1335 90),(R Z5806 u106 106),(R u90 Z1335 90),(R u90 Z1335 90)⟩,(R u109 Z2320 109),(R u128 Z3294 128),Z4696⟩⟩,⟨⟨⟨(R u78 Z293 78),(R Z5055 u76 76),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R (R Z1648 u16 16) u64 64),Z6564,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,Z2626,Z3620⟩,⟨⟨Z773,(R (R (R Z5460 u22 22) u29 29) u93 93),Z773,Z773⟩,⟨(R u109 Z1925 109),Z7112,(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2827,Z3868⟩,⟨⟨Z1135,(R (R Z5720 u29 29) u93 93),Z1135,Z1135⟩,Z2176,Z3061,(R (R Z4534 u29 29) u93 93)⟩,⟨⟨Z1371,Z5996,Z1371,Z1371⟩,(R u45 (R u43 Z2394 43) 45),(R u128 Z3310 128),(R (R Z4931 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u8 Z357 8),Z5256,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6770 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R Z2678 u84 84),Z3707⟩,⟨⟨Z883,(R Z5491 u22 22),Z883,Z883⟩,⟨Z2017,(R Z7379 u16 16),Z2017,Z2017⟩,Z2867,(R Z4056 u76 76)⟩,⟨⟨(R u87 Z1183 87),(R (R Z5736 u29 29) u93 93),(R u87 Z1183 87),(R u87 Z1183 87)⟩,(R u107 Z2233 107),(R u45 Z3111 45),(R Z4566 u106 106)⟩,⟨⟨Z1420,(R Z6236 u16 16),Z1420,Z1420⟩,(R u49 Z2491 49),Z3339,(R (R (R Z4991 u29 29) u76 76) u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21250 ok21250)
