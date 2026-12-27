import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s32617 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490073) (lf 57349) (lf 57349)) (node (lf 10551960982613777399822) (lf 1144019866924613667) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 125908377247941) (lf 819754099771097140) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925283) (lf 104462731952136) (lf 1925283) (lf 1925283))) (node (node (lf 9740205138888510980100) (lf 3375437) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15637733513) (lf 8855355968876922372112) (lf 15637733513) (lf 15637733513)) (node (lf 130306960629957) (lf 116562057658446) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449960523) (lf 9003083042754686468110) (lf 7449960523) (lf 7449960523))) (node (node (lf 113810124972175) (lf 3375485) (lf 113810124972175) (lf 113810124972175)) (node (lf 1482805) (lf 10603446300) (lf 1482805) (lf 1482805)) (node (lf 9002984002601856041108) (lf 8855355999663247949896) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13577312605488510795824) (lf 96768029491236) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 117110136316053) (lf 13087522846) (lf 117110136316053) (lf 117110136316053)) (node (lf 16845889707) (lf 1144030862041055260) (lf 16845889707) (lf 16845889707)) (node (lf 1810587) (lf 122607358115888) (lf 1810587) (lf 1810587)) (node (lf 136905775554793) (lf 16375513144) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 1335435) (lf 3309861) (lf 1335435) (lf 1335435)) (node (lf 106113677910169) (lf 1080980471888609364) (lf 106113677910169) (lf 106113677910169)) (node (lf 8486430125394151096454) (lf 1117004869317623884) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638241477) (lf 87970325921804) (lf 15638241477) (lf 15638241477))) (node (node (lf 13490069641) (lf 3539285) (lf 13490069641) (lf 13490069641)) (node (lf 15772000427) (lf 774706007527112728) (lf 15772000427) (lf 15772000427)) (node (lf 100949364644900102929465414) (lf 8264961099116549947444) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584194661) (lf 97866467393556) (lf 7584194661) (lf 7584194661))) (node (node (lf 26939175837705) (lf 878285499884830736) (lf 26939175837705) (lf 26939175837705)) (node (lf 99517816152213) (lf 13422362652) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777815) (lf 1004399483054063624) (lf 1777815) (lf 1777815)) (node (lf 16443662515) (lf 134151425392676) (lf 16443662515) (lf 16443662515))) (node (node (lf 3691241495) (lf 109962706092067) (lf 3691241495) (lf 3691241495)) (node (lf 69823350956063) (lf 100066161770526) (lf 69823350956063) (lf 69823350956063)) (node (lf 6241820749) (lf 104459175329854) (lf 6241820749) (lf 6241820749)) (node (lf 1007733) (lf 15570108496) (lf 1007733) (lf 1007733)))) (node (node (node (lf 10000343173) (lf 3277107) (lf 10000343173) (lf 10000343173)) (node (lf 352291) (lf 1116971880478375952) (lf 352291) (lf 352291)) (node (lf 1044953874296258756) (lf 113261777895476) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15638257863) (lf 8707718963693170966540) (lf 15638257863) (lf 15638257863))) (node (node (lf 1155085) (lf 3162467) (lf 1155085) (lf 1155085)) (node (lf 1062944631225090188) (lf 1008900884732313624) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62127843434569) (lf 9150539922645040398388) (lf 62127843434569) (lf 62127843434569)) (node (lf 1957999) (lf 11007164452) (lf 1957999) (lf 1957999))) (node (node (lf 97316510998665) (lf 107213927677976) (lf 97316510998665) (lf 97316510998665)) (node (lf 34638307680279) (lf 1144013269854748700) (lf 34638307680279) (lf 34638307680279)) (node (lf 8120967257) (lf 122605076414478) (lf 8120967257) (lf 8120967257)) (node (lf 136905641205941) (lf 11811618864) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10330573028832560988180) (lf 12885450816) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362592305) (lf 7822239229252087496734) (lf 4362592305) (lf 4362592305)) (node (lf 1827023) (lf 1099008066416705644) (lf 1827023) (lf 1827023)) (lf 3162371))) (node (node (node (lf 4764852231) (lf 3547567) (lf 4764852231) (lf 4764852231)) (node (lf 15369412773) (lf 116557896908816) (lf 15369412773) (lf 15369412773)) (node (lf 8634004080183119200394) (lf 113262583201856) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175145191) (lf 765690007347609614) (lf 16175145191) (lf 16175145191))) (node (node (lf 918813498284261508) (lf 3457393) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16174686353) (lf 9371756720948718764056) (lf 16174686353) (lf 16174686353)) (node (lf 942163) (lf 9150485886046581620800) (lf 942163) (lf 942163)) (node (lf 1080995317913796814) (lf 1071964474192019524) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 46730922074131) (lf 1597468) (lf 46730922074131) (lf 46730922074131)) (node (lf 31339772813337) (lf 927851479636181020) (lf 31339772813337) (lf 31339772813337)) (node (lf 761931) (lf 1310803) (lf 761931) (lf 761931)) (node (lf 16712130791) (lf 130853695766576) (lf 16712130791) (lf 16712130791))) (node (node (lf 1946378259) (lf 954870335466537012) (lf 1946378259) (lf 1946378259)) (node (lf 1663171) (lf 9150539910550412492830) (lf 1663171) (lf 1663171)) (node (lf 876645) (lf 87970057486344) (lf 876645) (lf 876645)) (lf 3195149)))) (node (node (node (node (lf 155659) (lf 3440925) (lf 155659) (lf 155659)) (node (lf 88521357615247) (lf 927851487487967304) (lf 88521357615247) (lf 88521357615247)) (node (lf 7822338331541218279556) (lf 1080962878159061044) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876069) (lf 9127460872) (lf 1876069) (lf 1876069))) (node (node (lf 84122371432583) (lf 3490125) (lf 84122371432583) (lf 84122371432583)) (node (lf 15637815433) (lf 711652306021744664) (lf 15637815433) (lf 15637815433)) (node (lf 1062970472097464516) (lf 123159530176596) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 15906726091) (lf 87970862989332) (lf 15906726091) (lf 15906726091))) (node (node (lf 7600770206283894702214) (lf 3473789) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 7852171315) (lf 900806791724777500) (lf 7852171315) (lf 7852171315)) (node (lf 729111) (lf 8855365009061525962828) (lf 729111) (lf 729111)) (node (lf 132507192107185) (lf 1062939679261130788) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 954862087250813074) (lf 878307491057238046) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 137451705614490) (lf 1144050653250650140) (lf 137451705614490) (lf 137451705614490)) (node (lf 1728715) (lf 1071979318672736304) (lf 1728715) (lf 1728715)) (node (lf 1121531563521933528) (lf 12751339582) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 7158066364012550996100) (lf 3227943) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 123708011454623) (lf 1144046259834699888) (lf 123708011454623) (lf 123708011454623)) (node (lf 40136939708425) (lf 1117009267364134996) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676901) (lf 1098966279404814348) (lf 15906676901) (lf 15906676901))) (node (node (lf 2885787659) (lf 3490135) (lf 2885787659) (lf 2885787659)) (node (lf 97318390292621) (lf 7084261376612771282968) (lf 97318390292621) (lf 97318390292621)) (node (lf 131405532717199) (lf 7379562419573154644020) (lf 131405532717199) (lf 131405532717199)) (node (lf 13429734148749317144652) (lf 9002866873271107174420) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 10035244958226898321416) (lf 878307490117713936) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 99517749035156) (lf 15033171996) (lf 99517749035156) (lf 99517749035156)) (node (lf 2023647) (lf 1099000913752653832) (lf 2023647) (lf 2023647)) (node (lf 8121131123) (lf 104464745218086) (lf 8121131123) (lf 8121131123))) (node (node (lf 10268893319) (lf 131954482970736) (lf 10268893319) (lf 10268893319)) (node (lf 12953575583) (lf 116558836432926) (lf 12953575583) (lf 12953575583)) (node (lf 6241755165) (lf 129757338239056) (lf 6241755165) (lf 6241755165)) (node (lf 2089087) (lf 1099009158747635792) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11074117765) (lf 3506487) (lf 11074117765) (lf 11074117765)) (node (lf 1400995) (lf 9371657637358869921808) (lf 1400995) (lf 1400995)) (node (lf 1044953874296258696) (lf 136351522422836) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16040911015) (lf 1071933684510752780) (lf 16040911015) (lf 16040911015))) (node (node (lf 42333143965709) (lf 3342691) (lf 42333143965709) (lf 42333143965709)) (node (lf 167130062790672) (lf 98966247473176) (lf 167130062790672) (lf 167130062790672)) (node (lf 62127843434513) (lf 9372062981116543303732) (lf 62127843434513) (lf 62127843434513)) (node (lf 69826438324303) (lf 1062946279820984368) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 792713258540826760) (lf 864780748853870616) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 93696104730989123407757334) (lf 1008906378532012060) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120901657) (lf 1071979316391034894) (lf 8120901657) (lf 8120901657)) (node (lf 1117027414004498612) (lf 8560172052492199690288) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 88520954929289) (lf 13691805772) (lf 88520954929289) (lf 88520954929289)) (node (lf 106115624206496) (lf 7379562407478526738462) (lf 106115624206496) (lf 106115624206496)) (node (lf 12986944728738600517712) (lf 720652915320127496) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3260675))) (node (node (node (lf 13355786375) (lf 3293509) (lf 13355786375) (lf 13355786375)) (node (lf 1368103) (lf 6715425569931664982032) (lf 1368103) (lf 1368103)) (node (lf 59928820162629) (lf 136352327729216) (lf 59928820162629) (lf 59928820162629)) (node (lf 132506789388489) (lf 792711605111881742) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 918828891648401540) (lf 3359091) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11289650596080848748562) (lf 9371765728147973521432) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 1990867) (lf 9150503900445091135552) (lf 1990867) (lf 1990867)) (node (lf 1974385) (lf 129753110380624) (lf 1974385) (lf 1974385))) (node (node (lf 46731190542357) (lf 109955994902556) (lf 46731190542357) (lf 46731190542357)) (node (lf 66524279136281) (lf 1144024264971190300) (lf 66524279136281) (lf 66524279136281)) (node (lf 1007711) (lf 14966620196) (lf 1007711) (lf 1007711)) (node (lf 17114783975) (lf 134152364916786) (lf 17114783975) (lf 17114783975))) (node (node (lf 10671579283) (lf 878307492667850806) (lf 10671579283) (lf 10671579283)) (node (lf 55531042054213) (lf 9372062969021915398174) (lf 55531042054213) (lf 55531042054213)) (node (lf 106994141370981130044981282) (lf 1098966279136378888) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375377)))) (node (node (node (node (lf 1204357) (lf 3440927) (lf 1204357) (lf 1204357)) (node (lf 105014166282383) (lf 1144024269602144328) (lf 105014166282383) (lf 105014166282383)) (node (lf 1630279) (lf 918834391085056054) (lf 1630279) (lf 1630279)) (node (lf 7047258149) (lf 720654015100207116) (lf 7047258149) (lf 7047258149))) (node (node (lf 13490004103) (lf 3457359) (lf 13490004103) (lf 13490004103)) (node (lf 127554490237064) (lf 864774695634042904) (lf 127554490237064) (lf 127554490237064)) (node (lf 8707854107422429315212) (lf 131956428636256) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943787) (lf 6567779561946705330196) (lf 16040943787) (lf 16040943787))) (node (node (lf 927828394254614662) (lf 3408255) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 7852204085) (lf 1008893184392282140) (lf 7852204085) (lf 7852204085)) (node (lf 974919) (lf 9372063005305799114848) (lf 974919) (lf 974919)) (node (lf 1085498367919587504) (lf 882795692287361060) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1237015) (lf 1080971123556745246) (lf 1237015) (lf 1237015)) (node (lf 4362510365) (lf 900814494077878302) (lf 4362510365) (lf 4362510365)) (node (lf 1663131) (lf 14966718512) (lf 1663131) (lf 1663131)) (node (lf 1040507) (lf 1062957271447371844) (lf 1040507) (lf 1040507)))) (node (node (node (lf 2483101701) (lf 3244331) (lf 2483101701) (lf 2483101701)) (node (lf 123708011454609) (lf 6715299469142098378768) (lf 123708011454609) (lf 123708011454609)) (node (lf 57729259970569) (lf 1144037462198173792) (lf 57729259970569) (lf 57729259970569)) (node (lf 9003074085041038983332) (lf 90169349013516) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10403029131) (lf 3318163) (lf 10403029131) (lf 10403029131)) (node (lf 130303739125901) (lf 9371657641756916432920) (lf 130303739125901) (lf 130303739125901)) (node (lf 1071978770998050958) (lf 8855301945472603127860) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 132507057823917) (lf 107762072190996) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10035389090457605734408) (lf 1080971122617221136) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 134152566636692) (lf 819754091852234780) (lf 134152566636692) (lf 134152566636692)) (node (lf 2023575) (lf 1004393985764278284) (lf 2023575) (lf 2023575)) (node (lf 8121131061) (lf 855777393057972266) (lf 8121131061) (lf 8121131061))) (node (node (lf 10671546503) (lf 12080930868) (lf 10671546503) (lf 10671546503)) (node (lf 140200686117023) (lf 139648580960286) (lf 140200686117023) (lf 140200686117023)) (node (lf 14832804045) (lf 1728592) (lf 14832804045) (lf 14832804045)) (node (lf 14093884496544365527102) (lf 129757942218856) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 13221798021) (lf 3211583) (lf 13221798021) (lf 13221798021)) (node (lf 1315106070263537698) (lf 900814493138354192) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 7181279307) (lf 112162400469046) (lf 7181279307) (lf 7181279307)) (node (lf 66528037642343) (lf 130851279847436) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9887797112474035109892) (lf 3178861) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 12953460909) (lf 123155503644696) (lf 12953460909) (lf 12953460909)) (node (lf 62128917192781) (lf 8265006136212335362102) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192090831) (lf 11946688562) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1812111379) (lf 954870333587488792) (lf 1812111379) (lf 1812111379)) (node (lf 105015642742935) (lf 918839882200645660) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564368537) (lf 1004399483859370004) (lf 14564368537) (lf 14564368537)) (node (lf 2023543) (lf 1071953475720052784) (lf 2023543) (lf 2023543))) (node (node (lf 720660063086346376) (lf 14228676692) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 106115624206496) (lf 8855301933377975222302) (lf 106115624206496) (lf 106115624206496)) (node (lf 1585320401457315920) (lf 720654014831771656) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3326211))) (node (node (node (lf 11208417415) (lf 3342663) (lf 11208417415) (lf 11208417415)) (node (lf 15503646887) (lf 9371756716550672252944) (lf 15503646887) (lf 15503646887)) (node (lf 100344827939109294114947140) (lf 136352864600136) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136905372803273) (lf 882783597659455502) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 43432789811215) (lf 3375481) (lf 43432789811215) (lf 43432789811215)) (node (lf 100617462112403) (lf 7822284261949826400280) (lf 100617462112403) (lf 100617462112403)) (node (lf 102762974726248130400632900) (lf 9371873836529263165504) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856913489) (lf 15570567272) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 83417800140907063963435012) (lf 116561319460892) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 66524816023577) (lf 1117004865827602460) (lf 66524816023577) (lf 66524816023577)) (node (lf 1007691) (lf 1071979318001647654) (lf 1007691) (lf 1007691)) (node (lf 2039929) (lf 1098982770468175928) (lf 2039929) (lf 2039929))) (node (node (lf 1269899) (lf 1008913531129298998) (lf 1269899) (lf 1269899)) (node (lf 97926681115941660810297348) (lf 13423181896) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876163) (lf 7010555456314998652936) (lf 1876163) (lf 1876163)) (lf 3178773)))) (node (node (node (node (lf 1204359) (lf 3178789) (lf 1204359) (lf 1204359)) (node (lf 8191210140627843104910) (lf 1080976073842098252) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 15503794375) (lf 1116992774689718326) (lf 15503794375) (lf 15503794375)) (node (lf 7852564517) (lf 78074720927756) (lf 7852564517) (lf 7852564517))) (node (node (lf 110511187370117) (lf 3391829) (lf 110511187370117) (lf 110511187370117)) (node (lf 163834346430498) (lf 954846689523630104) (lf 163834346430498) (lf 163834346430498)) (node (lf 61028197556295) (lf 139654083887216) (lf 61028197556295) (lf 61028197556295)) (node (lf 1941613) (lf 93468420816916) (lf 1941613) (lf 1941613))) (node (node (lf 44531361898509) (lf 3539327) (lf 44531361898509) (lf 44531361898509)) (node (lf 3557072917) (lf 1409052) (lf 3557072917) (lf 3557072917)) (node (lf 1777875) (lf 1004380791356112904) (lf 1777875) (lf 1777875)) (node (lf 132506990739632) (lf 1071946878650286116) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 3691192343) (lf 1409091) (lf 3691192343) (lf 3691192343)) (node (lf 173727132581916) (lf 1080958479173025822) (lf 173727132581916) (lf 173727132581916)) (node (lf 6510321749) (lf 130856849883192) (lf 6510321749) (lf 6510321749)) (node (lf 17114816747) (lf 130855037943876) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 2483200005) (lf 3309873) (lf 2483200005) (lf 2483200005)) (node (lf 1008911880453079184) (lf 864770297587531792) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 99135754527527676485877768) (lf 100067638165556) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449927751) (lf 96766418878476) (lf 7449927751) (lf 7449927751))) (node (node (lf 11476787339) (lf 3473761) (lf 11476787339) (lf 11476787339)) (node (lf 130303739076749) (lf 900814493675225112) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750412365) (lf 9150485879449511854132) (lf 53331750412365) (lf 53331750412365)) (node (lf 1080994218402152620) (lf 9003056024455457079316) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 88520417992841) (lf 878288798956634136) (lf 88520417992841) (lf 88520417992841)) (node (lf 34638441930791) (lf 927840484519739420) (lf 34638441930791) (lf 34638441930791)) (node (lf 5973385289) (lf 1071979316256817164) (lf 5973385289) (lf 5973385289)) (node (lf 136905641320661) (lf 801737496064311344) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1253401) (lf 12214362166) (lf 1253401) (lf 1253401)) (node (lf 140200551833759) (lf 8264952079822667284510) (lf 140200551833759) (lf 140200551833759)) (node (lf 778319) (lf 1099005866588143720) (lf 778319) (lf 778319)) (node (lf 1148555360443547838) (lf 134156257230956) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1543577607) (lf 3440961) (lf 1543577607) (lf 1543577607)) (node (lf 12148121765) (lf 98965710602256) (lf 12148121765) (lf 12148121765)) (node (lf 13893214411) (lf 136351656640566) (lf 13893214411) (lf 13893214411)) (node (lf 13282196226605860044900) (lf 87970460336142) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 95117487743109) (lf 3285391) (lf 95117487743109) (lf 95117487743109)) (node (lf 132504104607917) (lf 7084360455804573614104) (lf 132504104607917) (lf 132504104607917)) (node (lf 53331750363153) (lf 9150593966940080570422) (lf 53331750363153) (lf 53331750363153)) (node (lf 140203773485263) (lf 882809991307231294) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 12013707411) (lf 107212987154460) (lf 12013707411) (lf 12013707411)) (node (lf 1107986125593821334) (lf 1080969471201902620) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16711885001) (lf 1062972117538930708) (lf 16711885001) (lf 16711885001)) (node (lf 8523800679) (lf 8781695110963702595632) (lf 8523800679) (lf 8523800679))) (node (node (lf 972865490711134344) (lf 17047249022) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 581699) (lf 9150485867354883948574) (lf 581699) (lf 581699)) (node (lf 1013431976714764448) (lf 666607517010395144) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3178761))) (node (node (node (lf 40133852209159) (lf 3457353) (lf 40133852209159) (lf 40133852209159)) (node (lf 11208532105) (lf 7527172381168909221904) (lf 11208532105) (lf 11208532105)) (node (lf 100344827939109294114897932) (lf 123158993305676) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9150666052579048063176) (lf 1071934784022380558) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 87420906365067) (lf 3473785) (lf 87420906365067) (lf 87420906365067)) (node (lf 12282388627) (lf 7822320290746845429784) (lf 12282388627) (lf 12282388627)) (node (lf 134704470204565) (lf 9150666030031676768320) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129722695729) (lf 15973220462) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 117108257235091) (lf 139651063988252) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819259563) (lf 1117005965339246620) (lf 12819259563) (lf 12819259563)) (node (lf 1827037) (lf 1044957720505810986) (lf 1827037) (lf 1827037)) (node (lf 13872496543863466164280) (lf 655416) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1302559) (lf 954870336271843392) (lf 1302559) (lf 1302559)) (node (lf 112713432342661) (lf 15033794656) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892547) (lf 96766150443016) (lf 1892547) (lf 1892547)) (lf 3375385))))) (node (node (node (node (node (lf 90117) (lf 3522841) (lf 90117) (lf 90117)) (node (lf 10551960982613777367054) (lf 1144019869408149568) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 117111747289221) (lf 918833291573428276) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990851) (lf 107761266884616) (lf 1990851) (lf 1990851))) (node (node (lf 9740205143286557491204) (lf 3391821) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11879620745) (lf 8855364976076177129488) (lf 11879620745) (lf 11879620745)) (node (lf 121509793800333) (lf 123159127523406) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449960491) (lf 130851414065166) (lf 7449960491) (lf 7449960491))) (node (node (lf 113810124955787) (lf 3391869) (lf 113810124955787) (lf 113810124955787)) (node (lf 3825639475) (lf 810734797835190300) (lf 3825639475) (lf 3825639475)) (node (lf 9003002017000365523092) (lf 7822347338732888768584) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13577312605488242360368) (lf 9002812838871671652388) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 117110136283269) (lf 878300893987373086) (lf 117110136283269) (lf 117110136283269)) (node (lf 12013887643) (lf 1117015860944044060) (lf 12013887643) (lf 12013887643)) (node (lf 1827019) (lf 1004407182319927344) (lf 1827019) (lf 1827019)) (node (lf 1121531563521933528) (lf 882809985938522174) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 1597579) (lf 3326245) (lf 1597579) (lf 1597579)) (node (lf 123705863954585) (lf 1144030866671910996) (lf 123705863954585) (lf 123705863954585)) (node (lf 1646665) (lf 1144026467081896012) (lf 1646665) (lf 1646665)) (node (lf 15638241445) (lf 882793497290637324) (lf 15638241445) (lf 15638241445))) (node (node (lf 13490135177) (lf 3359063) (lf 13490135177) (lf 13490135177)) (node (lf 15771984011) (lf 86871619387416) (lf 15771984011) (lf 15771984011)) (node (lf 100948774286038799349235726) (lf 8855256909476329340980) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129722662989) (lf 855765297222058004) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 44531361882121) (lf 107212047613968) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702322573477) (lf 13690830876) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728711) (lf 1044957718224109576) (lf 1728711) (lf 1728711)) (node (lf 16577880243) (lf 792724797640802342) (lf 16577880243) (lf 16577880243))) (node (node (lf 3691175943) (lf 112163273670732) (lf 3691175943) (lf 3691175943)) (node (lf 69823216672799) (lf 105563719991326) (lf 69823216672799) (lf 69823216672799)) (node (lf 761941) (lf 14966833214) (lf 761941) (lf 761941)) (node (lf 1007725) (lf 1071986461069115472) (lf 1007725) (lf 1007725)))) (node (node (node (lf 11074084997) (lf 3309875) (lf 11074084997) (lf 11074084997)) (node (lf 417827) (lf 1143993478645252112) (lf 417827) (lf 417827)) (node (lf 972888033719779464) (lf 116560312827956) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 15638257831) (lf 104463000387596) (lf 15638257831) (lf 15638257831))) (node (node (lf 15944059559947) (lf 3195235) (lf 15944059559947) (lf 15944059559947)) (node (lf 1062946280693858444) (lf 1080958478770372632) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 44535523123217) (lf 9371900851529957670964) (lf 44535523123217) (lf 44535523123217)) (node (lf 69826572574827) (lf 96767761121328) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 97317584773261) (lf 13087473688) (lf 97317584773261) (lf 97317584773261)) (node (lf 65425170161703) (lf 864791188308672540) (lf 65425170161703) (lf 65425170161703)) (node (lf 6510288921) (lf 78070896263182) (lf 6510288921) (lf 6510288921)) (node (lf 136905641074869) (lf 855780691592855600) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10330573028832560988168) (lf 13087801408) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4362543153) (lf 8264961087021922041886) (lf 4362543153) (lf 4362543153)) (node (lf 2089183) (lf 15839518828) (lf 2089183) (lf 2089183)) (lf 3195139))) (node (node (node (lf 9597689991) (lf 3178821) (lf 9597689991) (lf 9597689991)) (node (lf 99517413499013) (lf 131951059927056) (lf 99517413499013) (lf 99517413499013)) (node (lf 1679437) (lf 116561118134336) (lf 1679437) (lf 1679437)) (node (lf 16712016103) (lf 8560054940210190172174) (lf 16712016103) (lf 16712016103))) (node (node (lf 7527046280383705464964) (lf 3482023) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 132504104607889) (lf 8264961083723387158552) (lf 132504104607889) (lf 132504104607889)) (node (lf 679955) (lf 9371846814931498893376) (lf 679955) (lf 679955)) (node (lf 1144046262788374734) (lf 1098986071956291652) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 46731190509587) (lf 100066497314844) (lf 46731190509587) (lf 46731190509587)) (node (lf 66524279136309) (lf 954873077803057180) (lf 66524279136309) (lf 66524279136309)) (node (lf 1007709) (lf 1728672) (lf 1007709) (lf 1007709)) (node (lf 16712130743) (lf 134152230699056) (lf 16712130743) (lf 16712130743))) (node (node (lf 1946378251) (lf 1008913530995081268) (lf 1946378251) (lf 1946378251)) (node (lf 1613893) (lf 9371900839435329765406) (lf 1613893) (lf 1613893)) (node (lf 942181) (lf 87970057682952) (lf 942181) (lf 942181)) (lf 3244301)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522845) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 105014166282395) (lf 954873085252239432) (lf 105014166282395) (lf 105014166282395)) (node (lf 8412634141899923931268) (lf 1116991675178090548) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315726437) (lf 127552476479496) (lf 7315726437) (lf 7315726437))) (node (node (lf 9731907719) (lf 3359055) (lf 9731907719) (lf 9731907719)) (node (lf 96768164659336) (lf 10200776728) (lf 96768164659336) (lf 96768164659336)) (node (lf 990904631520952460) (lf 131955623329876) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 15906726059) (lf 1071944682177413140) (lf 15906726059) (lf 15906726059))) (node (node (lf 927820697673220230) (lf 3506557) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 64324987412501) (lf 918821190502694940) (lf 64324987412501) (lf 64324987412501)) (node (lf 680007) (lf 9371954907919625748556) (lf 680007) (lf 680007)) (node (lf 132507192074417) (lf 1098968476816965668) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7822230218758660702340) (lf 900827138461597726) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 137451705548954) (lf 11544018974) (lf 137451705548954) (lf 137451705548954)) (node (lf 2056403) (lf 1098994319367241776) (lf 2056403) (lf 2056403)) (node (lf 136905708339416) (lf 127556100358206) (lf 136905708339416) (lf 136905708339416)))) (node (node (node (lf 1089541) (lf 3309863) (lf 1089541) (lf 1089541)) (node (lf 106113677861009) (lf 684626310076760080) (lf 106113677861009) (lf 106113677861009)) (node (lf 57729259986953) (lf 1144030865128407124) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547845) (lf 10738565132) (lf 16443547845) (lf 16443547845))) (node (node (lf 5033271307) (lf 3359067) (lf 5033271307) (lf 5033271307)) (node (lf 130304007577771) (lf 7379409281792660979736) (lf 130304007577771) (lf 130304007577771)) (node (lf 131405532684431) (lf 7527136372163099492404) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507057873069) (lf 882786896194338836) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10035389073414974177288) (lf 900827137522073616) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 134152566751396) (lf 16107044892) (lf 134152566751396) (lf 134152566751396)) (node (lf 1826967) (lf 9127485448) (lf 1826967) (lf 1826967)) (node (lf 7852679253) (lf 11140726822) (lf 7852679253) (lf 7852679253))) (node (node (lf 12282175639) (lf 136350985551907) (lf 12282175639) (lf 12282175639)) (node (lf 17114341567) (lf 123155906297886) (lf 17114341567) (lf 17114341567)) (node (lf 761885) (lf 130856849883216) (lf 761885) (lf 761885)) (node (lf 69826975227967) (lf 15972810832) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 13221601413) (lf 3211577) (lf 13221601413) (lf 13221601413)) (node (lf 1466531) (lf 11543904272) (lf 1466531) (lf 1466531)) (node (lf 1044953874296242312) (lf 139650057355316) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16577781927) (lf 9395896332) (lf 16577781927) (lf 16577781927))) (node (node (lf 9887580933094851559428) (lf 3211625) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 167133284139057) (lf 100065759117336) (lf 167133284139057) (lf 167133284139057)) (node (lf 53331750395977) (lf 7379562420672666271798) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826438291535) (lf 1098975076840013872) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 792721505079378060) (lf 878307490654584856) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 105015642841255) (lf 1116992771199516700) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101272277) (lf 14966439950) (lf 15101272277) (lf 15101272277)) (node (lf 1117027414004367540) (lf 107763951239216) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 88520954912905) (lf 13826023502) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953567408) (lf 7527136360068471586846) (lf 12953567408) (lf 12953567408)) (node (lf 12986944728738600517712) (lf 6493884492663606050824) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3285391))) (node (node (node (lf 10134610055) (lf 3342661) (lf 10134610055) (lf 10134610055)) (node (lf 1324114368157466630) (lf 7084360451406527102992) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 44535388872717) (lf 139650862661696) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175145189) (lf 78070694739982) (lf 16175145189) (lf 16175145189))) (node (node (lf 1171471) (lf 3391859) (lf 1171471) (lf 1171471)) (node (lf 92487031301390908245950482) (lf 7379562404179991855128) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1728659) (lf 9371864829330008408128) (lf 1728659) (lf 1728659)) (node (lf 62129856946281) (lf 130852622024784) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 46732801155093) (lf 109964249595932) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737953542169) (lf 927853678659469340) (lf 35737953542169) (lf 35737953542169)) (node (lf 680011) (lf 1004399485067329574) (lf 680011) (lf 680011)) (node (lf 17114783927) (lf 104458973855800) (lf 17114783927) (lf 17114783927))) (node (node (lf 10671579275) (lf 900827140072210486) (lf 10671579275) (lf 10671579275)) (node (lf 46734143692805) (lf 12081004596) (lf 46734143692805) (lf 46734143692805)) (node (lf 1892581) (lf 10738532360) (lf 1892581) (lf 1892581)) (lf 3457297)))) (node (node (node (node (lf 1335429) (lf 3473695) (lf 1335429) (lf 1335429)) (node (lf 105014031999119) (lf 927853686511222860) (lf 105014031999119) (lf 105014031999119)) (node (lf 5302198343) (lf 954863188104085558) (lf 5302198343) (lf 5302198343)) (node (lf 7315693637) (lf 6493893502061884063756) (lf 7315693637) (lf 7315693637))) (node (node (lf 84122371432581) (lf 3490127) (lf 84122371432581) (lf 84122371432581)) (node (lf 127555161342088) (lf 900803493189877784) (lf 127555161342088) (lf 127555161342088)) (node (lf 1062970472097415308) (lf 136354475212896) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16846250155) (lf 738671706507608084) (lf 16846250155) (lf 16846250155))) (node (node (lf 1187857) (lf 3441023) (lf 1187857) (lf 1187857)) (node (lf 31339638464533) (lf 1080950779503951900) (lf 31339638464533) (lf 31339638464533)) (node (lf 581655) (lf 122607358337072) (lf 581655) (lf 581655)) (node (lf 1085498367919587504) (lf 107763145932836) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1677910035) (lf 1144021518340046878) (lf 1677910035) (lf 1677910035)) (node (lf 532533) (lf 918828892587393054) (lf 532533) (lf 532533)) (node (lf 2056347) (lf 1004410480989077554) (lf 2056347) (lf 2056347)) (node (lf 1007731) (lf 13153992772) (lf 1007731) (lf 1007731)))) (node (node (node (lf 4630585349) (lf 3178801) (lf 4630585349) (lf 4630585349)) (node (lf 864779649745617040) (lf 9663905808) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 57729796874249) (lf 1117024660526923888) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944167) (lf 792710503989641228) (lf 7449944167) (lf 7449944167))) (node (node (lf 11476770955) (lf 3375457) (lf 11476770955) (lf 11476770955)) (node (lf 97318390243469) (lf 11543969816) (lf 97318390243469) (lf 97318390243469)) (node (lf 1071978770998018190) (lf 9150449850652492824628) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 132507057627309) (lf 1062930883168305172) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 79724190736521) (lf 1144021517400522768) (lf 79724190736521) (lf 79724190736521)) (node (lf 1499191) (lf 864790088797028380) (lf 1499191) (lf 1499191)) (node (lf 9076798002143725928598) (lf 1004399483322499084) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 66528305913909) (lf 1071950177185169450) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12282224791) (lf 12080144436) (lf 12282224791) (lf 12282224791)) (node (lf 12819292319) (lf 7379508364282998194206) (lf 12819292319) (lf 12819292319)) (node (lf 123160135106764) (lf 1826896) (lf 123160135106764) (lf 123160135106764)) (node (lf 14093884494345342271550) (lf 130857453863016) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 7231862348606289805445) (lf 3244351) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1315106069256880132) (lf 1080958478233501712) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 7181295691) (lf 116560447045686) (lf 7181295691) (lf 7181295691)) (node (lf 66528037642341) (lf 134149814779916) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 9887797112474236461060) (lf 3195245) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 11879686289) (lf 136349643374616) (lf 11879686289) (lf 11879686289)) (node (lf 53331750395921) (lf 9150449851752004452406) (lf 53331750395921) (lf 53331750395921)) (node (lf 140203907735783) (lf 129753110380600) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 3422724115) (lf 1008913529116033048) (lf 3422724115) (lf 3422724115)) (node (lf 855784546461073558) (lf 927847081589604380) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101272265) (lf 116008409301012) (lf 15101272265) (lf 15101272265)) (node (lf 8523817079) (lf 1098975073886928944) (lf 8523817079) (lf 8523817079))) (node (node (lf 7969714099905612644488) (lf 15033983072) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12953452704) (lf 9150449838557864919070) (lf 12953452704) (lf 12953452704)) (node (lf 123709890961569) (lf 6493893499862860808200) (lf 123709890961569) (lf 123709890961569)) (lf 3350935))) (node (node (node (lf 13356032135) (lf 3375433) (lf 13356032135) (lf 13356032135)) (node (lf 127005875298439) (lf 7379562399781945344016) (lf 127005875298439) (lf 127005875298439)) (node (lf 100344237589254090412032012) (lf 139651399532616) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16712081641) (lf 107761669537806) (lf 16712081641) (lf 16712081641))) (node (node (lf 43432789794827) (lf 3408249) (lf 43432789794827) (lf 43432789794827)) (node (lf 133602945179827) (lf 8265006119719660945432) (lf 133602945179827) (lf 133602945179827)) (node (lf 102762089264516544363790356) (lf 8265096213702441074752) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856913457) (lf 1099008062188847212) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 83418980840616371656237074) (lf 123158389325852) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 11511056563710617616408) (lf 1144026463994478620) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 614427) (lf 122606955462698) (lf 614427) (lf 614427)) (node (lf 66528440295481) (lf 12751192120) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1946378261) (lf 1144021519950659638) (lf 1946378261) (lf 1946378261)) (node (lf 97926681115943859833552900) (lf 13691617356) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876131) (lf 7231916385199915925512) (lf 1876131) (lf 1876131)) (lf 3277077)))) (node (node (node (node (lf 1335431) (lf 3195173) (lf 1335431) (lf 1335431)) (node (lf 8191210140627843072142) (lf 1144026468625399884) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 13490512007) (lf 1144014372453990454) (lf 13490512007) (lf 13490512007)) (node (lf 6778560549) (lf 7231790286609372577804) (lf 6778560549) (lf 6778560549))) (node (node (lf 13490004101) (lf 3424597) (lf 13490004101) (lf 13490004101)) (node (lf 1342130965958639626) (lf 1008889885857382424) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 43435743043599) (lf 139654620758136) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584194667) (lf 792714903646765076) (lf 7584194667) (lf 7584194667))) (node (node (lf 26939175854089) (lf 1597475) (lf 26939175854089) (lf 26939175854089)) (node (lf 7852171301) (lf 12080021532) (lf 7852171301) (lf 7852171301)) (node (lf 1827033) (lf 1004384089891045384) (lf 1827033) (lf 1827033)) (node (lf 7852679219) (lf 11006509092) (lf 7852679219) (lf 7852679219))) (node (node (lf 2080563219) (lf 1597612) (lf 2080563219) (lf 2080563219)) (node (lf 1564735) (lf 1116987276192055326) (lf 1564735) (lf 1564735)) (node (lf 6510321741) (lf 134154579509304) (lf 6510321741) (lf 6510321741)) (node (lf 2089211) (lf 134153572876356) (lf 2089211) (lf 2089211)))) (node (node (node (lf 4630683653) (lf 3162419) (lf 4630683653) (lf 4630683653)) (node (lf 1008911880453030032) (lf 900799095143366672) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 99135754527527676485861384) (lf 105565196386356) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449927719) (lf 76971183112204) (lf 7449927719) (lf 7449927719))) (node (node (lf 13624270987) (lf 3490145) (lf 13624270987) (lf 13624270987)) (node (lf 792728653582860428) (lf 918828892184739864) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62127843434573) (lf 9371846808334429126708) (lf 62127843434573) (lf 62127843434573)) (node (lf 1080994218401956012) (lf 130851816718356) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 97316511015049) (lf 94568200822808) (lf 97316511015049) (lf 97316511015049)) (node (lf 65425170178103) (lf 954862082686615580) (lf 65425170178103) (lf 65425170178103)) (node (lf 8120901717) (lf 1099000914021089292) (lf 8120901717) (lf 8120901717)) (node (lf 136905641320629) (lf 855780690384846896) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 31337759285257) (lf 13087719478) (lf 31337759285257) (lf 31337759285257)) (node (lf 1144019871287656606) (lf 9150395795362336374814) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1040479) (lf 1099005867393450088) (lf 1040479) (lf 1040479)) (node (lf 1148555359906676926) (lf 134156391448686) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 2617319431) (lf 3473729) (lf 2617319431) (lf 2617319431)) (node (lf 11611185285) (lf 100065222246416) (lf 11611185285) (lf 11611185285)) (node (lf 15772262603) (lf 139650191573046) (lf 15772262603) (lf 15772262603)) (node (lf 13282160193960349040712) (lf 1098966279539032078) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 112711552868493) (lf 3375473) (lf 112711552868493) (lf 112711552868493)) (node (lf 132503030833297) (lf 7527082313574408159256) (lf 132503030833297) (lf 132503030833297)) (node (lf 62127843385361) (lf 9371954895824997842998) (lf 62127843385361) (lf 62127843385361)) (node (lf 140203773452495) (lf 12751994942) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 7748434236364146507923) (lf 13087637532) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107989974220062870) (lf 1116998268757737500) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14564270233) (lf 1098994317488193556) (lf 14564270233) (lf 14564270233)) (node (lf 8523800631) (lf 127555160834096) (lf 8523800631) (lf 8523800631))) (node (node (lf 972865490711117960) (lf 819754091852234787) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 614467) (lf 8855355976573503766558) (lf 614467) (lf 614467)) (node (lf 123709958095008) (lf 8781316786604770230280) (lf 123709958095008) (lf 123709958095008)) (lf 3211529))) (node (node (node (lf 13745036271621) (lf 3539273) (lf 13745036271621) (lf 13745036271621)) (node (lf 15637733541) (lf 7600959357463881646096) (lf 15637733541) (lf 15637733541)) (node (lf 130305886871749) (lf 131955086458956) (lf 130305886871749) (lf 130305886871749)) (node (lf 1925227) (lf 9530114062) (lf 1925227) (lf 1925227))) (node (node (lf 113809185431691) (lf 3506553) (lf 113809185431691) (lf 113809185431691)) (node (lf 16308953267) (lf 8265096191712208519192) (lf 16308953267) (lf 16308953267)) (node (lf 9003002018649834406084) (lf 9372026958916594040896) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129722499121) (lf 16375873652) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 117110136283283) (lf 94568940027934) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819259547) (lf 1144027563506122780) (lf 12819259547) (lf 12819259547)) (node (lf 1810643) (lf 1071979318270083114) (lf 1810643) (lf 1810643)) (node (lf 13872496543863466033208) (lf 15570108472) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 34636696838159) (lf 1008913531800387648) (lf 34636696838159) (lf 34636696838159)) (node (lf 125908377215173) (lf 16107536496) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892515) (lf 9127264264) (lf 1892515) (lf 1892515)) (lf 3408153))))) (node (node (node (node (node (lf 155653) (lf 3375389) (lf 155653) (lf 155653)) (node (lf 86441664369572064459407374) (lf 1144021520621748288) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 125908377182341) (lf 954862088592457780) (lf 125908377182341) (lf 125908377182341)) (node (lf 1990819) (lf 1062924286098538504) (lf 1990819) (lf 1990819))) (node (node (lf 9740205143287027277830) (lf 3440973) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 15637815461) (lf 9150539902853831098384) (lf 15637815461) (lf 15637815461)) (node (lf 130305886822541) (lf 136353267253326) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040960235) (lf 134149948997646) (lf 16040960235) (lf 16040960235))) (node (node (lf 113810124955783) (lf 3416479) (lf 113810124955783) (lf 113810124955783)) (node (lf 3557187621) (lf 819741997224149020) (lf 3557187621) (lf 3557187621)) (node (lf 729159) (lf 8855365006862502707272) (lf 729159) (lf 729159)) (node (lf 13577312604388730732592) (lf 97867541135396) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 810731505810817156) (lf 819744752982736926) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 104465551409306) (lf 1144037459110920220) (lf 104465551409306) (lf 104465551409306)) (node (lf 2056415) (lf 122607358312496) (lf 2056415) (lf 2056415)) (node (lf 136905708437736) (lf 107764890763326) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 1335443) (lf 3162407) (lf 1335443) (lf 1335443)) (node (lf 106113677910161) (lf 1080987068958376032) (lf 106113677910161) (lf 106113677910161)) (node (lf 44535120453701) (lf 1008922876307046484) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443613413) (lf 87970326118412) (lf 16443613413) (lf 16443613413))) (node (node (lf 7379382255801213173892) (lf 3408215) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1053936882281627786) (lf 6641539518842936737816) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 100949364644900102929465358) (lf 9150404814656219037748) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584194637) (lf 1098959680723943444) (lf 7584194637) (lf 7584194637))) (node (node (lf 44533509398541) (lf 13087408144) (lf 44533509398541) (lf 44533509398541)) (node (lf 134702322573461) (lf 13825064988) (lf 134702322573461) (lf 134702322573461)) (node (lf 2023635) (lf 1062972116733624328) (lf 2023635) (lf 2023635)) (node (lf 9224480056519836713138) (lf 91264834273318) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10268893331) (lf 116561320181844) (lf 10268893331) (lf 10268893331)) (node (lf 1432179870104207390) (lf 109961766567966) (lf 1432179870104207390) (lf 1432179870104207390)) (node (lf 6241820701) (lf 1062972120760156228) (lf 6241820701) (lf 6241820701)) (node (lf 958573) (lf 1099008059235991632) (lf 958573) (lf 958573)))) (node (node (node (lf 13221568645) (lf 3359031) (lf 13221568645) (lf 13221568645)) (node (lf 1351843) (lf 774706006990241808) (lf 1351843) (lf 1351843)) (node (lf 1044945627757707400) (lf 123157382692916) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16577847527) (lf 107761535320076) (lf 16577847527) (lf 16577847527))) (node (node (lf 42333143932939) (lf 3228003) (lf 42333143932939) (lf 42333143932939)) (node (lf 1450033) (lf 1116987275789402136) (lf 1450033) (lf 1450033)) (node (lf 62128917192783) (lf 9371954894725486215220) (lf 62128917192783) (lf 62128917192783)) (node (lf 69826572574823) (lf 882802294725836848) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 97317584773257) (lf 878300893584719896) (lf 97317584773257) (lf 97317584773257)) (node (lf 93696104730989123407855638) (lf 918834384642424860) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120901705) (lf 122605076611086) (lf 8120901705) (lf 8120901705)) (node (lf 134705544077493) (lf 104465416306736) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10330573028832560971784) (lf 13422362659) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1441187619047669808) (lf 9150404802561591132190) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1826975) (lf 15973736558) (lf 1826975) (lf 1826975)) (lf 3227907))) (node (node (node (lf 10134560903) (lf 3195205) (lf 10134560903) (lf 10134560903)) (node (lf 125906229502117) (lf 136349106503696) (lf 125906229502117) (lf 125906229502117)) (node (lf 59928551710789) (lf 123158187999296) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638257865) (lf 8781415869095107444750) (lf 15638257865) (lf 15638257865))) (node (node (lf 918828891648401546) (lf 3506545) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1080969475564863632) (lf 8855256894083166552088) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1745107) (lf 7600977398250670227520) (lf 1745107) (lf 1745107)) (node (lf 1144046262788341966) (lf 13154648132) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 15944596496389) (lf 107214597963804) (lf 15944596496389) (lf 15944596496389)) (node (lf 35737953558553) (lf 1008916274136809500) (lf 35737953558553) (lf 35737953558553)) (node (lf 761883) (lf 1826976) (lf 761883) (lf 761883)) (node (lf 17114783987) (lf 11945836594) (lf 17114783987) (lf 17114783987))) (node (node (lf 2080595987) (lf 1144021519816441908) (lf 2080595987) (lf 2080595987)) (node (lf 46734412161093) (lf 9150593953745941037086) (lf 46734412161093) (lf 46734412161093)) (node (lf 876647) (lf 1062937482117349384) (lf 876647) (lf 876647)) (lf 3293453)))) (node (node (node (node (lf 1106053) (lf 3359007) (lf 1106053) (lf 1106053)) (node (lf 88521357582479) (lf 1008916280780783688) (lf 88521357582479) (lf 88521357582479)) (node (lf 8412670170696942895236) (lf 1144013272942362676) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852597349) (lf 129751499767816) (lf 7852597349) (lf 7852597349))) (node (node (lf 10268778631) (lf 3408207) (lf 10268778631) (lf 10268778631)) (node (lf 127555161342116) (lf 810731499300290584) (lf 127555161342116) (lf 127555161342116)) (node (lf 1062962225558880396) (lf 136353669906516) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16846282987) (lf 1098966279941685268) (lf 16846282987) (lf 16846282987))) (node (node (lf 927828394321764490) (lf 3359103) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 3825639461) (lf 927828389891653660) (lf 3825639461) (lf 3825639461)) (node (lf 778311) (lf 9371900865823608832078) (lf 778311) (lf 778311)) (node (lf 132507057856689) (lf 855774094523088932) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 954862087049461892) (lf 918841536971112478) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 137450900242586) (lf 810742501530304542) (lf 137450900242586) (lf 137450900242586)) (node (lf 1728667) (lf 1099000916437008432) (lf 1728667) (lf 1728667)) (node (lf 136905574121688) (lf 129755123646526) (lf 136905574121688) (lf 136905574121688)))) (node (node (node (lf 872488965) (lf 3162411) (lf 872488965) (lf 872488965)) (node (lf 123705863905425) (lf 774702708455309328) (lf 123705863905425) (lf 123705863905425)) (node (lf 57729796874309) (lf 1080987067414872160) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547813) (lf 738667310071709708) (lf 16443547813) (lf 16443547813))) (node (node (lf 2885804043) (lf 3391835) (lf 2885804043) (lf 2885804043)) (node (lf 95119232770189) (lf 8264852997332330070040) (lf 95119232770189) (lf 95119232770189)) (node (lf 1071978770998051014) (lf 7822284277342989189172) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 130307900154029) (lf 8707745989688981749780) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10035389090457605750796) (lf 918841536031588368) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 134152566751380) (lf 16643981340) (lf 134152566751380) (lf 134152566751380)) (node (lf 2023623) (lf 1004380791624548364) (lf 2023623) (lf 2023623)) (node (lf 8121131109) (lf 134151559610406) (lf 8121131109) (lf 8121131109))) (node (node (lf 10671546515) (lf 136350985551939) (lf 10671546515) (lf 10671546515)) (node (lf 106115691372703) (lf 131951999451166) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101305045) (lf 134154579509328) (lf 15101305045) (lf 15101305045)) (node (lf 14093884496544902529118) (lf 16375513168) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 11074183301) (lf 3277113) (lf 11074183301) (lf 11074183301)) (node (lf 1351717) (lf 810742500590780432) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 105565330604086) (lf 1663051) (lf 1663051)) (node (lf 15503777959) (lf 127552744914956) (lf 15503777959) (lf 15503777959))) (node (node (lf 9887797105876965343236) (lf 3309929) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 167133284016144) (lf 105563317338136) (lf 167133284016144) (lf 167133284016144)) (node (lf 62127843418185) (lf 7527136373262611120182) (lf 62127843418185) (lf 62127843418185)) (node (lf 13503521126143666995278) (lf 11812470832) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 792721505079378056) (lf 900827138058944536) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 105015642841239) (lf 1144014369366392860) (lf 105015642841239) (lf 105015642841239)) (node (lf 14564368585) (lf 122606285127700) (lf 14564368585) (lf 14564368585)) (node (lf 1103514964915290292) (lf 1044931877553176624) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 119307817394325) (lf 14227767331) (lf 119307817394325) (lf 119307817394325)) (node (lf 12953567392) (lf 7600923336363444011038) (lf 12953567392) (lf 12953567392)) (node (lf 1585320401457348696) (lf 7231754255613330292744) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3293443))) (node (node (node (lf 11208351879) (lf 3211591) (lf 11208351879) (lf 11208351879)) (node (lf 10847144912192639614982) (lf 7527082309176361648144) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 59928820162573) (lf 116561655005256) (lf 59928820162573) (lf 59928820162573)) (node (lf 16712016101) (lf 8707718964792682594318) (lf 16712016101) (lf 16712016101))) (node (node (lf 17043571204107) (lf 3424627) (lf 17043571204107) (lf 17043571204107)) (node (lf 11289920812058490978322) (lf 7527136356769936703512) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1744981) (lf 7822347334334842257472) (lf 1744981) (lf 1744981)) (node (lf 62129856946257) (lf 134151156957264) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 46731190509573) (lf 112163272884252) (lf 46731190509573) (lf 46731190509573)) (node (lf 66524816023605) (lf 954875276826345500) (lf 66524816023605) (lf 66524816023605)) (node (lf 1007699) (lf 122606687223846) (lf 1007699) (lf 1007699)) (node (lf 16577781943) (lf 1044939574134423608) (lf 16577781943) (lf 16577781943))) (node (node (lf 1302683) (lf 918841538581725238) (lf 1302683) (lf 1302683)) (node (lf 46734412128261) (lf 12215222326) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925349) (lf 90169080578056) (lf 1925349) (lf 1925349)) (lf 3522833)))) (node (node (node (node (lf 1597573) (lf 3490079) (lf 1597573) (lf 1597573)) (node (lf 8191075032088930599054) (lf 954875284275494988) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 98531217785703672605851654) (lf 1008906383632629814) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693605) (lf 639588116658765836) (lf 7315693605) (lf 7315693605))) (node (node (lf 9731907717) (lf 3539279) (lf 9731907717) (lf 9731907717)) (node (lf 127555161325704) (lf 918817891967795224) (lf 127555161325704) (lf 127555161325704)) (node (lf 1695823) (lf 139653010145376) (lf 1695823) (lf 1695823)) (node (lf 15772246187) (lf 9002749779680795328532) (lf 15772246187) (lf 15772246187))) (node (node (lf 9346855575561) (lf 3473791) (lf 9346855575561) (lf 9346855575561)) (node (lf 64325255864357) (lf 1116979577059786780) (lf 64325255864357) (lf 64325255864357)) (node (lf 974871) (lf 630578720192692232) (lf 974871) (lf 974871)) (node (lf 132507124990128) (lf 1044925280483409956) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 2080579607) (lf 1409059) (lf 2080579607) (lf 2080579607)) (node (lf 532509) (lf 954857689606422558) (lf 532509) (lf 532509)) (node (lf 9224371956932425629850) (lf 122608297689144) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1007723) (lf 127556503011396) (lf 1007723) (lf 1007723)))) (node (node (node (lf 2483134469) (lf 3211569) (lf 2483134469) (lf 2483134469)) (node (lf 1008894837821472912) (lf 810727101253779472) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 99135754527527676485877828) (lf 1144046258291196016) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047274567) (lf 7010555458514021908492) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624254603) (lf 3408225) (lf 13624254603) (lf 13624254603)) (node (lf 130304007577765) (lf 810742501127651352) (lf 130304007577765) (lf 130304007577765)) (node (lf 8781650092016033906830) (lf 9371810779537410097204) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 130307497500845) (lf 1071938082557263892) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 88520417992845) (lf 89620398440472) (lf 88520417992845) (lf 88520417992845)) (node (lf 34638441930803) (lf 900818886352863260) (lf 34638441930803) (lf 34638441930803)) (node (lf 1777753) (lf 1004410478438940684) (lf 1777753) (lf 1777753)) (node (lf 7852564565) (lf 11409162282) (lf 7852564565) (lf 7852564565))) (node (node (lf 12282159239) (lf 13087703092) (lf 12282159239) (lf 12282159239)) (node (lf 17114325175) (lf 7527082316872943042590) (lf 17114325175) (lf 17114325175)) (node (lf 1826911) (lf 1062977070374420584) (lf 1826911) (lf 1826911)) (node (lf 140204310388927) (lf 134155988795496) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1105927) (lf 3350935) (lf 1105927) (lf 1105927)) (node (lf 10773348927598900822020) (lf 1116987275252531216) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5302214667) (lf 123157516910646) (lf 5302214667) (lf 5302214667)) (node (lf 62129454227529) (lf 81373390077966) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 95117487743115) (lf 3244397) (lf 95117487743115) (lf 95117487743115)) (node (lf 16174686381) (lf 139648178307096) (lf 16174686381) (lf 16174686381)) (node (lf 62127843418129) (lf 9371810780636921724982) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192058063) (lf 134151156957240) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 82814444134824463330082835) (lf 1080971123154092056) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1107989974220161190) (lf 954868679756480540) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16711950553) (lf 1004410478975811604) (lf 16711950553) (lf 16711950553)) (node (lf 8121147447) (lf 11811815472) (lf 8121147447) (lf 8121147447))) (node (node (lf 972865490711134356) (lf 16107724912) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1597507) (lf 9371810767442782191646) (lf 1597507) (lf 1597507)) (node (lf 123709958095064) (lf 78074452492296) (lf 123709958095064) (lf 123709958095064)) (lf 3514795))) (node (node (node (lf 1122313) (lf 3408201) (lf 1122313) (lf 1122313)) (node (lf 1035927981061849222) (lf 7600923328666862616592) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100344827885064449117683724) (lf 113263388508236) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16175145161) (lf 1044913185855504398) (lf 16175145161) (lf 16175145161))) (node (node (lf 43432789794823) (lf 3424633) (lf 43432789794823) (lf 43432789794823)) (node (lf 12148170899) (lf 8855301930079440338968) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726248130400632852) (lf 9150539929242110165056) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856716849) (lf 15839002732) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 83418980840616371454885892) (lf 131954482479132) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11511308769138242404404) (lf 954876376337989660) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 1007643) (lf 1004410480452206634) (lf 1007643) (lf 1007643)) (node (lf 66528306077753) (lf 13153894456) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1946329101) (lf 900827140743299136) (lf 1946329101) (lf 1946329101)) (node (lf 117111747322053) (lf 13825835086) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925351) (lf 792708306576998408) (lf 1925351) (lf 1925351)) (lf 3293461)))) (node (node (node (node (lf 1597575) (lf 3227941) (lf 1597575) (lf 1597575)) (node (lf 8191210140077751713934) (lf 1008919579315667022) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 15503843527) (lf 1080973873275338824) (lf 15503843527) (lf 15503843527)) (node (lf 15906709733) (lf 81373255860236) (lf 15906709733) (lf 15906709733))) (node (node (lf 10268844169) (lf 3473749) (lf 10268844169) (lf 10268844169)) (node (lf 1342130965958639626) (lf 1116976278524887064) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 61028197556239) (lf 7527091336166825705524) (lf 61028197556239) (lf 61028197556239)) (node (lf 62129722712141) (lf 96766955749396) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 44531361898505) (lf 107214597963811) (lf 44531361898505) (lf 44531361898505)) (node (lf 7852171285) (lf 12214255644) (lf 7852171285) (lf 7852171285)) (node (lf 1777863) (lf 1004393985495842824) (lf 1777863) (lf 1777863)) (node (lf 111830139851395719213236274) (lf 9003074047650059616292) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 3691175955) (lf 100067101294627) (lf 3691175955) (lf 3691175955)) (node (lf 35738356211743) (lf 1144008873956327454) (lf 35738356211743) (lf 35738356211743)) (node (lf 794717) (lf 1728568) (lf 794717) (lf 794717)) (node (lf 2056435) (lf 1062977062656868432) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4630814725) (lf 3195187) (lf 4630814725) (lf 4630814725)) (node (lf 303139) (lf 918813493921284112) (lf 303139) (lf 303139)) (node (lf 128106595147973) (lf 109963242962996) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040927463) (lf 9395699724) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624500363) (lf 3514795) (lf 13624500363) (lf 13624500363)) (node (lf 1062946280693907620) (lf 927836091439497240) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 44535523155985) (lf 7600977391653600460852) (lf 44535523155985) (lf 44535523155985)) (node (lf 1067481769849749676) (lf 134150351650836) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 97317584773263) (lf 94568939978776) (lf 97317584773263) (lf 97317584773263)) (node (lf 31339772698647) (lf 1008905279020367900) (lf 31339772698647) (lf 31339772698647)) (node (lf 5973385241) (lf 14966423564) (lf 5973385241) (lf 5973385241)) (node (lf 134706483601589) (lf 96762392412208) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10330428896601853558792) (lf 12885426211) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1581121) (lf 9371756724247253647390) (lf 1581121) (lf 1581121)) (node (lf 778271) (lf 1071986468652433516) (lf 778271) (lf 778271)) (lf 1148553160883421374))) (node (node (node (lf 4764803079) (lf 3506497) (lf 4764803079) (lf 4764803079)) (node (lf 15369347237) (lf 105562780467216) (lf 15369347237) (lf 15369347237)) (node (lf 15772278987) (lf 109964048269376) (lf 15772278987) (lf 15772278987)) (node (lf 136905372803303) (lf 10738581518) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 112711552835717) (lf 3408241) (lf 112711552835717) (lf 112711552835717)) (node (lf 12953460881) (lf 8855247886883911794712) (lf 12953460881) (lf 12953460881)) (node (lf 62128917192721) (lf 7600959383852160712768) (lf 62128917192721) (lf 62128917192721)) (node (lf 9372026984762366017742) (lf 107762877595716) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1220629) (lf 1335324) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 1144019866924613660) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711884953) (lf 14966587448) (lf 16711884953) (lf 16711884953)) (node (lf 16712130803) (lf 8781713125362212110384) (lf 16712130803) (lf 16712130803))) (node (node (lf 1269787) (lf 819754092724666420) (lf 1269787) (lf 1269787)) (node (lf 1614019) (lf 9371864810638310735902) (lf 1614019) (lf 1614019)) (node (lf 123709958062240) (lf 81372987424776) (lf 123709958062240) (lf 123709958062240)) (lf 3293449))) (node (node (node (lf 40133852209157) (lf 3162443) (lf 40133852209157) (lf 40133852209157)) (node (lf 11879637129) (lf 8855337954478412857360) (lf 11879637129) (lf 11879637129)) (node (lf 112713566560397) (lf 136353133035596) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449976939) (lf 8781713106670514438158) (lf 7449976939) (lf 7449976939))) (node (node (lf 87420906365063) (lf 3187075) (lf 87420906365063) (lf 87420906365063)) (node (lf 16308920467) (lf 9150593950447406153752) (lf 16308920467) (lf 16308920467)) (node (lf 8117540287063797563540) (lf 9372062987713613070400) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129454063665) (lf 765702101975515172) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 99516071190661) (lf 107213927727134) (lf 99516071190661) (lf 99516071190661)) (node (lf 16845889715) (lf 1008922871206674460) (lf 16845889715) (lf 16845889715)) (node (lf 1810635) (lf 1099000916034355242) (lf 1810635) (lf 1810635)) (node (lf 13872496543862660726840) (lf 1099008059235991608) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10551960965571011592206) (lf 1080971125838446656) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 117111478853765) (lf 16644407416) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990891) (lf 855758701360300040) (lf 1990891) (lf 1990891)) (lf 3424537))))) (node (node (node (node (node (lf 90119) (lf 3391773) (lf 90119) (lf 90119)) (node (lf 88521357615255) (lf 918844288233209928) (lf 88521357615255) (lf 88521357615255)) (node (lf 8412670172896167502018) (lf 1008905284121002036) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8929278100447367282850) (lf 1071931485487497224) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9740205143287027277828) (lf 3457357) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 15637717129) (lf 9371954874934276915216) (lf 15637717129) (lf 15637717129)) (node (lf 130306960629901) (lf 139651802185806) (lf 130306960629901) (lf 130306960629901)) (node (lf 16846266603) (lf 87970862792724) (lf 16846266603) (lf 16846266603))) (node (node (lf 711647915559436422) (lf 3441021) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 3557187605) (lf 864777994168942620) (lf 3557187605) (lf 3557187605)) (node (lf 974937) (lf 9371900862525073948744) (lf 974937) (lf 974937)) (node (lf 132507192107241) (lf 90165322645540) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 954846693886673028) (lf 878301993499017246) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 137451705614506) (lf 1144046255204073500) (lf 137451705614506) (lf 137451705614506)) (node (lf 1826971) (lf 1062972119417978928) (lf 1826971) (lf 1826971)) (node (lf 136905708437720) (lf 1044939574134571070) (lf 136905708437720) (lf 136905708437720)))) (node (node (node (lf 1597587) (lf 3211559) (lf 1597587) (lf 1597587)) (node (lf 123705863954577) (lf 1144037463741677664) (lf 123705863954577) (lf 123705863954577)) (node (lf 57729259987013) (lf 1080980470345105492) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676933) (lf 1062937482385784844) (lf 15906676933) (lf 15906676933))) (node (node (lf 1006739467) (lf 3424599) (lf 1006739467) (lf 1006739467)) (node (lf 97318390292645) (lf 6715326495137909162008) (lf 97318390292645) (lf 97318390292645)) (node (lf 100949364644900102929432590) (lf 9371765743541136310324) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7315693645) (lf 9932570644) (lf 7315693645) (lf 7315693645))) (node (node (lf 44533509398537) (lf 878301992559493136) (lf 44533509398537) (lf 44533509398537)) (node (lf 134702322458773) (lf 14227767324) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728663) (lf 1071979315988381704) (lf 1728663) (lf 1728663)) (node (lf 2007157) (lf 1071947978161717286) (lf 2007157) (lf 2007157))) (node (node (lf 10671562903) (lf 123158389948512) (lf 10671562903) (lf 10671562903)) (node (lf 12953575607) (lf 113260301500446) (lf 12953575607) (lf 12953575607)) (node (lf 761933) (lf 1099000917779185732) (lf 761933) (lf 761933)) (node (lf 1711434936395595868) (lf 15838576720) (lf 1711434936395595868) (lf 1711434936395595868)))) (node (node (node (lf 10000375941) (lf 3424567) (lf 10000375941) (lf 10000375941)) (node (lf 1368227) (lf 86871082516496) (lf 1368227) (lf 1368227)) (node (lf 8560262138234951729288) (lf 131953475846196) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040911047) (lf 1062926485121794060) (lf 16040911047) (lf 16040911047))) (node (node (lf 15944059559941) (lf 3309923) (lf 15944059559941) (lf 15944059559941)) (node (lf 62126769446929) (lf 1144008873553674264) (lf 62126769446929) (lf 62126769446929)) (node (lf 53331750412305) (lf 9372026952319524274228) (lf 53331750412305) (lf 53331750412305)) (node (lf 69826572574799) (lf 96767761317936) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 6493974569610265067656) (lf 878301993096364056) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 93696104703966975552176150) (lf 954863182198259740) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5973286937) (lf 1044957718626762766) (lf 5973286937) (lf 5973286937)) (node (lf 1117027414004498644) (lf 882802289357127728) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 88520954929301) (lf 13423370312) (lf 88520954929301) (lf 88520954929301)) (node (lf 106115691323553) (lf 9371765731446508404766) (lf 106115691323553) (lf 106115691323553)) (node (lf 1843297) (lf 5239505895649074839560) (lf 1843297) (lf 1843297)) (lf 3252619))) (node (node (node (lf 11208302727) (lf 3227973) (lf 11208302727) (lf 11208302727)) (node (lf 8412526040113556504708) (lf 139647641436176) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 42336231399437) (lf 131954281152576) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905372803301) (lf 792711603501269006) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 918828891447050372) (lf 3539313) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1466419) (lf 9150404799263056248856) (lf 1466419) (lf 1466419)) (node (lf 1728707) (lf 8265060184905422045248) (lf 1728707) (lf 1728707)) (node (lf 1144045712696983758) (lf 127554087092304) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 29139004497941) (lf 107215269134364) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524816023607) (lf 1117002666804314140) (lf 66524816023607) (lf 66524816023607)) (node (lf 778315) (lf 90165524168740) (lf 778315) (lf 778315)) (node (lf 16577880247) (lf 11946033202) (lf 16577880247) (lf 16577880247))) (node (node (lf 2080595979) (lf 864791194952532022) (lf 2080595979) (lf 2080595979)) (node (lf 55530505183301) (lf 9371954882630858309662) (lf 55530505183301) (lf 55530505183301)) (node (lf 942183) (lf 1071944681372106760) (lf 942183) (lf 942183)) (lf 3162383)))) (node (node (node (node (lf 1138821) (lf 3408159) (lf 1138821) (lf 1138821)) (node (lf 105014166282391) (lf 1080973874818842696) (lf 105014166282391) (lf 105014166282391)) (node (lf 8412670172895966150788) (lf 900819992575541302) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258181) (lf 134149546344456) (lf 7047258181) (lf 7047258181))) (node (node (lf 110511187370119) (lf 3440975) (lf 110511187370119) (lf 110511187370119)) (node (lf 1044931881714614408) (lf 819738698689249304) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1062970472097464460) (lf 139652204838996) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040943819) (lf 10738630676) (lf 16040943819) (lf 16040943819))) (node (node (lf 927828394321764486) (lf 3383707) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 3825639445) (lf 954849988058529820) (lf 3825639445) (lf 3825639445)) (node (lf 778263) (lf 9371954909019137376334) (lf 778263) (lf 778263)) (node (lf 132507124990184) (lf 104464611000356) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 954862087250813060) (lf 954870333990141982) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1126004372394033306) (lf 819749700785061918) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 2056395) (lf 14161412144) (lf 2056395) (lf 2056395)) (node (lf 2056315) (lf 130854635290686) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1409359877) (lf 3195179) (lf 1409359877) (lf 1409359877)) (node (lf 123708011454617) (lf 83572547584016) (lf 123708011454617) (lf 123708011454617)) (node (lf 44535120437257) (lf 1117015864433901664) (lf 44535120437257) (lf 44535120437257)) (node (lf 15369543845) (lf 9002749775282748817420) (lf 15369543845) (lf 15369543845))) (node (node (lf 9597722763) (lf 3440987) (lf 9597722763) (lf 9597722763)) (node (lf 130303739125925) (lf 9150296712871999160344) (lf 130303739125925) (lf 130303739125925)) (node (lf 999912930287337614) (lf 8265006135112823734324) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 132507057823949) (lf 9002893894868871446548) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10035389090457605750792) (lf 1008913528579162128) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1098977826827436180) (lf 17046683676) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1630359) (lf 1004384090159480844) (lf 1630359) (lf 1630359)) (node (lf 8121131093) (lf 792726998274670634) (lf 8121131093) (lf 8121131093))) (node (node (lf 12282159251) (lf 12080021539) (lf 12282159251) (lf 12282159251)) (node (lf 140200686117047) (lf 136350046027806) (lf 140200686117047) (lf 140200686117047)) (node (lf 15101305037) (lf 680016) (lf 15101305037) (lf 15101305037)) (node (lf 14093884496544902398014) (lf 8781713156148537688168) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 13221666949) (lf 3277117) (lf 13221666949) (lf 13221666949)) (node (lf 1315079680977813508) (lf 819749699845537808) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 5302231115) (lf 109963377180726) (lf 5302231115) (lf 5302231115)) (node (lf 1908841) (lf 129751768203276) (lf 1908841) (lf 1908841))) (node (node (lf 9887797112474236461066) (lf 3342697) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 1369155863667154960) (lf 116558433779736) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 44535388905489) (lf 7600923349557583544374) (lf 44535388905489) (lf 44535388905489)) (node (lf 140203907735787) (lf 97867272749106) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 792721505079361672) (lf 918841536568459288) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 135802505322675) (lf 900825483422728220) (lf 135802505322675) (lf 135802505322675)) (node (lf 16711885013) (lf 1004396185324437524) (lf 16711885013) (lf 16711885013)) (node (lf 1117027413064843444) (lf 1062946276331094064) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 119307817394313) (lf 14227767363) (lf 119307817394313) (lf 119307817394313)) (node (lf 106115624206496) (lf 7822284265248361283614) (lf 106115624206496) (lf 106115624206496)) (node (lf 1585320401457348688) (lf 76974940848136) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3318163))) (node (node (node (lf 13355835527) (lf 3293511) (lf 13355835527) (lf 13355835527)) (node (lf 12282290311) (lf 9150395787665754980368) (lf 12282290311) (lf 12282290311)) (node (lf 59928551661581) (lf 131954818023496) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638241481) (lf 104463134605326) (lf 15638241481) (lf 15638241481))) (node (node (lf 17043571204103) (lf 3252619) (lf 17043571204103) (lf 17043571204103)) (node (lf 12282405043) (lf 7600923333064909127704) (lf 12282405043) (lf 12282405043)) (node (lf 64327135043605) (lf 8265069192104676802624) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946225) (lf 1310800) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 46732801187861) (lf 116559171977244) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524279119897) (lf 1008918473160097820) (lf 66524279119897) (lf 66524279119897)) (node (lf 679963) (lf 1044957720237375526) (lf 679963) (lf 679963)) (node (lf 9372063017957968363702) (lf 1062953972912341048) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1269907) (lf 954870335600754742) (lf 1269907) (lf 1269907)) (node (lf 97926681079912863791333380) (lf 12886310976) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990885) (lf 93467615510536) (lf 1990885) (lf 1990885)) (lf 3358995)))) (node (node (node (node (lf 1138823) (lf 3522847) (lf 1138823) (lf 1138823)) (node (lf 8191210140627843104918) (lf 1008918479804039244) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13893181639) (lf 1080963977670688822) (lf 13893181639) (lf 13893181639)) (node (lf 7852564549) (lf 639588118269378572) (lf 7852564549) (lf 7852564549))) (node (node (lf 10268778629) (lf 3375445) (lf 10268778629) (lf 10268778629)) (node (lf 163830118498314) (lf 927825091356753944) (lf 163830118498314) (lf 163830118498314)) (node (lf 61028331806735) (lf 136355548954736) (lf 61028331806735) (lf 61028331806735)) (node (lf 9224444023324234301610) (lf 90169885884436) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 26939175854093) (lf 3506559) (lf 26939175854093) (lf 26939175854093)) (node (lf 64325255864341) (lf 1144001175226662940) (lf 64325255864341) (lf 64325255864341)) (node (lf 103367511432038938879508502) (lf 1004379691844468744) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 132507124957360) (lf 1062939679261327396) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 1677910023) (lf 1409187) (lf 1677910023) (lf 1677910023)) (node (lf 434205) (lf 1008900885134966814) (lf 434205) (lf 434205)) (node (lf 1810525) (lf 14965932088) (lf 1810525) (lf 1810525)) (node (lf 17114816755) (lf 129755526299716) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 4630618117) (lf 3244337) (lf 4630618117) (lf 4630618117)) (node (lf 1008911880453079192) (lf 819734300642738192) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 99135164195684672269221896) (lf 1144050656337707128) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047274535) (lf 792710505600253964) (lf 7047274535) (lf 7047274535))) (node (node (lf 10403045515) (lf 3440993) (lf 10403045515) (lf 10403045515)) (node (lf 130304007577741) (lf 819749700382408728) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535523156041) (lf 7527172400960118521908) (lf 44535523156041) (lf 44535523156041)) (node (lf 1080994218402152652) (lf 9932767252) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 97316511015053) (lf 107212584484888) (lf 97316511015053) (lf 97316511015053)) (node (lf 31339772796967) (lf 918833285130780700) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510288981) (lf 1044957718492545036) (lf 6510288981) (lf 6510288981)) (node (lf 7852433461) (lf 134151828045866) (lf 7852433461) (lf 7852433461))) (node (node (lf 6715326495144419672198) (lf 12214255651) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 17114325151) (lf 7822230222052832739358) (lf 17114325151) (lf 17114325151)) (node (lf 794719) (lf 1071984269629177960) (lf 794719) (lf 794719)) (node (lf 1148555360443678942) (lf 130857722298476) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1006706695) (lf 3375425) (lf 1006706695) (lf 1006706695)) (node (lf 10773348927598900822020) (lf 1144008873016803344) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 99740291179273090748661770) (lf 131953610063926) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66528037642313) (lf 792721504877281294) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 112711552835723) (lf 3162479) (lf 112711552835723) (lf 112711552835723)) (node (lf 106114751766673) (lf 6715425574329711493144) (lf 106114751766673) (lf 106114751766673)) (node (lf 62128917192777) (lf 7822320307239519846454) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203907735759) (lf 1310776) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10134659219) (lf 1144021517937393688) (lf 10134659219) (lf 10134659219)) (node (lf 1107989974220161174) (lf 1008911876090232860) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101272217) (lf 1044957719029415956) (lf 15101272217) (lf 15101272217)) (node (lf 8523800691) (lf 8707908134668730171440) (lf 8523800691) (lf 8523800691))) (node (node (lf 972861642219094152) (lf 16644595832) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 565315) (lf 7822320294045380313118) (lf 565315) (lf 565315)) (node (lf 1013431976714764448) (lf 720657313366704136) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3547567))) (node (node (node (lf 13745036271623) (lf 3424585) (lf 13745036271623) (lf 13745036271623)) (node (lf 11879637157) (lf 9371810759746200797200) (lf 11879637157) (lf 11879637157)) (node (lf 100344827939109294114947084) (lf 116561923440716) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16712016073) (lf 1062927584633421838) (lf 16712016073) (lf 16712016073))) (node (node (lf 9961593089371192508422) (lf 3449251) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16308936883) (lf 9371810764144247308312) (lf 16308936883) (lf 16308936883)) (node (lf 134704738771141) (lf 9371900858127027437632) (lf 134704738771141) (lf 134704738771141)) (node (lf 62129722695761) (lf 1099009161700474990) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 99516071190675) (lf 136350381572124) (lf 99516071190675) (lf 99516071190675)) (node (lf 11511308769138242387992) (lf 1008919572671741980) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 104576584825608356753915930) (lf 122606955659306) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 13872496543863466164312) (lf 134148203872312) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10478164980977407000588) (lf 918841539252813888) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 125907840344261) (lf 14228488276) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990887) (lf 8560081958509419560968) (lf 1990887) (lf 1990887)) (lf 3326229)))) (node (node (node (node (lf 1204363) (lf 3260709) (lf 1204363) (lf 1204363)) (node (lf 88521357598865) (lf 1008922877850550356) (lf 88521357598865) (lf 88521357598865)) (node (lf 13893165191) (lf 1144024268058640456) (lf 13893165191) (lf 13893165191)) (node (lf 16443580645) (lf 792721504743063564) (lf 16443580645) (lf 16443580645))) (node (node (lf 110511187435657) (lf 3490133) (lf 110511187435657) (lf 110511187435657)) (node (lf 11611234443) (lf 1143997876691763224) (lf 11611234443) (lf 11611234443)) (node (lf 61028197523471) (lf 7822239241346715402292) (lf 61028197523471) (lf 61028197523471)) (node (lf 7315742797) (lf 9002812830075578630164) (lf 7315742797) (lf 7315742797))) (node (node (lf 44533509398543) (lf 107215269134371) (lf 44533509398543) (lf 44533509398543)) (node (lf 64324987297813) (lf 12885426204) (lf 64324987297813) (lf 64324987297813)) (node (lf 2023641) (lf 1004396184519131144) (lf 2023641) (lf 2023641)) (node (lf 16577896691) (lf 130852890460196) (lf 16577896691) (lf 16577896691))) (node (node (lf 2080563207) (lf 107214598930486) (lf 2080563207) (lf 2080563207)) (node (lf 69823350956087) (lf 98966650126366) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510321693) (lf 1826872) (lf 6510321693) (lf 6510321693)) (node (lf 2056427) (lf 1071984262045827152) (lf 2056427) (lf 2056427)))) (node (node (node (lf 9463472261) (lf 3227955) (lf 9463472261) (lf 9463472261)) (node (lf 319523) (lf 1080943082922541072) (lf 319523) (lf 319523)) (node (lf 128106595131529) (lf 112162266251316) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577798375) (lf 855760900383555596) (lf 16577798375) (lf 16577798375))) (node (node (lf 7453250302387237781643) (lf 3539297) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1062946280693907596) (lf 954857689203769368) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 53331750412361) (lf 9150503893848021368884) (lf 53331750412361) (lf 53331750412361)) (node (lf 1080994217999302828) (lf 90170691354660) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 88520417976457) (lf 94568201084952) (lf 88520417976457) (lf 88520417976457)) (node (lf 65424767508519) (lf 1116991671687872540) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510288969) (lf 1004399483456716814) (lf 6510288969) (lf 6510288969)) (node (lf 136905641205973) (lf 1062946276330897456) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10330573011789929414664) (lf 12886237248) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362592313) (lf 7084369466302363254814) (lf 4362592313) (lf 4362592313)) (node (lf 1843423) (lf 1099008065611399276) (lf 1843423) (lf 1843423)) (lf 9408965512754617893054))) (node (node (node (lf 2617368583) (lf 3522881) (lf 2617368583) (lf 2617368583)) (node (lf 12148056197) (lf 109960827043856) (lf 12148056197) (lf 12148056197)) (node (lf 13893197963) (lf 112163071557696) (lf 13893197963) (lf 13893197963)) (node (lf 132506789404873) (lf 738668409583337486) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 774698310208405636) (lf 3441009) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16174817457) (lf 9150395792063801491480) (lf 16174817457) (lf 16174817457)) (node (lf 696403) (lf 7822320312737077985344) (lf 696403) (lf 696403)) (node (lf 1144046262788374758) (lf 1062957274937262148) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 15944596496403) (lf 548892) (lf 15944596496403) (lf 15944596496403)) (node (lf 35737953558581) (lf 918844280247222300) (lf 35737953558581) (lf 35737953558581)) (node (lf 9150593986187708924056) (lf 130856850292846) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 17114800375) (lf 129754184122416) (lf 17114800375) (lf 17114800375))) (node (node (lf 2080612379) (lf 878307492533633076) (lf 2080612379) (lf 2080612379)) (node (lf 1630403) (lf 8855392005370522796062) (lf 1630403) (lf 1630403)) (node (lf 843877) (lf 792721504474628104) (lf 843877) (lf 843877)) (lf 3178765))) (node (node (node (lf 40133852274697) (lf 3342667) (lf 40133852274697) (lf 40133852274697)) (node (lf 15637815463) (lf 7600977371862391160848) (lf 15637815463) (lf 15637815463)) (node (lf 130305886871693) (lf 139651667968076) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315742795) (lf 129751902421006) (lf 7315742795) (lf 7315742795))) (node (node (lf 113809185431687) (lf 3219847) (lf 113809185431687) (lf 113809185431687)) (node (lf 8929043885775664726162) (lf 9371954879332323426328) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9003002018649834406036) (lf 7600977402648716738632) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13577312605488510992464) (lf 792723699739787300) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 117108257235077) (lf 10940039198) (lf 117108257235077) (lf 117108257235077)) (node (lf 12819194011) (lf 1117009263874179100) (lf 12819194011) (lf 12819194011)) (node (lf 2056413) (lf 14966669354) (lf 2056413) (lf 2056413)) (node (lf 13872496542763149099064) (lf 15838576696) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10551960982613777399830) (lf 1116999922857476160) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 125907571875973) (lf 17047060606) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925315) (lf 8707718961494147710984) (lf 1925315) (lf 1925315)) (lf 3473689))))))
set_option maxRecDepth 524288 in
private def p32617 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ebc85b85cc9a0334041c551018b8a0edc7e944ff830213fa87fc54521fb195c3be50fb85de0cb22e4c53f09ae172287cc4e90b29357e3718d5ea1ef1d8c3c350f58f2242aa879c513037d43c603f81bea1db171487643878f220e1c7e350ef8a7e13642e550ed87523f4a853c59f214d418e2729062a1d7429c0ca88bf03fe205e4308816a1d316bc2eb50e786363c12423c8f7108d43962cf8543214e0704871c8b70ffb23dc3fe50e18d4a3ee286fc7372135431e3b0875d0c0d425e4879096870f0e1c8554d158192151c03f84131a2a070c28b87f9121e228a843d0871219164e2e183b1042e164c3dc480da18e203286ec7990f2e181a86dc4e90f2e1c9286cc5c30f360edc3df50d789ca16c427f50d589ca13fa27dc3f509f5434e27284fa917722f445d46cf8cce1b3a868c73b0e82181a867c78b0c3e1d32866c2ef0709432e1778388a19315740ea50c58b764312863c90f1165425e2dd9096a18b1734459890f212f20344869096a187157484750c183d603e410a509b8a7a137c84d50bf917622f442e50bd8ab219c43c5509da13a226285dc1a9005142e63c88fc9215642de45990b5921e2432859c11503ed42c63b181b3215f0bbc1ab50ad8b761d6c1cf87aea15716ec3ad83a30f5d42a61d981b31fa5429e2a185cca14b105c2244903920a240a851c89910eb241443a489b91ee226a850c4df0a6e13d484fd0011f9142764828910a13713d40e09099913224143fd509783fe14543d750958f361d7c849c5c307561ee2848c899120a203a367c75f0b86197430387990d9e1eda847c1ab03a9205645e8814900f2414403508d8ef6422e45d88bd11f542264069087921e215a842c1ab0ed60d5a841c1a71fa51afe2df86bea1031d0c83fc54f0f0d41f60f5821684a700f4129507b8b620fd427e507986e215240e15077816633fa83ac64d0c9614ca839c6910dbd41c63cd876b0f7141be47d8801917a2002836c83b103141ae31584f90e9d095e11e82e9000a095a82ec2c91193232440d4a838c862a0a074c6490dbd0396072800f01d120be2ae875f0f11209634282c08bcb1a0c14d45df80be08f4412826b0bbe1794128905d0535209611e8825104e23f447f8819105e09442f0829aa0d3041c0358532a02f147428f9016909f236442750678c7a1b7a14dc0ad053541963f988d9103d418e2d684fea0c3156433b8788a0bf02e4152505d905a206282dc00d020d21a64588868890f20a440c447f88fe121c2ca44838906165282cc63f0c0d415e05480d0852f02b414b50558d060a62829c23d0c320c6c1284297847a0a5a828c6e90d6d40162a685328f1b013c80247858f0a147c3c6504f83e207bc0144a8380da09d23f0c8ff0fc11f1e41887c7150541362fe86de8f831f04005504b822e0b22824c1ef07111f0e3e1800aa08f18a435c42138426041a822c8ef11a9103e1ee8485081d410e1eb861709de0fca820c7f1107723f441d480383861f5e3eb8802a07f163c247503d87ba103a81dc0730a65232647f8834905323f441247c78f8e20a23e9c5e90fa6232281cc3df00de12ac3238420a06f1adc81ac6870d121652819c6850dbd40c60da835aa05f209c816c8ff105d40ae34582a49083054c17447cb8f96210241ec3dd00a218bc20547f587ba0144317840c8f9f1f3c3fa482d91fa20b2249c82711fe20f2246c4930afa1232814c55b08911f9645887e4a04f23bc4334d0991aa2076477881c9a0b185401c8256918b1f1c46285e89a0302e467fc69105491afe2d6854b0bad1aee35d85ed0d7d2a0e120805f04d529fe3f48a7d921e2032087c63d0cf104360868017021d29ee53d8d0914fe133425b8a8294f733fc53f8a7d097629ea67fccff1a0212f46824cff89aa132467f50259ef22a161df8f8894df29bc39b8a849a13136c26784c31a11406e80d84311f352b7e26686571f392a065378adf00fe32e253fca7f1502130453c502380b618dc135502185260a2c3118678a03f19e4142861d058102f605e8594a03b1c8430f8746a03737ec3ba8e0ea033192434286e6a02f16fc3db858f0959405647c887991c621e2809c5bf09ca152c29945d98b7e15542ec4fe78b7e3f9a808c0e10b5e08e27f2c5c11fc9403e05982a901bd403634886e08d271a4c152500b871a40263cf879d0c0d401e7eb821d03d600a2225c419083609d2222c44b0a3a1112802c3dd09f218ac207468f8d1e1a342ca50038ab6075a800c8b51fff241444c4ffd83d602fa7fdc5a509e63fe60fb8ff7913623dc4044ff58b3e07dc2e58ff3900e241445a4ff1889e11ca7f7c45f0969224e122824705211f563ea88929fdb154c2df8fe30afa17527f5c18103ad143e28a850f0f5d3fa62e084171fcf11642574fe5882e12ca7f1c4170b7e12ba7f0c79b0f753f7e2df85af0ba91b961d58bb08dc71b942fa86e29fbb16f42a4819506e2080c0e1880d121e1fe27edc55d03b13f663d78387902a22f448b41db8d2a16520e8c1db0a4207421c2c3870b260e127ebc1ad03d208727eac61f0cf13f4e0f682169fa314b428f80a3088d3f3e1eb84d709a20fba7e6c54906d21dea7e5c39d1f8d3f262db85370b3217327e3c1a103fd3f162db84dd0a8617427e1c5430b9102d605880b50b290a6612082989f83056417f4fbf847a094a7dec04701c1) (ReplayFast.packedGroup 6 0x243e20b8440920b1c9c3d348ff8082011427e48fd836a01a429948f78802434a47ac72702ba1402477c5ad0ba923b634c87a691d706bc01448e98b7246620bcc55102f1238e2ae918491b316dc87248d78b8a401a469c4df1ff5233e2db8ff4918f166485048c38b6e43ba129c61b04a523062db9104853708fc14d48418486210245ec23d1a091b962a88fea8ba30ea437242018b7a0802176c5b70ba10bae12182ea85d3090c176429d84860ba2135c23f04d50906120829c87df0f5c1f743f187ae0fc21f9c3d707e5094611e8250894716e425144f589be13d2278c4df09e1173e2db85ce8f5f16ec3d742058b7a08120fec5bd03f9080e2de82028f6316ec3d847ad8b761eb2253c5b9094d12862dc84a0894b16e42524255847a0952127c23d049d21c645e88708f8b23bc3e248a591fe22923e1c8ff0f85219647f8864903723fc40d48b191fe234a443c8e3110d1fae47187ea8e3b23dc38e451791ee145a455c8f711e922a648288a890fb241443e4883920a220a43fc90f115521b6487887e82ab243c0aa485590aa21b23e8c8550fa122be42a88ce90d721544354415916210523eec8b10fb9213646c884c8fe723643f945e991fa17a222bc8fd08ad1f0647e87c0915b23f446b47e791fa1f9a38ec8ed0e3922ae474871c915323ac38e45e9918217a2453c8c70bd1229646185e88aef22bc2bb487f915615da43ec8ad0aed145e453851690e322a428b486f914a145a22bc87d08ad21b643f8456882b21bc20a47ef90da10523e8c871082905563f7815480171f4400547c98f92002a3e2c7c5001546ce31b826d847e09b22e4c5b70b9146c60d081ff8b7a07fa8d7c5430b9716dc2e544fb8a9a16c427d51ad834e085a3d9c5bb0f653f363aa8fcc9f9716f47e5516d8aba45b283ec5c520f946ae11885daa107171484150438076410a541c2471505179612085e4a0bf092482f5077849241da225c247089546a6324900c8d2709243494fe18b863f827f7c5c11fdd099e1228266880f0f74203440d87ba1032392c4e90e49056e275815a84eb091c13a45d78b7e175a281c4e50a0513f627284fc8a031394280446187c21182204c3dd0811102e1ee840a895f170425745dd8b7e1772210c3df08410a9612482a48963170425844ad8b8212b2259c5c1096512d62e084b48f7f170c3df47b78b861eda3ddc5c30f750bfe12582fe9f83092c7e051a783563f6a10dc5c5043508562e282149fa717147e942178b8a085a10cc5c504311ee62e187b88f7b170c3de51a58aa641128a0c3b32281436e3b290daa347154c7ef4fd78b8a3f5a8d0c0c1026108762e2821ca33f0e6c8ba519d883214ca8cdc4d10d4a3e9a8ccc1fd0ae6128a7e1c5430b6e070c8718fc2a32f11642474803900622fa8cad11b0ef5464e0cc8348a323170420b8532a31f1c9c3c4417983aa07640bc9122a183171486050e9876606cc1ab50458b7e43a2433d04510cd46360ef8386911322f4444518b913e242a8c4c7270f0921d62098ff1086e21d444151878356075a8c2c75f0f0e1e2c39d86cea147428c21a50a78b6e429a895c5490b5644aa8c1c1a7220117362db85cca30311648bfc5af091145f63158746a2f7088c854517985de0ca28bbc181226145d62de819503fd45ce25f9164a2e3135c3815087a10e0f128b7c15d21a921de0ae81d490c323dc43b480b90c2202a486c90f0b7624343d7483f91de20fa862d0c50a12141c7ec516d8ec61e2a8b5c7550ef921ce445887289e7137c279516982ce1694399909a8bab16fc2ea50898b7a42228b3c8db0e0545962098438a27716a489d51638e0a23d447b88dea2c344a4618515f8aba1e1a8aec75f0f0d1f3600588b10f9942161da9084a2b7167c0ef90eb8b7a43aa8acc1f119ff092467f515794ae03246114c11949e0324608515585de0caa7e3c5bd07463f1a894c5c3225140ae26f815d09e9227e45e889e8fdb21843f6488b921e222a0e2c249205506f60e285090379454e28485070691454626f853b02de1ccc2d284f489f7139427d514f819212f4096507b89ca41ea470c8e311c1453629085310f0d42161779084a297170c3af87b89a031dac68090d8a293215c1e251098a7a44228a3c1a70b8a087c10a81d903aa03e40bb912289ff139427f4d018f360ed40f68d0122813f662dd8fd8a0e315248385145a24a1dea895c4df02d244aa8a1c18302f600a28a0c5c5036607b410e513f8cae10e289ec52f0a5a0d5a89dc0c903ed44e622c8594a26f1dec18e81c0a20716dc2ce8791220544d62d18898a0e30704837877a86ab0e9c2df907086a70d4c298835491331e443a984df0a761cbc44c51338b4a05a40ca909a9fb33f640ff5131835615440ea512f8afe16041c4512d89be44ae39784f4a15317148545129876a41c2844c1ff21120f12893c3b5215d176e2df85da913313d444c889f120a22f4479891112161ddc3d686eb0f4d44967ff88f2a247024c0448028a2430b8c1e9511f89be0f942784845921e211288ec8f30ef5446e85a88f09147243c4518516a2331d943b48606a22f15d485551158b7e154c2ea485f90c2217a889c9151123238c448511182d2443e397909aa21b1a940648476a21701fc0e1510982d207021c3c5bd07460e1a713c0c91c4d441e1d583cea20b15042cf85cca207)) (q (ReplayFast.packedGroup 6 0x401a85ccbf7163207e411a8abf15662fbc85c9343874e4d0616e83caa67f1d8c98682ef0f120d4c99ec27b065542e65f79095217246345f650b9832a05a42d284df0b7a07e46188c1b22b6429c46c833b116622d445b88a31ffe1ff427a84f3037e1c9c214927f21714cee91e84a6a6730d8484d53378afa175299ac26905254cce1b081c0a6631c9c4558fcca65f445c459532d808a40f2995c3e10b294ca63168746a64f0b7c1e5532587360f2a991c8bb1f9146de8db908b1f914c860c88356a63f0f8c245531d917e1fb4097531b8b32172a98cc6d7095920364068fc8a62b19b43c250cf8ed64c54867915ca62f1cbc90750b99722303c85c8c1ea62b1d8c8ae83af0f161ee43de87410c7a4372989c531043941be03f865720dd4c463dc87bd22ba1e2c3cc87970c7a187c303530fa1ba1eda986c5210a3e0e9c857530b8ea61dea984c6650cde181a983c7d100154c163428606a6070f2c1a9827706554c06453886907dd4bfe17792fd8f360e2297dc7910ea61e9c3bb86eb0f594a06078928109494be633b878aa42b48540e152f78ae611da97ac0f102554bce07881fca4ff01d40dd927f21c94bc645b87fd116621140cc81c10386057403a832d05260b9c1348346a5df1aec7bf4c25833206545278225171d2afe9778abf0a863092977c53d0a6e2b02976c86b10453a767a584ef1d394bae36d86d90c0d4ba6313840aa5cf0f940b788d2a5cb07ac0818214a4fb077c7e3421b8d8e1e4485a927d0f6203ac1cd821aa5c7077c0ff5015886a40543bb52e1884214ca96fc3e51f2d4b760789200a5b716847f891e309e14b662789125a24a1dda438c87111f54a1e94381fca5af453c3778476a5ab187c7ea92d38bee1d22968c62b080d4b3e33a8448a59b1a947274ff39fe61732965c3630ef54b263208fd4a58f06ac0ec52c5882e12b20bcd0c102f14b0e2d890d709fa1c9c1f191b4a58315c423b52bf915621848da525b8d4a496c23852bd9176173a95dc44f10d94ae60258408a56f164424752b588264662959c55d256319cc3c552af8b3214dc26583e523c14ab607f8028a55719cc3c251e5a3ca13d2954c40d0c4e123a953c06d04e9492e209924aa54b1d7c3c552a3826a12ba950c80d0b954a7e04e81d0a53b1d7c3db529b813a076294cc2fb0e494a5e28e852f03ad4a563ad91da90ab215400552938cda181a948c55d03ad4a3e317903ca51b0ca480e8330a517224445c5289834e0762943c51309454a1625c9198a5071b1c25384a50a264a062b981fca4ff0f8c279527da16a222c93dc7910d8e1eb428884a6a4f3019c1465277a4661fea93ac80703ed48ce0649232825301d4094527383320da4884527187c611ca937c63d0dc149b68a284f4a4d71b043d652698096102a8c5d18b0f4d499e2dd81990eb621c448b87aca227128488987aca4cb23fc14a52638ffa4842930c531042d497e20980f124be484284cd09909e9497e4308438a1e7218421b443b887610e427790f2a4bb11dc92dc5710f4d49662d1816b0e6e13d292bc3e302ba13f292ac5130385494e3b583b90f7d494690a9108a49f19dc336840aa49b018c052524b81e223a2924c0e5247f1a9491f5247876e4902922c0a5248700640c252418f361ee291fc0c91c9d48f64488812a47705ac84d502b8e4e40aa91cc7910f5948de1b781c10a2a1dea91ac52d0f1548ce2d48807110607dc2b98472a46345443999144a45f1d9c1798724a45b15c43d6522b8aea1eba88bca7d216a445c7e352298a9623ba913c607244b117436884aca44707b4177914107120e143cf905e916319f4305865b0d5222c44655221a3fa3e4a90fc7910ea61eb290ec4270eed42ae855911b1f9941be902906f22d5486e0f6821ca4330104052521787c6110290ac7d71231484e2fb8746a3a306bc8e84cff817233fa908c811111e23a2907d20520de3f32906c6a10f4d47d61d191f52155482e3a987aea2df1c9c8b752098d1e12a4230516b86d245aa903c417095d48160cc83690385480e3a99102a403104c25151ff8cb2229446551fd808a10228fdc45b0b2947e629784aea3ef15542ee48eb836a23aa8fac917102a080a8f4d1e9112d47ce2aa85d49ff316ac0b48ff9225547c60ca81df03f947be2cc872f1f9247b680084f0a3d7167c2e681df116647a653e81fca3cf13cc8f2cfff116a17328f1c887113947862798fff116a172a851c5a107ca428c27947d589421bfc3ea88e4a3ab47543df51df835a00a28eec75323b71e443d751d983da08528ebc6a50e01475636084a6a1cb156433b90e5088d474e3278788a3a30bc40ad51cf8c56102a8e6c3e51d551d3e22c84ac8e971d3c2f7874aa23b14f439785a309ea426c7ff8515223923263aa853d09be1cbc2d18fcd11e223cc4518fff085213c2167cfbf11920b3a8e5c44f094547262b984a2a38f172c80084f4a38b06b40ad51c38c9209d28e0c68f0dc13fee2d4816922120f947fd51bf8f9a229a8dec42b114546ee2a481692256426684c81bea06309bc81851b5a36a1dda8dcc6a50dfd1fc63e087f0a36f1cbc7e651b58a2210d28ccc44f094144163278294a1df0bbc1a950e58a5a1e22850c04f0815401e3e280cc9ff742642794ff58cee11127f5c621080d1f163e287e29a0b1d8c3c44161805e058404087c30fb5) (ReplayFast.packedGroup 6 0x55658c807717de05543628ab28fa31cbc3bd46c5957e1f443624ab98ab219c422047d1957e2aec55c87d1158e0e5c6034ac7874e218c562c23515870b8c1e54abb957e2aec5fc4abd83321cdc99c4abb82d216947e488b51ffe13d455ac72725551b160b485a5185a2aec7e48397116a30247ff84f50e4e2ad43628c16956b05a42d28fc9116a3ffc27a872709e622dc3fe88b30b76137c0cc875b11b2228c55a81be82ab01dc5f7815515862b1c19ac3ab264d055655f8b1900ee2fbc19a8155157645843e8cfc918162af20aacabf158a05547e48c0b116a3ffc3e89259212a218c606433596322afc03b833517dd2e5e0cc8369221d24f6321827490ff21fc86f8c0c8f2b077c0b485a509ea225c53e919f07950cd60b48b9715761e547e488b70ffa24f4605833507624c9a605c1f918163046171823495772aec6194b9798222e5c11a8ac5182b0ea49934b97844a30945cb4c1183f208d456282e302aa302e992915a958b425461a4abd90d622d255dc9ad18592ae65fe8793135a305219ac33517352ad6214927f183926b67e49001225522660b4911c80ef01dc5fb480985f60bbc3a6407780ee2aca3e9c76b075e1ee43cb8555219d01de5f78b1900ee2024114823102d226b42dd87d3226a2e6c2aa8ab48fa716ec0b485a51132202411887d3149a1c9c52a839718160e9c177930294ab155487b4a4d832a077c29e81690b4a426427a8897114229f440590b303f91f4e52a83970aaa1d8c3c58a4d074e0bbc3e98352935b2fbc4d68ab786aa2e7252bcc0f14a926b65f789ad145b2e4c1aa8a56935b26b45f74809845208c44048ab71542077c5168387158e2aec8d18ab9157a42545624abd89b616f40d084df0a761cbc3aa86570eee23c453e888b114607f4925841101d63f9c55e4abb945a1ba435d92491575303e84a8a56901305a41148231101229465288b93066b0cd45c74b93832a077c7fc912b237604548f44a518ee224fc88e4809845208c4528880917362b068c68c18901315544048ab59fbe291437486bb01ca48fc5c948098aaa14f40b485a503be06545608c0f03ee20144048a7d0ffa226c7e381c1037e13d403f87271569303e0ef83871fbe3042560c387149d294611889ad8dd226b452a8c370f360eac3dc851f1fbe1aec072923f184126b63748555212a3f7c35d915701ca4b3461149ab8092037a4d0c0b9005124fe527836914a924f661b9273183524ee1d383ca90ff30341b08c1a8fa709fc1e54653a68608d20c9c61d0f09055684a8c3080ef2afc58c81550326194c5fb400b8fa601dc005465397de194c43f8ac1172e30bc0b4886b0e5e23cc3fd923710c6301a43fcbef1f9222cc45a88b7216a22ac48185a510d624f45508ac50e5e4bec6808ac690d73ffc89592591736302c431c3ad2445194e3298ac10f2b3054617879382d20cd2329cfc9116e22ac45a89031ffe220c45990b50b4a137c435893b127e2a845628ab7044a1cbc8f792fb0eaa28b427a8ac70eee13740b683b10f36195c329865103da0e24173887f0ae21e4c3ca85e910c6268243fc7a710fe1a9434d930090d73f2445c88e1116e1ff445a8fff110622cc2db85a509be05a489584f509e62e6c4d589ad18321cac39a8225033229540df84dd00f601fc03b886b119e032409087a50f420fbc380870510da218c34086330bd121ae2b981e103c6002c43589a1a21a0fba0c9cbf703262aca4cec6a508ed064e0aa8abf1632064c5fc8bef214e22d43e88fff24b21d8c1d681b306ae0bbc5f547d18b4a05a47ff84f50e4e49645c686c5874e4cfa0c9c155157e2c645fc8bef184a2fbc84a85a502d2429c45a8fff09ea1cac279861707ae201c45990b50b6e137c3e881f7006e1e943d0886d0156119c4d0899d149e306c60785150326065c3d687cd0d8a1b0c45349a182d2169485388b51ffe13cc01b84f50c2e0f5c39388b911c222dc3fe88b30b6e137c0cc88d9037e49fc52884dd024201fc3808c1f13420fbc36286c310a317a443147d18b4a05a485388b51ffe13d439584f30c2e0f5c45990b50aea1f444ce8a4f1836303c28a91030f5a1b1436188a510a20e92607c5a502d2429c45a8fff09ea1c9c45b87fd11b206fc03f8ab5a4fe303a3e8c1e303c215d40b485a5214e22d47ff84f307ae13d439388b70ffa22cc85a85b709be066446c81bf006649fc528807f00ee307c4d0800b0eb61eb445186c50d8e1f42528ca57156a2942612c5a502d2429c45a8fff09ea1c9c27988b70ffa22cc2db84df022608946128b8f11b206fc84a927f173a2e4455ac75b092310a44514155957e2c640fc823521722fdc0898bef0b4a05545608ac5072e1cbc8f78fc9156a0f8c45988b5116e42d448188ab25f62b1c1d5879b09222adc177904689231d543bb864f0cae2ae4050844482ab05542488bf8a2b30bbc3cd9047a5fe1dac1c291590f7d12460ca81690b4a077c2de86e922b6429c46c839b116622d44038fff09ea13cc18883e30e4e05a42d281f70182137c89587a1181621b4177844d08ce0e14897832b18421244803c68b208d05560b48155182a30bc19ac369223905560ca81690b4a077c2de915b214e236445988b5116e29f44038fff0ffa07f40fb84f509e606fc053803300ae0f5c0b485a509be44ac3d089ab183221b419a846702aa))) (q (q (ReplayFast.packedGroup 6 0x77c2cf81f6a78f075c11b53c5821a35129e0c5870b0a4f029e1c78b0f0e197486853858e864e1298dc53726354f06177838ca77f192437353bd80c60422528ca5105910a664168298a77717042e193b98dd21b8a9dbc035049d4ed62e085c5017201b408853b38aae175a9d8c55d0f154ebe039806d095d417e34582ab20bd4eb630a93a92757342435453a9806a3efa9d3c83d0816011414a4a5194a209029d2c413097e128a3dcc557045e07521a8c5310f6e1ee4324835104e94e8e39082fea74300fc0999350a73f1a1435b539d9d6e0c4e78d83131ef14e6e36a841d09591abe2d884590d5e10042444ffd82063ff29ccc43f0c42011420653858aba060486b93850a014bd625e92f49fef13d47fb913aa72f18743128782a72b14fc25f85caa72714fc176539180da4cfa9c7c5450cae4afa9c6c4c50d8e4e2c3d685070a22172c94584a0a717245448b88911176128428285caa71314fc26b8ac6a70f19b43c453858ec606ac3c481d727070114310843f0815039e156804901cd4e0609f848aa6ff0b641529260a6fb238445c537b884619e29bcc24904960e1282dd05b01c14dde53180c918f54dd61de82d7045601da9b9c00f003e061a9b8c00d0032061a9b7c209016e041a50ec2d1079528365128a0d098228728e3c537238d4db63f688bea6d7088410b5369819204c2950c117024a4a840fe4c0998121df29b3c08d00514d9600f818ca6c7011c0c652a78c924a9a9b0c5410b994d7e252935d8ac2172a9adc67521494d5629781ad03624d5425753598b36172a9abc10526ab040c014535380964d4605780e0a69f02cc070534d8a86136403f82ed21c648129a5c247048a0a3a9a4c04d00a213f29a3c5f90bfe1b829a2c5ed0dc14cfe13a87690c921efa5c8c1a10eaa15041d18b9122df4cbc2e647f1805e45d4101856f03be079c0f280570a2e05d41ec87f0a0f722ac3fe916e94af153427d907b0e4e057452b533b984a22d299cc813112220442de80f10826145c999c56b094549d693a880ea60f15240e0506f8a9241ba8b7c54922de3f32981c571094145be8b781c0a60342d43d64a578eaa295a976c7210c4a1d22967c54b0b5a49b6869926d21a94b360f68234a4ff4354869815924db013c0c252618afe16041c5511b8f221dec88d87aca4b341d413a524b8192133c0954fd79fae492c10e88d70b22107c257524b8a5e06c4257924988be00a291fc59104393f0e2a6907a948b011c02584fc811702540458028933b02bc085445189aa267220ac56b089e114445188a700ba1052428c47708f2114442883f08d3f150c2e644e38f4a11da03cc4cb0b3a150c2db8fc3038200bc21580790862228c2b584e308e611c434f88a70f9e2912849c79b212548c632d8823915e208a911c22507520f3a8f4c6750e2d08660f68218a3cb14842978446901b20348d851e39f9a422c85351df8c56111a8e2c4270c6a4c1a89bc5cd116e22ac3fe9136a33f1d6c88151958e6e231a8c2c59923c9458697683eea2af07a48e2514587520862846d08d0b99233632d80810fba233246cc19911b1443e059910d807e0382873c44f0949437e06483e51c35433e3939070a17314ec91850ab8aa64b3a84dc1ef05fd411e0d891de95f314ec2a28af8a0031d543a98b4c8b2740042eb851f0a42164a438c8710ef940b62a98448a00316042bf83b124c20ec43dc4ed98e5e3b62663c5af0bb532ee663865719753f1e0ef91749ed3154c2ee4f218a9201fc9024ed9a28a13c255ec16b1579081699d8204956f1d5455b4d01903a1f8a61ac157036d099e026862d04cd2bee2a08afa9867013c81e4c31a16e172a57dc53b0a922bea617c6410c7e14ca616c59909e9309644184769847168423b91e309e92e3e5c7830921cd2e3e5c78f20958f2b1c2e54c218332070260fc753156d30761f284f298370e8c629469385a21a4a60cc7910e6242aa60bc731181f1e448ca87ae98171dec604d08b0b952e662a488ab0ffa1df428a81c0972f0e243498384957b168c55e4b9387ca4b6a0e2c2b103892e462b285631fb12e3e1828f68971b0b441614ac18542181a55bc53b0e5e168c9364a57833241c2529c3e51db129468168834948b05d406287cc945b38446e881211cad25f626e85ce80ef01dc5fb487f8a3a1752435d32d08811f4e0b3933280ef01dc559479581920f947224155874e0bbc897407797de05541148231163201dc5298bef0a7a1f4c43f897b0f2a2e6c43587910ea624443d7839b264d1e565f7853d12fa0b7c3ca497d8e5e2ff24bdc555127f1d8c958487f8b7614f40b485a509be21fc2aa92ab0e4e13d444b893f171e29140cc875b2132228c03a807f08224b3c5c8493f82d2169429e84f5112e29f4526927d149d21fe0b485a510fe2e4c5cd487f82d216940ca887f149a24fc84d487f8e5e2b023e9c87f145a2ff452a872714a22e744bd897d0fa529465268a56945b21fc55b8a2d10ff29445fe855510fe4aac3938b8d173a25ec4be9184971b2934607487f82d2169443f8b8f157a2e3243fc1690b4a065484a887e94a305a45284b93972e2e3a529c2290462294c5cc8a4d0e4e077c5c98c330aaa29548ae8c17070e30d2603c76321792b1e48688b2831f40048a84189831e00440c44abf87520f2a55dc4d30192233a362c16911b1) (ReplayFast.packedGroup 6 0x1dac6b94a09942612e42658a089427284c25f8a069afb221c45c4d7b87ba0f7c04f855b088535e61f083df26312ae61ee83df157135de2a784fc9aeb157427383df0ec635ce0d585329ae306cc1ad4d6f84b20b4414a4d6d93ee0f944fc4d6b943628441f28a229ad30dc49834d5f86a609bc138904f1abb40241c44d5984b20caa6abc0fb08be12ba6aad39f0d6e1a1c3db4d518b46462c27a4d4f89aa475a388c64f0e2135262d684fc9a8313e42064d3f8cc64a4a69bc5550ebe4c425facd3717e934e60ef90c49a6f03c45254d218ac615d48754d138a921d540cc916b06d223c44228346881f012c313840e8c1317fc15245df801a003c088458786420e22294c2750521146e12582490719071605981c4847f08fc81143739aca34841b983bd0bbe34e469b851b0a52360c1e18d948a53161c2c285c30b8a1824190838d276a14a41dd46098c12344a69ccd41078634fa2efc3bd0bbe0dcc69c4d2186e6359469085bf0b8a0ef411c8d39827a352a699c13d021934be38d82e88a570eec1c44497806a34e21b9c3bd1a5e34cc1de800506e617046e284971b65146e2df852b0b8a146c9e343738b0a161c1c693bf06e5351e17783ba9a8b05c483293b69a5f34bc6d14d3d8fba208224bc49717e934ee2278791271934e668c82549a6f04e42ef4d35979e0f945e445298a5214ac1ad83591a670de46894d31853a41b412a4d2f877e367a696c6c7164934a617b87249a4f2e8c63080f114b9349633e86a8906f0e841d18c4c8b6b161c2c290ca800b16d41de800501820c0412c82d1057620dc6b493b7103620d46928d3f059204946a24d259ad24edc40d8835077a412c6c84837a76a02e441b828a8c1302e43044d23903a4eda304c5c10b8a4ed414581392779179608982348bc7121c2f245b58b6a001406082590bc60aec1bc86091b4634861e083bf1b01178e2f18d130b0e16141c545e384b200142e085c3055635942ef82db0dc6178a68fd1a9051d182600282591aca177c16981130c1116d600282591aca177c16981130b6a182618086089a3b14fc66f46099b2235a482e93b68b6b161c2c286090b6a0e2268dcbb1073a316a68ccd0101951826294852b06ae344c294852b06b24efc3048d9f07863642304c259000a0aac2f1cdb31ad2370c6e2846d0dda19f49d645df8b7e171411c45b58b8617141dd43738b0e161429485c30a5617141c4835907750ac63c890c484e709cc1ac429780b64f4a002c373000a0a5c18093cb0062093c40d883505610b3602d826c85630ac416693bb1b890ac62e085c50c110a5e0028373058a4f2c12c830105620af415d85e31af6349c2da8d490bbe35c41408db70c22094440c882d052d16d62e085c50b69178e2e085c527a2178c6bc8d231a3216d46a34d19a7a217042e185df203235ba2f1c5c10b861844128881b106a178c68f8d1b1a32177c80c8d1c9a3717042e193b90b8217141668d17822604322f1c5c10b8a178c2da861104a2206c41a8d1b1a2e0b2a68dc61104a2206c41a8d1b059a345e37e8d771a8a177c6b645e38b82170c80c42b1800a4f2c18085e3056234e49e88d370c22094440c88291a2e4efc6984d178b82171431b826b00aa017c69680b90221178e002837327960c0468b881b106a178a41bc5c10b8a018c08845e38bc60b2c9dd8dbd0df636aa419c5c10b861b8a2f1c3c10b8a0ef429485c30a560f0c6ca83bb06f236649df8358800b4f2c1b98d3d060220cc00282b10bc620da68bc23d04a6093c12890530072184430a8d169a370f0c6cb811f1a81178e08985e3059920de9e583731a7a0c0441980050562178c16583730b7e17141de83c304723572304c1130236049c9e245e38dea1bbc6d4400586024f2c1b98d3d058a096415e8005103220b441990551aee1bd416583c31ae50016180824f000a0942015c11301c1001630c86110c36178c2f08609060200ac0018005006200e46908241106220fc41b8d551b4e0c941748d92906f121420588370f1a36ec9c18d28906f346c21f8d56906708f441b8833103a20b4129824f04a2000c01880390c12178430886190c2a345c15882411a4335d46a78d7d090a13e46194d179a4a36d21b9cd9106e60aa469e45e580be4f4a1b9cd9106e6368c18093cb1a2e206441685c10b86171468982d705b20f1c0868d5f1afe17946a54d138b8617149e083ba8b6b04cc0864373a796096418085870b0a170c2df85c507360e2c1c482ef1a5e34cc1588d870c2a094440f884d109e16d462d8ba1074231343d28d81079236341b983250372354411a81bb027e34822dac5c10b8616d41d18c871b020ce46b593b5277e34fc6c484971b0916d668983010b8216d42e185bf0b8a2ec45d38bab073e0e642d587a30f4a36346c08325067235446b581f3276a4efc69f8d89092e12742e7887d116934be15582a90b86171469d8d2f17620e7c69a4d2f87460e746974d3b8b86171462d8ba1171a0e846264d35971a2e8a697cb8d18d5345e11e8253049e094401880390c22186430a93d71a4a0adc69a8d171a5e4f6469d4d259a4a35646e08da527b313e49cc53d79b6a0adc69b4299853220629eac8310c2a207412853d38c7609aa9e8c5c10b861c1c3714a518d0629429e7c6e9273d4f363568606a79709646b453bf8b82170c34893bea793)) (q (ReplayFast.packedGroup 6 0xe4ca34c395163551862669460a8cf05a45645465872a2cea8e5c4b92395518e1f2945ea8c316841f286570d29517e29d85a109e13e7e0d48f9e88c311842ca535b81464d6a8dac0f1089e46d2071c2ad01c5477e2ad80a304b24a5c6e18331251a477aa2ec76b076a1ef2a2dc627080d1a562a28694a8b3105c90254578146400a96cc53b25b1512e0ae8330a36b080c91e944a8d2b13c444e8fff10f223cc8da44618f3602f41c5869508c13fc625e8ff0a8ab40242ca545387424772a28c2ef1ab1513e36087bca89b1cbc9fa544b897a128a96ec4cf089e4b72a24c65721b5511e398872f1885418e2a59062a88b154c20b844299871cc4661525d9106240c92e544387c63522435c4170aa621ac960544190b20f12915c3710a921d4c1d0922a94ff29fc09650178dae405c2ea543f8b7a113c07884bd22c607f4285887d101d50f61f187271b511dee3aa83670ef535a642c871b86e222ac3fe884721b63f346b49079068a0d2438d815305d2124c11f543b866218946e14d47871a351c1c547f186e206542a485bd0ea60e843c887af0d46244c48b88f10ff220543bd907903821cbc3f846a394fa42d435154398eaa152442b8859108a22ac3fe83451f9a0c2c0e052d38bd64b4a785c3191e1550de2f886030e9150d613a841d0c9212d2a00c5eb280150ce2fc86030ede4bfaa18c5f10bf219e2a17cc2f0cf150b61458a830529330e3978cc29b3317e41ef85ff07c23662a15c0af2853018c083542785a20f4a947c051251d50962048407107a01143108294a4571dec4788a7d216a48ac8ba542384b20cc2a10c0af020d507e93c80910529507620f853284cf099c41e8da8a8371c8c3b751cf8a96418c8e78d489f3f106c7cf4479848a092415d447588ea158423c5419860e3d92a0bc6571f41505628f852106b13f5614a828b0c863f52a09c3790579504612c8b8ca81f502c31385950f3e1adaa06c53b2259502e31386890d6d5026a048ae106d2329aa04c36f06c62ba21f8c03d0c360fc4a03c8691042094aa02c68b0d6d500e30e8679280317d435b53ff86d241c29fec0f109454fd63c893f4a7f70a349de8294a7f30aa407153e7a7e24f9a1a7c19525e50d361a7834d0a654fde3b587bca7eb36ac8ee53f38c4a189c28153f18bde17f435b53efa7161eca91bc731246d4fb625c9358982f0d8c60b40e38166038a956c0fb25594fae17183d0a7d30a7c1c54c178ea6305a9f3c6250e8d4f961b487551156211c7e683450e4e0b9c19653e3883e12d29f0c3ab1fc149e693c8294a78f1d9c30293c6a7bf0b641e553dd84c60b0a9edc6ab0c0d4f666b7825924f349e405253d787560f329e9c3ab079548de2a085cd116e22ac3fe9236a7a3147c9204d57882e355a965c75525954f2e1f28f9288cb240c7ff85a70a761cbc278846512c547b626583e523da172a846c75321194f1e20b91911aae23aa9e2c62d0e914f063df858f096102f62e1879b017a0e2a9dfc3a705de0f2c1a982770651119623287a6a77b019c13a53b7848a0ca29dac54903861df403a864f0525328e69087ae95cb2b941b4836f19452b9656e836315c94eb6006800f020d4b062a990a4a2c7113c07881fd247a128a844d1630ef93e967d28eb309de3e422b1c563258124363b6841d202522963a983a1078a422442b857512191a8e905857522e91a76351869d114923962a483710ef92226382888911c94dae3aa875319a94c46398872f19594c0e12c828aa5ff0f7c2738532a537035406c8028a5270bd4924c1a502b5483e125824706b148267c08ea71eeb13bc7ba52058892110c4b7c6212079258e26f85a110f91dfe4b789710051021e4b28963005102160c0929e8003021400080868ef31de4283877e930f06ac94d4985930a261c01451f5814607428f7c76b0eca0bfa8f0c5530bad475e2d383e51db1471e2dd90b5114615b4905518b8bae147429084af0b22085260ec5a1183945fe2cf916ea2371d4c88d47d383321f4a8b5c549241d43f629f90fc9efb15f47be515d834247d2851c539214544d62cc91c6a24f14dc8f75111876a4bfa86dc54922d51c762a4920489c3138438e48a989c222a222bc3db08ad1fbe1ec87ee9b77170c6dd4d418c563502836c79121590d460d3936a80e301c41a84ffd88be3ff2073c0b301cd2be62a48af8a0cb15548ae4253847a094a82ec5bb2269415629b859923c140160d390049a93152c6a445938452164a133c32704cd414e17b90daa09716ac88847b983561ee2811c6c726061ec280cc4b30962107c9244d5f8b92135c45c88e10e090986177826104be357a802c22121d93e7e27290049f3b16547bec0bb24113c763b591269e1306ac70dc0a30dc9370e19883290e421d1a6bec4d308f235f498d4dc1843e069c0ec90c1224536f622793a49b77139c1ef855d0ebe14ca6dbcdb706220c6c7844db79efa0c3478e4db58e621cbc4f049a993461a944d44dab9222240c3d34da98a9616b48694da787ba0f848bf4da587ba0f7c2a980a10885368e1ee86030be2154427e90d303021d226c9c0a31b25367e7ce8f4d0dde3e7a6ccc6df0969365e4ea8d958d8e27626c9c3dd07be156c2234d8da68e4a726c4c51503fd361e16f86730525361616b83d29b070b7c1e94d8186fe16526bfc16b1d4935ce0648e1a9427) (q (ReplayFast.packedGroup 6 0x1414100923d27f9520e05c9482aa3b1424a49551b8aca173aa49c0f129261292213c0f1098e54642e7839b11661efc53e888b0d82109aa8ad1172a294d76209935ca12f0e8484b4575898e144a287c201040615d42875519898e173c28988b2a26b05ac89a48e980fe3822461c4c701e214fc461841311664d7444588e8aa2f1d843c555159166173aa89d0e3037d5446312874caa1f1e743cf8d3f20121d843c4550d9c2e0484734550b8b861e6c995848f0916189c87c50238f66144481155098e4e231aa83c07521c9541620e84aea7c711649f155039a7e0b4c14a55019176205434f856522e953fe2a1819507461d6c8b78d210aca3f62a7ec75b1fb153ee2a790d6a57b167487a84dd257a245a453c72b0e6a229a8e4c01d00460f7c08384ae8a27222c53e80f10406080428991c8a9f3065410154f78a8651c2a7ac0a323c951f669081950a821d4c351947ca9e703cc36591bea17706440eb500381460cc4801825f217553ae33494ea81c7012407151e58ab647940eb54f1822a3802a77c259065153b612c8bfea9d7197c30354e98f1e1e9aa73c367073a0f12995c4e726555396359848ea6534ca419454e389ba0bb266eca73098e3372924c6570dfd29d626c84bf14e9406e80d8fb485f30be492453b784964edaa70c08f200521262cc84f080bf212402f54df80ea075aa6ec36f0ea615042ce9136a9b719d4220528788b212c2357c4e50b8211649cd86ae80771504a3888b7115622d47ff88b30e5e00ea89cc5c1227115c626380f1111629f42ba8571250d536620184fc807700ec3bb54d785b20a92a69c2d927a54a0e0789282a5033f0c27d90cf82ba433a896c7a51f4d232e1f18b7c884f534c940403b8b3a150426f912d224e228c01d860f0c6a109c32d83ef10ca232a940c4c72501535607894d490a31a9423a83d710a1535694094d38a26129a429c8c510a553463978776a99f116496254cd80fe04ba9aec81314fa2244459935d094547a616f91e8a8ab17049cd90f88d5f1abca2a50f98c0e402487c54cb8aca172aa64c44f01e24a1a9afc81314fa2244459935ea633116498c54c7883a12ca879c4bf21e64e526afc6571abd3fce2cf8ff32791449689284f4a98b1074299418f831e3f22a61c1a502ee074aa60c16909e945a60ca836f22d152fe0fa8474a97b0e6c3df54bb88ce258aa5cc627207901360ac804d031952de1b88aca8f9f1f3c7664d41809e350242ec85d11764e4aa5ac4d705d952ce1b88a8aa963147425751718cae45c2942c413272622cc44592848fe305dc3f854af83420e7410154ada6fa1c0aa55c72720c551de0b691be90930db42a0839d28ee0c2442454a981d63fa2a53d2eb0f7d52960368028884b14ec26f877725b223c447d88a3117610942e554a383ea38aaa50c6b3293f0b6c161540d872e32b2042c085291e5032a4cc413096e10da042c085293152760ae91dea92f05740e84085810a05cca06854128e222d47ff859d18c644b40ae929ea92b189c31290d2810b0214a4a817328ff0e5c61d540da81a51fa042d40d02e602145665495a81a05cca4b8a910a8251c445b88ab0aa215040428b330e624b2c4c38b42a927225440b81fca81b50340ef819502e6524c7fc91bb2256030403a889717de29f40fe80eb2929524e0b98c630d7e524a438c54906d21d54438549b88ba12b2a4cc17318c9524e0b9949318c9525e0b98b56a92705cca0681df214e524ca4b8195116629f40fe949905a62fbaa4cc0eb0295525e06d8beea92705cc62f940d03be1504a3888b314fa06540fe80eb116a201c0b994931dae02846f581bb279203045f7949585a6051aa49c17318ba132c77754919dea500c778547f82e62b32a06c173163d49c62279270a3af475c47d52a992264a4e4558776a4b7477484e9474a3af22eca3d51778e7a48ba875c59d21d5410616b83c88fa314ec3e84ed18e5e51825bec5a724b529fe2a291d6908703241f288d29083077c46947f183de4a4a3e7c3c31dad124e954848a8693025c174c17d03a109aea2d8ef4848729fc1004173a8d60ef40fc949102e61ea41d08edb072a0eec1999453122e22eca3d89111ffe0c0412181b922ee09ac8478e8f0a6a0bbc5be8ed10b461cbc82084f084d70574a3a8b7c8487514c48b88bb28f60c041778ed104861fc454d4173872a524c0b9839504d5017e2a09471116e22ac459884514fa1d541b3805e84d709ac1b38b1c84d751ac180854128e222dc45588b3108a29f458e875500bf0e740d0884928ee3f2c1a4877d04061ca40f2805f0c6e0ba4249826a82e751fca35833322ee42141778ed1072a1504a3888b51ffe16740dc830102e650345c041739082054c42187cf02e605c401d9126a927524459450798ff241e2820c03b20815246a3f948f8aae1772820c153053a41040b8548d872a2c9aa45c29f0719522630d8254a8ff51fc1b88ed6a90f12ec5925485873a2c72a41c06d020d520652280e0a87b11c4a1e87a6a8ff0e545455017a02e1b5c2be857f095a14b43db52b5896e4ad2a3ec8b328e63f62a3dc54128e151d62d1940c880310046d450f3a1e622da424c75503420d1442488bb102a51d2a3cc0af029d51de3bd88f111f629f445d94759f9651ce2b285cca8e316742e64c0b8a82302aa37c5af276551b60b5911ca8d7) (ReplayFast.packedGroup 6 0x33d686e94a69427170c5094a6f94de32ce3978a6097f34c4467a873719651a765fc954f15661a7458c822f2aa5553e5fc954f163155562a38c20a1630ecc858554faa9e554e1ca8beeaaa31d8c8405165882616e42a384df02d2169484c81bf0e4e1fe43ff88a310f21d448e99164aa9f06e434e83bd245201daaa6d52d2a970edc0f6879b07151a76663954b291e1a74559554ba3ee2ff2785c763256507ae0f58214904f209c18e8f0aaa930b446b7828d27d3019c99f408f811e026478bc029209e4fa2699c6d12589081620984c301e20812698c21f230520fe111948e9063157497c4487842234ca12bc2571062090400180091a61095e40e883f04ad0b3601882cd090e3efa788d5491e2e184c78855498c3618547c8514584524512aa3c6c709921e446a788db29cf222c85a919927e714443d652cd8ec60d5a613c6a5184d43de2a191029abb0e9c82181ab21de1d8c177930d21ee0f343c58741259a190c6ae48098ec60e9c0d583570aba43dc8b6861f10114d663a68788a4071d747e051fb86d243fa8c5c18d03ad43ce2a09202873b06541ce875529ce0e4c6b450afa3f6181a821c763215d07060cc836903813c0e29f841321e53a7e2d688ff239d3a4606b80dd00511f1e25c9359231622ca14dc7c70535140e9f9850321aa12142a692689a13342474383111d193426187831d1da921a6310840c8f831acc24645e39a120952183c5e304a90c16183831906360c1474f43078f820c1c18e8f028f833a441848e94863f046470f423d8e3e1c8c19740c5863e08f430b825509de0f5c40c881f10421f043f9886902ea03148215353a6a64e842214c2186ca3082aa2c2271ed1550e0d08202a61f1b5c88c930eaa8308b49d9510b8a8e442aa9fc063133954f60f48214aa7708bc9d954c9911629f40ef94c89e0b06a410f80fd04293a5ea9d8e97060e3c12a9dc319060a3a823c0c3251f811d2630f87810e912db62cc859b0b3e2db2a9cc245048e0a2a604c541181154de2cf93c9100e22d42e75535872e3112a99c54123d554c61158d84a677113c25c86a52676173aa97d1c526db4db4096552d876e07b49208fe10a6233fc10e552b8ea61d54653508b8a82195c2e4908b0eed3d6ea958f5b0de23d52a95c6f50de63e82a94c057005a04540405527898e23daa92d14320c5546e007810a88c30edc0f6879b0b861182989cf9d262553362678e08a95707b43cd90d919fe0e2a9c8d33f272206c410e44ff8aa213faa49c39717d5515e1d393d105de0e141a98329065609c413791430e8a1cf41518606a7a30e9c13053c197f200ee5f68bfd00762e2a9afc54105d9129644590b5094948ae397922aa5af0574a55522d8d161a1c1c551f5895a12c420f8106a3db029c06651c58b36134c2e7518b8b72166c95d514789ca13a43a650038446069c8ec4e9381464b02285c4d92999129e1de80848933142c24c887c894b129c252851124593706080918b044e15f42c084af0a5e08525fac8b70ea606641cf871a8ac3131c91e88b32a3615825f9c4c70aea14144ccc8b326bd265e22784bd01e216a406481df03fa524c407881311061fac96b49958f361eda465c43107dd209e752831b1d251a765f986bf17ee1cbc7b48efb16322fc40b483e51d1e35047724425a28e07a46e040798ebe4aca01dc42517222ffc1d593d1163251ec45a8fff17d600ec559912b17ee22dc3fe81a106d24c1c0ae91e30e5a1ca4393871d1156436c5c88bff0756220c45988450b3e15043aa8995133241ec86b8501225e2fcc1f182e7068e18dc11f932700f2209c5fd84150d3a1344238403b963206840ef947b116629f40fe80eb17222ffc1d588b7115622d448188831336265c3f8803b17ee15440c088cb0e4e414c86a833121ae1404930862f107a47d4a2b9003045614c41518bf527821b6c30348cb830215043aa87770c9e4c9c5fd865717e23f0c0518bf3088a13444654425872e2c6201dc5bd0a761694397952717da06843aa91c52a4a2fc4a478bf923da109432b803aa38b549c5f6875503421cbc0ef85bd0a76137c4ca8999045608bc5258bf91f92449c8c288b3116e058c0b68a7d114622ac0fe877701e203b407791c4aa4f1cbc29d84ed0ee206ac1cb8beb074e0bbc986835306ae1d9ca93822f17f246140ae9329a6520cb2a93c1d904fa0f22a92c72f2a4a3da45fc55258a7646140ae91f4aa3b0e9c1e654cb8b3e1732949c59d0a821d4c8ee8ac727ea244c37b92929c4f0394713450f8742143a4f3c9e7281706ac3b1920e8a1f42d453e850ea6bf080c1008509299548f64458a7d29a91416409935f1122141425345618b9e0bb42b0951c91ef16742e745138a2622cc91e473f8e7e153c47b518b844e462a7bec5911ef930b629b8c2c85f307bc17c48498a6e212294cc7672531307623d940a8acf14e460e44158ace105289bc543226d4b0e2a292c2a0f70da483d443b8a8e10ea130c24504c13fde2d28ff6919306644644a5786d2295a99cc4c326714c5e29d9316a57f151495f4ffb8a7a3fea973c53925cd426629e909890eb12dc43a535d8a7e1364078935caa4701d433b8446aa430c8ca8fc7210e9949ae208851124d612d2a8cc1fd01e2321a91ac51d246932160788c84a9fb192483953fd834253f291ec0f1098e546417685650ac2))))) (q (q (q (ReplayFast.packedGroup 6 0x50caea8eee829717e42ff879b253a1b8455c80231b2a0074088958d0736171cb0489cb029636ec0c8898112c24b8c53e88b3272a271a0a5c79b2b1a0e6c84a85c30b8e139c11b814b2b9e11fc0ee894321d62602922c22b07a136564e596352ae642a44dd963b12c2365450283a92ba536563ad879113860ea48028943214e22cc85a87ad1b2a49144ea563b872a2582b1cc96b0a8635ec49b56358bfe17e4b1a96390ebe1b8486c5639ac6a08944e585ff0bf21b74b1d8a0513fa1314b1c563bac6e0e54b0689752c731b1c7d55637872a25e2b1ac3dd0f8208945f783dd0f820e544ad5601ac02251c4ab9633916656c685a906c93cb059caf789e4a47b0f741f085af091545160f691448a0b167c0ef84c701e2141491e95b0ac63008c00e962f82164502b16c3a9143958ae11886beac53156c1ee83df0146110ab13c72f045e3beab12c48909161ae606d86b8ac4725c45308a0b00fe4bd2b10c0f1086224aab0fc72f12a158763978a22ac371cbc51056199b2a28a2b0bc2c7078921c60cc8870ac2b03c44994e8581e23a123e0c0db0f81536e27383df0aa2284a249c3dd07be154ca6d40df87ba00541f080230b5e3f7c8d1854b0926122435980dea5f3156497c561382160872b08c1691bb9583e4e585ff0bf21ba436386dd1f5557be1ee815d02d257bc5114ac395864d1ab06c4bf098a25ac55c8974ac1712fc49556098b3a16ac4b95607844651baae0c0f12b8145968b289f4a87f0654a1f560593ee08c4496560387ba00540118a29267257ec55c86bf1266286c0708d6b0192388ab00d3950b9e25342628ab912a957fe0d38dba92db00540138023003a021c3bf892312da25ac0cc83650a7a442c03f83e50ffe526643c9498abfb24b4afdc5551fbd453e20984bf229e10dc30791feabf31b1c74555f78e4e4192afac3dd002a009c6a48da92be71d0c0c255f18ec65792af7c54f0e861402af6d129248e06daaf5c7432b8957a62a884fcabcf4d1ca2e558f8a820574ac755578a82563a3dcc22f002a009c3dc9557031957162a895c4abcb16fc2aa92feab7f0894ae851738ec617140d992fe8b0b162c2c28532a29f14fc8b947e981e21fa48a75521832a56fa9edc6b127b53ac675881f51c8918b63169520abc70844a1454d18a72195ca684dc9822e3722af0cb2116460f9459355df83ea0c7458d551b801a546a439cc7f18fa496c63b44a388260f94227949910e6128aaeec88708e5303e1b48c0ea1c706641b4930721c64d829ffc1990eb64ffaaedc397187157663638ef8abaf150c8cf55d5938e12fc4e5493d851624f414a502184ea4082ae9c2dd079157461d483ccab9f0b84ae6c6730e314c8e9918916a8830664a2051c7873e066488591c70ff130de3ad8755186d510603f854706ca51040e15149858e0e7c3e291489ad30da40cc8755073e35a41e255cb83123a9aae4c3e51e9546f60cc875521b646f438e55c78ece0bec1ab55c5830214028acc3ab22b156060c09580a563155495850238e86418a3e2d0b511161b1c264902281971f1406552f5897a4bd2ae1c88108ed22661b88898a0bb05a482e5339844e47da2b7d3390a2e15bc97955658ade145a996c1df2aca44ea85ec555222a19c485e85ad0f0a14b499650f18a8e43c28dac41323694fde1dc93f6a4c703c42618413032a498c88555c181923842adfc54724bf01fc92f55bd8b8e1a72addc247048a0a32996c441119618ac99655b98a5a1d74913535d85ba0f4a4ccc7630a65076e0ed838e8f031c843c0457581e24d742ba8998ab0f1d8432e878aa48b0b8cac3512180824912175c22b224100ce01982eaab6f027411c41b7803a009c0db92feab6b153c3c544f58a7213d2ad9c22b27d556c60fe88b30a12172a43ac3e510e956be11691f6ab5b150c3e946af8b621abaad5c22d291d08160ef8204a2cb01fc8b25269a3ea0432456c62124d11b3645686ccab533fa4642cc85175d054e0a98d2e94f311ac0918a78ab4f17f43a65439884602926b4cd69033250e293dc0a3052141ee0c090629233066483d4817902e2464409889101e249eaad2c553266e4b1203dc22f27ad002e03d800aab4708ec11c81a7243556868238532ab3f1dac1ad559d85ba02740a3559b867a0cfc28b5599a88e312242ec85d0789565e00e80230215565629d8c0f8e5e1d4c607559382d213caac8c2370109065e02b8197037d563e3979184ab1b1d7c920558b84621762ac4c2d72b0f08941e452378b56059c91b558585ae488aac1c5a529814bd606494c90fd24bd2ac0c74329f555fe01f80a52afb005c070557b8b4a05a40fb55798cee232aabbc4c3240155d62d480c91fe155ce3af9246aae3450c86a556f83da069c10f8216aadb069c10f91d8972715143978b92aad7025c0eb44ff8e8613faab4c0752521559e9b685ceaacb5324402554984b25522ab1c19103a922960ca8371114951063fe9440aac318843c1555f8bd618f49ac48cb8ab211222f3c24b048e0d4a175c60f119509b60048007066e0bac2f3826ca36b0e840ca91b4aabb1d4c3d9555b8c3a1ada97bc0c925ee233a864c1a502ee4322aacd3d122a9555e17783a721de0cacaa7c2770791529e08a81be816302c40704bb7849609241c74bb397660f945db5311858e299286ec7a50e09387e70f81151bbd) (ReplayFast.packedGroup 6 0xfa41a084e10d82272c26384550ebe49041cd8bf3131a439c945952688ab1b044e584c70ac226344c9879108a9138627089d90a0f1d7c4ca44e18682131c3c8898111ee4574459888b13924b744dd8c07138d11562cd844f2716539c3d688b30a0e172a095c8bf0fda04aa213c9c907ca271a1f4c01d004604244e58925098e17fc2f886b707d21d7c3cd83411cee11544c88a190b36109a22ac4c708aa144c2b0839b289d1156352898c87d317c42ff86b7003a008c08489cb098e11548cd8e7b01e226420cec9d7029606721d2d1ff0c1e182c238419d939624942638eef074a272c49284c707d2425422a89d50b3a067499d80c912f10fa61f483a5139627dc4fe819d2ae628121f4c3e90b8e0ef411d44559432583c50d43e98be217fc1d286b70b3a17144e58925098e0f7400a80232bfe40146ba8f931f4e173c07088b31c9642d4237845513ed068e0d38023003a068a1d2c3a51386272c492859d098e55cc2e788b32c6222dc3fe90b507ba0f7c1f496010a8613844f9819906ca442c0e18a1100ea19cc2ac844689c3131c2ce85cf116642d483689ba87d355cc0f685c50aba069c97f875107d1115650d906d13d90fa60d38023003a042c10e839b23b627621d2d005139624944a183a90b3a131c2a191af116a220c7ff83a513a211541f493df13450fa622783e888ab4f7c4ad43e98192138cac143a5875240142a79173074a153c1ee85ff00461d0c1e5937f21a50e961ee80150c06009c0c282ff225e35da0cec59b1a75052e4eb814b124a272c4eb814b0b8e0e940ce83e908aa1384b04857912f21414b0c8ab91422230c0d08f0b13e515e60a5819d09c200740118109139603c426385131a960e8c6ba89ba89c306744c04455a12a08e21f5c53f233d0fa64e5819d068200740a58023021239721a0c0f1130106760a589cb004600740d3819d0347042c8ec419dabfe2764aff9005098e171cb0485cf116642d42e2855d034e4bfc3a8917307ba1e443d787ad07361b1cad1898b01d62ae40ce81a3215a259c4fc8dbb03020e5c4ef41a3802a009c011801d034506762638015004e008c00e819d0347021c1ca89e8833b14dc26f87910b8e58242e788b3216a1eb436586c90f5e222c45b855d0b720f54856891f13ea104c9d288a308aa0d040ce81a307d24154781815d29bd0fa61f483eb0f9a46fc45384e0874b250c4eb83a5029600742bc80232c5e150c4e584c70b8e58242e58015004e57cc0c3814b003a02942bc8853123a27444c388e912d5261e0cc88b70ffa22d47ff88b3216a05a4ac190f1184227d43d090950b92284248ec015004e008c00e89eb010e27bc03f81691bb1214e00a8027030e0074052802310a627ac04389ef00fe5842429c543098e171cb0485cb116e1ff445a8fff116616e400a8027004600740cc88530efe25ac26f84132ae6228c3ad897890a706642a185b92b5a214c0b48a0b13c2104c03f95732bde1d6c69588a290a706648788a0f14162ad4ac143a593ae15e42a189cb098e171c1ee83df0ab22ae48b996092be6172c45988b7216a1ff41d2897518ae26240cc9523037d0e962a189cb098e275c2e385790ab245cc4c396090b9622dc3fe88b51ffe22cc85a814b047642541de95f303f2263c3e286c70a860f5400a8027004600743c892390b924e343ac8757010e24744f783a508a6560c39a8852931f150c1ee8a2312f227cc0b4958303321c9ca8381be9317315c51490ad13f9261e2bc855922e62ae42a189cb098e171c1ee8015004e0f7c011801d2c1257cc2e58187116622dc85a87fd130a26244ba8087033219dc223807503860d944b39095130e25e24c4cab90ab2150c1ee83df02d228844f781990cee111c03a81c306ca27e484a89e5130f1b1c3ad9238930b272cab993471b2e3a2a4c1c6c713a915e60a585c7139600540138023003a0424b0495f3046a061c2bc8559157226144ac898f02d2260c6a6875f2bce06da4c2c0f11cb915e62a184c70b9622cc53e8015004e061c2e38235003a02942bc819525e6230c0ef896a8af3262c4ac898f00fe15e22e4c6c70eb61eb22bcc1691bad0dce1cd92e2829725842e48373029635d42bc81ab0aba0f741f090c32702075a0a5c5c902960dcc6ba85791af60f741f0815d09160304aea953686e7272c4b08015004e57cc0c38373098a57541c8cab913a90dce4e8894302d23ada0a5cd95029617244e58015004e25641b98391127257cc4c7818702d2260c55c898b097e3a224c1c993139617fc2fc86dd2bf226421c8c55d130d0dce6ca85c906e636544ac85c9002a009c11589392be6150c4c78187072e05a48c289830e4e43ea1b9c9590b8e262411b8d7506e60e444c145c98296171c4e58015004e008c00e96090b922614b068979010e0e8c3ad8791158e14fcb1c49858b92077c0a589d9070e26ea2e4c5c72c12052c6ca89cb0b7200540138023003a25644c989850eb658d44c487910b92264455c82e31316104c29f84bf272a2b1c6d788b30736228c9228199127117263639239122e22ec85385c9127235ec4c556358eb60e7cb1a8d7b131614fc881563592b224e4af9819906ca1b144c755f387ba0054013854f0b62434caf98dbb8b6235da0ffc1df22b607fc8d881911b76251a0a5c79b07ba17fc2fc929d0dc22ae40a58709091a)) (q (ReplayFast.packedGroup 6 0x3aea1d2c72f14150e46ad1821886833f3447a81c0840b0edc0f68023003a069c69896128347282c4b589eb24e625320cec2ef2651037e2ff85f90dc24f82065c5af2356037a03ec07d1302275c06585550b7e272cb1d81a3068228143af958d132a0674af295ed07361b0455c81912b5e259c4fa820512510d060d1963b0196275c4e5909512f2077c1c883412bf62ae450d83a51422104c8b183e712650d060d189d7212a032c1a0839183220684af889f28683275c84a81a3019625e403e89cb002a009c011801d0682562ca9d81091266255cafa80f113ca061c72a434194520f742ff85f10b5a16bc50d86b70d4a265c49982311ed235ac76f41a3ac76032c4eb89cb002a17fc01380230bf21ea41a085ad0b5e0e441d283e901c2068c117818708e20f5436e849d0be217fc35b9411130626a47d1449d8c0617c43a689831c923ad4aef8fa888e316b430185f114aa05543a643d593ae0e440d183d507d2005400e80cb045e02942fc82751b0d11562ff80230796535c1c541a381960d0400a80230b5e0fa4070801d00fa04244eb89cb03462494ae0896087d3032c4eb839107cf08c48fb43d58196275c2aa83dd07be0f521d2c55507ba0f7c8fb8231074a0f5633b8440874b0e94b0284c3140d0e9625e84b712550e4606583410b5e58ec4eb89cb13ee0e4425d84b713fa2ae44fa4391ac76032c1a085ad13f2137c2cb896703be272c2dc87910b5e27dc22785771136258c488888d13ae0e944fe8ab9072227d4ad78d6d0a72564c4a543a58d8e466428892388723272cb1d892901e2007403e80230212032c4eb83dd072257ec55c89f51ada39ca1c8c7a9139617fc2fc89fd0dba1b1c741434193ae47cc06541ff8a7a16944078fff2bee53020f2cda70d7248f20d1d5fb139106764eb85ff0bf21d7c37089948297077c10040f58992205a03ec07d13a6052c07a89d713960054013855522e6067411195f5030e068c0ff81e506820e44ab98a28872315548b989cb002a008cafd8ab901c225b4ab983dd143635ac4f28d72868355cc4ab41e58aaa45cc11181ff2bea0f7400a802303ca24dc4aa89512bf62ae4070894f0f2a25320f2d5f50aaa45cc1a089752bf607921a0c55522e607fc00a80272bea061c1ee80230682315c4f795fb157205a407089ed21be27aa1a0c55522e607fcafa836503320e441a08a20872306641b2875b2bea16e400a8023003a57ec55c80e1014a0e4450a8d1514150e460cc836506834424ad887f883ff57d44938a611242248c49895fd06ca066455c8ffb1255068e4eb819d044657d42aa9173029603d44e585ff0bf21ba4ab986dd2c6e1b1c0d1892714c22484491839f0eb60d940cc92510f65068e36380150446009c0c38ebb12860e444b2816913dd06760a580f513ae06740d186e92c6e17642bf8d8c834715540ce85d722e6272c0d195732c0607fa0cec7a9033a15548b989cb0bfe17e40d183410dd21b741638015003a551c1d291a5014a1b1c16384c907ba3b846f383d5128e25341cf84310f8a459a1eac07f072227aa1d2c94f13da0e461b29148868317641ca81ff8b5e16b44ba893703cb2ae44b6419d872a248a0a5c0f513ae052c0ce81ff0346252c0f28015004e259cafa89f9030e05a44c241ff9252272c0f289fd099215548b989e9002a009c0118223129657d40c38967033227e40b481ff234603844fb80c91c3907fe4a589290aaa45920f2c3dd002a008c00e95fb157203840ce892913ee27d44b380c903ca088c4a595f5014a01fc6b68dcc83cb24a44fb80c907ba1afc6b68e22833b008c00e810b2289052e03e89fb0752052c9ef807d12e6275c84a8a27200a254c07a892f139600542ff80270bf2289436e86c703fe067406481e5142d07fe4b9900512a60054013802301c20796af98a1f030e05a475d419d80fa24bc4e58a25099239220a5c07d134d03d603e89d72672274a065c9d300fb275c03e80cb2ae62762065c9d70296067403e89c9139612e42cd844f01ea032c3ad93ef0eb603d425c859b0b721b1c0ff85430332172c56388b30ada228c20981e483ff07fc29f84b90b36172c459888b1b7a03acab6894283ff250c6bd89c6819712e406589ba81eb12e4065839b03fe26ec1cf80f483ff12e42cd82192106250c07585430b9622cc44584a51b7a1b1c0f2c391138d03d611289c2819717141ee8015004e45cc8588d750a9e15644da8185128625844e889c702ce473203ec14b1392275c0ce807d13aa0d044c08113212a1d7c4e5934728ba1ef41cd86a50972166c22783d50b9e4cec45988b514fa220c0ff84711386246c4dd8037295e3f2c07a80f303ca032a1a0c9d50bfe17e436e89d913961b1c4e584b91f5501f64c089cb13ae052c0ce8ab914120fa41a084550a0e01f44ec814b13ae2ae450483a5140e27ac2cd9514874b2ae450493931166445c4dd407d8a0e2ae437483d509c2150c4e189d90d961b241d08d2105da540445988b5116e245c28790971106218465180f5093e12742b281e50eae271c48d89c9229e0e9403e843507ce53ca270cf0b1285115684a8ab9138e14fc4e493ed116629f422a82e313b225844a1927d248a0e9c4dd445585c606544b0932525c50d061a0928513910fa64e48ab91412272c360928506832ae44e3419d8296275c4e58925033a) (ReplayFast.packedGroup 6 0x1dc400a8603004e17c406f8747030e0fc41988259021106de1f88015004e061c57d86030ee217c43a390fb066209644a081b7093a0d3c89943f195f636d41f88493072e2782249c49d22d2278a1f8c95312a2063c4a243a584b24a32084c0df02120d561de8076836f141c50f4109a6ba00740c281f90046042437485ff139617e437093e10949037e065818503f20f741ef80df046a06dc2a6835507a60a2422143558a9a0f741ef8440836f06140fc8235003a008c08486e900fa1dc44e583dd002a0294a1881b71bc63b9c72c96211db906de37489cb098a283206fc6e901be06da1a7c36913e107967d08fa70dd63eaa0dbd34100fa032c0c283a7040a274a065c6030be201f43b880cb24521d1a065c9cb00fa06144b080cb03ca00740fc80230926369408485f10e5e06dc9f091a3273e3a1449890e1125906de1a7807d139606144b080cb03ca1cbc00e81f900461dc42498da50212154c2df85ff0c0617e42f8876f0dba06dc11791a51cb63bdc2b286b701e23bcc3528930869f01f44e5818512c2032c0f2872f003a07e401184931b4a04241ee8da90bfe17e41aa87b90dba0d3c4998a4d12ad0d3e397834f12424174498434f81e2293474086c712a907962498da507ba36a40ef8a2114c213240f289ef06aa1ee45118951102e0d3a0f2c4931b4a298451081a1132e468c50a40cb87ba36a40c2896103be01f44e580cb0f7207944f7838700f6288a0f2c07d030a25844e5962701970f746d48015004e061c065894d074a282c0b48a4d1d1a08c449540cb87ba36a42ec869303ca032c1f841e595f2586c32b84c10e5e28544a8819503ca497c53041e58bfe17c40f24693877a1ae436480cb0d251b2600a83dd1b52009c0c3894f02d22934b028e8c8d2700541ee8da9004e061c3b894310d2625540ca816923763abc2188eb88d730f746d48771142a032c51094310d27195c7da45d987ba36a457c84b70bb21a4c4a8962304623bb2349c4b7002a0f746d48027030e0f9496d8ee31d5e032411881691241176639784b712a2588c1188eee8acb28643638a1a8abf155c11944a59cba5764b0a43e986d244ca102c9bb172227620c2c1851302008c00e8205215212948a043238e5e446a102c07d1302081419183e90a2714842ee43d59f760f547cc44718a62491a1f4c531032208a4107851324820fa41ca893687d30f741b8847107d227cc6a48da90eaa433a238c015004e008c00e84710ea60e4c1cf906d0e36244a289c22907ba252c4f489670eaa0da482589f91a92433c6d443239302008c00e8323076e440490d84a5844e042a191c981040a171403e8771286614d42a9854b2c760c8c8768fd3129627a44fc8a050736303a191c227045224a44a589e913f227d44b3807f033246ea102c9810b8a01f43b881a7040a06142ab917b286506160c289d2840b08144c0418593020f9c802818483471d540cc88a2830b0c8c03e85410b8e17143b889cb004600741d495d1044a06142af851305da22cc45b87fd0216450490d84a503460644298856500fa57b4b0e4565882615042dc87531146137c4e84513898e582a252c1852ba2089403e84a50a26141a0c2d5d1044a008c00e962f2ba208941d481ed064601f43b883dd00460074085921b0a4214c492385d9030a159427e45d98bf217fc37385d913951596ae88225075207b419185c500fa272c1ee85ff004617e400e810b243614c492386e71286159486985d98afe16c422a8a091b2e3eaa2b2c7270ac9161e869832709f90c8eadf83228af30894ae944e185c6488a1f8c72f14290c8e191807d0ee20fc46da854d03090fc61f883230e4e01f42a089cb07ba00540138023003a58c4270854d09f61404869815d0b2e15e42e588b5116e220c45587fd0b0e0d0404389ed089e032427145878a8207044934579898e12e449644e1864601f44e584e1098e32ca270c3f1064600540138023003a13843bf807d0a820bb445b87fd2c620f744b283691eea0702270c3f10646429c45b87fd115658c403e872f13de436c38e864f00ea35bc4d243f1864601f42a089cb1242587c263872709f624dc4a7859d089e4fb406488b50f4a3092191c07d0ee213842a68185128615341d481ed07ba17fc01183230432565c2bc858707e213f22c3c32520822e5a2bcc3dd0bfe008c86983f1a4c24104152432380fa15341d481ed0a8217144e583dd002a009c011801d044a58c41f885651f8613f40708597225e173419188b5116e220c4558fcd010e249c4f684c7089e032499d8477133e315c34c82d9058515963b8815d064a0c9c1c283890f3650cc0c8856512ca4ffc4bc45658a82008c85391e3116e27cc45587fd0ea606fc3bb869300ea44121f8c54d09da108c2a083dd002a009c011801d09f6140486980e10afe165c2c385cd116a22dc44188ab1f9a021c49389ed2aea03241f88e2e830b0f7400a8027030a50dc28044e180fa272c4a184e1044a144cb1885068a2701f42a0849d1f9222dcb1888ab1f9a2592270c5412152141c2cc849d09c22594491875506d2131c605450793de478c4b844e1a1da14841d4821907ba0f7c221813b2445129603e87710be224dc00a8027030e0ef41cb89451b86127e12c8076893b05a48c24471872a021a1f4ca05144625e444c895687cf58ec4e143d589de))) (q (q (ReplayFast.packedGroup 6 0xf1c09e8211046608e4497c5570ba924b611982390aae3f7c11c82330b8240dc2bf85ad095a47d42969297001e007c6aa8d4703190b3631d82cc8d07187434185d48bc31784120492588464ba2341c5af273d17e634185f88bff1d8c3af83ba8bf30a5c81782408b270e046c0450f8ece4162285c159030d0f9e0f692fc8197101c9689560802b0f9c4e980cb002a142c4eb8ab9138e13642c98924802b032c3e289d907ce274c00a89c300fa0f7c1f084ad0d8212bc07587910bf2275c55c89c7272622cc85a850f20da1ec44c089bb073606cc8218393136917e62ce85411862487a00ac0150b2701f41f083df095e04044c080cb0f8a276425686c101d60f9c4e987910a16275c55c89c70a7e2584a6591eb11661454980450b87ce274c06587c513b201f41f083df095a1b042a0921f122e22eca658960802b032c3e289d900fa0f7c1f084ad0d820f9c4e98015138e2ae44eb82218a8251c485b921e802b24941f389d3002a136477740158d2608844a1896107ce274c06587c513b201f41ef83e1095a1b0485388b3216a00544e38ab9243e275a00ac3e713a6250c4928015003a108c26c807f014a38221f3c3e72c76270c11882290d25109e397946287cf01f41ef83e1019612b4360901713b217c48fb86bf13ae27443a98791243e14ec39785a31222244c7ff8903115613c43d387770d32193c6d3886b084d032e065850b139216bc2ed807d0196142c4e483dd07c216bc24583df1fce10ec09a86930b260f9a285c5f90a1610ec065875f2bca24b44e385ff24522742496c07d07ba0f840118fe3288a083409c94288bff275435285f10bfe118c35b83dd25bd142e28585f993aa1a94231892f0195142e8fb80ca887701f41ef83e10bfe17e421d40cb819601f41f083df0a16260408084ae8a17032c28589311391142e2f885ff13aa274c065850b138e135c9c988b911c2118c35286b700fa0f741f083df095e12b47748f910d8204e437f84311c09142e03e83e1240e35ec07589430a8606548f5896088771b7c25643d1874e0f3a1a8c22b2ba5032e4ea807d07c217fc1ef85f90be2032c4e484ad125a1b7a065c3e70d2617e42f885ff13aa274c49989c70bb222dc455893701d60d4436f89d91336032c4eb86790cae1d4c87f83d104423bc21e8c01512860dbc3d989b48197274c49289c70bb222fc3f68961116e1ff443088b51ffe137400a8027003a032c8028943014a57cc03f89d1030e05a44538ddb0de610ea065c12f0a1601d4065894286a30f9c1a8909513ad0d4634983e70bf217c44ea89330ee219e44cd8961138e274c2ce83a9002a00741a88d5f058a0f444a180a5246e35bc4da43518d320d4249bc3df00fa0f8425749338be2275403e83e107be008c00e8933020e12d44288fe9139224b69cf86a5125924ce1f383a9143a266a498c07d07c20f7c2578101130217e42f885ff13a612b436f80eb07ba58944b085810b62274429b839723d626d40d09111137524be4eb89d500fa0f7c1f084ad0bf217c49cf89c9125e369433c8adf138d24be4e48961002a008c49280e109aa0324723435193a6167403e83dd07c20f7c25787c501d6275435289c91336122424680db12c216042d880c1124a1a4c4e884dd076e23dcab388b512563ffc84a835113ae44ac4a1492d80fa1b0449289d309ba17c4301859d125a22e447086d707ba005401383df0e021bfc495864f212a275c92489c71b2611042a6874713a2061c7d2492d8b9e274a495c9c313aa0b1c492450d839655f490c40c58072031224cc50d0931249e1db94aa92471e4494946c98b461b22249c03d0925127629b849c838315240e049218172578a2bac4c30ae9247e0d5959e923b08acace491b8a7a564a47ac54b1d3d0fce30d83f291db0abc80341538616054a461c1332855229e29e958291330c6445e485388ba34ca3a4c71f0e911a4e1f0869290a3366403e48178b123df239fc5b10e7d1f166bc807c882b169c42843db87b610523dcc19927c91ece16893d88f5f0dbc89b479589d24f1a3bfc4c925051c6e29d91248dbb0034a0f46cb8b3635f2364c53b1db102f60f880bc8d73036ca504693a39201f22ecc53f29690fce01e83f28b0f17ac2fb87610cc656d43a643d184420f422b2c4d32a5d141e5708169168113f63ce9298894b184401c9231049d0b2e1e186fb0595124e30d916104a511562d894d887e33a747b143418bda569a102cee908de3b7204cc55b0132074a0c2cef91dde1bb477a4109979e1cbc5e940dfa20214c486c40cb8aba088494440c78b4a031c0b681f680fb58ec4e18961068201f4084818512c2077c1c389d880fb01f43b880df069e032c4f8807d021208140c2434f8bfe180c01185f1074e05541778da3070a1d1c1778d59054906de393872f2b8a2982084c109030a272c9f086c10ac224949f083ab1585042606589d281bf01f40c289610196077c06f8109040a27c41c38a268213250c08481b706830e5c4da41b7874e0f742ff8023261a055417790d309fa161c1c2872702ba0a944e985ab0a9223047f988b50182240c4ec8b8d0f2223b206fd12900fa06144b080cb01be1e6c4a18549075604241ee90930a3e274c46081b7116e1c9c45587fd21a60d042c0845518ad06de8f189ba821306dc39789d081bf032c0c2896100fa) (ReplayFast.packedGroup 6 0x50424f6d2071fa927aea7190bf2c2d11c6238910092cb1e6c0f685c5076e491c4b28fe093d342b41b2908693cb0b0c15d94952809278e9a492648ad7444c2b5926693c31b1c3c885a70d4a113ca738881120250f24efc5570446069c0e949d98b5e44e21f9d40707e505ae36a94c682cf059c0b58a9093af132c9c949d580fa170499549d38eaa30223b7c71f0edd2336115929e86070c0c1878ea080b7016c31b88cc817f15f42c080be87c316041c643df87be0f84256807c93a30bd482449cb8d221b9a4e4c4870881271e330860686e706544538897079629f41b941298b4204a24e1c7150c7a1c620c6c019001a06324ddc4cd07ca11d24dac5410b9526a622c939a934f51f454649a58d0a1c1c83349a3801e4d924cfc04b10d126761628127023654324cdc5eb2425264616883c8923f0ebc48f498f89ba4c747e2482b89ba4db47e247cd8f4a3b4a3e5c6e3048621aa3e4c7b9122508fe2fb904c812708ac04981d082bf06a4a7041538b62153c86940578eaa478c1b490db02be1c7402b87c90f9a1f2c4158153047e0d1a4c6cfff114d262e1d383509313003416e825f1279261e26891b8930b02848724983916e22ac45a8fff0a7e2124218877693031d8c8af412b82564c6a4bac4ef0f4d25ce0ae90ba8f731ff43dc897182ba07024b6c65709b61c0a4b5c1890a160caa4b3c66f1fa12596292931292c71d4428891d492c336a48509062886f151c43087fd24aa10da1f3c3b707cd256e3758d2491631bac45849578172042a4aac9551c12396408d8ec692ab255408f81271ba125566ef811d1cad254e385844892a33bbc772846b1c55253e7278e4b0dee39324a6c1371339252e2d891389287251459142138a6601ac109493389aa3bba102c2051c4924c63a290d4925b0034921492184e20d6a0b3c16f02ce2bc245ed07506b9204e2a0873123ae4b2a0b5c16b16a91cce1b7816b0e663a923dac6210c3e434a3bac62109111aa68fc821c8d271d7c2aa90650c3e1e2a341cd8923b51856188830f118d178e30a85e30d51186630a93ab1179149e292852706ad17e630c82548a13084409c823289cf139427585270a32462a243c04529710d3631e84e909ce187498242e58d0a1b8215ac0410a15099e16a82670521090e2f585ed0dbd007600e8023020d06de7298fbb1e6e3cb470780a90bf104a629c911e81770f1c09e8211046606dc05d8211027a0f1c24382c5073603ac12183bb22da06ac63482392452155c7ef85d50b2e0ad41728ceb19ee29dc5ae80c90a761cbc0ef8ff70402057440981d70fd604a2172d1dd1222245c7ff88150402080c0ef850916a22d54213872f169e13c420b9216856b2c1c5ea8bcf179616ec8ee879124b624440f98464848706dc05d8211027a4eb424385c1078e08e449890172452155c1728fdf0baa252c12184090afa15fc3da87b70956284c29992a703920a4412c8bf90e96317480d8c688487156c05190a4836f06dc1a680bb042204f49d684870b820f1c162839b01d608cc11c8931202e48a42ab82e51fbe1754749857d0afe10244a5824312421ed43db84ab142614cc95381c90e960a4415982b512661dd43418943125a10b434947b58a5a1ed4256494b8bfe1e2a0dbc34d0176084409e93ad078e121c162839b01d608cc11c90172452155c7ef8e93081206dc2ff93b0836f090c4908395036e136c7c98fa10cae2dc41f28b7e836f28f45308a41036e5182490c921128f0e5451d4921872a2d7c5b184d50d4a3e9c9f38b670e5e3eb2121c921048631ba490c395147d090e1218bdb17be133c9e5424398f62cac267937703be090a439c57d09590d3609e8211078e08cc10883c7077602ec24385c1027a45b40d582392452155c7ef85d50af615fc2c0887303ae24844a38417069a0e324a3c8c323fa0a0c4a682d5128e4f9c16049479a8e209ca32894712960e5459b494d87760e34177874b104e30144a38c0312970f941ca8b34928f3ac458d49458d0639147c9846d1f2d21ce1e3813d042208e42ab85d50b0215fc2be84871fbe48a41dd80bb22da06e447793ad031a072c17792c110e601bc08380b90719250e7058f951f4225062178a7890e70eec47793ad031a0bbc180815d073612b41c693f9275a10241c680b920be33fc08382a700aa2504341887292833e4c7018f951e2610cc04149338e963e4c7228f9b1c06048c53747759c7a39347298dcf08621dd41888cb88d273de41888fac8d071a0c7d3846b1c9d1a0e234846f1c9502ee1e38487027a084413f86830e1a1c2c1198239202e48a42ab83bb0baa15f4256852d03560d6417786730cc219ac3a586930176041c8fa801b08ba24ca05dc021017202ec804869712674c3c30384fd077524b659b8395195523be00c801f020d209636f90731049209e413830f061a0c4474a4683878e04f4142828905ca121c10882330472155c47781d70a4e01ac9b78107015e02e405d82c10c3a1a0c49648ef878e04f410882330472155c142828905ca121c47780af017202dc05d82c10c3a1a0c498892c91df0f1c09e82110466071c11c855711de06044988211027a041c03783c7046608e42ab828905ca4eb424385c10a6630bc2ff85d50afa16bc80884ad240a1ed4839901e810700c41278d3d010523be0838019275a23bc0c649318af6)) (q (ReplayFast.packedGroup 6 0x54dc0ae89f5074e0bbc0cec19d06a31d9c1ab40e593ea05548028ba906a203943d1807a86a305544e18c7700f60d4453091c5116a240c44184d3019240142d4909510c62f7c5f086a50a82158c23b8b950f4e15cc12c89ee90c701ec4e18c7706a2298426980c92a6e05743cd83ab212a03945fb8513874a5522072c9c318ee0d4453080c9074e03921a8c155200a2ea4289815506a201ea3d1ca0b191d144e4c5815486a3282c1a88c8e889719cc12c93fa844b27c48b6407b844a01ec0aa90050a250f3e051893c878f4d3c15e43558352076216fd479029901ee0aa807b19110896a8e8155045e3222049c17d012505565938acf044a05541aa83a904520b7c1e7435582aa0b7c1e3822506aa3da44e19107079e0e9c4fc844a878f05541aa83c7074e0b8c8838513947e2ea21e3c15527d60d56112815513861e8c1d383c706aa144c2a991152b4a105c2be84af254e19d4487928f0519144e11282310f460f1c1d383ab1386144c63b8a61019228a4530957f144a218a51dc579127928a670484cf0895144e530807f089728ec5eb43558f460f1c1d383ab044a05544e183550a26154c8f4867508961c6424386ab142311044a8c4190dcd112e33a90ab08960a4a289c7a3138631dc1d58225046229842898a1100fe2542508c5a91a062f5c3c881df287d25465d492f51901218e71c8e19023e392a3d1d32702a915e6006957c8a2716a45f18d0d03be12f4a1f87a307a10556112815504520ea42898fd287a303242d4844f2992570a0aac155159d09ae2bc8c8c82ab09ac4a883d1044a218c2368ba9072e31b46218c8f231a47840aa8c5292a30d545d4846d191e17c4508446d875628721e8c26b1386108c4fc846d044a0f442aa8397191e2ea48c68c4318a60bbc1d3876307960d4c13f878a87a309ac645835507a217c61d38a1c88db09ac53089c318ee03241d580e5943a03921e8ca61191a41bc629426b844a270c1358a2904623da45eb85f114760b5c1e8426b844a270c211823118ee09ac71592b91dca47dc777842d08d25242135c423046231dc0608eef12a211b41354a29844a08c4849851f0bb927ee2fd86010dc127e663b8a61019201fc715957f1bd527ce3af93971aa917c663b86bb184e3bd2072cc770d7603946138e4e844b0894593456581921592112cacf0be208944fc8c888be32b3c4f983a90be24f7c5fb45f18be242544e18c77191227cc1d48bf72b12298426980c9214e22d448188830a8616a412c8c8f0f22322c35284770f4e15cc4f7c72728962aea431ca61138631dc1de86bb184e01dc71345f193e630544e189f3044a0ea450e85f087b718e41ed45f19452304a112c9c313e627d48548225075242c443182ef26f243a46ac82590ece1d1c19485f113dd27ce56789fb148232244f98c8e949b163c2c8838893f70e9c4fd4a41991242541cb91291482330464f944723c5290664491290f360eac84a90a7116e22ac6298c8d2782436c3279548945331dc1de8c2900ee1aec61383691da5287e1cd93de93d71e143ae874c938727ac6638a29164d267e4e18715133e116450f4a3b9a0e463466b4a2993d608a45d489eb147628a451fc1df141f283c6474a29845e0eac1de8a28947727ac1de822f074e28a650e8076923b03ac48e4a25a75a4932511c3ad0795267e38c8489133e123a4f5c46300af015c644435b8a8227aa140c55d0f12075c140835a944315fc2c7848a943f116c3734a1b84c623aa50bc1211d85015e02b8b26941b087c854462b81ba4f722dac0a32af1015e02b87ac8a4f314c6468b91191d015e63b8057200a2ea450b8a0d074e179c0d589f505de4c348778527070a0d5c2da90750ece06741a7815d191a15047f980c117ee0a8430382650d6a0cac315848c942f28340d583a70ec60d6c8b6827f1275283650b8a15141a314c0d0859f191e0eac50d879b06a229842b08c8d0eaa2304a9988b501d603c44038c8b19023fa45fb8c6d2a92422c1d2815d27921e9408b8d5e8ac34f8436086d70ac232021a8c3ab06a1286e6468813188528661d595b2942f40145088ba8942b40145d44a1183be283e1c38c52941b15e48028ba91417167c0ef8a0998360ac202bcb2700ae1eb2502c8b52995015e02b83a7140a27d4503ca1d10c5281602b83a70b8e27ee1e683cb26ea08d24fac3971885273e56283cc80af31dc4fd8057164e1eb61ca8c62856b0574878405798a6015c59340f3896a14bc90d4057959e015c1d481ed01e615e43d6879b2a960f9c9c882b52a5927363aa836927691eb650e8c2a8af3425464740f38752429c45f87ed116e1ff445a8903116642d42cf81990eb61e443d686c1182a322c2e48c8117ee533c63684d70af20964530807f21e2057419887270f4e07d4377813080af2b3c85388b70ffa22ac45988450332150c4fa8a05140e47ac0758c8b191e27344e79095191a1d541b491fb260e31b40b280571fd203cc6404a07a14e22dc45585430b8e2f8c84a8be10eaa478c1b490db0e4e193c97882dd046a3b5a502d32707360eac8ad8be2856b0b4412c9549251a0ad414549fb964e2b3c4fccc53214e22dc3fe95ad188527ce4fa89f3178127d6a7f8ba893e7306c8ad49f184fe0d6a4f7c863074e433414f8fbd074e0bbc29385b5261a43bc0f681b3071241d480495590c4a) (q (ReplayFast.packedGroup 6 0xe545804ea19dda3b2c0938de89d3f169c63b4e9d872a2cba6e3c11f024a371a709c1231c253a56566807f18b93a2e1ca8b2c9d130e845804e85896612c428e857d0bad3a0e1ca8b209d0306542a191ea94a3048452840e98d0a03a235ec62905721af2739c1332a7d396e2e18592835b06b4a9e4e558d16092488c8994832718940c94e53826a394a38fc71f2789394e03682112841393689492a68067409c0194e4597de0b546bb4e3d827e44324d5c0b3055a26aa717ca5d1c4f0e545194d779aee2caa711c57f207d387e0b38ad892a3160495b421d834e0872241c47d0905232e2ac88cb214a2542702cc65072a2ca2346c68d0dbd379e6e69068904711649d7465980da253231bc6370c22196441193a89bc71a449374ddf839e07242994d979b2e2caa5efc24517bd376e39c907e9bb345b411a4dd78c7a19143c54dd18bee557a038c5c3051624f4038903a99e7161c3c24caf99a232bc55e8cf29b9b1714ad04dc9a08e08726decaf706d233526ddc28d0c924fea6c3cd870529034e6c48b00819f1d3c28e8fde8007033c00180d29b6b48a4947440b8846102a6d7c113020d34066d38d012751369e01a905690cf219c1f74da5855a41da6ccc06d12ad020600380809a370ce48d94b919722346a25bcb23164a12dc5904d8d9b1a2a626cbcb1f058e28ca696cd2d165d1b1e3638c949b2b021454e4d93ab2a2dc26c6ca9d2b2a2a7a6c4ca3301e22c9269acb7307ca2da2446c6a51795128622784a090fb34d45e544a1897616ec43e888d12224fcc2504d87807e49e2363c6c7190524760ac9362868b32ac1f28ca8835f49fc93681af25990c5e060891c86170c2c18b834491a70e8c9fe4891872a31723bfc0c107c6234a07ac0f50d8e4bcc3bf85151122245491c4d8198ce1b1c6304d07a012341a6bec15d02d253ec03d4b5f801a096c5af456b8982151c3ad856a93c312ec4f0456b8d8e104c2b54d7b8ff643c26bcc76705f643a221cc9191225046e08d84389aef0e546334d75872a30ea6b9c39518d135c61b190b89adb0e546354921872a2b323b6c76d124135ae11d90a89abf096416a828e948309745204d558eaa0d9c3be4d4d84ba0b0a5f9c55117e644c26a5c07d020224da178c17705e2455a69ed2e9058534ee16a93029a67096414646e19412491c505954b02021da415086e09a5711dc88080df03621b5c4ab4d298b4a16a463b4d2585de2bea690cf932572392a68ac72728a134369388d489a0f2b041c54d03a24223d267fc4bd2659143601f850c94ab295463447958c061e5266bc3df2031256e3a093868c17182c4ad4cc5897a53221c7c79b071d33063ce8d289237169448d4b558c224ea240bc07b16a9160e2c18816997315248de408fa6f2023a659c7612b71068e2a481a2972712dc5c948b18c6622c2651c4c32a4132861b394b6945b28b470f811b1b91327e2d6854b05860af4059948099171db46454c8f83da16b42a585bf09ca0bbc0d983b326f2076c646c79d22ed322e2968767244d22f62a491c683b7076c3b688bc88e70574a218472991316b44b244018e8a10021c1c3830b29310e11686be976f1ed433c4455830611520bcc21f034e05e2072c6d1054203924e3c44f18851f161db879b03da2edc3e2954b07ce0a7c15082f505ee022c5db82930cd6271a640c745080a571263dd2471412282c3b48101201a552a637c1011fc906d60da826f06b1076e80481db0c0d31b60c881be98a702847fa4c43896e4802617c397185d30a63a18c2898630e1484d838a985f32848c68cc498570e5c5cf4aab8a7e2aaa614d14d184127a61cf89e8984f153c3a19570984b58cc8e24c218e860604af5958125224e0c3c24c1b8dae4a72609d009215d303e89c879f2012431ca624c0989ca525481b4bb38ce62ecc3c44c0787f6140210ac2150bad128e29c84b7094530162d794e4980716e495d4adf95be0caa139c2a1053e181c014876d04e52fde2ad935a97e756dc8c34be382fa098c1944be1a31a31525efd0c727852f6e3b0875d27b52f5e1cb8bbc97a7463456545b58a5a16d25e0c01500512ece3b0844b85aa112a5d4c3e518792e5eafd90bc972b463c24e4b91877a0e7c41b8ba085031d8c0d5828096bf025449e4add82de05a456e4089835202240ec4b3597662ed257dc2591ab22b7e8158328959f25ac1984ac5a3a61c12561c1b511d6413ca454ab98dae3f922f1c03d0bc5210e29c8842956b1ad49e64a798446460a52ad311192d29062f5866b27f528fe0be956a9433491c50c8a0a945316bc8cb486385aa218a512c1b31e3928663b4900c942b09fc50a447188e208ec09e8a08942b1dac1dc8d70941f08ec23849f993f24362505c3b71fc1282692389f9876e14c490d438f876e07b41c743d1897a0f424fac019034a4b824f8c75f2561270e2fb89c2842b160410a49ef82de46524e1c5fd0dc1243e97281050051218e358866b0e311e8e03f84c3025d15862dc85491e42130c20987f911164ccc0d14527873e510223bc3b707210d5e113847084d70e540aac07b18c5039622e869680f72c9c03d8a1502a901ee03d8155138631dc07283570b521dc40ef8a0904d503964e18c7702aa01ec072847714c20d5c0ef8561141d11de0aa89c318ee01ec07283571432149a1abc1ab1012262c53080c909a6) (ReplayFast.packedGroup 6 0x97430340f3872e0ea40798a1d17d51056272894a82cb0e5c0b240f9916e1ff407c44038ce21c621d6d5bf01e60cb61cb8d7483b703cc6ba416581e62b2207cc7d3189903ce1d685c701e6552c07c8165047634aa0b2c5c701e60eb407c84711bb61e6c51281ed076e4e443e240f981e60eb42e38a0f1bb61b84079c1650dd2171c1d680f3047642a449090a7116e1ff445588b31bb60c042db839501f23b646b0826b03b6335467e81a321b6070465c8635094a096476041dba14e22dc3fe88ab116642d445a859f0b6e0e5456d8d7323c6068c86d81c10e3a487c65c87a10c9e07cc03a8c5d093215348528c6082cb24842e383ad01e608ec85490a7116e1ff40f6839501f23b641358c6b1ac2429c45b87fd115622cc2db8395189a35cc8f181c121e632e439387a502ba0e6c62e8ef514ae301c91686b681f30eb41ca8c6b075a171c079823b2152248456d90a90a86467c2e4839b0e8645347e940f382ca0eb40798921214e22dc3fe88ab116621146ed839501f2076c66a8cfd1b7a06643aa91e321b6070438e87270c9e057403a832d05ce32f41a341db85b6429c45b88ab116642d41ca8c4d18d2436c90f864f0d821c5a07ccd4b01e624840f68ddb075a17141d981b3228242a4177937901f203f409c8135225e0e242c5879d080609ac8a191d10052098c19780530e8a13dc0ed4403a14e22d47ff8395225631a20b2c3ad01e6248485388b70ffa22ac45a8883072a100c76c826b18de280466a8cfd19f6478c86d81c128921944396872902ca338c52b81f519d6134420a4c6fa14e22dc45588b3216a0e546268d73243e319c3608d81289204047f28c5c8807352c49081ed1bb60eb42e285c7076606cc8a090a905de4de407c80fd027204f409a912f0712162c637914323a232fc13182c300a6100ca074c6f84d6345424e40f39bb603cc8588921075a31bc85887430a9e2eca637cadb1e5a172685388b70ffa22d47ff88b30a8616dc1ca8c63093a1c9c71040f392420eb41ca8c6f137e42c485388b3216a150c1ca8c4d1a9631ac633919f0eb61e442e4839b24723184360810101e531be8588921214e22dc3fe88b51ffe22cc2a183ad0b6e31bc56d4f2d8332429c45b87fd0a860e5467b849d02d21c9c79681be98df066485a839518d6319c63187910eb617247b6923918c231743608c6e9e5b01d4a11825905a64dc449e4edd827208ea69ec83d1a7924a66a589289db30e54626927318d138861ca8c4d18c606643ad816912363db40df83e32a0e3172490c3ad1241376e1d69552982b3494a2b807a875b30541d6435185e60d4212fc25f0661182ea3d88b7115622d448185410b3e16dc39795570f4e1ddc0f984650c1533ce7b792aa98a30ea49ef43b1a43224f21d6cc51075a0ec450e4c6da14e150c3aa91e30e4e30da4e6c19913993146aa683ac989f1c9ca254c37916e22ac1b490db0c9e4bc2613c6e91c410dbe1b7946c981f198c6794bfd926e3f5a5f8c39529090d7e1ca835e8f3f0da476c40e58f3e0392286c13f0a192c261118edc940f01ec58449f58eba376a139c24904e517062e08c0e84cf099c14948bd86ce22f24c7c4eb13e9161e2c392d28363330469f878881e7486c07981b10afa117c61343ad875a0b1455f482b82ba05a446c8330875b0eb441548d98e8601ea415c3a9143a2fea1d6c3ad2b7e314441583950752236450e83cd17da30dc03b8bfd0332478c9a683690f4a2fc494092ee875b0eb450348d9943a292a415cf6f075242c44158a1d17fd20ae3c283a9229a486c54180eb214e22e447088b3216a3dd426e898f10564a5462781f506722362628c3a9143a2aca627c7851e5a193c86e498f97da263c03a807f189e19dc6b7498f89ba0ea485388bf0fda22dc3fe8543131e4da40758c51243635f46364f758752429c45b87fd0a86292c52d819904b20b44198815d037e01d449e942d0362486a7b7c7270e86127403d4f6d89be05a448d88a3085206fa5eacb17072a2f527b1c1ab2085262604a89889e7708dc76d4f378e824c5268ec5371a393c4e36094bd10190e3e1258249071d3c2e12489a111ad3c0e00a8d3e9ae31d0c2a78d04997f235c01480f9047641f2487c73b245d02660d391570132243a65ec2691abd32de5ab8173162107e60fc9590980f15346034bb58eaa35c256dc395189929b665f8cb7176a29b456d877319793bde91d8b269de722742b995dc9ddb4b447f587849377032435289ba86bf3bb4546835f151d21d629c88749ddb0d941b58b309c3f13b41ca81691c3d3a969d08e2a99471d8c0d5835896ff0e5452e456f882615142de81a10eaa15bc9084ae584d62dfa2b5c7910ad52b7656e8ae51d491dce20984c30b7215240ca80f124c6328c90887730add334e8ee929519a53a7e2d18e9e80cb019405240699e763dbc37c8f6c80cb019403490129807300c44b4bcfa2c209525e4c53d02d206fa27fc5ad09fd2c265e78395161d29ce5e483951611251e4a38a729dd32d0454f81890e653b862a2913e95eb3b8457a4ee783be052c0fe839b26413b8e98f891a9dc333e41b78cb09dbb155c9444e219b0231aa6f0c121024e38fa50bcde1142e388276cc75523253b2e1ca94b29d870e545914c178746305a71ac83703be3f6243ac5a110e937c67a18e35024637c275cc1731d5f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d8c7738adf01d621449e8408980f6115c2da822b0aba432484a80330aca2ec40198bad0456022404985370b91172e125824515bd17263ad87910066167c4bf80150052172c1cd8ac7271213142e48ba48b9700cc1e482d7171517266ab8ba68b6b01ec29b859f08ae173445b87fd116a3ffc459909500662a8c7b785b50b9226245ce8afb04b2142c19845c98332246c1f18537006616dc3ad8f6d130a2e922dac4570acb00cc5d0445780f614dc019859f05de0e9c2f3838520863d8c2e688b51ffe2b7c22b83a70ec643bc986827b1729115e49c8aa1053e286a20ac189046a3a3a14ec753216a14dc26f859f0b6e1cbcaab921f224e1e443bb81630c66183c436860b0d02234441d85e9053a22a21ffc39b07990fee3bb864f29e90ea60198b9e871f26245674339832a3db2196c033148d097e0198bae83e754244c040cd8eb22312055c49d0e6a3f2445a8fff123605a43c888b911c222dc3fe8807116642d429b84df0b3e16dc436957b006e02ac06687e30fbe409c22b8fcf07de1b0c91c86ff0a2a10c40df416d8f421f1a079c735241903969ed80e5075100ce019832c80fb0e5c535403381e600cc0d381db0b8e05b41c787f11a6211dcaa580b900fa04140f9407d83b600cc079816d0b8e34c423b954b0172069c3f8838f00fa04b62a886e5147e4d9a019c1db1402076c2e380f302da34c423b81a70f360e3c0f6812d0fe200cc36b90d90a3e14b498c85b313aa2732019c1db072a318c0ed85c701e605b469884772a96255c03180331b32069c0968d3b124e147cac781d6806700cc396412d87fe04b40b6879b03da076c1ca91290b6a10542e4825f18ae204c658425f82da03cc2da812d03da1e6c20a85c9118222dc45585c703b6491c698847701d6097c2b28395071e282c36c911922524a9c3a883b709ba3e24795833911220fec4b34339a1fa0ce462643ff825a097c0ed816d0b8e03cc698847701d61e6c0f6838f0fe20f9caa582f71416286420a856525d632049ab412d8066076c1ca826b025a33e41ff818f19610ffe0b680f3072a171c0ed838f1a6211dc096954b0fe227f40d392471416147c3b489cd201904b6096839503b6097c26e803304d614dc2cf85cb116a3ffc3948c68825b0e540ed816d0b8e03cc698847717de0e3c3f8954b025a0ffc2124565872a24ac2b289f68b93097c0ed816d0b8e03cc698847701d600cc1ca8a550aca33a21ffc417020a156c150879b076e069c9239629011e3c2c88c83ff088504b60b683b70f360e540ed80f304be137413585370b3e172c0f69085272222dc455812d076e491c3a88f891e56534466583390fa104b60ed816d0b8e03cc6988477006609ac2da810507ce0bdc1ca80eb034e097c26e85370b3e172c45f87ed17de552c3f883b713fe2954785812d025e05f413180c100ea508c8be80528b6b05b4212ca192a95097e079816d1a621b820bcc17d04bd00ce0bc81db072a55cc5018032872316d441842e982de4aba0bcc7a902db076c1ca89bf0067076c6b6803302f210940b6839703b603cc0d383951c3630ea0b6c1db0b8e044c39690f307360e440758397072a05b461d81db0b8e044c879839b0722040c08280f3034e1fc40f9c551002a252a0b6c39703b60e5461d81db072a51ec45990b5243e360436080f30aa2060408983950e8e51ec45b8861115622cc4458c6118ba271c62f92c30c9e1f4c5f7412b8b3e173445b88ab116a240c2db95570e5e07d40f987a70eee04ac2328983116100ce21280330846076c2cf85b70f221cb43a9947b116622d485a8903243e1eb489395570e5e05b40f987a70c1611943098866806710940bc859f0b8e076c1ca8d1d0b9a22dc45588b5120622cc85a81130b6e1e44396875321e6487c1cd839101d600cc24a87ad09be555c397860b03e61e9c3bb92fb11a221b433f86330d9900ce2cf83951a3a173445990b5243e1d4c3c888b7115622d408985b718c61d1c89395570e5e182c0fa81f30eee23540958465006505e61ca81db125203cc174817914b90ba60ed842501e6069c1ca89290b9233f453b8cf703da087c8608a0d1e0a33545da8cb50fe2448c17480288b9317240ed80f3072a4c8c52e956f141a0e6c66945c983b61eb2212c425065b076c1964425924203cc21285c914ae076c6b64a5781e6069c61090b101e61fc42ae81db034e171c1ca801518c6313429b919f07360e440758a57139a318252bc1db072a318c7e488b51ffe03cc0d384c714ae076c079855d21620e545d98bee94af1c9c61681f5141f0574ab4812a8b93076c1ca85c928fd28061ca8c6313de30ea2e4c0f303b630a41ca85c90a6e318a2e4c0f321621724212855d0b3e076c1ca85cd116642d407987f10b8e069c633801518d61d6c8cf92390736309c1c889cd820a040c4a5ca3f0051248607981db1c5e10962ae8d4b08491f4e16a871688070b6c20147c582c651da3cfc15d074a4fea3a3ca7519b91cb60ed8d728e530e548a88c3a8dc3076c5bf43c7878e0b0a2e4c1db15b51536625881318b513de3758f50875b528c74741dba00a03ca0b2c24b0be609143028747065503e63b0919c81e70e5407981db02ca429c1d6854301f10eb62e383ad01e635aa090cdeb1d9a048471541db81e6076a252c04901c112664e682690f3d11c600a8d068753) (ReplayFast.packedGroup 6 0x1bfc3d288c6807701dc0b2908500f642543cd83ab006600ec62c955705bf0574289403ba12a00ea16ec033175a01ec0198165212a01dc842856505ba0b8c16f41bfaaae1cbc893875502ba0f8c0df877685c72ebca4e955685bf14dc2cf85cd116e22ac0198b9b2aae1cbc893875502ba0f8c1fd42dd80f614dc2cf8033212a173445b88ab174a2ebc112c75529a106fe32791e482cb06fc11281648403137429b859f0b9a22d4441820082cb32642cf807b0a6e00dc2e688b51ffe115c44188b314fa077c26e816518b606848f592f301d6321c7f48c7f0403032435285630401059603d85370b3e173445b88ab05ba059462d875529a231ca16ec03703be01ec29b859f0b9a22cc53e82dd09ba22d45ff88b71106137c2db8c5b034220348f58c73137631fc168811b29da36ec33189a520e60af208dc45901d621849f184b5286a104428b834306763c8c79386f302350b7662d81a12a3108960df807b03be167c29b85cd116a3ffc22b916f116629f485a868301ee2fb2100c5370b3e173445a890301921a943658975157506fe2cf807b0a6e173445a8fff08ae01ec29b803317422ec48cf8b8b01ef0e6c50e407780f614dc01b81bf1f9207cc564859f00f614dc01b85c70066044c11a8fc903e622d47ff80770402089456980f715aa09de1d58990844b425456a916f1595080603d8537006e3f2455981f3916e1ff445a8807116629f40ef8169032a47c4a53957a837f00cc5cf8201212a167c03d85370b8e00cc01b8113046a173445a8fff00ee022403d80330a6e00dc2cf85cd116642d42e38113046a0b441e4839b1762033694a8ba0811300cc5c5403780f6033401b81bf031e299201bc089019a00dc03d80330b3e171c112816f118e18543938309082a07cc8af8ea724063d92112d0950a6e171c538916f14d20e9c3b1893b2a3a08d40d58224837f033401b8a58832f3f2445b88ab116a22cc0ef853722fe276c4ee829c819b03344f7807a819b033403d8037032e06fc0ae88cc84bf33248bf8ca4837f00dc066807b28ce065eacc88c6819b00dc03d80cd02de231c30a831b0612572c1158ecf1d7e013474340cda686425403d8089006e14dc049cc4b22fe30e2044c07b006e00cc4f78b9e806f00dc19a807b0112167c0498fc9116a3ffc0cb8a670a6e03320cbc53708ad024e1968089806e022417193d300f6024c7e488b314fa14dc0cb825f012601ec7e488b51ffe167c0df80f722562b5207bcfc9116a3ffc29b917f01ed097e049807b0a6e167c0df8165993645fc62c409385c64f4c171807b0066167c12f8201012608ac3f8898b02ca0f241cd90f313262f1c3978755013a23340ae871b0c9e0b7c0a694a50525080612f807b00661cbc24e8aa2837f01ec055c53704ed00de0df807b1f9222dc4558089006e02ac100875514c65344aab8a5f02ba477c5254201806e01ec1758a5a837f022401b8a64815702ac7e488b5116e3ffc3fe8a65037e49cc51741bfa25628c2055c5c7006608d429b859f00ee3ffc502407785de0e9c877954f15bd00de055808900ee00da0cbc22b03be080203bc22b00f60c5c7e488b314fa077c03b822b071e316c1d583c905ae05b6019803a80ef0ffc8d84037811202ac16e838f00f60c5c7e488b314fa077c01b816d236231b43aa839b2ba62b543cd807b1f9222dc4558537072a1cbc03b416d80f63f2445a8fff01ef44ac5654037811202ac1c7807b062e3f2445b87fd116a3ffc40388b314fa077c180853709be16dc1ba81a1236247ac5698169093a55ec48d86c5037e065c01b80a70c2e0cec19c95290fb21f6c3f3886501ee05b41f743759f9222d47ff8807116629f40ef84df0b3e16dc1ca8ae7032a1274abd91f112361b143d0803706ea21b442584670fc247b222bc2ef15be0e9c8668d2527a2008c3044317862e08ac2e895d2862f0c5c03d82dd08ae14dc019859f072a262424d875518da2ac41d5879b2ba61cbc2e688b7115601de3bb864f2a9201da24dc07b00660e545f48aaf07561e6c24e95d313a21c9c0c3849f0661115e0198bc5135a2a9a18bc07b0066167c17785370b9a22d47ff8adf15f64f448ac899284032334ae9815d07363fcc18b820088a7010c0208330871f01ec175c5370b3e09de17783a721de3f2445a8fff15be09dc1e540ab811201ec29b82eb071e45fc62b859f0f22077c862839b079a08ac055438f8a6e00cc1c7822b079a0e6c8cf8c57178a1cbc491438f80660e3c55191b7175d0e3e62b8bc520ba2a9a175c3a7079a4dd41e5408980f6022484a8a670b3e14dc1968fc9116a3ffc2e585c722fe296c00a8d5c8113022484a807b05c60bac1e5839b074e14dc2cf85cd116629f485a838f03be456c406868315d10e3e0198cf31545022603d8089212a299c196859f0a6e3f2422b80cda2fe296a044c089019a01ec29b8fc9116608ac2cf8457071e077c22983ff1019114e2cf807b0a6e3f2422b909518b50e3e85a8a7d03be45fc341839b20822fb2066c07b01123f2484a85370b3e115c0668c5722de3262066c07b212a02ac56a8f6f29da0e3a055cfc9116a240c7ff8807116629f40ef853709be167c2db917f0f2226e44db8acb01e621b40ca849d23e255ec48d872b0f4a00dc23380ab23da126c22987e3019a228a22bc8b51ffe22cc53e909505de)) (q (ReplayFast.packedGroup 6 0x1d446ef4513965a1e6c1d58b2900f61cbc463815d0a26141658e8813163514063e4920a893b127456540f98ab203e21ffcbaf07460ffa263c15d1b8512d664a849f81262ec224ecad5231a2a8a24dcc9507462eaa233ccdb080b2f845e1419b83361012210cc551756077c1c38c94882b2ca458e92bd165510168798bc687ff34440b28cc887f70eac3cd802287df077c3a987911fb10f763a9872f255247721ebd41306550f3e2cd8c0a853b098c007854b0b5a115414e43cd8042004c122824908f2038435982bc875339440fa8eba871f12bc258841d20e50dd64a28a3c86a72b841cb8a9e864714ec1914351832a412c64d434f9c1e380c2778ddc8687468c35985af133d0cee078856e86734464920433596e61a945c34333872e30bc5dc432d96022cbc58e94ff15150c5e0ef83872bb50c2685388b70ffa2e7cad68ba085f30e8c58e42eba31a2f920bfc139027e0aec1618937201a2ad4257857d13c9008e0118017001e007c0cf4011853a00440bf42e3872e2ca216fc2dd0a820b640ca881329ba2d3216ecb851692306454d42d9953e305c54742b1a4ee0702151ce8d03ea38a214ed48113c900462d8912f24c24e8c14f801101c20f1c31281fa82ff15442d8912f053a14040bf8fc127e20f1a14ec29d080a012c0fd429d81c20f1c31381fa803b007442840b18162302213bd379057e0b0c14f82a104b6181c475876c8127024c2e3803304ee0a0611a951c84ef0894049c39701ee077c049854315ae0e1c570422585ae24ea0d7c397189503de01b811b02ca03da0b6cc2903024edc1a7945682cb00dc08d818102da06bc16c8c2927a6077c112839b02c908969ef816c835f0bbca77415f8f3606042a895c50662435c0bc83dd107a057c051933f035e0a4a0b6c0370236030c07bc181277e00dc614816c81870b4401b811b01ee030c3cd83ab185200140c0855109ca0f4c044942304b255247ea8745039250ba07bc037023630a40c093bf01ee065e0ef81658b3e0ac464d947b116629f48d88c5a823708940cb811b0066171c0b293d318224f5a112c19703be00cc2e390eb0736273a0cbc5c70066065c11a811b04be2acc2e381df0066167c875839b0792089403a8283037e20ac9e042258b8e00cc9e08037212a1d0c11282771afa06ec76a86bb0f9909de74085431fe60454533918d149d08962cf81bf044a35f435d425f8b8e00cc0cb82350236097c13b816484bf171c0198197046a077c1e6839b21d508966f487a51bc9067e9bc8f16832f046c0ef819f07360eac0cb42018c7a1ef20d7c9d126f200a4827838907160bdc1519308833f067c08d80330b8e06bc1e541fb85760b0c15086b6837f150c0ca95130d3d06be16b93c0833f046c84a93410736066e0ef8197a1d605965e98ad482c71cf4829412b89120714245411b8066171c329951c81e70e9c17783530e864cf46b840c781464cd2047c0c909a6220c2cf808f1206220c2b18905018d030e0c08551230e06ac27294db075e247c1a882791e120cc43a280c281db13444c3937d11ed031e441815d0a020f8ca5f40c38b864edc1d7876b1426247c8c388fd0c9a33d421040ab8a9e06ba047c59f25ed022612c82d100ef057c1e7403ba95a173201bc07b13de00dc047803b011201dc1d5879b0f761b0436b8505188101de03d85370b3e02240ef808f007601dc05580c304be065c2a640c38666312c0ef85370b3e173445b88ab116a22cc4d989af053a3122055c5370b9a22cc85a8a7d101202ac9ef839b101a1a0c65340ab980245bc606408f8076022404780ab188e01ec01b81df040200ec84a874b0a6e167c2e688b7115601dcacc8c4917d630fc463815d018630e40d0822523d652a461e40c3802a26c41d5945d0ed613f417c86db25d62ad4818825d1d222e32055c08f00f614dc2cf803b0b9a22d404488b71156240c45990b50126311c0558c490e5e4bec62540ab80ee0e9c01d803700f6077c10084dd0356125429b859f0b9a22e447088b7116a240c45990b514fa137c2db89b3135e312c61f87910d06116405580eb01de03b40fd926b0a2e1d643ab87ab0186231c7f987a525421c02061c0f302ba1f14140869b120902ae29b859f0b9a22cc0ef85b709be1e44436820109ba22d440380c7216a47ac28a819f033648e434080ab01862152055c537141e233a047c07b0a6e167c01b803b0b9a02240ef88b3111629f404783ab0f36425462084c729aa03c42b8896302563122047cc41188e03d46254089875200ee03b80330b8e00ec0449095210a4f4c16c93c08113167c03d803b0112077c1c785370b9a22cc047916f101a287c5ff408fa16a29f45f693df07361a0c62d4089807601ec2cf80ab00f614dc019856501124f7c1cd919f176100ee03b8165210a42543cd83ab007601ec64b955705be2fea01dc2dd03be01dc0b29085212a1e6c1d587f1006e01ec29b80330b8e1374100931b116e22ac01d81a123d600549e0811b011e06fc07595a918f9046e01b807b0a6e06848f580ed01de137498d88b314fa077c97988b5100e031c45b88ab09be16dc08d95570e5e449c3aa822502c60f5c3bb88a3138a1f0c32887ee823701ec29b81a123d600cc2e380372782077c40684dd263622e447088b70402137c2db8c7118fa321416895490236193c1d286c102ba) (ReplayFast.packedGroup 6 0x1d7412e83170e99019600882d127a603dc052825900ca2904058922902be370a058c67504ed019612c82d10162066c2a585ad053a1ecc5db863f0c860194145419b84b20b440cd8d6f0dba361c90c943b2821066e12c83a502bf4dc41d840b184b20b442a9815f053a468c2d685bf193e02c44f2415f84b20b448d1815f04b20e9433793731f7a07ea0afcd6f01364fec2f5899b12d6370a052c01124520ccc168801127a60294520819b04ee4f7c1cd9427045203dc1a182d10fea1c5c38c86c1057208d40c4874b00f6057c16c8eb10b761e4459a87b103be46344888ca508ca3272199c2d1014a066c175cdbb0e2d09de88a8553234616b48f4871910d636ec342928f1421066e00880a527be0e6c07b82d127a6193c33a819b050e48a403d874b0fea08d413b42d980f633241a98bbd28120d4213bc18905d609dc1a7423583121d2c03d8737040348240d7c30f1d79066e0089229014a198433a801127be0b441e69427045203dc9e9807b0e9606241a1882702ae0b0c15d8707053e0e041bc83df27b61c940cd851f266d066e3a591f514da50940c4815f17523ac20abd57f147502961008011284e08a407b82d127a6066c50e839b035e096c11a854b02ae4b4c052892d1fbe473a11ac07b0e9606243fa85a305b20e5c62483f124121cbc56e94091f6a1be49fa41af943a0e6c0cd8201002203dc16893d3051a4fec14a86dd1b0e192c326858724320b0c0d788270d3201ec1bd8c490b46513465d419b84020044a13822901ee0b449e9864f25aa28741cd823504ba19e431f8641035e01ec16c8397033508d650e820125aa193c0089427045203dc16893d3046a16bc1bd854b06650dee1cd807b0312209c0cdc2eb033631221aaca4d02560e12199c5bf09ca4b3c83187b5285e006461a423585a2500c11a8b8d001a55fc49e42eb8b4633242838cc32a561c6a0afc15f16622a3459f807716620e8c581420180220c5c1008011284e08a407b82d127a601ec3a5818905d6468c3e5928f05b20e5c624872f15ba3ed41f886f307a90bae168820100224fec14a809b23460baa100c01104020c5e2d69114840303dc03d864f00220b449e9942704520b641cb932504023122014d009209e0c5c01442d983121d2c5968b1b0a761ccc16c8a88862f0e2417e8d06814b029481041578a9613942df92cf20c600640ab912124b20a4a175d401078d09de0cd8a80846b500c1e3420180f614ec1ee8c4a835f4b3c83181572025066e57c83dc82bf3ba45c440f780220b4411783d2811302341aa40118be20042033c199213100461688abf0112004484a842100cd0226008806705a200dc01984e50112001412c8c290e8608d46ac92ab06620f241bc837b06fa0f5c15d847f0af2500449e93fb0cee4862047c093185502260088067011242540d74089862e00cc615401185a22afc168893b08da004403382d1011208d41e4839b011e08042338c9517c201dc556408f8236023c62c8aaf2bae2fa2047c5411182066c0af8aa2811311b40088067143a023c1008067002211b450e9427011e0e6c12c85ab05a202241e68a4101ee0604a1183290e4e1cf41bc82bd05761a6435993f50af22a1c51382eb127a50849ed86d5221a067e20e8fee81ef131c0cf40898022096400282d101ee13942a88181284602243a28fd5011a072492c942f1a6503de008825900ce0b4413b819f0bd61e7a047c39b04b20014168803701ee13942a8818101120ca41bc837b06fa0af415d869908fe023c62c8be907d62f6217ccbe117c90bae5f38d0b07a2343a13bcdc302ba067c100ccd905d634420cfc07b24b63252047c541118243cc45a8a49011e2f72008c5f10021065e6a68276818f16ac0b7873709e901de94a891311561ff44238498804f2eec8798bbc8023004403382d1157e0f2c199839b032e30aa008c0672a6a0b4401b803307a6534c1d583fb046a15449bc84e50f36170c008825d04b601dc06380270b0207bc6d1819f011a06a41498073040214ca03bc55109ca0be403b8665004d0be69bc85c30b0207bc6d1819f1f3e08063b29119054230c2013c389004e0e2c15093790b8644643de82010c92191c6ef829284030e2c1c493791a0e403417e819f03525072063c5c3285e19e4298820080ef0e2403b8027804e180c17f407787160a841c493790b86181c88c82fd1f3e067a008c5510f36170c00885b100ee031c14693e90529031e2a884e525aa1ed4a1781c721a901de05184fb052a24f43a48f9e80cf0b4403b80c704b20be43398d831ade0a3403383912386288c6ec439185a219cc38b42f98be22ca417c80c70b3a0b4459693610a822c741b1c15f15150be62828b29200a2cbc16ecb2d21e60be458040c780ee31442828077018e303c16886732b764f7c49d8d8307364fec11a92b307221d443ae8b2905ba440c29f8b2085bb290c4bc8b1716d203942ba8b7a818f17c4282807705a2144c5a48b11170a2e0c59e90f50746305c16e8363122615144238b6522a619d406345138a0a2cb458e859d102615045a0916f16051416a698076882b0cc40ac832a82bf1d5445b9331186d01de2f8962d160201dc5978415146501de84a82d107a608d45968513165213943cd83ab0b860b442a0947b116e22ac282954904b2057c0c0864f00ee1c9c3bb92c91faa))) (q (q (ReplayFast.packedGroup 6 0x55e58c8157163205b4ade839527822fba0bfc1a107460fba0b6cb19072a2fbc008869c82cb1c9c3d28ac482af00cc34e4153887241b2045c2c50116023a08dcce7072a2dba079c39516d5033626284d118e9030e1248ac081573d6c7b08fb30dfa3eaa049c0931e9a3d5c3768f588127024c37b86f11eb9024e27b8f4e811f367c37a86fb1f5d022e37986fd1f4500de01b8117023e38ea01bce6b024a3852008c08b006e0042045c08b03b60042045d3430116171c140408b82da0044002949280232c64002c011044a0014045808f036e004416b93d32c5a024c64a82f90156126c20240ab8f22046c9054093ac5a004416b93d30116023c0db815701550016002809300220b5c12c867305d5022e045808fac5a024c00280c3011e00dc3a192aa8187004416b893b0126004416b93d302ae030c066825f01e6080455140f384be024c18081b7155e2f142a183ff233d033616e80c3893e2cba049c093036e311404981b705c5024e049803302ae097c5cf83970127004400284e1011f004416b893b02ae11b419640058022561400240779ffe201cabd94bb1235009e0ef92751f8d001600894270462023c5d59427002208c40478c9100ee077c0498027284e0044118808f212a00142d581650f22030c63c80f3019a01ec3638c8309be1282066c3a705de4334877913d149a53f42564093a84e004411880772a6a023e0138077006e425400894270456024c0a9808f01e6059485388b3216a004416b80cc82cb01dc01390950022509c11582310969023e03b8027212a0044a13822b011d054e03b8027212a0044a13822b0335022e008942704622ca2002c01105ae24ec0139095284e0014045801104621082061c1df018502ae0558aac8187234c62a40ab95c6463457f4005811602ac00880db284e08ac013803709ca153c3a195f30b621cfc0a9800500220b5c23c825928223564a8782bb183a0e0a045c011284e08c4594859d0022509c0b280ab05ae036c23c822b004e10ec545854328e222d47ff825928220aec356829f01160cac56f88d88117096417b82f50116540a055c077284e02ac00882312a6902ae0139427002208ac0b28077006e16c40bf819b2be6036c16b81fb074e02ac393873901861a640cb41fb802208ac04983088337024c551417f87ea314a03bc011284e08c459481650022509c1158a8b00220b5c49d8b0100ee2cba0b2d095004d030e2cf80110456024c06187910f4e242c45d90a7155651c2066c3cb073603320afc59f1a71046e48b88151f8e2eaa061c09317ad01dea7f8b1c804f055c03b815f0186009c00882d702ca01ecb1581fb02360f2c49d854318b20e6c8cf915b17d1059603b815f018613b401b81b70237004416b8be51a2224ec5f04077836e004416b83cb074e004416b80c307960e6c013815f002254c416b849d023605948798077178505965f38c6d178d046e08d8fc710222f843dc8cda82bf2cb4008819b02be030c013801105ae2e14a9883cb0f222a6c1cd8501074e2d220afc0c3004e004416b83cb07360044a9883a7160243cc5a6817f153d030e0b28027036e057c06181b71925030e0618bae83f72bf40618aae82cb05941d78a1c82cb059401381fb002a0eac3cd89d100220b5c1fd937904b2022c6b7828b0c9e09a411481b718a908a686d8d1311f60b9c400897129dd07ee0db801105ae0f4c1158ad082cb009c0db815f03f6059400882d7040331b45d041fb804e06dc0af801105ae0f4c115811b154506de008819b846236120afcb2d02be2ca20bfc5410f72204445b94732361057e2a0801105ae16740af83d328f622cc45a8a7d1ffe0ebc2f3802700220b5c8888f1d21de4334986945d08ae0964a288c1503ba16440c8852f04e2403403d873d12b207f40bf80eb13d9057e0ab947b004e2c742a0801105ae0d8a0abd5310021009e00882d707960e6c1e982310456057c236802703362cfa013c39b004e2ee41d38c2e804f055c8ad802683372c0c59e89a71681057e00882d707a608c4115815f08da0e5c00882d717062e2458a8a9d29fe24ec5a5415f88da0e5c00882d707960e6c1e9823104561cc40af893b05bd057e5898b1712462c420abc25f154903de9a48a4505850296408917480cb04a462792ae803b17dc331876126b100462f8801105a201941e98555045e007412c801f0896155400f93fb0cee57ec0ab819a803f198ca8b401d8022019416883d3045e155460780a5003a19ccafd8a41274e02c46a48d03125a09d4133401d802248a4168801100ca303c0af855507a608bc05293d30452007400f819b04ba02c413d82871dda062403d83bd03f603dc15f89a527e22c6c3a68eb107520fc41a781b709de387474c80a914a103de168801127a601941e9822f04520f2c052807b02be155400e801f181e066c12e80b104f6062477681fb040211e480482a11a7e431c58d87251d621c9c59a80f7231a0dcc56b42018aaa02c414384791dda062400e862d06f21e1c15f875d218e269434482ff163606dc4778eb109de12c453d8eb683f71cdc100862d06065064753419ba7f619b40fd401f981e55fc0ab85792a72097412d82ad209e4024070838d003e18b417f875d0f0d057e00895fb00c903de5de837315c102c64f5878a814b00440328c0f05a219dc97c93fb0f0a) (ReplayFast.packedGroup 6 0xb6c4298553202e4b04a228621069e197c09b805105862694ad2413780521e541dd412b8b9a0264461812b0aa6105ca22804b23464d4ca2c81350d7d04ae2e6809911860ef409b85af08b204ac02580db1356403c0e9892f0465074e2e6809908b2520c2d7812b0d7e21a414741378b9a026446181c5202e192c05c80eb077a16fc12480e720b604d407f91f70d7e04dc95c81d90e2612ac06c831505f213ac1148557034a1fc42eb81d30a661d2c2bf891d0c620eac29542299d3e13c20ecc5cd013202e482d80d9115a173404c80b920b604d435f91f701fe230c0e290170c9603ac11486330b2e13c42ab81a503b113c61ca83bd0c563abc0ca808504062dc45b38ae5101e151c1f28fff1dbe1e9427846338b9a026405c905b026a405c8fb86bf0c66175a2e6c395202e17345974637832a1524ab291748b9317246e945cda02e026432585cd05aa18dc20b839516422cb48ee89111ffe48a41a18b27084e2c8a325c3951d122cba2e6d1f30afa18dc8fb8771083e14b404c83bd202e1ba4959823312f619ccae783bb286a0abc0e285cc8c83096c1614637895e15f431b85d48c7f2a341168a348c6f12bc2be91f30132405c2a586338aae054e1ca8153151518ae6ca8a88842b01fc26783e5244238220a9c395165a2cbc593922b1601026604c91f30afa4e6c1de8393044a25ec2254099a02e054c2ab8223034e581c10a85d70d7e16048d68e8b0736088c2ab8395049245ec1bc8b27072a40040d38323169a0d9c55b86c902ba026469a432390ee496a0a9c395165a405c1918ca102a60ea61ca8b27165e2c741cf959482a70e542d6854b165e2a2c0a98b1c8647405c124914101720414191946b06a20d563a283a886470ecc1ca83bd291a3b2c315875307260c8c36482250d820f8c177912f149a0d5496295e08c573b2c1ca8a9f06de44745a0861782ba00422e0cd9318fd0d861b085c08c2b1cf483d460f9f123e1470089411c85144e28988168c1712cc258851d266d182691481888c0f02bc0368bc08c070be41c645f78bee267470445f7933a371a061c63d0185004617780108be333440198b4286d70e541b6836b153917a62f486f50df63eda2f4cfa70dde3eaa2f3cc6b189a46345d145cd9e1e17347c545d185a226522e6cf290c6e390a2e5c55d031511ae09280350c3611ac12982cf10420e543f280028b93047c08c8dca86c304741b045c1aa1a049c70945b59a323efa2c3c82304e915d67638e25022e39622b8c395169915be1ca8b668acb10448e54563a3ee3da433c424f8062093a1b0c99d2a1a045471b435f86be2a445998361168515366578af2812704d409e819a811f1c149be82ec8117024c04586f9011d144e5ad829d16b9143e0ca90988a0f427c42445058a9e3022280d0cd053e0c2227dc0051aed0046a77801081ef03dc00844f796be004200ac015002113d6a728010805300a400843cd879a0042072c0e500210f5e1eb801089df18ac0084343868600421e3c3c70021138e69d80108807100c008402380460042270cd3d0021131e6af801088e311c400844b597c60042250cd250021112e225801084e709cc00843a7874e00421d1c3a30021127ea28801087230e44008449d980a004224dc86300211266a11801088ff209400843a5874a00421b9c373002111e63e0801088db1ae40084467a3be004222bd30300210c5618a801088771ab400842b98572004212dc25b0021098e1318010855b0ab400842b38566004215bc2b70021037606e8010855f0abc00842a7854e0042155c2ab00210aa6154801085430a8400840d781ae004212cc259002110e6355801085b70b6c00842d585aa0042210c6b300210b0e1618010880b1ad400843ff8d620042132c26500210aee15d801085a70b4c00840d581aa004206cc0d900210a7e14f801087f72bec00843f189c6229a1f7cfff1dc5036e06d801083d707ac5e043eb816608ba1efc6670549030e34882a4802b00540614029802a00a2072c01501c90f5e00a8e9087ab00549ab4339802a0ce2096c01502590f4e00a8f0a836300540d84099802a02621e8c0151ca90f2e00a8de6879300545ef43b9802a37321d8c0151b910ebe00a8c128757005464543a9802a323a139c01504e50e9e00a8bda8747005455a4391802a2b0a1c1c0150b810df600a90c686f700542874373802a4f6a1b1c01519650d7600a92ac86a700548234351802a54921a7c01529d50cce00a90f8865b0054a2a4317802a1aba18ac01525350c2600a88ea84c300541304303802a34da17cc015209d0bae00a935485c7005498442df802a4baa16ec01511c50b6600a90d085af005436742d1802a4462160c01520110afe00a88d6857b005480542a5802a181a118c23107a50a762d1944c8503065ca4f82a484ef2f2c1ca8b0a84d31894a8f40879e360c547d640258aba1e2200dc0250026008400d8935010e502c4bb42678ed6091c12583b903660d7212fc25d072a257212ec005137d08d623c8010845f0af4008422b8bd64d12114c01504922682112cd751635001600280108403487c0fdd09d084d076e03b880e836f1e444f4419b857e00420cbc2c1002105b67b8830f1d5105961cd95c682af05943d340118d3a2c640198b8b16320e545f7801117da2c640ef839517de055c84a838717fd)) (q (ReplayFast.packedGroup 6 0x4640b084b72bc23e247c985ff019505863d485552452046433882db08061c5c21c86e70c8e27244654061872a04640308e2724523abc11385dd0a42551486081e72bc205820f3d45b251e4ae420385ed050105861138ee480c30584745806107421ea41ca95ab094e48a40f3863f06d636320f3d2292b560e5454c8205040505861ca8e8b00c228ac1348e8b00c20e545158557023228f41d083bd0dd2514c48988ab02c216b483d8181222a1c9c47a8947230e15143bd8a3682c3054453040618ea60e8435188f111ca193c1b881950ff24c1c1518075114a0b1491485bb072a1c5c360955d1226245c40a863729f245d420883d900c210ac0f3902d12d205845b141178946045c43a42a3832a0e843519078853b15fc1f041518f22477448889150fd6244c7ff87530602155c0dc85bb072a0ef426f853b031a1cbcaca829d07ba1194213945f02ba0f0c353815107da11a423781710fee22bc32d86350a2e0644ab181d7045a01d40988467128d09a62ab81b9072a0e4c31f8a3502e6310c58185d71676069c2c08323073646b2102c6170319080e650959483f70e545b8853b07262cdc3d4855703f6088c58583a128a6170448883671ffe12845a241fb831a05741ca83bd02e6423c13b8b45034e0e7c19141c3872a0464591418da4b60efc60f417f872a2c940bf8b2c82330b5408c417f96422cbc545914108261d4c45e8b1c82333f7c08c854b0685059e089951a82cb15bc670412b8a8a405208ccfdf0232147c2d78005248e074a08cc5af222a48a423c87f508d9041607180052452026408291f70aaa57ec1118189023214b420b80cb0256059c20b8eb702ca0e5c51c4165872e2d442678b4e825706245998a6b195a32ac65483451c3e133c755411981c604148fb91f30afa15ec2aa85bf049212bc106853309360d8a082c0e3000a48a404c883f031205543a58bf9020a059c75e41059666387c75e4037806e38cc73381191e790396082835081c7038c2d7800503a5038e04c800501c6318c04c8005163e02640028ba30b5a405c04c800501ca155c635918d189a06ac486947f03023234498801481c7001404c812b01c62e5c63440e3800a026462f812b000a038c04c9017049205945ea8b5d14ee33f467181df019247cc973857d196a4e6c91a8785244a0b620b2c005013229740028099174604ac27680e5000a038c04c901718d22c7c62e80c9099e0f948b683bb106e3e0c95c8e3e825703940028099202e31ac3a9879114ba2e8c0958b1f032206ac71a412b8f2216ec397853b0ee213b462f8b1f072e05fc0ef8225189a11947fb82ef101e24440ae932902ca1a0a072c099000a08cc8fb86bf01c6039452e41078afa52c2072c2d501ca02e4a419429098e1d2c5fc8ea081cb2554887857501ca38440928e5681cb047c18f40e3800a038c385860b03a602e42be926881c7405c07180e501724eb41e389a504d103960728203095d039607180e50a3a1774119852f078e003c161910d008e075a072d017134a182a071c0e30172041c03580e481c7038c04c8675050e0964095815380fa04de1b08e090bee1722095cb51169e28e41b094cc81cb038c04c9017049202e4083942900de489485586610ce6096407281370a96155c095874b031a08cc6848b32826f13a4083806f275a50a431185bf07961c7c1bd872312c20eec0c6912f03ae08cc2eb412b8a96155c3a5818d17f208cc1514099877a02640a9813703a607ec0e185cd013202e40a98137020e01aca4193ad285204ac80b864b077a09242be91f50e160f1c3118db5288a0d3c17e83bb06f20eac1ac41fb8386173404c80b902a604dc083806f244a4eb447794290256405c32583bd0b7e092496083090af615f42bf85810b5a4e6c20481fb23ee15541198719079645b4153875d06c614ac31882d905fd07ee1a785ad25820e5480b837503f62dc41028b6683f70e541de817317aa09dc5878a7303f64772102c4cf04090dd696087190176183a1a7c39506e90c262e680b90132054c09b94292582070c9d6812b202e192c1ca85bf04920b541e387130daa12a407284e90b2628cc17ec3951be2378459094cd1645070e2e680b90132054c09b9483077a50a415582af038609a693482038afa074e2ea855f0bb5070e80b89a5051d054e0958459093904de16d81d3026e48a47f5812b202e026432585cd01d60924ad581c30272054c8f986670cba0d8c2be858104061a2c15789a506e612b4297826903120b64660426980a60d74114c2fd02b5080e33385551fd604ac16187150d220f241ca894507262cda0a9d0170132054a0e1d1f70385074e91481d283b30be419641d385b6074c157871883a7074c09580990b9a02e412482a103b2080c2ee41c3872a0ef40e1862b0a92151c5b3420385b60b0c1de90170b7e04e4116815323e60e9c38b857b0afe16043c186d509560b64299860904d2014c184852a83b304ac16d85cd03a604dc80b80990c9603ac2df86e90a3214d42aa85570386174c38b84a90b263d147878f891c8611ac7c241c3872a0ef40a7862b00ea3abc0ca8fdd04062dc45b38ae510220f943fe8ec50786070a0e9c137025620f416d81d30586152ca2d41d3826e20f409582db09c20b0ca2d85ad13c504de2e680ff025602e404c83bd049204dc09c8f68826f) (q (ReplayFast.packedGroup 6 0x24040ab432f9cf202ec77543278e961554058432199820a9218fcf81063a3a9a026c3210099016e50b831e805f00bc02d4323826a035406c83b0863f1d2c5178a6f1afe2982184c71309f50c1e0028e44860b2a440198af286073194171c033163d0a4e04e910c84f309ac5a3423181b2190208bc4bd022d084e2f48f5f1ec21bb47aa420f8e4e12620ffc0c90b52210c2b383e51de5071e1228249045d064608c896482a73bec3d28ef5038a498428141178b52032467f8cc502ba220468640cb9d2e0ca4112407d8ec6031a03dc031060d01c616887b6803f42542aa875f022e01c44f8830504be007c0ff929d0db2419436d82d900f63f7c2e186930f160b7c0b291470c9e19dc4fa80cb23ee054c2998411044a3a5c4d18fbd05c6064403e8a3883233a5c0ae839716b22d3c5a8881709aa428a0a9c191038e3a5c112401f86121d7c4f88071022e155412f81ff253a08ac4e191f7229602ec2e183952ae6349c11988310f16007c4c7828501860b940cb815303520f5c53d8e7a82a7155412f8071022e27c40ff929d2ae608cc3af878b138608ac061912902a641949488781053a17520ffc75f0f2e1e64781878a82a70a243c5411780e2419412f89f10ebe155403d91f30afe16042d785ad22964a7408b873b0e820b7c0a9862d0f16378c1c64153858608bc05983791f7a0ca208bc5550ebe07fc13c91f30b5a01ec2bf929d022e452c2bd909500e227c42e1820f033640341098231072a054a13cc2870f1501f61ca807c846342541258393163d084e25580b90425083e8f985ad00e207fc832862d0afe16044d5838c83ff01ec8f9857f253a16b42aa81170b5e01c4161822f016644342bc912904ea0a2a0c8d58d041e08ca063c5550f1501ee2aa89f104f101c61699229046255cc894825f063e15542ea857f253a1b6c83286d905b215ec8fb89f11fbe27cc169875f0d26547c14e807b058602cc71e807080f7419412f831f0aaa17542bf929d0db61b6416c875f0f1656ac2cb857b13e23f7c4f982d30e4e170c94780e7050e51140a484ab0a66064403d835f04963bdc1498a9080f70c7cad5825f0aaa17542bf929d0db6419436c82d903120c0c1cd89f11fbe27cc1ca807b17a2281c446887d1c3e3ab203dc39525c6203c7ff807b03fe503203dc39500f62bac0638ad8863f15544f88fdf13e60b4c832825f0ebe0c7caa08581132a270c115878b1bae030c117862d05790c7e3cd8309072a15544f88fdf13e60b4c8328727253a270c115874d063e09dc5548bd1179a281c446844f097605a429e8c231d66030419382c2863f0e54181839b159a3f1c0ff8c628607097c18143098aaa27c47ef89f3164635dc35294871f4d0b8e1ca894285270e544a28a9484f71a44342822e84f33f7c4f9418b9a4e0e546c4418780c62f02048c1ab25220bbc8bc8279194501460468bc0803b148c28c801d050a0a0c224401d803a001413d830900a21394947862f048a13a4275852504b21d3483080910526139c0c3831f17f2362c6df8d9b1b5a1bec33a8af481231624275857b01220f5c247401d800a09ec184805109ca4a3c31782450b1213a4275857b0a32103c12c84f508760e8c3a682e3003a0a4c051818b063e2fe46c58db91b3636b437e8af484f7148c28c827b04f2112218fd469063e356c1878d9a863f0c4418e8d528613148c28c8443050e110203dc07b15e20e5454c4305850a1e2a17fc281082a05645c7822485fb0cbc1828224854f0604af4428186620a02151ce651cc61bc47304281904e0892134c32b0449092ea348b3283b7077c0ed8fc6844b00141124215a2823b74854420585a613da069c11301a507ee3258b1e83cf130c19d41c3807a52220bfc2470c0d030e12480c282cb092c39082a482c317bc1e44151a6f211c208bc6451ba1043669684fa81f30e54545810d0aaa03e40308117072a2c841ca8527127e2c7208bc1c302a203e40308395164a2c84593807f022d05461ca811916460e5407c8b2102320e5403080f90132059408691f702260ef403f84cf02c2382454283c32afe47f42848f55128a1c24305410d81f201841ca8119021a02640a8816595322a5454983e5099e34847c980c128b607ea0b0c4cf1ef1054607c8061077a04640e1815115ca08540b24151838603e41ca875306e20584590410d81f201841ca8119021a0544591839516421ea403f91b51d5e079c57284a301d605fa0f3c3950ea60dc40b0ca7f164d054654c8a9515262a741f2853902c2109a086c0f9072a04645b08b7516d62a5c5bc875306e229fa07cc39501f22c941de806102263da408681e7046504365cb8393021a3da411180f9072a1ba45fb8b7516f22c3459c83a102a107ee9478196821b44542cb811918ee2e5c0fd40f99ed2018408c80f904460e5424a811301a604341348e7a81f304640309115077a044c7b48233040a15ec1ca85bf0502083c1d98b1d072a2a2c1c987a9072a0ef41b283a9044a2cb407c844a85030e547c48269897a2c8a102c395077a0e6c1cf8b1d072644bc177822484070f047aa41e7a22a15f47f180990b0215fc7b482110715058644e9499113a221c44b888b07ca16847f88115138d01861ca8a3300c2155499c85d502c202642c0857f0f520ef41c98d47044905863d493390c9648a42aa8395077a) (ReplayFast.packedGroup 6 0x18742ea851d0aae489402d8063027248643308287018d05867c2842f1f11031e14081650195016e00280370e0e175428e84ad0b22163c2ab91f302325694914945b0c161c349bc838b07120714157901d05fe031c01b85d50a3a0abc38384ad0b1e182c3868dc1020a11b402d40c783a60d74029860905de016e541828a806f001401b87090c16417c021813d017649842ea81d30a3a0824256858f0715010e2ee85db0a3a21ca01bc037052a010c2c0857f006e4d2c06387170daa1a1408c8629055e1af415280052452405c05f82bd107e37041d982f7009a0dec1128397026e0d7c10891f700b5010e00280372696031c38b90170baa058402182af03920eec0c382fb2829072602185db018e00dc6e0821106f60ae409b4187800a1c5c2ea851d0bb64d2c80b879d030e074c05f859103de12bc12d835c830f1e7480b81191b820844105837b030e04da021c03702321c5c2ea851d2696058428c85db018e16fc14781c9038a0dfc1c08f9d0292010a0e4d01702320aec72984af0b1e16440c3c0bf228237041b141618daa0dca063c7170daa031c9bc8372818f00dc9608717018e0584930912f038a038c15782fb02924a9c14741618b0215fc27490170b7e058481c816d042e174c299875d0ece061c1c4416d8a4208342ee41618b0215f435440c78e2e1a142ed85d50a3a14840638161247e12ba0b0c6050bde04642c182090659041e26781fe818f00142ea851d09d218142f78119006e1c5c36a85bf03a60b04063859103de12bc1ae8107070a0bec1024107855e0a52063cf9d071607140a440bf800a0e341c582fb077502c617b860280fb04cc09f8e84806f00dc1ff82b900f900de05883ff006e0b5411a87170daa0b04021c2bb0e2e0414071846d1b7500de00283ff023248a443580b1202e16fc1228283055e1c5c36a837309d200dc2ab883f291e17540e481cb008640e46ef82590eba1d9c0c3876f044a0eec1d4816c808716042be8043048a02fc257841f04522f0201bc005008648a41bd924d04b200dc1128327072e13f41af40b187fe56ac9148699202e031c14187170d0a02c407c8e9c81631c5c36a86c11b8256ac12282a5245201d480b82e30aaa058405840c7a45204644358dc12b56121c03a8699202e041c09c81450c1608d415d86c101320b8c1d380c685e700141cb8a9085c700140aa847905c60bcc5ea42e385c60bce3a9872f0b461e446d5923885c700145ae8af7032a46ea083c4a308c901f603e8133027e177408385da80fb48a408c886b08720adc38b86d509c6523c1e6850d1b760b8c15280cb00fa0bcc97644e3a4520464435957e808f17ac2f686e72452046402386310096102420b85531fda4e8490240478e1608bc13480b324520a0408c80471f7a56ac28544e1a25a3eb2096c1a90259131e8938154897f0014630401d89ca00743fa409f813e119225bc2d91a0912a62228464894f00142f343df85b21e1448783de89473bc4777842d1dc912863b581b32321028e0518464893b2ae406f44799d1608ea23bc6e31f5511c68d2846488db07b41d990ca872333143f4437588b20d5e96284648647032466283e511023fc2042c00501090c1612c829483230014650819085c70a540e58280832317c41b4830481fb0b6c38a40df81fa037c20182e31c4e44a400280fd01be100c1718391072a29e42328a8b163a01fc98b906f164e35dc2d6819085c7491c0028a5d14f2007c1db81ed0a6214943b5921b01d608ec58f80050f3611946268e95159a3c842b087ff18c21fac4ec924b18bd08ee0028c688433136ca0b40fd81be00141ab8e0481bf037c63d800501be00cc58f800500660edc7f08d970d8211941c8947b117223848b88d7681bf037c00282e281bf0c8c00283950726092c2e3879b076e552c1f393790f7a037c15089d113f20bdc28f85310ed20b441b9821904ca03f41ea8a3f04750c8e36986d7076e4de410cc005072a0e4c125954b07ce0bdc00a8265076e28943cd81ed272227442e38373043203f41ba84e281fb0b6c07e83150585086600283b703da11dc10c82db06460b0a1c8d5731d1509ce23582ef0702243c1c8827288d7140482144698a7a168c25044659d061192233c5bd1f8e076c40787a1131911960028c5c8407080c7c443bf8a8216741df908c869f001411d42dd85ba0d3a1f8c5ab1102225c1f841ff82d207fa18fc4110e9d0c0e0028302863b059415e40b1850e02c2188c005022608ec09041af863e0c440d7416d82da0c4418e8ea2869f0d3c33992a4869f51ac2ac855d0a9e007c11291290f36306c002846708ca337c1a78aea88cf00142a64465800a318c00283971522001439b8abd226a12fc667442b800a3132213c3b120664a1a207c1a502ee075a201c0051c090fb674e83a121e50f860028b1e8677282c1db833b2a950f660fa84f2861340340cb408b81160c221e5c7850f161d8416c43c99c9e39fc08a8e0c877b3c0c1be802487631164a8243ab84d6169438d43a987360e121bdce27000a29721bace7300c6255c0cb436b85420d641f340518fe201421b1c57923850d862118d4086b3187c0b24351990612ec63c410fa346033cafd8243021d09a65c78268869f2af466541878c8a506a01fc03f015e061a1a2c6fb1d990d0e01a85b486771a4419c415791b6))))) (q (q (q (ReplayFast.packedGroup 6 0x1192066c0cd06a1062e17d839516ed05b68d1846482b70b0c3128128828f051c516837a826f069c09b414b87863b4a0a0c1690a1d04de0d681ea826b0c6c2fc4133a0521192094c2c3280a0aea084c41708c90416327865724f6119207ec64f0cae3a4c23240e7872e0892071c55308c9038688a8464817f13341ab409b80c601140144099864e0e5458640858b8e461c0ae81812aae015a017c3470c1a00ba03ec75f0db21b6c16c81b080932a541ca82e2808f2dec1ca835c80873b0c0ff40378232405c01b8043008e01241bd809b01320b6c161813300fa04fc36091f708f20214257857d0401021623c86bf1b82105c232808504ee13dc5038109031604a204dc22f0282065a024c04908ca044c0238043006e046404d80be8093044c0238043006e04640248097017f0b541e340498846044cabf82d50585011e07e84652452012404c8043006e405c08c80470a6a15542ab82d508f2055416180c1026e193c071837b1b8202fc07040e382aa11e409a80bf9d3e02fa070c20d053a31fc27b816907ca210205fc72f0ea6039a023c2d50092038401b804305861b440598047095614bc07e84650daa48a404c8249202e04642ea87190afe160432780bf06f604140718fbd13be486c1cd837905fa0b6423c81550a8a0f7409a40bf806e1c6402480e100860b0c368841f0a5e1b5491480990492405c08c8dc1062a56ac0a589d105ea0e6c0b5815b07be057405f815482970894304815b06b2209a023c043006e0b5416180470baa17742be92a2808f00dc02182d505860464024901701c21b5414f8fbd01c6041436885bf0baa177438c857b0afa12bc0b682110a6644bc11e8359008e030a07ec0e12452010c01b8119082e154ca22920512a6012c16140e1a4520124021811901c2041407e91f3029611942a99445214a19a46198dc28297012407e922923e6026407080e30a02055423c837b006e405c08c81350ea63a7c397814b01cd03f602480e101c604141bd92290132092401b9017023215f42c084ad09624b1428e852f083e02e423280fd23ee08ec10b839b0336277ca6181d382fa2f020cdc54502aa04d41ee814b8c9e0b543894135841a0a740838c7e81fb15f496284650b2e15fc02480e101c604149148099006e405c08c82230e1e193c339815508f21cbc0aa847901ce11b41fd40e7a5b21c6c1f282e302d208a2070c03701f902fe23c925b041a0a7463f846709ed016e33e85e28093010c01b82d5045d010e16a8043009200dc0a5819a8087012402185ad006e56acae782e10336026402d4049a02e01240898dc1017e04d48fb8479010a13dc03081d304b230aa05fc0490232039c16d80430afa12c43688dc1273616042bf8245006e405c05f87188093010c08c80e7009215f407082b3015e12c43688503008615f49cd85810afe091401b90170e3220fc05fc623017d140e02185ad006e4dcc38c867304b208943a581ae8a03088c9d942019b821afc8f0808508ca09dc27b8201140d062e84e921e800b00140c54215800a0852125c005049509de00282768237001408d41fb800a07ea27ec0051e7513de0028bd489eb001465b41f9800a07e2278c005184d139e0028d268213001408444e3800a2fca252c0050bfd121e00289e6887300146a343fb800a4daa1e6c005106d08e60028238877700144e043a9800a26f211bc005046d08ce0028232874f00144a44389800a33521c2c00519d50e060028ce486df00146664363800a2d4a1afc00519d90d760028cf0865b00145774327800a2f3217dc00519dd0bce0028af085c70014576429d800a2bda118c00516ad08a60028b50841b00145ae4205800a30ea0ffc00518bd07be0028c6483b3001456641d3800a2c1a0e4c005177d06260028ba2830f0014554416b800a0eea0b2c00518d5010e0218137806e031e16a871880b7096402d40438232010c063845f02ca0dec1438285094a04da0b2c043018e11742c8858f0232188c12290171b8205ac17082870292039c05fc0bf0549031e43f84ae8087188c12280370232010c368870b0b06031c07f823103b1031e02185d50aae176c08c86d50da2188c2df80050b06091411982090665010e06380430297096408240c7818e00dc142819a818f010c08c804926a1010e01b80430e29016e23c822502aa0dbc1794043827a176a01bc005006e1c1c021805b202e182c10880c7029648a43a583bb09fa097c330837282970014063805b006e1c1c021860b0422405c1dd839b023248a434c82ef02ca12b42be858f0b2217541c685350132001417780eb0022057423c81550a2634a40a54165800a016c01b87070086182c108901707760bbc063839b2b4a119407592290d3214742ea8597053a11e404c85450a260e94135815d02970fec44b8a7d0296496c5ea40c78ce600da02dc25f02ca016c06380370e0e15f4256841f27360464ad2922928b6182c30e9261038a0abc05c80530051059601b870700b615f4256852d273616042bf861d030e56ac0b28608830f016c2c0857f030e20fc071838a830f00dc383805b0afa12b4296939b0b0215fc914861d031205961c5868b030e0594897418799820052063c0370e0e15f4256841f0086569430592290272031c0e59218818f0a1c1408673050e4074065405b806e1c1c02195a50c16) (ReplayFast.packedGroup 6 0x1601e8eef000a3b3406684fb075a031c09080f3006302840a74005806247dc201800500af025401e80311dde137426984fb074e031c0ff4005812a00c401e835d23ee3bbc17084fb0806131426881ff01b638ac1f0803303ea06b42248109000a04ec02b846507dd0256018803d23ee3bbc04a84fb074e031c3e7840305c2134c02140959dde03342748094819b00f401883470479025601891f7080500f601891f71dde00f427d84d7080500f601e803123ee3bbc210809505c213642014095ab9a00c201ec03123ee3bbc17a82e1093619cc04a84a28063061401884fb1dde0334766849b075a085c760811f1dea108407980951dca186c01e87cf059d025620580d90129085e7668eef050e096c6f58127085e053c77280db0815047e0668699038e061401884fb075a198424d8ecd1dde093411782c3023e3b94129881b106a0b2c76b411f816635946b18eef00960fec20585b101b611f4093811f1bd639742c9809a818f031c27d4185806213ec0c280c78842031a0c2c03109f63bbc0668ecd099e0ffc0798121029e025425180a082433bbc76680f309f6133c1ff82b901b2048405082948243102c25140f3824e047c0928deb1d4a3972066c433006311e477780f30062061410b403188f212b425f86e900624e7caad8689019900c623c84ad1dde118c0188ecd0dea3be431e825d09e23b042498ee5090a0df409044f1850e0ae4090403188c6140c2788ee5050a0a247608deb1dae0c34018450389b60b4a278c4851c560df46f5812305a512b60798eef047a061616984dd080503360c2847901e61ba477780cd280212b412e810889d3137416941218242053a25fc61d0c3e12fa12ec47901e61ba477784db09ae13349bd811b0c3a18841ef8ef481e73bbc35f85db0bba15f42d7851d01c6195c26084cd1de203cc63b84ad0e5e18f477d861f04b9139e11784850575138e01a831903ea351204ac14f0142025420544cf847a0bea0eac3ad09f50696059802a82ef05dc0d281d4897f3bd43d28efa896704241f744a1874e13ea235c0c1081911961f18200889311641bd4447808a0fe221bc0e30bad0f7e34c843683071cbc26f87551f9a45ac36488f100ea23241f181a308220fba029ca45030623fc9a483df00a5111608c84fa88870b4c1824441845a51ba21fc42109f510f604e8fda886f036c246443385aa13ea218c36307e9108e08484b288370d7420cc10907ed105e1fb896f07dd0dee08484ae8227044ca1c410b8226042a11cc11304710d3e089834e8467044c119414f829e0dea0a6c14d06f50286050837a813f027c1bd40db81b60dea0a1c14306f504f609e837a828b05141bd4095812a0dea113c22706f50b4e169837a81ff03fc1bd410182020dea06ac0d506f5036606c837a827f04fc1bd421f843e0dea07dc0fb06f504e609c837a827704ec1bd42e185c20dea206c5a724b90c8e2d4832288134de423543bd84be0ef2087c119021d0dae1b5954a83b716f40ed42018a6e080219cd379067107ce29e81f2880f00cc002401d8af600721fec423080d0fee211840c87f3108c20443f7889211921fac44108c90fbe221846487bf0ff423243dd87ea11921e3c3f908c90eee21e8464875b19d423243a78ce21192050c0a108c90e261fb8464870b19bc232437d887e11921b7c41b08c90d8e20c846486bb1564232422986de0e545a241878452061a196c32d072a2a5a1a8c385072a2dca18ac57107110b6e1d3839512690ad61dd839512bd097601b8562840b20cc8e041f9a9ee150c0cc8365100506c61b2906d033248520a9cd9d0786363a03ec3151c11001607383950312077c0fc842b094e1e6c002807d08f251ec4598a7d23620e6c011839504ba490429880510dc901f6614800583f20e5421581890b8e129c0ec915b07363a0411b825d0b3e3f84002847921c6478c0ae872702a60eb2002c2590a9e1d0c3af807d03620014169827a83f30d4423c947b116e1ff416f85c7072a0e5c10282ef05b607640fc915b1d0206541bd839b01d6139c526920708ca0ad400842db8b8e0b6a1a8d55101cd0b7e1ca8188833b1dc4aab90f302ba0e6c0ce426785f209c415e40df83661dac13380df0aa6105c96094450942161431084e905be494a1a3c67708c90d168d18fab09821192096c0190259027604e837a838311e41a28fcd25ae07021a2c39508f249cc0aa432784b20b0a184c2e506110c860968bc08413390ca788e6e829305241bd410d821a13ea00ec589003a12220f5c44508ca082419081eb1be90c8621684331be50826222832108c9081e103820886433d346fb842f1e910c567d084311f25082e10c84788413082410582be81e703cc1c042fd898206b2118c363098a08c217dc71909f50bd626c84cf02350b8e177816a8127024c1bd402782d216947e38027101e03041f7414780ea051a16dc18109c508b6116837a837b1ff421b925703790b660ac82d90f12341490142d98a9e172a132c26505850a762ad846481630a9416080b085330b641be832080534de4014416182c2380211ececd1dde1bf477841c38532070a0e4cb05072a0722114c3951511085e77783451de90836160843880a3025c02842018b32479a0f5cf4708623d32018c0310c3610bc5e741ad964a0e5425f410d821a0e54278419b888e)) (q (ReplayFast.packedGroup 6 0xb840d6814d17260444071806f082d02d61ca80010d7e05540ff8ed101c6105c08481ad09763bba03bc2d3029d019e8fb800080a700dc27d40238016000435f81190b5e175c2aa826b08f2147427d843708820e540c481d91dde13040d68fe701d647c4848912a8017002c01180530002089c8fb8479072a10ac090879303b1014e00082270d7e09aa019c227198d002e0a3839503fe00cc09d800b0002019c07181470dd216fc26a86a503da09ac2d68053181202d40bd80770b1e00041ca825f02ca27840d6810907aa12ba03bc0010b5a13940f686a5019213542df83950b2a05944f081ad08be01da05ac0010b5a139406485a90b7e352483183e30e4e11d4727888700562424a7480b482bf00041ca81d9038210aa09dc00b028e09ac644800080ef00ac723400b828e010c033803300460e540ce82b5075210ac0cc810702ca1d6c2dd853d02d2032426a85a509be1a943c88d510e561cd403b857303c2078c1f88451216a228c44292390c721ff4361800b179101de3c885bb0a7a169426f957b00ee20143fd891110de21b45e483db2471041e000801f0f2611e2033c1470276019c1ca81d902aa041c0ff406780ce1c9c01984db028e04ec01180010a9616b486a8da902ba0f8c1ca81d9085607fc0cc92331af5019e0a3813b0066008c0f68067072a07fc00085ad0a961ba42df8c090d4a057c3a18fb880cf051c09d80231a52019a0a3c1a1000205bc0e885ab0276008c0a3902300cf0e540ec815502d2019a0a3c023027616ac0d081d102ba051c033c39503b210ac0aa807f00cd0746019813b0342083c393814709b60e5412c8acf008223a40ec4147806600040b78555034204ec01184e508aa10040f680010aaa16bc12f814708b20bac1c1416f82de06820afc15f08f106fe1ea8448834305b4000419d8276063e1ca81d8830b00042d784890efe123a0b7c479006604ec011815f872a0764837842a828f00041ca81d9085606b40a3801f20de11e20a3c3950ad6059209dc0012c0e0e540ff80c9006613542d481a70002088c09d81ad089e1144440821b14f2059209dc25f034e0004111855725ca0d240448177178100ce0198121907e0002019c00109f6046401b8023072a00cc23c81210276418c6d4815d07c607640ff842b035a12f4158413b8b56008c39380010b5a152c08c8037072a07640ff842b035a066425e80c9089e0da43aa891920e22214239412188f2008c1ca826b03b21e4c21540858042004c01582348067008c27d80010aaa561c2254023a16216ac23c8023072a07642a4803302aa05a4895872f112e3ffc44d8a2508da42d4479890702ca1e3c90f92fb0f4e1d4c360830709f61a64388871a806700041aa849e804b175c77784db01c5008e8bd8001872a07bc09d8395060606240f785b70066076426f85371f9222cc45b88ab13de08940008521053a15740128085047500061ca81ef06060624000803303b2048425381df13de08941ca842b101a1e6c1cd825f00460142090c39503de0c0c0008fc9116a3ffc01981d9013a08e4847815d118e51d4393898108f100061ca830303de3f24459803303b206240008239028e04840b29117258e10aa090c1df04be0e540908479234e10ac1cb880d044a0e6ca618fdb0f36008c0e881a903a5051e1ca8303000208e40f7803303b2157411d8121a92e555a000c395060607bc7e488b7115622cc29b84df0b6e00cc0ec81890002148414e855d0476063c1128025010b1cbc28380851e3a10aa042c1a10eaa48744514025872a07bc1818189006607642ae823b031e08942908fc9116613b40b2911708560bbc0ce4001872a07bc18181890066076400081ff004a0e5c112812102ca129c3c8815f010a0e6c7b1847882430e540f78303072e089401981d9028e08ec0909556828f0e540f78303072e08947e488b911c206240ef803303b2097c16e875f09f6051c46387270f4a20bc894879b0c9e10ac78986fe828f00cc1ca81d9060604860ae8120804b051c14e8024828f13b426b84fb05c20e5c06d8421044a123416184ef0c5e0fea012c14707c60804012815d252e0fda0a3c3ef021206b406d84c5087e1232012c53704be0e54100850702ba05bc3938225230e10ac0d0917f23d60594075872f20a6112423c81ad05ae131427d400180660e540ec81ef0002134c26884cb0972027c27d829d035a04241f783f707c60e9c11d8407098d00061ca81ef02760e54181818903be07bc2cf85cf116a201c7ff803303b20004012822504b201940518e08804b05bc8a882e9227611e404f802480030e540f7859f0b9e22d47ff803303b201d40008147044a00962ae85370b3e05bc17488c709e60d1c39383e3004a14b40cd414780660e540ec80010aba01d40f7859f0606173c45a8fff100e06240ef8259024201940ae83472276110a000c075072a07bc29b859f0606173c45a8fff100e06240ef803303b208ec0c7822504b2019414e812102ba07dc89d84f308860004237864f075a1f7427d88390592023a090c25903a2461c0eb823903520b4c49e4033880606e40198237072a0624090813b880e0552090c1df214e22d4403816903e655ec16980c10b3e3a040df80eb028d047e26d8eee81e70dc423c40cd89b6108c26481ac818f13640c5409586c60fda01ec4db00f9) (q (ReplayFast.packedGroup 6 0x36ba0e9c189052907467208e6d022a37fa0d2c2c3045e012c0d241c18eaa045a0dac0630215068603f810e833b36cc6c886f51b89063e137827105f2005415e834b02a1062612c80c8830b0b8427d417b8f120eec299417581aa17520b8c237000905be26e84c9031505a63f187df103a20b42f0825482cb009c06d41638fca0342055c0ab09f50006000849682bf0004118415580020d0a0a7c0011a01006e000801a81a70004069414d800207ea0a3c0010669050600084f4827700046d3412b800205c2090c00102e90466000839881a3000406840038002000a08bc0011639043e0008a8a820f00045c040f780022cba07ac001164d03c60008b0081df0e9c20d40e79c6237b40918f1a807b00f425440d99c72048c6fc406b80d636ba043c2d309b6021c7bb40d581c6152c1fd40c98002092c1c983e0818f08e477740858986031a041c4db06c24e72013c001004d019e26b818a80bb39e473a86eb1ced01661a7800480ab028c04a4049853a15441fd403780020f82013c2c707c1000600080e6801711240d640018002002c024816c8017002c0248027020e0eb4011c0a30609002e27d81070046009c04280010092038c051825908ae0a543218385006e0a9430a805500ee002a02ac1790e4212d201bc107004e000402480e304f6002c084949a8017008c0058395031207fc0d68cff12e6265a013c027006e002c1ca804301aa0622013c0230016012400085af086e08cc1ca8027023213ec01b80d907c6019c071830104be06240aa81ad1a2e03c42d284c9014609646ea8e6b1cbe103c1278083103e015402c805d109a0f5c90883771c2e226c29d83d8806f0004024816d000200dc27d804901b2019c013802300160c041ca928f031207640ff80c909aa028c03b800d001e012c7048daf1c2e38b4077808281b3000402480e301b206b407a804901ee13ec011800b072a132412c81891a2e03c472f84931ce103de0008395023207fa07ac00b072a0624000804901c6035406cc10907de0a241fa40d5858a008c1c881ac80cf009c00083950b5a019c15381d880cf008c005800100ce08cc35f406780920f741f1800109fe11e4162802300160e540c481ff0192045c0d6803709f6135435280fd111211d2024c027004600041ca80490b5a019c06a82c5060e136c0ec84ff054e060483d847907c61c9c32b938f110a237c483896d16fa1b040ff801108561d540f3812b063e06b206ac049004e0e5406a810700920004811847901b213ec83187271a920f8c01184db271e241c4428b7d0a9609641ca87f104be07fc22a84e7053e0c8206cc0490002418c39e8d490a9616b4498825900460464205808501ee23fc1b98661052903560c081d88093002c1ca818901aa009c0118001072a036401b811905aa012407a815d021e31dc67f835e821f000408c802303be0e5442181fe8093000408c8037072a0bcc0248323065903d612c83a528760a54161822f01660a4a06cc0d508f20e5427d826b1da207fc06a802301ea057413582592876036207ac47904d61cbc27d865709b616ac0ef94750756225c44e88a10a2a144453e8879101607f48598ee081b311e427d81df021e008c0ef8395035a03d40f380d902c904462ab8fde821f1694000811909f6195c01184db0a8a11648c0818507c605741078694820f009c0c740d581aa009c08380010aaa0e540ec842b03561d8c51f895b0fe20bbc1398ca3036a099a083c395090e0b6a06ac001003e0e548c68164804f008c013800b037208cc00080d5035a12f477740d5806e24cc27d40278046002c0dc823300020e54013810708f2008c000839500ce1dcc08784fb006e0352087c023001606e4119811e820f008c00581b9046600042aa90450085009e23881fe804700049148001004608b4083826b08f2002c1ca818903b2009c39783e901b344a421540278002008c116810704d60e540ec800b0312077c06c81ff08f234a4013816509be44ac3c88c02820f03646948001004e16e4011822d00160e5400f818903b207fc0aa816503be113c23384df0a7a1e441e6857707360bbc44d840904c62b7a06cc0270002008c1168395023216bc27d80db0342130420980d9003e11e432b85ab021e09ac397869507c62884245848d07be113422d84050faa1b04169823505a21efc1da81d9020e10aa087c2d3000213b406c811909f6007c23c81a10cae151401384130982036c23185b9004608b41ca823502c6076412c82c30746043c1f9843510f621e43eb88f92252057a087c001003e11e41ca8d671e2a21c431e945d0855036600080270232068427d84c1092a1b8c0868faa80df146c14c40278002008c116839503b201bc01340d582320e0203bc0e30212105a013c0770046002c0008395031206b40aa8169004e03ac09c91f1101e3ffc48d83e3016a159c0ff810f088502d607184b2804f000401b8395001606240ef81650f220e1c21580b50736076c0ff85af08b2009a05ac2ef219a29341c740778002007c23c806703be0654037826b22563fe48dd8897018201d453e82d303fa03ac0a4406fa4520002033c00b05bd008e0058001072a1afc0118d2903120554033807500020e548fb84790e5e050404e81d880cf0e54005802303fe000435f815500ce11e403b80c101aa036405a84fb006e) (ReplayFast.packedGroup 6 0x2c21f800b011607b400e802d048a002c11f86230582079c06482a501fe36941c6831d009a0bdc0d78224805b002c00e823f03da000c21f81c7045e0b0c0f380b3005a032406e80390c3e0d6406180cb1af2161c04e81d505161d2c0289371022500e60e3826905fe076c1ea8bfc805b002c0f9401d8016007401681f3088a000c2318067007206240428fa71e363eac05484e10cfa0d8430c8eb680731114001808500ce0a142318fa71e363eac7c980a900b50076005802d00de03ec074863d088a071c19d81ed0b8a000c4e586e7057a08bc2fe801d075e02142d8862d09c100b60ea800b800600b426d84c9001600fc01c8003010e4ee4aa58d16810f000c01f825f007200b426e80870006160401684db09ba03842014087a77618f404381ff013626940fe815102361a3c00e822f0176358a08dc5af0805021e22c80032a961e6c36c80870b5e046611c8004810f18f42ca8333069a1dd201fc02d0006136c23184dd099200fa01cc003005a136c26484dd08c600e401fc16d023500e60c48003005a136c31e815f02121164150809b007e0a7c124808703da0dac01c950b05020f1c2d78041091a0fbc155829d0621021e001802709b6112426e8daf00c6021c1558a29068e08e40a08478810f0364001403f853e0a841248003005a136c06e82a9038a0ab401f82130c7a026c0af8449007236bc036828a8073000c01684db007206fa01fc003005a136c01f83751ce6033201fc2ad05420924001802d09b618f404d815f089200fc461803987ce0dac0ac8280805b04640168087056602a411282a9056e3e9c78d8f351ef2138434d83251d6e00e444c8819103e20b43f9824100120a2409581bb1c1104660168087056602a415482b71f4e3c6c79a8f791ece1a6c3508257066e09fc79540a99ef20c3478d40878106000a016c003005a020e0138f54805b00b40c482ab08c6392c78d8f351ef204ec0548035061a05a2016c18b000612340c481970542188471189510a3600b41a386630532089404180870f4a36da016c4e1091a0624016822520d64e72016c18b0006062414483011f4e392c7048f1b1dde3de4350802d022a095473d881f0176213c5428118849b038c1fa424b88da045a07fc0ff09f5090e374830883e707cc27d40ef81de13ea11fc9a909f50436374810c80f301e427d415b8dd2056a094c6e9025108f6374868c84771ba423b4235893a13ea115c6e90455018603084fa84631ba44fd40f981f213ea10dc6e90a09085e37482e4828f1ba40a3420f8dd21092102c6e929f9080637489f283ff1ba412141fd8dd208fa0fdc6e908fd07d6374903683df1ba4aad41e7862e13ea0cec6e9280105c63748c1c82c31ba49f8415f8dd2403207dc70b09f503a638384fa81b71b5c27d40c98da213ea04ec67309f5026e37486de81171c5427d407187fe13ea037c66b09f5019e38684fa80670c0c11c4031850e0a2416140298caa053a001c2d301b601c40af80030b5e176c0c580290dc603a44d28427031204e4147402980de036c001818b0c4e00cc7ef9229019e02ac06a93990061000e037807101b6057c27d823500060274109808b033a019c0fa80ab090211ec94381ef0e9e03ec0b881890a5e148c20e82bb0b26026c9bd8029009e4a4204ec15f00e2036c0c5818903f901be03880db02be000c246843b00de03240f386e30dbe0ec4080814d09fa02740b041e782be01c4064806f09f607d40a681e6819301bc03880db02be16bc019848b029a1164371810d1f1d01be06d81fb00e2057c27d8189057601bc2df85af0b261164371810d068a06b2037c0db03120aec246840508762884038815f00060dfc0fe80ab00ce1d3c20e937b00de03220fec0e9134a0a320fac15f00e2000c0338101250d019e27d810d00ce3eaa038c071076e036c0fa407181b6057c03881f58316101421d833882bf036c07fc421031501c6038817101b6062c07f88ed080a02741e881491c9a0a2a07fc0db01fd01c606d807101ff062415d4071800613ec00f84790cae3f7c28c80db0b5e01c472d845903ea0bf47d0407181b608d40c5840508761742018c5df0291000e06d82d3031603fc24080e100061e6c00180db05a6062c0188405087608d40384003831200c41ba80db05a6062c21084fb08c604347288fab1e3e057c1c9800281ff00c41ba80db05a6062c21084fb080a10ec11a8a2102da01c408681ff08ed00c606d82d30316108401885af01c603fc0fd848b0b22116410281f5086103fe06d82d3031610840c484e701fe07d48d4828c81ff036c169818b08f60f1c01880e308e216bc2108833080a10ec11a8449021203fc09c83f705f218f4199403181b60b4c0c58421080a08d4100844908b2042407f810101f600c414e809f03fa0fdc0c484e7078e120431e834d134a396c0144031846e00c2100c2d301b607d405084a90312347c27341ff880613140d641f58456270c31e80c305ca07d20fec29d013e0fba0fdc57b0b12122a0fbc96b050107d60c4819680cf130403341f388421c520f7c41f01fe12ba0c5c1890585000e0018d230fc5046e08d8375031502ae38b80aa83cf3e3c7a286f51f11022e31386210115078e027818109f2089416c8b8e83c3043c1b2811683bf2fc4078406b86a601aa0edc379045d02de05b801903d2)))) (q (q (ReplayFast.packedGroup 6 0x948368116805f00bc022873104b20892022c7270e624554112402f8a82006498580f6804b03dc00cc0030866097c017802714120f9caa583b714160cec920829f01b6042c0b38019005600948f7403f88660754011402f805e0464013402f80a606b401380531a2e034c00180271cf612f40214027806e009c0c287ce805b000c4924027806e009c0168479005e087c01f814d21e603dc01fc02f043e009c016847901e2017c019d129022d00be00180430066009c2e38237005e275c459888b007e271c95a80eb0d8227e407b403f804e171c019823701ee06b408082348067009c2e38237005a11e40198191005e1d4c01c84cb079e275c45b87fd116621143a9810f022e55540cc839f06162fd2019c003005e009c2e38237228203ac080804313ae22cc44589c7035900be00180270b8e08dc0c28033007e00bc1d9912906a212e4101402f8006010c013802d08f200fc01985410b3612e49f688b3116e211445587fd004e171c11b8191021e03dc08b83e70eaa066487189d31f9a1c74173802e807f00cc013802d08f215043a9803f0072166c9f6810f022e06643d78bf4807f00cc01385c7046e06141d98003040612e40214033835a009c2e38237005a11e4080823508461b0411080f6805b00b40878003008a009c0c2821f00f205340b58049007e0d44023803309963d0c1e18f6a807f087c0788045022e009c2ce916f0a7e00fa024c0030b3a03dc02184b90b9e03c49978116808b009c0168039021e00fca358091270a057495780f4807f061404f84a103a500e600180428067027c077402d8006010c01385c7037208dcab9802d0066009c2e381b9046e450408081ac806753dc45990b5006500b601385c729ee22cc85a888b037208dcab9802d138e03ac8a08033822e41b407b402d804e171ca7b88b3111606e411b818506ba1284016803307ee02540c4836f04ea0a3a019c07503f2045a016c5c722820854075856507ed009e01b840300c2009c014c01f01ed009e23c80370806018407b8037080608b41138061004e44a40059229021e000c02180f50052070453f40298b7a038c0c18116804f000c0298277030e026427b85b92252007c0e4922908f20d9c3aa8a0714fe038c0c1402580e2099200ec2270805002e65081d906d210aa001c033000610cc07f4003803a000c0128374800700b4001800b1a2e581c016800b004e000c1078d16804f000c0b7801d004d002e00e8003019a002c06389f9004f04347d5400b8006007406680270066002c23185af0a0200a406981891c2e39a473a8e5f055618440a782a2805b007401f85af004a0382014c01d006628a401c40258006136c019800b08c602ac0f28e4b1f42062415586551e36053c79a401d80060074041801d00163e840198e4b004a118c0c4827d1e363cac7bc80350c222d54186814f1032208479a882910761f94068800704da346c7b383791f110096019800b0006118c0c480e7005a00946e78e0b024a184437b80d91c1a0aac0a78dee804b00b40018025001600f40c480290066039c02283c70712049c091811d000a03644a78e19087602ec19c834f0136012402a402d831200a4001803301ce0114016800b007a0f741c48eb70626370c11240458066002c001846309b6392c7d08e091d6e00d45aa807f09c620840048162805b0624019800b06ba106c04a8242805300a4012800b000600b408483f7053a0162016c025005a083c9dc40298006136c0058029008a0d8403e404580161e12014c0030016082a012c04d0b5e00cc514802508b2122c022840502e900962d781890016009432483b10bb60a3c05d80331452002c2d78189004a192402d800309b60a3c15586db0bb600a4704814d00fe088c087405b8016038c20c4029806606240058003041200a425580e307ed00a6019800b0006118c26d8f871c7e3cc40148f0c804b00cc514843b0136016c15581112a96009202dc18900160a52019c00b0066016c21f82fa80b700cc0b2801d1ea900e600580031a2e034c066805c806700cc2d7892f006616bc01c805b10fe3f9a02dc033004a00e422282a9056e0acc02d80670006552c066810d065e3c647998fa3006e02b434d839327aa0902033c033004a00e406b80dd24364de41a9405b809a00ca012c4450b5e0094001404d888a16bc005800300b64ee201cc039009a0acc06b800b000606d41484039806616bc15b80d701ba000c8c080390bd617ec20e80d500ce1d3c2eb84eb0c8a0ee41194039806600e4275825f00cd00e6019803900ce331c05d937880cf16bc06e800307aa08cc2ed40398066000c15b91810b7e037400c80b70906019c1ba81130071019e22285af0016000c11e805b803e11e410c80e0807300cc222800306ea136c01c404d806611142df82b701ae0374001824704fa1964036817f00d646046d784eb03d2120c026858701be08f4067404d8b7e17ac06a9074806710cc15b800b0006013426d805900b608640f284790aba1e2c91a875f277200cc22c84af0176409202dc003023e0136001804d02de042402c800b014604ca026ceef00060adc005834f01460a741fb836f0212253400180c70016079450493b8807f016400140258466009201cc1a11c11007600184dd09b605b4201400b803a002c222802d8232000a00ec00b0866) (ReplayFast.packedGroup 6 0x42140ef8259003e11e401c807100a601e400c875506ce03347bf885710b2216c0568a7d1156238404c87d1007e028c32780fd020a224c06982752a86005c0968a068033002c1c98225210a045a008c6270156026c1ab400b821e002c00180290021002e03c800b0c9e0044a3580390b4e01c40db879100061554012801b0e4e1e9c485889f0031006e68284990f121d8400d40259ae2045a00dc25903ee4dc422985288033045c23480f4802351ac00d847906e201e40088f7f1e820aac00c82331d710046001800b08f2011407183710c9e009c03c81171ad2009427285ad1232216446f80cd00920e6c36093790072077c07b85a7002202dc05e89f90e4e0392012c00300160114071864f004e0384008872f01e900467e6916b11e223cc03a888312061e9c2b4856d0346104401c819b07c6022a005c027000601e4087800b08f20dc42a4946b003600fc04f88df0eaa22ac5cc877902ba1c9c397801120c609e2005c02700f2002c01f801b80e200e2005d46b11ba3ffc005810f093e11a43a180f48017000c00f810f004e01e4a35800b007e239c42f81e1078a0e6c9bc801b225e498417b82a11e063dea00dc00300f2009c087801f001600fc473885f03c20f14a35839b003e3d047bf82ab029a00940f685bf1efe3cdc067400b80f203a403881b7023d000e02b834f0806013403c80030a6a157414e8551039e07341768479008a03b445b808f007622ac6aa800b06da089412c84990e4e4afc1f1861300aa00f2005c057069e157423c829d008a100c026807901b20e6c095400380ae0d3c11c81a70b8a000c23c80850016075c043803d0016015c1a78239034e0e4c11286e5000611e42078a3f04b2171404281d7010e100c05988b911c214fc0dc804d00f2193c04780430d3219f4788803100ca006c09483eb0585006e05988b51ffe22dc459804d04fe3cac360822504b214fc02685b700d60844039801b0096335c50a810c80e718ec29f804d0b6e0cfc19e8e0900e6045403d829b1c5a0aa477e40739ce2350c248406b9bfa36847c18f0d0852566c166406587362a12018c0791e7a37ec783827f04a23c9440c8829052d002e2018057069e08e40d385c5000611e404280b3117e1fb4026807900ea02340e58097025e04c412f812701d60304103821d073621740058225061e4e741418e9a8017097c2e2825909320ca43a1804706f2065c6d890350795000e02b834f0472100c02680790a824d7c45f88b90fda2384001836706da0894005864f011e010c34c806500ea46840184065834e28fc12c86e5023a3c4402acf551e36382413f82cd1e55012e08f806504f1002e02b834f0472069c001836d044a0964201804d26be22e447088b710c201e40058fab0096015408983f680ab044c051404b8822012c03a80ef0145012e14880730c9a09d49fb810d02260422005ca3f0d82036c05183f709521b94084810100d5000e201804d26be22e44708057069e08e40d3807901b20e6c095864f008a015405183f7095214b4084836f0312044436080490d32000c00580ff129a012c15f41118f7a0434088412ba6be22e447088b71156150404780430efa1b043a887530f7a03a2094c259147e00ac161405780ae100a093c2891ea9021e0278189010e078c09340858aba0d1c051929107ee12a42968523010a05ea005c2430015000e00181a481fb03f4005402b800600aa093c00307f1049600184468247000c1fe410d821a002a01ec03d001501de0018076823f000c114411d800625ba08dc00b0006056a05fc0bf00150416082800a8233002c00181288227086400541118476002a085c15700150406115800a81ff08c4005408f811e002a07dc00b0006086a07cc217001503be770800a81db000c5b640e98006051c005403b8076002a073c0ed001503860018e9e80d301a400540df840a002a06ec0030402002a06dd171001503661ad800a81af07fc00540d583fa002a068c1fb0015033e005800303e90336b0b800a81973b4400540c9800607bc00540c7aa8e002a05bc00308c102ce2ec800a815b002c001819c815705c400540a980060584005409fa112002a04ecd4f0015026e0058003279d026687f800a812b25f4005408b96fa002a043c003249d0216001878c81074ee4005407f8de6002a03cc2c7001501c6352800a80df000c828800a80d7000c81e40678976002a030c4cd0015017637e800a80b71bdc005405989a2002a029c4d50015013626e800a80931c040054047800616ca022c6570015010e381800a807f1c14005402f8136002a013c00b09aa00e200cc3b32199002e01b80030016100c00c80f7000a00bc111810f004e03e42d680e100fe151c2a5804300a606b425e844f0362045c01f80eb228100fe013807f2aee223c44a81bd0fda0f0c3d1402f8006010c013800b0806014c0d684bd01a6345c73d40258b1616341c5400b8006002c01380190086309407b400b822e51ac005847905de09648aa83290e4e1d0c0ae88c701e9002e00c80f7001600941b6822506e243cc1cd83a1219a098487782ef01e209bc194810f03660bc40be83d28017000c012836d044a0d9c0138019001608a418a91c5116a3ffc12c803f00ca09e40c0833121e61c9c1df4025804e009447d88bb238a00e2012c02f004e00e48e288b3216a)) (q (ReplayFast.packedGroup 6 0xc0a18016801300e401b80710002000c1698008801700dc1c9822504b200dc000801b05850006056800101361a1407c802f0c4a189c30e80051b5203d40098039000a007c0658478800300dc05680010c52189430e8393044a001c14a828d093e4ef2003c01b006d000600581dd0b02001c00285db007200dc00080f1000a169c038822d021e0e4c0ca82250032192c07b91750f223f6453e87510ea611e42aa800d0215006601b800101e2001400f945d08f2077c08b87b90149002e01b8007003201bc3458601015a001400080f1001608b40878393044a0af410682ef003e045c23c800d0739002e01b800101e21a2c34380a9000a05cc23c801f0aaa0e2c21c84a502d6002c3c485ad0681006601b8393044a096401c803700e2193c037868b001a00fc46e88830726006415d801b80060b4a00cc0390d1619ec03880c1056e11d479781c31dfd003601b83c31ef1002601b814b1d91001601c8009000a1d7c4ca800d003600e401b807100323dfc1e1803900e20b4c7af401b80720024000807100a617942ae80dd1f4d003601c80090ebe265403880191de9001600280390012001c0068001046d003601c8037000201c400d816b172200347c68edb1ee616440c9809b07863e3c7a2810d027a12c200dc037072608948b689810c3e06ac3b1920f01220bbc39d817d031e328a006c039006e0004038816b17223e34916800c8033064c04d4001800e000400e8004800300dc00180390b8e0024000821f034e10f2000c2d3007200dc03881530002005e7af800f87863dfa000c039006e043c0f685c7000200242e280ad0152064c0678151008e0e6c1c9822521021d4487b80f6800300e400785c700121d7c1db954b21b21b0401c803700b201c447b80e71172193c00088e100920b141e083c300d1003e01b80390b8e00243af80590b4e01c403c8095117223840078048802b00e403080530bfa117405f837b0136030c049400f8d824362006c19300dd0026201803708f2002402f803307d9002602c85a700e211e44da8541116a22dc48188ab01e200243d3878f006e0e4c3bd824b0449002623c872f0e621c9c02c8225006e002408783711ef1002607a818103120a02003c003006d00060e28015001e184400080171c950006000800f0c2201fc0e282ab002a193c003814900322d5401a88210fba0024006801b1c0d002600a864f00fa0004007807f038a0aac0a4801916aa207c3f9861102aa002401a80150c9e189c0168123009e13b400d8eb50632048200cc1c5002a193c00d8e48800f00540038e7a801f0abc00a8f1a800f04e47774001855e0aac78081c500020aac00a8e3680031a2c155864f0002003c0f54001855e0714155811b0c22005c00a82ab0d16003c7a386111cd200d4155824901723d4c18d81350002206400380091076018c0628e9b00822f040ac8d2f1e71005602e801500320aac345800f1e95006e15782ab051e393406f401980ba016c7af802705a5005e0538154802b009c216864f07c60284254401382120932007c62700dd00360408154801716fc2aa80fb2a223412001c03900a6002c001801928d6096400d80230026003c2f685f50bfa005c32582c1002a08342c881f10d2e014415b8021001a12d46d782e304110086005946b04b2004c001803900a600640118017001e17d42f685fd002a08340f880510b1a07742ab85bf00f200840d4812d03ae057401280c701ea03c40d6818d070e107c23c8999022d009600c80f680430be410640178aae069c1118a3f011205dc09b8bc1020600a2007d46b04b2004c011801b0016006401c80530006005c00782b7055618940bc841500422f0401282231ffa00a60868eea804b0084005946b002e003c3128499000641ec12c832b0c4e03242f580130046006401c85570c960b8c7c58025096e09d414880a30396294c07a402588f203f40868f8e804351ac12c800b002e003c312832b0192006c15b80190006023458482910c960b8c0368208801f51ac12c80130036002c00c803900e2000c2ab800f032e0a7c0288b090c960f240108dae801f51ac00580390fe209640098023003201c40018029001e02bc8018cd70055005ea3582590026008c00d8019007201c4005800300de00941548029002e003c05780b1033e400c015c10d01a639f2014c03928d60964009800b003201c4001805100562c2425a864b05c63e32012d46b001600e403787f104b2004c00d801900e2000c2ab8197053e0144584864b004a2f046d784b506f20742012c06f004302247c680bb0791004e2f9802100260924300802b00de065a011c019004617ec300802e804700e4038801901ae026c03c86c1013a237406a800b28d6000c0118025054a18f47d8402581ae096403880530bea0a8406880c1081a1c9c0bc802b03e202bc801820c8047240c44180d501ae020c12c807100a6193c07e847909fe008c2fa80d10182462420640238b4e01c415283bd0c921c9c148808b0f4e028c1f28791020d006ea3582590016006401c807100a6000c03c801b1ec209ec7af80d700dd006e12c810d0036193c07e8023052a11e427f81252b9203d200dc25900e200fc46d88dd216a3ffc00d872708d6046a00dc10d093205e483d849f02ba045c83681070ace028c03b40198016000c53c8393044a) (q (ReplayFast.packedGroup 2 0x1840298005001204e400580110846004c30e809a801700e400080670359002600181890232187414a4003807200140008053045a019c09f814300060ae414a861d019200540d64003807200dc038800f007201c479f8039006e0004029806107260894221810f068e03ca000c0010016002401c803700e2) (ReplayFast.packedGroup 1 0xe4002800100c2038c2ee8037000600241c98225000e0c9a004c039000a0004029806100ce00240a281ad002202d2004c0390002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32617 : (runProg 6 (evenMask 217) (s32617,get4 s32617 0) p32617).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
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
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [40, 46] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6325 := (m.poolC false [17, 39] [40] 0 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h23 h30 h62 h64 h78 h84 h87 h92 h93 h104 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := (R u93 Z1466 93)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32617 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3437,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z748 u16 16),Z4585,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1774,(R Z5431 u22 22),Z1774,Z1774⟩,⟨(R u113 Z2517 113),(R (R Z6862 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3671,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1025 84),Z4879,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1986,(R (R Z5566 u23 23) u87 87),Z1986,Z1986⟩,⟨(R u49 Z2693 49),Z7170,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z335,Z3873,Z335,Z335⟩,⟨Z1307,(R (R (R Z5059 u23 23) u78 78) u87 87),Z1307,Z1307⟩,⟨Z2205,Z5792,Z2205,Z2205⟩,⟨(R Z2864 u64 64),(R (R Z7433 u64 64) u128 128),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z501,(R (R Z4200 u23 23) u87 87),Z501,Z501⟩,⟨(R u93 Z1507 93),(R Z5182 u78 78),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u109 Z2317 109),(R Z6456 u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3080,(R (R (R Z7768 u64 64) u92 92) u128 128),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3495,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z809,Z4680,Z809,Z809⟩,⟨Z1833,(R Z5485 u22 22),Z1833,Z1833⟩,⟨(R u113 Z2551 113),(R (R Z6922 u16 16) u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u84 Z186 84),Z3715,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u93 Z1077 93),(R Z4922 u22 22),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2017,Z5593,Z2017,Z2017⟩,⟨(R u62 Z2745 62),(R (R Z7247 u64 64) u128 128),(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨Z365,Z3976,Z365,Z365⟩,⟨Z1341,(R (R (R Z5106 u23 23) u78 78) u87 87),Z1341,Z1341⟩,⟨(R u107 Z2230 107),Z5984,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u113 Z2928 113),(R (R Z7488 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4333 u22 22),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1582,(R (R Z5223 u23 23) u87 87),Z1582,Z1582⟩,⟨(R u45 Z2334 45),(R Z6605 u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u62 (R u30 Z3165 30) 62),(R (R (R Z7836 u64 64) u104 104) u128 128),(R u62 (R u30 Z3165 30) 62),(R u62 (R u30 Z3165 30) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3559,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4765 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1884 u104 104),(R (R Z5514 u23 23) u87 87),(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨(R u113 Z2604 113),Z7012,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z247,Z3765,Z247,Z247⟩,⟨(R Z1146 u94 94),(R Z4961 u22 22),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2055,Z5640,Z2055,Z2055⟩,⟨Z2787,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨Z391,(R Z4064 u22 22),Z391,Z391⟩,⟨Z1372,(R Z5126 u78 78),Z1372,Z1372⟩,⟨(R u43 Z2248 43),(R Z6132 u92 92),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2987,(R (R (R Z7651 u64 64) u92 92) u128 128),Z2987,Z2987⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4383 u23 23) u87 87),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u30 Z1627 30),Z5252,(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6696,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3620,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z924 84),(R (R Z4820 u23 23) u87 87),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1939,(R (R Z5544 u23 23) u87 87),Z1939,Z1939⟩,⟨(R u84 Z2661 84),(R Z7101 u104 104),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R Z295 u78 78),Z3829,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u84 Z1246 84),Z4990,(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5758,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R Z2836 u87 87),(R Z7380 u16 16),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z463,(R (R (R Z4136 u23 23) u78 78) u87 87),Z463,Z463⟩,⟨Z1416,(R Z5158 u78 78),Z1416,Z1416⟩,⟨(R u45 Z2299 45),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u107 Z3033 107),(R (R Z7686 u64 64) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u45 Z625 45),Z4448,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5300,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2491 49),(R (R Z6769 u16 16) u92 92),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3454,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z752,Z4596,Z752,Z752⟩,⟨Z1779,(R Z5439 u22 22),Z1779,Z1779⟩,⟨Z2522,(R (R (R Z6873 u64 64) u104 104) u128 128),Z2522,Z2522⟩⟩,⟨⟨Z172,Z3677,Z172,Z172⟩,⟨(R u84 Z1034 84),(R Z4904 u78 78),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R Z1990 u104 104),(R (R Z5572 u23 23) u87 87),(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨(R u113 Z2713 113),(R (R Z7182 u16 16) u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z348,Z3877,Z348,Z348⟩,⟨(R u30 Z1314 30),(R Z5064 u78 78),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R u43 Z2214 43),Z5819,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2870,(R Z7449 u92 92),Z2870,Z2870⟩⟩,⟨⟨(R Z508 u78 78),Z4216,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R (R u93 Z1515 93) u94 94),(R Z5191 u78 78),(R (R u93 Z1515 93) u94 94),(R (R u93 Z1515 93) u94 94)⟩,⟨(R u109 Z2322 109),Z6484,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3102 u92 92),(R (R (R Z7807 u64 64) u104 104) u128 128),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3501,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z813,Z4720,Z813,Z813⟩,⟨Z1841,(R Z5496 u22 22),Z1841,Z1841⟩,⟨(R u113 Z2555 113),(R Z6930 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3722,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1124,Z4927,Z1124,Z1124⟩,⟨Z2038,Z5608,Z2038,Z2038⟩,⟨(R Z2757 u22 22),Z7270,(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R Z374 u16 16),Z4012,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R (R Z1354 u92 92) u94 94),(R (R (R Z5110 u23 23) u78 78) u87 87),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u107 Z2236 107),Z6024,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u62 Z2947 62),(R (R Z7545 u64 64) u128 128),(R u62 Z2947 62),(R u62 Z2947 62)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4356 u22 22),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u93 Z1601 93),(R (R Z5229 u23 23) u87 87),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u45 Z2338 45),(R Z6660 u104 104),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3211,(R Z7840 u104 104),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3578,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4783,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1888 u104 104),(R (R Z5518 u23 23) u87 87),(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨(R u113 Z2614 113),(R Z7024 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z262,Z3774,Z262,Z262⟩,⟨(R (R (R Z1222 u20 20) u22 22) u23 23),(R (R Z4966 u23 23) u87 87),(R (R (R Z1222 u20 20) u22 22) u23 23),(R (R (R Z1222 u20 20) u22 22) u23 23)⟩,⟨Z2059,Z5651,Z2059,Z2059⟩,⟨Z2801,(R Z7339 u16 16),Z2801,Z2801⟩⟩,⟨⟨(R Z402 u104 104),Z4082,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1385,(R Z5133 u78 78),Z1385,Z1385⟩,⟨(R u43 Z2252 43),Z6160,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R Z2994 u126 126),Z7668,(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨Z596,(R (R Z4392 u23 23) u87 87),Z596,Z596⟩,⟨(R (R Z1672 u92 92) u94 94),Z5268,(R (R Z1672 u92 92) u94 94),(R (R Z1672 u92 92) u94 94)⟩,⟨(R Z2456 u64 64),(R Z6715 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3639,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z936,Z4826,Z936,Z936⟩,⟨Z1955,(R (R Z5548 u23 23) u87 87),Z1955,Z1955⟩,⟨Z2666,(R Z7112 u104 104),Z2666,Z2666⟩⟩,⟨⟨(R Z299 u78 78),Z3833,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R Z1275 u29 29),Z5001,(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5765,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2840,(R (R Z7384 u16 16) u104 104),Z2840,Z2840⟩⟩,⟨⟨Z472,(R Z4153 u78 78),Z472,Z472⟩,⟨Z1423,(R Z5164 u78 78),Z1423,Z1423⟩,⟨(R u45 Z2304 45),(R (R Z6348 u64 64) u128 128),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u107 Z3042 107),(R (R Z7732 u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u109 Z657 109),Z4476,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1745,Z5311,Z1745,Z1745⟩,⟨(R u49 Z2505 49),(R Z6777 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3463,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z758,Z4620,Z758,Z758⟩,⟨Z1784,(R Z5446 u22 22),Z1784,Z1784⟩,⟨(R u49 Z2526 49),(R Z6885 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3684,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R (R u84 Z1039 84) u92 92),(R Z4911 u78 78),(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z1994,(R (R Z5577 u23 23) u87 87),Z1994,Z1994⟩,⟨(R u113 Z2720 113),Z7191,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z352 u87 87),Z3882,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u30 Z1320 30),(R Z5068 u78 78),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨(R u43 Z2222 43),Z5867,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2888 u128 128),(R Z7468 u104 104),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z512,Z4240,Z512,Z512⟩,⟨(R u30 Z1531 30),(R Z5213 u22 22),(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u109 Z2326 109),(R (R Z6492 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u62 (R u45 Z3108 45) 62),(R Z7819 u104 104),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3521,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z823,Z4739,Z823,Z823⟩,⟨Z1853,(R Z5502 u22 22),Z1853,Z1853⟩,⟨Z2574,(R (R Z6945 u64 64) u128 128),Z2574,Z2574⟩⟩,⟨⟨(R u65 Z225 65),Z3756,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1131,Z4936,Z1131,Z1131⟩,⟨(R Z2046 u104 104),Z5613,(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨Z2773,(R (R Z7277 u64 64) u128 128),Z2773,Z2773⟩⟩,⟨⟨(R Z379 u16 16),Z4036,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R (R Z1359 u92 92) u94 94),(R Z5115 u78 78),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u107 Z2240 107),Z6048,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u62 Z2959 62),(R Z7606 u104 104),(R u62 Z2959 62),(R u62 Z2959 62)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4370 u23 23) u87 87),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1608,(R (R Z5234 u23 23) u87 87),Z1608,Z1608⟩,⟨(R u109 Z2360 109),(R (R (R Z6670 u64 64) u104 104) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3235 u64 64),(R (R Z7845 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3608,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z905 u20 20) u22 22),(R Z4804 u22 22),(R (R Z905 u20 20) u22 22),(R (R Z905 u20 20) u22 22)⟩,⟨(R u45 Z1898 45),(R (R Z5524 u23 23) u87 87),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2633,(R (R Z7035 u64 64) u128 128),Z2633,Z2633⟩⟩,⟨⟨(R Z272 u22 22),Z3810,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u84 Z1238 84),(R (R Z4974 u23 23) u87 87),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2063,Z5667,Z2063,Z2063⟩,⟨Z2816,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2816,Z2816⟩⟩,⟨⟨(R u1 Z411 1),Z4100,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1403,(R Z5149 u78 78),Z1403,Z1403⟩,⟨(R u107 Z2272 107),Z6188,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2999,(R Z7675 u104 104),Z2999,Z2999⟩⟩,⟨⟨(R Z612 u92 92),(R (R Z4400 u23 23) u87 87),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R (R Z1676 u92 92) u128 128),Z5273,(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6732 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3651,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z971 84),Z4837,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1964,(R (R Z5556 u23 23) u87 87),Z1964,Z1964⟩,⟨Z2671,(R Z7152 u104 104),Z2671,Z2671⟩⟩,⟨⟨Z309,Z3858,Z309,Z309⟩,⟨Z1283,Z5015,Z1283,Z1283⟩,⟨Z2176,Z5773,Z2176,Z2176⟩,⟨Z2846,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨Z480,(R Z4168 u78 78),Z480,Z480⟩,⟨Z1432,(R Z5169 u78 78),Z1432,Z1432⟩,⟨(R u45 Z2309 45),Z6392,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3052,(R Z7746 u92 92),Z3052,Z3052⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4496,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1755,(R (R (R Z5422 u22 22) u23 23) u87 87),Z1755,Z1755⟩,⟨(R u113 Z2509 113),Z6821,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3488,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z774,Z4636,Z774,Z774⟩,⟨(R u107 Z1818 107),(R Z5451 u22 22),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2531 49),(R (R Z6900 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z182,Z3708,Z182,Z182⟩,⟨(R (R (R Z1064 u22 22) u23 23) u29 29),(R Z4915 u78 78),(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R (R Z1064 u22 22) u23 23) u29 29)⟩,⟨Z2008,(R (R Z5583 u23 23) u87 87),Z2008,Z2008⟩,⟨Z2734,(R (R Z7226 u64 64) u128 128),Z2734,Z2734⟩⟩,⟨⟨Z357,Z3886,Z357,Z357⟩,⟨(R u30 Z1324 30),(R (R (R (R Z5088 u22 22) u23 23) u78 78) u87 87),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u107 Z2226 107),Z5960,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z2892 u104 104) u128 128),(R Z7476 u104 104),(R (R Z2892 u104 104) u128 128),(R (R Z2892 u104 104) u128 128)⟩⟩,⟨⟨(R u43 Z522 43),(R (R (R Z4315 u22 22) u23 23) u87 87),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u30 (R (R Z1540 u22 22) u29 29) 30),(R Z5218 u22 22),(R u30 (R (R Z1540 u22 22) u29 29) 30),(R u30 (R (R Z1540 u22 22) u29 29) 30)⟩,⟨(R u45 Z2330 45),(R Z6560 u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 Z3145 109),(R (R Z7831 u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3550,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z827 u78 78),(R Z4758 u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1862,(R (R Z5509 u23 23) u87 87),Z1862,Z1862⟩,⟨(R u49 Z2587 49),(R (R Z6981 u64 64) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3761,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1140,(R Z4957 u22 22),Z1140,Z1140⟩,⟨Z2051,Z5622,Z2051,Z2051⟩,⟨(R Z2782 u126 126),Z7285,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z384,Z4056,Z384,Z384⟩,⟨Z1365,(R Z5120 u78 78),Z1365,Z1365⟩,⟨(R u43 Z2244 43),Z6092,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2975,(R Z7637 u104 104),Z2975,Z2975⟩⟩,⟨⟨Z565,(R (R Z4375 u23 23) u87 87),Z565,Z565⟩,⟨Z1617,Z5242,Z1617,Z1617⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6682,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3260 u128 128),(R (R Z7851 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3616,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z920 84),(R (R Z4813 u23 23) u87 87),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u109 Z1918 109),(R (R Z5529 u23 23) u87 87),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2650 u20 20),(R (R Z7062 u16 16) u104 104),(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨Z285,Z3823,Z285,Z285⟩,⟨Z1242,Z4981,Z1242,Z1242⟩,⟨Z2067,Z5699,Z2067,Z2067⟩,⟨Z2827,(R Z7370 u16 16),Z2827,Z2827⟩⟩,⟨⟨(R u65 Z440 65),(R Z4124 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1410 u92 92),(R Z5153 u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2276 107),Z6220,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u43 Z3016 43),Z7679,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R Z616 u92 92),(R (R Z4420 u23 23) u87 87),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5282,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R Z2484 u128 128),(R Z6758 u104 104),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3351⟩⟩,⟨⟨⟨Z150,Z3656,Z150,Z150⟩,⟨(R u84 Z1018 84),Z4868,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1969,(R (R Z5561 u23 23) u87 87),Z1969,Z1969⟩,⟨Z2675,(R Z7160 u104 104),Z2675,Z2675⟩⟩,⟨⟨Z328,Z3862,Z328,Z328⟩,⟨(R u93 Z1292 93),Z5023,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2201,Z5783,Z2201,Z2201⟩,⟨Z2853,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2853,Z2853⟩⟩,⟨⟨Z489,(R Z4188 u78 78),Z489,Z489⟩,⟨(R u93 Z1503 93),(R Z5175 u78 78),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 Z2313 109),Z6432,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3074 u64 64),(R (R (R (R Z7758 u64 64) u92 92) u104 104) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z724,Z4568,Z724,Z724⟩,⟨Z1770,(R (R (R Z5426 u22 22) u23 23) u87 87),Z1770,Z1770⟩,⟨(R u113 Z2513 113),(R (R Z6828 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3439,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z749 u16 16),Z4586,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1775,(R Z5435 u22 22),Z1775,Z1775⟩,⟨(R u113 Z2518 113),(R (R Z6868 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3672,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1027 84),Z4885,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1987,(R (R Z5567 u23 23) u87 87),Z1987,Z1987⟩,⟨(R u49 Z2694 49),(R (R Z7171 u64 64) u128 128),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z341,Z3874,Z341,Z341⟩,⟨(R u30 Z1308 30),(R Z5060 u78 78),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2206,Z5796,Z2206,Z2206⟩,⟨(R Z2865 u64 64),Z7442,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z505,Z4204,Z505,Z505⟩,⟨(R u93 Z1509 93),(R Z5184 u78 78),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u109 Z2319 109),Z6464,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3099 u128 128),(R Z7797 u104 104),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3496,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z810,Z4692,Z810,Z810⟩,⟨Z1837,(R Z5487 u22 22),Z1837,Z1837⟩,⟨(R u113 Z2552 113),(R Z6925 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3716,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u93 Z1088 93),(R (R Z4923 u23 23) u87 87),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2018,Z5594,Z2018,Z2018⟩,⟨Z2746,(R Z7249 u92 92),Z2746,Z2746⟩⟩,⟨⟨Z366,(R Z3980 u78 78),Z366,Z366⟩,⟨Z1342,(R (R (R Z5107 u23 23) u78 78) u87 87),Z1342,Z1342⟩,⟨(R u107 Z2232 107),Z6012,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u113 Z2934 113),(R Z7502 u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u43 Z532 43),(R Z4340 u22 22),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1591,(R (R Z5225 u23 23) u87 87),Z1591,Z1591⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z6628 u64 64) u128 128),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨(R u62 (R u30 Z3167 30) 62),(R Z7837 u104 104),(R u62 (R u30 Z3167 30) 62),(R u62 (R u30 Z3167 30) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3560,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4767 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1885 u104 104),(R (R Z5515 u23 23) u87 87),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R u113 Z2605 113),(R (R Z7015 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z249,Z3767,Z249,Z249⟩,⟨(R Z1147 u94 94),(R Z4962 u22 22),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2056,Z5642,Z2056,Z2056⟩,⟨Z2789,(R (R Z7333 u16 16) u92 92),Z2789,Z2789⟩⟩,⟨⟨Z393,(R (R Z4068 u23 23) u87 87),Z393,Z393⟩,⟨Z1378,(R Z5128 u78 78),Z1378,Z1378⟩,⟨(R u43 Z2249 43),(R Z6145 u104 104),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2988,(R Z7661 u104 104),Z2988,Z2988⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4384 u23 23) u87 87),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u30 Z1636 30),Z5253,(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6700 u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3632,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z926,(R (R Z4822 u23 23) u87 87),Z926,Z926⟩,⟨Z1943,(R (R Z5545 u23 23) u87 87),Z1943,Z1943⟩,⟨(R u84 Z2663 84),Z7102,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨Z296,Z3830,Z296,Z296⟩,⟨Z1247,Z4997,Z1247,Z1247⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5760,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z2837 u87 87),(R Z7381 u16 16),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z466,(R Z4142 u78 78),Z466,Z466⟩,⟨Z1417,(R Z5159 u78 78),Z1417,Z1417⟩,⟨(R u45 Z2300 45),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u107 Z3035 107),(R (R Z7687 u64 64) u128 128),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u45 Z627 45),Z4452,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1731,Z5302,Z1731,Z1731⟩,⟨(R u49 Z2492 49),(R (R Z6773 u16 16) u104 104),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3458,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z753,Z4600,Z753,Z753⟩,⟨Z1780,(R Z5440 u22 22),Z1780,Z1780⟩,⟨(R u49 Z2523 49),(R (R Z6877 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u84 Z173 84),Z3680,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R (R u84 Z1036 84) u92 92),(R (R (R Z4907 u23 23) u78 78) u87 87),(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨(R Z1991 u104 104),(R (R Z5573 u23 23) u87 87),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨(R u113 Z2714 113),(R Z7185 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z349 u87 87),Z3878,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1317,(R Z5065 u78 78),Z1317,Z1317⟩,⟨(R u43 Z2216 43),Z5831,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2873,(R Z7451 u92 92),Z2873,Z2873⟩⟩,⟨⟨Z509,Z4220,Z509,Z509⟩,⟨(R (R u93 Z1516 93) u94 94),(R (R (R Z5208 u22 22) u23 23) u87 87),(R (R u93 Z1516 93) u94 94),(R (R u93 Z1516 93) u94 94)⟩,⟨(R u109 Z2323 109),Z6486,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3103 u92 92) u128 128),(R (R Z7811 u64 64) u128 128),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3505,Z35,Z35⟩,⟨Z820,(R Z4733 u78 78),Z820,Z820⟩,⟨Z1847,(R Z5498 u22 22),Z1847,Z1847⟩,⟨(R u113 Z2556 113),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3733,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1125,Z4928,Z1125,Z1125⟩,⟨Z2041,Z5609,Z2041,Z2041⟩,⟨Z2764,(R Z7272 u104 104),Z2764,Z2764⟩⟩,⟨⟨(R Z375 u16 16),Z4016,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R (R Z1355 u92 92) u94 94),(R (R (R Z5111 u23 23) u78 78) u87 87),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u107 Z2237 107),(R (R Z6025 u64 64) u128 128),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u62 Z2952 62),(R (R (R Z7556 u64 64) u104 104) u128 128),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4357 u22 22),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u93 Z1602 93),(R (R Z5230 u23 23) u87 87),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z6664 u104 104),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3229,(R (R (R Z7841 u64 64) u104 104) u128 128),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3582,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4799 u22 22) u23 23) u87 87),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1889 u104 104),(R (R Z5520 u23 23) u87 87),(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨(R u113 Z2616 113),(R (R (R Z7026 u64 64) u104 104) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3794,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R (R (R Z1223 u20 20) u22 22) u23 23),(R (R Z4967 u23 23) u87 87),(R (R (R Z1223 u20 20) u22 22) u23 23),(R (R (R Z1223 u20 20) u22 22) u23 23)⟩,⟨Z2060,Z5663,Z2060,Z2060⟩,⟨Z2804,(R Z7341 u16 16),Z2804,Z2804⟩⟩,⟨⟨(R Z403 u104 104),Z4084,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1397,(R Z5135 u78 78),Z1397,Z1397⟩,⟨(R u107 Z2269 107),(R (R Z6168 u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z2995 u126 126),(R (R Z7672 u64 64) u128 128),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨Z602,(R (R Z4396 u23 23) u87 87),Z602,Z602⟩,⟨(R (R (R Z1673 u92 92) u94 94) u128 128),Z5269,(R (R (R Z1673 u92 92) u94 94) u128 128),(R (R (R Z1673 u92 92) u94 94) u128 128)⟩,⟨(R Z2457 u16 16),Z6719,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3324⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3641,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z959 u20 20) u23 23),Z4828,(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1956,(R (R Z5550 u23 23) u87 87),Z1956,Z1956⟩,⟨(R u84 Z2667 84),(R (R Z7131 u92 92) u104 104),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z300,Z3835,Z300,Z300⟩,⟨Z1278,Z5012,Z1278,Z1278⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5767,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2841,(R (R Z7385 u16 16) u104 104),Z2841,Z2841⟩⟩,⟨⟨Z475,(R Z4156 u78 78),Z475,Z475⟩,⟨Z1425,(R Z5165 u78 78),Z1425,Z1425⟩,⟨(R u45 Z2306 45),Z6356,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u107 Z3044 107),(R (R Z7742 u92 92) u104 104),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u109 Z659 109),Z4480,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1746,(R (R (R Z5418 u22 22) u23 23) u87 87),Z1746,Z1746⟩,⟨(R u113 Z2506 113),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3464,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z767,Z4624,Z767,Z767⟩,⟨(R u43 Z1789 43),(R Z5448 u22 22),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2528 49),Z6889,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z178,Z3686,Z178,Z178⟩,⟨(R (R u84 Z1040 84) u92 92),(R Z4912 u78 78),(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨(R Z1995 u104 104),(R (R Z5578 u23 23) u87 87),(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨(R u113 Z2725 113),(R Z7192 u92 92),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z353,Z3883,Z353,Z353⟩,⟨Z1321,(R Z5069 u78 78),Z1321,Z1321⟩,⟨(R u43 Z2223 43),Z5906,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2889 u104 104),(R (R Z7473 u64 64) u128 128),(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R u43 Z516 43),Z4252,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u62 (R u30 Z1532 30) 62),(R Z5214 u22 22),(R u62 (R u30 Z1532 30) 62),(R u62 (R u30 Z1532 30) 62)⟩,⟨(R u109 Z2327 109),Z6508,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u62 (R u45 Z3111 45) 62),(R (R (R Z7822 u64 64) u104 104) u128 128),(R u62 (R u45 Z3111 45) 62),(R u62 (R u45 Z3111 45) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3545,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z824 u78 78),(R (R (R Z4754 u23 23) u78 78) u87 87),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1856,(R Z5503 u22 22),Z1856,Z1856⟩,⟨(R u49 Z2576 49),(R Z6972 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3758,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1133,(R (R (R Z4952 u22 22) u23 23) u87 87),Z1133,Z1133⟩,⟨(R Z2047 u104 104),Z5614,(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨Z2776,(R Z7279 u104 104),Z2776,Z2776⟩⟩,⟨⟨Z380,Z4048,Z380,Z380⟩,⟨Z1360,(R Z5117 u78 78),Z1360,Z1360⟩,⟨(R u107 Z2241 107),Z6056,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2962,(R Z7620 u104 104),Z2962,Z2962⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4371 u23 23) u87 87),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u93 Z1610 93),Z5238,(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R (R Z2381 u78 78) u126 126),(R (R (R Z6672 u64 64) u104 104) u128 128),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,⟨(R Z3236 u64 64),(R (R Z7847 u64 64) u128 128),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3609,Z87,Z87⟩,⟨(R (R Z906 u20 20) u22 22),(R Z4809 u22 22),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨(R u45 Z1904 45),(R (R Z5526 u23 23) u87 87),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2639,(R (R Z7036 u64 64) u128 128),Z2639,Z2639⟩⟩,⟨⟨(R Z273 u22 22),Z3811,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R u84 Z1239 84),(R (R Z4976 u23 23) u87 87),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2064,Z5669,Z2064,Z2064⟩,⟨Z2818,(R (R Z7358 u16 16) u92 92),Z2818,Z2818⟩⟩,⟨⟨(R u1 Z414 1),Z4104,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1407 u92 92),(R Z5150 u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2273 107),(R Z6194 u92 92),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u43 Z3005 43),(R Z7676 u104 104),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z613,(R (R Z4404 u23 23) u87 87),Z613,Z613⟩,⟨(R (R (R Z1677 u92 92) u94 94) u128 128),Z5274,(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R (R Z1677 u92 92) u94 94) u128 128)⟩,⟨Z2474,Z6736,Z2474,Z2474⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3652,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z982,Z4859,Z982,Z982⟩,⟨Z1965,(R (R Z5558 u23 23) u87 87),Z1965,Z1965⟩,⟨(R u84 Z2672 84),(R (R Z7157 u64 64) u128 128),(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨Z315,Z3859,Z315,Z315⟩,⟨Z1284,Z5016,Z1284,Z1284⟩,⟨Z2177,Z5774,Z2177,Z2177⟩,⟨Z2847,(R Z7393 u16 16),Z2847,Z2847⟩⟩,⟨⟨Z482,(R Z4172 u78 78),Z482,Z482⟩,⟨(R Z1434 u20 20),(R Z5171 u78 78),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u45 Z2310 45),(R Z6412 u92 92),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3061,(R (R (R Z7747 u64 64) u92 92) u128 128),Z3061,Z3061⟩⟩,⟨⟨(R u30 Z677 30),Z4512,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨Z1756,(R (R (R Z5423 u22 22) u23 23) u87 87),Z1756,Z1756⟩,⟨(R u113 Z2510 113),Z6822,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3489,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z775,Z4648,Z775,Z775⟩,⟨(R u107 Z1819 107),(R Z5453 u22 22),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2532 49),Z6910,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3710,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R Z1065 u22 22) u23 23),(R Z4916 u78 78),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2009,(R (R Z5585 u23 23) u87 87),Z2009,Z2009⟩,⟨(R u62 Z2736 62),(R Z7232 u104 104),(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨Z359,(R (R Z3918 u23 23) u87 87),Z359,Z359⟩,⟨(R u30 Z1325 30),(R (R (R Z5102 u23 23) u78 78) u87 87),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u107 Z2227 107),Z5964,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u49 Z2902 49),(R (R (R Z7478 u64 64) u104 104) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u43 Z525 43),(R (R (R Z4316 u22 22) u23 23) u87 87),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1572,(R Z5219 u22 22),Z1572,Z1572⟩,⟨(R u45 Z2331 45),(R Z6562 u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7832 u64 64) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3553,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z829 u78 78),(R Z4759 u78 78),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1863,(R (R Z5511 u23 23) u87 87),Z1863,Z1863⟩,⟨(R u49 Z2588 49),(R (R Z6995 u92 92) u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3762,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1142 u94 94),(R Z4958 u22 22),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2052,Z5624,Z2052,Z2052⟩,⟨(R Z2784 u126 126),(R (R Z7291 u64 64) u128 128),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z385,(R Z4061 u22 22),Z385,Z385⟩,⟨Z1367,(R Z5121 u78 78),Z1367,Z1367⟩,⟨(R u43 Z2245 43),Z6096,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2976,(R Z7644 u92 92),Z2976,Z2976⟩⟩,⟨⟨Z579,(R (R Z4376 u23 23) u87 87),Z579,Z579⟩,⟨(R Z1623 u87 87),Z5244,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6684,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3261 u128 128),(R (R Z7852 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3617,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z921 84),(R (R Z4814 u23 23) u87 87),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u109 Z1924 109),(R (R Z5531 u23 23) u87 87),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2651 u20 20),(R Z7066 u16 16),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z289,Z3826,Z289,Z289⟩,⟨Z1243,Z4983,Z1243,Z1243⟩,⟨Z2068,Z5701,Z2068,Z2068⟩,⟨Z2830,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2830,Z2830⟩⟩,⟨⟨Z455,(R (R Z4132 u22 22) u78 78),Z455,Z455⟩,⟨(R Z1411 u92 92),(R Z5154 u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2277 107),Z6226,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u43 Z3018 43),(R (R Z7681 u64 64) u128 128),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z617 u92 92),Z4421,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5288,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R (R Z2485 u104 104) u128 128),Z6761,(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,Z3352⟩⟩,⟨⟨⟨Z152,Z3660,Z152,Z152⟩,⟨(R u84 Z1019 84),Z4869,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1975,(R (R Z5562 u23 23) u87 87),Z1975,Z1975⟩,⟨Z2681,(R (R (R Z7162 u64 64) u104 104) u128 128),Z2681,Z2681⟩⟩,⟨⟨Z330,Z3863,Z330,Z330⟩,⟨(R u93 Z1293 93),Z5042,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2202,Z5785,Z2202,Z2202⟩,⟨Z2856,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2856,Z2856⟩⟩,⟨⟨Z495,(R Z4194 u22 22),Z495,Z495⟩,⟨(R u93 Z1504 93),(R Z5177 u78 78),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u109 Z2314 109),Z6440,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3075 u64 64),(R (R (R Z7762 u64 64) u92 92) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z741,Z4572,Z741,Z741⟩,⟨Z1771,(R (R (R Z5427 u22 22) u23 23) u87 87),Z1771,Z1771⟩,⟨(R u113 Z2514 113),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3451,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z750,Z4588,Z750,Z750⟩,⟨Z1777,(R Z5437 u22 22),Z1777,Z1777⟩,⟨(R u113 Z2519 113),(R Z6870 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z166 u20 20),Z3674,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1028 84),Z4891,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1988,(R (R Z5569 u23 23) u87 87),Z1988,Z1988⟩,⟨(R u113 Z2708 113),(R (R Z7172 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z344,Z3875,Z344,Z344⟩,⟨(R u30 Z1312 30),(R Z5061 u78 78),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u43 Z2212 43),Z5798,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2866 u64 64),(R (R Z7443 u64 64) u128 128),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z506 u78 78),Z4206,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R u93 Z1513 93) u94 94),(R Z5186 u78 78),(R (R u93 Z1513 93) u94 94),(R (R u93 Z1513 93) u94 94)⟩,⟨(R u109 Z2320 109),(R Z6472 u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3100 u92 92) u128 128),(R (R Z7802 u64 64) u128 128),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3498,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z811,Z4696,Z811,Z811⟩,⟨Z1838,(R Z5494 u22 22),Z1838,Z1838⟩,⟨(R u113 Z2553 113),(R (R Z6926 u16 16) u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z189,Z3718,Z189,Z189⟩,⟨(R Z1091 u87 87),Z4924,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2020,Z5595,Z2020,Z2020⟩,⟨(R u62 Z2748 62),(R Z7255 u92 92),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z369,(R (R Z3996 u23 23) u87 87),Z369,Z369⟩,⟨Z1343,(R (R (R Z5108 u23 23) u78 78) u87 87),Z1343,Z1343⟩,⟨(R u107 Z2233 107),Z6016,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2942,(R (R Z7525 u92 92) u104 104),Z2942,Z2942⟩⟩,⟨⟨(R u107 Z542 107),(R Z4348 u22 22),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R Z1593 u23 23) u29 29),(R (R Z5226 u23 23) u87 87),(R (R Z1593 u23 23) u29 29),(R (R Z1593 u23 23) u29 29)⟩,⟨(R u45 Z2336 45),Z6640,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u62 (R u30 Z3176 30) 62),(R Z7838 u104 104),(R u62 (R u30 Z3176 30) 62),(R u62 (R u30 Z3176 30) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3572,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4769 u22 22),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1886 u104 104),(R (R Z5516 u23 23) u87 87),(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨(R u113 Z2612 113),(R (R Z7021 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z256,Z3769,Z256,Z256⟩,⟨Z1201,(R Z4963 u22 22),Z1201,Z1201⟩,⟨Z2057,Z5646,Z2057,Z2057⟩,⟨Z2792,(R Z7336 u16 16),Z2792,Z2792⟩⟩,⟨⟨Z396,Z4072,Z396,Z396⟩,⟨Z1383,(R Z5130 u78 78),Z1383,Z1383⟩,⟨(R u43 Z2250 43),(R Z6148 u104 104),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2992,(R (R Z7666 u64 64) u128 128),Z2992,Z2992⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4385 u23 23) u87 87),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5255,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6708 u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3633,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z927,(R (R Z4823 u23 23) u87 87),Z927,Z927⟩,⟨Z1949,(R (R Z5546 u23 23) u87 87),Z1949,Z1949⟩,⟨(R u84 Z2664 84),Z7104,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R Z297 u78 78),Z3831,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1251 u87 87),Z4998,(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5761,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2838 u87 87),(R (R (R Z7382 u16 16) u64 64) u128 128),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z470,(R Z4144 u78 78),Z470,Z470⟩,⟨Z1419,(R Z5160 u78 78),Z1419,Z1419⟩,⟨(R u45 Z2301 45),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3037 107),(R (R (R Z7696 u64 64) u92 92) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u45 Z631 45),Z4468,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1742,Z5304,Z1742,Z1742⟩,⟨(R u49 Z2495 49),(R Z6775 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3460,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z755,Z4604,Z755,Z755⟩,⟨Z1781,(R Z5442 u22 22),Z1781,Z1781⟩,⟨(R u49 Z2524 49),(R (R Z6880 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u84 Z175 84),Z3682,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R (R u84 Z1037 84) u92 92),(R Z4908 u78 78),(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨(R Z1992 u104 104),(R (R Z5574 u23 23) u87 87),(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨(R u113 Z2718 113),(R Z7186 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z350 u87 87),Z3880,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u30 Z1318 30),(R Z5066 u78 78),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R u43 Z2219 43),Z5842,(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨Z2879,(R Z7462 u104 104),Z2879,Z2879⟩⟩,⟨⟨(R Z510 u78 78),Z4224,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R u93 Z1517 93) u94 94),(R Z5209 u22 22),(R (R u93 Z1517 93) u94 94),(R (R u93 Z1517 93) u94 94)⟩,⟨(R u109 Z2324 109),Z6488,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3104 u92 92) u128 128),(R (R Z7814 u64 64) u128 128),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3517,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z821,(R Z4736 u22 22),Z821,Z821⟩,⟨Z1849,(R Z5499 u22 22),Z1849,Z1849⟩,⟨(R u113 Z2557 113),(R Z6940 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3735,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1127,Z4932,Z1127,Z1127⟩,⟨(R Z2043 u104 104),Z5611,(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨Z2770,Z7274,Z2770,Z2770⟩⟩,⟨⟨(R Z377 u16 16),Z4020,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R (R Z1356 u92 92) u94 94),(R (R (R Z5112 u23 23) u78 78) u87 87),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u107 Z2238 107),Z6032,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u62 Z2957 62),(R (R Z7566 u64 64) u128 128),(R u62 Z2957 62),(R u62 Z2957 62)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4359 u22 22),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1604,(R (R Z5231 u23 23) u87 87),Z1604,Z1604⟩,⟨(R u109 Z2356 109),(R Z6666 u104 104),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3232 u64 64),(R (R (R Z7842 u64 64) u104 104) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3585,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z883,(R Z4800 u22 22),Z883,Z883⟩,⟨Z1890,(R (R Z5522 u23 23) u87 87),Z1890,Z1890⟩,⟨(R u113 Z2617 113),(R (R Z7030 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3799,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R (R (R Z1224 u20 20) u22 22) u23 23),(R (R Z4969 u23 23) u87 87),(R (R (R Z1224 u20 20) u22 22) u23 23),(R (R (R Z1224 u20 20) u22 22) u23 23)⟩,⟨Z2061,Z5664,Z2061,Z2061⟩,⟨(R Z2810 u23 23),(R (R (R Z7342 u16 16) u64 64) u128 128),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R Z404 u104 104),Z4088,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1398,(R Z5137 u78 78),Z1398,Z1398⟩,⟨(R u107 Z2270 107),(R Z6172 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z2997 u126 126),(R Z7673 u104 104),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z604,(R (R Z4397 u23 23) u87 87),Z604,Z604⟩,⟨(R (R (R Z1674 u92 92) u94 94) u128 128),Z5270,(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6724,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3644,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z960 u20 20),Z4830,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1959,(R (R Z5553 u23 23) u87 87),Z1959,Z1959⟩,⟨(R u84 Z2669 84),Z7148,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z302,Z3837,Z302,Z302⟩,⟨(R Z1279 u29 29),Z5013,(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2155,Z5768,Z2155,Z2155⟩,⟨Z2843,(R (R Z7386 u16 16) u104 104),Z2843,Z2843⟩⟩,⟨⟨Z477,(R Z4160 u78 78),Z477,Z477⟩,⟨Z1426,(R Z5166 u78 78),Z1426,Z1426⟩,⟨(R u45 Z2307 45),(R Z6380 u104 104),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u107 Z3045 107),(R Z7743 u92 92),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4484,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1749,(R (R (R Z5419 u22 22) u23 23) u87 87),Z1749,Z1749⟩,⟨(R u113 Z2507 113),(R (R Z6792 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3465,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z772,Z4628,Z772,Z772⟩,⟨Z1807,(R Z5449 u22 22),Z1807,Z1807⟩,⟨(R u49 Z2529 49),(R Z6891 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u84 Z179 84),Z3688,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R u84 Z1041 84) u92 92),(R Z4913 u78 78),(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨Z1996,(R (R Z5580 u23 23) u87 87),Z1996,Z1996⟩,⟨(R u113 Z2726 113),Z7200,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z354,Z3884,Z354,Z354⟩,⟨Z1322,(R Z5070 u78 78),Z1322,Z1322⟩,⟨(R u43 Z2224 43),Z5953,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R (R Z2890 u104 104) u128 128),(R Z7474 u104 104),(R (R Z2890 u104 104) u128 128),(R (R Z2890 u104 104) u128 128)⟩⟩,⟨⟨(R u43 Z519 43),(R (R (R Z4313 u22 22) u23 23) u87 87),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u62 (R u30 Z1535 30) 62),(R Z5216 u22 22),(R u62 (R u30 Z1535 30) 62),(R u62 (R u30 Z1535 30) 62)⟩,⟨(R u109 Z2328 109),(R Z6540 u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u62 (R u45 Z3113 45) 62),(R (R Z7826 u64 64) u128 128),(R u62 (R u45 Z3113 45) 62),(R u62 (R u45 Z3113 45) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3546,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z825 u78 78),(R Z4755 u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1858,(R Z5505 u22 22),Z1858,Z1858⟩,⟨(R u49 Z2578 49),Z6974,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3759,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1134,(R Z4953 u22 22),Z1134,Z1134⟩,⟨Z2048,Z5616,Z2048,Z2048⟩,⟨Z2779,(R Z7280 u104 104),Z2779,Z2779⟩⟩,⟨⟨Z381,(R Z4050 u78 78),Z381,Z381⟩,⟨Z1361,(R Z5118 u78 78),Z1361,Z1361⟩,⟨Z2242,Z6076,Z2242,Z2242⟩,⟨(R u62 Z2963 62),(R (R (R Z7622 u64 64) u104 104) u128 128),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4372 u23 23) u87 87),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u93 Z1611 93),Z5239,(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨Z2382,Z6676,Z2382,Z2382⟩,⟨Z3255,(R (R Z7848 u64 64) u128 128),Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z88,Z3613,Z88,Z88⟩,⟨(R Z907 u20 20),(R Z4810 u22 22),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u45 Z1905 45),(R (R Z5527 u23 23) u87 87),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2640,(R (R Z7052 u64 64) u128 128),Z2640,Z2640⟩⟩,⟨⟨Z276,Z3813,Z276,Z276⟩,⟨(R u84 Z1240 84),(R (R Z4978 u23 23) u87 87),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2065,Z5671,Z2065,Z2065⟩,⟨Z2819,(R (R Z7360 u16 16) u92 92),Z2819,Z2819⟩⟩,⟨⟨Z429,Z4108,Z429,Z429⟩,⟨(R Z1408 u92 92),(R Z5151 u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2274 107),Z6208,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u43 Z3009 43),(R (R (R Z7677 u64 64) u104 104) u128 128),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z614 u92 92),(R (R Z4408 u23 23) u87 87),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1678,Z5276,Z1678,Z1678⟩,⟨(R (R Z2482 u104 104) u128 128),(R (R Z6747 u64 64) u128 128),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,Z3337⟩⟩,⟨⟨⟨Z141,Z3653,Z141,Z141⟩,⟨(R Z988 u87 87),Z4861,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1966,(R (R Z5559 u23 23) u87 87),Z1966,Z1966⟩,⟨(R u84 Z2673 84),(R Z7158 u104 104),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z318,Z3860,Z318,Z318⟩,⟨(R u93 Z1286 93),Z5017,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2178,Z5776,Z2178,Z2178⟩,⟨Z2850,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2850,Z2850⟩⟩,⟨⟨Z484,(R Z4176 u78 78),Z484,Z484⟩,⟨(R Z1435 u20 20),(R Z5172 u78 78),(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨(R u45 Z2311 45),Z6424,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3067,(R (R (R Z7753 u64 64) u92 92) u128 128),Z3067,Z3067⟩⟩,⟨⟨(R u30 Z688 30),Z4556,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1768,(R (R (R Z5424 u22 22) u23 23) u87 87),Z1768,Z1768⟩,⟨(R u113 Z2511 113),(R Z6823 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3491,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z776,Z4656,Z776,Z776⟩,⟨(R u107 Z1827 107),(R Z5477 u22 22),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2549 113),(R (R Z6916 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u84 Z184 84),Z3712,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R (R Z1067 u22 22) u29 29),(R Z4918 u78 78),(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,⟨Z2012,Z5590,Z2012,Z2012⟩,⟨Z2737,(R (R Z7237 u64 64) u128 128),Z2737,Z2737⟩⟩,⟨⟨Z360,Z3926,Z360,Z360⟩,⟨(R u30 Z1326 30),(R (R (R Z5103 u23 23) u78 78) u87 87),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u107 Z2228 107),Z5976,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2916,Z7484,Z2916,Z2916⟩⟩,⟨⟨(R u43 Z528 43),(R Z4321 u22 22),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1578,(R Z5221 u22 22),Z1578,Z1578⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R (R Z6566 u64 64) u92 92) u128 128),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7833 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3555,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4760 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1866,(R (R Z5512 u23 23) u87 87),Z1866,Z1866⟩,⟨(R u113 Z2602 113),(R (R (R Z7000 u64 64) u92 92) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3763,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1143 u94 94),(R Z4959 u22 22),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2053,Z5625,Z2053,Z2053⟩,⟨(R Z2785 u126 126),(R (R Z7292 u64 64) u128 128),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z387,(R Z4062 u22 22),Z387,Z387⟩,⟨Z1368,(R Z5122 u78 78),Z1368,Z1368⟩,⟨(R u43 Z2246 43),(R (R Z6100 u64 64) u128 128),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2982,(R (R Z7646 u92 92) u104 104),Z2982,Z2982⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4381 u23 23) u87 87),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1625,Z5246,Z1625,Z1625⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6692,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R Z3262 u128 128)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3618,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z922 84),(R (R Z4816 u23 23) u87 87),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u109 Z1930 109),(R (R Z5542 u23 23) u87 87),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2659,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2659,Z2659⟩⟩,⟨⟨Z292,Z3827,Z292,Z292⟩,⟨(R u84 Z1244 84),Z4987,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2069,Z5754,Z2069,Z2069⟩,⟨Z2834,(R (R Z7377 u16 16) u104 104),Z2834,Z2834⟩⟩,⟨⟨Z459,(R (R (R Z4134 u23 23) u78 78) u87 87),Z459,Z459⟩,⟨Z1412,(R Z5156 u78 78),Z1412,Z1412⟩,⟨(R u107 Z2278 107),(R (R Z6256 u16 16) u92 92),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u107 Z3028 107),Z7682,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z618,Z4423,Z618,Z618⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5291,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R (R Z2486 u104 104) u128 128),(R (R Z6763 u64 64) u128 128),(R (R Z2486 u104 104) u128 128),(R (R Z2486 u104 104) u128 128)⟩,Z3357⟩⟩,⟨⟨⟨Z156,Z3661,Z156,Z156⟩,⟨(R u84 Z1021 84),Z4872,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1976,(R (R Z5563 u23 23) u87 87),Z1976,Z1976⟩,⟨(R u49 Z2682 49),Z7167,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z331,Z3866,Z331,Z331⟩,⟨(R u93 Z1299 93),Z5048,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2203,Z5787,Z2203,Z2203⟩,⟨Z2859,(R Z7417 u104 104),Z2859,Z2859⟩⟩,⟨⟨Z499,(R Z4196 u22 22),Z499,Z499⟩,⟨(R u93 Z1505 93),(R Z5178 u78 78),(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u109 Z2315 109),Z6444,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3077 u64 64),(R Z7764 u92 92),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z746 u16 16),Z4576,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1772,(R (R (R Z5428 u22 22) u23 23) u87 87),Z1772,Z1772⟩,⟨(R u113 Z2515 113),(R Z6857 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3452,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z751,Z4592,Z751,Z751⟩,⟨Z1778,(R Z5438 u22 22),Z1778,Z1778⟩,⟨(R u113 Z2521 113),(R Z6871 u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3675,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u84 Z1031 84),Z4897,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1989,(R (R Z5571 u23 23) u87 87),Z1989,Z1989⟩,⟨(R u113 Z2712 113),(R (R Z7178 u16 16) u92 92),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z347 u87 87),Z3876,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u30 Z1313 30),(R Z5063 u78 78),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R u43 Z2213 43),Z5806,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2867,(R (R Z7447 u92 92) u104 104),Z2867,Z2867⟩⟩,⟨⟨(R Z507 u78 78),Z4208,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R u93 Z1514 93) u94 94),(R Z5189 u78 78),(R (R u93 Z1514 93) u94 94),(R (R u93 Z1514 93) u94 94)⟩,⟨(R u109 Z2321 109),Z6480,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z7803 u104 104),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3500,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z812,Z4708,Z812,Z812⟩,⟨Z1840,(R Z5495 u22 22),Z1840,Z1840⟩,⟨(R u113 Z2554 113),(R Z6928 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3719,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1122,Z4925,Z1122,Z1122⟩,⟨Z2021,Z5597,Z2021,Z2021⟩,⟨(R u62 Z2751 62),(R (R (R Z7256 u64 64) u92 92) u128 128),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z372,Z4004,Z372,Z372⟩,⟨Z1353,(R (R (R Z5109 u23 23) u78 78) u87 87),Z1353,Z1353⟩,⟨(R u107 Z2234 107),Z6020,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2946,(R Z7528 u92 92),Z2946,Z2946⟩⟩,⟨⟨(R u107 Z545 107),(R Z4352 u22 22),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u93 Z1599 93),(R (R Z5228 u23 23) u87 87),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6648,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨(R (R u62 Z3179 62) u64 64),(R (R (R Z7839 u64 64) u104 104) u128 128),(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3575,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4770 u23 23) u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1887,(R (R Z5517 u23 23) u87 87),Z1887,Z1887⟩,⟨(R u113 Z2613 113),(R Z7023 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z258,Z3773,Z258,Z258⟩,⟨Z1221,(R Z4965 u22 22),Z1221,Z1221⟩,⟨Z2058,Z5649,Z2058,Z2058⟩,⟨Z2795,(R (R Z7337 u16 16) u104 104),Z2795,Z2795⟩⟩,⟨⟨Z400,Z4076,Z400,Z400⟩,⟨Z1384,(R Z5132 u78 78),Z1384,Z1384⟩,⟨(R u43 Z2251 43),Z6152,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z2993 u126 126),(R Z7667 u104 104),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z592,(R (R Z4388 u23 23) u87 87),Z592,Z592⟩,⟨Z1659,Z5257,Z1659,Z1659⟩,⟨Z2435,Z6713,Z2435,Z2435⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3635,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z934,(R (R Z4825 u23 23) u87 87),Z934,Z934⟩,⟨Z1950,(R (R Z5547 u23 23) u87 87),Z1950,Z1950⟩,⟨Z2665,(R Z7108 u92 92),Z2665,Z2665⟩⟩,⟨⟨(R Z298 u78 78),Z3832,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1254,Z4999,Z1254,Z1254⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5763,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2839 u87 87),(R (R Z7383 u16 16) u104 104),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z471,(R Z4152 u78 78),Z471,Z471⟩,⟨Z1420,(R Z5162 u78 78),Z1420,Z1420⟩,⟨(R u45 Z2303 45),(R Z6325 u104 104),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u107 Z3041 107),(R (R (R Z7722 u64 64) u104 104) u128 128),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u45 Z633 45),Z4474,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1743,Z5306,Z1743,Z1743⟩,⟨(R u49 Z2496 49),(R Z6776 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3462,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z756,Z4608,Z756,Z756⟩,⟨Z1782,(R Z5445 u22 22),Z1782,Z1782⟩,⟨(R u49 Z2525 49),(R (R Z6883 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z176,Z3683,Z176,Z176⟩,⟨(R u84 Z1038 84),(R Z4909 u78 78),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R Z1993 u104 104),(R (R Z5576 u23 23) u87 87),(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨(R u113 Z2719 113),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z351 u87 87),Z3881,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u30 Z1319 30),(R Z5067 u78 78),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R u43 Z2221 43),Z5846,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R (R Z2887 u104 104) u128 128),(R (R Z7467 u64 64) u128 128),(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨(R Z511 u78 78),Z4232,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u93 Z1518 93),(R Z5210 u22 22),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u109 Z2325 109),(R (R Z6490 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3105,(R (R Z7816 u64 64) u128 128),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3519,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z822,(R (R Z4737 u23 23) u87 87),Z822,Z822⟩,⟨Z1850,(R Z5500 u22 22),Z1850,Z1850⟩,⟨(R u113 Z2558 113),Z6944,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3737,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1128,Z4934,Z1128,Z1128⟩,⟨(R Z2044 u104 104),Z5612,(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨Z2772,Z7276,Z2772,Z2772⟩⟩,⟨⟨(R Z378 u16 16),Z4032,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1358 u94 94),(R (R (R Z5114 u23 23) u78 78) u87 87),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u107 Z2239 107),Z6036,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u62 Z2958 62),(R Z7572 u104 104),(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4369 u23 23) u87 87),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1605,(R (R Z5232 u23 23) u87 87),Z1605,Z1605⟩,⟨(R u109 Z2357 109),(R (R (R Z6669 u64 64) u104 104) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3234 u64 64),Z7843,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3602,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z904 u20 20) u22 22),(R Z4801 u22 22),(R (R Z904 u20 20) u22 22),(R (R Z904 u20 20) u22 22)⟩,⟨(R u45 Z1892 45),(R (R Z5523 u23 23) u87 87),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2628,(R (R Z7033 u64 64) u128 128),Z2628,Z2628⟩⟩,⟨⟨(R Z271 u22 22),Z3800,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R (R Z1227 u20 20) u22 22),(R (R Z4973 u23 23) u87 87),(R (R Z1227 u20 20) u22 22),(R (R Z1227 u20 20) u22 22)⟩,⟨Z2062,Z5665,Z2062,Z2062⟩,⟨Z2815,(R (R Z7343 u16 16) u92 92),Z2815,Z2815⟩⟩,⟨⟨(R Z405 u104 104),Z4092,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1399,(R Z5148 u78 78),Z1399,Z1399⟩,⟨(R u107 Z2271 107),Z6184,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z2998 u126 126),(R Z7674 u104 104),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨Z609,(R (R Z4399 u23 23) u87 87),Z609,Z609⟩,⟨(R (R Z1675 u94 94) u128 128),Z5271,(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6730 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3649,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z970 84),Z4835,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1962,(R (R Z5555 u23 23) u87 87),Z1962,Z1962⟩,⟨(R u84 Z2670 84),(R (R Z7151 u64 64) u128 128),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z305,Z3854,Z305,Z305⟩,⟨(R u93 Z1281 93),Z5014,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2175,Z5769,Z2175,Z2175⟩,⟨Z2844,(R (R (R (R Z7387 u16 16) u64 64) u104 104) u128 128),Z2844,Z2844⟩⟩,⟨⟨Z478,(R Z4166 u78 78),Z478,Z478⟩,⟨Z1429,(R Z5167 u78 78),Z1429,Z1429⟩,⟨(R u45 Z2308 45),Z6384,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3047,(R Z7744 u92 92),Z3047,Z3047⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4492,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1754,(R (R (R Z5421 u22 22) u23 23) u87 87),Z1754,Z1754⟩,⟨(R u113 Z2508 113),(R (R Z6817 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3401⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3467,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z773,Z4632,Z773,Z773⟩,⟨(R u107 Z1815 107),(R Z5450 u22 22),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2530 49),(R Z6895 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u84 Z181 84),Z3707,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R (R Z1063 u22 22) u23 23) u29 29),(R Z4914 u78 78),(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R (R Z1063 u22 22) u23 23) u29 29)⟩,⟨Z2006,(R (R Z5581 u23 23) u87 87),Z2006,Z2006⟩,⟨Z2731,(R (R Z7201 u64 64) u128 128),Z2731,Z2731⟩⟩,⟨⟨Z356,Z3885,Z356,Z356⟩,⟨Z1323,(R Z5072 u78 78),Z1323,Z1323⟩,⟨(R u43 Z2225 43),Z5956,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R Z2891 u104 104) u128 128),(R Z7475 u104 104),(R (R Z2891 u104 104) u128 128),(R (R Z2891 u104 104) u128 128)⟩⟩,⟨⟨(R u43 Z521 43),(R (R (R Z4314 u22 22) u23 23) u87 87),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u62 (R u30 Z1538 30) 62),(R Z5217 u22 22),(R u62 (R u30 Z1538 30) 62),(R u62 (R u30 Z1538 30) 62)⟩,⟨Z2329,(R (R Z6548 u92 92) u104 104),Z2329,Z2329⟩,⟨(R u109 Z3143 109),(R (R Z7829 u64 64) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3547,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z826 u78 78),(R Z4756 u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1859,(R Z5507 u22 22),Z1859,Z1859⟩,⟨(R u49 Z2579 49),(R Z6976 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3760,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1137,(R Z4954 u22 22),Z1137,Z1137⟩,⟨Z2050,Z5617,Z2050,Z2050⟩,⟨(R Z2781 u126 126),(R (R (R Z7282 u64 64) u104 104) u128 128),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z382,(R Z4052 u78 78),Z382,Z382⟩,⟨Z1362,(R Z5119 u78 78),Z1362,Z1362⟩,⟨(R u43 Z2243 43),Z6084,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u62 Z2965 62),(R (R Z7632 u64 64) u128 128),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z559,(R (R Z4373 u23 23) u87 87),Z559,Z559⟩,⟨(R u93 Z1614 93),Z5241,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6680,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3258 u128 128),(R (R Z7850 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3614,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z908 u22 22),(R Z4812 u22 22),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1913,(R (R Z5528 u23 23) u87 87),Z1913,Z1913⟩,⟨Z2645,(R Z7056 u16 16),Z2645,Z2645⟩⟩,⟨⟨Z283,Z3818,Z283,Z283⟩,⟨Z1241,Z4979,Z1241,Z1241⟩,⟨Z2066,Z5674,Z2066,Z2066⟩,⟨Z2821,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),Z2821,Z2821⟩⟩,⟨⟨(R u65 Z434 65),Z4120,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1409 u92 92),(R Z5152 u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2275 107),Z6216,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u43 Z3011 43),Z7678,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4412 u23 23) u87 87),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5279,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2483 u104 104),(R Z6748 u16 16),(R Z2483 u104 104),(R Z2483 u104 104)⟩,Z3339⟩⟩,⟨⟨⟨Z146,Z3654,Z146,Z146⟩,⟨(R u84 Z1016 84),Z4867,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1967,(R (R Z5560 u23 23) u87 87),Z1967,Z1967⟩,⟨(R u84 Z2674 84),(R Z7159 u104 104),(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R Z323 u23 23),Z3861,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u93 Z1287 93),Z5020,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2195,Z5778,Z2195,Z2195⟩,⟨Z2852,(R Z7395 u16 16),Z2852,Z2852⟩⟩,⟨⟨Z488,(R Z4178 u78 78),Z488,Z488⟩,⟨(R Z1439 u20 20),(R Z5173 u78 78),(R Z1439 u20 20),(R Z1439 u20 20)⟩,⟨(R u45 Z2312 45),(R Z6428 u104 104),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3073 u64 64),(R (R Z7757 u92 92) u104 104),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z693 u16 16),Z4560,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1769,(R (R (R Z5425 u22 22) u23 23) u87 87),Z1769,Z1769⟩,⟨(R u113 Z2512 113),Z6824,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3493,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z808,Z4676,Z808,Z808⟩,⟨(R u107 Z1828 107),(R Z5480 u22 22),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2550 113),(R Z6920 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z185,Z3713,Z185,Z185⟩,⟨(R u93 Z1076 93),(R Z4920 u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2015,Z5592,Z2015,Z2015⟩,⟨(R u62 Z2742 62),Z7246,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z363,Z3934,Z363,Z363⟩,⟨Z1327,(R (R (R Z5105 u23 23) u78 78) u87 87),Z1327,Z1327⟩,⟨(R u107 Z2229 107),Z5980,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u113 Z2921 113),(R (R Z7487 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4324 u22 22),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1579,(R (R Z5222 u23 23) u87 87),Z1579,Z1579⟩,⟨(R u45 Z2333 45),(R (R (R Z6568 u64 64) u92 92) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7834 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3557,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4764 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1879,(R (R Z5513 u23 23) u87 87),Z1879,Z1879⟩,⟨(R u113 Z2603 113),(R Z7010 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z244,Z3764,Z244,Z244⟩,⟨(R Z1145 u94 94),(R Z4960 u22 22),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2054,Z5629,Z2054,Z2054⟩,⟨(R Z2786 u126 126),(R (R Z7297 u16 16) u92 92),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z390,(R Z4063 u22 22),Z390,Z390⟩,⟨Z1369,(R Z5124 u78 78),Z1369,Z1369⟩,⟨(R u43 Z2247 43),Z6124,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2986,(R Z7648 u92 92),Z2986,Z2986⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4382 u23 23) u87 87),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u30 Z1626 30),Z5248,(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6694,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3263⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3619,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z923 84),(R (R Z4817 u23 23) u87 87),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u109 Z1931 109),(R (R Z5543 u23 23) u87 87),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2660,(R Z7076 u104 104),Z2660,Z2660⟩⟩,⟨⟨(R Z294 u78 78),Z3828,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u84 Z1245 84),Z4988,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5755,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2835 u87 87),(R Z7379 u16 16),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z460,(R (R (R Z4135 u23 23) u78 78) u87 87),Z460,Z460⟩,⟨Z1414,(R Z5157 u78 78),Z1414,Z1414⟩,⟨Z2294,(R Z6284 u16 16),Z2294,Z2294⟩,⟨(R u107 Z3031 107),(R (R Z7684 u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u45 Z622 45),Z4432,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5299,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2490 49),(R Z6767 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3372⟩⟩,⟨⟨⟨Z159,Z3670,Z159,Z159⟩,⟨(R u84 Z1022 84),Z4876,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1979,(R (R Z5565 u23 23) u87 87),Z1979,Z1979⟩,⟨(R u49 Z2687 49),(R (R Z7169 u64 64) u128 128),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z333,Z3868,Z333,Z333⟩,⟨Z1304,Z5050,Z1304,Z1304⟩,⟨Z2204,Z5789,Z2204,Z2204⟩,⟨(R Z2861 u64 64),(R Z7428 u104 104),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z500,(R (R Z4198 u23 23) u87 87),Z500,Z500⟩,⟨(R u93 Z1506 93),(R Z5180 u78 78),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u109 Z2316 109),(R (R Z6448 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3078 u64 64),(R (R (R Z7765 u64 64) u92 92) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4580,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1773,(R (R (R Z5430 u22 22) u23 23) u87 87),Z1773,Z1773⟩,⟨(R u113 Z2516 113),Z6859,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3436⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32617 ok32617)
