import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1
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
private def s38094 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424553) (lf 1098979475960266808) (lf 57349)) (node (lf 99517413499013) (lf 9297870661063897497616) (lf 99517413499013) (lf 99517413499013)) (node (lf 1695947) (lf 9298167929425630068808) (lf 1695947) (lf 1695947)) (node (lf 108807751488355205487820840) (lf 11812323342) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 9731907717) (lf 3342701) (lf 134154378182736) (lf 9731907717)) (node (lf 8707655931444491223180) (lf 138546786926620) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 132506252353743) (lf 122608164274236) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203907735759) (lf 130851816718356) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 79724190736521) (lf 131952334995484) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702591025301) (lf 7379508364282998194206) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101272277) (lf 846764700003172360) (lf 15101272277) (lf 15101272277)) (node (lf 136905641205941) (lf 15973220462) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14563844233) (lf 954873085252239432) (lf 14563844233) (lf 14563844233)) (node (lf 17114325151) (lf 1117024657037197352) (lf 17114325151) (lf 17114325151)) (node (lf 1013431976714698912) (lf 855774098549407756) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 139105067245757) (lf 1062946280223637542) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 1335443) (lf 3506487) (lf 13960085584) (lf 1335443)) (node (lf 22542605918217) (lf 8264952072126085890064) (lf 22542605918217) (lf 22542605918217)) (node (lf 15906513037) (lf 9298239990318203011150) (lf 15906513037) (lf 15906513037)) (node (lf 1117024664621465800) (lf 130851414065166) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 13624500363) (lf 3473785) (lf 13624500363) (lf 13624500363)) (node (lf 131953275011216) (lf 1116991671687872540) (lf 131953275011216) (lf 131953275011216)) (node (lf 1728707) (lf 14161362986) (lf 1728707) (lf 1728707)) (node (lf 13577312605488510992464) (lf 828753601639153702) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 97317584773257) (lf 900827138461597726) (lf 97317584773257) (lf 97317584773257)) (node (lf 466997) (lf 8855364983772758523934) (lf 466997) (lf 466997)) (node (lf 1007691) (lf 8781397851398063046664) (lf 1007691) (lf 1007691)) (node (lf 16712130803) (lf 8707628904894762926116) (lf 16712130803) (lf 16712130803))) (node (node (lf 2080595987) (lf 1144030866671910996) (lf 2080595987) (lf 2080595987)) (node (lf 14295834821) (lf 9150512896649229615148) (lf 14295834821) (lf 14295834821)) (node (lf 1892515) (lf 828759097855115276) (lf 1892515) (lf 1892515)) (node (lf 140204578889967) (lf 107763280150566) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 13221568645) (lf 3457353) (lf 127555295051826) (lf 13221568645)) (node (lf 1053936882281627786) (lf 9150539902853831098384) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 100949364644900102929432590) (lf 9298240000213807661152) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727060930661) (lf 7674584206371291693076) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9731940485) (lf 89619861569552) (lf 9731940485) (lf 9731940485)) (node (lf 33538661834773) (lf 1008922871206674460) (lf 33538661834773) (lf 33538661834773)) (node (lf 9003002017000365523092) (lf 14966784056) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8892402629997261095088) (lf 103365905481788) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 46731190509587) (lf 1144003926154002462) (lf 46731190509587) (lf 46731190509587)) (node (lf 12685041835) (lf 9298275992726942973982) (lf 12685041835) (lf 12685041835)) (node (lf 9224371956932425629850) (lf 7674692286165279014920) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905641238713) (lf 9002812838871671652388) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1288081172555055118) (lf 1144046255204073507) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 8486430125394151096454) (lf 9372080991117006307372) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852564517) (lf 103363488743436) (lf 7852564517) (lf 7852564517)) (node (lf 3227913) (lf 11812552746) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10134610055) (lf 3408225) (lf 114361826410556) (lf 10134610055)) (node (lf 103915460059301) (lf 900806791724777500) (lf 103915460059301) (lf 103915460059301)) (node (lf 62127843434569) (lf 950360685974847502) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104127590573) (lf 6936777493816350752788) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 113810124955783) (lf 1144021517400522768) (lf 113810124955783) (lf 113810124955783)) (node (lf 93091568025198314593222676) (lf 810734797835272222) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 2023635) (lf 6051162634893771505672) (lf 2023635) (lf 2023635)) (node (lf 66528306045013) (lf 12349341752) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 188423) (lf 927836092177694764) (lf 188423) (lf 188423)) (node (lf 1126004372394033306) (lf 1135006070465789992) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1040479) (lf 738678309214519308) (lf 1040479) (lf 1040479)) (node (lf 16980599019) (lf 8560226089090658467876) (lf 16980599019) (lf 16980599019))) (node (node (lf 123156108132496) (lf 900799095143366672) (lf 123156108132496) (lf 123156108132496)) (node (lf 128107132035269) (lf 9371900851529957670964) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577798375) (lf 882793497424855054) (lf 16577798375) (lf 16577798375)) (node (lf 3391773) (lf 129753781469226) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1106053) (lf 3440943) (lf 936852088397889596) (lf 1106053)) (node (lf 1026919682631049378) (lf 954842291477217296) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 13893197963) (lf 9298276015816687157320) (lf 13893197963) (lf 13893197963)) (node (lf 108807751488355205353373736) (lf 103363622961166) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1138699) (lf 3457393) (lf 130857722298476) (lf 1138699)) (node (lf 2886000655) (lf 927836086473162780) (lf 2886000655) (lf 2886000655)) (node (lf 16174948553) (lf 130856044986478) (lf 16174948553) (lf 16174948553)) (node (lf 1144046262788374758) (lf 96768030408740) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 88520417992841) (lf 138549404860444) (lf 88520417992841) (lf 88520417992841)) (node (lf 134702322458773) (lf 9150395795362336374814) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101272265) (lf 10738532360) (lf 15101272265) (lf 15101272265)) (node (lf 139104664330421) (lf 6936723459416915230756) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14564139169) (lf 1144024267454660680) (lf 14564139169) (lf 14564139169)) (node (lf 21475328056) (lf 1144050653250650152) (lf 21475328056) (lf 21475328056)) (node (lf 942181) (lf 90169349013516) (lf 942181) (lf 942181)) (node (lf 139104127525053) (lf 6936804525309719674918) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1409359877) (lf 3440961) (lf 1071986465498316908) (lf 1409359877)) (node (lf 57727112241161) (lf 9371756716550672252944) (lf 57727112241161) (lf 57727112241161)) (node (lf 15906611341) (lf 9372081009808703979598) (lf 15906611341) (lf 15906611341)) (node (lf 16040960235) (lf 765699907515662356) (lf 16040960235) (lf 16040960235))) (node (node (lf 15944059559941) (lf 3219847) (lf 15944059559941) (lf 15944059559941)) (node (lf 7717953587) (lf 954873077803057180) (lf 7717953587) (lf 7717953587)) (node (lf 64327135043605) (lf 14161526960) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192107241) (lf 11141382182) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 6493974569610265067656) (lf 954870333990141982) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 991289) (lf 8265096195010743402526) (lf 991289) (lf 991289)) (node (lf 1810635) (lf 828759097586679816) (lf 1810635) (lf 1810635)) (node (lf 17114783975) (lf 846773497975242788) (lf 17114783975) (lf 17114783975))) (node (node (lf 1302683) (lf 1117015865977405536) (lf 1302683) (lf 1302683)) (node (lf 15369674949) (lf 9150539918246993887276) (lf 15369674949) (lf 15369674949)) (node (lf 1990851) (lf 1044931879969292300) (lf 1990851) (lf 1990851)) (node (lf 1148555360443547838) (lf 9003056034351061729318) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 11074183301) (lf 3457359) (lf 9002857885863061717048) (lf 11074183301)) (node (lf 59926403964965) (lf 9150593946049359642640) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912858267791) (lf 9372081019704308629600) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104396091627) (lf 792724803814735892) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1171471) (lf 107212047712272) (lf 1171471) (lf 1171471)) (node (lf 64324987412501) (lf 1144030862041055260) (lf 64324987412501) (lf 64324987412501)) (node (lf 679959) (lf 116012436930640) (lf 679959) (lf 679959)) (node (lf 1990771) (lf 127555161292904) (lf 1990771) (lf 1990771))) (node (node (lf 10182836931262867980292) (lf 107213926793256) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16845873323) (lf 900814488306286632) (lf 16845873323) (lf 16845873323)) (node (lf 6510321693) (lf 12751798280) (lf 6510321693) (lf 6510321693)) (node (lf 1121531563521802424) (lf 8707691955289546227748) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 105014166282391) (lf 1135043453861691427) (lf 105014166282391) (lf 105014166282391)) (node (lf 57729259970569) (lf 9298059832039456702516) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241477) (lf 114358605185036) (lf 15638241477) (lf 15638241477)) (node (lf 3178765) (lf 101166478721066) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13356032135) (lf 3514795) (lf 134153036005436) (lf 13356032135)) (node (lf 130303739125901) (lf 1080950779503951900) (lf 130303739125901) (lf 130303739125901)) (node (lf 62127843434513) (lf 122606285127700) (lf 62127843434513) (lf 62127843434513)) (node (lf 1957999) (lf 6936804515414115024916) (lf 1957999) (lf 1957999))) (node (node (lf 927828394321764490) (lf 94568939094044) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 134702591025331) (lf 1080950779504033822) (lf 134702591025331) (lf 134702591025331)) (node (lf 1826967) (lf 76974940848136) (lf 1826967) (lf 1826967)) (node (lf 112434528969722038816768052) (lf 1071960076145508412) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10671546515) (lf 1135001675037114412) (lf 10671546515) (lf 10671546515)) (node (lf 8389107765) (lf 1080977167783411752) (lf 8389107765) (lf 8389107765)) (node (lf 2089183) (lf 828750301762093068) (lf 2089183) (lf 2089183)) (node (lf 2089211) (lf 9003056033251550101540) (lf 2089211) (lf 2089211))) (node (node (lf 417827) (lf 1080943082922541072) (lf 417827) (lf 417827)) (node (lf 128106595131529) (lf 9371954894725486215220) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911047) (lf 90169483231246) (lf 16040911047) (lf 16040911047)) (node (lf 3359007) (lf 846774598292176946) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1597573) (lf 3162419) (lf 12617908284) (lf 1597573)) (node (lf 335911) (lf 1134986279256391696) (lf 335911) (lf 335911)) (node (lf 15906463941) (lf 8855392031758801862734) (lf 15906463941) (lf 15906463941)) (node (lf 136905372803301) (lf 107761669537806) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9597722763) (lf 3178869) (lf 9597722763) (lf 9597722763)) (node (lf 166029074677774) (lf 1116987273641295900) (lf 166029074677774) (lf 166029074677774)) (node (lf 16174948497) (lf 1826976) (lf 16174948497) (lf 16174948497)) (node (lf 1144045712696983758) (lf 1044925284241702948) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 114909770817679) (lf 89620801191966) (lf 114909770817679) (lf 114909770817679)) (node (lf 9002857885867424645268) (lf 7822320294045380313118) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1777865) (lf 855774098280972296) (lf 1777865) (lf 1777865)) (node (lf 9298276040563618382004) (lf 91270471270436) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 972878685320429716) (lf 1008919579315667022) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 565315) (lf 8855247897879028072492) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 6567806579146423091212) (lf 1892581) (lf 1892581)) (node (lf 1139548160517701820) (lf 8781478932684030279718) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 2483134469) (lf 3547567) (lf 6936804531906789441586) (lf 2483134469)) (node (lf 57728185999369) (lf 9371846788543219826704) (lf 57728185999369) (lf 57728185999369)) (node (lf 1062970472298791052) (lf 9371954912317672259668) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 16846282987) (lf 1044923084413141012) (lf 16846282987) (lf 16846282987))) (node (node (lf 9887652990688889487364) (lf 3441021) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16308920467) (lf 1135017065582231580) (lf 16308920467) (lf 16308920467)) (node (lf 102762974726246480931749908) (lf 129756533489772) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507192074417) (lf 846770199171924010) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3422724115) (lf 1080953531370700830) (lf 3422724115) (lf 3422724115)) (node (lf 66524279119913) (lf 9371900839435329765406) (lf 66524279119913) (lf 66524279119913)) (node (lf 2056415) (lf 1062946278210371592) (lf 2056415) (lf 2056415)) (node (lf 13872496543863466164280) (lf 1044931881579905060) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10478020865789331144716) (lf 1135030264486920288) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1630279) (lf 9150593961442522431532) (lf 1630279) (lf 1630279)) (node (lf 7315726437) (lf 11812306956) (lf 7315726437) (lf 7315726437)) (node (lf 3227907) (lf 130853024677926) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1105927) (lf 3391829) (lf 127555697705016) (lf 1105927)) (node (lf 33538124849165) (lf 9298239956233342550032) (lf 33538124849165) (lf 33538124849165)) (node (lf 131405532684431) (lf 9372081032898448162936) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104127639725) (lf 801737500627714068) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5301739535) (lf 1008913528579162128) (lf 5301739535) (lf 5301739535)) (node (lf 31339638464533) (lf 1144037459110920220) (lf 31339638464533) (lf 31339638464533)) (node (lf 974871) (lf 15570985064) (lf 974871) (lf 974871)) (node (lf 16443662515) (lf 1441952) (lf 16443662515) (lf 16443662515))) (node (node (lf 117110136283283) (lf 123156241842216) (lf 117110136283283) (lf 117110136283283)) (node (lf 16845889707) (lf 1080958476085461032) (lf 16845889707) (lf 16845889707)) (node (lf 15101305045) (lf 127552476479496) (lf 15101305045) (lf 15101305045)) (node (lf 2056315) (lf 7674692301558441803812) (lf 2056315) (lf 2056315))) (node (node (lf 8191210140627843104918) (lf 1144050655733727352) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 99135754527523827993837576) (lf 8855364995867386429492) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15906676901) (lf 130851279847436) (lf 15906676901) (lf 15906676901)) (node (lf 3326221) (lf 103365502009386) (lf 3326221) (lf 3326221)))) (node (node (node (lf 40134926016521) (lf 3342691) (lf 16376119412) (lf 40134926016521)) (node (lf 103915728511117) (lf 94560953106460) (lf 103915728511117) (lf 103915728511117)) (node (lf 62128917192721) (lf 122606553661476) (lf 62128917192721) (lf 62128917192721)) (node (lf 7449960527) (lf 855787293226008596) (lf 7449960527) (lf 7449960527))) (node (node (lf 9346855575561) (lf 109962102112284) (lf 9346855575561) (lf 9346855575561)) (node (lf 99517816152213) (lf 6641602572536254922782) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002143725928598) (lf 720657313366704136) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 136905641320661) (lf 1044942876427747396) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12416376981) (lf 927848737702264884) (lf 12416376981) (lf 12416376981)) (node (lf 33538661785629) (lf 1080980466318344232) (lf 33538661785629) (lf 33538661785629)) (node (lf 12986944728738600517712) (lf 1098966279404814348) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 68727329366077) (lf 134151425392676) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1466531) (lf 711647908646338576) (lf 1466531) (lf 1466531)) (node (lf 128107668906121) (lf 9298276004821570879540) (lf 128107668906121) (lf 128107668906121)) (node (lf 9076870068535266164902) (lf 792727002435371022) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490079) (lf 1098976177425383474) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597575) (lf 3391797) (lf 13154779204) (lf 1597575)) (node (lf 15436406946) (lf 9371720687753653223440) (lf 15436406946) (lf 15436406946)) (node (lf 15906513093) (lf 9150593980134220103758) (lf 15906513093) (lf 15906513093)) (node (lf 9150666052579048063176) (lf 8781695092272004923406) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 10403045515) (lf 3375481) (lf 10403045515) (lf 10403045515)) (node (lf 132503030833297) (lf 927840484519739420) (lf 132503030833297) (lf 132503030833297)) (node (lf 132506252353681) (lf 122608298524708) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129856913489) (lf 11007164452) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 114908697043081) (lf 810737553727979550) (lf 114908697043081) (lf 114908697043081)) (node (lf 1396180759429398550) (lf 9298059819944828796958) (lf 1396180759429398550) (lf 1396180759429398550)) (node (lf 761883) (lf 792724803009429512) (lf 761883) (lf 761883)) (node (lf 2023543) (lf 6936741473815424745508) (lf 2023543) (lf 2023543))) (node (node (lf 1269787) (lf 1144027568137027662) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 8265042159511796252716) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 7674611223571009454092) (lf 1876131) (lf 1876131)) (node (lf 1720444884832141406) (lf 8707709970787567370278) (lf 1720444884832141406) (lf 1720444884832141406)))) (node (node (node (lf 4630814725) (lf 3260741) (lf 9002857882564526833714) (lf 4630814725)) (node (lf 10994736873683535806474) (lf 9298086833846011674640) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 61028331806735) (lf 9298276022413756923988) (lf 61028331806735) (lf 61028331806735)) (node (lf 15772246187) (lf 792723704303091732) (lf 15772246187) (lf 15772246187))) (node (node (lf 95117487743115) (lf 3441023) (lf 95117487743115) (lf 95117487743115)) (node (lf 31339638579237) (lf 1080977167783411740) (lf 31339638579237) (lf 31339638579237)) (node (lf 9003002018649834406084) (lf 14966734898) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507057660081) (lf 1098971778305130538) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12013723795) (lf 1134993975837745182) (lf 12013723795) (lf 12013723795)) (node (lf 12819341491) (lf 9371954882630858309662) (lf 12819341491) (lf 12819341491)) (node (lf 1728667) (lf 8560090965708674318344) (lf 1728667) (lf 1728667)) (node (lf 136905775554793) (lf 6789203550022498926628) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10478164998020038557708) (lf 1144037463741677664) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 13490512007) (lf 9298239971626505338924) (lf 13490512007) (lf 13490512007)) (node (lf 7852630117) (lf 8707691942095406694412) (lf 7852630117) (lf 7852630117)) (node (lf 3326211) (lf 104465417191466) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4764852231) (lf 3424599) (lf 7674728343549600366652) (lf 4764852231)) (node (lf 97318390292645) (lf 9372080975723843518480) (lf 97318390292645) (lf 97318390292645)) (node (lf 8781650092566125265038) (lf 122606285062156) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980517101) (lf 1044931880506163220) (lf 16980517101) (lf 16980517101))) (node (node (lf 87420906365063) (lf 1134996725959720976) (lf 87420906365063) (lf 87420906365063)) (node (lf 64325524299813) (lf 1135043453861691420) (lf 64325524299813) (lf 64325524299813)) (node (lf 1777863) (lf 15973736558) (lf 1777863) (lf 1777863)) (node (lf 66528306159701) (lf 846777895753318456) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 954862087049461892) (lf 138551552344104) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1126004373065187498) (lf 954862082686615592) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 16980353237) (lf 792711609138135052) (lf 16980353237) (lf 16980353237)) (node (lf 8523833459) (lf 103365099356196) (lf 8523833459) (lf 8523833459))) (node (node (lf 10805829777) (lf 711647907975233552) (lf 10805829777) (lf 10805829777)) (node (lf 128107132035271) (lf 8265096207105371308084) (lf 128107132035271) (lf 128107132035271)) (node (lf 9003074085041038983332) (lf 738678309348737038) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3522833) (lf 8781587021274110623786) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9740205152083120300038) (lf 3342697) (lf 8707908152260916215888) (lf 9740205152083120300038)) (node (lf 130304812884133) (lf 116553870016540) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027448465) (lf 122607493185586) (lf 14027448465) (lf 14027448465)) (node (lf 140203907735787) (lf 107762072190996) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1224988445433233416) (lf 116559171977244) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 103916265447573) (lf 8855211861385427648542) (lf 103916265447573) (lf 103916265447573)) (node (lf 8120901717) (lf 765699906710355976) (lf 8120901717) (lf 8120901717)) (node (lf 139104933028069) (lf 1062977066146562152) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10805747849) (lf 1116991674574110772) (lf 10805747849) (lf 10805747849)) (node (lf 16980091061) (lf 1080987063388209192) (lf 16980091061) (lf 16980091061)) (node (lf 123709622460577) (lf 792723703766220812) (lf 123709622460577) (lf 123709622460577)) (node (lf 14020088513050138345532) (lf 828759099599945766) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 88255274414894044227608610) (lf 7822131135164449013776) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8560262138234951729288) (lf 9298086864632337252424) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 66528037642281) (lf 936845489046421518) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227941) (lf 936849889374634040) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 90117) (lf 3162411) (lf 12349472824) (lf 90117)) (node (lf 125906229502117) (lf 9371657637358869921808) (lf 125906229502117) (lf 125906229502117)) (node (lf 1925323) (lf 9371954905720602493000) (lf 1925323) (lf 1925323)) (node (lf 108807456308923179341512744) (lf 6936804512115580141582) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13490004101) (lf 3285391) (lf 129757942218856) (lf 13490004101)) (node (lf 8707709976289488486540) (lf 139646432772124) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 123709085573265) (lf 116012436684880) (lf 123709085573265) (lf 123709085573265)) (node (lf 140203773485263) (lf 134150351650836) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 88520417992845) (lf 131954482479132) (lf 88520417992845) (lf 88520417992845)) (node (lf 103915996881045) (lf 7822230222052832739358) (lf 103915996881045) (lf 103915996881045)) (node (lf 14564368585) (lf 936836692550746120) (lf 14564368585) (lf 14564368585)) (node (lf 136905641074869) (lf 16375873652) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 14564139157) (lf 1008916278633300040) (lf 14564139157) (lf 14564139157)) (node (lf 17047216286) (lf 1135039055815114792) (lf 17047216286) (lf 17047216286)) (node (lf 1013431976446263456) (lf 7674584201973245181964) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 139105067180221) (lf 1071953479478394918) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1597587) (lf 3350935) (lf 1062977067220303976) (lf 1597587)) (node (lf 57727112241189) (lf 8855247882485865283600) (lf 57727112241189) (lf 57727112241189)) (node (lf 15906611397) (lf 9372026966613175435342) (lf 15906611397) (lf 15906611397)) (node (lf 1117024664621449416) (lf 134149948997646) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 7453250302387237781643) (lf 3506553) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16107577488) (lf 1135006070465789980) (lf 16107577488) (lf 16107577488)) (node (lf 1990867) (lf 14966669354) (lf 1990867) (lf 1990867)) (node (lf 1657386792662171728) (lf 846768000148668454) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 114909770817673) (lf 927831144039825438) (lf 114909770817673) (lf 114909770817673)) (node (lf 3825639465) (lf 9150512888952648220702) (lf 3825639465) (lf 3825639465)) (node (lf 614427) (lf 91268592222216) (lf 614427) (lf 614427)) (node (lf 17114800375) (lf 93469494558756) (lf 17114800375) (lf 17114800375))) (node (node (lf 2080595979) (lf 1080987066810892384) (lf 2080595979) (lf 2080595979)) (node (lf 15369576645) (lf 9298086849239174463532) (lf 15369576645) (lf 15369576645)) (node (lf 1990891) (lf 846773496364630028) (lf 1990891) (lf 1990891)) (node (lf 140204578824383) (lf 8781587019075087368230) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 10000375941) (lf 3490121) (lf 129754318340146) (lf 10000375941)) (node (lf 1417261) (lf 9298113855443775946768) (lf 1417261) (lf 1417261)) (node (lf 100949364644899552838074382) (lf 9372026976508780085344) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 68727060930605) (lf 8707601874500905631764) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11611021453) (lf 107212047613968) (lf 11611021453) (lf 11611021453)) (node (lf 64325524299827) (lf 1080980466318344220) (lf 64325524299827) (lf 64325524299827)) (node (lf 729159) (lf 116011228954684) (lf 729159) (lf 729159)) (node (lf 1085498367919390896) (lf 12752126112) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 46732801122323) (lf 1144021518340046878) (lf 46732801122323) (lf 46732801122323)) (node (lf 12685041819) (lf 9372062969021915398174) (lf 12685041819) (lf 12685041819)) (node (lf 1810525) (lf 8560136001704948105224) (lf 1810525) (lf 1810525)) (node (lf 136904835801273) (lf 97867541135396) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1288081172555022350) (lf 1144046257687216240) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1646665) (lf 7822320306140008218676) (lf 1646665) (lf 1646665)) (node (lf 6778560549) (lf 1062953975060201484) (lf 6778560549) (lf 6778560549)) (node (lf 3293449) (lf 8707664936990316838954) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208351879) (lf 3440993) (lf 127555966140476) (lf 11208351879)) (node (lf 95119232770189) (lf 927828389891653660) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535523123217) (lf 1004417075643023374) (lf 44535523123217) (lf 44535523123217)) (node (lf 15906676909) (lf 7674647256766074994708) (lf 15906676909) (lf 15906676909))) (node (node (lf 711647915559436422) (lf 89620801110044) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 103916265447603) (lf 900806791724859422) (lf 103916265447603) (lf 103916265447603)) (node (lf 1728663) (lf 6272523563778688778248) (lf 1728663) (lf 1728663)) (node (lf 66528305913909) (lf 936852087324147772) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1237139) (lf 1008900885470511148) (lf 1237139) (lf 1237139)) (node (lf 1548349) (lf 1144013269854748712) (lf 1548349) (lf 1548349)) (node (lf 778271) (lf 765699906978791436) (lf 778271) (lf 778271)) (node (lf 2072827) (lf 114360215797796) (lf 2072827) (lf 2072827))) (node (node (lf 303139) (lf 927820693310242832) (lf 303139) (lf 303139)) (node (lf 114912455598217) (lf 8855446060660679245876) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257863) (lf 1044923084010487822) (lf 15638257863) (lf 15638257863)) (node (lf 3440925) (lf 130853293113386) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1138821) (lf 3457327) (lf 1044938479454978108) (lf 1138821)) (node (lf 1026915284114751620) (lf 1008885487810969616) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14027415749) (lf 9372062992111659581512) (lf 14027415749) (lf 14027415749)) (node (lf 136905372803303) (lf 1071961174449176590) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1006739467) (lf 3482023) (lf 134156257230956) (lf 1006739467)) (node (lf 7449436199) (lf 954857684640038940) (lf 7449436199) (lf 7449436199)) (node (lf 14027399313) (lf 134154579869812) (lf 14027399313) (lf 14027399313)) (node (lf 1080995317913796814) (lf 801730904363253796) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 97316511015049) (lf 138551552344092) (lf 97316511015049) (lf 97316511015049)) (node (lf 6936804533563976614036) (lf 9297969747952281223198) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16711950553) (lf 6272631650169745866760) (lf 16711950553) (lf 16711950553)) (node (lf 134705544077493) (lf 855775199671664676) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 14564139145) (lf 1144024269602144328) (lf 14564139145) (lf 14564139145)) (node (lf 2621500) (lf 1144052852273938472) (lf 2621500) (lf 2621500)) (node (lf 942183) (lf 792724803277864972) (lf 942183) (lf 942183)) (node (lf 1139548161054703836) (lf 855785095410679846) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 2483101701) (lf 3473729) (lf 15839133804) (lf 2483101701)) (node (lf 31338833158153) (lf 7822320286348798918672) (lf 31338833158153) (lf 31338833158153)) (node (lf 1062970472298791108) (lf 8855446078252865290324) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 16846266603) (lf 96767761874964) (lf 16846266603) (lf 16846266603))) (node (node (lf 24740957921293) (lf 3375485) (lf 24740957921293) (lf 24740957921293)) (node (lf 11289920812058490978322) (lf 1008916274136809500) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 102762974726248130400632900) (lf 116012436815952) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192107217) (lf 96768433061930) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7674566190327676371080) (lf 1008893184392323102) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8120639529) (lf 8855392005370522796062) (lf 8120639529) (lf 8120639529)) (node (lf 2056413) (lf 846773496096194568) (lf 2056413) (lf 2056413)) (node (lf 1144050661371822310) (lf 104465417142308) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 1269907) (lf 1135030259721961507) (lf 1269907) (lf 1269907)) (node (lf 14295801989) (lf 9298113870836938735660) (lf 14295801989) (lf 14295801989)) (node (lf 1990819) (lf 1062946278478807052) (lf 1990819) (lf 1990819)) (node (lf 1148555359906676926) (lf 127554489745446) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 13221666949) (lf 3490127) (lf 103366441533496) (lf 13221666949)) (node (lf 33538124898317) (lf 9298167898639304491024) (lf 33538124898317) (lf 33538124898317)) (node (lf 131405666967695) (lf 9298276037806919712880) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175177963) (lf 8560036929110215540756) (lf 16175177963) (lf 16175177963))) (node (node (lf 1140973579) (lf 878300893047848976) (lf 1140973579) (lf 1140973579)) (node (lf 33538930286629) (lf 1080987063388209180) (lf 33538930286629) (lf 33538930286629)) (node (lf 778263) (lf 1728702) (lf 778263) (lf 778263)) (node (lf 7852679219) (lf 129754184548460) (lf 7852679219) (lf 7852679219))) (node (node (lf 10182981059645083369476) (lf 98966985670696) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12819259563) (lf 927836086473162792) (lf 12819259563) (lf 12819259563)) (node (lf 8389369941) (lf 114358336749576) (lf 8389369941) (lf 8389369941)) (node (lf 9187586568371679461560) (lf 8781478931584518651940) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 105014166282383) (lf 1135043456478969976) (lf 105014166282383) (lf 105014166282383)) (node (lf 57729796874249) (lf 9371846808334429126708) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241445) (lf 8707908114877520871436) (lf 15638241445) (lf 15638241445)) (node (lf 3195149) (lf 7674692304856976687146) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7305658333200028598407) (lf 3539297) (lf 1071971073275052112) (lf 7305658333200028598407)) (node (lf 103915728511141) (lf 1116979577059786780) (lf 103915728511141) (lf 103915728511141)) (node (lf 62128917192777) (lf 14161182740) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826572574799) (lf 7674674278363839266836) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 927828394321764486) (lf 107213926793244) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 103915996995749) (lf 1116979577059868702) (lf 103915996995749) (lf 103915996995749)) (node (lf 2023623) (lf 720654014831771656) (lf 2023623) (lf 2023623)) (node (lf 112434676543674628493180980) (lf 1098981673909780540) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10671546503) (lf 1135014320024813612) (lf 10671546503) (lf 10671546503)) (node (lf 4094009373) (lf 1135020364117164072) (lf 4094009373) (lf 4094009373)) (node (lf 1826975) (lf 846764700271607820) (lf 1826975) (lf 1826975)) (node (lf 2056435) (lf 127554355527716) (lf 2056435) (lf 2056435))) (node (node (lf 1351843) (lf 1116971880478375952) (lf 1351843) (lf 1351843)) (node (lf 128107668971721) (lf 9150666023434607001652) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040911015) (lf 792724803412082702) (lf 16040911015) (lf 16040911015)) (node (lf 3408159) (lf 104465551458354) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1138823) (lf 3227955) (lf 129755124203628) (lf 1138823)) (node (lf 319495) (lf 1143993478645350416) (lf 319495) (lf 319495)) (node (lf 13624713357) (lf 9150539936938691559502) (lf 13624713357) (lf 13624713357)) (node (lf 132506789388489) (lf 8781587005880947834894) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10403029131) (lf 3277173) (lf 10403029131) (lf 10403029131)) (node (lf 166033638113318) (lf 1135001672419213340) (lf 166033638113318) (lf 166033638113318)) (node (lf 132506252353737) (lf 116010289233956) (lf 132506252353737) (lf 132506252353737)) (node (lf 1974385) (lf 1062939682751217700) (lf 1974385) (lf 1974385))) (node (node (lf 114910844559503) (lf 107212987236382) (lf 114910844559503) (lf 114910844559503)) (node (lf 3825623079) (lf 8265042151815214858270) (lf 3825623079) (lf 3825623079)) (node (lf 2040025) (lf 8707601867903835865096) (lf 2040025) (lf 2040025)) (node (lf 9150688575524852891828) (lf 792727003911766052) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 972878684649324680) (lf 1080977173353726030) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1614019) (lf 9150395803058917769260) (lf 1614019) (lf 1614019)) (node (lf 1925349) (lf 6789167508031340363788) (lf 1925349) (lf 1925349)) (node (lf 9335178535360133824700) (lf 101166210285606) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4630618117) (lf 3178821) (lf 7674674294856513683506) (lf 4630618117)) (node (lf 10920724715757726105608) (lf 7822347307946563190800) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1062970471896088716) (lf 9150666041026793046100) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16040943819) (lf 1071944682177413140) (lf 16040943819) (lf 16040943819))) (node (node (lf 9887652997286160605194) (lf 3359103) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1089970077883973778) (lf 1144024264971190300) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 134704738771141) (lf 1728688) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507191877809) (lf 882798996190953514) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3422740499) (lf 1080971123556745246) (lf 3422740499) (lf 3422740499)) (node (lf 8120639529) (lf 8855446048566051340318) (lf 8120639529) (lf 8120639529)) (node (lf 1826971) (lf 1071953477465128968) (lf 1826971) (lf 1826971)) (node (lf 13872496543863466033208) (lf 1062946280089419812) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10478164980977407000588) (lf 1144037459110920227) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 5302198343) (lf 9298167914032467279916) (lf 5302198343) (lf 5302198343)) (node (lf 7852597349) (lf 8707664920497642422284) (lf 7852597349) (lf 7852597349)) (node (lf 3260675) (lf 801737502104109098) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1006706695) (lf 3424597) (lf 129754720993336) (lf 1006706695)) (node (lf 59927477723173) (lf 9372026932528314974224) (lf 59927477723173) (lf 59927477723173)) (node (lf 8781650092566125297862) (lf 122607358771208) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906726061) (lf 828759098391986196) (lf 15906726061) (lf 15906726061))) (node (node (lf 5301854223) (lf 1080953530431176720) (lf 5301854223) (lf 5301854223)) (node (lf 64325255864357) (lf 1117024657037197340) (lf 64325255864357) (lf 64325255864357)) (node (lf 103367511432038938879508502) (lf 15571083368) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16577880243) (lf 828760198708920370) (lf 16577880243) (lf 16577880243))) (node (node (lf 12147925125) (lf 123158389325864) (lf 12147925125) (lf 12147925125)) (node (lf 12013887643) (lf 1116987273641295912) (lf 12013887643) (lf 12013887643)) (node (lf 1843421) (lf 129751499767816) (lf 1843421) (lf 1843421)) (node (lf 8523849851) (lf 8560136017098110894116) (lf 8523849851) (lf 8523849851))) (node (node (lf 8191210140627843104910) (lf 1144050657881211000) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 99135754527527676485861384) (lf 9150512901047276126260) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443547845) (lf 134149814779916) (lf 16443547845) (lf 16443547845)) (node (lf 3375377) (lf 1062953977073467434) (lf 3375377) (lf 3375377)))) (node (node (node (lf 9740061023700435124228) (lf 3211625) (lf 114362363281476) (lf 9740061023700435124228)) (node (lf 130304812916909) (lf 98959536488476) (lf 130304812916909) (lf 130304812916909)) (node (lf 14027448521) (lf 122606687879206) (lf 14027448521) (lf 14027448521)) (node (lf 8523735143) (lf 9002857866071852417044) (lf 8523735143) (lf 8523735143))) (node (node (lf 44531361898509) (lf 109964249595932) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702322573477) (lf 7379472335485979164702) (lf 134702322573477) (lf 134702322573477)) (node (lf 1777753) (lf 6124985639985762959368) (lf 1777753) (lf 1777753)) (node (lf 136905641320629) (lf 13154648132) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10805764233) (lf 1008905283517022260) (lf 10805764233) (lf 10805764233)) (node (lf 68723570810909) (lf 1117009263874179112) (lf 68723570810909) (lf 68723570810909)) (node (lf 1585320401457348696) (lf 10738565132) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 68726792364093) (lf 792727004045983782) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1351717) (lf 6641539514444890226704) (lf 1351717) (lf 1351717)) (node (lf 8560262142083443769540) (lf 9372062981116543303732) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1908841) (lf 93468018163726) (lf 1908841) (lf 1908841)) (node (lf 3522847) (lf 11946819634) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204363) (lf 3522869) (lf 1044949474571255888) (lf 1204363)) (node (lf 126455045701766) (lf 7379508356586416799760) (lf 126455045701766) (lf 126455045701766)) (node (lf 14027366541) (lf 9298167932724164952142) (lf 14027366541) (lf 14027366541)) (node (lf 1117024664621465828) (lf 127552879132686) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 11476787339) (lf 3408249) (lf 11476787339) (lf 11476787339)) (node (lf 11879678096) (lf 954862082686615580) (lf 11879678096) (lf 11879678096)) (node (lf 8855446076609906933904) (lf 14161313828) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 62129722695761) (lf 765703206855852070) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 97317584773261) (lf 878300893987373086) (lf 97317584773261) (lf 97317584773261)) (node (lf 11437512781245633052694) (lf 9371846796239801221150) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 680011) (lf 6567788562548890320904) (lf 680011) (lf 680011)) (node (lf 8523817079) (lf 855777398694952996) (lf 8523817079) (lf 8523817079))) (node (node (lf 2080612379) (lf 1008922875703066708) (lf 2080612379) (lf 2080612379)) (node (lf 11953940559313576148996) (lf 9150485875051465343020) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1925351) (lf 8560054939110678544396) (lf 1925351) (lf 1925351)) (node (lf 1720444884832075870) (lf 103365233573926) (lf 1720444884832075870) (lf 1720444884832075870)))) (node (node (node (lf 9463472261) (lf 3293509) (lf 103366038880306) (lf 9463472261)) (node (lf 11611234443) (lf 9371873810140984098832) (lf 11611234443) (lf 11611234443)) (node (lf 100949364644900102929465414) (lf 9372062998708729348180) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9224444023324234301610) (lf 6567779561946705330196) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9731940491) (lf 3473791) (lf 9731940491) (lf 9731940491)) (node (lf 31339638579221) (lf 1117005965339246620) (lf 31339638579221) (lf 31339638579221)) (node (lf 8117540287063797563540) (lf 116011228921912) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132506789224625) (lf 11409817642) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 7748434236364146507923) (lf 1134996726899245086) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819341483) (lf 9150666011339979096094) (lf 12819341483) (lf 12819341483)) (node (lf 2056395) (lf 8781478916191355863048) (lf 2056395) (lf 2056395)) (node (lf 136905775554745) (lf 6936777502612443775012) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1302559) (lf 1117024662070427760) (lf 1302559) (lf 1302559)) (node (lf 15503843527) (lf 9372026947921477763116) (lf 15503843527) (lf 15503843527)) (node (lf 7315693637) (lf 101164465455116) (lf 7315693637) (lf 7315693637)) (node (lf 3350935) (lf 1044931881982558250) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9597689991) (lf 3539287) (lf 8560172059089269456956) (lf 9597689991)) (node (lf 103915728511147) (lf 86864103194652) (lf 103915728511147) (lf 103915728511147)) (node (lf 8781650092016033906830) (lf 116010289037324) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104396091565) (lf 1062946279015677972) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 113809185431687) (lf 1135014318145765392) (lf 113809185431687) (lf 113809185431687)) (node (lf 64325524299797) (lf 1144050653250650140) (lf 64325524299797) (lf 64325524299797)) (node (lf 2023641) (lf 16376291444) (lf 2023641) (lf 2023641)) (node (lf 68727329415253) (lf 104465953980472) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1237015) (lf 139651063988264) (lf 1237015) (lf 1237015)) (node (lf 1126004373065187482) (lf 1008905279020367912) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 2072797) (lf 720657313635139596) (lf 2072797) (lf 2072797)) (node (lf 8523833451) (lf 1044939578161299492) (lf 8523833451) (lf 8523833451))) (node (node (lf 15100813471) (lf 79167521783824) (lf 15100813471) (lf 15100813471)) (node (lf 114912455614601) (lf 8855392017465150701620) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449944167) (lf 747685508603494414) (lf 7449944167) (lf 7449944167)) (node (lf 3227925) (lf 114360618450986) (lf 3227925) (lf 3227925)))) (node (node (node (lf 9740205152083120300036) (lf 3178861) (lf 127557308317776) (lf 9740205152083120300036)) (node (lf 130303739076749) (lf 123151745089564) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085573321) (lf 116010826072120) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192090831) (lf 114359142055956) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1225023080250851340) (lf 116561319460892) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 134702859493557) (lf 9150359766565317345310) (lf 134702859493557) (lf 134702859493557)) (node (lf 6510288969) (lf 96767761776648) (lf 6510288969) (lf 6510288969)) (node (lf 139104933028053) (lf 1099005863165591656) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12416458901) (lf 1135006073083625524) (lf 12416458901) (lf 12416458901)) (node (lf 16980091053) (lf 1117015860944044072) (lf 16980091053) (lf 16980091053)) (node (lf 1013431976714764496) (lf 6567779557548658819084) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 114852565098911132447113276) (lf 846773498109460518) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 88255274378863047984037892) (lf 8264852992934283558928) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8560262142083443769480) (lf 9150539933640156676168) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 62129453998121) (lf 1044931880103510030) (lf 62129453998121) (lf 62129453998121)) (node (lf 3260709) (lf 1044936280431722552) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 155659) (lf 3244331) (lf 104466222547004) (lf 155659)) (node (lf 125905692565637) (lf 774698303698042896) (lf 125905692565637) (lf 125905692565637)) (node (lf 1663115) (lf 9150666034429723279432) (lf 1663115) (lf 1663115)) (node (lf 108807751456828358694338600) (lf 101164599672846) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 13490069641) (lf 3375473) (lf 130857453863016) (lf 13490069641)) (node (lf 8707709974640019669132) (lf 810742494416699420) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 132505178595473) (lf 127558315409512) (lf 132505178595473) (lf 132505178595473)) (node (lf 140203773452495) (lf 747687708834709540) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 97316511015053) (lf 136350381572124) (lf 97316511015053) (lf 97316511015053)) (node (lf 134702859460773) (lf 8264952079822667284510) (lf 134702859460773) (lf 134702859460773)) (node (lf 16711885013) (lf 1044923083607834632) (lf 16711885013) (lf 16711885013)) (node (lf 139104664461525) (lf 6272640672762163413028) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12416458889) (lf 1117002671837872200) (lf 12416458889) (lf 12416458889)) (node (lf 21475328056) (lf 1144046255204073512) (lf 21475328056) (lf 21475328056)) (node (lf 843877) (lf 8560027917512914272268) (lf 843877) (lf 843877)) (node (lf 139104664527037) (lf 11812519974) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 7158066364012550996100) (lf 3375425) (lf 1071984266475061352) (lf 7158066364012550996100)) (node (lf 31338833174537) (lf 9150395787665754980368) (lf 31338833174537) (lf 31338833174537)) (node (lf 14832672909) (lf 9298276019115222040654) (lf 14832672909) (lf 14832672909)) (node (lf 7449976939) (lf 738678309751390228) (lf 7449976939) (lf 7449976939))) (node (node (lf 1155085) (lf 3539321) (lf 1155085) (lf 1155085)) (node (lf 131953275011216) (lf 1144013269854748700) (lf 131953275011216) (lf 131953275011216)) (node (lf 1728659) (lf 116010826203192) (lf 1728659) (lf 1728659)) (node (lf 1657386792662138960) (lf 1044926383753330726) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 114910844559497) (lf 927848736225869854) (lf 114910844559497) (lf 114910844559497)) (node (lf 8120639541) (lf 9298086841542593069086) (lf 8120639541) (lf 8120639541)) (node (lf 1007643) (lf 792727002032717832) (lf 1007643) (lf 1007643)) (node (lf 16712130791) (lf 801737501701455908) (lf 16712130791) (lf 16712130791))) (node (node (lf 10671579283) (lf 1080987068958376032) (lf 10671579283) (lf 10671579283)) (node (lf 13490495621) (lf 8265096202707324796972) (lf 13490495621) (lf 13490495621)) (node (lf 1925315) (lf 882802293383659532) (lf 1925315) (lf 1925315)) (node (lf 140204310388927) (lf 114360350015526) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 11074117765) (lf 3359055) (lf 130853829984306) (lf 11074117765)) (node (lf 33538124898341) (lf 9371900831738748370960) (lf 33538124898341) (lf 33538124898341)) (node (lf 114912858300559) (lf 9298276029010826690656) (lf 114912858300559) (lf 114912858300559)) (node (lf 110016824881924623630630956) (lf 9002749779680795328532) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 11610988677) (lf 734173610343907344) (lf 11610988677) (lf 11610988677)) (node (lf 29140480991253) (lf 1117009263874179100) (lf 29140480991253) (lf 29140480991253)) (node (lf 974937) (lf 14161510460) (lf 974937) (lf 974937)) (node (lf 1085498367650955440) (lf 107763951992900) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 46731190509573) (lf 94560953106467) (lf 46731190509573) (lf 46731190509573)) (node (lf 16845873331) (lf 9372080983420424912926) (lf 16845873331) (lf 16845873331)) (node (lf 6510321749) (lf 103363220307976) (lf 6510321749) (lf 6510321749)) (node (lf 1121531563521933528) (lf 6936804524210208047140) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 88521357615247) (lf 1144046255204073539) (lf 88521357615247) (lf 88521357615247)) (node (lf 57729796874309) (lf 8855337974269622157364) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906709733) (lf 12751831052) (lf 15906709733) (lf 15906709733)) (node (lf 3326217) (lf 97867943788586) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355835527) (lf 3473761) (lf 129754989428796) (lf 13355835527)) (node (lf 130303739125925) (lf 954849988058529820) (lf 130303739125925) (lf 130303739125925)) (node (lf 62128917192783) (lf 14161133582) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980484269) (lf 9002812830075578630164) (lf 16980484269) (lf 16980484269))) (node (node (lf 7600770206283894702214) (lf 107212987154460) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 101716973740197) (lf 954849988058611742) (lf 101716973740197) (lf 101716973740197)) (node (lf 1827015) (lf 792710509358055432) (lf 1827015) (lf 1827015)) (node (lf 68727329169461) (lf 1044938478381236284) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1302679) (lf 1008913530458210348) (lf 1302679) (lf 1302679)) (node (lf 4094074925) (lf 1135017065582231592) (lf 4094074925) (lf 4094074925)) (node (lf 1843423) (lf 96767761809420) (lf 1843423) (lf 1843423)) (node (lf 17114816755) (lf 8707908128071660404772) (lf 17114816755) (lf 17114816755))) (node (node (lf 319523) (lf 954842291477118992) (lf 319523) (lf 319523)) (node (lf 128107668906181) (lf 9150593965840568942644) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257831) (lf 1062937482520002574) (lf 15638257831) (lf 15638257831)) (node (lf 3473693) (lf 134151828045866) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1204357) (lf 3506479) (lf 1062952877964492860) (lf 1204357)) (node (lf 1026919682161262724) (lf 1080943082922639376) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15906513099) (lf 9372081006510169096264) (lf 15906513099) (lf 15906513099)) (node (lf 132506789404873) (lf 12751847438) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 2885787659) (lf 3506545) (lf 134156391448686) (lf 2885787659)) (node (lf 7449436175) (lf 1008900880973791260) (lf 7449436175) (lf 7449436175)) (node (lf 16175079633) (lf 134155385176180) (lf 16175079633) (lf 16175079633)) (node (lf 1144046262788374734) (lf 828752502127525924) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 114908697059465) (lf 139648916504604) (lf 114908697059465) (lf 114908697059465)) (node (lf 9002857885867424759972) (lf 9371756724247253647390) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1843417) (lf 792723703497785352) (lf 1843417) (lf 1843417)) (node (lf 9298276040563618513108) (lf 8707610890496253411364) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 828750302433935496) (lf 954876383787122766) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 2621496) (lf 7822230229749414133804) (lf 2621496) (lf 2621496)) (node (lf 942187) (lf 91268860657676) (lf 942187) (lf 942187)) (node (lf 1139548161054703804) (lf 7674674288259443916838) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 4630585349) (lf 3506497) (lf 15973351534) (lf 4630585349)) (node (lf 57728185999397) (lf 9150485859658302554128) (lf 57728185999397) (lf 57728185999397)) (node (lf 990906280788394124) (lf 9150593983432754987092) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 15906726091) (lf 801728704534691860) (lf 15906726091) (lf 15906726091))) (node (node (lf 80999653353768227677749252) (lf 3391869) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12148170899) (lf 1080973869248479260) (lf 12148170899) (lf 12148170899)) (node (lf 102762089264516544363790356) (lf 127557510234216) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192107185) (lf 801734202898137130) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7674638247921714299016) (lf 1008895937332641822) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 3825639465) (lf 9150539910550412492830) (lf 3825639465) (lf 3825639465)) (node (lf 1810587) (lf 104465416912904) (lf 1810587) (lf 1810587)) (node (lf 2039929) (lf 882802294994272292) (lf 2039929) (lf 2039929))) (node (node (lf 1269899) (lf 1135030262339436640) (lf 1269899) (lf 1269899)) (node (lf 15369543813) (lf 9371900847131911159852) (lf 15369543813) (lf 15369543813)) (node (lf 8929278100447367282850) (lf 1071953477733564428) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1148553160883421374) (lf 8781713119864653971494) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 13221798021) (lf 3539279) (lf 12752191544) (lf 13221798021)) (node (lf 59927477723179) (lf 9371954874934276915216) (lf 59927477723179) (lf 59927477723179)) (node (lf 113813078204559) (lf 9372063014101892137072) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507057873069) (lf 792727002838024212) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 2080514063) (lf 927848735286345744) (lf 2080514063) (lf 2080514063)) (node (lf 33538930286613) (lf 1117015860944044060) (lf 33538930286613) (lf 33538930286613)) (node (lf 974919) (lf 1827006) (lf 974919) (lf 974919)) (node (lf 16577896691) (lf 130853696176238) (lf 16577896691) (lf 16577896691))) (node (node (lf 12147925139) (lf 109964249595944) (lf 12147925139) (lf 12147925139)) (node (lf 12819259547) (lf 954857684640038952) (lf 12819259547) (lf 12819259547)) (node (lf 6241820701) (lf 8781695088973470040072) (lf 6241820701) (lf 6241820701)) (node (lf 1121531562716496056) (lf 9002839860469435924516) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 105014032031887) (lf 1135043453861691459) (lf 105014032031887) (lf 105014032031887)) (node (lf 99135754527527676485877828) (lf 7822347327737772490804) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443613413) (lf 127552744914956) (lf 16443613413) (lf 16443613413)) (node (lf 3244301) (lf 8560136020396645777450) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1122313) (lf 3162467) (lf 13960200272) (lf 1122313)) (node (lf 97318390243469) (lf 1134993975837704220) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750363153) (lf 14966489108) (lf 53331750363153) (lf 53331750363153)) (node (lf 8523751535) (lf 9002839851673342902292) (lf 8523751535) (lf 8523751535))) (node (node (lf 927828394254614662) (lf 98966985670684) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 103915996995733) (lf 1134993975837786142) (lf 103915996995733) (lf 103915996995733)) (node (lf 1630359) (lf 792711608869699592) (lf 1630359) (lf 1630359)) (node (lf 112434676557187076642734132) (lf 12617777212) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 10805764245) (lf 1144008874291871788) (lf 10805764245) (lf 10805764245)) (node (lf 8389107757) (lf 1144027563506122792) (lf 8389107757) (lf 8389107757)) (node (lf 1843297) (lf 1044923083876270092) (lf 1843297) (lf 1843297)) (node (lf 2056427) (lf 129753378816036) (lf 2056427) (lf 2056427))) (node (node (lf 1368227) (lf 1134986279256293392) (lf 1368227) (lf 1368227)) (node (lf 119311039013001) (lf 9298239976024551850036) (lf 119311039013001) (lf 119311039013001)) (node (lf 16577781927) (lf 6789149494732342476814) (lf 16577781927) (lf 16577781927)) (node (lf 3440927) (lf 1044932981896839218) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204359) (lf 3309875) (lf 134153170714740) (lf 1204359)) (node (lf 843815) (lf 9150359758868735950864) (lf 843815) (lf 843815)) (node (lf 15906463885) (lf 9298113889528636407886) (lf 15906463885) (lf 15906463885)) (node (lf 136904835899593) (lf 114358739402766) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 11476770955) (lf 3309941) (lf 11476770955) (lf 11476770955)) (node (lf 166033638113294) (lf 1144008871808172060) (lf 166033638113294) (lf 166033638113294)) (node (lf 123709085524113) (lf 122607359000612) (lf 123709085524113) (lf 123709085524113)) (node (lf 62129856946281) (lf 1071946882005975076) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 88520417976457) (lf 774708756708950046) (lf 88520417976457) (lf 88520417976457)) (node (lf 1396146674166186006) (lf 8855337962174994251806) (lf 1396146674166186006) (lf 1396146674166186006)) (node (lf 761931) (lf 8781388844198808289288) (lf 761931) (lf 761931)) (node (lf 9298262528114529304756) (lf 6567806592340562624548) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 972878685320429704) (lf 1117005970372755534) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1630403) (lf 9297969755648862617644) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 6936741460621285212172) (lf 1990885) (lf 1990885)) (node (lf 1139544861982818492) (lf 855787294433968166) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 2483200005) (lf 3195205) (lf 9002839868166017318962) (lf 2483200005)) (node (lf 10920940896786378440740) (lf 8265069165716397735952) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1062970472298741900) (lf 9298239993616737894484) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 16040943787) (lf 10738630676) (lf 16040943787) (lf 16040943787))) (node (node (lf 9887652997285959254020) (lf 3383707) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1482805) (lf 954876376337989660) (lf 1482805) (lf 1482805)) (node (lf 134705007206549) (lf 1826992) (lf 134705007206549) (lf 134705007206549)) (node (lf 132507057856721) (lf 1044928582776586282) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10403094675) (lf 1116982328389730334) (lf 10403094675) (lf 10403094675)) (node (lf 16711622837) (lf 9150593953745941037086) (lf 16711622837) (lf 16711622837)) (node (lf 1728715) (lf 1098975075229401096) (lf 1728715) (lf 1728715)) (node (lf 13872496543862660726840) (lf 1098975077108449316) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10478164998020038606868) (lf 1144037461594194016) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 13893181639) (lf 9371954890327439704108) (lf 13893181639) (lf 13893181639)) (node (lf 7047258181) (lf 97865930522636) (lf 7047258181) (lf 7047258181)) (node (lf 3285391) (lf 828759099868381226) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617319431) (lf 3539285) (lf 134152767569976) (lf 2617319431)) (node (lf 59926403915789) (lf 9298275985030361579536) (lf 59926403915789) (lf 59926403915789)) (node (lf 8191291231262545068174) (lf 14161084424) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104396091621) (lf 846773496901500948) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 87420906365067) (lf 1080971122617221136) (lf 87420906365067) (lf 87420906365067)) (node (lf 64325255864341) (lf 1135039055815114780) (lf 64325255864341) (lf 64325255864341)) (node (lf 1777875) (lf 15839420524) (lf 1777875) (lf 1777875)) (node (lf 9224480056519836713138) (lf 1044932980823097394) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14295408773) (lf 138546786926627) (lf 14295408773) (lf 14295408773)) (node (lf 16845791403) (lf 1135001672419213352) (lf 16845791403) (lf 16845791403)) (node (lf 16980386013) (lf 130851011411976) (lf 16980386013) (lf 16980386013)) (node (lf 8389615731) (lf 8707709969688055742500) (lf 8389615731) (lf 8389615731))) (node (node (lf 8191210140627843072142) (lf 1144052854756982908) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 128106595147973) (lf 9298086853637220974644) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443547813) (lf 720657313769357326) (lf 16443547813) (lf 16443547813)) (node (lf 3457297) (lf 107763548586026) (lf 3457297) (lf 3457297)))) (node (node (node (lf 79791760605864921497911300) (lf 3228009) (lf 130855037943876) (lf 79791760605864921497911300)) (node (lf 130304007577741) (lf 109955994943516) (lf 130304007577741) (lf 130304007577741)) (node (lf 15101206735) (lf 14161412256) (lf 15101206735) (lf 15101206735)) (node (lf 7449927759) (lf 103364025614356) (lf 7449927759) (lf 7449927759))) (node (node (lf 44531361898505) (lf 113260637044764) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702322573461) (lf 7822194193255813709854) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510288981) (lf 738678308946083848) (lf 6510288981) (lf 6510288981)) (node (lf 139104664576213) (lf 1071971071261786192) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12416458903) (lf 1008913530995081268) (lf 12416458903) (lf 12416458903)) (node (lf 68723570745373) (lf 1135023662652096552) (lf 68723570745373) (lf 68723570745373)) (node (lf 1585320401457348688) (lf 6125057699778824273932) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14020088513050675347516) (lf 93469628776486) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 29140078370853) (lf 7379409277394614468624) (lf 29140078370853) (lf 29140078370853)) (node (lf 7969930299079227113608) (lf 9372080995515052818484) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66528037642343) (lf 828759097989333006) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178789) (lf 846777896827060280) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335435) (lf 3359031) (lf 1062963873080770640) (lf 1335435)) (node (lf 126455045701766) (lf 7600869285471334072336) (lf 126455045701766) (lf 126455045701766)) (node (lf 15906611409) (lf 9371954909019137376334) (lf 15906611409) (lf 15906611409)) (node (lf 1080992019110461640) (lf 8781713106670514438158) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 13624270987) (lf 3424633) (lf 13624270987) (lf 13624270987)) (node (lf 16107577516) (lf 1008905279020367900) (lf 16107577516) (lf 16107577516)) (node (lf 696403) (lf 14966620196) (lf 696403) (lf 696403)) (node (lf 13577312605488510992464) (lf 96768164626470) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 114909770817677) (lf 900809546275553310) (lf 114909770817677) (lf 114909770817677)) (node (lf 1396180759429300246) (lf 7822347315643144585246) (lf 1396180759429300246) (lf 1396180759429300246)) (node (lf 1007699) (lf 6936723444023752441864) (lf 1007699) (lf 1007699)) (node (lf 991351) (lf 7674611236765148987428) (lf 991351) (lf 991351))) (node (node (lf 1946378259) (lf 1008922877850550356) (lf 1946378259) (lf 1946378259)) (node (lf 97926681115941660810297348) (lf 9298059827641410191404) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990887) (lf 8707628891700623392780) (lf 1990887) (lf 1990887)) (node (lf 1720444884563640414) (lf 1044939578295517222) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 10000343173) (lf 3342661) (lf 12752142386) (lf 10000343173)) (node (lf 15772000427) (lf 8265096187314162008080) (lf 15772000427) (lf 15772000427)) (node (lf 100948774286038799349235726) (lf 9372081013107238862932) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1941613) (lf 6789140490831622602772) (lf 1941613) (lf 1941613))) (node (node (lf 11610988683) (lf 3506559) (lf 11610988683) (lf 11610988683)) (node (lf 64325255864371) (lf 1135020364117164060) (lf 64325255864371) (lf 64325255864371)) (node (lf 9003002018649834406036) (lf 122608298688568) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1085498367919587536) (lf 97868347342898) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1220629) (lf 1134993975838007326) (lf 1220629) (lf 1220629)) (node (lf 12819341467) (lf 9298239963929923944478) (lf 12819341467) (lf 12819341467)) (node (lf 1663131) (lf 101164197019656) (lf 1663131) (lf 1663131)) (node (lf 136905775456441) (lf 7674647265562168016932) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10551960965571011592206) (lf 1135039058432458864) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 13893165191) (lf 9298276000423524368428) (lf 13893165191) (lf 13893165191)) (node (lf 7315693605) (lf 7674692288364302270476) (lf 7315693605) (lf 7315693605)) (node (lf 3514795) (lf 1062946280492073002) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208302727) (lf 3318163) (lf 107764756545596) (lf 11208302727)) (node (lf 97318390292621) (lf 774706000279355420) (lf 97318390292621) (lf 97318390292621)) (node (lf 1712209) (lf 14161117196) (lf 1712209) (lf 1712209)) (node (lf 16175177901) (lf 11812372500) (lf 16175177901) (lf 16175177901))) (node (node (lf 113810124972175) (lf 1143993478645309456) (lf 113810124972175) (lf 113810124972175)) (node (lf 64324987297813) (lf 1144052852273938460) (lf 64324987297813) (lf 64324987297813)) (node (lf 1777815) (lf 16376389748) (lf 1777815) (lf 1777815)) (node (lf 68727597867093) (lf 1044936279357980728) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 188435) (lf 810742501865848876) (lf 188435) (lf 188435)) (node (lf 1126004373065121946) (lf 1080962874132037672) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 794719) (lf 6051198665889813790732) (lf 794719) (lf 794719)) (node (lf 17114833147) (lf 1062953976670814244) (lf 17114833147) (lf 17114833147))) (node (node (lf 123705863954577) (lf 774698303697944592) (lf 123705863954577) (lf 123705863954577)) (node (lf 128106595147913) (lf 9150539922645040398388) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047274535) (lf 96767761825806) (lf 7047274535) (lf 7047274535)) (node (lf 3277077) (lf 127554758180906) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9731907719) (lf 3244397) (lf 129756331606096) (lf 9731907719)) (node (lf 6936768500368374268044) (lf 131948911853596) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 132505178595529) (lf 122607895838776) (lf 132505178595529) (lf 132505178595529)) (node (lf 140203907735783) (lf 127553281785876) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1225023080250851336) (lf 123156241842204) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 101716973625493) (lf 9297933719155262193694) (lf 101716973625493) (lf 101716973625493)) (node (lf 8120967257) (lf 801728703729385480) (lf 8120967257) (lf 8120967257)) (node (lf 139104933028021) (lf 15570567272) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14563942549) (lf 1135014320561684532) (lf 14563942549) (lf 14563942549)) (node (lf 139100905971885) (lf 1135030259721961512) (lf 139100905971885) (lf 139100905971885)) (node (lf 8302034753247350751392) (lf 6789140486433576091660) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 14020088509751603462204) (lf 104465417158694) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 88255274414891845003001860) (lf 8855148803294062952464) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8560262142083443753096) (lf 9298113886230101524552) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 66527500509225) (lf 1062946278613024782) (lf 66527500509225) (lf 66527500509225)) (node (lf 3309861) (lf 1062950678941237304) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3359023) (lf 882808892869345340) (lf 77978150488493595035746308)) (node (lf 810742502000967812) (lf 810727101253877776) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15772278987) (lf 9298239987019668127816) (lf 15772278987) (lf 15772278987)) (node (lf 108807751488355205487591464) (lf 8560136005003482988558) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 900799099506311300) (lf 3408241) (lf 134155988795496) (lf 900799099506311300)) (node (lf 8707709976289488437388) (lf 900814488306286620) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15101206729) (lf 129756533358700) (lf 15101206729) (lf 15101206729)) (node (lf 9372026984762366017742) (lf 765702107344224292) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 114908697059469) (lf 136352529055772) (lf 114908697059469) (lf 114908697059469)) (node (lf 134702859460757) (lf 8855247890182446678046) (lf 134702859460757) (lf 134702859460757)) (node (lf 1777877) (lf 1098966279136378888) (lf 1777877) (lf 1777877)) (node (lf 139104664461493) (lf 792724804888477732) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14563942537) (lf 1135017070347386952) (lf 14563942537) (lf 14563942537)) (node (lf 21475328056) (lf 1135043453861691432) (lf 21475328056) (lf 21475328056)) (node (lf 876645) (lf 8707601870102859120652) (lf 876645) (lf 876645)) (node (lf 139104664395965) (lf 8560090982201348735014) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 872488965) (lf 3408193) (lf 15570698344) (lf 872488965)) (node (lf 57728185999399) (lf 9297969740255699828752) (lf 57728185999399) (lf 57728185999399)) (node (lf 15906414733) (lf 9372062995410194464846) (lf 15906414733) (lf 15906414733)) (node (lf 7315742763) (lf 747685509006147604) (lf 7315742763) (lf 7315742763))) (node (node (lf 15944059559947) (lf 3187075) (lf 15944059559947) (lf 15944059559947)) (node (lf 1466419) (lf 927851479636181020) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 116011094638652) (lf 1744981) (lf 1744981)) (node (lf 1657386792527921232) (lf 1062940782262845478) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 114910844690577) (lf 954852741804097566) (lf 114910844690577) (lf 114910844690577)) (node (lf 466985) (lf 9371873817837565493278) (lf 466985) (lf 466985)) (node (lf 1810643) (lf 93467615510536) (lf 1810643) (lf 1810643)) (node (lf 17114783987) (lf 828759099465728036) (lf 17114783987) (lf 17114783987))) (node (node (lf 10671579275) (lf 1117015863829921888) (lf 10671579275) (lf 10671579275)) (node (lf 117111478853765) (lf 8855392013067104190508) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925283) (lf 936845488912203788) (lf 1925283) (lf 1925283)) (node (lf 1148555360443678942) (lf 8781695105466144456742) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 13221601413) (lf 3408207) (lf 134152364916786) (lf 13221601413)) (node (lf 24741897609229) (lf 8855446040869469945872) (lf 24741897609229) (lf 24741897609229)) (node (lf 131405666967751) (lf 9372063005305799114848) (lf 131405666967751) (lf 131405666967751)) (node (lf 13429734148749317144620) (lf 90169885884436) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 774698310208405636) (lf 878288798419763216) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 64324987412517) (lf 1135023662652096540) (lf 64324987412517) (lf 64324987412517)) (node (lf 729111) (lf 14966816828) (lf 729111) (lf 729111)) (node (lf 1085497268139327664) (lf 114361021759568) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 46732801187861) (lf 94568939094056) (lf 46732801187861) (lf 46732801187861)) (node (lf 12684976283) (lf 810742494416699432) (lf 12684976283) (lf 12684976283)) (node (lf 8389402717) (lf 1044939576282251272) (lf 8389402717) (lf 8389402717)) (node (lf 1121531563521933496) (lf 7674674287159932289060) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 88521357582479) (lf 1144046259834699888) (lf 88521357582479) (lf 88521357582479)) (node (lf 44535120437257) (lf 9150485879449511854132) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443580645) (lf 8560226075896518934540) (lf 16443580645) (lf 16443580645)) (node (lf 3391755) (lf 8707691958588081111082) (lf 3391755) (lf 3391755)))) (node (node (node (lf 11208417415) (lf 3490145) (lf 130854501072956) (lf 11208417415)) (node (lf 103915460059277) (lf 1008893184392282140) (lf 103915460059277) (lf 103915460059277)) (node (lf 53331750412305) (lf 116009215361044) (lf 53331750412305) (lf 53331750412305)) (node (lf 9298240007368016167084) (lf 97866467393556) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 927820697673220230) (lf 10939072540) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 101716973740181) (lf 1008893184392364062) (lf 101716973740181) (lf 101716973740181)) (node (lf 2023647) (lf 8707493781512778776584) (lf 2023647) (lf 2023647)) (node (lf 112434676557187077582389300) (lf 1062952876890751036) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1237127) (lf 1116999921515298860) (lf 1237127) (lf 1237127)) (node (lf 4094074909) (lf 1008919572671741992) (lf 4094074909) (lf 4094074909)) (node (lf 1827023) (lf 801728703997820940) (lf 1827023) (lf 1827023)) (node (lf 17114816747) (lf 8781695104366632828964) (lf 17114816747) (lf 17114816747))) (node (node (lf 352291) (lf 1008885487810871312) (lf 352291) (lf 352291)) (node (lf 119310502109321) (lf 9298167918430513791028) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577847527) (lf 10738581518) (lf 16577847527) (lf 16577847527)) (node (lf 3522845) (lf 828760199782662194) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1335429) (lf 3522863) (lf 1071960077219250236) (lf 1335429)) (node (lf 8412526040113556504708) (lf 1116971880478474256) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14027415693) (lf 8265096221399022469198) (lf 14027415693) (lf 14027415693)) (node (lf 136904835915977) (lf 8781532962685419290638) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 80396297311661228071944203) (lf 3539313) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 7449403407) (lf 1080958476085461020) (lf 7449403407) (lf 7449403407)) (node (lf 15101206673) (lf 1728672) (lf 15101206673) (lf 15101206673)) (node (lf 1144046262788341966) (lf 846766900637040676) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 97317584773263) (lf 139651063988252) (lf 97317584773263) (lf 97317584773263)) (node (lf 9002857884217955877012) (lf 7600959365160463040542) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16711885001) (lf 6936714436824497684488) (lf 16711885001) (lf 16711885001)) (node (lf 9298276040563618513076) (lf 8781397866791225835556) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 972865490509791368) (lf 1008919577168183374) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 21475328056) (lf 8264952087519248678956) (lf 21475328056) (lf 21475328056)) (node (lf 106994141370981130044981282) (lf 792727002301153292) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1139548161054572732) (lf 8560118003799113007142) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1409392645) (lf 3522881) (lf 16376004724) (lf 1409392645)) (node (lf 57727112224777) (lf 9298059812248247402512) (lf 57727112224777) (lf 57727112224777)) (node (lf 1062963874826322060) (lf 9298167936022699835476) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 15906726059) (lf 828750302298963988) (lf 15906726059) (lf 15906726059))) (node (node (lf 9887580933094851559428) (lf 3416479) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 16308936883) (lf 1117002666804314140) (lf 16308936883) (lf 16308936883)) (node (lf 102762974726248130400632852) (lf 127558315540584) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192074449) (lf 828755800662409258) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7674638256168252833928) (lf 1008913529518686238) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8120639541) (lf 9298113863140357341214) (lf 8120639541) (lf 8120639541)) (node (lf 1827019) (lf 1044931879700856840) (lf 1827019) (lf 1827019)) (node (lf 66528306077753) (lf 936845490522816548) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 33537050976269) (lf 1135030259721961539) (lf 33537050976269) (lf 33537050976269)) (node (lf 8412670170696942895236) (lf 8855446056262632734764) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876069) (lf 1098975075497836556) (lf 1876069) (lf 1876069)) (node (lf 9408965512754617893054) (lf 129753513033766) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 7231862348606289805445) (lf 3375445) (lf 114361557975096) (lf 7231862348606289805445)) (node (lf 59926403964941) (lf 9150666003643397701648) (lf 59926403964941) (lf 59926403964941)) (node (lf 131405532717199) (lf 9372081028500401651824) (lf 131405532717199) (lf 131405532717199)) (node (lf 16980484331) (lf 93468420816916) (lf 16980484331) (lf 16980484331))) (node (node (lf 43432789811215) (lf 1008895936393117712) (lf 43432789811215) (lf 43432789811215)) (node (lf 64325524332597) (lf 1135030259721961500) (lf 64325524332597) (lf 64325524332597)) (node (lf 581655) (lf 14161576004) (lf 581655) (lf 581655)) (node (lf 16846332147) (lf 134152231059572) (lf 16846332147) (lf 16846332147))) (node (node (lf 14295408787) (lf 113262784528424) (lf 14295408787) (lf 14295408787)) (node (lf 12819194011) (lf 1008900880973791272) (lf 12819194011) (lf 12819194011)) (node (lf 8389369885) (lf 9003056017858387312648) (lf 8389369885) (lf 8389369885)) (node (lf 1121530463204868280) (lf 101166076067876) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 8191075032088930599054) (lf 1135043458626453624) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 99135754491495030974873608) (lf 8265069185507607035956) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 15906676933) (lf 129751768203276) (lf 15906676933) (lf 15906676933)) (node (lf 3293453) (lf 8707709972986590625834) (lf 3293453) (lf 3293453)))) (node (node (node (lf 40134925950981) (lf 3309923) (lf 15570813032) (lf 40134925950981)) (node (lf 130304007577765) (lf 1144001175226662940) (lf 130304007577765) (lf 130304007577765)) (node (lf 62127843385361) (lf 116009483894820) (lf 62127843385361) (lf 62127843385361)) (node (lf 7584211023) (lf 101165002326036) (lf 7584211023) (lf 7584211023))) (node (node (lf 1187857) (lf 107214463729692) (lf 1187857) (lf 1187857)) (node (lf 134702859460787) (lf 1144001175226744862) (lf 134702859460787) (lf 134702859460787)) (node (lf 2023575) (lf 8781289765007005958152) (lf 2023575) (lf 2023575)) (node (lf 139104933028083) (lf 1556640) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10134659209) (lf 1144021519279570988) (lf 10134659209) (lf 10134659209)) (node (lf 8389107741) (lf 1008922871206674472) (lf 8389107741) (lf 8389107741)) (node (lf 12986944728738600517712) (lf 1062937482385784844) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2072701) (lf 130852890460196) (lf 2072701) (lf 2072701))) (node (node (lf 1400995) (lf 1143993478645252112) (lf 1400995) (lf 1400995)) (node (lf 128107132035209) (lf 9372026952319524274228) (lf 128107132035209) (lf 128107132035209)) (node (lf 15503777959) (lf 91268994875406) (lf 15503777959) (lf 15503777959)) (node (lf 3473695) (lf 1062947380406353970) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1335431) (lf 3326259) (lf 1556656) (lf 1335431)) (node (lf 11208507526) (lf 9297933711458680799248) (lf 11208507526) (lf 11208507526)) (node (lf 14832771269) (lf 9371900865823608832078) (lf 14832771269) (lf 14832771269)) (node (lf 136905372803273) (lf 8707908115977032499214) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 13624254603) (lf 3252619) (lf 13624254603) (lf 13624254603)) (node (lf 166033638080526) (lf 900818886352863260) (lf 166033638080526) (lf 166033638080526)) (node (lf 132505178546321) (lf 116011228758052) (lf 132505178546321) (lf 132505178546321)) (node (lf 62129856946257) (lf 1098968479770247204) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 97316510998665) (lf 878296495940796446) (lf 97316510998665) (lf 97316510998665)) (node (lf 1396180759429398566) (lf 9150485867354883948574) (lf 1396180759429398566) (lf 1396180759429398566)) (node (lf 1007709) (lf 90169080578056) (lf 1007709) (lf 1007709)) (node (lf 9298276040562678857908) (lf 6789167521225479897124) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 972878685320413320) (lf 1135020368882270286) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1663171) (lf 9371756731943835041836) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 855777397084340236) (lf 1876163) (lf 1876163)) (node (lf 2089087) (lf 8560136018197622521894) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4630683653) (lf 3227973) (lf 101167015591986) (lf 4630683653)) (node (lf 1400875) (lf 8855364976076177129488) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 9372026969911710318676) (lf 1695823) (lf 1695823)) (node (lf 16846250155) (lf 6272631656766815633428) (lf 16846250155) (lf 16846250155))) (node (node (lf 9887652997286160605188) (lf 3408255) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 33538930286643) (lf 1008919572671741980) (lf 33538930286643) (lf 33538930286643)) (node (lf 134704470204565) (lf 14161428530) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507057856689) (lf 1062942981286101034) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12013707411) (lf 1116999920575774750) (lf 12013707411) (lf 12013707411)) (node (lf 16644513972) (lf 9298167906335885885470) (lf 16644513972) (lf 16644513972)) (node (lf 2056403) (lf 11812274184) (lf 2056403) (lf 2056403)) (node (lf 13872496542763149099064) (lf 11812503588) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10478164998020038606860) (lf 1144037459110920259) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 15503794375) (lf 9150666019036560490540) (lf 15503794375) (lf 15503794375)) (node (lf 7047258149) (lf 7674674273965792755724) (lf 7047258149) (lf 7047258149)) (node (lf 3293443) (lf 846773498377895978) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617368583) (lf 3359063) (lf 12752224316) (lf 2617368583)) (node (lf 59927477723149) (lf 9372062961325334003728) (lf 59927477723149) (lf 59927477723149)) (node (lf 8781650092566125297806) (lf 14966390792) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175177957) (lf 104465417011220) (lf 16175177957) (lf 16175177957))) (node (node (lf 113809185431691) (lf 1116999919636250640) (lf 113809185431691) (lf 113809185431691)) (node (lf 33538661720085) (lf 1144046255204073500) (lf 33538661720085) (lf 33538661720085)) (node (lf 1827033) (lf 15839518828) (lf 1827033) (lf 1827033)) (node (lf 2007157) (lf 11946688562) (lf 2007157) (lf 2007157))) (node (node (lf 14295670933) (lf 138546787147816) (lf 14295670933) (lf 14295670933)) (node (lf 855787295240175770) (lf 1144008871808172072) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1810645) (lf 134149546344456) (lf 1810645) (lf 1810645)) (node (lf 8389615723) (lf 9002857874867945439268) (lf 8389615723) (lf 8389615723))) (node (node (lf 8191210140077751713934) (lf 1144052856904466556) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 110514274869385) (lf 9371873829932193398836) (lf 110514274869385) (lf 110514274869385)) (node (lf 15369543845) (lf 855765302590472206) (lf 15369543845) (lf 15369543845)) (node (lf 3490065) (lf 8560226092389193351210) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9740205152082650513412) (lf 3309929) (lf 134153572876356) (lf 9740205152082650513412)) (node (lf 103915460010125) (lf 113254932480028) (lf 103915460010125) (lf 103915460010125)) (node (lf 16174948559) (lf 116010423418930) (lf 16174948559) (lf 16174948559)) (node (lf 8523735119) (lf 12751896596) (lf 8523735119) (lf 8523735119))) (node (node (lf 44531361882121) (lf 113262784528412) (lf 44531361882121) (lf 44531361882121)) (node (lf 103916265447589) (lf 8264916051025648255006) (lf 103916265447589) (lf 103916265447589)) (node (lf 5973385289) (lf 747685508200841224) (lf 5973385289) (lf 5973385289)) (node (lf 139104664576181) (lf 13959954512) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12416376969) (lf 1080962877555081268) (lf 12416376969) (lf 12416376969)) (node (lf 12685058221) (lf 1144030862041055272) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401457315920) (lf 6272631652368769122316) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 14020088513050675216444) (lf 801737501835673638) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 88253503491431971867082756) (lf 7600770206279531741200) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8560226109437932765320) (lf 8265069196502723313736) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66528037642313) (lf 846773496498847758) (lf 66528037642313) (lf 66528037642313)) (node (lf 3195173) (lf 104465954111544) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597579) (lf 3424567) (lf 1071971072335528016) (lf 1597579)) (node (lf 31338833174565) (lf 7822230214356251344912) (lf 31338833174565) (lf 31338833174565)) (node (lf 14832771213) (lf 9150666037728258162766) (lf 14832771213) (lf 14832771213)) (node (lf 1117020816129425608) (lf 129751902421006) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 11476885643) (lf 3449251) (lf 11476885643) (lf 11476885643)) (node (lf 131953275011216) (lf 1080962874132037660) (lf 131953275011216) (lf 131953275011216)) (node (lf 1745107) (lf 122607359016998) (lf 1745107) (lf 1745107)) (node (lf 1657386792662171752) (lf 801732003874881574) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 114910844559501) (lf 900806791725080606) (lf 114910844559501) (lf 114910844559501)) (node (lf 1515577) (lf 8265069173412979130398) (lf 1515577) (lf 1515577)) (node (lf 679963) (lf 855775197792616456) (lf 679963) (lf 679963)) (node (lf 1040503) (lf 8560054952304818077732) (lf 1040503) (lf 1040503))) (node (node (lf 1946378251) (lf 1080980471888609364) (lf 1946378251) (lf 1946378251)) (node (lf 11953940565910645915652) (lf 8265069181109560524844) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1892547) (lf 93467883945996) (lf 1892547) (lf 1892547)) (node (lf 14093884496544902529118) (lf 12752044070) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 11074084997) (lf 3424585) (lf 114361155321906) (lf 11074084997)) (node (lf 15771984011) (lf 8855391997673941401616) (lf 15771984011) (lf 15771984011)) (node (lf 100949364644900102929465358) (lf 9150666047623862812768) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727060930667) (lf 6936714443421567451156) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 95117487743109) (lf 3539327) (lf 95117487743109) (lf 95117487743109)) (node (lf 33538661834789) (lf 1144027563506122780) (lf 33538661834789) (lf 33538661834789)) (node (lf 9002984002601856041108) (lf 14161477688) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1085498367919587504) (lf 101166882226232) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 29139004465171) (lf 1135014319085289502) (lf 29139004465171) (lf 29139004465171)) (node (lf 16845889725) (lf 9372026940224896368670) (lf 16845889725) (lf 16845889725)) (node (lf 2056347) (lf 7231970428395444469768) (lf 2056347) (lf 2056347)) (node (lf 136905641238745) (lf 8707664933691781955620) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1288081172555055126) (lf 1135039060579942512) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 15503777927) (lf 9372062976718496792620) (lf 15503777927) (lf 15503777927)) (node (lf 7852564549) (lf 8707709956493916209164) (lf 7852564549) (lf 7852564549)) (node (lf 3211529) (lf 1098975077511102506) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355786375) (lf 3375457) (lf 8560226102284798001212) (lf 13355786375)) (node (lf 130304007577771) (lf 810734797835190300) (lf 130304007577771) (lf 130304007577771)) (node (lf 53331750412361) (lf 14966423564) (lf 53331750412361) (lf 53331750412361)) (node (lf 16980484325) (lf 6789203541226405904404) (lf 16980484325) (lf 16980484325))) (node (node (lf 113810124955787) (lf 1144003925214478352) (lf 113810124955787) (lf 113810124955787)) (node (lf 93091568025198314593337364) (lf 774706000279437342) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1728711) (lf 720652915320127496) (lf 1728711) (lf 1728711)) (node (lf 68727597867061) (lf 1098979474886524984) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 253975) (lf 900814494413422636) (lf 253975) (lf 253975)) (node (lf 1126003272882405530) (lf 1116991671687872552) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 778319) (lf 81373255860236) (lf 778319) (lf 778319)) (node (lf 16980599027) (lf 12752027684) (lf 16980599027) (lf 16980599027))) (node (node (lf 15100813457) (lf 810727101253779472) (lf 15100813457) (lf 15100813457)) (node (lf 119311039013061) (lf 9298113875234985246772) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040927463) (lf 801728704132038670) (lf 16040927463) (lf 16040927463)) (node (lf 3375389) (lf 8781713122063677227050) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13490004103) (lf 3309933) (lf 130855843250256) (lf 13490004103)) (node (lf 8707709976289488486564) (lf 136347495235612) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912858284177) (lf 116011094507580) (lf 114912858284177) (lf 114912858284177)) (node (lf 132507192058063) (lf 129752305074196) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1225023080250834952) (lf 123158389325852) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 134702591025317) (lf 9371720695450234617886) (lf 134702591025317) (lf 134702591025317)) (node (lf 8120901705) (lf 828750301493657608) (lf 8120901705) (lf 8120901705)) (node (lf 136905641205973) (lf 15839002732) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12416360585) (lf 1144021519816441908) (lf 12416360585) (lf 12416360585)) (node (lf 138551150149804) (lf 1144037459110920232) (lf 138551150149804) (lf 138551150149804)) (node (lf 1013431976714764448) (lf 6936714439023520940044) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 139105067245805) (lf 1044931881714122790) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 88255274414894044026257412) (lf 9150296708473952649232) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1663051) (lf 9371900862525073948744) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205487820872) (lf 1071953477867782158) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3326245) (lf 1071957878195994680) (lf 3326245) (lf 3326245)))))))
set_option maxRecDepth 524288 in
private def p38094 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d348df86d722d1475642f9096a2d345a48e051d38ac21c7c3cc51d18df62d543818b470dae29c42a78373238145f68be8b4d0df61c0c1bf51cf87422d228e6c5050aa215fa8e5c799239322cc45a88250711471e336879aa38b158c8e1c54722fe46c445684c5115e21842b951c18e3e46c28dfc54b0a8a2d545a791bd8aca46b28ddc38122d546e61da83fa916322bc45648539162214c25751b78aa615fa425c7771096425a8d7cb470dfa2d52429c89f10a545f68be8b5714e20d8c3f18adf0ad645f45ab8a7106c646ba8dac54d236712748d951af8fc62b7c2a6849d0dae1c7c8d88b550dfa2d1c8d78147169e46ce27a84af2172425a8d8c5610ea645fc3cc88ad116f22bc45b51af8a16076c8ca47e38ac2153424e86d7033646bc5aa86fd168e051c0da87e10fc622bc44f87eb10a606fc26384aea35f15843a9917f115a22bc3f588b7231f06fc2688798a2fb29c42a683630ad21c8c3b491af169e142c3d4838115be45bc0a38b4705f61bcc380874d231e45f28d7c7690e4615a4538854d0aba13d43d4838115be42743f488b510be15ca8d6c50b232946ae2578853113e1f8c0da51a98bbe1e9a8d3c7770ae6212e42588aca34b1c8c2b4860b0b5a1d9c33c87a6a347127c37f91a1a17e16b28cfc19b14e1467636b8776a3371bbc37c85aca33321a43f85197915e1f828cac5550afd3b6e1b19189213a0c7c19483210fd22d4c5a388b51db6465409e815722de15345a651958a2606448c9c4ef0e913b6e45583630dae1c0c37e8b4d16aa153476d917f16ad463e8c7838115be464684e9173a2e61fa28c7c7690dae463c8c18b52a31f0ca438e918915be076c5a7855d09fa15cc8c6c7332317219c43488a2a31342748c3c389230b1fa48c0c8b510493b6e41287692302460c5a983291db5460e2b487230f5146063b4856907020e241948b530a261bcc380872322fa1d328bfc7530eed45f64a3894907061e9c2ef85ad0cf245ee14e8ed0a2f3144c1bc8b550a9e0d8c0c8813d22de2b7c1c08b5722ef15843a9871f0f3245d64599173916a45c6412838aa2df066c84e81b522db1fa445a87dea2d7059484d50e18aca43828b4c36f14e1459e391870322cb14143a441fb807207ea8b1c557074212ea2f7c09521c917b62f785ed09e1458631a8688843b07b42f7821c8e9f07b410c83370e4a1d3a8afc095018d457640887f4a2b7171430d51598b8e186a8abc5c907aa187a8aac105018d454e2f58688a2a30c9c5a3514f8d6e17142f2861aa29b174c387514b8c520a128a4c5e52215451e03084f08af3136426d8578a28b177c344514387061a0c07451418aa212f289fc09b04810e7e1c8839ea27b07c417486d1056520ee42e883aa27710542148540a2730edc1fd51378f0a0dfa89ac4250a81191634a8644a2670ee4012513181de0a8a897c08d01690e761c884a9073944b628184f0a257171c30e5129809612dc0ac51278d52187210ec06904391d3e2f784f08e8f1d1c26d874e90eb225c43a51258c52199a891c1ad035600923e5c8a90f9544862ad878ea23f168c344510180c6440288ec1ab06b5446e2e88666a233225c43e5117872216fc254839ea22b07ac0248303041d21ee21184110a81204645388108f2b14ec21846458c4a176c322858f10f6229c436478d8f1a14ac3ca51138bbe1872888c5df0c35443e41c88939106224a3dac13110721ed43ee814aa21b07ac0228277040d442e031821a9103114427847bb8f762202884c08d21c608e2883c1eb009a175c106510590f6191a438c58f0f7621c2316c39500ca11442f483c08c5718ac3168540a20718a4344443583d6440c10585910b2610d2881c0090016440610d859b048143fe3178240a1fb200c3e450fb872601342eb83ae9007229c40144358436004c120442f886a14a421750f9880a10c287bc51107f543d605a90f390fe1f3e42e87cea1e31f34877c897106d43b60f5804d0bae082a875c87d0ff3225c3fc50e98b7a00d40ff50e78136439631a8240a1c7191c40188a710f543862a885010af9437e3e990dd916a1fa2075c4d30fda227c42c40e981d2004c07550dba1161a5484650d98142150286bc6d10b8e1c3286ac09d0a81434e38d873521a30e34867c89d113e20a22bcc5650af21e9c29d84529083222c42050cd8aca142424a857c8c472c0458485f7160d188631185910c41432e2b2850b0afd43262b2847508021152859c5672165431e04a825d018d0f561f283d509e1431631a868a8c6f18dc12050c386be43063b6876b0b590ff60d3802487ef0ff426c83f6a17f18cc3188540a17b14440c950bb8a22065285cc8610c1322bc428460786ce2f3a2c2c6090b0a181a85bc7e1109722bc43047bd8f7a212a858c5090aca11ec85885290af5132e26884cb0f3142d62b383b5080211cc22a50b3876a1162858c3b50aca11ec22a50af8ed21eaa856c565090e154c2bd50ab8ec61e4a854c40108551a3e68c8d29044e34ba346c68f0b361a32853c513032942963cc83598fe221a445e41978c7215020c6c19709ba06321abc3590a7e0d5a851c169034a075a850c5c70c31427e327865f0b5942762b1819b2129194632886610b59426e0d481d0a1330cdc0c850978aba13d42a28572a12b057c0df50938126025c2a05091826e0aca847c1e303f5) (ReplayFast.packedGroup 6 0x7260e48b53065229c44558adf247f427491ec7e9247722d48ebc825071922ae45591d703922d4c53892378aba46dc8f8c86710d220b45a7c329071922ae53888ab15be2d3c91b84f30336158c8f84b4fa4762d5c5a751418ac6450291dca710336158c0e48b5309fa47c62a491f10ae548e636f8732a36f13f42a4857296af15948db48ab94e222ac5ab92378a1a2d3a91ac79923c215ca5abc1c916a6426c5ab523389321602918c56b22d522ae53888ab16af2d5c8bfc165169522ae0e48b530e3a426c5a7816511560a6c768509b865215845aac4fd0a9215cc5a6c86710d220b41c64133862e0c7409982aa969715ac1c0909a9693055c25e4a0589fe17dc39a48ab83922d4c2b0856b0352073c06480dd169619dc3ce88b3117622d444588ab109228142a185510aaa2d345aa86dd22fd28162be90cd08ba28145a4456f89f611ac2b7522f81ba42d2916c4a30a8148862f2861ca437424c0124459890a11628e7c6110b5a45ee32487610f1545e62e58208a2831d4c90d9094a13f13ec23685709dd7156425e4edb904a20b445a88690fd2219c3f181be968f1584336838b104a22d43f488b3037e13443ce49478cda1a923f9c49f22811fc641887f28c0b3b6477582d31d1d12e62a9848f0af90726302917b09722d3c28587490e421d1c2f08edb14e207245ab81db15be42743f8922110d2462445e832123a62d1c3a9894716a912e653881c916ae12e45aa89498ea60dbc8ba91d2897318148bd85130e921384538854903922d5c2b0894915be42743f488b510be425c2b98b4d09f615648e784b8929318148bd85130e921c843a385e11db607648bc8321168e251e1bc89471292427c3c65179a2f60a6c8014edb94e248b45aa836f1dda0dfc9168b5506de3bb4648917b0c0a144c76d874915be13bc8bc909aa45b45ec77086050e8e144c3a484ef0bc206541908b4706f21e342e28ed10d6e0a94915c0850c3948a616c8f42a44f227c40f52258e4a1c842d6521b86b2474a908d187037d45ee8bd8adf243629c2456c8af115a1de28bdd17b2422475a911c75306de4602910c36306de2d5490fc5550ec61e3a908ca7122f60c7c302851302f60cd45a38367071220b44348867212e484290ec825105a22d443487e910ce06fc28c8572a2f729c48bd8adf24370c7c19a8b4706ce46228bdc51322f546068e491d2a2fb4604459517b8ad60c7c302894714e245ec3a284ef0e321c9484d821922fa07245ab83670ac23bb41c48ea90676209475d88b5051622cc3ce517b94e215ac8b58335168e0d9c30289471dda3c0c8bd83390c223b5c10482c71d3148663408452a3a347443f4521788961a2a90ac7670eca16b2909c4a30eca1b52908d20b1699483e2b4876907021eba906c0dd08a9482e24f85570979482624f84bca40f0e8425c520588f210042165203905a46640e052018b8a199a8ffc49f097147be43488670ae546ee4348866a243117c81041c98c0a1c8c289874914e2072456f91210336158c18f9187212944861b1836f16aa1da489051a58a9a45ba8bec335168d07260e48b518ad207648dd4a05876611020e4c1c90e4645f456f86050a2646943a241c98e4628148be8adf0ad218145a882a51da232cc28987450e9247bc0e484f10bc647fc30e85cb066a05ec79b8b4705ae39720e4c56903921da43d451ff87b20ed48108469169547f60b583b909e147be1528723140a45f456f8ed116a218143a287490be60c7c1c7882b111622243b485690f521e9c0e586691c021a94068847108de2d2c5a790b1169146963918569128e252430891a50eca0e043d451af8c224692893c5df0b8a449a8beca050e4618142898749063e0cd45a3815f23de461c873c563019a070a3f1c4c70ae518163f18b570ed218123fbc83110d5181687387e316ae1c8c2b4917d128e1e9c8ff8b4d14e21fdc30285950de61b441048b47028e251681d8f591cea0ae40bd904a8fef0dbc1b391ae8c0b144c87387e316ae1c8c8be872d128e25144a491fd23ea19f42d785c70ba617543a6906320ba3d640c281fb043235143fb8f9b079222a410a88730c0947fe3f18b5722fa251c4a487030de21bfc37d8b4723ea2d541b491fd853a40428fdc48d0af547e637987010b5947de39185690dde1be43ae91f6a35712748d550e7a2fa1f8c5ab90e7169e15a48d68b5514e2467e1b78eeca1cf467c56f87e316ae0e043f18b570e4615a48be89470ed206a41ae87af21ce074a8cfd17d233e2d3438186fb168e2d541b48eeca33f467c8f951f78f4e47d633c867d0b5947ce2ae909723e3217c45a87e9212947b6289819090970da4425518f8ac2463a8e8c8b510bd463e2b9885f116a1fa4459918ea38715848e151cd8aca47328b4c1a701aa073a3f1d1d1169a45a456f91ed168e1bf45aa8a7106de1f8a8f6d1ed23df0d9c53851eda2d22b7c8e88b4d0fc629c28f5d09723d30e248f3c86710d220b28f2c50f0c2e1d3245bc8b710a1478e2b2850b236d478642f91df916a22ca8eec753212e217c8edc8b51166474a8ecc763236b156c32c8790a2d345a48da91d783b62d3a8bfc36f22fd46d68e88b4d0dae425c42f88b5116646d45a386fd16aa46fe3a991d2a2d315ac8e88b4d0dae46fc8b48b550dfa46b45a38b4f2366051c53851b594e2051c8da5169a3a2)) (q (ReplayFast.packedGroup 6 0x4aee1b1878ea57319242d652b782ca0764042818ea483155492048b3916a15844598798a56b15948ca52b3864e0e3a409c89710254ac68c58734a38f15848e3518fa31e131c26290a4a55f1bf4956c3350e8d48362b583b508fe48325a4c50716914aae0608024895b127425652a980e234da8fdc56523f549762b1925c8fd3158c1c68825105222d444f87e9113a06fc2688734a54f465c41350b38cd242ca40fc7ed113e207c5cc52a58bf2409a866c5fb204d42b628690aca12b077c8664eeb8a0a3baa264c4c90336158c0e4832721294a8e3a685e309e146ae0a391aaa53f4a7c3a252a18e461d2294fc6a906721e3294ec14703694a6e0cd83332533158c84ad23d21291ede003885d0f6d4a5e193838ca52b217c949c8b50fd242725a4c709169143960f790e4897b127c2ac84bca51b06b4941c4050a814986354878ca4af04f40da52198462345a8f7c71d06561cd28d6c85f116a1fa48b5c56321292d561da921895f313b40c744c9839213242b285550fc22be48d6850b122a15ec578832d03be2d5424682a522a339740bd900296ab04f40a38b5495f313243f0855515f143fe3108efc95f32bec2b281c90a1a15fc2bd81df091a2be415285f9204e42b431047d990621f6250ccd4d1a2a088c6904845916a211248ac76306f21bf43c748678076031a3f1c1ef21fd1f862aa874f8aca076c92b44c98ec628642648af706f22bc43f181c9065a0d8c289874f23062bfc2a4855d071a209c41688af10d21f84433891496ab3bac57a474f94320ce42648af706f22bc43a787e2922b15cc84b84c515ea472c775813d10a11d3e0e4851315e20cb448b8915070608442b48b55053a3b448018cb31f0a05d43a74b558e4647dc40ec745242646ba3f1c1c9065a15741b18b5515f5132650c83790fc613245c7837906c6152440e856b22d520762ae81c907022e5c8a8871f071e207441684c723dd2076108838f063a492c41244c9a51a072419683630ec6144c2649183176a0e3c41388af0fc220748c088518a4a145c0da481d827a051c7758ba48993144c0b2928d12c6072419681a906c60e0419d8bb50ac21c7c108838f104a209c45a88af100e207445988511732131c264929305364a0c0e592610f3a19a43368deb175e3dcc10c52618dae1bec5d2854d24c14a4e0b2856b03b2073c06480dd052e19dc5cf516ba2d6076414d9016a51b15242ae836303920cb494683889dd7127c7755291898e131418e5207893a13e40a386e30a9a12ba8b1c49f240d285624f91628fef15748db91e724cd1f8e50c837906c61f8c5c9915125262e3a3f1ca1906f20cdc2b5836303920cb43f18bb10fee45ac0ec829b1fed1fde0d483810fee2ed23f1c56b0aba15243f1916b03b24a4c9488a14a52715745aad1e9236d1f8e2a481c907022d543f18bbe9113222c444519389ba464a7c1c55b0cb21e2a7b9c7250c161d126f5cf731bd60a347c14af38ab61e2a50cc1c914324a4c57b83270aba2d545798afa96ab15745aa52938ec60e040d4835b06ba07c42b481a9070205940eb809b048218d4857528f8ab6150250cd28f15fe28645da4bbba50e072250cc1c9064e05940d485490aba25b43b1838d105a08448da886917760a7443392830aea07642388a1895e71524289929315f20e34416886910ce425c2b78af515e6127c37d8559240d4a4e2898917122a4a4c94a8af125130cd437e878d25121d2294ac51306ce412c662817b1cea051c57a8eeb8df63baa949cee11dda0cd41b38af0a5230e3c416886910ce15d484b909f08ba11c42338ba917362edc5d0855907421964854528fa51e07242a483270fc548ee18e923b10394a3e0e4871f064e15843b191b5175e19b41c6917d0f392d2624f8559169149fe0b2856b03b2073c0ca819101aa49fa946c825105a22d4434881d10ce15cc945c4c7098a2e623f1c5610e3e08441c68825105a22d4434881d10ce1f8c18e468f9efe08c434752898caa1924912528785364a161088f7ca50715ac0e78e9d00c6085a940c55b0f2149fe0a69250901f20c44074b9984220c723fbc5610e36072493f88b511661e74334881d06661fdc0e5866d0cee0e34416886910ce46dc5cf8baf04220c7426390d30bfa2e64417c47d21651fde0b285610e36072493f88b511661e742b58333039e1fdc14d8677071a20b44348867236e258c5cf821101c2085c74e47f78ac21c6c0e4927f116a22cc3ce833301ba19dc1c68b9f105e1fdc8db527f8666475a93ec29724f722ec405c88b101548462b19210a4f3127c5a452038ac60334901838aa4ef22c441350a58ac24292929d2530e65472e2b091caa4eb15643c952738dae1e32938c4010a8149be29e8432a4db053c012526b87b613c2934c6f50b59463627e90970dc64632933c32f24cb0d9c1c452358aba151c3a99234a14b42940df52638a0e0642930c147095d497e24e86dd095d497691e81bea4b7159492b5259889603a292bc50d0afd495604290baa467159491952538c12226a928c08100fa0092927c6e30e65493638d91b0a34f157427e8547234d492e45a881ca493477c44c4857916a215c26952478e4e1ca42d652458a4a474a25ec5070979490e36b8732a483159424985090af52d4e418882e95bf22ec424c88b109129c632c8491086122ae38485590f1d) (q (ReplayFast.packedGroup 6 0x22929ded3bd216f42dc2b953cba37615ca9e4c6cf0e1d4f1e0b38086a78b024406353c389d60fea9e0c3b508a54efe3b0878aa5970c94965530fa32e22c498753bd833606d29ddd1bb0ae94b9632a92e4a7731c8436a53b789b613bc0c753b58cb24ece24886c6a76313bc0c853af8a7a10c29d6c0472757174c1d753a981b600929d3c3af0b9e10c29d2c5fd23dd4e8e2ad865927054e863b183790f2542a623b90a8a20b163c882539f8e461d329cec75d27371c8c3d3471787661c5a9ccc4ef03294e5e4248864a72b05940ca53938a4606f29c8c48d0b0144062809100a71f14242498582a6d30e6436b91fe942b140c2ac8659091228541d09368a71b0e84884538b8bbe1a2a9c4d253095d4d569aa88baa67f11f499f53878a7610ca9c2c0a508654e0e3b1878aa7030e049bfc7690f514df63d38669038610fc9bdc8490fdd4de63b08540a6ef1d8c2a0537589a21cca8d9d1b307f14dce020803b085d4dc61c087a8a6df14ec218936d8856011c1d7536b8aaa15ea9b4c42b085e10149b3c043018d4d9620185aca6c321148ef9360a6c7481c3719252a6c310ec9afc5210f3d4d762928798a6b743748ef9245a48a45aa9acc5ad26af101c33d8452a6ab212421f53538e361e7a9a8c3550a814d3e06681c306b21e629a6c59d0e194d2e04d90e4a6930ec48645347a65e474a9a2c63d0d454d0e38d8798a68319dc3ce52c38dae4b0a99fc3b508a94cf67b987610f1d4cce36b9332a677101421653398e3648d299bc3b308794cd62e68666a6670e64255533188061502997c8bd265b46640e1532b8a1615ea994c4d90af54c9e0d481d6a64b1e0c2a0532390be43740de532188822b7c3cd531f895a18244308570a63b10ec34e931b8f7a223298cc135039d4c5e0b48024a62b1c6c989c7530f314c460d481cea61f21443bb530d8be61d2a985c40108a54c261d984408e2f19bc22047118e2e165438853078a16160a982c523087942e62b890b9095d4c0e0b4813aa60317ac10d52e7a17e1a2a970c75d0f554b6e3db87c6a5a714242bd521d8aa214042bd51fd8a0628528e7c04d0bae083a8dbd2e70f4d46ce275874ca35719b43ce51a38aa615ea884c3b507e544062a8857e80bf016c02f8454a1d300f402084baa13f017c2784edb875247fa5aac66f0d4522d630591ce915f1bc48d148a98a0e4b6a453c5bb2211227e28992d2913b15348d5484b8a8e212a2aec55d2439225e2ae8eda8f6b0af43da488b8e3e2e62441c545236521e616d92e090df11f45aa44598ace1162436c55d213d07ee2e181fa90d315748db485d8ad647f242dc1ef220120c62dd839e8aef078c87441c18ac607022afc55d0aed0aae0f482aa8473079c11c439b87220e6a0fcc1e303f107fe0f181fe887b157c21e44af893a12ba255c49d095512c624e84b08aeb15742ba47998ac21e620dec5630379070e2b181c28f3715843cd479f8ac21e7a221c55f088511062af84408877157c21d443f8abe10fa0fec1e303f907de0f181f6903720c440d47d790d21f5a421c86910851ec644b87b08fb7225c3ed47c1912e1f0241ac8a910691f5644587d48f73227c3dc4801913e200242cc89f1139023e457808e903322bc40c4807916a201a411c82310f120f6411883c8f8721743e147dd91061f722c7c8a710da163a3e3c86f0b1d134e42d84d28f732164269408f8f8e023a003c7b9000d1ece3d980068f631ec4003456f8aba15ba0dfc563037d15c62ae8570a5ff0ba409cc6d102720aca8b1c5030aae458a97ec16503a11e762b0879ca35315a48d444b98aca12e295bc511256d46562b49194a22f00dc88b513f83de44fa885c1ed221517be0f785eea5f717ac862463783de18da857c569215d083e0f5820e841b07ac10643af87260eba36ac4a30da904ee252813a841307ac104420b83d6082a103c1eb040d16062b285808aff15942bf457d8aca15f22bdc5650af5086e0f6821a843307b410c421783da085a260c49f098112ee24f84ba897f127c25f44558ace11522c1c5650b050f061ca83c0848307bc12044578ace115a229c56708a5116e2b3845a8f5f15a43d747a78ad21e9a3d5c5690f550ace0f882b2a12307c484841d58ad607520e7c56b039d07462b581d083a715ac0e947a98ad21ea23d6c5690f5944662849118a5f31d748c152138e4e484a8a4c1ed229110d612c8434a14715ac85152f782c6063a97ac50f0c2e1d2a0ebc56b03ad4bce1db84f0a5e30ed423f83faa5df100421852ed8c2e1d12924d2490e654bae24583f4a5d3171c386859d0c3546a639491a8a5cf1c1437a91f4a5cb192492352e38ace0ed427852e185aa0b747a252df86fe3bb296ec2111d454b6e0c88195029e49428b4c56b22d14b661ee84f0a59b0ffc052843086e71b941b951198aca154c243857c906f446441b48538dca4b321b9c49d0a9e0dcc42952d78b96187296ac06d01fd214e3bb814710a54b4e39183350e921d3437991aea5a317e48f752cf81aa036401251fb8aa647ea966c54f06e646aa2b9c55d0ae54b2e38e8732a283066c8a046a18e8a1e2c2f9863d0d414b268678386a2f307ac8bc52c78dfa1d22962d17d07194b0e09e9208a58304f40c847618ec21d7c2d652bf84223de241fc89f107d49869308746a573195495c52bda54e0e123f3c8310fcd) (ReplayFast.packedGroup 6 0x10f2a80c74d0e92182c8fc53ff89ea4ffaa7fc5670ad253f6349868ca9f7144c3a64317859a0b447ab4315862e134418a50f180660e6c87880aea9f300ac84754f780d2018c22a54f58c5e097c89f54f3a1d6191a90bc6290bd61aac90b54f18062423a72fd4f11cbe0b5c79c54f185820afc71e50338a1a3d1e0ef84b89e7b19dc3cd4c0589fa13ec6024e6b8da20aca720ce411cd63d1c16290329cc70b4415d8f249c83390473182d11e79390615c82bb1c8153be71a8e9905a23b82a76ce7b1ec60b4482754eb8a0a156437d91fe8cff19fc1dd8452a9d3155c20084770cae0ea421553798ab64de2a73c3e90b9201041d754e58b8a17343a254e389f6117c2b84099826a026401254a389f6528aa6ac4fb0abd19162d88644a6c313ec1d9845f0cee157c9b0885e9f9f018ca544fcba72e10ea7c3c8bb117a21248dd843b098615c27aac507010205540c74f519b463ca412a900c9e43240c2fb88f29e3b08447c54f199112219278ac5cf0ba61e326dfcaad0bf229d268cca7d0bee29d2686cd0d045e088c68c4dbd9b7a4042686cf151a1936f679b82511b6136768058da904a23cc269ccd051d4a08847484d1b9a7208bc1118d1a9a733e1c1108d389b3336647918d9f04a23f426cccd99049609146c44d99a9aa3d626c1cd831ea2091c6de4d83849609146c14d959f9636641288f1c9aff36746df8d95049235fa6dfc24f1e3136766df8f55048e3f3a6c3cd87049609447904d879b3a09146c354e1820a047c22a54dfa0c63f741228f6aa9bb1aa48ad54c38ba2530c10554db8ba2082a85cc4f5217153663ec886aa9af11d42bd54d59b82091c7e854d38baa082240dc6e310355346a0b861a9e33095478c54cf808a081aa19d4330fd53fbe7f99003057a0aec15c902f1cba518c79b481ba40e051c42a881b05c13f0e1638e829e7f0ae474c4f1584523c1a6d9c3231b2308447504d7b9b2235ec12482471b6535ee79f824f1af536467e18f1504aa36427d9cfb31fde092479254cd80360562a65d093236e031aa64d4c929963d0416a8e3aa9970b4c1688e64a99340d472f82dd1e71531e2e88208a98b010c0ac54c3801e004492341b98bd6442a0d8c1b10a3206e2a60c5e10e5552fe27e8572a97b156432a87050f1552ee21f94b98a2a15c2a5bc0e101be0092a5ac6c708961afaa59c049098152c638e8b08a95f012402684baa95b167c2d2868aa957164c34554a984361ca42f587aea94f034c0e154a58cd242ba1fec15f0e3a13f4a24831ba81215ca0f4c79107fa1e3a0f2c1e503d20c6aa51c5470ae152860f881ef06ad527e2a885010976106c90e451b8fde21243f68563019e0ecc3dc851b08795276290843aa9371b44a4cc5cd0e1d525e295852d06b94fe69fc909ca92b04f48fe52e58bda086a8dbc043008e12ea0e9d48703a50ff63ae92e5236d074e967948703aa074c0b583fca8ab0114a2a54938122039a411c8230ffd4fee0af819b27f606faa48c53b0855523e0d481d2a91b137427683f8a9170ef406d8454a913168c3895487834a05a40e854858dca220aa41d3e507354c0e0d29302a8f3156ca3c40078152001aa40c60300ea51fe3e18876a27b003489e536389f24d8aa3ec65b0f2151ee06680faa8f319943c8531782d64c5aa38c55328e151de3378c16a4a71b7492953918aa64e42a3ac509092a160aa39c65b0f1951c62478580a4a7494c255546f81a6503ea0781bc9f7f1c447814daf9b5e091c7df546d8ff21f32a35c6df0dba2f62a34c65b050d519ea3394691f6e09446c75469848a091c6d154679e5235e41258f12a8cb0914124900ca8c70124a30c5d5041d517e28b8572a3c31e748f0857087d70fac1ec84f0a8bb178c2f084f0a8b7151425754178b8e505aa2cc2451f81511ea239229a8b248a481d545985860b1c7ac54479ee2511c83454578e3e50c6a188570a8ab174413d820ea8a7335c3b88cdca4931d4c9248798a8a31b4c848544f80160902a26c4810b01512e13487e2a893146428b90a4a88f0afc8235445847a16b2a21c4f90dba152c9c4544187923bcaa1fc3b508fa0feaa1ec4710ae950ee0af855d071150e63d487ab0e4e4b948fa936f8e0e1e32920d2410aaa123432c936f236950de32c90a8a86b057c8735433a32e06daa18c8b310bd50be3ae91b4a85b156c32c842aa8571b5c7c154298dba1ccaa13c50f0c2e0fca0cfc19f0f6d509684e9423a33222f4a10c71f2355507e4588776a83b42b45ce4007814e001aa0dc045018d506604d802490b7026c42d54178b8a1e32003c007107a0e6aa0ac75306e5504e2c78832a23718bc88d54118a1647eaa07d37b0881503604a8240a817425ca04d35b10bd501e23b8456a80b11743635403872e1502a00c07101f94ffe2a28570a7fb1a0422953fba3a2425a9fcc3590f394fde38f9234a7eb177c90a53f38bbe171c2d646398c72028412053f19042489c8cc9245917249129f7c045041d4fb638d8732a7d717349f4c6290b591f1e3e3883b07354f9e3b4835aa727033c9c9843ea7cb20f43ff53e38d0a1a0c2d653db8f4e19a49ed8440a7c3069c06f81cea7bf066c0df53dd878213c25abc50d16ad4f6e42687f1038136de6db82d31b054f662aa8914a7af03340e053d58b3a1c3a9e9c0cd1c014f4628691faa79f101421953cd8fe2)))) (q (q (ReplayFast.packedGroup 6 0x146c0e155d186d21b7c1978389105221649ba95d12c7b14649085375898e4dd23e5c3cd0f95111e22384f0a29b12ec8a69208ac77125c36343cd8bee13fc42c83cd099a2812b1cc19b240558ceb198aceac6f12642c156358e361d4c8e5563386ce569ab18ca9d2c5f0dbcad3562b89fa0ca4a1d551982ce5462a35cdb11a6e03c470048b38e3622cc2639368a3df58aca358be6a1a317e486891eeaba7574c1c3562d80da063281ed03d1cee0b147af562b856a51ac3718c2eac531c1c37b85acac4f101c92356258a1211ec2bd562386b24d0aae7c36302be5702a26c5f90e614da68688732a26743042a047f3865257323e5c829071d1efe28087f28f670e5489947378f961efa1e6c859107e1cdc9b483cc8af3573c44d41a38d021204a2685790af506863378e2080b301640d081a30f661f740a456218e3a0ca4399561f8b8a1862b0ec3292c37057c908523b96fa1c74108923aac331b743bb5617904e1494456561587060d72382c7052411198638286610f2551f63ae947cac2716642d5870eac230114af353d58b224f52b07d04905ae3d3272fce5f1e8a40c41628e68ac1b167c2d4872b1b7d582e2cb859f0c313e9e2cf83950b4a0e5c7d356098b32168430d538989f24e22b03c0912c0b016c0715603993a31b41628cb8ac0317f40388d508d571aac3d354d1a3525342affc5930b36186aafec2fd2bf7012410655f98da61caa033c2170432019c2f655f7913257d68ef9420aa330ee48964cd9aa323362af9c1eb03de09f2af8cff505823f9a173c13705ce0aca92fc4f924bd11162228540abdf174410650838ee2420aaf6c0cf087957ae2ea954384da550a26bc4d70a81083e2e8820ea753035c9d455e984760d72af3c5d50419579686e9434a48b1fb492255e3877a116aaf0c75d0f21577e2b383b52259577699f8c1c9f0f19dc7c355db8ea650c2aecc6dd0dbe2f6aa44c5932911575e0f5830aabab14940e055d3911220aaae8c3690712484441385252b9f22c41b486df0eed57360af95c6a4ef0e1c93b8774ab971c6cae4c66d2a9d571e066923d0385571645984c721a5570e1b2838eab834844adfc525239522ce38d838d24ba209429288b2ab7b3ccca328fbc9b7f0e5425084f09a3336fc2fe8d18ab7702e405f8024a5ef141c0a792f6ab730ab409dc16302754ec626d93b0ab6f059c03555b5a98e08242ea878a9a933524837822f1ebd2be626c8af8a49f016c01d808680f713e4927407991f223ec012400180f2000403d47318e62131439b55b3927624fc01255b18e4e0acaad7c4d90af9546e241857d09b2137422a853d039d4d1e0af934690971b944255519aa32546a85cc54521710c5e16a8316ab3315a4acc477d8ba61df2a6ec5df29b9535e2a994d6ab5b00fc10355ab8a164a82437c56910dd07ee0f181fa906300cc418531f89ea151498f556b8a0255aaa31c30928c54cae2aa932a91570de445555a9855e484aad3c32923115696335949d0f354ef60a393bcab471d4c8c755a1a2e60702acfc56f08d6219444486a6ab3b1ca4393921523ea1eaa896c49f2259214e22f83b308750dce429852506e54a3e0d4856b0ec64a3aacdc1d902ca06548b49250a77b151427a93bcab3312841ca85130e4613c2acbc6fd0f195656280855123fd56361cb85a5072a167c241958c9a9b0e4c1cb8553091e10aa50ccd4d143208a41178f0eab27122cabc5591872616a42cb8507097647fc0ab870eab1f1d4c2a384fd0e3650c2ac6c68908a5562ea648e6d057239127d3c68908b53d9e29f87909a9b35347d382211ecd562624b95789b2b523485d4d839b063652ac3c7992b0b13440df5583892250b20f9c1f31afe094c6c35581869e1502abfcfb504923ff2abec477285955ee22e942d87260e5ca16557987260e54042851107e955de2428397072a4ff2686cd0d1a5e3cc41108f7ea84f0e4c1ca9426aaeb124406355738a0a12eaab8c367234955be0b284f0a34b051c8d2556d8dfa144c19a92a08ef7465c45888510ef5442623e9108aad7154425d477d896e0eba318c5df0c6216b23bac7750a2e1df2ab4c50d2329559e2a4831aa813151ca048574aacb1fc445f9340aac7217c8ef8f3caac3002400580ec97432e8433b8bbeaabf0bc41ad555d8c5e09040098216aab72f0433b8ba2aab303340688b24aaaf07c40f7835ea8970254a2555558c7616b2aa9c117053555462cd8240aa9f0e34aa6d17d0f39552e2ae838ca9b70114a6d55498b26082aaa3c4f5063555162e59543808a082aaa0c11503c154fe651824718bd54f608780e8aa771b2c155553984aa335aa99d53303fd54de2e59535807e082a3e1c7c30ff954ce3fa8811055532be1f78086992b00c404580ad815a07fa629cc9518a608bc657553185e20d7aa97c5eb043154b615786d4aa57179410c552980c6085aa85d50b1999549e3128646aa4b00f4043552380ba086aa90c05d042d547e02e951d8bca086aa29d453198d327e64a8caf0446327aa8cc5670ad25462039c7fd0f8601caa8dc5670ad22e1433b8b68aa3319bc3368b6c815b51b405655178aca15ac0f0551587060d6aa89c05d260154262b3856b2a11544607780e8aa1f159c2b4868caa1b176c301550b8ad215ac1c15509820203a2a83c6530b5954161728192aa0715d42af85150986) (q (ReplayFast.packedGroup 6 0x575e0f895d6ad9f01fc85e56cd88f2115e2008456ad9719943c956c98fba20e2b63c54509555b163219064ad870a846595239865e48e2b60c40108ee10c2b5fd1bb0abd5af623b9133072a4c2aa03c401280d44ce24f8567080211dc33f9132a4e3159c93856bb875612ea854c567080211dc33f90a90cae192c91656b981a628e2b5bd0610ee241f2b5ac40f0a8121ce275806a906b20d44395393819e4e4a9a2c40108e65acc218866926894e4e9c984cf08815ace200847327815ac62008685245952e63f790dd1092217ca5c843cad5f159c33f922cabcb579442f56ad8f4e19a4a5d81c10a32148c2b89397087d44cea749132a6af11dc200867f0ace0ed49ab922d0cae0e8c854522d8b5a430491656ab8a3215c2a5dc7ef21ba212442f94baad53100423b93fc90df10044374e4188be3902538c55b14e146b60cd8549235a15c290dc4e302ce486ab53c3bb09e15a96a2e861aad1b012c1fa539989b64e62b18c0a5036142ce23f90b2ac3f1d74a5e959cab8b1b5c9f6559dab3a1ea2407c295101e21aaad3c2491d614f368e5968f07114e9e09b804902b149ce1b58b46a14346a4b0f90a10f15494e1bc8eec8efb012c3be5233ad260e2287fc2551d95434641691bb29a92da638e8a048fd311ac2af456391324e9c45144d3865249cc919819b0fd2434427f80590ac6494c9e6871d21fe17dc5c28b7902be42742aa850d0afa42943f884830a3a134c1d98b68a1ff43441e1872d24e643fa9e6d25321a249cc91987e900b255a45bc871d213a4f34502527380b248cc86884ff2b4e42741b1836b0fda132442c865b24e65882929d253246743441e1872d2466188468c8efca467016486887e9246613fc194963114f51fa6ae2819b066643442fe84ff0fd1571686883c30e5a5714310963f8bfa3bf2ae2c0592c7e434491983330bfa5a34ae28ad0ad1b0ccc2fe84ff0fd25a341c656a3a79620b2b2cc55b01861994b2c569b8092081ab1fc059066643442fe83c30e5a1d74b4d8efd06f246a4a0b861ea1a340cc868963ead43342474c82211d5106ae0a681aaa1a35a5c868569f81ae42d2868d65700b25a6419485110e5a434454e856914f60cdc63d80671b6543463b18b4906f22b048da84f915960ca48688a7aad2713f4b49569d82be070a874c51102aa43a2b4dc3371dc15a66b2b96971555495e92b9208ad2f066cb4ac32925315a4e412882d274f477c8dd93a6ad231c6c8c6568f904e465c428568d905a14649e54f199e321a92b45c3292b9548ce2aa9232ad13032485a568786f2476293ac36b071d1c263849274ad0b066c92e56838eba3e0ab40c66b2cff1a34780567d8cba0a64143567b8ace1004a74867f21821504b3cd48b224559de0af8b98903f057c40f916aaceb1b7c965567388c259c61d980d3263506f642687f1037959be2cd8666acdb59b4451525fa48e13c245bd315116e497ab36d1bb2ca159ae1d5842cacd3122c1d0842ca28f01948a3566780b60092a14c4f928514e9627f93a4accb124409756638716591695381b6ab73425c56353a7a8be4d0a0d5c1ab2b7148ee9d3842c80b30ca491f805891231b5c2f987308b1f163c4484059a47601640af95c72c8948eeb2b805902be0ca491d5549808a025413195490481494e94a886880b358bc02c4821892210ba02cd0e124a6208415a80591582494c8708507093e542c53d966180ce597e1088ea8acbb216436b9374a1e743cc323565b87fe214ab2cc40108f210c2b2bc4fd065258c2b2ac7972c7f06ec1c18eeeac6f1434b1b544396a60e2a929c821056a58fcb17805890af154c246857c80b31b742a584f9093a158c38e832902be5884929944311320e4401b90dd2496215c8b581c303ca0162b1fc50d220258bc88c855320662aa42be89e508ba11d4b1f8ab48b130aac2c481feaca70db41c5564f8dba5882901c19b06de480a98dc66f2635573605581b6a1d30e9c87491b7295e013a50dd173037d068e0d18681090214a4295845309d61e9a410c8212c9e286c5fa95cd07fa2f9aae6c8212b9a593e410964f16ae0ca498a88bd23765944b1a836f1539594627e9640a4bf152c92f564f94362084b178aa4ac970a04b24d107085d591681989ecac67137c2a055d98816150250dc82114360ca4aec8be709fa58c60af954aabb3208450d95cda232154c5e4858108ba123c23a8a272c7e2f52ad7c89707154a0e2a984752b5e4c2a50dc821143658c4870c4fd23e259027dfd1232505286e3b488210ad23efc9c891190dba286caec8bc317a30ca438e838d219e281250dc55322321b5c24f90e12b2a11742478475081615040cc8329143613fc5e887e89f7f1cb48808fbea3df11d42be4a1bab9a286a5e8c5f717a258fc5115199a20e0a02600d1230a812086ae88b57065e591460084ff104258ca600c32f180213f4410c71d02be58ac1618319104246ec8cc964898031b5c600916323dd5916ae88b57065e591427f964f06ce592c567564f89fe59369649620ac8b57445ab832f2c8a0d9c56784fd2c97588444c88a321ba46ecb24d16b2c8f14642b956458712209441490dd10b24dd40e180c901a6591427e855cac8b300485a8c1aac871c4429d852b27920ea42e6842aac83151c2b94fcb8a420ecc22f8fcaa6371a9498d8440ac7f033c27f871d02be) (ReplayFast.packedGroup 6 0x2d3c52057b988ea115abdac50b2f6a47ec51f57b5af6629143f08a43237e22ec424850b0aa605940ed857d2f6a4c42bdbc71f279901a6034821aaf6b4464064845d08ea28ac519866d26115ece3919380af630e148c2978caf5f1c8cb9d4765a35e1d949cd57ad864227941b3872323124e044fc57ab866a47b2bd4d75d10bd5e9e1b789e4ae030da4b95535d904a5c0444b91df098a4d72b73d0651eb209247e85241891a19642aa87910f1a490429d96e6af4b1554bd1c65b2f431d8c1bd8790af3f56148b8561b8642586a9b8c4d526e207848fd96c2a6e314dc27093708caf195c2d6579d8b8a1d1abcdc0bd018a00923e3c3910f8d54ce39187ac8b1b161c2c69532aaab128425185350a6e5552887c5bf221d5e662e483aeaf2f0f1c1cd45838a1a160a887c4a9073a443c37646e989520e7488786e88b1320143fc88130b115e561298576af270234bc8c627047143ae32e842ea0731adc8ad4f57a1d607fa7a0d31107053996009800b010d361e7158ec1035e35926bfcf411afe361c16c82bf1cc93d0681c8f411eae0b2479d4f4185820b6c7a050399c7638fc1618e449b0f35fc73082c71ce535fe16e82d7058a40e26bbcd7f1b0e095c1268d768b831a5ca9341fd8b820b7401a81fcaf1f0774a3a578d81a65a72bc5c5c90c3d5e260ef925aaf0f14443d9802500fe0fd2bc2c05b29255e0e0d281ceaa37120ca8d578182ce076406c81cead9302142888557074247f424590e907ea053c3d980bb26754f1e0c893c70319052e0a596c9073d5dfebbf82d1058a40dabbfce6f0572399abbec13102915dee1108f84aef338d41628ed6aeef5ddcbbc8e4705823d0abbcc2d7057e399abbbcf591cea0b1481d57759a8a0f2482e577385ea4242bb8c0150036039a991c19b264615d2bb7c0672b6d5db6a6c80faaed71da4938840109c210c422587acaed30e040d4937f215e13bc9a581d6abdf57bc1418206813306540c8805b007a0262bb3c03f041b172c106576584222d6a992c4a5093e05623c4c789264952f68138699204149a62ac94bd24d21e2aafdc3092bf5014e029802701e201d2bb1c5b10bba0f2c34d8602ae9f119cb9247e78fce06c2b02c00b01cd3d467a8974eaabf06a43b4920f26960d72a54c3032abd05aea548fcf02d6075a93cc50724f141260808091004a4c0cb025035a0923d0481c82cb20694126bb18f5705724122bb1c2b7057e3d32bb0d6f5196d5d7e27e855eaebb21148ef9718aeb7141c2ab914caeb3084414b56e18e4a1c842d6919b2dc15d5e340939caeab144c3a457538e2a55cc387575185fe579a71ece3d05923d327a8d7511b5609447a8575184a609546d1574f9e6635e412b8f50ab2f0df4acb5345a16a03249a2574d910a223442291bb0aea157c28a84c308755d2e2ac875d0f155d26741905505a23dc2ba2c49f2e895d1e97195df2e8b128c38a574383b65d060b29310ae33110421f84cd26bd546e06e951b03ba14a4296845509da073aaa7c6772a9d06f6233939310be5c640de573f8386070426784d10a4614942218adf0f3d5cf642f96aaae771da43d35739804e16c4b9bc3c907355cd6132820e9cdb4eeca104e699cd239b416c8e3c893312649835733866a49fe93f81a52b355cc68f4943cae5f13148d8572d8c5e44fab95c32107095ca68fb96828997477c86e84caae4f122430b86590d795aae0e181c1098e5aaa9c9c84521ba4e4aa5dc7ef297621242618440837b15d42af851503795c962a38574abdb119c982885f2bd93b6e37f85051db5546e0ee951aa8b713d4a2d56c789ea5b1a927c101249d532e24f94ca8ef7153c3bd55a38a8e568a7f7c2b51fdd146e231851a914f079c4535723915e458aa5cc4fb08da033ca5c5721880618eab8fc6fb22c534d63b88d34ae3b0bccb8dc6d10e295b960748e14ad6319b4b8156af8cd65612aeac5692d614d169a280faa15310043b1955721514d160529344a153196423b96e521521e4c2e996aea14b057c852544988e250f4a24855ea1cf4374aea90e6abdb033c233970f0abe146428a84c303824decaf641bd898e06f2aeac0cd2ba95c6628c8574837b033c0de843eadbf15d484b96deae2f1a04b1954b9876652e2a24c4c7098a5122b8ac4672609132e0e081c30a4a132ab89c46d29a95c46196838eae1f119c2ba930510bd5c3632e848908615c2e30783b707e55c26190943aae0f11942ba5705a4220e24292941fa83e209ab81c85f2b0b43748ef879b0f3a1494ac25701904a20b42ae91df2376517c26556ff8ea60da4b7ec3212301567e2fd959ea1cf477c86e84cb21cd5beea1a91d10ae95be6307874cadef173438a56f5894a128c159458f8b1e1b9ab79c79d099a5692996c7531e7a4cb445e84c723765902996cf3d117a034c99656f18ea61e6a9cbd39708795bbe1dd8454abc71004af156ed88ca034c33794bb0385429638f90a4add7190c3bc56e98a0a482a9ddd3bb11795b9e2e9842aadcb1db433d9632adc7006400f839501c61152b70c6110e8d4c1642290dd019e070c0e084cf260958ce2b3840108ee58cc985456389fa158ab6fc46514652f365e6846517b55b7620280a2a8071284a0156db84963f02b6cc681280d5afeb5f88bca89b0ccca2656d788e2157ab6ac5e90d155b4e7918f6d049e3622b68c4a30e25))) (q (ReplayFast.packedGroup 6 0x38a475c86ed222d1ed64188cf930963a1c12190ed1d6618f41e487b50092518c1038eb906060bf47588eaf0ee208c43c68b648f6b20c467c984b1d0e090c8768eb3079200b4755863d1c521bac6b58d632e721ed400686ed29a6082475c8595095220e4449c2c905663ab241ccbc30aae52ca376c3050dd91ed68768eb3040e6104376ceb909521ed2375d0ed1d6616ec02295eb040e3ae415a84a9073a20e444987b51d621dc437686eb0e5e1b2c75782e51d591ed617582f71d5a1ed47574fcd805a3f32418c8311d55614601b84a92b5b1ed488b4831b0963a1c121803f0c7a56b4a9a85d50bae3ae4759984f1ad6358c175830305ee20c2c27c117309b3994063553b826254ea8aac09122a9612e1248ebab087090ca694d6bb08635ac6b1824d1add569e7438e93049a3a3a773cee704a6569a773ceb7048a3b9a418ce291d5a3abc25480330f6a20c2c24c4eb0e89611e2d18714b08b3ad41258ee4b087610c75b824b1dcd610e12b824f1d6161061829460b07f1a34c1ec66f1e0160ee0ef84d2a33b1d448ce583983360dbcc1bc5492b5d60d68679620b067076c88057198fe222fc3f78849019e19acb8c58318cd21e728d9c50f23654f969f281faa9670134a59582f83c20594993582da62e13c2c15c3b308c61102c14d291095d4c8633b9320af535ea49ff481d8e462072a6cd4d92801609e38f8852b04b1c6c4294233842208cac11c32926bf5a4c1c650d1a1a20e32924c4f90dba1c6c924504980b600ec82444d18336286c1c584d1104a209c8ef919710a21e62429d4e30cee217c42291df26be214ac10c549015651eac0fc559093e1beca75887b0f154d46391937e86a70d4c9a856e98e065ba2c0ec55308ea10b2c0dc463266d60662ac8540ab47066cad153bf8a1a15542bd86fb29d65fc4baa87470e4a172420c93beb02f056c9efd0dd27bd60560ef91bcb02706a40b281d903a1604628983350325603e0b281d92621603638c9754b017156c33297a0ae67144cb99580983be160abb6c70324f151eebb68574a1bf4f5c86f947ab00f131cb2058058b22177c38a8744b007058c8f658018a7a14b424583a5018210b2bffc401216a0ed4216810107e95cde28783faad4b112c34655fb8b965a927ecc5d52bf53f362da97369f4706a43b4838106b90f7627284d909da137ca2e83dd0c39381e7e68f970512381a707cfd905123e8a677ce191c1e0f2467757fd9aaa42141e49074aff71c6c3ce57f989d6136419a874cafef117c83f57c38cda5f0c1c657f58aae0e8421557f3a0ce3f441458f9aa7130cbc38d86e3271149362a586dd24995fc6880817b0f7d5fbe3378296afdb058c0a697aaa43f0de490f57eb86524602bf4c1f103de0d82bf3c165039d4c6e068931aafc75f8c58457e5813a039abf1d7e316821b9459657e38dbe1b8c59757e19aca03c467d57df879243c284fc167213d5f763728b86afb35f6474440ad84aa16f405657db849e3c4ab37c5912cdd5f6675582471ac95b5627890bf2da9486e0b1921a888b073422257d782a6013abeac19b0ea60dbc8e584d124215f4eb49838aafa31784a2e83d5075e14143105465823604140e74f299e5251947db516da2da4a72be7d04b1eb2087c7cd531982ca0654acd810b26315f363588764ac1f156c8495083a106421aaf4c0671f355346834872f20c539a63ae94d090f339a443c960e9e730b6479c42c3858640d2818d031057a0b4c79d50319e8a0b1c818536f804a448caf446558caa4dbaa07c3b308c6033ca0757cb86ce5f1e1909188af7f01f4042817727b94a762a6929ca72711a49c957b58ab619949d056eb8a261c8c0b2856b03b6496c293852b0a5a13c49cd862d039d5b7e0ed8582ad0b0d9ca9ec54922dd51be3578764a77316b430d90c10de60abc9dc5355839654f2944c18902ea13c2932c26b2b5947be2de825529e1471e33b80d126aa1e7a665c6df20a929162a991ee86eb153c1ba96ea9483156c48a4a3f864659da51ec3b328dd287e0ac81929413332c0338f9e93f31d4c8e349e593f25b7c52289e52f6a28fc504885f10d6477c5a991d30ea228ac50f8379236928ce289928894570c849324a09af6a28fc4fc96852dbe29144f28a33147a15cc43484c709f629045158617255e287c190836707122094925888b14115ed6b6f8a450e3e46ac45f8b53252e2822bd6d5f510bd5b7e4fc96df2f6a2902bd3c38125f15b7e5199685147a5a8e27e8329169a15caacbc3632f754f2e32d9596a6e31c6c8d54a33ad0a28f42a489e493f328cc4fc533989fa4ce2661d6a30715290e26293ca94675e9c52149f9948627e4522875323020c9c50449f993f228fc52197c72d0a28f42a3838102ca45fc4f2836f071620b48dd96412ca215bcb6f84f3148228ac39197ad25c6287c661837726e127e651989f92f662904b428a3d13ca21a44358b532f7e290a519d685037628cc52081e100b128ceb4281bb2f5e1a040748a332f93034c0f08de6af6b55b4bd68a1ead0b5a1452197b52f8f27e40af89e52f8b066c1b78a1aad0b1554be297b513f2057cb4289e4af8b0ca41908a41122a287abe1d58510495ed6bda8a3f10af14340ed8856af83076c8bf57bf94820dbcbddc32907115ed6bda8a410e3a0ca4bdd8a05215a28aabded3310b595eee4528b532f6a) (q (ReplayFast.packedGroup 6 0x50745ce896b12d24a1c5ca8367230e04f40aa814f0742155c6788861232e06c4052933b09122ee41909730a6774cecbc34cf195fa2ecc77d8a170a9250745ce850710d215d4a1e8bbd08ce33c45dc5287a83a4a1aa19c15723f9461e5d59187283b3bec50b8afd17665c4c9fad1d503912f0657e8bb31df62f029acc157097d47564358ecf96a64a5a5d1d58523a92bf6a0e85530a1a15ec99e8afd1d9e2ef422e848d08ea2ee42fb967117454cf60ed8b569df73bec5495115a88621aa77dd1151df640cc5d951159d9e2ecc2a4933d10d62d4c88a8a2b17294cf67678bb312d2425c2b98bab09f65b245ce51159d9e2ecc5498549222a217c84b8573175613ec943c157230f47f45ce511592d625a4b998afd25262a4a5e0ca93142e2f0488a8afd019a066c0e095a121ba0d9c42f918717292f062b68a9303c2285c289854917822e541b3832114565cc48f5882d17722eac8dd97130aea2e7423383a119e3185c6784bc182ca461c42f886b23be2d4c5e0838b07021c8c1b1955f264d461e84b8bab2267055cb744bc197821c7c3ce91ab0cd2556c5dc940703960724a949286a22b2a4c88a8a1702ca144c4b5896922fe4c445e080c9226606ac19a91ed032a054c0ab805b1756009484b80df10be2e8caad84672eb944ce5498b9506fe0d9c14d8ec0a22b25ac4b4973316a2603c5ca8bc101ba556c515871f2a993bee5de8efb03b2595c57e4efb90d2217c8ef84d315fa05945a8931117820374aad97fa9d9f478c76781df142d3abe2348eae9d9f2a4c7678afd0336142c8568b9d1daa2e8c1d98463019e47ec5dc8eaf17821c8c3b493da9dab142ca6b4ecf83b6478a75ed1df108a19ac23496f29d73066c1b392109d671d4cbf54eb182be5f12757c66b2e32033cb9f4ead8aa611d42c04ea5a2ea1e6a24cc1dd09313a7e24198089d3752bca30451b8e3a146cb4e4e2ba86645aa28dc15f0a3538a619097b09c4f13ac39093589b2b4874aca85c907c2123430e4197832e0d826b8c55b286d341e2a58d069ad71b44bb94d699d4a08b47424d67819e52e4b8a973c9ac71c94305874c860b0c14a694d618e4a1c8436393eb0d89356e33c863a8f5713bc3ae976903520e045a893271f461eac1b083790d025dc4ad84d0789ee12ba682c48b0861340e391953327ea1ea23b2c7230eca53ea67fc5692a5e019c29b939a99fb077c24c4cf1a2122e8a66fca1907f6137c1db90bf23352f0e2ab9132912b53ac37d85591e2a4cf20c1c18302e213c2449d18703811ed6a6994b3040d1cbe246921c8dcf0e148f393fe83d315643ae81e88bff1bfc2c5c6f123e90e762e286a90ccd0c0e19e833f2275052ec258e99029620e47794029805201da0a5c6e7049e612c121858b073a052c74c82f722f244346b6414bb0963a642ff839d0b161b9c127814b1ada58b4181910c829717fc016858b0b761b9c12782430b9644543748d5b22f20ad418282eb1ae2052c6b346e9848655120a5c4a90262052a2ffc39d0b161b9c127984b04861ba42ff872f19be5514682472f848654dc01f8ec91dba61049328efb06060bac71898511da91ba64498e891ac2554c67a439d8b160e64373824f3096090c1ce83c307920f1439786e90f6a224e17b910d040e00fc66f47b59d1235843da829a8e5f1cbc7448d6119ea1ed4021984c8e5f0124a3183030e5e359467d8ec70232031c20f801b02b206048ff472f8606518c024926519be340c3da80c7083e006c0ac86ed8a0e47fa374c39d07920f0c2c586e7049e612c3748e2519e238bc6ad8e2b007e499408b808705d6017471683131c4d1ba6c258e99073a0f242c583990dce093c37498430dda12a4397910d1ac91cbe37685f324ca33fc39782d511261d1c5ee48938aae1302376cecf24ca341a374c39d07920f0c2c586e7049e090c18286e91d9e341c3768d708dd30e741e483c30dce093c12186e919fe3afc6b486ed807e613a374c4a90b160bac01b839d078a0f241e186e7049e1ba437695ad1acd1bb639784a9008a1ed4c288cfd010e4f1c02e816723da141c3768e9e8f6b045c08f8d028dd312a401b95ad1d790e762c586e7049e612c12186e91d123594022910d30820ad418182f71d9e38ac1ce8ebe8dd3162c2ff83990c7a090c374910d06060bdc14d86eb822e06321cec72f07391ba6217829b09220a722ffd84b1d31162e37586e6873b00dc2dd839d221e1ba441d86430b1621dc2ff46ed844e2dca375c24d1dd91b9ec25863d04863a1c3da83c317863acc3738eaf0dda35ac0228eab0dd6081c17e8e288ddb1b9c7578bc31d661ed4c258e8704860bdcc218eb905ee081c1048009001a012401f85910b2a172c7148cf91d6a12a444986ed0452086c74d46eda2c62d62373cbc31d6616ec3da83c330963a1c121831f0dce1bb41038209007e172c6ca46e78c7a612c74387b507862f0c75985bb1ac63ae41218d6b1d620114aa282cf0ee2082c1038eb51d56164439786eb1c520bc475686cb0dce225441d83131d360e6c016952319f11baeaa28eb5006e1baa6b1c24330861754376820b008a35aa1cec03707391bb63768303006e38a25e1d84b1d0e20e612190ec9063155c93c46ed86060c147148eb90dda0e723dac83119f2612c743863d048643b4759802d0f6a3ad42e591792a8a082c6b58049060a) (ReplayFast.packedGroup 6 0x1ab4410811b122e034c6f34917803e169412089170296379249bc59f0b4a1da49cd868b0922265442988cd1332261c49b4999933240824c3d839224223ca49bd1211241214e46697b30ada50b449b890f0e3e214c4b3d59311e524de1cb84a1251e24dcac989672992256c4c5832721a1259e1b793f70ea6460427d8327129924de2b6942d133e564c4eb9827130d235e46b91ad126e076446b88cd0726259c87589bb295a60f24c2c393072e123c2a9842c92cf46b449b88d7119a26144b394711351259e00f85a50482259c00c859f04360e5c250928f0b2e052c6f28cef0ccd379675b8ea7051237940828eca99df1244677498591ae0e5c4668393130a12442168553135233beac48ef6930b235c8d68937003e169412089670032167c10d839709424a3c4e788cd0726165c4dd8667295a19bc321842f1f5a3f7c814848b02260a2409289852c1633ba8d6c8d7206626a44669593130a117c27d91ad120d581633b8e0a91af2334b02962d126e26a4483854911ae119c067815f264558b646b9605126e23340678019003e03942d2859f120e066c9eb87ef109212344dd868b08d219bc709982b090e2612b02c01f003258144d480e72e8558160b281a9003e0064b0289d3070255eab02c1650ad60e5c25087972c1a13cc9fb928f139d5626233845f11ae56244c255f78186199aad9c9a10dba275a92ac1d902ca4952ad6cf6d1b9e091c7f04ca38492328a875c491018643aaac8c5572b21569e244865d2fe912361c98011072e007c2a991fb215a1234280923b0856197406355a181a203f2abdc0e703ad532622f8465131626544e34ee788be11944798995120538f677394c9057a0b1c71e5579a95a4e726bbc45f2f5107ce0f98d769e7340d4abc8f39206155e681a82cf20613b4e1688ed2a8830e4c0088023003e006449494eb2b6550b68d888ff0a9e15344c6498187262604a758986a363151c8d853598dca4702921d411138d46c62a4854512e13d36abc88f2933f0594acc4999919a117c22e957b284e261a4cbc393133e53ac4df44938926509a4cac497284d264ea208efc93230e4c4d094eb13ad26361c989b129d626724b8c3930022008c00f801900f253ac485494f8aaa24963b1940291ef1234a1648cd9e9a264447b894f124a4d644cb85552486264c46689952f9624544b848cd9e9a26448d888f7131a266438d894f124a066c0ef88cd23560d649eb535991ee253c492898d228226628d8c8f7129e24944c689991e9a2644286909d0fe222fc8df92b5132d253e7a6899103b614340b28565131a58348de8997133236fc38c931311ee0dbc45f8b532566253a4c6cf4d13225f047a6899111ee0e4c492819b23622634ab5815712e20d9cb0d51b19e9a264447b892502be55c44b891b1132a55b4be28996a4873d349e88990a36323dc492957112e242743f6885909f21c74194962f132e490c90f4f4da6b2265428988f70a920e5c25095a1124a15ac0b295991b7e266438c8f4d131a13d49fb928f132d3d361c994eb132e0dbc8d896ff0dae3d344b855a1a6b2265447b839303365f2c4b891f3131a556e3818f4ca6b323dc434886310b213f41c9955b132e59d44b8871d06525884a149358aab723dc434885f21ba1d8c2ad94032ab5562e28384baa80715ac0d49402aab7427449255538aa256429acc98d0dae3d3628393589dcf5324ac582bb058a3d326dccee72b4d364e22f8bd69afb35f46c982491b713d9e2968f66aa9b09547935533868e1502a5cc26b060952ce2ac91fea93b142c3a254638baa5c72a30c2592a6950deba88744a83b05640049604a713016c73280e6a4c7055c9314895912a0e4ca755353ac82131498948958a0a225266fc65d0d8522d6afb92d08987156c9384323952a0c8c5d98a8d284219b445d8849301e032406e8a8908ca110421f84c30a421454a2b4323976625a45468a8f116a0c8c0b288e911d6337c545933b9eaa141c8b481a921325e049364cdf916a2a141918a91152a156c37185450e3613f419793890e6604f444c92b723be2a1c3ce934310a619a43a88a89035258ca45ac1650cb223a4475855b116a0de43c848b5892219642ad853b0a7e1d7c538842b28ca1b1c36185c90c610c8e0b284910cb223a4475855b06461bf47c1853b0a7e1d7c53888b528ca4ed2191ca8503922a5447488eb0ad60c8c289821114123d043b181a901ba54a47c2878b2b6a2a247c98fa5021619dc22f874119be2a1a943c1cf0a7a48328ebc1dd16ad4286414838c976725a43f08bb2977f1c7c38e8bbe9c1b1d8cc0f4bb399e225a45d98e0d099214342aa857b08ba428454891d729ae2a228ebceaf260a2a54412956d071a461e1908a84a14311745e88b4f150e209423d93051511383628685550af6117407790a10902461c0679305104a0e2c1b180e91c02383435c95e10705461e2648a88a1432a3cbe59697172224545db4bb392d22ecc2648efb83be277275ec6fb0f1d33c64b484c914b92f0675e91d6977b0a846d84bb9a3be46aa5d9c9691757143495a4b9d8eba42825cac3b308c219aca4e93529527087c7fd45bf8e360cbc549458f8b7e163a57ec68d1de92a4e1b393cc942f0a84802496b8a7a10aa4b4c96b12d22bf45d98b4d212d25ae1948bc1177925a657e8bb31df6285c5d58a930a92))))) (q (q (q (ReplayFast.packedGroup 6 0x3dc03a5403878a36fa7dacda11e4e091c7da53e783524f9a9dec0cd2d71443e9f1939c806f00dc88740ad806202b29bbc3812abd3f0e2ad8fc29b7f00e46df4d5b8ece356a6b3c4631acd4d667fd9728a64716ecbcb5313849e229a1cfc5c3073d446e132911aa5831c8ca4e5299859254ea1cec6290739490e0809606a43f0b5cbca4f7f872e3dfa02cc76f00b13e9e7d380eca3c7563407651ad807e5d428d3c26d2a89467613d94da9db7155c76d50a9aaee03b27fdd57d01d93f7e34195d4800f0e440034fc3aafa42a27d6c5572d79229e31388a69f03030cb3e4f7fadc603b23f4c4fb0fd13cc62ab9668873f00e41cf4adf8f3e2b7cc154f078e4a1794a7d4ee7a9b221b2769d299071a1464753c82d1c1746eca1e4de586d657320e9c1651eaa074a6edc03b2789375e01d80950232031a6dfc5c3290607ea6c5c04905fa081a6a6c46f0c8d34a62de908e99fb33c4a3691ee99e300c407980b099df0b141648f709527155cb5d468f95261a3c7bc8a93952634a41148ffa9527089c1128d2e93772a4c4dd8f27044e3cc2549cf071ef208b47bf49bb84462a4a4d0c593308d26667e18e46932316f4a7c498d8a22020c0c7498b9b1636b41478d58930f3e04814828f1bf926161628ed292ff084453949759e023bdc34b8efe92df2ca459b86dd1669254e1b5838a9193077cb1b437182b200940b388a8836715340548145036503b607683712d2e2322466c5a50b2e254a464c0ed06e223244b788ff119a1c7419489750fda5e324bac90b0e5a2164a14955311f525be46480ed21c2242a47bc50d26d52326076837111ee25bc19488c903324a624b7d69711fd259ec058bb291ef0dc4b2b80ec897302ac07d449389ba12e21b8c3710ad603b4396816511ee124c286960c8927124c1b88397094225bc24988ff01da23dc4dc875306de5faa47bc8f706e1259618f92c089270dc447b849301da15ac39681650a0e583246bc5591249124e24988d7124a03b438d88cd12ca25d44854965a67203b2249c8d728061d44076892511ee275cad98493121d235e2a188f701da1cb446680110b4a16a4011801f0b3e165c00c88d70e1a25944bf890b12ce01e24bfc71b12eb21a442f91df2681259e36e86910cee42324b2c5a90e5a165c38689d72b66243c781899903b223824acd82f291d23de1c081a9003e00640b28b512af5235e1cb84a1251d0dc61b8892f01da48dc472449386de469a1b8c0ed06520dc449f88f70926250c07695cb1265124e1b8893f0aaa03b44668393003e0064ab49789118e0394249956b02f603447024493927e124c472892909f258844528b53071e0dacc058cf089270e4c36b9595243e24a4371891a86e303b4396876f2aa603b4194892901da23941b786dd09f25932076c96701da235c1b888cd0b4a167ca0884930d0e250c4729411126619ac1c980110046256449f944129d64f6448d8159130d25663a9836f1d49254e6a695f7130925361b791c0919315941cb84a10aaa4dda249c8d70b4a167c391868b2e750dce2a5898a81db233406988d706e216942cf837301da1c8cb9d94110d1503b600c859f003e259c07688cd0b4a1a441c19605121d0dce46680d3003e259c00c80ed02be0dc446b85a50b3e066c84e87ef21ba1fc44058825117e0dcc1b791bf2566124c34883831c1619bc921449391ae0dc446685a50b3e1c8cb9d86690d1633f424988c9281e25321b9c8d712ce0dcc4a987232e7619a4bac895892a7007c00c80ed119a16942cf8691070658144eb43738032167c00f896701da0dc446b88cd072600442d2802329d6155448a815906e61a441c196051bae26440a3897e86e70dc446b94112af10dc64b3837311ae24bc1b889b912a61dbc4c688ff2ae255b44ba4953936223fc497836f213a437441292b312a50dc61b9837112ce24bc8a088fe86e30dcc4b3892f11ae26344d888ff033629044ba909d0fd6465c94e8371301625924c5c36926b1259e1b988d7072e12844b3899f137223fc4a4896e92e3052c765496fa51e26c24b3c1db23c6235a489c55303ba432a465d70329a9214e45e91bb2e9d0dce46b83730032214c00f88cb01ca231c2b697c91199232e429839709424a3c46d8393133e238438f96ff246a232c27a955b13c90dce46b856d10a60dcc0f0801910a6007c1b980e5119a167c068821b1bb6259c108891292cf57b4466495b9242262a1b9c8cd0ad6144c0b28dbf0e32267c1cb84a1251e119c2b6942d0aea217c8ef83732682275a1b9c99f08ce15b4a16857510c222c42898967121e0dbc4b889a109ea0dcc4bf80d1066a267c233982112de0ddc4ad8327209526661b78467130344542ba49718726155c8ff919d2805259e233856d285a15d442f91df0ad6144c0b28dbf0e324c4a490c489284d245e06981c090a7245c2b688cd285a214c4908ee7121e1c7c4b88753286213ec4b349718ada50b4aa389709243214c48b89211302275c4c8855b122a602c4bf896f06e24ef24c0c19b2ace47cc27d959313012486429856d285a245c466932d2992057c069932290a7245c42988cd1242250a4c3c1471d01248638f856d285a564c49083b309f6117ca71923510be24fc42291df2b06569449949378aae55ca48bc76910a623341c985a5003e167c00c939b04361a2c07690eb126e) (q (ReplayFast.packedGroup 6 0x36f4a258f32a31f066c2a4918f0ea6509461a4c158a92066c8c795ed0ea6305438f831b27f213ec33496b317f96146c1e8bdab09f60f45d347af8e461eba955c0bb2555613684e8b2e86eb14941ba584b88360a1ac24c36323b12ee65dc8824b08f5eb4b6b583d88e239b2c13d7691f45607e05581b09f0f119c7c35819969a5b5abf5c66d2f3d5f9630b97db810a4bc2be4c37914655796af29724a6430ecc0699320af7f19b43378c28af2f14340ed8165031d113603284df0a821134bf252838aa64a0cbf28540a7cb4f941cf495d83d607c4187979712b957bea2a812d007e57babd4c04504195e5e0f881eb1afd3f1e6868f1303913d266a28f59045e418a78bc0dd301d1166a2c89ba843b54bc10e84589afb3c5c7e38d7d048e3d22bcac21106291cae3d286cd0e5540de0c597be857b0af481b8f4305a6411a726ce4d1f655dfea2c81c8aee73c0c16e8e34857b0af47a782c720a9393679382bb1c9904a6a94952102515d2677f8d731d764c4c779548180aa1774a4045f189b2136c2f8573d8ec60d7ab6dd0112db636c2729c3971ca55ce6294852d01455ca6296835ea8b33cdca2c951f2006087c7c255bd9e6e516669b822b20053cce80894591e6d3ca61ca839708a603b2789cf292b7a3ccc1268f12ab7b3ca412995bca23b0ab488e571d8c6a1a42b8cc4d9309157c653594a715753fa6a27820a9cab1b0c2ef86c69ca70e54b8180ec9ca339547288e529cab57c4728ce51059a0aec7f44e519caa0adc728566d8a7619fc3b04e4d9c9a59b471c5715893e6062b81c48508a95bce007802102b15b862898d6323365b84baa56e3802a00240ac557f92e2025487f4f27aafe3c9ab65c5071d3543fe74490ff1ac953e6200867e9d3715648e78e9b2965451616a8dba9b575b2c79b4d8f8c521aa48a24d799b5635e412a97da9af335e41248d8e9f733ee47954fe7aefe53e47234e639cc65b8c72982c51fcd5b8e16882b91ca1398e7938e631c715b3e00d800d018d5b2e7e082471b615af681582551b61404e0558db09f73404c1248fb8a99b002ca66566d846e59b2b5dc2dd1ca55ae6ba4967dacfa0b4c16a8e46acfb39bc16e8f4eace317549f7566daafe0b4472dce4d0492396a9a6c59126993b7617f94d29ad33b746b48ea09dbb59b476e821f1d2159b611182271d19447e69c8223045233d267bccf5044633da76fc23705293a5e2ce911e8c0b181474b82d9059e3a3274bcedf05963a5ab34c7632ccf156cb65564d82ce5b3ab22c769235147fe2ab850523fd47b6c08811523d9441606893208b7316e488253cf8aae4f3aacec7692b394bc628892f0a83b5dc4a0e54af8a7a14b4060847901ba10b4020812aa59347dc9764fbd832606340b281e09b573ccc7de82471b554af6a578206a0030e2c412882d23be46ec9a94fd3ac8a0e127aed2bd1bc93c6e19492c90e690af615c82bd1ee1370e1208639035a150267ec25519f9365e09a837902b136066e18d971e36093c6c04d9784aa09246cb4dc39b863d741238fd29e2f35f412782551e2d3fc62648a849e4b40047928ff105723cd2792c2d3057a3c92800d0011e4e0b1c7f347058ab21c12976c50f0e464bb2987c54f261d58de0ed81652f554b1e2898335258d4f9e1c093e6ac5b0bccaf355278d2a549ab05c5bb00660e6ab03c09b01cd3b1e7638cfb01ea3772b02c26f21d957de2db822f211d5756278810f191d1b5637786d4a927156c2184eb7820a524a749c505075d35be0a58d6f1d6e091c74955cd8aae49c2ad9c50509e156962ab92ee8c37172c30d55938a1e0fd2385c70b241150c6a188620a78b4f140049492a7bf1f7c26393deab1b19740618430a9f33d3c15d8f429e133f64a7c4d1d9e123472747cea31d1e3b92ac4c5052b11116e1ca80ed215221e4340845aab1355cc37f8744ab0713f436f966d259556060688abcaae717242e391fea66b0e4cacc816d2ae53cc679897f522c6030c99a557d8b9210aaabdc00d010d55e62a4886caaef1524753cea70715557e1478f9aaab71c8c28595ab0b8e1d32784cf091f2d551e928818eaa8b296c0ed8a7aa29b141c8a6553b80c64b92a0fd41f071d4b0e2a787510a56465c45881b525861ddaa7cd1070baa5d4aa79c04904193a3e2f9822904461d1468091ad1d1d536e9a28ab09e1308bc784536d88ea10049b692eea9b30da45424a438712472c521882c9eaf16f47ab86468aef16f4a798576a9ab072c08881e0a7e714d42938432a7d7128c25093f28b1b128c25093ea8b1316342c48238a993138c26a8192a95b14d4219549da1fa02c250fc49f094a138c26a8a1ea91f16dc11185dd0c05520e092811905014fa62ef93e8a86317241fa53e9894612842e293e8a84f1ab49aac6290d1548ee0219324a0631e1481851618a6a127c293923aa01b00ec25084a50122599a26bc4d509ad3ede8068fb71b1e09346d14fb784ae093c7db500d9b563ef4125900ca2970d9c26850358cda3a92818c5cd2e8939ce2c885930d1121e600c801f01c511362b384df089a15023e1c38d22fa1e6a18bc8790f860c5c71f82d31ce50b0e161903120693ce647b81e085870b0c79c4e458d1245848a547c390f20c5c16582cf1c8907de0e5810f03c21434a6b935480ef00ac0fb87c300ed161e2c3823886a30d44ac0540f804e) (ReplayFast.packedGroup 6 0x439606e80ec9dbf119c2ba4ed3840251a26c8c29b2021304e0559662974f14ac29d842c91f7124432e90eb29ce1b1a30ac61511f62b0c5d38ac509fa0ca4c0c8ac515862794b2b8a65301e2d4406e8ac9156a1a343368465205a044c83f4ba791f62b0c5d389e508e2304c53281651b222b1c2a397251cda217c4358ac9100e2d4c1c0872307164c9c3d68363019219a476f8fa29b2311c42ad97a715921c7ca108e6d117622f428b85150faa22248dd91c72e262ad49a28aa898273b4c1938a78974f23ec5618ba715922d44532815f14f208441939297104a15745fdd24b25212e9ea1088bf16a64a5c53c4b8da86a4744b6b4b75a7da0e2436b8363215523ee5ba8ac911f62e3453297b3158a13f438e832926d20e3436b882d2d0646ecb288ac6971b0334a1a87ef10162e343f98ac4971b5ebc334975914f123ee5ba8ac911f223ec4f28b5114ca595c562851326b2227c563935114f22ff467f8a9b06d2463a5bacb8d16ea29940d48ba715365a1c5d6cac70a8e2f6c53c4ba78e3e0c84b7f954f071a2b1c55a88250ab61d8cb1991df30612dd638f815f269e2dd43a98a9b2d0e2b1a5c6c9e50e3e2e34532980f0192037453c8ab504224d0433b927c971b4d6c42f8b7515365a1c56396410ea64cb427d9347156a2aa40648401076a5c0a5bac15f0e3e0c84b7f95c130922b1a3fbc0d30e2d18565c686148caf192c32b46158c2a2dd43fb8ba7175a48dc5968c3918662d441b7957713c92eb63fb8ba706f248dc2ad85490ada2cb461981a922fe2d441c08fa3305e279411b80c908e250f4c10947b10be2ea405288070cca0a54bb5866f18252e9e5d6980b0ab61d8c1bc878f0dae2e9c27e886917bf462cb104ba7987630cc5f08ba896eb18543fb8b75175a48dc5968c3916a20dbc4f28ba707152eb691b8c3b233230e25bac55b0cb24e8436b8379285e2dd40d48fc3175a27942a492371876304c5eec71f2682119c9dd4bad8ec60de40d4955702ca156c32c93a11ff606ac24881d92f0245a4c07802524a2054c060818d14e204bc1748403053244fcb9e4b7596622cb42b184fd2c412dc61bb829a8fef2dd45d68b7117ba1fdc96e4bad96ea2dc45d68bdd96a227942a4923717ba43946194bad835215ac3b1854930161fdc4f282a1175a32cc055928f1b62101431c941b22762f367e08f37049240aa3fbc54903b2603c06e868d179a3c043fb8c3b0cda30ca5bbc37b2cd12dd65ba8b7116ee2d444f2923717ba30e45158ba7905a46ecb89974f17f621bc6094b77a46e2f7461d96ff18712dd65ba980b16b22dc25bac7630ab6152491b8b7117ba30ec0d4836706421c7c5d3954f0cd258cc6094b7196061fdc5964b598f564e0230acb5917be36445bb861513ca15245ba836f0a922f6cabb8b7096eb2f6c5ba46158a922d44493892916562cbc1b7838b105a46ec2b7857516221194042861516394b764f2854925ba0dbc8009577186d4b7661e983d18694a16c088d6b0e9536465208b58975b613c5d64be192a645f4a104bdf97be5ecc4938929113d2f7eb438b778a922f6c5bb919916e92f6e108832725ba4a5a5accbdb17c215242b68bdf0ed21c8c6c881a922fe2d441c0816b241e60bc4f282a30cd20324942943d10be201cb2f975916b1597e2a490e4a50b4a145b84d918a922c0c9788ae497c32f6c289856d1b222f7cbd981e115ca33fcb2f4bdf8a922f7c5f08b7725e30c84515821125bb2094416924b23764a442b94bdf97be15241b3832107122094416924b23be46ec2b99353098e222c5ba4d9197b6144c6c897b30e462c0c572937f19fe2ff41b3918f84220dfc7cd4d9197b636440ec980f302654a45fe837f231e30f45bb836f25b9463e8c78bdf97be46661b79000a31f0d9c1908ea30712209441691df23764d4c1088b7497fb19745fe4d9196622c0cb7f8b2e97fb49cc14c90eb01860cec8cc4bdb8a922f6c4f28bfd1b225e9c5818b2b21cb0c841b397309b232f6cc0589e50a9261441b3854909920c84ae19731104e30dc8cb91810a4a37925fecbfd17b6602c3b186590ab60a6c26495b5182a32cc79b902b251e092431c8fc097b7602c2a48bdb1b225e9c5818af5064249d4412882d249646ec2b9929104222b926c8c29d1da2076460ac383202d2f6ec05854909922f6c5fed7a7124e4d625edc55b0ec656d42898bdb1ac608645fe8b0316b207641938d9097fb0c847708f4f03b207d45724bdba3b20d8c24887631f06196418f8741276a1af43348ba7166206a40b281d922d251948728d6e974f0e3c412882d23be46ec2b984c50f391e7e3cf84cf0a42110a5c6cb8d0336152444b909d21ba217c434929716e52e365c68ba72ada60e40cd8549112e4a5c5ba4615a5e25acc2ef86150d064ee25d3c19b0a922f6c5c68bfd174e30548c798391879305637e9668974f59641b58ba7284a2eb25fec19b0a92476444b838b0a920dac1b78969187a197460a831b0e3e279427d93f909220a645fe86690c2e1b02c1bc36706de2f7a5c6cb8d2f9660e45ef5659833660da939d0eb220e3e025c6c19b0a922e345edc3632b5d2e360cd91d930aa4be4c2b985913ca5964be58be1171a49cc5ed58598a925f2cc28d85117c1615e2a497cb179b2f845ed8bcd1cd961568ec87630ab606ec1c195e130160a7426495b530a7))) (q (ReplayFast.packedGroup 6 0xd9cb958825108a535c8568b2116e62c52319c89d0c661c8c289956d29ae1da40cd963906de30849ac90ad180d18ce3918513066a1d34ad5955b113a129c23d893312621bcc36b87230a9a1da4b9d91a90cd24f8c8fc8b210c5218cc0688553215a468c58a845d108d2276253847b113a40ccc2e489d894e11ec24189fd2ada29441b7909d21ba20949598a0c85530aa40f6488f83362272328d4e511890aa615487230a2628f43a685f30e463852154c2a901de1c8c49f87690f4e19a4253847b0a264a748a895ab0e9a17ccb2292dd0ede4cac2aa86ef08ba1a944478b5312a60e2c5d983672f42246448d8650a5bb1c8c3b492dd0f4d454618f952f05463b447c29151028e084457052dd8e46129cad5874d0e2a5914bc7529d8e461da43d385130b224a4e2c99384913b4a749ef889c85534a4c18f923f05514a4e96e82a90e4624fc3b487a70cd2144c25395ab0e9a17ccb228eb128ea231c995845d0d4a4a4c4425475b02a3a7cc178714a5bb0aa4aad8a3d863e48fa463d571144d23162aa86f90f150aa6391893f0ed21e9c253847b147a4b7415488c71402231474f91438b3a60ba463d815237a27cc151817b2cc52316289872314021c54c0281df258251d430e42a988f64d4439187690f4e28f42899143302a231c4f988c506ce0c8415452dd88f61c8c3b487a7147a144c3b792dd0b3a5e3e2d19385a9ae1a2a96ec5130e461c54c0292c1215a18728a1c7230ed21e9c23d85132b561d3438a85f32c8a168c3458e9f2ff128f62c885930d1654bc74f82a313e208447c2493f8a26129c23d956d066a556cad586f30e461d342f984830ed246a451e893f1c2b5cec334909d0fde222428996ea908f13dcc158847109a18243ec84ab01f60e649c2493f8e465cec9a8978f127624fc2d693e322862c94068846925ba38542438b18af1f19a4bc74a3d8e46120c28983350e9a17ccad586f32ab655b4391973b2ff2066c0af8eb10cd2236c46c93e3147242b48d18a2f08ba28f2bfcc7232e7619a4500978f86de0e2c41588892dd71a9422e91a289071c8c28983350e9a556cad581df30125e24241852b0a5a1e9c8d4922b031a60c417a90c506bd11ee28987230ad20594b7581db2dbe1d3cbc7847b0a4e14b427883eb039e0f6cbfc941d2f2d61764fe957114455f1690a939a997f0c8465f41ed83da5ecc986c1e125ab0a8c76841af827a06bc96a9810a2db066c8b693d6a4ef209cb9551a183c23b42574c38b052a202c4154983864e0c845ad41ed83da260c5748b5109ea15347c7c57310be21ac86e8b53213a28ac5834cbf864e2d72574d56d16a213d42a6857310be21ac86e8b53213a2cf41b792b315d1260e0f68b511666260cab88be293072d44599956d18820dbc84e90dd104a4acc5bc41ed83da13d42a6857310ca22244358b530a261c8c5a887692e7619a44c18cbf071a0e2c18f83630e9a17cc34f863d2501260e39192c7130532fe27a854d0ae621ac5a9885f21ba4274b81838a93072d4427a854d0ae621ac5a9885f21ba0e2c1b7909d0b434a5c57641ed83da16824a8c539039d16865a885a112a20dac1b3980b171d25463b49191273654bc57382111f363e141bd829c85534e6c39185690e921d348258cbf0dde1be48d48787067a46820f6c5130e460cd43a487010e9a07b43b491a924561c8cb9d92c705520dbc59b923f05bf0c9c5be42a98cd24b1c1549191166d0aa61c5882b1112209c4588513066a1d2436b874d261e4c3409e819302b65f14c2e8af6842b1b94190838724ee209441386410c7e492c40c860905be0b842578d0709620aa401c9291042a1f1a2d0d68323222d44b418b0530b22cda0f6c3350a26267c93f92550b3216840f689511306187419382110bf63e3ac2ec3772a562b9c19382111f11616e193923ea61b190c3ba930d0d3d61660a3832130af1b941c7930f104d61560a38918aba72b9c5768ae1290b051ca4246a1a65611749ce86690aaa1d7428587232b561a8418f95d2b0a30ddc150584fa53a60e6953972ab0630c1c17c95aab05f168c345582181ba5b32c0cc3cb2901600627a8cc2aed7142c7a3570386ce0dbc585568386ce0dbc5f35663828e39726add3e101c2009261bd247047a356a619c37928712cb659696630a1a30dc6198b2b30761fcc4f25663965a30ac91b8c32965b598cb41850d165a30de0ed97c1186d2ea63378b7381a260aa596cb2d175230ec5b997c2adf7508c9eb4b73864e2dca5d4d6fb13ca58e41b5836f1752602c61c56fb8a1a077c8ca8eb118715a0e3519663acc61434b4b96832df6076c61bca4503b630dab7dd68b16615a0eb3196972f820ca45a788251052492c42c965f15c92c462a980d10cde209441588450faa2224c15843f090e2c42b31d2372cc559b60648958acc70ca41c688251052492c42c8b6f2cbf084494892d0a8f7036403552cdb0160a825a5c38112b1124e0ee849316951a8e30a8c2c86eb153c1ba8de4887f19bc23480d10d4610fc07d863d259951de8ef89f88c7760048914407880e18ea986c6d7261951a61db8690986f1a347808c11986e19dc3368c10986f51dc61b53bb8e3e207a9d0c7470e421c529acc0cf0766118c9ed534f88ee35c478a966ca65b177c3a6531b8bee4b761d9931aa3a313f4c0c518f88e25bea8c5d1e72ca1) (q (ReplayFast.packedGroup 6 0x4dac0ed81df1d8a602c37b4ec58eba15541bc87911d8a30dc35c90109d8b0de434992cd20213b0601c8f5698670ba40f68c3306de5f04755cb411d1f427486e88251c574a5c5c343d38bf60f4a619cc331c560ddc174850d03da15a48c88aeb04223314af44e41864e4622715d7c105d13856331950698670ba428691fb05d207b4be086f7186630de8c88b3a98671bdc819919115f62d044ff888f87160dd441346f786d60dbc5d946558dee0df43ae845b28fa196c32a8529111e47d461b973a85d307b4174854d186613d42b9885f10d643745a9909d1b0f4a5c5754c3383da0ba461946f78dee56a26b3d189064e2dea619cb3530b62dea50bd1911669248e84e8afa8553248c15492e085d30ba427a854d0ae6217c4038a1702ca0e0499388c7019208dc574d4a505290ba60f68a1715d231144d389a906fa1d741c09439187e231c11e823702ca4c9c0648b5114924f9c2ad97b50e0e0bd41749629248e483c3348685052a3064b03880d100e59343de87d7110a126c21f4a1795d207b42a68a1709ea05941c0932719860d8c1b58fa326ee25a431c84e1251d285e4d389a9188a2ec41b58b510702248c1bc8a1695d30e04574837706de415a574c54d03da0dbc5a88ae9070230cc0b293271ace02ac1c0889d0d024f146e24d67b0022ec2619d80114912ba60b28381264e227433480c916a20dbc5748237202e231c1504a3d81a60ecc23093da8fef11843fb497386ee415a1bad19711620dd248ed381123a22724aec47525dd248e3b48c32923b1ca4862491b86f618e2355c6ab241d231e1bb8fa2913b0e0485747dfa7021aae1c084ef264d0d3e1c081a906c107b60f69411069d18ce74e8ec9045233ea1a7c1ed069e129c3ef96f30b56166444e87692736144c391854d270218cc36b87410e2a1aac356888f06f60c7c2a684c905360dac1c28827232e231c0528fd30362066cc2a48c786d60c7c1c288270c12231c1cc8820918f1534b6384b1028e25ca447cf672aad1aae32c81ef0d8e1aac1bd891a8d5707bc0f5800f003a1324aba8d788c671da49cd87230e8a1aa4579876927361c8c3a286b10d524bb42d581ef03d6166433e863303361aac462828106c6029471546ab83de07ac1bf8f1312b90d3e0f6889d063e1f7c3b4939b0d0203b433485130e4624743a291f7069e1aac8c4836b06ce0dbcb418bd512d206f414c88c68d5707b43ef889d063e144c391891d0e8a1b5c3b4939b0d0203b48fb834f111e4e04a97867d0ad228f42c686ab1246579ca6991ad04f20994ab095ef03c23b1c747836f118d248e0768d0d030a05fc0bb909f09e20f044c691230cba0dfc89d8d86911f248c44791eb16b528f60f687df113a144c391891d27024ecc8d0492386ce0dbc5b0434f83da1f7c3b4939b0d0203b42898723113a24743a291f7270254bc33e85692e06574c1a786ad0d66248ca69826b053207847474923aba65c0c28987450dae0c7c51e81e105360e14413860912460e647478271085d35960689758947b5c0c14c837f147a2dcc63f903696e7447c7514a3d86fe5c0c0c28f4892471534b6384b1028e2c121a7c1ed0fbe1c8c9c0876927361a040768513113a24743a291f72e0654bc4918a3d2c22579c8d69561069e1aac13c812d03c23b021a7c1ed0fbe1da49cd868101da144c391889d123a1d148fb8a3d0baa46b4afe910726a254bc9c08923069e2ff4a4681e1031d28f60f687df0e464e043b4939b0d0203b4289889d123a1d148fb95d32a5e34340c28ec91d12088c74e4923aba65c0c1bf94d31a1a0614760434f83da1c8c9c087df0ed24e6c34080ed0a26227448e874523ee5c0c9a8952f0cfa1a4c2b48923069e0cec19e8a3d2c22579c88385d500125d141e092891d8a3b2c6b293131d5528f636387690ad20a0424881e1081e107c63a8540869f4e042b4891b069e0a1caf385d500125d141e092891d810d3e1a786c70ed215a424881e118fe24fe207841f0a81248eb81831f06fe534c49185ef1ea247ac57b49239f8e0614776491d8ed24e6c9a8868101da18443a086a90d62207419c834b0f1a23141048f1312d20dbc80848c584fe5ea4141489d8fbe1da49cd867d0cf21a049a887230ad2129cbaa94fb0dae184435486b1123a23140f581ef0b56227438a836306f6223c7f8894b064e3c9a462c1bb094e53ec35886a90c22479407696e1127e23141b3836f2d062ff44638bd51ace2f2248ec76927361c8ca7d86af23ca1a04076867d0cf24d442b49381123a5b84b81893e923b07c40f5892d2de6246448e8e41124524fea7d86af0d621aa430891e52eaa03b428996e127d623145fe81e11dda0cec49f964b018a53149e3493f802a058c9ee491b84fe584414148c586fe082444e977f0bde3d42423c1e1278d1f7e42381bb0e460cd48f294fb2eaa153425397af0d521ac422d889f001e07ac0f79799113a0ddcbbf897103c20d8c3ef489d84fe3c4cbbf47df83360cd487588212efe029478981b7060e1f7cc0b91ec908f144c391833529f647946b197550e021bcc319c7232f5e4e0434086790d621abc22d85ad125a248c890891c88f70c9c8f5445b872e116a154c68101d907b60f682a9113a18cc23d87230ed21e9c334909d2ae21fbc40580cd2eb22d7223dc7230c661da43d38669113a129c23d8513160e) (ReplayFast.packedGroup 6 0x11a40648c03216a30724eac0ab138b5ed45da49c1a2ea50824dfcb3f2ae22fba4d2d7b5175d268e52389a513465cca4dec76f301615344a347d383361f4a47bd3d90fc223dc1b38b0d247e25161938b6291ef1d8c9ec87e10aaa46f43b788f7028e26f41bd97a10f1e404473a826f0dde42444a249bd828e60e444748f7a3222c3246ec8db1fe227cc38f93f90cd611d450e48db945255c450148d597d255c459c47eb949a26d44dc959b167119d62ad92048b1f21448e943759c2a0856217843107464d92075c58f0fd607b410a80eb189e0dd47f88bec86eb0cd41ba8b8305460e0c7ff437583560cd452889bd137e313c285856503525d0c0b281db2c6e03249ca81530e3e016c6ad8c210d1a19dc64491192506301c3a88ade81d708542c787eb03da0dd433a80eb11aa236c0cd96fa91b72c2cb818eca91b3051c8a548d58cea5d0c0ed82a32a523a74469cff104222d82075c1ed0fd6163c10a867506ea1b6c075449d8aa64db2075c71f11a63abc91f93f9064e19a45b5849d08ea1004b59845316ca0ec427b80ea91a71c7c576929d252e2f04412882b164a477c3ea879d0cd25ee4b5980c91d8a2c623e9c6f718262eca36dc3350a165d0c0ed939500da032436d95f50fa51b6e07e845d0b0519d61ba850b094e19d45fa814706ce1b6c8b68b448db75d0c0ed8a450d1a5efca0e8e328ceb0dd433a8b4530b62e2a33ac1ab066a275c4ea850b2e8605940ed963701924e540a9806d1ab630a434697bf08d203f477a87d3090e2114c158c0c86eb29641ba8a270ce3051c736437594b20dd4a128a008b7311d498543758356236c46c8a592e8605940ed96370192054c33694211ab622ec51c88490aa644642c08a2f06e711749844215842a07b43f5858f12920dcc1ba8bef0dca051c4e0836f0a9a5cacc278321104e06748d29197103218243bd821303620b8468384b10b7a001a1bac37306ea480c59f43758356270c4e389c1138a0dcc1b7974302ca076cb1b813d02a6356c611868d1d9a19d4338836f0a9a0e2c413919711624c3c42881b10ef21b6c05585b886e7294c1ba837314450dd65298375228227f21bac1ab066a23544698a532e8605940ed963702a6356c51b868d0cee3ba4506421591ee0852034c4f10bda01a210ac58f0a161fac0f6821506ea2374758836f30b22c3246ec36f2e86076c064838b104a209c4228883223229145e58bd70cde60aa1bac1ed0fd6163c10a88dd24060dd27ffc3271fed0dd61c1836f0716209c1ba897315fd237619a836f0a165d0c0b281db019206541c5806d10561f5407e845d2dbd08561b7854d11ba3ffc514814704293ffe7ff8eb114053ffe0d5833511c2237cba1816503b658dc0a98d5b14761a343378a131dd30a8c1938ffe9d9b3b34c288ee89d97051c8b54e6d86ce45aa4a3c6f717660e2c60988250a4a476a447c6f7303e2eca441c1471d95163e0f687eb111e163c620909710d62d4c94b8b82895b425c430860909ea12b22c7c7eb03da223c96e93590b1e2194238854d1cd921967f88be68b1f0cd496e81ed0fd6223c9ac936b212e11c442f886523be22248d589470e3217cca7d44ad9106163c256536babea209494b8b7ca6b3292c989d7ad212d4b760f687eb111e07b4624854d259b2f6c5c5488f86de45dc1b7888f1eae310a447c88f25ba52142a6836f25994b761b7985917d14b367538a28911f0dbc96683771eae0dbc526888f17694b361b78f5706de0cd4825832716fd4a761938aeca4ef0c9c8c0512b8e9244ac3a651f7a2fa5c428f6c36f0a9a1b94b979414a34b2094413924b0c1260a20dfc4c7098a06fc1ac91aaa2d740d4b47838aa06f171491040eb8e3e158484e815f01d51fae81987ea9fe3051c752c3671d4923de3a9836f20691fae0f687eb06de0d9c7f89037212e217c86e91df22d64274a1088f6a2d7144cc0781d902ca0374346916b1e020cd4bdf8beca2d706548a8c10b1da140de5f38c41135a26c438f866d27f25ccc59b4ff197ea31244ea89d7212e217c86e909d2e662d12752c3212f6d1fae8c887eb0a9a23dc75298010f562cda752d801167123de5998b3f23ba2cf23f5d813301e0764a9480dd0d1a3bb47548f0106761f961458eba8f5719b43a98ea485d30ddc4b441ed8fd655c417481ed0f565f0481b89ff11ee11743f58367028e1434c0594d715f62c8c05587e503610ba63f58367234a129c17481ed0fd60d9c0a387ab2f825f8c5a0930f24ed1fae3d597c105d207b4584819b206e28942a68ff122d61fac8cb8de530162e4a7f8d03705d207b451287ab2f823fc281bd0330f5539c61bd94728f571eac1b38e711eaf445484b47ab8f560ba40f68b09033647cc738c1ed05d22f943d5957116691eae7ab9037028e2d441b382e9094e2d2c1c0915125c24e0434087ab283a0dec738515196a20e048bf8f57206e051c1b38321209a05ec7388e5706f60a82890d09710d6447e5a98a2aa06f07b41748be5212e21ac5a9885f100e3d5c5a8838b06c62d2c1c08fa3019208dc14a866925c13fc65f8920316113f1e1088dbe9eaf07b47ab8367064247ac1b3814730ae31127abc2e903da15345f28bf109ea0dbc6614ecb8dca4c3a762c46f280120be340882e8fcb1f943ea80d109710df61be947898671ae415042e985d230cc0f695690a1a)))) (q (q (ReplayFast.packedGroup 6 0x49843c6852d0c921ad4aab8f2924490676a08819c83674894a80419d833a066c0d991f3189106ce0ce836f036613d494a9640836739045bf419d968a50440ce832715dd067659c836f23d5000607581ed000206cc0ce430389ea15342b890b9263e218436b8399232e20620d9c1b306060c7c07793a30e82476432c980b06c60a6ca0286e686070cd418f81b30fc20c0c24c814706ce0e144139197036202ac25845858422469224cc31f0a9a2d6cbb293a30dae12642c298492565161641288272496182494884ab073235c224ccbcf01a21612181c7e1093106760f680eb000206740d98303212e21ac5a989530963602c26443038fc215ac4c1980b01de132414d836b015632947fb8ff51b420cec181910d1e4d12665f4814706ce5cac4139197036202acc058bb4836712c40ce87e1036616ec18f8499212e47ac43583670ef51266c0584c90ec62884505814704220dac2a684988b771f842898d63043216ec1bd879f0f6d1dee5a9877a8f6f282c510898304220d9c7c445bb8b761e7e84b886b16a63fc43bdd297140d16ee14d8a0b13064afa0d9c19d0365085607681a90ec615ac2ad865909223e0c377873b0e824ed435e94652baa18b42f486910b4e08522c2cbcf0b0a1c7c33b9765101a202440587bd244e22ec3cf831c8b0b2f3c33b9765052d12c60ce81b314520d9c0a387630a9a0c8450984ad84221266959942b234912061bd829a83670594289856b03b2604cc0781b30902196cbd18e710532149c39d87412c7613c431686be890313240d4876323b2156c32c833b2b6a25c4a328d6e8367076428991512729067695783350dfa1d8c0d4837924c21e34aab86b51e5228ca000c0eb094e00040ce816503b61d3c29681cf2dbe12049c78499283a4e24bcb419d82ca076c3a7852d039e4e3c24c8513066a58dc9ca805b2a49057665484f081970c9c78e4001800207b4065815d033a1fac84b886b16a63fc40d7d29716c10676b41917710c905760ae87eb22422fd20aed68317d229344d98c49000f1b9419081470a9a5cacc278827234a06748cb86090ef6084c0d884b11a0e16ec00340cb800203ac0f6858512c6032c84b885f23be21ac5a987d9237e0ad40b2854d0e3e474c3ce875b0eb219a40ae929712aa255c1c58673095a06bc23696b316c9057694b8a10819706a44a48a4b135626bc5be808f84220c9c38f82b50a9a4a5c41288272496477c8cb888b062a474c0ae8161054e149429087510eb237940d9813312d220541bb87b706be032c0538237011d258e4b1909710be21ac8ef8b5323ba1c7c94b879d0cee2daa50ec71f2681258e4a48b7d18362586193871f2a9d257e38f88d3a2ea4d022c2c54d0b0a234c3f592cc91a7100423b867f066a31241b78b7f04320c9c1088f7916e23e222c2c33502ca144c2a685850192234c27a87eb14b230a4233857110d61f6407e80fb00da0294055819312d204f432e931f073210bc2448c0d1dce2e2a469c3352a522dfc19382111f16072c7504585866a144c2b581bb0b0a1fac52c8b8b18520c9c068821118c2019c6f647eb89ea0dbc88a96408b0b06ac19a85130fd6312460e836f01a22dfc1938df516e2380a000c0eb0922604c0d49781042e3c5cc0781d901de1a4c0f6895f17fa0dfc1708ea31dc625844698085256e495430b8d011b163b945b9858528fe0002469c8d3181a2f2ca428c0292c32584469c2e122ee234a4b0c96112c652144b6c21116fd258e624845f185125866c98be892bf03b406481d90a26129c19a927f24aa4e542cc800f03d607bc927810b075e5f64875896112be25b44b186771aed26fe30b9108937b09c414d496786de1d4c93b48198ab619647c1878d0a760d8c40c47e790aa02943f348db8c2e143c8844819ac6210ca170c36b06de25a2075c1ed01d60b8446d8819302a4cac22e93d9137e3fc44b349a38cee37fa4b3c76f160e288c0cd90df0156259a46ec28f1bd5236e07582e103da20649ec88db137a237247bc36328f21bda46ed81511ba4caa46dd81527b223dc46d481981d61f84170c9a303da0b8440c909710d62d4c7f8929716ba03ac37e89a3212e21ac5a98a1c934707b407582e113462f8c7f88818938b0e1c8be93409347268c599909d21ba209494b8b789347268c40c49a580ce3de24d1c9a30dfa15344e2836b134927161c58825104e477c8cb91d30a4a37944d24819988615345ed8b8485c307b44e282e110324c4c338866d141a2c1240cc54d11aa13d484b885f21ba330c1b3909d16190b864e282e1262620624a2d4210642472240cd421117e2d4c4c1838c895f603c06484af06ce50844c191c8895f19b4bb2927d28410b864e280eb03da0b8484b886b16a613d40f6854d19860e341b3894485c32fa41b381470a9a0c841c58825104e201c8cb88190c1206c45178a4d01562ed41bd96690dae12bc25891a505c213dc7e34a2fb01e2dfc06480dd04225fbc60e49c581d6271484b886b16a61bf450ed7b512a613224ebd80f21ca5cca4e2c1ed138a275c336871f28424fe445f8ecf15cd283638f93f893af2ce484e90dd104a4a5c5bf49c581d607b44e289c106d61bf4bda84c893ab08dc1a5966d052927164da89b92e6629340b286fd13aa275c1b589c493af0e2c413882b232e1f540d8813d302201b407f80f908de) (q (ReplayFast.packedGroup 6 0x44b48b183a10e721cec8d9477b893e148c1ff92c30a8106866218c1d0d1a03440d046718a0a127c52688df11c2152476d85570ce21d86938876d21824894b53467194a6293451d84650aea21ac5a992b314251116282849f035215ac3918b4b07021da490797e902ca267c27885e90c5a08562ab9722811f5ecc04741479226051c00084450429163e412882723be465c2c74445833a19c41b3836f088a3c5c5b0896117a919c633884451e2e03b40b281d922d21d843bd831f064225ec454477b8e3e15241c493cd104a20b409e924b23764adc2b984fb252208445b24761a446259cb7f831f129622a2338c671088a5a0a338c4451e2e260c1c4882523be1c7c8df879d0cee306a324c52d0332495a257c3790e0606a424f856b0ec61564a75887b2155085630a867117b2192461787970a2605940ec8f17301e2dbca948db3095e085461546718c2a192461796870dfa30acbda8be11749192630a86492dfe2f62324c99b133a5cca319c14f027516861c48211104a2fec661458584222de2222c16503b2055cbd542df84264b6a0f6c45501d9051e4898146833b15ac0d48e0c828f00040a3819d1ff61964bd9808f0df63bacb8f85051db63e0c7b9878d027a14ec3b0836314e226d44c480a50a9213ec85b81b0833b5ecc04781d92266604c5fe82e125bd051e000816503b245a4289856b16a2023c6478f550352603c78b978100ce03b43468ea91e02051c8a892f6828f009414581ef1d750506245970a82530d9c1b78bf4813b1854617408f8c2a30c2000c129013a2364094809d0336023c0a0819d000215348a08bf10fa61554bd2837b17d63abc5e990e7037e1994b3484750802213c999842a813b0b7c3b7808f028204a40ce8001088a051c2c281ed0ce202722c2c7e1033911163f08b0885bf023c09480011fe208ce4a48bf0813b5e9459d408f85be1534047819d028204a404e87d32f4a00042538a0d0cd219b433b8233183d0b7e047809d00023a3a04ec1292282023e000819d0b420b7c094808f16825e9459d9421117e2d4c6c3408f833a050428680ef0aca05940ed92312e8606a404785550ec65e942be82a318ea1504222809d01ce016c2c2408f800206a40a08129139227340478b8685bf0dbc16f45a1828204a40ce854d128e067437b82dfa2ee04a2119c3792cd21994b598707093907b65d9888f254e254a0a0c1290002050416f8ff114490506094819d000205041b786f703da2954bd28a4f0cda1f8450689fe83db067437b836f025200040f68233037616840ef829907063b0a2d0c1df0a1a4ad40ef8c4b1d3e1626336967e846706741b7800103be143495a81ab1682272cc0780d904650506094819d0002129c2c4819b05be2d1c5279141028229522c4c19d00020b7c4ff81db0a1a04a495a917714a90b7e819819c8467077c0b291692a3603b416f414186f24902094c00103da0674094836f0dee602c6284129800207b40948b43000207b48c48327171104a60ce800103da05041b3836f0dee2fcc62897a50aaa059428681db2e8615f4064845d0252295c119882b0faa03f40368585af6a5e5c180819484674a5c5c441298a1a15f484a8113020e04345c48621025218ca0a0c00103da06740ed850d028228ac4138883256a31420a0c00103da2fcc0ce854d0b0a295c0b2850d03b65d0c064838b104a209c414882b100e492c422919710021f542d0813d028a0504bcb819100da0c7c07c8b89014e02ac1088233062a162414845a1836a148c5229119184e606c6054585835200040f689d113a606740ee81ab02ca5e048b482dfa4a200940a99796833b19240ce858505be16822c2c64905be161484b885f23be00040f6836717e60dbc5f8836303521b9ca108fc317d516162c286488dcf28745e9464980020b7c5f281ed1fe2311a2ddc55b2c65168627a80011fe20df6ab38b0881971d8c0d495571e2e03b406542df833a0b7c2d086490b761d8c1be46498b76425c42f91df21ba0dac1b1800103da248c5df942103521e745db8fc3174116ee84b886b16a60dbc0008e2a8b43000416f836f188a1d8c1b5837d17610b7e16f858589ea153466142df8002067438f82df188a0de42c28a1703521c7c00088d31f8630622c2cc3f0ae32ee41c542dfa2ee067600081ed188e1534075cbdb1711032e0d5829903b206a40b291692f0256ec7698024800303aca0880cb01d600040ce82df27f60b7cab882df213a057c3f6922716b6260c44542df8b420b7c2b8854d0b762c140a3836727461b5c4c18585070916ee8ea9096892f021424b973685bf0dbc80082de8b433fc457045719fe22c2a16fd1ed16090676075941101d6126400080cb05be0dbc0ce93fb03362df438f8327103d0b7e0ce854d2282600424c82df2311067624c819d06de2cdc84b886b16a616820cec499033a2cdc94e91ea833b0cd40ce84f5238648d436b980c895b197424882991f0243ac360861721f5067624c8b3724460c9c57340cb800203ac0f6819d0932032cc249571060739045b140cb81960c7c0ce84990ec615345868aef028e0d9c25640cba822067424c88d50606144c6b18383043255c40658b628607067424c87631282250c58696e1028e0d9c324855b06063e0c201845d0dae10c43f3945a89331d8c37e8335258e4abc1bc89150c22) (ReplayFast.packedGroup 6 0x1d8c775813d0df6156475287e706c60dac3c9866515e1134618186fb161a2cfc19084d116ee2bfa268d5c3105a46ec3f4971f16350f561818eeb027a0f5418188ad1dd604f437d84d106ce0dac5bb8b8e87ab2c147528b38860753ac77586fb0a0a127c2b48723273a5d2c950874502e20f5489341af8fda04a65a48615169255b46158b29284a30c204ec09d011e000440483030b1616842a4880106ce0dbcc1b897d12f6289c84e90dd10be21b45e481af02522834b8786692d662f520d7c7232f5e06bc97648018b4259642c545ff833656ba2d0c8010b175c0c2c586150a925c0c2d082352e0615242d085ff16162d147528a2b027a20b48fe91bb10da2c622ffc5490b42144c2ff96ff145620b48dd886d2e9e2c6c5938617074244222ffcb0d23864fdc36b84fb22c62c022d0d7af0cf219f422d88648b172ca449788870bfe5eba181c08f013a4c3211aca0314025bfc4f941af8dfe162a04ec5a11012027418185492b464d7411a8367035d0c0e0cd89832faa4eec5be42358a924d741c5409d8b42066c404808f013a08d442781290606586c5f443038a92066c44b838906420c0a456d7cb17d11bfe28286ff0c221d122d0c08f1012027411a884f110e023c2d04819892256322d0c5492e0622b440c929d0b422bb240cc54910321d4c1908a42915b152458692f115dd223e40f8b00910f2c1459b96ff1671213e4279351110e223c5fe82e0911f22b4447489397aa2d840698327112522b62a4819b2152141444b8389063e4e7c95086f1235e0c9cbe5894a911f5ebc34096832f8e223a24bc617092d223e4c197b1179d221e42797af0cfa19e485497030bfe1524432c86506420e24412882d249646ec2b984fb110e4bb437886ff0b5a4a2c4884887a5162b8a432cae1064e16822ffc50515ce24b44c192b3042220949258315054e17fc40e484f866a459a406c6812f5d08d6047809d101208d4406819b0a9259641b3836f112e06ba406c80d2e06220c4278321071e209441691df23761fa443289f9103e2504b644883960e2cfcb7f8b3c90cb27045a2484f93822c3240fd6ff16352066586896715c1203640689310a923e3c27d96c916292036b818549101a24ec66184fb2d922c62406c80d0ed21c8cb8185051032207c37f884f010a11fcba391b9076a0fd40b18741096e441c7358fe6909f15241c58cc3104a131c26284fb24962b8c1968b98903f1524282849f0aae482c93881550c92207c8cb8911104e4aca40cd70310321b5c427838b104e5254987486182aa2a4a40cd1631031213eb8188198a92206240fc49f0aae11e420091ff24e2522c1c9912290330e2c661882d09f646ecb838b0e901b5c0c2a48919198613ecb648b00846b023c04e8809046a200675897cb17cd08d65998b37125a2c14b418321071620944138829249620045738211062a5b2458985fb046a0b1c162930e8d3b1a7498e88870a4222b2404d13301391fb630a87eb96525f2c5ec409d8002023c04e414786de4c3a04ec615013a3ac4594408f811e1f840a346db9b6232ccb5a41478002051c04798330db51f4ebb890a28db750443e9894913ca30d436d983713811f4ebd981db2e8603248e6850b13ca30f4a08836f03b60e2c4128845223229145ff8c17182260aa24cc54f1299023e047814700021f4c3b184990ab21bec95d87e79dd604f42c7c58f0715126630a876309320d8c1b3836b17b22e9437e96668933266c4ce81a9138230ac24c8c0f0ec6156c7c1865926ae35c423b93ad25dd12664f289c1185612645ec972b104a201c3f58b6e8fa7023c0a380010fa61f9c2a481a912921fb4899880906ce2f6c5b048098a92127c75388091d4a5bf4515813d0ea220b48dd886d0aea119c2ab927123fa2fe2404c71f12f625f45f688d317862f523f6c9490a9244cc513832114562094416924b237615cc263888b14211f9e3f387d28fd719dc6b247e7a2665a0c38f81a922ee26b44d889c111a631045e18c1a8fa718544a48c2e8f7b1acc83047b78dae482a0d0c6812735023e000808f033a06823cfc6fb274506860d0836f2f6631242a492cc8ce301942289606888b127c76d8557087b4304bde41a18002051c0d0808f088a10f42a497b30a0a06a4338845d08da119c4ad879f1786262430b938c8f3f2f6c5b646718a92260221ec5492f66141424f81a90ad6296446f88e11db6155c5e1816522661d8451d84f114520ec41908671019210f422e845f1462458c8fe83a121d20edc378814f2f0e430432b9093279d10f62a4857510be10f44304671af6606a447088df178628ec0b29311071220b48dd857529c611743388a30888b023c2b581a9093e5ecc4dc89b51db6155c3b08bc3183a31245268505088a03240b2913317d20c84278844d21820e3c1db8825104e300c422877b30351d86392922521824cc221ec8450ef610f2338c61723fa0e840bc83f6888b5ecc0d489b9136a2f0c60e8a4d0a0a127c2b580d100ce25b46f741a18002051c04781a90ad611140b28671034215240b28505093e06a42b58edb0aae1e7c75389c713861d823cfc5491d4e313c611974f10d62d4c9598b8483430594282849f035215ac4dc89b51886312476d855722662fa4190838f104a209c41588450faa1d8460e84690342032407e806d0ef610f499b83b11806))) (q (ReplayFast.packedGroup 6 0x23c00086a281d703ac07c82fb011e2d242a483d5079f0dbc1e743d5a2ee0f3e5ed8b8685f70f5407cc08f000230b45a48c4506de45dc075c08f000203ac1b780f918762d2462840f986de0d8c0d481652a1608d404780010ed20e045a88fa32fd24c9c15482e11872273c11e850702ae155c1e740eb85f6152404780f901d507f60b281d922d2551a07cc38112e62d441c081a90ed2059499380c907aa055c2838549011e05ac1c58cc3105613ec3ea858b0b1e02ac07c806d03260a6c0fe458fa3fa28b22c5d1fd17350f560008614879f127c226870b24bd0bee0478c47011e2d445248381000230b45a48c4505ee1da40ab81a902d60e2c41382fb17620ddc7ca821116f50bee458854f0002023c6168507182614943db877685f32c8c1d98b1685ef023c4d389a9046a0d8c1b781e918890b8e7fb81fda00a3df417d82f705c60be410890151e563fac72b929922ba07f211ac08f046a0f3c61f8589011e0f5462645898002023c596836706de2fac5a48c4a87ab1524000808f165a330c2c7949518090f3e2c4808f046a000459683cf07aa162a2c4c08f046a0004596858b0a9200040478b2d0b4217fc2c489c106ce60f451245ff8002023c59685a10a922d242c489c106de60f452a45899e2e07642c445a18352152428381650ad6023cb0689d10b4231445a48bf306ce3a9c52b980f03b20d34bc080d51eaa49b22d0c08f13a215241b78ea71986295c27d96c91815162e0478c4713820d9c1b78be516923112268c9ff2f96289225cc08f16865f2c5f94499988e2cd48a08c44869b05940ec9098846b0d3411a808f097200040478b2d069a08d41e7c48309a212641b38549011e5f2c1909731079d13462a4808f161225e484e918f21ba289442f87e92d922f1a25ccb3b2f962faa222c08f0889126604797cb1269120e0478be52f962cd21a6c3810ed206a4bf48165264e2d4411a85690002023c5968507093e0d342ac88d70a8211342788727090656c484887d30e0a589a241c769069e246c9f3434d811e08d40008b2d27021c9c1a6975a888b0d9c1b78bf0869b4e043938769070242441a793e72ed2096c80b42358002023c5968b49046a0d341ea8b3b1d62312a1eac5490002023c5968b4907aa0dbc5a0819b112e38aa1eac5490bfe152404789352aee0f3e66189ff070b5b2427d8b16869b1524047834d17b62e021a6c001011e2cb444e87df27021ca45a8838116920d341b1836f1f4629548628471089641b21a6cb5107020d341509016869b2d441bb82a3202108d60478001165a2d2462282351d622cd211ac7690ad2127c9c0889d03521ca42ab927125cd06fe37d81be835f1c8c37f86f1035d02768fb91be811f0274a08808e835f47d4bd74129a182065c2d6408f813a04a42a8808f00025db411a81af213a4374412834d132e0e149df8a2b12ed0e165158bec869b06bc1b7909d21ba20942a8976d197e0e12155d123088906be75882ab035e1becbf891650e8e1c946ca41af8aa25db40d742ab9d6242743f7884903361544bb6872306061da4865933507aa1e9cac486f105560d9c4bd93e317aa42b43fb8bc88557586c378897b27c6224a11ac5512eda08d4583893112660c8415593bf11050aae2a8976d160e0d9c49989310e461da41ea95892f121e9c37889fd0cd24f8c59080d1070a209442290ad30562c5211ac2ab0aa25db411a9441069a46f437d8eeb277e05ec0f881eb057a24621a6c5512eda2d14b8189c0846b0aac2a8976d0a161dbc1e786d709322c34190834d2f1208d21a6c54f06de15441c7941f104a209c41485250a4221148cb88b1261e20fc0db8775027a029431e956b23fa0e641a68b1a879f153c1b7876f0aa215943df9595027a0e6481982350b1e2c341d08321103e0e3c4128827105221148cb88b1107e19240d888510ef602943bc863d069b0d344ae8b26869b11bc1d99337087603c434a83ce85570f5437887230aa25db43b487a70cd20c0cb8197892b12432c99a82ab1276280458593e3164a5cac0688825108a42b4c158b1885570f5436b85512eda1da49a883032e065e242a78483232e22c498787750eee190c31f85250eaa06dc09e956b243a154424f850b0aca535c2058541027a55ac2a8849f0aca0d4419e834d01d2382481d8fd1011604c411c880510260aac88397768907209c1c543d5afe256aa0d7d09d0fe222fcbe5942117e904a604e8129011e00040d7876311ee46420d7d81513ca2cac0d78b310ede4f6458183672dfa145cc058946835f60544f2892712524cac22e850b0e464e743ae956d0ca22c0c1b3972b0d4220ac37787d527c62c7406884b930162bd2094c09d011e000409481af23220dbc61a984d284630f20d7c50b0e4606bc1b79837186a613419a973b0fde53ec33488890be65baa0d7d19102532cac597836f02522704598412996560dbc0d78b0306420e24285903329ae04a44f241af96560dbc285848313ca0e2ca6b812996222c7204ec09d02521e7c0d741bf8a0a3dcc2ac917b0cb21d8c93441af813a04a404780010c2a1fac9e584c90c2a0dac5948e4116dd04a6047809d000204a40d783d509a21d8c2c58eeb0a9204f437d968522de0dac0df8b77172106feab3819b037d162e18185491dd604f437d85592d0a45bc1b1836b0f2619945cb44d189a2) (q (ReplayFast.packedGroup 6 0x4c8a2c5c50710c116264348000811f1cb4047454fa73a19e433e975701da466a2a4c11324b113462c897d08973333450444998e4a389a241c4e9243511160458cf0887f11fcbff40a7814e4402203d7e11bb90f3e8fe830722c50f36000871b2b824f341c4813d105259743df42df80020ca438d86f7128e145c8e541e58e3656fc7e941b7835a101491640a78e5e029a0dac001065e16fc9338eb9027a20a426387bf027f2164ae240a783b6029c09f8b3d028f5a5c000413f814e076c09f855124f21b5c0ab80012c5e0dbc07584ff23fa2c5209fc001014e58bc0ed813f09fe2c5458386df00020dbcbdd8827292a051a09fc001014e58bc0ed8b070dbe0dbc075d621114a2d4cbdd40a783b6077c2a88001014e06d409f80eb24f21b5cb4b871d168a0ca45e09369164a13fcb128b18836b029c90e81db03be15440da92790dae0794901845d090e000419481b683cb0dbc000962f1d66280a0dac0012c5e00041b7921d08ba42b419481b5111d06de1b7854f036a507c3a98b1a836b00042a885010f95029e0ed80a701d60004b4b81570aa249e400081b523fa2c620dac3290e3a1b5c27f9368827f0004b4b8a0081d70004b4b81db00022c2c38e832924ce20a442c8a05163247f41d09163090e05e444883f6814f029c0ab855124f21b5c00081db23fa0ca41b78001071e20a442c8731289a17dcb178ae2814f1da4000872d2aa615442808565093e218405391fd0742458c243814f02f20fd4b0983b91f7e1eca053c0eb00021cb40ed80a9036a04f43df975b0dae1b2405340a986520002053c36f0a9e0004396838f036a507c4128827105214943ab924b232e22c442c81b70eea4dd439880a7015219042fa85f70e3a58bc0f28623123e04fc16f831c836b0dbc2a780010e5a0e3c4138829232e051c42c81b50dbe066ca588a05160103ae00081db03be140485694d706520004b1789f713ea03ac85042f7ab960002075c5510a0211841e6400185ee000404780eb05f314348fd8b2c85ef0bdc17c80eb0ec61dbc07785510a0215948fd980b1766532c0558bbc85ef0f3c075850105ee101c8fd8588880f0bdc0758501011e47ec61b42f7811e168404782f9232203ac28085510716209441588450faa2224a6b8b2301a219bc21f848705ed0be617c83cfb06603aa1c2c0c905290df6156930285f303ac2a882f916925e2424c42f9811e0be41be8eb114a90df681980ea85f303ac047903313fd0bde5918b1705f2118422042e18cb208d624483d52fe907f698181fc8467124487c40f98cf608f420340eb85c208cc17b80f901d6120c0478499046a5f2c7528a2b027a20b48dd91fd2af22c5a11ac08f16120df450695ed09f619a45e996b3178d08ce170879701f2141c2b5808f02ca58340d482f7093e03ac11a871f070a152411985590ec60f3c1b383211d4a28acb7e813d104a20b429287052412492c8ef91bb0dea1e742ba85730cd2117426384fb06320a9c16284451826162c32d837b2aae0d7c11e85ad28ba1b0412c83371e8911164458a0e879f127c3cb808f2c1a08cc3b185590a820ffc2a48a2524e21b9c7c38bd28467023c1e782332dfe272c5e14233811e08ca1e7c549011e0f3c51596ff105a295461291bb1dbd0f3e5f88a2517a6214c8df438585c21c7c0d4856b05ee03e4283849f01d608d40478be514920d9c19093cd244646041c4813d188a149428b8751104e156460991970a8212ec5d881b70cb6029420595a52a9e306217bc2f701d6120c2a4808f05c20e149ae97cb252e2d7a17bc2e10f2e03e428380eb011e15ac0b281a903b245a41a6960d2f023d5409e814f004a3a944bc42e181d60bdc25c82e105ee078407c850701d608d42b48769079e1564bd194cb1ae6023c24c80ab17265f2c57d43cf85ee0b840758235079e1524222808f093246445a0838b198620b427d91bb162e5d3c4378b228933023c26843cf85ee03ac24142f785c203e424f80eb046a023c2b581a905ee274c4e88c4717e6295c1b383cf0ab21d8c2a0972b105a46ecabc8c0b21d20f5620291fd074212240a79786879f03ac0478bf306ce311c4e889d3035203e411a8c51071620b48dd8bc32e9e309a17bc0f9046a0bdc17dc1a90ed20e04bf488d72c3d0bde0478b4b01f203ac11a81a907021da40b597e922fe05942b58507093e155cac89717089a15043e984f108061014ad88727248e039c9f3834f229a55cc02d837f04b605ec3478b5f064245fc1c08769035205942b58507093e155cb8b844d0fa613c4ad8872727ce0d3c8a6837f04b605ec7fb42e181f203ac04782e105ee12e41c280f9046a0f3ca17836305f50f3e07c838501d6111417dd53d027a0bea1c2c0f901d6023c584808f126a1524515882d23760e142b942f78a0e15ac0b281a903b22d448b4834d2c1a5e047aa89d124d90b86075808f188e2d4424140eb811e03ac170879701f22d240ab84990a920bdcad1831b09f647f460442f7811e46645a042e185ee152407c8b490a0e127c04780eb2a160b841bb858f03c2019c1e7808f23220f54751458f85c22d24283849f011e542c11a829900ce163c2d0c36f1d55163e0478f7b23220f561088aea85c3055c5a482e105f747f42a4808f0716330c41284fb21ba427458b42f781f2023c62380eb011e2cd417b8d6681f3) (ReplayFast.packedGroup 6 0x4c403b413381da03747298fa6826304c415a8001014e12c4194838d104a477c9a187590eb65fec98a882910b2492c38d8b7d135626bc44582110ce604ca098c1310002029c194871b035205841b183672a9e572c3038fc317c505863b181a900021c6c0538389104a477cbfd86693016553c8d5855b173e58cc5d741459a5603c46fb41318002029c194968302620e22099d29102664dd486988170b6621c2098c001014e20948ef97fb0cd24c54194871b17ce26b4aa791ab1fe206a460d8c411f5a30ba055c6d7106101de03b84ab01562d44055813100ee0e043b481a902d60dac121800105360ca41714131815601dc1c080a7048604c45a5889d27025da42708727069e0acc3e9844f251d04c61bf98268197155ca6540ab80ee06a405389b9136a0dac0b2800116fe0ccc06581ab01560764c0791692f0254a438e896d004a49d47518f5510520de4618885928523122055c0a7048615ac526829b06d602ac053800116fe0ccc1c78827232e06c4412924b136e26cc38e896d02c20c541499291026230c4075854d028a4a647ae819f10290a4e24f850700ce3e12065c001014e2dfc19989b9136a0dac0b2808f17d207d440d8c310196076499d4291866e22a2065c0a700020dac5bf833317d207d440d8c310a0e127c121856b011e0a6c4b68337134901de31180a700ee076478b8b51183a2ed4065983f1885032e78b80ed03525e045a881d9014e0a441bb80cb233e3122148c001014e0ca44da871d02ca07648b4808f17d24d8c61885071eaa49b41a642138d021f4c735407780020ca4149836706de0d8c148849d014e0e049f38769035205ac8bf8001011e0a8c280871d071a3fdc7be8829030a0b9410882130b0a21646968f2b140a01da280c3371fed1276053849d17690a4e000832905220a4a24ed80b18910a4e00080a7071e20a442c88252496023c15181a905260e043b4816b0af90a4e5bf965f18850a46000829306520e34053836f00020ca41b188252496201c0d4829107024f9c7d182a713aa0c54334821125c22df2148c71d10522164412924b100e2ed45268b7f12da31249d2831d062a196c3b18c0326ea0a9c36b973d0f2608dc294829101920344aee4293893a0004194816505264c9ca948bbb0526023c280457d9fee0b8c19b4501a09a25cc19b4293835215ac053800107020ca44db89b3176a1c744148859104a492c4038b7f12da4e9418e83152522300c9ba82a70d963c6c28886d70a021dbc32d837b0ec65cf43c982370a4e0a4c03386451f3114064b6871d189259d4a148be918620ddc24f95e882c3084c0b044ab8b1221ac5a98952893b5eec00042f786524742119c299018659920b0c1610639079691e93d6814f051c05340a98fe60002053c0010652029c17b8232814f40cc119857d27a2127458a80a913fa140458381ab0daa0de4053808f165a153449889330ec600042aa876f090e079427c96670cca1b5c9f6889b0c1212ac1cc842b085e10140629786893b4f442be89fd0152029c04793d1165a153400082330afa140458386d50ede12740f2cbb30dee02ac0f2449d87860de43b1871b2cce1994383849d2a9e2c822bec7e10da90be609e9796836b11842fb81b484671b542aa97890db21bdc36a87630aaa08cc1bc87e105f20e0cab48f390f2230cc80842f986f24014b4382a084671b6437b838b10561f5436a876f17660be42a6800109f21d8c2aa85010aca08ccab497c11e720ca44f986a31eba02ac36b81990db630cc3c542338a1a2c3451481db2e8602ac2be80c904651b6617c86d506f6000427c87630e3a0ca49b486d72ccd1b560a390330db21bfc36a80010dc25a2c59e46e183b64b5236cc6d50dfe000438d8501014e215c5978939127a13e4194838d26d2209436c86e12496477c9a197fb0eb619cc438881702660844576470586de00049268ae5066658d237fc9490da91b9e96890cf25651b560a382f90dce1b54be0800109f21434194838d105221648fd8b3d25a22bb237ac46926351b5636a82f88dcf1b9c1b786f48dcf1b9c37ad33d16891b9e17c80010dba13e407546d580021b2627c86dd0d471c74194936885f3023c05382f88aff0324ba145018002029c04782f9240e447c42a42dfa39246aa0dac66b0d4a221442291df1729029e0a38001014e60cc19481b5011e40cc16f85012b96280a280c6930aa242b4c0582a1173a27d41e6c5f7204d0b7e0008329206606d434980a730160a8416f41e583ca00020dad0ad03690b7e28080a70ec6154481985653016532c5a48e9b0ede2ecc47b857f0af6127c0558da31b4205ecbf8956b0f0a102ca998d78836b000419480a70a0247ec81998330ede1a8c0da86f705be0f344fe41b58d46000419480a70a0247ecc198b490aa22ddc33286d70d9206d4922935b178a216441284ff16e91b260008b07162a28ac27f98348d47029c5a48501306647ec364980b232a000419490330d4605ec15090028d932fbcbe58b3e8d47000419480a70a0247ec81998330ec61dbc47b980b293e46245d982a1202627f21aed44506b908ce22e80fa83a707640e940bb817608ca350c5e70e5519462d895268c93022c67e444584aa1112311d237000118561149762869f1da41a745ff805657da2fac76b2a5916fe39086d48b4304046ed458f805a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x88c1cf8dc10eae51b4a78439f8842109c37f9060862b419c14695291c11078e7ac86150052419c80894f51c125574aaf41b7836e3f44bf9831520cd06de808802920ce53d470481b72a3e557a0a1d0ef0ff2078c1c885c3073e1ec40ff814302fe39d20dbc0291eb2185480886b70c5e48042ad81ef0b8a331c6a281c9044215347cd96b30bca03b40db87e28c2b00a48339011048609d412f865d1b823f443ab87cd0ff20a34bf98e092292418c2ff8d450873042c1514029a0ce40448328615048600a421c8fd104923d64a9a85912a465fca21cc243087254d421a85931f3644fc373458f844e412c6c582e50e5639d221cd0651eb209543858dc080531854121906720ca18948088d45005210e47e881e7049e370402291a720c616c42ed90ed20ba5dd4322802d0f8e08c4af58207209641a417286cb207510e66a29065202210d47cd843920c616c434a82290c8a163c6e087590c721cd23acc0270452155c20b90fb20c20f0c07b94808e6b3314663861a8873404421a8f9b234e43b421786bb0dce044c14f40299a8a1854121906720ca40447ac85bd04aa370421c8f9b044200a483186450b1f163c3734029a0ce088402a90650c2a09247e882551b82090c37390110b1e041404a87350051163e023915480534184832905d0b1e0f1c41e93670f8a00a473a4735820a1aec1504439a0ca18547ac82491fa209546e085bd0486419ca9590631e921a5442d8e090c8a106c83084570d7a10e2322cd450c8a417230ad06720ca404438390630ca221f487787350c2a3514a908f9b2fe6518412c85d50bae0724834905d044e445c8258d8b1ce9185639a90670ca221fc3e7887d21de21d46628cc71f9a41743ac8f9b0c2a4184bf9840b082e186a3acd011086a43b47e8826d1b82023401380b48e6b419c328887f0f9e21f43fc90111eb217fc6a287351fa20a3470487570eaa37023abc031225d1d5602d8eb72d66493a39ac65110fa1fe47ac85ff1a8a404439a8f9b044647bc1478dc11c1209742d047359eb217fca908d448e5f0974a06472ba076445c36594128e53170401c883707351c2e08b803b218d1c1e83387072a563e6a383d011051e1c16704849d893a415a18ad14906291bfea01905c8def090c10546e7851e3822370c5a11c111b6e13185ee8b130fbc2c446d98396490a36ac3c3010d014e013808b00a61cdc05746738ba23fa232ad0b50d151916bba8fcd106a191230dc35120ad00de3b792d722f2186c10590ed07860ad439686fd0092417483480371ce916263578588823300ec08c8cae8c8b1a54a86402f811a189c73a8647005e43d2311c5d104de54d2304c2592695181e07b90f08b670f141cd45898bbe4b5a2c2c3c50b6a43c22bec5b12fbd12e6046808b09723f4221cc439157115366a28f591e9208842e292211f351406111906289f31b4ca6044c98512382225cd4f51c1112c638f95c08957112c862449d83ee3bb2240c50f10b9113e7cd828f20cd0dbebba906286d71554af043678cda0b7a1aec67720cd0d365348a6b0bee298218ac28d1c110b7e56b866f157d0aaea898f9a852719b44f74291a0963d64be7822b2a26351211ace5b1c71087612182a083cb11e4200967924e10756ab28916836305ec15e419f826e53120b5c58b0469026604c81d4828f162c155413188025fd2054d0c106b9029e87e9790811f1c74194873480ef526c7f340018c46051c000400783c23b82000c077000e02a40478b49014e00045738b2909f222d4599821106521e5c1c1871b06f204c457b836b138a40147ca8b1f053654a410e4131848612c2047c0a700ee2b9c0008329000e1e5c1c1871b011e2c1419b93631e3a32f465d8131165102a6053807715ce0844003879707062cdc38285070971001e0a3800700ee029c000836f166e0d9c582836b02d62bda003d191000e01dc0538b390002029c03b80a916922ca427c8ae70dce5a1c599419b8236045c0c741619fe60b1479b40a9814e01dc582808f066e01dc0538ae704220004194871d0ad24d8c594849f0a0e019c7c94007a32201dc0538b37014e01dc00389fb15ce029c03b80010e3a0ca41c3882910b250a4594892d274a5b245894007815201dc003816106d613240538001065205ac0cd81e482d70ca459c8ae7252e2094414924b10b2597c32a8b32815305841b38077014e02a45824161800e01dc05380ef03c2494c0478001014e03bc03b81e1000e0ca419b8ebf09023b62003c077014e0004003836f16fa4a6c59b4007814e01dc07781e10002023c1949191000e2b9ca8597bb04222094414924b10b24a44b10896f093e141c0338ea316e23a72003c0a700ee03bc0f08001011e0ca48c88337166e24ac5738b0518fa31ec0038db30fd604c6283806680ef01dc098909b000104c603b8131014e0dac000879702ca06a40b081ab02d607648b48f1702665e0438d8329070e27144148b67131e21649d2802517ee054c4c6416b83520dac000871b014e3acc2b8838b11a620948ef97fb268619a429285170ea2304c5258a470b7628d20b0c36b00021c6c3cb8165065205840ec91691e2e04cc4e28001014e0ca40478bcf131e4d8c1488c0e82c30004053832903520dac38d8387104a477c9a185250a2e3d7451088d1119e0b7c9a09363148e28d45e189e48263) (ReplayFast.packedGroup 6 0x13422dac7631b8516ce2e6979c8b1f09546e045859ce61a3485a91128483090c12040738d5e01ca2bec4ef10e5153604a82632835152613693ee89931d74a3c44ab84da506a039c5df095500ae0158073132112e600089e8893b00fcaf3444b8e721cfc96c802c818f090c06344398276494220ec52d12d5009e000802687e30e443c843dd8412081c2c9944e873f141428790fa873714ac3ca43918a564e1a192c52d275d075e0b281d6862b000453e42ab80022b2a14fd0bf0bce1e843434291882644d2118c50f2e6e46e4a34420ba1ea19420fdc1fb20b60f2c69f41fb878a0f1c6a141f983ce3cec15d8e3e83cf0ae41688e6083c717742db8601104653c20e6c1cd1a39004e10b8219002655420e6c1cd044608a468741cd9ea6350c1108f96836f127cad9414589b6019a0a1c6352715041e1088a80816f05146d140b3820e1b1a057d4370e9901d62b5982c80a34c5c0eb40398bce1a4201bc2ff1e11000e0598003016d00be27085370f4d00b60438513213d00a607780e2804f4044014802f0d5a18a401c862304de17446a28667006e418c013822904163e6c0049300804f4044014802f0d5a00e413785d10c52199c01b90630c4635148ce8dc10972009c0168f9b00aa014420c906101ee0f2c057873700e901468088029005e00e413786230d5a17443148667006e418c8ce8dc109724174bba85b521e203bc15040378bbe00da01cc029202200bc3568cc5198e3d6401c829100a23514a898f9b0446418c2e283dd224e53741f8873d00af05dc2784053848e1d5a028cf590c521ab403682211e9215347cd85df2292195201ccf59005e00a480880391a8a014c83080511fa2015c6e08031048e1d5c3e687f9211e07ec2db905d20c60fa48934057aa263e6c26482750b410146017802920223314663825f29ea512c3f180511c123704044855b084603cc1ce905d0b0a418a029c02f005240446628cc70832108420e905d1b8201447e882470eae51b40fd40518c521ab412f8dc30ec61da473986668073404403680391f36078c01780292022331466381ef04be53d4a2587e30c7238246e0801f013e014c2e285df26f20e7201cc06d005200bc80885eb284e100401c94f7043500e6808802f005217aca1386ad0842485c2398dc11c1240dc029402f80524044832803920c616c40288dc100ae050c0e68d452a263e6c113904b036e4184217869b0bae43b4a3095fd048600bc7e841b7805240440e681b71a8907360a180290072418c114952f1f35050e02b90110052419401c906300a216c40a18d452a2600fc7cd85dd036e4184217869b0bae43b4a3082431fa2189c14486471c1221f4085805b10ea021c1e18602836f1acc09282a28287404401490650072418c0288dc10b62009c0a18f9b036e418434d80f7303106de01c906302863e6c808802920ca01446e08cc5198e06dc704808b01e215f482e840b082e0a2430d8fd0836f404401486b320ca00e483180511b82009c02b8cc5198e1524b5286091fa20e7c3e690ef1f9a417482b840b082e07343d18540828754bc01440578072418c0148f5900ae3d2411182aa80af404401490650072418c0288dc1006209548f787fd0f9e02d4045870480a316c40db8fd103ce189c02b8f59008a09b402895eb040e43b4834905d0722050c6a295131f3617742c74143a1da41741188fcd209620cc6c582e5102239d494c903a80a3015c7ac826d036e3f440288d452a263e6c14486e080a3015c7ac826d008a00b47cd81b71fa20a248aa8e08805b01b42f581b9043643b4704805120ba5dd47e6802d107a1f1403a80ef01ea1ef414f4057836e3f44313824900ae3514a898f9b0446544c7cd85dd036e3f4412486270b620a24704805b1d6e112c830869b0c8e21f43fc88751a5207e430080351cea0c940bf904a80af16c42ff87fd0ffe20ec3dd8fcd0c8e417434d841b20c100e6832802920221ac42ef952b1f360c546e0803925ae127480880290b96113c7e8824f011a009c053839e8073050c80880292a563e6c18a86b11eb208846a280391fa20a141448e0902160a7a01cd52b1f36050c7ac82211a8a404401483151b8200c483282550522177c35890c50872382485a80570116187405a85c90f9a00e482e4143a02200a4a958f9b062a37042ef86b120ca050c7ac85cb25ae113c7e8839b093b35142c483e9085d0e6e02a802707361f341cf444f84b218d47f4439f811a093c05a439b878643bc3e0960b281e41741f0906082874044014952b1f360c546e085df0d62419412a803123de1ff43e78757016e02d47e8808b218a382422595a520c210bc07b94e71a8900e601c8142862b06dc0f1cfd1093a13220dbc6350e5d00a63839063202200a40db86231a8a09bc8ce90ed1b824174bba84b90b6a43c430380ef186641820dbc02920ce40447ac81b70e0e418c0f18f9b07363824a7a8fd1048e37042108427062a418482e883b0d320f1443b948e8737078c22743158b6e1084213906120ba00e42d941e3a0ce1c1c83185db1eb216dc0db80292022078c7e882471b821084213906120ba1a6401c83c5073620ec43b828d0c0638243aa8f4883c71c1c014901129ea3824a258dc12a42014e8318d451e9203c402983cb2eea106483041b79eb200a40db90630b6e078c7e883151f36)) (q (ReplayFast.packedGroup 6 0xcd428990c52c0e177c02d9284846306a42b58085092e137c11843d380e20f4a418c66d23c108c630b855b09165c9c85f8230854b0a94a1042e1a8660b823d9c1a902ca07648b48f5511525e0401281ab066d037e2898617287e020c03f802501be102499f43d58cb64a02170c51105c212242ab83a122c60f5421696432b4e032a0a6c085256e14440b281d922d2054c0a688110f65209e0f881eb06191ece01287b328f5208e2b7846b0bf63c6240fc0dd250d206e79f8ed6902f188428895fa902b112c6b448138d2a407a408c56b2a52254403348098e4a4bca400c62721c608e23ffc49f2b991ff636b855925751fc614c90a90156197406190eb09221b1c72a95f32f160e8c1c0959c8fdb534482541e38446078a1eac39707a90b867fd82e08f6f1edc8da47eb815644da3d8c2990f61079e16581e681f31db407c41418a1e0502395c1db0e55141639085048ebf2d24b65470981561c22187c0ab061d0c460558310861b02ac186430b81560c2a1bfc0ab06fd16fe3af85be8fcf02ac81847cf815648ea3e5c0ab24c91f1e05595d68f8b02ac886476189c21d823e0c7391ac11efe0ec93188f7b02acb0a43d58b160f52170c58b05c11ede7fd934e832f1db40cb47a385a65aea383c72525451c162458f30813b0da404e444d89ca1132335c29911f50e16000866a86f30cacbca42a5a4f65d62055c379015503ae33483848157033c05580eb0f6d02ae15280eb01560bb2177c30707150a960758363054a5f4c3cf42a581d600041b1838b105a46ec84b82ee81d70a9406780ab01d60f3a04cc16501324bf237fc00111fd1846baa87470c221262174c00114dd03ae05583630dfe00043828adb09fa0ba407547058002151c899980115911bfe1b190008b435af479b447b9b3e095479143cf80022b421cec00114cd0dde296926e860f20949ae90dd23be146428b958685db000456e42eb800229a2174c6d70dba20c456442a586c645da055c2e9079e02ac17482a50002033c47e88ff113d0a96152800105d21e8c067836305561c1453342a580020ba43d1824301561c8c0678b510702483c289833502ca0a944ac42e981561c8c00080cf06c60ba4289833505da0bacbaa913323ca0c1c42390a9113e23e423d88e685db0ba4055800106c60ddc1768a6d02be0e2c2ae84f505df44cc56342ed8a8e00041b182ed05de330c27a913315850bbe2a380011986131c27a86e122662a2a176c54700020d8c5348cc309ea13ec37f870685d35ecc055c00101560ba41bb8a9085d7003c008889e854b0a949a5834f05da0bbc17598110e9616841ce8d788f47033c3de42e9819e0ba4000872d0f461ef61bb8a8c85d31cb43d182e305d11ede0008ace8f63124466f40ab81561e7c3d1c0ab0f4613f40008363065203ac8f586d719862b1c2a192788f4702ac1e7c001019e2b3a055c0ab0f6245fa055c0ab0002033c1b18acd14d60f3c3d189ea879f594c41691bb079d1ec63d880ab00020d8c0ec89eb222a0f3e0678acd212e5c4c1e747b181560004067836303c22b3453587a38f462b143358905287613ecb648aae8f470d8c0678acd0a8e60023bbd65110c6216427e964e815702ac171d65110d62d4cacb40ab85c645fc055454b80b2299a171c243019e0d8c05581d916961da41c083291f9e0a6c17140ab8002033c1b18a67065258741c485190a4a209c458854b0eee02ac560438fa3160e3a3d0c46515751d6619590028deb0cac82846cb82963bfa335c327065229fa24ac4953011146e1118d2288831aec3a342df865e22ca067c001019e110428d85530a1a15ec22e94d723f65e2485687690cd6278425c89e313d61c8c0af8a3d01a60b7a335c44106c6057c066917303850b7e291937c819f11042a9850d29ae47ec3a7978906c61b2cc0580cf0972278c33589ee819f1bd406797eb157d033e0678eaf01d20b7c34682a11bfd1bd656b8ab9019e03a434682a113451b2e220850d23f6154cbc483630d9612e4bf589ee8d97110428694d723f60d8c36586f50eb22af237ac3630d963abc1c5882505be4e4a220c51b0a1a535c2a9857b08ba1d3cbc490ad06c61cfc5358a630dea1c8c39b83b32e7619a406884412886213237aca6312be29ba28dc0010aa614342bd845d29ae47ec3a79789215a0d8c28d86f5215a0ca41c78825105221643d08b6913c11e869828bd1154d1bd639f86f50e6d146e25c8a69155a2ae427f80cf0a351bd637a8a628f3f000456c479580022af23bdc00115a91de60008a6c8eeb3ff4aa68da08edf053409d43cf955e0f3c562475ba2322a5a3acc7ab157d1d5e2a8976c8eab0004532473f8002276239bc00114c11cd600089e08e5714349ca470b99f63b241178e888e0f00045458a650e0b057c37046ff879e2982373c38d230a529a370c6432ca61b8450d466b8cd65e7a370c5192c2d1b2e3288ad68d5f11a498245798ea61c6c2bc92388ce703dc6ac454b8a965862328d0e722e1191e6708ce70492338a30fcadb0cee2aea2edc3c30c3d07ee0fd85da8c8b0004556461b8c52454a30ac62f04ca19ca304c00111f9181e0008ad282030404bc24603965a2b0a300c001159917762b483508bb7417c6a083c920b1141628286f10e8905a60b4978283db0e541cb81ec8b6b18bc2da45b787d2010430e916102de) (q (ReplayFast.packedGroup 6 0x32a0adc09d151a056c52e983b0195056e8eb80ca813b06f4548809d037e25a40ad8a9503422a240e484f507fe248a0e4c7532ac659020d0c15b152a02740de8a91037e25a40d093f7019613ecbf28a8683432a5422e80cb151e11ac1968a8714ba10049e090b503920a740dc97c3010a3e141128d3682b702740de8a91037e117406587690e460a8454481a1151e11ac1968a8714ba100428793c103920a743418cb30e0a4b8c491815b064713d42ae929685431da40df896911d623a422f8465150e2a3c287861727364bb49cf867d0cf206bc18f91f9124653648f541bf91d623a41508a8f037e248c84b886b16a647641b1838a8543117406588eb11d21194235832d15122a1c52e855b0802143c9e0971f291610fc33489230c760e8c5d18fdf152906f624b82a1064606f40654497a6720a8454a432d819611942358a89245e2a1a04ec09d152a125c542832d12d20a8454883030642248c5a693fe865b027454a8497150a0da4b92886b16a60e2419681c8892f0a84548956d12d24fd4b9242a185420c8eb2b8a5c85432d44065409d819623ac4748797013a0a8452e81bd2e66563c54842a1813a0a84a04896885432d24a058922813b2a143cb80cb054229740de809d03910a86542871f27e228fc0e441bd83b20c8a06fc5472bb5032e4ee86af151a037c543846d01960a8454240cb837a2a543578a8d01be2a1c27d80cb1522277447588e927ee611c25e8968837b27743578a8d01be2a1c23680cb152223a40de97130542217c54290dd286a297424b8b4a85430c8486841bd81962a4440681bc81bf032c54889dd0a1e0a8442f90dd01be50d452e40df81962a4428781bd076a1e642b388eb11d2059427884a501be5b0a3ccc0cb15221c8c54a871909c21abc54681bd13ba212c52e8863150e13ecb89923510be25a48ef87990ea206a4261486381962a443918a950e4a1c8438c84db037a23ac47482a110be477c8df879d284225a43348a8f2572185c23e86bc8543032c54886af151a06f44ee90970542248c23883a1137e2a3a425c0cb15221c8c54a86af151a277487380cd10be4d1c84b97130ea6248c543971f12d112f6be48a8e8197277406587f314b9032e3578a8d097a032c49186c9a3e2425a25ec6c9152a12f48bf8a5c8d931abcc118a8c8d5f2ecc3578a5d10962a54bd98a910d9224a2425c1bd0d5e2974425850b03b62912425cbb3152224a419492488d5f06f425e8ed5152112f63f989dc88cf1d4c42542a1a7fe5c94b89975f124625a4543971f152106f60de8a9508ce5f04233850d037a2a5454489dd14ba03a415088250d5e47ec54742a193ba2ecc47588e9071a0e2c1b48a8506522a4444f82a127a5119e54489dd151a119caf68a5c88cf2a3454489dd01a2218c5488329097906f654489dd01a219dc4968a8d08ce06f4bae8a5d10be218cbaf8a90925b277433b80d117661d4c5ab81db14ba0d6679e83592e7d218e4ee933d151a034425e918713ba4cf4546892b152a218c5a5492b88ce2f7428b8515220a13348e3486390c64cf45464863a266248c05589dd0a8a2f7454a872326ed12f64ee8467124e0e321ffca8911d2119c22f89dd2d922a1a065c001151a032c5a489690a8e2f6c0e440cb80022a1454685570f6a06a428384fd13ba15ac24f958312d21d8c94787ff01960ffc54484670abe217c431884510b24b2c36b84bd056e458c0bd817908162a1c6db8d4b01e2606a494c9232202248c49480011df524a63f9983300022972493c825105a21148dd95029247000454543d787ae0f9c278491f80021dec1b48a9e92375b9c48d8f6d049a3c8a48dc24504a63f82330c5590cc12466000890091db000447641b594ea29dc53f81b51505239e00088e6922b07bca2249139aa208847d54911993a334c1178c5691fb000452d48fba97a40b2133c2672819204e409901b20461a5c812481390261a6c34c90289027204c80e48f799d236241178dcc91c30cb41978a7e91bf54fc64e48d9993a54e462f48d784ae40aa46ac2d31e05234e36e86e51541234624f855701823002467c24f1f8122d67a8915f1e2522c674c8eff04aa35ca371c6e32fb90506061855702810b3622c95212b790ade2ab86ec83cf397c0f382cd056e38ea456c725265922a606680d114c522960008aa4913700044f548979e0e0862098c4730261224ea119434906311c441848919f26348c1158f10911f1a6c805488b8e421d22443d3a10e9912a666d8ccf095231aa441c2cd1d0521fe8609123004a0d6c15880a8861b0c4409b830c90f31d1c347849d13752026287880890ef1c9428796f890eb3dac828822b1aa10a9633682a4906f144c41b87470e925d9c9cc48739c0a37bc10f8de890e313f42fc92b12dad21be10c952b00ce164439297450e8921b669b977b1e6d21a620c984a90cb491c9bf48618b2a0aca173c6d305cd217610c82170b3a0054159485b9b9e1dc46e948578ea6474c38f88b9244e59da42ac00114fd214e43c8fa690a30acc161484fa9424dba1bace8b05763a320a0c3a122c6050424586f106e9211e00a957a907f02ac88e483b8cee478241bcfd9093a063237ac5f90de920d63b487fe90671a04b5484eb241d125e391920f02ca566405581ab066a4f9c7d19377055e125ca5b93e302a608043808310892f) (ReplayFast.packedGroup 6 0x6040be87112b7a0af419c937f2462000438286e314f10cfe25a833f06fe09e405585050dfe16cc44346ff81561c44a2882bc8cfb1674848450586fe09e413984b501560cfc3a687110cf912d625a833f06fe09e413980ab0a0a424438c44b586fe09e405584b529321abe84882bc896b0dfc13c8273096a0dfc32982790cc6155c055800f057a0d0c3578411056d1abe008876b0b3a48b43578cc08c53078437f8ee0867f004419f85df0c521c9c055800f0b8a3a5c2d6472780220cfc2ef80ab001e171431485ad21821c9c3cc87a922860cf419c87ff0e22484a3ccc011067e177c055800f0b8a18a42d687272eaa004419f85df0156003c2e286290f3216b225ac6d10e310cfe19f84b50f331b441bf827904e61c6679b900305723fca37fc1e1103512d619f859d0b8a18748ad850f11150cfe1bf82790156424415e801106fe02ac0078e150bc209e413987e729325bdc25a973b10ee516480b833f067a1ffc37f4705819e0d8c52d8a831502471453d46ff862a033c1c1856b0002150453d8a7714ea10341b397f68dbb330464e82b919711abe357854119b60b4c64d46af993a0b4c66e467d9e6e400c169902e8cf33b8432dc8d51d3118eea4382b3069d0f567da83d51e4a0b5416990911c7118667b882471ba516e613690ec8b4b521c19c93028b1f35e47da878507aa1e8c16a8e388af30044b3786670b4e18a4be244c189823d646c482571ed91306260858f20c9130612982511b9d128671b8e43049e35721eacdaf1e690cb601e968c8043196c04e400f865a0004476800f00420f54ae888e287ab123400081bb07a90086260832d001e151c010836311da1284000832111c624140af97092dfe5c1427d890d0dae4bb447844c183e207bc1a7800f11da0004b7f890c87ab07bc0f883d5121912362a384fd0af10f561a788e283635d4c260400f801e16a203ccebb1d32091c6b94021801e23b4196800103de07c44848369004224341a7876911c61234b0d402186d24002007c4a10b4a23b4000832d0042003c00e80170ec60f541908387105a46ec84b81b100f116962d288ed00020cb448288e3000207bc0f885b9069e24322dcc32f03de07c40d4973d06c648ca2d2c001065a16940d896571209169619688ed094200043b188f907aa13d4b8441b191da07ac0f886fb1dd606c42d244a191da0cb42508369000207bc0f889010b72238c1a787ab121916e62a380012b5e5fac661838b0332243427a82a10ed223e4069849f2b9a23d2250c4a10b53000448445a583d607c42cfce991dae0b1c78144a18b3e1284000832d121a238c183929711cd167e250800103de07c448088ed121a06a4b9e83631289165e8f496d689431284196800103de07c41a7965711c5128625084bd80022412250c001065a07ac010800f003a07c400b88ed0606056403c9777092f13d42a2845b86c6330a1eac36306ca0f5404e43958452342a196c6090002033c1ca876911da0cb40ed88e308b612360f781f103320d7a22dc15f11da0c8492e443f8d7207ca1cbd80b01390e561ca8609072e000447188ed087e123422d8904891b033c0f581f1065e48a4459445b91da033c0f581f12eee511c37d96f2887f0004b7f8908872f23b40ed832da202033c0f58021001e07c40ac832d1afd0e56000890c83f333bc4cc41e783ce07e21c9c1ef03d657cca33809c84ff09fc789809c865b16ac2cc8715237a1c4a191cb7701390b7e2c894aa8543209441690dd2376601c0e1422b80022a7a0f6c52b2921068e00881ef283104ce1de80db2b6d03b6a638207008a0a0a06fcd211f2208ac7874023a066007e0008a9c8033057c191401180020064008801f0ab22494472401980460e5c00f801101da159c3ae971503325a5400c4023800210fc008801f0ab200641c98b490dda23bc36b82de803f037cac88011803e00042d480df0b2e068c386859f0022241c01186191e42421a011d0ad0659007e19682a1272204cc246401981be000448340118346037c0088023003e006448589070dba01e20d1c001072a07b40d180df121e241c47283fd11fd0e560d18ffb23c6214c0f6c1ed129e1bfa0f6c0110046007c00c800103d9068e0d1832d800223fc01180190022007c0f6c079212e21ac5a980df169e241a0d1c5970b3e03b40d180df03da186406780010eba00441ca89071e420a84864947922aa409a0f6c5552c4904ce08e810303d9037e09980df01da11e4196932b11990cb637f80df01da11e409981ed072a0e4c0008903065a043c0858ef72b2611ac479432d8dfe40842358f4c8267504406f8995000223cc00080df2152243c00080df215204cc37f84fb23620cb221fc001121d0ffe1298f36865b0c6c47242839f6e0a0c04e42a181da0e4c1cb981c81c740447e0824d2055037e07180ed0b4a0e542cf80df0d1216e437f80010659037e1ca851301da159c25082a102ca13c438c94110dfe000406f40e381da0e5400f8019133e116c07190c9285a000447f88c31206463c472432da85a243c461983d1205037e7fd8921121e230c479890b08da13ec06f42a181da214c23b8f7e850b10848d141f3850a07cc04e41c989fa2f7cb2841bf8eba3af20dec30707110686bbc8e9882b7388c3b88e1e813b000404e40cb8422224204ec09d151a056c548850b1e8e)))) (q (q (ReplayFast.packedGroup 6 0x1cce29d852b008a180e026842c85fb0bf417293028ac736d46af82c91ba5123672e8ff3059240ba1c5c55729d21214200948b0cfe159c431884b11a259aa17cc0cd05420e2a0e9c669052905362529771089201d2008c60309720434000891903a62b4cb2b8a6900221ecc56140118002180c08681d315a6595c53484b9002215b448c8f17029a1e8a0e9c2f90c0612e4008810d03a600045a48ac30a8a24b20e9c2f90c060044086800115aa44cc8ee8ac28023180c086822b00020be40088ad30002123456a832f09fa1c6c2b19693231a1ccc1c48ac30ec61ff2008c22b00020be400896ff15a9004617c8603021a32fc000892f23d60e2456183071dd653ac534804b0c0612e448c814f03b2074c0b280111e8124be1158365072d24b600084f5212e0c6c42f8a6923be24c2301c9350002180c1948ad28c07180c17c892d125d24d630182f900024d7c569838d125b0004412882d23be46ec496935315a9180e155800105f224e43018ad48487090c49a4929848624a24c6c2431db91b8e12186e29313090c8924579848615e2076c24301d9198612194ce813b198404e4915922a02720a0c1410139261612192bc916b090c45a4983ae1a027243fc87f0139243e487809c9033206404e486990d20272427c84f01391fc63f8809c8f631ec404e4981848659ba433c24310cd0f7612183dc8b6b090c2da40138486004a264c4c9013925f6121969a8f6b090c3da475f84861d7a4bdc24326cd03e607c809c815302a404e423384660272484c909013925e6738809c895b12b404e47e384861f8a4bbc2431fd12316462809c918f231c04e4973a8f202724b7d273013925b61218d908cd719ac04e496b97fa02724b4c2432ce1259e1218dc292c7090cb674961848648024afce4501392576a41809c92b7090c6eb495984865cb24abd0eb013925561219840860b090c182495384862d623f5c2430fd525461219154929f090ca9a494d8486473a4a5c2432ed118e61218638841f090c10748cd919a02724a4c2432a6d251e121934a9287090c7f749418486530a49ec243298d24ee1218a148bdf090c2f74637848618da329c653013909e613c809c84f709ec04e426f84de0272100c201013909ce139809c84d709ac04e427784ee02721bdc37b0139098e131809c84db09b404e427184e2027213ac275013909a6134809c818b031404e426584ca0272130c2610139096612c809c84bf097c04e425d84ba027211ec23d0139096e12d809c817b02f404e420984860822103c243040d0a6e121829a853b090c14e464d8c9a027214cc2990139197632e809c850f0a1c04e428185020272331c66301390816102809c8407080c04e427d84fa0272333c2430ccd0dfe121837e817302e404e40bf817e027211dc23b0139180e49d822b06420e340008602927700049ec860706520e34301c82526b6180a49cc2f90ea600042a9850d0af61d3c85694d708ba29a4556932115711996332809c926f0004561410d821a12e4bb582aa821b12e408682ab03be24da061c0c3013924de155860709a60004301c7e114d10436155877b0972181c08682f980022b5a086c1df09a6180c2c182eb2e86043417c88b68c0744043014935a6ce1f3ca668557212524ce1b2972a923f0aac115891f06425c241c484c5104a492cb3b831492631c7c00093411e2e2ae2497c001252e29f2496c001212e5c4c561971f155924a608b8866924b3514693824b19d1095e6b982571dfd1b8e87694c7299e1b8a491c00113b5024e04997e6924318d42d6401180224b3a468c01111a124560088914828300440a0487f802221fa0fec01103f9243e008979a921b0044a5b48658022219210ac01104290536008814c909f004442747b380221eca308c0110c210266008809883cb00440f24075802201d2028c01100a1242e00897c4836700440d941478022051a054c011015105ae008816a887b004421e4129802204a20d7c011035d24260088e148ec300443b0490780224aaa32bc0110cad24160089224920700449644901802256720e9c01103a51f0600887c091ff0044887437180220dc224cc011093123e60088d0283d300440f4476580221d9247ac011275123ce008962891df004498b481d80222072476c0112f99120e008848291d70044a3747bf80221efa474c01127712396008904891c7004491648d580222f0a466c0112b7518c60088630918700449bc48b38022448a44fc011113d22be00891f891230044928488b8022466a443c011115d21de008924690eb004490a486380224302429c011218516b600885ac804b0044012484b802212442ab849f2cf511eead696d3049211ea3d1caad15962b4c56b8ab90a8a60923ccc33b06723932393c8750e4e08b41178d3c8e4f48647a746ff8a264e640c681952eaa058c894411f8866047c21546e3872256d221cc01102fe10e2302c4ed09ba4baa0b6c16d062d14161e1861c896b595c52d417d802213a4271806122464354012416d82da181203bc4b50a0a05f41bf8279015601da25ac4b5093e05f41bf82791fce0d0c1a2893710f6330464e82d118d916ce8518e6a86eb16cc4c283748b6738b471782b91c4914160be837f04f25ae225ac17d06fe09e405596b91fce0cfe2e6971a82fb0dfc13c8273015612d419f84db0a26) (q (ReplayFast.packedGroup 6 0x101a41ad019078a4082410cf9f03c6371240cc17f1a19202640482231cb20b147f648099eee0b1472447fd9fce05aa3d8c0f319c91e8e07a87a28ce719cc6fc47a1837a27c203bc65d00ed1c2e0fc816a8dcb05840b5427982d61e140fc42739ed639f416e908683a34bfc1a1833903a101de03b827904e605ac0b082730c770ce480b45bf8e16167e00081bd14b501de03b817b04e63b42279c16b015613ccbb042c79e6e40bc1638ff28aeb3dbc82282c7211915bea878cd889e7326c1638cda80ef05ac1bd8076816b00cc88b883d0fa2000405a44b181560cda223c567088d125e65c8c9d058e33720b0c1611cb9013e0aa804e880705ec2cf41f983f23d0c2019046890341c47af82dd1ced116ebb98e9888070b74733431d837a0c74238846513ed0c76201846906390d76000835c8807033c0de8b1e871331bc63382c518ed0c7606781bd13f50c666388c69058a31e217dc1a102d5095617d8f1f04aa366a17dc249049e361210ac00111c1071e0b583632e2106f60b5832100020d8c0e382fb037a2a0c0b5832105f6071c1b181bd042a0004b958825105a0dec92591bb15ba4a2cb2042fb838e05ac190815f0002033c1b184b115a10be60a78024838f0854000816b019e071c17c8acd2ba20dec56742f9842a0dec1b1962b038e05ac190815f00021e7c2a3970923d65c1427d8ac50dae458c55741c78002071c067816b064208540af837b159e0d8c90885192e0a1b945608389104a43740cc87690ffe5e3455b41c782d60c8410a815f06f60d8c1c4882d2376209492592110a3206642ba82f90156003c1b1816b2e1213cc0af8321098a0c6415381c70ed20004067891f287a119417d87ff06b90bee0558769042a000400787ff0282278a17cc15f02d60c841b18389104a492cb8484c506320a9c27d84f3105a46ec90885190aea47ac10a837b21ba5a7406480010156003c0678ac715525c1436b881d123e119485a8ab4842b05ac190800106c6085417c82fb06fe0c0cb84838923d61314412924b2cee29e217dc36302d60c8410a81bd05f200041bf970923d613ec564971f15650be60b58321042a0d8cb1582f900020d8c0de8ada85f30be41b182152c5605ac190815f03760004b84838909f6209486e969d01922abc41795f085f30d8c10a962b00022b4c18e8363042a05ac19095c305f65c2441284fb21ba0be4b44969c863b0d8c0b5832102be58f217dc363042a58ac0b583210002570c41691bb0f4215d217cc363042a58ac177c001155d0b8e64b8c9900ce3c2a10ac21506fe00040678ad105c64be43ae856902d60c840af8001019e0d8c566871d1266586c41288290332492c42c8319054e0d8431c971500f62b02171c16b0642057c0dd8001019e0d8c1c1833d0ec60ce419d8e2912662adc41290dd24965a741718acd0e3a0c741448ca109850b8e055800f0a261c8c9ce85bf0d061a1447f888b29ca2bca10ac71f02d60c84ae7416b8156033c0b5801e838f06bc40e416b800202ac17c8aa30a8e125c0b58a97038e22941b191630dae47020e3c001015605ac54b82e315420bbc17c8497093e06a41bf856b001e033c1c087230f5a120441a9163028208543788b4b2c0e20240e3863a82d702ac0b5822b05c6000455082ef05f22a8c24b8547035215ac2b7885f108a0bec552876907021c8c3d68669093e155c3ff85412cb62a6217dc0ab02d608ac00082f91546151c201856e82d7000405582f905de0b8c55097b3114a125c0d4837f001e197446a816b0156000454c82f915461d4c2a38a9709f6117ca2b42f985de0b8c05580011542067424b42ef81561ec4000836305f20bbc55242f9800202ac17d8aa306fe1ec41718aa1001e0d8c17c89df08b613d427d8a9b02822a5a22dc0ab00020bec551854708b50bee05582e300022a841b183031eae2a6a171c2fb015600041718aa285f702ac1b182fb2fa6229217dc0ab065200041b182fb23d62a6a17dc7fd01560e0419484fd00020d8c17d822b0b2e604c4ef47fd86c60ca43d884fd28751fc684b8a9a892f125c00080ab15351ec6055800114bd1e8e6fc80f11b4d1cce4a58fa2832f065c4b344ad8002035400884ad0cd260841b3466b8ba22622256c0d5035207640b281cf01ba59fa214d097080751dc42f435d86ba2adc2308aaa86bb11ac2328aa685fb23bc0e7423380020d9a0a8c905036d0356c0780d5046619743f181510ab60bf41bf810f08525b6a17ec1510466108c214864b0cba17442ad852b01ba1244104894f015604bc35b86ad06b908ce11982fd020620e441042fd846620e42488233085e0414361894712e108ce06a80d903d6255c026802502a2155c87d85d701860a642ad80dd220e02ac17e87a3050608cc3f8829909221ec472a971c84674bd425686351209054620187331032255c29d9107107e0df40e581510cd608ca399c403001a180c24888390dee10bc2e581050d8d180e2e886f70cb9100e06e80d501b212440f58025120e180c026803f0e66100c4ab842f0fc6196449e80ab10961ff435b835d86ba25043d3435d87ee00044688ab1154e2acc1b6835c91a30004bfe836f06da1e5433b8adc8ffb12440f580d9120e0354012804d12ae1ff4217484b8d5a5b6a3fec93d015603543f196da8f470c24a3193028c0707ac01289070c05) (ReplayFast.packedGroup 6 0x5bfc9fb9339003e13d44f5913313c901ae000816b0ac205ac00083210e3e1d8c0de873f03520d8c3cb8945070e004441291df0f3a4d0433485bb13c50126126804900d6045c73284aa80d7012402284a92992287c178806a8093093424f90fb27e609bc02484a90c46532226ac11b043910d6000873715662e8c555406b84da01140f585390a6e129426f84e30f9e0d7c26a8435012a164c012894f12a201aa254c4a90f8a09b433082e5008a1bdc2c984d58a7214dc397835e89531354254893d04dd135629c853701560b94254861506bd12a6293849f049a43eca56424d9966093441c85350a4e58142dc8d0513060a8a1c4d1ad0e990936254824d0cc2093425485350a4e24f4219424d89520e24244848b0a6a149c1268433015608742e884d5194218bc4bb424d8712108405584a90912122c10e95490499135662d824b194d12a629a8527095210cc1378cb289530e2424481eb0a6e127c25284df09c6149c26a804504f6243c13b807f07f2153485e9751041a1e4cc088cc50952336c66a8771165a2b1a2a6c26304ee14e429b849f094a54c4a6243898a6a137c29384d5085610b41fa83f3129209ea0a5c14b0a9a1744aa18c74829731bc35a816b0f9e0dfc1c48c6706820b740a58c8b0f0a321a35ac8b7112a1ad463f48b78f1a15362a6814b190d2256a258ca09117000456d4861993632742a0430da012094479742c386220c3409b82c3003d1fc61878d7f003d1ede3a1956e8b9b055cac543178b9a4f2489d431186220c5c00f46a38d463b923c6cc8718de094c63f475baab24ef450044dd89b2137403546b5848a31ba024c5d100921bda351d8451d6a35b4122919d1d2110fe21f86768a3f144c6b140c781de031a103c2070412003443045198fc6002cb9a44cba022235c6d8448599f2091467a422b81da19da0e9c6bb0d6a0a1a0b4c22f1935008e1c68825105a477c8dd945f23a500867768eff04a63a6200fc001003e277c0108a5f02be571c1938a72803f00040108a5f00462a842699657003d008e00081690456008c00780210e46203454c8a5f01a6074c54b89031546232454e8a7305424a5a0e9c1690456008c3b480010042297c4648a9d08be13ecb5641698002074c54e80ef0042297c0b4800103a65dac54e41d38002074c4358b53252e29ca0e9c00f212e1fa43ad8a9a82d32a8445b84d2804700040108a5f154a05a4115802303a62a5c235866d1195074e010802302d208ac0008aa514be074c4ef96b12891074e011800103a6217c3f8800f2d91074e0108169045600045528a5f09965abcac280c921662a62011c02302d208ac00089df0042297c4498aa482d300040b493d1153905a60008aa50042297c0b480cd13be034c54c84850192074c42f95850cd2115a0e9c00f212e0e2c54d41698042000452f800f02d6132c42f909702d22a6c5518895154252fc28c85172c4607020b4d64126a6131c997402182d208ac010816b23b10086000802103a62a8c2898169045615ac0b5897f10de3e6c28f8f8483a700045508aa311162a740e98a9b11a607220e9c021001e1eca010c00113be074c000888b153a05a4115800f02d61edc552896d004207a43c68a9b0dae153c27a86a3154125b60008aa30a8e2f6c53947b78002222c54e81690456003c0b5871f12562a643db8aa3246a06a427a88d51535222e0b493d10455074e0008169045605ac0e991d91545074e0b5836d12d905a600081d313be05a48198a9c82d300040e989df02d22d4455241698002074c4ef81d902ca003ca1088bb117a21248dd81691532119498893ff01922a6c38b875bad922a5a0e9c0010eb62a7423881d3154a60f4c2394211256150c27d88bb15322a5c3ea88892689074e000875b153a0bdc55097a700022a7423880ef02d62a8cb9283811f462d2c42f90af046e032440381d281d72d2c907823701d5207e9ce92a1115a1a0c445475b8002076c286875b22fe2a923adc001284222ec4248a4515322ea43ad416982ca00040ec951b103e2a7454b93e1001e0004b8989df01ba11e420081cf02d2522ca57802492e3117cb5f8f3c8a3b057c28e43d388de0f4a4b2c4692b41007e0ef801e8e2f118438b47058fd601da326c1ef0e0903e632680f8826701f409941bf8ab206fa4abcd790501209e413800e8f8f1f1c007494b83e21b442d647b98eba460c2a7881d27361c8c94f4371801e0dc2370c36d0dc102a6a5080a88ec3139c3b0436786ce004233bd6db04f91586b7f89ec86b3034c33b83588a3f0db414c451d8ac2147c28e90a48ac3158438f87b924890a1e7a88286928f14acb94494180022a9a126cca1194e093465849398446347a49ac001156124ce6498ca704a632c2498cd451aae1dc46a9492f9b4237d40798ff88f63016c0d146738ce6352c3d88cec916f077c4ef47a3a492259445b46738f4619ca0d9c33503652486459835e8e0b177c49044b5800229ec25a8a7e8b1f048408a858e832f0d1c0cb45b78b9216da02ac0010e0900ae02a802a925b3f6424e8192923f048408a828091c301dc055800f119a0094140810f014523467358d6b300520060468800914b31c463e82b918f1206e40d8ee0909705ac0678acf2dfe2b42410cf5f104241ba41fc5130e8920f60c2845a903321dcb9d47a1903226ea203c7a101d2))) (q (ReplayFast.packedGroup 6 0x71e0e3829b06f60dd4055819d093a144c1068d632a461ff401e932502f205bc1b1856b102a10320e3c0ab033a12740b583c106f6398c0bc81c6878302ac0ce849d02d63f9c10680ab033a003c1e091e509121f021e0c0ab007a4c940bc816f0a2608346b19523033a12741ba86d7010e016c98883c1089621e402a43c1914a05aa1bac20d033a144c055800f02d6033c391854f273e23b43b288eb0d024e0433081e101d220dc1ba83c11d8d08360ce80cf0a2608347de8fd905460f521f5c0cb08190f5638c816a841b08341bd80ab033a12741b187fd07820a8c166840c878300f40b7819d015615a439194fb0b8e5d14225420d82d60a6c4a141c782d6398c1bf87850d690676106819d038e05ac173c403057908360ce81c70e1506760ce883f0e8e0b9c1e0419d833a0ce49a880ab2dea0dfc03b8513041a00441e090910b2a16742d187210c3a1d240bd817125c61a2c4ba8c9107d50f060b581c706721202106c19d06720d0c0e3837f0a26033c30b863b05321aec10683d503c2059499384bf0782064a25fc0ab001e39940c2805b0c22039a1ead2fd040d0f0639e831f033a0dfc31d8299041a02ac19c93512dea0d141a181c706c6081c2b58165264e1edc22680011096155c428420d8156217419c8343038e144c84887210e9205ec0bf92fd2d42167a103c16b019e078422d41c7833a081c19c935101565bd41bf826104d6441c3e280770a260f5407781c72ece53cc106946b097e0034159859d0e421d2418f84670d26185c1ee856b02ca1edc1e0862d0d85123606791a0838f0674103833926a202ac88385130e8e20fc18f82e7097e071c233c3630002004442887a8838f02ac88385130e8e081c41f82e7097e13bc1ea80ef033a0ce49a8837f04c209ac3e2807702d61a4c363845d07ba000499380c9296a212c1b58467124e071a1eec0cf03c25d221eac19d06fe01dc3e280ab220e09ac130830c840f06741bf826b0156081ca79874702f63b42186d02b1b6240641158fc0840f06741bf826b040d08ae019808d293a5e4a103c48d02d50676055819d06f6081c1ee87c502d602ac49e897d045506769d1816b06f606740fa829d1e6d0676186831f0b3e033c2c48363033a00048f58a78861b144c055816b2eaa1d1c8c98721061a53cc357430d82d602ac9d881932ece38f41a082b306f6163c00d830d05360f52465c1791035232603581cb28d50ab61568024911f223c80448b7861e003a456c2f1274d22560008a8083c731cc6428c7103c63162433c2211f51079e0fa81e690a347ac5d64467950229e42338a828eab06f4000816b06c6251453742e982d6033c00081bd073a29ac17496910ea91ea60b580cf06c6251456846ed8dda365a3c9c0ab0dda067a3b3c51302ca24b23adc68d20fd1bf614c86c68def046c36546f3835a424c2a080a108f51bc624f96d0898705ac36e8cd7193a0d0465142f9a98a04d4261941c842b08540b5415582aa0be2375c0ab026e0ce4ad887a88893088469d43c180ca0fac22483c080d7000403546b5a1fe55fc4bd42d38ad605ac06781e1191a31c41698c7c865b0a6c08d86ea82675a7c1da847f001e0cb409980248cc306f439f41c9819e00040de8a6b073a07243bc464780022b12311c2110b3d18661d088da8b770d9400f42558a82218416e8c6a84570954115409f804a027c86c406b80d627ba2dcd02b205a1a5c81045b583c63aa22c6d6b902d516260008a7a832f1d8c19d8341032d15e64b986650721158e0078024872b07ac0f7827e87130e541c445618c323f92186c4ef09b6219c4bd819286170c346d3417582ea0c2c00f45559bce03cc6b9454d9b9a36241118d8c85870cdc1618851003d111e00f8e6b02e9103e43b87a6881b0004540917715050e561ca8f9d0442351a1cac22f12710c063a683010e890e261c48f5a845308a474243899e1608a4688436b80022af4b7f8abe861327b41c389ee8367144c0d942c984a23172142cf6b1e2208a468b42558ac6093c8459043059239fa115cfc51c9e0b247f241e78456079c12a824f072a3c1213ecf6f1fc6091c6e8422b9e1a3d941148d1283cf36146ba82290c8d06fe8a1871482eb079c72f4073a7a25dac151855300e5050ebb3838880e706fc28580cf0af632cc039827f050e15a49a8840f06a101cebd7850b0e4601cc3a68cb30af6432c0a18175088d050e2b0850b0e4601cc3a682ff037e08ac9e891431e1101ce13e85610baa15343a0850b0af606fc11593d10e46033c7849843118a1674485912b028601cc858427d8ac21d042a685d50de6033c28581bf0af60c2413e96450b5909f62cd8767121616243268283008a120c0c9422b819e0daa0dfced5037e142c14241bf8a16154c2bd8555019e08ac0df827d081a17749a841bf8ed2154c0df850b0e461d349e8939b23524d520dfc56105fe033c2bc81bf0de23c222bcc50b0ac20bfc115872329ca15349e880cf09925bdc329859d0d16242a2aac02f0a1615842a6858d115a1c8ca72822b0cca0cd4ba2422b8a161c8ca72856127a2033c2b485790aaa1bf4142822b0b6a146462d8ca704a2324a221c8490885158685692c127a2142c3b4939b23524a4c889454d83de07ac28580cf0a9a0e4c142827e8a9b142c7a393d1054512ae1b4875a8953016c01243878002) (q (ReplayFast.packedGroup 6 0xde1bf8077123e3522016ce6b02c635ac28988d1123e064a00dc19d015600ac00a80cf00361d040f088d080370674055802b06724d447358163001a5bd46b580150a26033c0f088d1031e1cec42392e300360044648831d005a3bda00dc0ab00562174349837f00ee067436b80ab00560ce49a8801500aa39ac00695e706820d14b7a8343003609c464f81348037033c00a81e106fe0674055802b1cd60034af3872d03c60674055802b002a033c0f088d10e7639ac0b196f50a2635ac0c7884706fe01dc1a083d707b900560ce802b0a2602ac007856b02ca00dc05f80b31ad639acb7a83390b665ecc00a801b001a1694972837f00ee040c39d8741030a01d40999771029a114435e4135850224fc363413386c60a8c436840c820702cc0ce80ab00560ce42898e6b1ad65ecc05f816b019e3ef442381032e36174c099832108cd04ce46d87d2820705940ce856b015600acb7a8e6b0a261c1c00a86d1001e051a059c0b3017f00ac0ce80ab03b2074446840b3833a02ac0158037009f1e140558e6b06f60d0414d896312ad00deb16913d0ecd00ae055819d016617541048261093a3f64a5c87c50056013c289837b006e02fc24681652f6623240c740bf86c206a424640378a561b3c01b40b382d602fc0d080b302d602fc0ce804f0e820dec28980ab2c0621bc01580cf06c606140f081032f66103205fc0b306f6013c09980bf0d2605ec74c8d73033a1d0428980ab0e5a324477e886f0b6902fe02780bf02f600ac0b582a302c1040e0b582851a36040c16282231cf902fe01582a305f604cc0598077050200ac0ce804f0e8205fc05f81351a1a0cec918859e826b144c055837b10dd04ce059819d009e1d04138813502de04cc0bf85be82df04d40598271033a013c3a0873b0a2602ac2b5837b2f6621bc1b1840d0ad602ac007816b1a1a1e8401d88e526062024bf38c93034e427c0124135809e05ec099c0b304e21b92059c02b009e04cc0bd80b2826706741bf878500560a6c87f819d06fe1e14015829b02d655fc4bd81a0817f15ac2b38c53080d02ce14d86e4805b49ac016402b815603bc0ce802b0f8a441c2ea82092972098403b830c8057144c055800f005607f40598383207a05aa059c04f015600ac007851319fe067405f81fd0e8202ca081cd1b058a392c1178cf2817f144c055800f005607f405f819d009e1cec24e808100fa05dc459813b08720dfc03b88cd0476255c14c810b01465ce429a852f0a7610241b096d50f4e0e0a015c0bf009e05fc0ce8fd90e821cec289802b19fe4e04059c59f0c460a14691822f1f5500ae1bf817102fe05ec0ce8fd90e82144c015819d0dae01540bf817b1fb21d0428980ab122221bcb50402b80ee03bcc09980f1e2e204419d80b30d1a00041b38f6f1f6235548448a19005502ce14c80b312ad02fe055800f033a02fc2a7804f0a260decc21813303fa040c0b581f5070608441714133815606741bd9843001e153c3c287410df605ac0bf81712dc6085c08187a1026606a4c0994650676079a099c3830711040e055800f033a033c2c4854f0df6167c78b8231000229d45418a7914ee13ec38f854508be20ea05fc19d0f021e143c386fb009e1d04055800f017e00441bd984302065b8c1ba829d042e1f3ca6280430f4204d40f2856f0d1a24fc409410382d60a740b040bf833a1bbc37c804f0e76144c055800f0ad24e7497c88ff0f0a1e1c055800f067a0cec1bd9843053a255c7d980bf2daa059c0b18906817f255c0b587cf046a0b14649404f833a144c055800f02d6071c2b4872329f6171c47c87692e760cf419d91a9009e1bec3c38785103e0dec2a792e730860a742528957298a1e62027c16f038e1c8ca7d80ab001e06742e388f906fe25ac0b781c7033a1c8ca7d85c701561da48d485130c3a48ac02791070c0a24b2027c1c70e4653ec0ce85c702de1da48d4922b0c3a0dfc03b80ab001e23e419d973b009e255c05f820d020608fc4d08654809f071c39194fb033a171c0b78769235248ac30e837f04e20ae409983a7009d04ce0b782b9001a071c39194fb0ed246a40ce85c70c3a02ac44b973b0a2605ac0df81331fcd0ae60e3872329f606742e3816f0ed246a4915861d06fe02acb9d820d021e08fc85a81be847f071c39194fb0ed246a4055800f033a171c47c833b067a5cec2b4816f0c66221ca8c852911c1083605590bb0dfe18120e3c16f033a1b5c44b81c7041a0dec130825b0676604c22c8054841b08340e3889702de067428980ab047e1d9ca5c8c14847f01dc055800f02d60a043fe87bf0b3e032c48f881a841b071c061816e838f05bc0ce851302d602acc21837f0df61e1c3c286f90dde0ae40e3823f05761f3c10642bb865a393211fc0ab001e099c0cb823f09c612943e788910325071e0ce80ab3086071a15cc19d02de0dfc3c280ab30860dd415c863914e10ae6289816f01560674c21837f0f0a003c0b589571afa35ec15d82b909421efc1c18d8086eb0a742d0420d8a2602ac00794c502c604d4383843c838f1b740b5416f8a2608346b18219038e0674067851302de3ef47ec837506c60faa0e3c19d019e144c0b78fbd1fb205ac05586fb0f0a0deca66829b12f60c843ba416f8156067424e8513041a358ca9187fd007a4c940bc816f02d6071c2cf88a51029) (ReplayFast.packedGroup 6 0x40068091023e05acae191eb105a191c8dd875f2e2611ec557878522c5024e04c806b022a01ec1bf8363000205ac19784fd2b8647ac2cb882d002246ecb898093159224ec559409380f60d8cbe9407b822a0dfc3b18093019e07840d4809900020034a8b8091023e05ac3008ad1065e570c38d882910b201ec560875f0a0e5c5423d8785082252ca08ac37b013200040b5832110960d8c04c800d022a0d8c04c814b2fa60bb20a5c363071d045644590010f3d02e62f395f88133024c06781e1012f1da40b28007023e0d3c9c086eb09b605340c940938122001c08f8d731d76342404b80f11bce024c03c8e9900ee3bfcbc988050ff247bc2ff96a122923bf2049ced1012609aa04bc06b22fe1982049c29b1da1024604987c501220034003816b191e324404b93b7031a2be40d0831f03a24bfc19c84f1033a141c1744097812e324408f81e30d95024e3e280910126025e1388ed081271f1404880ab06fe258c0a5876315e61054213928f056e53141034091812209c4006809302f6085480140938122024c06781e12a2e00340558097093e155cac5841b08260dec0d496430a81025e055837b0e21024e0488271001a024c0a6800702d656f410a889519962152049c37b0123545c06781e102d602ac1bf81a90ec6156c121809103f21e2c15384152ec21e22048d517019e07840d4800d033626f40d34007822a05e40df814d02d619e40df814d012e04540bc816b019e001c0fa8628800f001c08a8179013202440494099822a05e4055800f0302053404c833d000e04540bc80ab001e003404b87cf2fce016c0aa87110f020be204bc007022a05e404b81bf007605340b580ab01720dc409b881a822b045404b814d000e09c48014115837e001c04b82711e6e001c04b827102d60b4472e4097837e001c0a6816b0156082408a81a7022e0dfc49484c3035a1d8c04b960f0ab6090c43082d118d5045600381e7022e045476841e7837e001c0a681e706fe078c3c282d283cf06fc0a681e702d508260df8007029a047c0b58cc11f923d3c12490532006045c0f181e78e0a5ae20f1c0ab06fe1e0c12141bf8156001ca2a87cb04ee25a40a6816b12860dfc1a28af2800f053400380ab03ce00fcaf38dd303c606fa0f3c007029a36ec0b58d8905a2357c0f1c1791ae5069e08f8bcc816b00ec04884a88163045c14d40a7823e36ac0d34007829a02d40b5800711963f9a003c0b106f6001c0f1800d0da205e40558087aeb61c42003c1e30162021c05380b50156033c0f38209007a04dc8948159000e129c77e8ef31d3208b49f24209a9de05aa0fac16b1ad653ba0f3c1e3015639ac6b585a483c702d40b581e302fe20f20f1c0b502d65ae40bc8678838f047c2b040b1814a02d408f8dab014e0a6a043c0a7016a029408f8087053636aa043c0a7016a029408f80770502021c35882a2810f029c058805b038e01041f48086838f047c0528077016a0a040e386bb03c5071e08f80a500ee02d414080a7054502c608f80b12a3e079c0e38fe3051e3dd20f3c11f1be638841458dee838f047c0528077016a0a0405382a30d761a4c0e3828d20fd071e313828d1ede16f48798444816301dc08f8fe121120a3470f40a7816202d4052811f014e36ac12381211d31029e05880a7016a029408f80770502042c70f828d2112544c1448fae834f01dc14040b1814e02d4052811f1fc201dc6d5812100f1029e05a80a5023e18f44ab847b0216049414c81a7014e3c8c6f98fdb0b7a192422287d10f7617047f195131eea088c7ee85c907d2444a053c08d016a047c052863d08f6029c05a811f014a18f423d891f01de02c40188e98834f02d408f80a50c7a255c085847b123e069c08f80a50c7a11ec077822b1d75069e08f8fd51c220a3414490752a263e8205ac1e7011a02ac883803f2bce02943e581a703ea05e40c29003038e40bc05a8e5c83fb061480141f58f963b420f3c11f015600fcaf38fe50f9605ac75d8179030a393c16a900283c701dc052842e834f02ac10781a6838f05ac83b82d51cf106fe0b591451abd069e08f902b119e36c20cdc0ab0f0a1f9c18b41978aea05aa08fc0ab001a0cdc08f834104c2096c1ea414d801a12c20a3c14d204d04a60b58cdd10c20b74636411f823e1fac0cd411f83360d241a380ab0c72047c4aa85d5001609042d1800d0e1e1c4c3c384d71309047e31c8349068e0cec1a081970156003c0b5837f0f0e003426b81470e5e164c2cd85a329121bc409491b7218e047c08d84b70631051e1bf800d0f0e18e41a48347068202ac46c971529120904a66816b2c06051c379419783361fac0cd83050b42066c0cb80ab001a5224133419786fe127c3c38cb5032d066e0cd826106fe02ac0cd826106921464579419da76e4dfa0cdc34102d605be17381f882c318d4432414da0561a54816414782d604d665b8c9b058a31aa099ce7f1d021a5473e4103853a09ba05fc4db278502ce70981f71de90156a3681fe809f000414940378c5e199a016c251050900ae2fa85ac8037415416d8e6e802b1634188400d8056067428980ab1ad639ac1a08339001a058caf380150f0a013c1bd8fb90336360200ac19d015600ac735800d2bce0ce49a88163068235ac00a86d70a26006c1bf805500ee00b43a08037031e257437e87550021))))) (q (q (q (ReplayFast.packedGroup 6 0x91453f8a8313b60c548df88bf16a65c0400f88bb0faa142cbf6815311fa3abc5228a7682a70cd447396370e565d0c0a9806d121a259453b424595020ca41228a83258a46fa122ca81048a0afebe08a5a848b01643f981df13b500fe69a8244807700ec01f82868503252c147426b98d20b5c63841f583ea09aa09ec13d01d907d616e815483930da449a41af850207d41e381e48037006c1678882827b0b6416b8e8281db3dc40e482db1c8d03a69a897af01d2144c391800f027a1d1440e86a9069609c4076832c827b04f407481e6827b003c28987b90b76007c039880d2f6603a49a881af027a0d240f082be827b0d2ca31833f04e103a600785130f721c8c039801f11da1d143a6880d2f5e06bcbd9813d0b760a640f080e909560afc6b594631baa0b5c6ec413d8d5a04f414c82c183c2052a09ec98d02790afe07484ab1bbe0b0415f8dd51fb237621eec66d071a1f0c41685171c15008608d802087af08fc881845687ab0604a8585d5066e01dc01b862f0ab61dfc659896682c322741c08161042d0f060fb8454874f43140f9420d841a0e3a1cac76306ad0e4e1288f6a871f079c1ff902a84ef1d1c3a68725115d07ee0cd81590d2a09da003c00703f50e2600383f086ff001c447437b800e10fa1bac0070729073600381cc82eb001c0ba4373800e24ca1b8c007088d0b0e00382c286df001c2bc4367800e1fc20e9c00703a50d8e003878c86c3001c498435f800e1a8a1aec007128d0d6e003892086af001c940434f800e0dba1a6c00712490d26003896e82db001c0b640ed800e03b21a3c00707250276003809c868b001c45a4343800e21fa1a0c00710d10cf6003884e8677001c3f640b7800e02da19cc007099102a600380a8866f001cb6d432d800e231218ec0071ca10c6600395e0862f001c4af4283800e0a0a188c00727cd0c360038f6683d3001c0f4430b800e381a184c0072eed0a1e0038286860b001c8ec42fb800e545217cc0071f850ba600396b685cf001ca5042e3800e555a16ac0071cd10b4e003945285a3001c78a42c7800e3672162c0071b050aee00394968573001ca0b42b7800e19da147c00710a50a26003878e8503001c82e427f800e401a13ec0070f2109e6003900e84ef001c83341f3800e07ca138c00704fd09ae0038e7484cf001c6624261800e320212dc00706b50956003905e8497001c8054249800e3dea123c007201109160038d2a8487001c1af4241800e0d5a11ac0071fe908c60038dc083cb001c8304159800e418a0aac00720d1053600390568297001c77641179fb6092c6e440c1846a290400383971e66052c1188241072e030448c8155000e36642108427022e046c1fb94710c120534235800111e1055606082412c110306003814b0462193c12082352a160e5c2ad87630f1e23cc6cc81590842105421381e50182045c08d913b029a4a3ca3888b3077e090c8a791a902aa00441fa835c8487001c0a694df07ee0d74000860709a60d32118c007048209fc0f9839709aa001c1184241800e0e5c32c891a847f1004b7741e58182538426f81e4846b007c1cb8365004d052e003814b072e246c32c821c846336e41cb415982b232820a5c14b072d009e0038026845b046c115c0071b31085e0038fa283e307c445b41b5800206d210ad7210b59083e1f494e72dd21882106c00730a5082600398530cb9081e7ee824b1b9907e68109019078e34da071c00709961b6c07141f5800e35120f3c0072021078e00385011eb107460038f9a8393001c7ac4051870201420cec007047a06749f341c7a6f6529a0dfc30913cd06f60008aaa834f0f0c3be419d8b8e252a0cdc00720c9065e0038732821b001ca17404f800227bc9e8856d021a076c027819b117621242bf8196833700044fc937113da46f44f541978a1a154c52291190b02278c1b987348303001c6de416b800e0c2a0acc007193609146624155820a045c26e414d800e3d8c83082451fb5052e0038f32827b001c48d85ef098104a600396c4823f001c77240cf82ce427c0c940ab800e038a010c0070041029e003891a812f001c6dc4091800e130203dc00710a60d5c0d4838280ef001c265406b8a0e46dc241400d9a9e219c7b44007801a04f4048806b000e07640a6818c801b00340008097014e024403d816b06f601dc03580ab001e1eccc098f170e220ce4067866906ce0a6435f94f3058d033e03d806b019e09ac14c868d032d033e048806b02d612b416340a7812201ac0ec8e34812f025c048c00d00f60dec000809102d606f43bc86df039102460de8a6a80f70dfc3b1816b0156156c03d809128aa10543c280a704f20d0c094913b04aa336a053c07b0122109c1bf87850156515403580c10ab61d8c0b587cf0f261bb424b913a812301ac03d837f0ec6047c0558af312d2024204cc8ef2621024637b81a680f70dfc3b1806b023e05ac055807b08f61e1432c8091019e029c15e86eb0131045615b8158814f02ac035837f0122033c08f807b08f61964327865f014d033e2ad8763001e19d4025932503c9029e1bf811f08f61e1446f80a70156003c04c881910ee13cca1385e90305026608f801101271a34119827c812301ec1bf811f08f61e140e3816b029a59f203dc37f0ab602ac371406b82d60c84049809900d6045403d837f06c6) (q (ReplayFast.packedGroup 6 0x121c02c815f038d075630f8adb06b214940ea41bbb012084c05980d3037610dcb724213837a0004234846113d6125402c40bf81921aaa059c001016629ac21b861f0cd22272059c00114d602cc19680bf067e181a05fc0bf09160004109845d0c02226c2ad892b2e9a0c6456d4213817e180421b879f067e181c109888b2de222f424591bb2e9e226a19fc489017d084e3498212865b02cc300800114d610dc25e832d0c0e11943ad907f05be058218ccb550c7a0c62196c00114d602cc05f856b097a034418ac6470c020b8684b824590d62d4c0eed297028103ee32380d1ad920b8205fc60100b203a422f84fb111625c47e5855e81670004535831527a2181c05981dd017e118488c8058817f02cc0ee843709262bf2059c6070ad610dc00089eb01a211a4196884d108a1f6444280bf01d202ca05fc55308d2034421b850916aa1a944b280fb0c7a17cc03680a507f602fc192824509da137cb6a432d800227ac068982b05dd02ce346901f016641aa18ac001062a123c4f580d130560c8e2438058862b4f4442488bb108a221422e800114d6181c24789eb090e016407483b315b644145aa89f90ea218f41ab8ad883ab034c1ac891703aa14843f784cd08850c0e2398ef6848b154c284848707f6384c192824485df42b402c42dd80022aea167c40127820162154c9bb02810a9e8668140838f071c3fb429599d637841e48de283d31d74455800f03d107261c082e70391084e48e821683930c441c082a912a64b841098978837b4f4430340e981d203ae18882a7169e20949258379028103a6bd980592f822d440008217046e0e04566889b16965c4c064885f100e2ba202cc2dd01d219141818737052a1cd416e81bd08e201640008ab305ee0bbc39182cf1562151cb928ea710be07241b68807003e03ac4634303852a1cd416e81bd08e2000418182ef059e5794558430385ba0a5439a82f703790b7616e805900022acc03982ef052a0cfa16ec05900022accbe08736852b01640008ab316a21cdc14a82ef00e606f416e801f22662aa400cc01902810b7602c800115662d4439b876905ba0a541778073037a0724b84961b1c5213d40cc89410ffe2aa216ec29505de0b3e000805915660b3cbd38736859f000402c8ab306062aa403981bd212e21ac5a9885f21ba23c4bc6838d12820c7c289881e852b0a5439b983b2d310a5602c800116a22aca02cc05905ba2eac18a801f00b20b740de829505de0cb439b82cf060e156437d83230f6a196cae1432d800203a455682dd03525f9c06482a502810c5600088f100b22d2455483150e3e0cb40de829501d213d42a282ef155a275c4188734865b0c543f08058862b01645a482dd17560b3e0008aa90f2e03a421a866d15590166196893500022ab402c82cf037a0c5400f913308522aa218ac2cf037a072418a42cf80020cb4556893502820a9419380c910ae5d0c39b4059926a0b74177829500b20b3a196d3d101d10b7619681db065a077c39a87370002224c16e433f8fe61cd2196c32d00021e5c14a80e905de2ab4336833f086a2aa4899801f06ca072437d8322867f00040748aad052a0bbc0de81d90e6a0f74c1e83210a8e151400f8ab1095e2aa2196c001065a0c14556833f037a15c481a84c50a2e330a19fc001065a0c14556833f13c20774bf58736867f076c19f432d80020c540de832d05b90cfe3288736865b00043d58ab0862b000455887530ada03a481a8aac85bb4f4455642d989be14d46418cc9078232aa074c001060a2ac414a82ef05b2007c07496ff15650b6614a82ef000223c40da8001052a0bbc16c913315510b660de830500022ac48ee8ab2852b06f4b2b82d90e6e2d4400082d90e6e085c11b8381037a2d2c0648b4f104a20b440391bb052a594433492e115610b6600081bd30462aca167c001059e1cdc55497c102ca076c28680010f462aca167c5510e9e1cda15fc4fb00025c4cb2089ec82bb06ec0f0965482a700040a989ed2bda1e520a9c797070e57b41b59133003d050600081411506054c2c4815d304629fa0aec00102822a0c0a9858902ba2a049fb96ff09ea007c8998a7882bb00040a08a8302a616241828315284222f48dd90970fd229d4b8f8a788283054c15f83150002162447382cf02ba23f40af82d909ea13ec53c8a7506062a042a386e1231e05044ed42d9859e00040a98589057e0c540ae88fd0a26057c4738b8d2dda552c4ed8a77063e0c8440f801f1502590442f90dd2d3a0324b6682d58e461a0c34288af2ea9057616782bf0e46483c10b81a9070215a40b2851316a2075c151867102b90b3e167815309690b3e0008a7f057e0c540a98589070a47445a88922857f04340a9858900022a042a388e7036a5a8c53f41b5913e03a20a9c00102a64f4415f8a7f036a2a0c19c82d5215a346414e9026836b143481989db27a20c542b681b52a8a3abca6b8a76836b4f4418a850d0f2e0afc88c8a4503690afe9e8831502a615b4039850b237a3b545418f4714ee276c757954482a74f4415f81531d3e0b3a15fc2bf00e629fcc1d87f313b50b3e5418a7702a62a043a9848f0aa616040ee835911f909161cd844c82a70c544ed8a8115061d4c2b68245237e29fc45f8b532e02007c3ab8a7902a65514757934714ee032485a8a7509ee4d2428e41539502) (ReplayFast.packedGroup 6 0x1de4083c7f3016503462b685690b52041c07781e101d206fc56a81b501662d3c41691bb212e034456341bf820e11c40df87950393560449381dc837f0bdc05987230ada03bc0f080e902ca577c1708ac6820f15a42d4804f03b21de4b2b80b3036a1c8c3bd80d30f2a0064083805921a20c9c0a04107afb611fc1da952b0282041c16c832725123e3200cc5a908d60164b648019158d05369e88ad4823716ec0134117846a08dc125410584a23cb2076c0ed027a07d206ac51100b102c62d68863037d00ae457890500550246173834280f3264c684402d866a429a010c085174d004e14c802127a205040098299000200b41c1814d06da0bb43bc8acf060e4a5a016d3d100260a64013800106da1de456785a90391008632c8085092207b41ab401381aa004c010811b01220a62009c0210282046c09082990d6e01e430a8013004e00b447b40798d6e0a640108121004e046c093807910720fdc02c8207022e0f2c1a64079853208b4010c29901aa008435686b705f201e40588105004e05042428301045e0d7a180cdd91d2a0a34743407985f2035403c829885f3008435c829912b2512c17c402185320354458802105310be6095810b2e810ba62898066843b03bc10e42dd89160162081c6b702050b561fc80588583000455b42a1a8960302149c48900b109e6244834f00b1092647a804e848f091c34b8278846f089c124400787ee001c02c41c184de10ba0cbc3b500b10276042865c812f01cc059404f813a025c0278001013a27bc39f813fa6b620940ee409d813a1cfc000809727a2095c03980b30e3a2d3c194815f104a20a437390dd10b2278cb4e8a05019242c402c409daf82025e04e8097027e0c1412b413f827e1d8c04e800113de279c0cb873f05262e8c0e089e4832f027400089ef027e065c00f89e7095e4c4c4f24197813a00044f7871f06420004ae489ee827f02cc04e8197003e0cbc09f82570002572c4f74197800202cc3b189e711561b244f2413f816600044f3965706521cfc09f81a905f2278a09fc09d000227bc38d89e709fa1d8c9a088b9027e3e0a04ec09d0e7e000446089e7032e07260da96570165065e00089e7013a1cfc12b81970333016412287e8832f057c12b80010ed2034c4f18197003e0c8492e954b033213d43ff89e4832f595c059800111820cd416a96b2813b15a400089e70392095c5a587690702085c0b280c9046e027439187af0cd219c440782a0813b00044f38769118202cc36489e50582007cac1819702c202744f642c1a86603a20e4c00113ce03a4bd981c9016627b4160877713c90b261b4801e85835ecc00088c10ad20342151d2d300b10a863f4909700b244b44f2427d81de0a8c7be425784ae12e2133c05b00820d0a12bd0330002095c5348b510021095e12b891904ce5b2449b42678556095c84b885f21ba00040af969d019242d4a538ab884af0aac00880e9000229a402c84fb02be15740ee424d8c4a3b02115d32908a908a66868140837f0abc1ad40e39a7208bc11440bb9d323424b50822f2a3a3bf2053c2e92101025e00081be810b025c0428077010a029c138841b0bde1b0a053c41b010a038c36140859072021402380970042029a042c097010a4f4419284910352078412b82c0812f0214213864b107214cc29c853f0a5a259c1154085812e20e4042849108320a6c1434085810a20e404b80bb0c72542c109c091084621ec43082c904cd02ee04b822a810b20e404b822b012e0e6c05d829b0d5a1adc32c85cf0a6e14c4295862b107207bc3f1800b10c61dac1aa8213010a004c2f840858736173c431829b0d6e093404283ae849b0e8402c85310a6e20e40a080b300ce15342fe839302b1084e48281d51ee6084c12696e90612007a126c1d51ee64eac042c0852271084e18081e9896e1c520eac50f1d2502ee41c820c812f109421381d503d202ec41c8213023618dc04b42138c6e09c20f4c839084e011c1a28427008e029e86380a683ab109c0ea81f106e60a6c0ea81e903e3127c12690fa83d3109c1b9811b06c5075620984252a1615020e1c335016507062ac86fb051106f6042805883770fdc02c415d866e01dc88d8180821b16640f585ab0e1a07c207dc5290a7609f2059c0fb0a1a02cca6b82dc81f7180405982dd000203ec303810d14d6057484b81bd0c8e2b64200849f251d043607d86070c0204340dd41bd8a8e000425e87e9212e50f402c86472d9227aa086c0b305ba209441690dd23761fa4086968900b103ee07d831482bb479c0dd40fb8c02070444d815d111606f405982dd117e21ac07d97130cd2070a0decb5303770e141c6415d8002057453580b310660b720aec60101660b740dd864702ba07a43cf854703aa016427d857310be43740de41d583d21e7c05982dd105e03240e3c2a103b9070eb59805882bb06ec323800115b605740e0c0b305ba12f41c541bb8c02000427a854503760c6c56d41bb837618020dec1bd2d3906ee0dd9096837b0324b6c41bb90be4374b4e80c901665b6416e410d83860704263964681f71e743cd84c528bd02ce0008437016606ec30080d30c0e03ec0ea40d381a6119433794bb0386245cb5584cf0a464e5a07dc5690376180405980d3021a1e7c2a3969d21ba217ca7180590376180425e909701f506ee0de81bb0166))) (q (ReplayFast.packedGroup 6 0x25e0a0809701f206fc6488c8f2cc103e604b93071dee03e4008846f08d61184160840104ae008c0a085fb1dfa0d3407dc5050bc6177c98540f98572025c98383050046052c77b865d1dfe1dc47818ed10026118c23686090582100407c867f115e0b2204bced1012e004407d82b91922323c77b86b70d62050477f8f01049e3a6410f830d1de608cc14c80672d410c362de8728843f025c00880fb0d6e3bfc77b82b9049e3a642de86b11e0218940a08013029601c46a68d0910fa547c3fc8ea9243e087c71a817f1dc1093e00886b71dfe004c13682591ae6155475d80f7114e3424779804100b603bc11940fb812e004407d824f05733b440978012849f004477e8ef70cba1af43638eff002616c40a082b91a12544c75482231d3209b46b9842f04a2113c1278eba857308bc07b8e9904da35ca07dcefd016617f40a040979dee0d7c04b8efd0d360c6477f409786be0c641af82b91922323c4ba80fb061a177c04b435f8d2602cc011835f069a0d94888897486cb008c059835f069a3b44349914f1d5257fc88883291e02097c3f243638d260c0a1afcefd0bf205021a6c14b0b8a171c1a6435984e2109c15b43578b6e083a1aac6c700210d3677f87711e050cb640986c100210a16142801081d708dc07542ed832e0bb49fe40218736008432e42a386460a8a066c4010199041e31e8643020d0c5602e80ee860314348d142eba7a20042124c34304920412155c0c3009d095e06080c30659077e32e8010838f174c183413f83ba13c2083c0c3085d03ae0e483008033077c15f84ba8023004400c80eb2f6602ca075c01101d60062066c19708a9006609f810705560bac000801904ae03340e3410785d6095c0088073020d03be07786d4853703bc18a40e581de0392073c0ef01cd078607781e0825f03bc14d404f825e013a095c12b009d0b7616e804e837b06f402740c38186013a1a4c491009d0d16247804e868711e402741118222013a08ec11d009d049e093804e8227044c027410f821e013a090c121009d048e091804e824b049402740d981b2013a06dc0db009d037606e804e80fb01f402741d983b2013a040c081009d035e06b804e82130424027410b8216013a009c013009d025e04b88c281c701b4071415d81820572028c1a900a106760ce8216849f093c400426b86e20052118c85b04610986135826081d3149c0744037818200da19fc0c106dd0ce6060866a865f03044c4432d8632524a194c0c112c10c9e060866686430c641ab431b8182260218cc0c10cc90c561e1849a860f0f0c1d743038786188202cc3fb00b10c061f9805885f30fd402c42f788e60162176c47d00b10b861f0805885b30f8c02c42bf87420162150c3a500b10a661f2805885130f6c02c42858c2e016213fc60d00b109461d18058848b184c02c42378c1e016211ac3d900b108ce1f48058845b0fbc02c422587be0162103c3ed00b107d61f3805880ff01fc02c4083810601620efc50300b107761dc805883930edc02c41bf8a1e01620dac36d004d04fe09f801083330a14489822f0a35057e060839682a7027cb3f40df81be054c68a82251e95054e10f8448829b4d541d3413f81820ce2098c37f033504b63398105825a013a04fc233002101ae24f84e900d6058c04f81f281d314d40f8842a81830e5432c80c0816322cc31580b081830304074855b07aa1d8c14440e9872a467415040d384fe04146d240d1a1f6106487b40c1860a0a7204bc1eb03de0302011c001004500b6819804e8047034404b8779004645fc17640238032034c01187950e3e16a4495934126c2013c45e805923765b24adc40238032025c3bc80d10b52608c0598165262200b400f8321004613d40d488d5158d00b60b297ed005a5eac01e890c812f00642d4815f012e0bb438f935b10be03a456783fd212e02cc5639133003e0c84ae085bb027e0e2c32e8131057e016209fc09705da00640748acf07fa02cc9ad885f212e2b1c899801f06421c7c0af95c10b760d240a940e9a7a2006204bc019012e034e9e88ace812f00640688097009e004c7684097803257b43f98795101a02ca00cc0d10ef600643ca80972d020bb204bc13f0166025c3bc80e900321e543bd80d3009e11a40689581169e249c88c8ace827f00643ca877b01a6013c234807303922b3a04bc0190f2a1dec069804f08d24c14af68825159e2d3c04b40d38ef600643ca813f159e05340698778829b03a400c87950ef604fc567846501a2122c77b413f81a201cc05984d3036900660a6804f027e066400c8ace83330344a8d8073037d00663bd813f029a013c0cc847f080200643bc920d01d1006606880191ded04fe0a6804f0ef6034409f8acf1dde11e42008ef708d601649068382827f0534027951b05da04fc3bc41bf8ef2134c059414d829a2b3c0688eac836b1de488c80e8829b06d402c971310be43740df80e9029906fe3bd81b500b25c4c42f91df28420bb20dac77b08e20344181414da86a1de2068c0d105da05343bc81d903b6013c567892b0f2a06d43bd9421308e60f423888bb09f6150c3ea888929b506d6122814d0ef2076c56780d105da07640279823016624ac3ca90972e262b1c30c8058829b034417681b503be013c449814c836b03441768acf060e0772068c0d1159e077c0ed8073009e) (q (ReplayFast.packedGroup 6 0x6ac14681a303b201948a3805910ee09fc2d686d305f5018602685d703d60c1c2ab83650356055c03787b102fa064a027c0212a1601342eb81f103d6013c16e8417081602bc183854100c222ca037d7512bfa482a030c04d0bae0d940b3927902ae0bfc0c9404f8186013c0378104809f030c010950b009a175c0f5826f04b201bc19280d100c2155c18381dd009a175c0f8804e80c30c9412182af03d60134068950b0bae07c421e83bf009f0d94bb7403980de030c010950b009a175c0f881eb06ca06ac050804f021e092403088b3064a451c32988770072031a030c02100de0284027810f0356175c02683650186542c0f881eb10f60a0c11e81a300c221dc8a3404f8186013c1378259064a090c17282f1031902860d585d7009a0d940f582dd082e0444183817d02ae063a030d50b009a175c0f881eb01b2018406d87bd04b208f41a684d111d101f6087809680df01bc08581091da101be03780c30042542c02685d703e207ac0de81ab00fa0c1c19e802501a2155c050835081a30d6cb6e82ac80df01340f5806e815f048c0928ed080df01f4459405f868649c4200805f11650086037802105ba030c1cd826f0306175c0f5886303921dac3b4853b015e18c422980c7813e40b2057c02100de0b74061839b0bae07ac43181c9057e06f406840218bae07ac431806f009a05dc057860304fe008413686c6815f01bc29582a3002205dc03782bf0ed61d8c02685d7033e02bc0fa839f004e1c340638138833f1d8c00881770bae07ac431806f03920afc3b5853b0c6208cc11b845325d2008c06380a7033711c423482c0818f09ec1378083204102be3b1801103d6218c3b680c7015e050405985f902b2409c137813882ef01bc15f85d703d6218c3b1876d009a106411282e10526004401380c7015e04e60a08023016617e484140af8a7e14ac0f58761015d031e0f582ff04ee4d32037c763009a175c18381410046031c0378603030601c41b082ff0e0634f419580b280df031c2eb804d060e07ac431806f0bc20c0cb7487032bfa4592037c141002217ec0bb8141056a3544820807100de030c6e680030f9a1f6c09c81571cf905de29582f324f1031e2eb804d060e07c40f58863018e14ac0bb818381860d2401041778282542c07791330a0e059c93c80b328ba46b42fe838520a1031e2eb804d060e05042958011226649e418180b3235a1bd204ac095018d05c63e687c90ff2200c2c381fe82ab23ec0084001800232520a8c00111510526000854a8277000410540538002014a056c001015904e6000977c826300040a440038002000a094c5cf064d020e6d880f71a6d01ae2e581d2801f05440088129085e0dbc883801f028204c40418139001e09cc2fd81c9037e0164898812108b5003e09c808302621c940a0815f0046007c0a88129085e441c0f9839b064a00442ce8591001e5d1438a84b30aae0eac15f87ff086217ec297840500ce055484f802500d604ecb6a8171013e42120aac369039904e6094842f0b3a16440af81e9025210bc02581310b22075404187250e89020e098801f025210bc8838591046e04e402581a703aa0c1c9928557086214bc041945c8273178c0988725003e04a421791070b3a16440af8155086214bc07687150e8206dc09c8fe682ab16742c8815f0aae0b0a098c15f025210bc883815102aa0042094c1510022057c09880230b7604a2098c1510022057c00f802302ee060c2ef83690261060e0af8023003e05440088369033505de0618151226105560a08023003e4f5405982d30dbe0cc42fc908702aa336c82a85e30bc2060c09e415182be4f44a7c8e550026054413f860b27aa05dc011416f84da59220a8ce55003e16742c8815f02de05442a4819f058616742c8815f0aae06c20cfce5502de054420e81ed0b361cbc33e824282a305bc72a801f0b3a16440af8047220e05441b88715033e0c1c06a82bd039205fc02c437182de39540a8815f0046004c9e894f9057e12dc0bbc24f014d05460a09107008e109400994f927a2007c2ce859b0b22057c0078373057e093c038837129da352c0bb80ef077e05448a64373a20e007c2ce859105871c54076416f8d7a10bc883801f0b3a057c0b7837327aa0b0a0b7c59d0b220c240f4816e86e71cb42f5842f220e07cc0428693069620821b7c36f085d0dc6000856b2a2222a4631424f88c6093a1b7d107050d0dae898828686cb0354283830686bf0a4c89841718a7a14bc29a834b2daa1eb2041c17102d901fe041807e848f016448288168337091c0cd402b85c600aa1a6c68d06590c3620092ef0cc610b4020830685732434066407f80fe0092155c69322610a360de828c827f059c09f42998ba2253a146c2dd05550a2e145812f04b90a2e7108df3051654ac6f7421da262004414c821d01ea0ae469986971a62512c1468d24843b004414c821d1bfe1a5c6fe944b1be20a2ca958dea843b0a64008830d0d2e1a646fd821d1c2d0c3614c80111c321a6c6ff821d1c390ae615c913120590ae614c845d00221a5c34c830d0571087610e8274861b512c898830d051a3eea186d44b2a3e237215cd131065a547c4c3429980220a6407982b90d3244c46d4952b13150ae607991311b590a668988e00849f11b4160421f8d2608720a5c5d1006e099207cc5df0a09) (ReplayFast.packedGroup 6 0x39c3468e972a1e034401083d708a22424211861b1b1e0aa411485e7061a062c24f805680b3016480b40d38d1a031a02cc05901a602441c180db012204b4070868d062e037411f40e181b6024406380dd08ad0166096842f01a6198c06d8091005e01646c78505205a178c985809e81a704b421780db01a600ba048c0db0121034e19b862f02960ca409480d281b704b406b820d066e01dc06d89590209036e4a4811e81af19740684091805e04b4008815d054e04b406883470cc6194c43b802f01f25cea02cc02101d500be0488769012204b4091802f01a201643318653068e103a048c059059e048c096802f01a219740634059824604b401780d10cba198c1a380e1019a10040cb80db01ae03540de811d00b200841ac82a10846177c9f48d8f0bba0242070c12d024603c4008802f02820514010842f26aa038495280b2828b04b409180f1005e0adc97d81bd045104460f181d0805f00bc090809680fb00840e0402f80fa0b3c0918141002604440dd802112220664017809f1ede35541179084805f00bc0a2973a822301f41678123002604b4088802104a2056c0aa81f280570da400f823d005505560a0801302aa027c11e815682b70b3c0a0865302ae027c0aad52b02a9055eb9d88770e465822088c2cf028210bc5d3811104de056c2f085e502ad056e13782cf028240e40df82f909da13ac272806902af1e9c04f81559ede3ec41108d54829b177c9aa407d82460504009812d00fa03c40dd8021029a17ac0cc40f185be450c2ef864d26aa03c4217407d80fa033209cc013053904b60618123818206d4011411f8d8e0a64106411d81aa06f417c41118a4e14d421641098e86468a068c0d1085d03c601081f281d720d481340e780ee0ce40c040e38cba1b0a069c16b01a60f1416340e1837e03aa06cc3bd01b61152068c021050d02ee02d80ee815f0b3c16040ad9ec63e94111907a801f17241ab8233001e1412051c27f0021028636281548117173c2e4832c801300240a0406f86c208c4078815a80bb1b34386400980120b8416c802103320084004822505b20b8401f40478386007a01fc91100ce33440b48c54801734e40718cf68013008402e8009023a049c20c82868013017401f802103c215ac037808b0012071c18385c9011e050416880b30332144c956886e801300841a084170832011c005800900de00fc02e81e102ca15ac89896c103a6023c07380b30146144c0e98141013217b40cc408b883201bc02e803f0042106c20b840b075207cc24f81e102ca022c2b58351264d022e0f78507093e07840b2856b038a08f447185ed28ba06640a0406f8042010420c841b03e6102c20b803f00ba06140bc81e10ad600540ba81c7093e0d4a02ec02100de02cc02e841b03a6022a047d6010281022eb1f814080bb106403780b3002217dc27f805d00420e6420d83410116023c1e98140811f02cc42088a1011d022e05980110bee049408981410606386c056808b11ed01be010806f0832106c0f9406f81420c14011805d0042106420b840b00de0d9c16980ae80df0c142e9806f003e5d14184826106a501be0a0806f0012010405d40a180ba00840688009008e010420c841708160d041d683ab0022050489885fb0226028400f80ed02be5c6c18440a181b202846f180ad011635b2050d51d01410366a8580af061d0346010805d01a20d2c77740d18342007c037830e813302640a040cf85360384af140ad9ada3a4477c8e31023e0b5c056405d8042106420b805d083608ec0f940998436066202ec1a7009610649c180230042106c1a0805d0692049400881410bf6069c01390830b9214142f296a080bb07cc0f79383004644c4b60814100e20d840bf806501de0174439809902a102be64783528147317462a80f118c902863a080ca807f0bac349803f22620d12037c703038d019604d806180b6039a027cdcb1eca000470b403f868200860109106807301940124021809a175c0f881eb004200e41b2803f04da096402785290a5a0d742ab82bb05ca0bc418391310356542c033806101460344032c07f0afa033a030c1f7032205943de82ed2a21013e01f82590356175c026836500720084a8581f103d64a34012806102ce013c9e881e10352090c17282f305e249e40c9830700fd013e01f9131007100fe0f5804d035607c4a85802100de00940b380610bae0d9401c8141009e00440508065047a02bc01f813f120a02cc40b92a4815f050400881eb02f201fc10790cc814306ac030804d0bae0d94a8581f10836109414881a90af60782032c04f028207ac02681ab03e2542c010806f004a059c2eb836500720a0c3298419014204b401f914700ca091a050c0112a1601fc1ab846f0bf6406a037c1ad017a08ec43d8282809f06ac0268603009e018405e823b050501862eb804d06ca07ac012816700c201fc183806f24c501860c795fd0329013e9e8804d0c0606ac2eb836500720084a8581f103d607840d48291050608f411d8025009e105caec404f8356542c0f5804f030a427c3d88905070a24ba027c04f039604b2027c165035252a4a82825a807f00440a0804d0bae0c1c23780710bf6352c6978419060634c43848703007e008a01cc0210186013c01c801306920134301828300c208f4192950b0bae07c40f581bd06ca)))) (q (q (ReplayFast.packedGroup 6 0x8c00f8141040a17542e58663000200cc14980710082012405b8315030a045a024c2c9004501061b08179030a006c220833b016500ce0009131006500de841815880670004006800b0282080c00f815f0baa198c2e5800906ee0a0c019832303c2075c01b8179030a0d2c18e4037804601bc05b4033a19a0042015c0011da200ac23b9130805700342cc800b040a002433183771da20964b6e82fd006e0002006c033005600340009511006f05446f3402b805600ce23b800122620034768402b801a3b44015802da2620002015c00d0016002400082930cba0ddc76886b30d763bcc6b98f011dfe01e477e80330276022403097e6801f0ad418f804702821c7443882c117820f3a006c001005600b400781e102ca15ac01b8141001a0bdc069400d9966004403885fb1a6e409c0c3800c806f0004898802b801e00040058009052619741c8837727e60cfc011802b06f60a0c0f586b30d760504b90803b0166144c0d98905107e007c0a1836904f100ae0f0856b028200dc35d8259007602cc2898067033204440c28d63005500ee35d85fd0666023c0c29050806f01c401b80b303ce34dc01581850a3d00de038833303fa34da017d131007603ba016c001001e078401694d505ce0582016c001001e1f7c0f0400f80024f440a0832300e2003c8988d36801f4f4400884750646154c22e800100da003c31e81410bf61d3c353888d0fae054407e40258e5a128c252817f066a011c15981348027427c077400f80024f440088141064617ec28685530016002421985350aca496c0b9800d2262409a006d45d0a09000e270800280170004097800d001e011419b800f008a002c03b400f871e10840c0400d801a002c000809500ed002e005800108422564a35400b8016003619b84210155002e106829912b601da003c3cd0165000e273893e8003000c00080c10632156c061800907110006006800306920d0c0a9800b00060d2400882dd028217ec0ac800308ba0d1416e8343069200440a085fb000e030c0068009001e008c00583690026044c09282951de23a446b685c30001004e0068ed0801f008c006800b00060d24008834506860b7422e81410bf6001c007801f00263b443b480030012030c16e8349002205042fd800b04de09641bb824305e6420a009c009049604941a7400f86d20562006c00305ba0d24008800d0006002c0939026801b17ec0a0400b80060d0c1a4800b0c7a00442f9834508ba0b7418c814d00461a9c442888d108a477c8dd94a3058259cc4fc8717073a02fc1e7400b8006002c00480c30be60d0c1a482dd068a11741c8830302820c840138023001a0b7c07c400d80224e6c04f90890d4a1dcc442882323be27e41e7400b8be6000c1a4801106860b741a2845d000f030401186430d4e221444688452376528c160836d076619bc21d85150d39000e096802f00ae004c00880070006002c08185c5001a003c2358461058201cc01280370125003e02b80130022000c18c80230016171408185f30c7a001c017812d0d4e221444688452376528c00780f104be14142f28025058219bc7078716804b002c00185c500ae004c01785050bca0504096800701e20034081855300e604242c0809f0242037a007c0370589003600983028017001c02b8013002200bc006800300ae004c017812d0632008c008829d028201f412f85fb1ec23f5c6e382550062014c046836902e1000e0af802f00ae004c003800b025a00440a085fb053a01f40118003001b11ac230802d0581000e83c8dc704aa3d84320800306d200c402a400b825a10bc2e4805700260a7403e81f32a16003c02b8013005e04b414e807d01f20554003c00700ae004c017812d001610bc2e480fa8017001c02b8013005e171407d40078802095c011805700260044017812d011600342178107085a14b42a18025000e06d403e866304be0504005959f021e182411f890906d20a3c157801e804b04b4200800d085a14b402b81210216115427681cf08ae544c3348013085e150c045825700460364008802f01020a740a0825f0bf6208cb9c86090292009418580b32fda0b22006c08b0802095c011805700260044017812d001a0484085804108ae115433484d909da13ac02481410bf6012c19292ef2b4a073c2a181c710460524059874b02fe09cc023404b805e015c0098011001a012c0a085fb080201040968049021608fc22b831708aa137c1d8866900da0e64045863d0b9e108c34f888d10860f4427d860910ea017a025c13900ad012641c8020801b100406c856700ae004c006804b0846002c0f5802100920c6c02c400b8802036402681412602002a026c12d0256159c98584d909da137c0a0953b0015012e096800d005e56940278307009601340488af92615024620080d902824c040cc404f825a04ac2c885d70282442c005400d8802159c02b812d021e02441cd8325013216bc2e985d70426115c20082570046036402b8013002200bc0968141260217ec0e6800d06d21dc40274099825a0244ad28057021e08fc20080d9005e0c1c02680988123015c087823f08ae100406c80130b9e0cbc01080988117100402b85530b06043c11540598b9e00840a5804d0162253202bc0590122036c01780570116031c050930b0776141202bc0db012201640968347005e) (q (ReplayFast.packedGroup 6 0x1c00981eb000a000c05d85cb10c603a4037856b009e16b4004804505221b6c1218281115a0abc158801f2ece0ae400d81ae8013000c03b8010800f002400380050006002c00b801d041a00864a481f8803b001400480070016000c061401780060214061400b85d6057c00180010082005c04280210046093c83e8f6320fe002c0538625034e15dc73d401785d600041278003008210bc8d381e520fa3d8c83f90730016094c1264009800a015c00380090b96004e16681408013015c02a85df05d60dd40b081a90ad6057c00180012e3a1a4414782710b4603a421e8023049e155ca3180a6800f001414280070166050400480570eb100260d4852b05c6001405880a30002004c0488017025e0022009c005028206a417180b10146000c0008219001204bc020801d04b209740658233085d001e0028007000a02c414280a305d6057c0098863004602cc87086088027001405880a30352000c00082e3001204bc02080170432007412c825d085e0afca738012803b168c25180050082000409780b1050a028c0d4856b00060a0414782af0da60ac400f816f04d605b40f9804322ae045200bc91504290026001804b0186058404c8091127a1854157807a800f02c405181a90ad6000c02b805506ea0584b8e869104e203a485f4005800200142378003000e0334177819a800f00240038001002e53f410b9510802f00040918009002e001c0028471000600ac00e8d8f083a00841558358803b06b400081a9005214e4296800929fe0014237801d054607841558ec2803b1e9406a9146802f177c00b801d0b4e209c014819d009900ae06494ff0bbe19a4001802b011201346c78081015200bc85f80e904e207dc647402f82be008c2a983cf13f222ec405829704220502015c4010006000410b87690d0600ac2a9802d83c2025a015c5df0006150447193e92af90026002800108de11c423480030011001e000800508de11a42388003000e002617780ae800f048c004800700060084132842e800f0004002846f0bbe048c02f8197047a0134004823b03de000c015819d000e0054150803d01aa0be2015c00108de000c066802900b60036155808300010026091823b047a07bc000800508de000c062825d04d2098c004800d0bbe013402f80cd000e00a4031801381960502003c123000200142378003000e0ae2006c0030b710026000800508de000c00482cf020202da004c12304c608f40f78001000a11bc00185df009a017c06680b52486001e188819d026e0052002c0050012087c000400580260034003815f001209b4005801f04ba09d4011800320fa3d8c7ed80a70c7e0bd473d8035243e1fd43fd88030fba08e400281308027000c827903f062654ac7d2400d80060792005c00303ca000c827800305963d8a004c0032041001e0019021000e000c03e825f000637247b18fdb03ca413c029808d00620b2c0b840078006023c0684003800200340a080030156029422e8071019d000e000800d02820164210841f001200b40af8023000602fc003822d006600dc04580610b9a4f52003c00d001600b4000814100b2057c00180c70ad202fc06a80c50012001c16a84ed09d6137c0348d0d0d1e5d4401d4007805a000c006800b00b2031c2108375018a02f4015810100a1000e006800b0002050402c80c50ace0bdc03885fb000600bc0038d2f195a144c3918012805f0d8c69b85130e4603bc659909e8007003400581410bf60004038802d00b203148138d37005603bc0018093018100b6000800d028201640168421064600bc02d847500da076c0a88e0080db003420f925a80b300340a080a508ba000402c806d019f03fc3ea882b252d023e155800080b30034005826d00020d7c0a080710556016462a8c570332023c17480b28013002c00440c78d26034a017c693005d004606b80108187038c00840c18d26033a05fc693053502eea7c8010816f1a4c10e40b1848a0042055c2930021027604e8010813f1a4c13e4085810a004204cc2090021025628f801081271a4c2c240918cae0042045c69322b102263498e7281031a4c74b40798d2650c203ac901002101ce24c801080df2354008406ba80e0042033c6932c11018634992e880bf1a4c86240598d76004202bc6b1002101563548010809f19ec008404d8d261a22025c6c30021012635e801080831adc008403b801a008c210803680670004005800d005a144c011842106ea031405e8d3700e208d40198037804e40ac3b8902e80671ce4659807503c23b42016c00125520c8a015d5411da1000e006842106ea002c062841f017a000405a9509201a016c0b180ef02320a4c17b82070512004407284f1034a000c14f8146801b0004016829300160034331814100e201ac23b802b0b22442c01985d5040a057c01180bb06c100ce0f98065033100b60058009067e008c008800d0cc6164c2c8800102820dac2e582030baa007c01b85fb0bf20bdc05987472e3206fc3a282d50e4605fc343813303f60b6c86d402b80160034331802b050e00b4019800b001a198c015828700124fcc00093d1052601ac0f085d9067e15ac0118141007602cc3808513003e019c1b481108067002c006866300120ddc000803308ee379cbf3815080670034005802b0cc600b4143402b8056002c006820302be) (ReplayFast.packedGroup 5 0x340098005000603cc04b808f204e38040c29003001205040dc82270396027a006c00f0002002c006400f8002000c15590208017004c00180050016048c00781df06a9003e007800b02be048c01180c5000600040f3800905ce4084237819b05720da40d5801e801f002c0018001001e066c810400f8012002c0918005000600041c0902720421a6c237847120560f3c13d8427019a3cdc80c80c9054a36fa005c0030602048c047827504da00140018049001e006c0a0800b001215ac00180970246001439380b3017a05e40c387c7002a05d435086d1003206ac487807f213e17f4668401b800a048c136808f028209d4001804904ba002c0078727001205942b582e704824c9c10b92310202403405c8187110100660af8086801f001400180490282003c00bd52f0331003e001800e801700240b2856b0282001439685132a5e0664088800b030a011c0bf8025262204f4080873b1101002e00281412a5e04440cc8003015a00143a385130e9a1b3404a8123001215ac0af802300060da40d4801f0e0206ac054809709c2144c09180bd018a000c00081790db21f1c01c8073049d001600280030016003e0c280968017001418f85f302be005c0598019001e006c00586d70e62228c8dd889923be00040a0807101620bac00480232ca2182498a8161079d002e000814100e2035400780b101460bac004856b002e057c01180050006029c07b80f5012e08c40bd920b021a00dc02b800b025e0974167955505160d9c0e58eb700ea13e409f401b800600040ef80410132408437480828033003c0af802300320d840208d368033006c06a800f0162028c62a82eb001205942b58017000a000c00e82f903ba00640ef8041131a026200cc0b1000610bc0f6841d0042155c2c580190b9a424c0a78562804300140af800121ae1c44386876f05fe16ac487812f041900760af82bf00ba455a00dc15f0006352c00782eb002e008c000824f1a6e02ec02085db0b8e0d8200bc00f0282057c011800500020cd43a08285002e046c03881df06c1005e002817f0e5a0cd43a080472ece03b2007c003012e057c0118005001e1cb40238369004d003e00b81db02be008c0028185036a05ec0c4800300020d8c033802706d2007c1be801b001e0ae4062820105425f5a00dc06702c24e042758078802f000c002800103c206248d1401380060c02003c003012d0016003800505d60026001802d0001001e00280030002001c004804100ae0b3c985806b077a4524005814101964dcc077400b800600048d3812f00f9002600280070006004c0048055013a077c01082ce80130014001804b0352))) (q (ReplayFast.packedGroup 2 0xfa009c0030016048c004801100fa00140008199015a15340c280f310e5003e091800903be002c001801100fa07cc00681ef085e001400081b9013607dc0cc826701760192006c1230012000c0ef80050091002600280030002002415580a08013000c004808f20410026005800100120aac6d840098002) (q (ReplayFast.packedGroup 1 0x44006807d03be001400080070282005c9b980ef062a016c009400f8006002c091800903be10bc1288011001a01f400280d50282001c00780132a26) (ReplayFast.packedGroup 0 0x1e000c00581230012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38094 : (runProg 6 (evenMask 217) (s38094,get4 s38094 0) p38094).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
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
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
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
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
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
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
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
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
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
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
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
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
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
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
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
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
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
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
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
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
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
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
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
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h24 h27 h32 h64 h76 h78 h84 h87 h93 h96 h102 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u91 := (R u27 Z1360 27)
  have u29 := (R u93 Z1466 93)
  have u31 := (R u32 (R u27 (R u23 Z1577 23) 27) 32)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s38094 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3510,(R Z7650 u24 24),(R u1 Z3 1)⟩,⟨Z926,Z4782,Z926,Z926⟩,⟨(R u109 (R u102 Z1918 102) 109),Z5809,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨Z2650,(R (R (R Z7117 u24 24) u64 64) u128 128),Z2650,Z2650⟩⟩,⟨⟨(R u76 Z178 76),Z3817,(R (R Z7842 u64 64) u128 128),(R u76 Z178 76)⟩,⟨Z1144,(R (R Z5086 u78 78) u84 84),Z1144,Z1144⟩,⟨Z2083,(R Z6260 u16 16),Z2083,Z2083⟩,⟨Z2821,(R (R Z7291 u64 64) u128 128),Z2821,Z2821⟩⟩,⟨⟨Z380,(R Z4174 u78 78),Z380,Z380⟩,⟨Z1349,Z5238,Z1349,Z1349⟩,⟨(R u107 Z2269 107),(R Z6770 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2987,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2987,Z2987⟩⟩,⟨⟨(R u76 Z606 76),Z4600,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u93 Z1614 93),(R Z5412 u84 84),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R Z2485 u128 128),(R Z6938 u31 31),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3191,(R Z7508 u24 24),Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3578,(R (R (R Z7677 u24 24) u64 64) u128 128),(R u65 Z31 65)⟩,⟨Z992,Z4833,Z992,Z992⟩,⟨(R u102 Z1985 102),Z5848,(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨(R Z2679 u84 84),(R (R Z7171 u64 64) u128 128),(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨(R u65 Z239 65),Z3862,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1251 u87 87) u96 96),(R Z5124 u78 78),(R (R Z1251 u87 87) u96 96),(R (R Z1251 u87 87) u96 96)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6446 u64 64) u128 128),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2863 u24 24),(R Z7310 u16 16),(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨Z396,Z4220,Z396,Z396⟩,⟨(R u32 (R u27 Z1414 27) 32),Z5294,(R u32 (R u27 Z1414 27) 32),(R u32 (R u27 Z1414 27) 32)⟩,⟨(R u45 Z2309 45),Z6803,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u107 Z3028 107),Z7419,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u45 Z631 45),Z4692,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u102 Z1768 102),Z5491,(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u113 Z2514 113),(R Z6972 u24 24),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3248,(R (R Z7551 u64 64) u128 128),Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3656,(R (R Z7726 u64 64) u128 128),(R u65 Z65 65)⟩,⟨(R Z1091 u87 87),Z4891,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2021,Z5864,Z2021,Z2021⟩,⟨Z2745,Z7196,Z2745,Z2745⟩⟩,⟨⟨(R u102 Z286 102),(R Z3978 u78 78),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1313,(R Z5178 u78 78),Z1313,Z1313⟩,⟨Z2206,(R (R Z6568 u64 64) u128 128),Z2206,Z2206⟩,⟨Z2889,(R (R Z7334 u16 16) u24 24),Z2889,Z2889⟩⟩,⟨⟨Z466,Z4250,Z466,Z466⟩,⟨(R u93 Z1497 93),Z5310,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2328 109),Z6850,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3093,Z7442,Z3093,Z3093⟩⟩,⟨⟨(R (R Z748 u16 16) u31 31),Z4717,(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨Z1833,Z5508,Z1833,Z1833⟩,⟨(R u49 Z2531 49),(R (R Z7008 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3353,(R (R (R Z7577 u24 24) u64 64) u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3759,(R (R Z7786 u64 64) u128 128),(R u65 Z125 65)⟩,⟨Z1126,(R Z5064 u78 78),Z1126,Z1126⟩,⟨Z2055,Z6130,Z2055,Z2055⟩,⟨Z2778,Z7239,Z2778,Z2778⟩⟩,⟨⟨Z344,Z4048,Z344,Z344⟩,⟨Z1333,(R Z5195 u84 84),Z1333,Z1333⟩,⟨(R u107 Z2233 107),Z6716,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2960,(R (R (R Z7361 u16 16) u64 64) u128 128),Z2960,Z2960⟩⟩,⟨⟨(R u43 (R u27 Z532 27) 43),Z4342,(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R u93 Z1518 93),(R Z5350 u84 84),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6917 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u109 Z3139 109),Z7474,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R (R Z827 u78 78) u96 96),(R Z4759 u78 78),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1875,Z5642,Z1875,Z1875⟩,⟨(R u113 Z2603 113),(R Z7061 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3452,(R (R Z7629 u64 64) u128 128),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3539,(R Z7654 u24 24),(R u65 Z19 65)⟩,⟨(R Z931 u84 84),(R Z4793 u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u109 Z1931 109),Z5814,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2654,(R (R Z7144 u64 64) u128 128),Z2654,Z2654⟩⟩,⟨⟨Z194,Z3829,(R (R Z7850 u64 64) u128 128),Z194⟩,⟨(R u23 Z1160 23),(R Z5095 u78 78),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u102 Z2087 102),(R Z6282 u16 16),(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨(R Z2835 u87 87),(R (R Z7295 u16 16) u24 24),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z384,(R Z4182 u78 78),Z384,Z384⟩,⟨Z1353,Z5244,Z1353,Z1353⟩,⟨(R u107 Z2273 107),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2991,Z7402,Z2991,Z2991⟩⟩,⟨⟨(R u76 Z610 76),Z4618,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R (R u32 (R (R Z1648 u16 16) u31 31) 32) u64 64),(R Z5416 u84 84),(R (R u32 (R (R Z1648 u16 16) u31 31) 32) u64 64),(R (R u32 (R (R Z1648 u16 16) u31 31) 32) u64 64)⟩,⟨(R u49 Z2492 49),(R (R Z6945 u64 64) u128 128),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3204,Z7522,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3616,(R Z7682 u24 24),(R u1 Z37 1)⟩,⟨Z999,Z4837,Z999,Z999⟩,⟨(R u102 Z1989 102),Z5852,(R u102 Z1989 102),(R u102 Z1989 102)⟩,⟨(R u113 Z2708 113),(R Z7175 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z258,Z3868,Z258,Z258⟩,⟨(R u27 Z1258 27),(R Z5159 u78 78),(R u27 Z1258 27),(R u27 Z1258 27)⟩,⟨Z2175,(R (R Z6462 u24 24) u31 31),Z2175,Z2175⟩,⟨Z2867,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨Z400,Z4232,Z400,Z400⟩,⟨(R u32 (R u27 Z1420 27) 32),Z5298,(R u32 (R u27 Z1420 27) 32),(R u32 (R u27 Z1420 27) 32)⟩,⟨(R u109 Z2315 109),(R Z6819 u24 24),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u107 Z3042 107),(R Z7425 u24 24),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4700,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u102 Z1774 102),Z5496,(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u113 Z2518 113),(R Z6977 u24 24),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3260 u128 128),Z7559,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3684,Z7739,(R u65 Z69 65)⟩,⟨Z1102,Z4895,Z1102,Z1102⟩,⟨Z2029,Z5868,Z2029,Z2029⟩,⟨Z2762,(R Z7203 u24 24),Z2762,Z2762⟩⟩,⟨⟨Z300,(R Z3988 u84 84),Z300,Z300⟩,⟨Z1317,(R Z5182 u78 78),Z1317,Z1317⟩,⟨(R u43 Z2218 43),(R Z6606 u31 31),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2893,(R (R Z7338 u16 16) u24 24),Z2893,Z2893⟩⟩,⟨⟨(R Z480 u12 12),(R Z4256 u84 84),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u93 Z1501 93),(R Z5318 u84 84),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u45 Z2333 45),(R (R (R Z6862 u31 31) u64 64) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3101 u128 128),Z7449,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z756,Z4721,Z756,Z756⟩,⟨Z1853,Z5623,Z1853,Z1853⟩,⟨(R u113 Z2551 113),(R (R Z7026 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3372,(R (R Z7596 u64 64) u128 128),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3763,(R (R Z7796 u64 64) u128 128),(R u65 Z130 65)⟩,⟨Z1131,(R Z5069 u78 78),Z1131,Z1131⟩,⟨Z2059,(R Z6172 u16 16),Z2059,Z2059⟩,⟨Z2787,Z7248,Z2787,Z2787⟩⟩,⟨⟨(R Z350 u87 87),(R Z4130 u78 78),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1337,(R Z5204 u84 84),Z1337,Z1337⟩,⟨(R u107 Z2237 107),(R (R Z6730 u64 64) u128 128),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2970,(R Z7367 u16 16),Z2970,Z2970⟩⟩,⟨⟨(R u107 Z551 107),Z4362,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u32 Z1532 32),(R Z5399 u84 84),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6922 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7481,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4764 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1879,Z5646,Z1879,Z1879⟩,⟨(R u113 Z2613 113),(R (R Z7081 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3460,(R Z7634 u24 24),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3553,(R (R (R Z7659 u24 24) u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u27 (R u23 Z941 23) 27),(R Z4797 u84 84),(R u27 (R u23 Z941 23) 27),(R u27 (R u23 Z941 23) 27)⟩,⟨(R u102 Z1975 102),Z5839,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2665,(R (R Z7157 u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z221 65),Z3842,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R (R u23 Z1169 23) u24 24) u31 31),(R Z5099 u78 78),(R (R (R u23 Z1169 23) u24 24) u31 31),(R (R (R u23 Z1169 23) u24 24) u31 31)⟩,⟨(R u102 Z2091 102),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u102 Z2091 102),(R u102 Z2091 102)⟩,⟨(R Z2839 u87 87),(R Z7302 u16 16),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z388,(R Z4190 u84 84),Z388,Z388⟩,⟨Z1359,Z5279,Z1359,Z1359⟩,⟨(R u107 (R u76 Z2277 76) 107),(R Z6785 u31 31),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨Z2995,(R (R Z7410 u64 64) u128 128),Z2995,Z2995⟩⟩,⟨⟨(R u76 Z614 76),Z4656,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5439,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2506 113),Z6960,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3208 u128 128),Z7528,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3620,Z7688,(R u1 Z41 1)⟩,⟨Z1009,Z4875,Z1009,Z1009⟩,⟨(R u102 Z1993 102),Z5856,(R u102 Z1993 102),(R u102 Z1993 102)⟩,⟨(R u113 Z2718 113),(R Z7183 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3876,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u93 Z1299 93),(R Z5163 u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2180,(R Z6478 u24 24),Z2180,Z2180⟩,⟨Z2873,(R Z7323 u16 16),Z2873,Z2873⟩⟩,⟨⟨(R u1 Z414 1),Z4238,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1428,Z5302,Z1428,Z1428⟩,⟨(R u109 Z2320 109),(R Z6825 u24 24),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3074 u64 64),(R Z7429 u24 24),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z692 u16 16),Z4704,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1784,Z5500,Z1784,Z1784⟩,⟨(R u49 Z2523 49),(R (R (R Z6981 u24 24) u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3321,(R (R Z7565 u64 64) u128 128),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z88,Z3708,(R (R Z7762 u64 64) u128 128),Z88⟩,⟨Z1112,Z4899,Z1112,Z1112⟩,⟨Z2041,Z5872,Z2041,Z2041⟩,⟨Z2769,(R Z7227 u24 24),Z2769,Z2769⟩⟩,⟨⟨(R u23 Z310 23),Z4032,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1321,(R Z5186 u78 78),Z1321,Z1321⟩,⟨(R u43 Z2224 43),(R (R Z6686 u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2928 113),(R (R (R (R Z7342 u16 16) u24 24) u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z495,(R Z4294 u84 84),Z495,Z495⟩,⟨(R u93 Z1507 93),(R Z5323 u84 84),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u109 Z2356 109),(R (R Z6877 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3105,Z7455,Z3105,Z3105⟩⟩,⟨⟨Z773,Z4726,Z773,Z773⟩,⟨Z1861,Z5634,Z1861,Z1861⟩,⟨(R u113 Z2555 113),(R (R Z7035 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3380,(R (R Z7604 u64 64) u128 128),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z160,Z3774,(R (R (R Z7817 u31 31) u64 64) u128 128),Z160⟩,⟨Z1135,(R (R Z5073 u78 78) u84 84),Z1135,Z1135⟩,⟨Z2069,(R Z6236 u16 16),Z2069,Z2069⟩,⟨(R u23 Z2803 23),(R Z7257 u31 31),(R u23 Z2803 23),(R u23 Z2803 23)⟩⟩,⟨⟨Z354,(R Z4154 u78 78),Z354,Z354⟩,⟨Z1341,Z5209,Z1341,Z1341⟩,⟨(R u107 Z2241 107),(R Z6748 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2975,(R Z7378 u16 16),Z2975,Z2975⟩⟩,⟨⟨(R u76 Z594 76),Z4444,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1536,(R Z5404 u84 84),Z1536,Z1536⟩,⟨(R Z2457 u16 16),(R Z6930 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3176,(R (R Z7488 u64 64) u128 128),Z3176,Z3176⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4768 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1883,Z5650,Z1883,Z1883⟩,⟨Z2626,(R Z7095 u24 24),Z2626,Z2626⟩,⟨Z3465,(R Z7641 u24 24),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3564,(R (R (R Z7672 u24 24) u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R (R (R Z984 u84 84) u87 87) u91 91),Z4812,(R (R (R Z984 u84 84) u87 87) u91 91),(R (R (R Z984 u84 84) u87 87) u91 91)⟩,⟨(R u102 Z1981 102),Z5844,(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨Z2675,Z7164,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z231 65),Z3858,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1243,(R Z5120 u78 78),Z1243,Z1243⟩,⟨Z2095,(R Z6320 u31 31),Z2095,Z2095⟩,⟨Z2846,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨Z392,Z4202,Z392,Z392⟩,⟨(R (R u27 Z1383 27) u31 31),Z5283,(R (R u27 Z1383 27) u31 31),(R (R u27 Z1383 27) u31 31)⟩,⟨(R u45 Z2301 45),(R Z6794 u24 24),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2999,Z7414,Z2999,Z2999⟩⟩,⟨⟨Z618,Z4672,Z618,Z618⟩,⟨Z1731,Z5476,Z1731,Z1731⟩,⟨(R u113 Z2510 113),Z6965,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R (R Z3234 u31 31) u64 64),Z7535,(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3637,Z7703,(R u1 Z45 1)⟩,⟨(R Z1067 u29 29),Z4887,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z2006,Z5860,Z2006,Z2006⟩,⟨(R u113 Z2726 113),(R Z7190 u24 24),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z276,Z3883,Z276,Z276⟩,⟨Z1309,(R Z5174 u78 78),Z1309,Z1309⟩,⟨Z2202,(R (R Z6532 u64 64) u128 128),Z2202,Z2202⟩,⟨Z2882,(R Z7330 u16 16),Z2882,Z2882⟩⟩,⟨⟨(R u65 Z446 65),Z4245,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1493 93),Z5306,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2324 109),Z6834,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3080,Z7434,Z3080,Z3080⟩⟩,⟨⟨(R Z697 u16 16),Z4708,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u107 Z1819 107),Z5504,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2527 49),Z6997,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3327,(R (R Z7570 u24 24) u31 31),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3719,Z7776,(R u1 Z101 1)⟩,⟨Z1122,Z4903,Z1122,Z1122⟩,⟨Z2047,(R Z6040 u16 16),Z2047,Z2047⟩,⟨(R u102 Z2774 102),(R Z7233 u24 24),(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨Z331,Z4042,Z331,Z331⟩,⟨Z1325,(R Z5190 u78 78),Z1325,Z1325⟩,⟨(R u107 Z2228 107),(R (R Z6708 u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2949,(R Z7353 u16 16),Z2949,Z2949⟩⟩,⟨⟨(R Z510 u78 78),(R Z4308 u84 84),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1514 93),(R Z5346 u84 84),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u109 Z2361 109),(R Z6889 u24 24),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u45 Z3117 45),(R (R Z7460 u64 64) u128 128),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u76 Z808 76),(R Z4751 u78 78),(R u76 Z808 76),(R u76 Z808 76)⟩,⟨Z1869,Z5638,Z1869,Z1869⟩,⟨Z2574,(R Z7053 u16 16),Z2574,Z2574⟩,⟨Z3399,Z7620,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3800,Z7833,(R Z166 u12 12)⟩,⟨Z1139,(R (R Z5082 u78 78) u84 84),Z1139,Z1139⟩,⟨(R u102 Z2079 102),(R Z6252 u16 16),(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨Z2815,(R (R Z7277 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4166 u78 78),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1345,Z5218,Z1345,Z1345⟩,⟨(R u43 Z2245 43),(R Z6766 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2983,(R Z7388 u16 16),Z2983,Z2983⟩⟩,⟨⟨(R u76 Z602 76),Z4458,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u93 Z1552 93),(R Z5408 u84 84),(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨Z2479,(R Z6934 u24 24),Z2479,Z2479⟩,⟨(R Z3182 u64 64),(R Z7502 u24 24),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z905,Z4778,Z905,Z905⟩,⟨Z1887,Z5800,Z1887,Z1887⟩,⟨Z2646,(R Z7112 u24 24),Z2646,Z2646⟩,⟨Z3491,(R Z7646 u24 24),Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3517,(R (R (R Z7651 u24 24) u64 64) u128 128),(R u1 Z4 1)⟩,⟨Z927,Z4783,Z927,Z927⟩,⟨(R u109 (R u102 Z1924 102) 109),Z5810,(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨Z2651,Z7128,Z2651,Z2651⟩⟩,⟨⟨(R u76 Z182 76),Z3823,(R (R Z7845 u64 64) u128 128),(R u76 Z182 76)⟩,⟨Z1145,(R (R Z5087 u78 78) u84 84),Z1145,Z1145⟩,⟨Z2084,(R Z6270 u16 16),Z2084,Z2084⟩,⟨Z2827,(R (R Z7292 u64 64) u128 128),Z2827,Z2827⟩⟩,⟨⟨Z381,(R Z4176 u78 78),Z381,Z381⟩,⟨Z1350,Z5241,Z1350,Z1350⟩,⟨(R u107 Z2270 107),(R Z6773 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2988,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2988,Z2988⟩⟩,⟨⟨(R u76 Z607 76),Z4602,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R (R (R Z1623 u87 87) u91 91) u96 96),(R Z5413 u84 84),(R (R (R Z1623 u87 87) u91 91) u96 96),(R (R (R Z1623 u87 87) u91 91) u96 96)⟩,⟨(R Z2486 u128 128),Z6940,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3193,(R Z7509 u24 24),Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3613,(R Z7678 u24 24),(R u65 Z32 65)⟩,⟨Z993,Z4834,Z993,Z993⟩,⟨(R u102 Z1986 102),Z5849,(R u102 Z1986 102),(R u102 Z1986 102)⟩,⟨(R Z2680 u84 84),(R (R Z7172 u64 64) u128 128),(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨Z244,Z3863,Z244,Z244⟩,⟨(R (R (R Z1252 u84 84) u87 87) u96 96),(R Z5125 u78 78),(R (R (R Z1252 u84 84) u87 87) u96 96),(R (R (R Z1252 u84 84) u87 87) u96 96)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6448 u64 64) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7311 u16 16),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z397,Z4226,Z397,Z397⟩,⟨(R u27 Z1415 27),Z5295,(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u45 Z2310 45),(R (R Z6805 u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u107 Z3031 107),(R (R Z7422 u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u45 Z633 45),Z4694,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u102 Z1769 102),Z5492,(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R u113 Z2515 113),(R Z6973 u24 24),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3252,Z7554,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3658,(R (R Z7729 u64 64) u128 128),(R u65 Z66 65)⟩,⟨Z1095,Z4892,Z1095,Z1095⟩,⟨Z2022,Z5865,Z2022,Z2022⟩,⟨Z2749,Z7198,Z2749,Z2749⟩⟩,⟨⟨(R u102 Z289 102),(R Z3980 u78 78),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1314,(R Z5179 u78 78),Z1314,Z1314⟩,⟨(R u43 Z2212 43),(R Z6570 u31 31),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2890 u128 128),(R (R (R Z7335 u16 16) u24 24) u31 31),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z469,Z4252,Z469,Z469⟩,⟨(R u93 Z1498 93),Z5311,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2329,Z6851,Z2329,Z2329⟩,⟨Z3098,(R (R Z7443 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R (R Z749 u16 16) u31 31),Z4718,(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨Z1837,Z5619,Z1837,Z1837⟩,⟨(R u49 Z2532 49),(R Z7012 u31 31),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3357,Z7584,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3760,(R (R Z7790 u64 64) u128 128),(R u65 Z126 65)⟩,⟨Z1127,(R Z5066 u78 78),Z1127,Z1127⟩,⟨Z2056,Z6148,Z2056,Z2056⟩,⟨(R u102 Z2779 102),Z7242,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R Z347 u87 87),(R Z4122 u78 78),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1334,(R Z5199 u84 84),Z1334,Z1334⟩,⟨(R u107 Z2234 107),Z6718,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2962,(R Z7364 u16 16),Z2962,Z2962⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),Z4350,(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨Z1519,(R Z5351 u84 84),Z1519,Z1519⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6919 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7478 u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4761 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1876,Z5643,Z1876,Z1876⟩,⟨(R u113 Z2604 113),(R Z7063 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3454,(R (R Z7631 u64 64) u128 128),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3540,(R Z7655 u24 24),(R u65 Z20 65)⟩,⟨(R Z932 u84 84),(R Z4794 u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u102 Z1970 102),Z5815,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2659,(R Z7149 u31 31),Z2659,Z2659⟩⟩,⟨⟨(R u1 Z195 1),Z3830,(R (R Z7851 u64 64) u128 128),(R u1 Z195 1)⟩,⟨(R u23 Z1161 23),(R Z5096 u78 78),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u102 Z2088 102),(R Z6286 u16 16),(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨(R Z2836 u87 87),(R Z7296 u16 16),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z385,(R Z4184 u78 78),Z385,Z385⟩,⟨Z1354,Z5245,Z1354,Z1354⟩,⟨(R u107 Z2274 107),Z6780,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2992,(R Z7403 u31 31),Z2992,Z2992⟩⟩,⟨⟨(R u76 Z611 76),Z4620,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R (R u32 (R (R (R Z1649 u16 16) u24 24) u31 31) 32) u64 64),(R Z5417 u84 84),(R (R u32 (R (R (R Z1649 u16 16) u24 24) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1649 u16 16) u24 24) u31 31) 32) u64 64)⟩,⟨(R u49 Z2496 49),(R Z6947 u24 24),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3205 u128 128),(R Z7523 u31 31),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3617,(R (R (R Z7684 u24 24) u64 64) u128 128),(R u1 Z38 1)⟩,⟨Z1003,Z4870,Z1003,Z1003⟩,⟨(R u102 Z1990 102),Z5853,(R u102 Z1990 102),(R u102 Z1990 102)⟩,⟨(R u113 Z2712 113),(R (R Z7176 u16 16) u24 24),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z261,Z3873,Z261,Z261⟩,⟨(R Z1279 u29 29),(R Z5160 u78 78),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2176,(R Z6470 u24 24),Z2176,Z2176⟩,⟨Z2869,(R (R Z7320 u16 16) u24 24),Z2869,Z2869⟩⟩,⟨⟨Z401,Z4233,Z401,Z401⟩,⟨(R u27 Z1422 27),Z5299,(R u27 Z1422 27),(R u27 Z1422 27)⟩,⟨(R u109 Z2316 109),(R Z6820 u24 24),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3047 u91 91),(R (R Z7426 u24 24) u31 31),(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4701,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u102 Z1775 102),Z5497,(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R u113 Z2519 113),(R Z6978 u24 24),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3261 u128 128),(R (R Z7560 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3686,(R (R Z7740 u64 64) u128 128),(R u65 Z70 65)⟩,⟨Z1103,Z4896,Z1103,Z1103⟩,⟨Z2032,Z5869,Z2032,Z2032⟩,⟨(R u102 Z2763 102),Z7210,(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R u23 Z303 23),Z4000,(R u23 Z303 23),(R u23 Z303 23)⟩,⟨Z1318,(R Z5183 u78 78),Z1318,Z1318⟩,⟨(R u43 Z2221 43),(R (R (R Z6626 u31 31) u64 64) u128 128),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u49 Z2902 49),(R (R Z7339 u16 16) u24 24),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4262 u84 84),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1503 93),(R Z5320 u84 84),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u45 Z2335 45),(R (R Z6873 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3102,Z7450,Z3102,Z3102⟩⟩,⟨⟨Z758,Z4722,Z758,Z758⟩,⟨Z1856,Z5624,Z1856,Z1856⟩,⟨(R u113 Z2552 113),Z7027,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3373,Z7599,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z139,Z3764,(R Z7805 u31 31),Z139⟩,⟨Z1132,(R Z5070 u78 78),Z1132,Z1132⟩,⟨Z2066,(R (R Z6230 u64 64) u128 128),Z2066,Z2066⟩,⟨Z2795,Z7251,Z2795,Z2795⟩⟩,⟨⟨(R Z351 u87 87),(R Z4132 u78 78),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1338,(R Z5205 u84 84),Z1338,Z1338⟩,⟨(R u107 Z2238 107),(R Z6732 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2971,(R Z7368 u16 16),Z2971,Z2971⟩⟩,⟨⟨(R u107 Z556 107),Z4364,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u32 Z1533 32),(R Z5401 u84 84),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6923 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7482 u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4765 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1880,Z5647,Z1880,Z1880⟩,⟨(R u113 Z2614 113),(R Z7083 u24 24),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3462,(R (R Z7635 u24 24) u31 31),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3557,(R (R Z7663 u24 24) u31 31),(R u65 Z24 65)⟩,⟨(R u27 (R u23 Z953 23) 27),(R Z4798 u84 84),(R u27 (R u23 Z953 23) 27),(R u27 (R u23 Z953 23) 27)⟩,⟨(R u102 Z1976 102),Z5840,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2666,Z7160,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z225 65),Z3847,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R (R u23 Z1170 23) u24 24) u31 31),(R Z5100 u78 78),(R (R (R u23 Z1170 23) u24 24) u31 31),(R (R (R u23 Z1170 23) u24 24) u31 31)⟩,⟨Z2092,(R Z6302 u24 24),Z2092,Z2092⟩,⟨Z2840,(R Z7303 u16 16),Z2840,Z2840⟩⟩,⟨⟨Z389,(R Z4192 u84 84),Z389,Z389⟩,⟨(R u27 Z1362 27),Z5280,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u107 (R u76 Z2278 76) 107),Z6789,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨Z2996,(R Z7411 u24 24),Z2996,Z2996⟩⟩,⟨⟨(R u76 Z615 76),Z4660,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5440,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2507 113),Z6961,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3209,(R (R Z7530 u64 64) u128 128),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3632,Z7691,(R u1 Z42 1)⟩,⟨(R Z1010 u24 24),Z4883,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u102 Z1994 102),Z5857,(R u102 Z1994 102),(R u102 Z1994 102)⟩,⟨(R u113 Z2719 113),(R Z7185 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z271 u38 38),Z3880,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R Z1304 u91 91),(R Z5164 u78 78),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2195,(R (R (R Z6490 u24 24) u64 64) u128 128),Z2195,Z2195⟩,⟨Z2876,(R Z7325 u16 16),Z2876,Z2876⟩⟩,⟨⟨(R u1 Z420 1),Z4240,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u32 Z1431 32),Z5303,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u109 Z2321 109),(R Z6826 u24 24),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3075 u64 64),(R Z7430 u24 24),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z693 u16 16),Z4705,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u43 Z1789 43),Z5501,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2524 49),Z6988,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3323,(R Z7567 u24 24),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3710,(R (R Z7765 u64 64) u128 128),(R u1 Z89 1)⟩,⟨Z1113,Z4900,Z1113,Z1113⟩,⟨Z2043,(R Z5984 u24 24),Z2043,Z2043⟩,⟨(R u102 Z2770 102),(R Z7228 u24 24),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u23 Z320 23),Z4034,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1322,(R Z5187 u78 78),Z1322,Z1322⟩,⟨(R u43 Z2225 43),(R (R Z6688 u64 64) u128 128),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u113 Z2934 113),(R Z7343 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z499 76),(R Z4296 u84 84),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1509 93),(R Z5324 u84 84),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R Z6880 u64 64) u128 128),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨(R u45 Z3108 45),Z7456,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z774,Z4728,Z774,Z774⟩,⟨Z1863,Z5635,Z1863,Z1863⟩,⟨(R u113 Z2556 113),(R (R Z7036 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3392,(R Z7608 u31 31),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3794,(R (R Z7822 u64 64) u128 128),(R Z162 u12 12)⟩,⟨Z1136,(R (R Z5075 u78 78) u84 84),Z1136,Z1136⟩,⟨(R u102 Z2076 102),(R Z6240 u16 16),(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨(R u23 Z2805 23),Z7263,(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨Z357,(R Z4156 u78 78),Z357,Z357⟩,⟨Z1342,Z5213,Z1342,Z1342⟩,⟨Z2242,Z6750,Z2242,Z2242⟩,⟨Z2976,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨(R u76 Z596 76),Z4450,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1538,(R Z5405 u84 84),Z1538,Z1538⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z6931 u16 16) u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3178,(R Z7489 u24 24),Z3178,Z3178⟩⟩,⟨⟨Z883,Z4771,Z883,Z883⟩,⟨Z1884,Z5651,Z1884,Z1884⟩,⟨Z2628,(R (R Z7106 u64 64) u128 128),Z2628,Z2628⟩,⟨Z3467,(R (R (R Z7642 u24 24) u64 64) u128 128),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3570,(R Z7673 u24 24),(R u65 Z28 65)⟩,⟨(R (R Z985 u84 84) u87 87),Z4829,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R u102 Z1982 102),Z5845,(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨(R Z2676 u84 84),(R (R Z7166 u64 64) u128 128),(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨(R u65 Z232 65),Z3859,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R (R Z1248 u84 84) u87 87) u96 96),(R Z5121 u78 78),(R (R (R Z1248 u84 84) u87 87) u96 96),(R (R (R Z1248 u84 84) u87 87) u96 96)⟩,⟨Z2100,(R (R Z6346 u64 64) u128 128),Z2100,Z2100⟩,⟨Z2852,(R Z7307 u16 16),Z2852,Z2852⟩⟩,⟨⟨Z393,Z4204,Z393,Z393⟩,⟨(R u27 Z1384 27),Z5284,(R u27 Z1384 27),(R u27 Z1384 27)⟩,⟨(R u45 Z2306 45),Z6795,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u43 Z3005 43),(R Z7415 u31 31),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u45 Z622 45),Z4674,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1754 u38 38),Z5478,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u113 Z2511 113),Z6966,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R (R Z3235 u31 31) u64 64),(R (R Z7538 u64 64) u128 128),(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3639,(R (R Z7704 u64 64) u128 128),(R u65 Z62 65)⟩,⟨(R u93 Z1076 93),Z4888,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2017,Z5861,Z2017,Z2017⟩,⟨Z2731,Z7191,Z2731,Z2731⟩⟩,⟨⟨(R u102 Z277 102),Z3884,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1310,(R Z5175 u78 78),Z1310,Z1310⟩,⟨Z2203,(R Z6538 u31 31),Z2203,Z2203⟩,⟨Z2885,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2885,Z2885⟩⟩,⟨⟨Z455,Z4246,Z455,Z455⟩,⟨(R u93 Z1494 93),Z5307,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2325 109),Z6845,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3082,Z7435,Z3082,Z3082⟩⟩,⟨⟨Z724,Z4712,Z724,Z724⟩,⟨(R u107 Z1827 107),Z5505,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2528 49),(R (R Z7000 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3328,(R Z7573 u24 24),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3724,Z7777,(R u65 Z115 65)⟩,⟨Z1123,(R (R Z5057 u78 78) u84 84),Z1123,Z1123⟩,⟨Z2048,(R Z6054 u24 24),Z2048,Z2048⟩,⟨Z2775,(R Z7234 u24 24),Z2775,Z2775⟩⟩,⟨⟨Z333,Z4044,Z333,Z333⟩,⟨Z1326,(R Z5191 u78 78),Z1326,Z1326⟩,⟨(R u107 Z2229 107),(R (R Z6710 u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2952,(R (R Z7354 u16 16) u31 31),Z2952,Z2952⟩⟩,⟨⟨Z512,(R Z4312 u84 84),Z512,Z512⟩,⟨(R u93 Z1515 93),(R Z5347 u84 84),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u109 (R u102 Z2363 102) 109),(R Z6901 u16 16),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨(R u45 Z3119 45),(R Z7463 u31 31),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u76 Z810 76),(R (R Z4752 u78 78) u84 84),(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1870,Z5639,Z1870,Z1870⟩,⟨(R u49 Z2576 49),(R Z7054 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3415,(R (R Z7622 u64 64) u128 128),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3810,(R (R Z7836 u64 64) u128 128),(R Z167 u12 12)⟩,⟨Z1140,(R (R Z5083 u78 78) u84 84),Z1140,Z1140⟩,⟨Z2080,(R Z6254 u16 16),Z2080,Z2080⟩,⟨Z2816,(R (R Z7282 u64 64) u128 128),Z2816,Z2816⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4168 u78 78),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1346,Z5219,Z1346,Z1346⟩,⟨(R u43 Z2247 43),(R (R Z6767 u16 16) u24 24),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2984,(R Z7390 u16 16),Z2984,Z2984⟩⟩,⟨⟨(R u76 Z603 76),Z4462,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u93 Z1554 93),(R Z5409 u84 84),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R Z2482 u128 128),Z6935,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3183,(R Z7503 u24 24),Z3183,Z3183⟩⟩,⟨⟨Z906,Z4779,Z906,Z906⟩,⟨Z1888,Z5804,Z1888,Z1888⟩,⟨Z2647,(R Z7113 u24 24),Z2647,Z2647⟩,⟨Z3493,(R Z7647 u24 24),Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3521,(R (R Z7652 u24 24) u31 31),(R u1 Z12 1)⟩,⟨Z928,(R Z4784 u84 84),Z928,Z928⟩,⟨(R u109 (R u102 Z1925 102) 109),Z5811,(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨Z2652,(R (R Z7136 u64 64) u128 128),Z2652,Z2652⟩⟩,⟨⟨(R u76 Z185 76),Z3826,(R (R Z7847 u64 64) u128 128),(R u76 Z185 76)⟩,⟨Z1146,(R Z5089 u78 78),Z1146,Z1146⟩,⟨Z2085,(R Z6276 u16 16),Z2085,Z2085⟩,⟨Z2830,(R Z7293 u16 16),Z2830,Z2830⟩⟩,⟨⟨Z382,(R Z4178 u78 78),Z382,Z382⟩,⟨Z1351,Z5242,Z1351,Z1351⟩,⟨(R u107 Z2271 107),(R Z6774 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2989,Z7398,Z2989,Z2989⟩⟩,⟨⟨(R u76 Z608 76),Z4612,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u32 (R (R (R Z1646 u16 16) u24 24) u31 31) 32),(R Z5414 u84 84),(R u32 (R (R (R Z1646 u16 16) u24 24) u31 31) 32),(R u32 (R (R (R Z1646 u16 16) u24 24) u31 31) 32)⟩,⟨(R u49 Z2490 49),Z6941,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3202,(R (R (R Z7511 u24 24) u64 64) u128 128),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3614,(R Z7679 u24 24),(R u65 Z34 65)⟩,⟨Z997,Z4835,Z997,Z997⟩,⟨(R u102 Z1987 102),Z5850,(R u102 Z1987 102),(R u102 Z1987 102)⟩,⟨(R u49 Z2682 49),(R Z7173 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z247,Z3864,Z247,Z247⟩,⟨(R (R Z1253 u84 84) u96 96),(R Z5126 u78 78),(R (R Z1253 u84 84) u96 96),(R (R Z1253 u84 84) u96 96)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6454 u24 24),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7315 u16 16),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z398,Z4228,Z398,Z398⟩,⟨(R u27 Z1417 27),Z5296,(R u27 Z1417 27),(R u27 Z1417 27)⟩,⟨(R u45 Z2311 45),(R Z6806 u24 24),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u107 Z3033 107),(R Z7423 u24 24),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u109 Z657 109),Z4696,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u102 Z1770 102),Z5494,(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u113 Z2516 113),(R Z6975 u24 24),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3255,(R (R Z7556 u64 64) u128 128),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3680,(R (R Z7731 u64 64) u128 128),(R u65 Z67 65)⟩,⟨Z1100,Z4893,Z1100,Z1100⟩,⟨Z2026,Z5866,Z2026,Z2026⟩,⟨Z2756,Z7200,Z2756,Z2756⟩⟩,⟨⟨(R u102 Z292 102),Z3982,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1315,(R Z5180 u78 78),Z1315,Z1315⟩,⟨(R u43 Z2213 43),(R (R Z6598 u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2891 u128 128),(R (R Z7336 u16 16) u24 24),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z477,(R Z4253 u84 84),Z477,Z477⟩,⟨(R u93 Z1499 93),Z5312,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2330 45),(R (R Z6855 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3099 u128 128),Z7444,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z752,Z4719,Z752,Z752⟩,⟨Z1849,Z5621,Z1849,Z1849⟩,⟨(R u113 Z2549 113),(R (R (R Z7015 u31 31) u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3359,(R (R Z7587 u64 64) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3761,(R (R Z7793 u64 64) u128 128),(R u65 Z127 65)⟩,⟨Z1128,(R Z5067 u78 78),Z1128,Z1128⟩,⟨Z2057,(R (R Z6166 u64 64) u128 128),Z2057,Z2057⟩,⟨(R u102 Z2780 102),Z7246,(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨Z348,(R Z4124 u78 78),Z348,Z348⟩,⟨Z1335,(R Z5202 u84 84),Z1335,Z1335⟩,⟨(R u107 Z2235 107),(R Z6719 u24 24),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2965,(R Z7365 u16 16),Z2965,Z2965⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),Z4352,(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨(R u32 Z1530 32),(R Z5388 u84 84),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6920 u16 16) u24 24),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u109 Z3143 109),Z7479,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4762 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1877,Z5644,Z1877,Z1877⟩,⟨(R u113 Z2605 113),(R Z7064 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3455,(R (R Z7632 u64 64) u128 128),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3542,(R Z7656 u24 24),(R u65 Z21 65)⟩,⟨(R Z933 u84 84),(R Z4795 u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u102 Z1972 102),Z5816,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2660,(R (R (R Z7151 u31 31) u64 64) u128 128),Z2660,Z2660⟩⟩,⟨⟨(R u1 Z200 1),Z3831,(R (R Z7852 u64 64) u128 128),(R u1 Z200 1)⟩,⟨(R u23 Z1164 23),(R Z5097 u78 78),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u102 Z2089 102),(R Z6288 u16 16),(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨(R Z2837 u87 87),(R Z7297 u16 16),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z386,(R Z4186 u78 78),Z386,Z386⟩,⟨Z1355,Z5246,Z1355,Z1355⟩,⟨(R u107 (R u76 Z2275 76) 107),(R Z6781 u24 24),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨Z2993,Z7407,Z2993,Z2993⟩⟩,⟨⟨(R u76 Z612 76),Z4652,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R (R u32 (R (R (R Z1650 u16 16) u24 24) u31 31) 32) u64 64),Z5437,(R (R u32 (R (R (R Z1650 u16 16) u24 24) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1650 u16 16) u24 24) u31 31) 32) u64 64)⟩,⟨(R u49 Z2499 49),(R (R Z6958 u64 64) u128 128),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R Z3206 u128 128),Z7525,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3618,(R (R (R Z7686 u24 24) u64 64) u128 128),(R u1 Z39 1)⟩,⟨Z1004,Z4873,Z1004,Z1004⟩,⟨(R u102 Z1991 102),Z5854,(R u102 Z1991 102),(R u102 Z1991 102)⟩,⟨(R u113 Z2713 113),(R Z7177 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z268,Z3874,Z268,Z268⟩,⟨(R u93 Z1286 93),(R Z5161 u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2177,(R Z6474 u24 24),Z2177,Z2177⟩,⟨Z2870,(R Z7321 u16 16),Z2870,Z2870⟩⟩,⟨⟨Z402,Z4234,Z402,Z402⟩,⟨(R u32 Z1424 32),Z5300,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u109 Z2317 109),(R (R Z6821 u24 24) u31 31),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3052,(R Z7427 u24 24),Z3052,Z3052⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4702,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u102 Z1776 102),Z5498,(R u102 Z1776 102),(R u102 Z1776 102)⟩,⟨(R u113 Z2521 113),(R Z6979 u24 24),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3262 u128 128),Z7561,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3688,(R (R (R Z7747 u31 31) u64 64) u128 128),(R u65 Z71 65)⟩,⟨Z1104,Z4897,Z1104,Z1104⟩,⟨Z2035,Z5870,Z2035,Z2035⟩,⟨Z2764,(R Z7215 u24 24),Z2764,Z2764⟩⟩,⟨⟨(R u23 Z308 23),Z4024,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1319,(R Z5184 u78 78),Z1319,Z1319⟩,⟨(R u43 Z2222 43),(R (R (R Z6628 u31 31) u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2921 113),(R (R Z7340 u16 16) u24 24),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z488 76),(R Z4280 u84 84),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1504 93),(R Z5321 u84 84),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u45 Z2336 45),Z6875,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3103 u128 128),Z7451,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z764,Z4723,Z764,Z764⟩,⟨Z1858,Z5632,Z1858,Z1858⟩,⟨(R u113 Z2553 113),(R (R Z7030 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3375,Z7600,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z141,Z3765,(R (R (R Z7807 u31 31) u64 64) u128 128),Z141⟩,⟨Z1133,(R Z5071 u78 78),Z1133,Z1133⟩,⟨Z2067,(R (R Z6232 u64 64) u128 128),Z2067,Z2067⟩,⟨(R u23 Z2796 23),Z7255,(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R Z352 u87 87),(R Z4138 u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1339,(R Z5206 u84 84),Z1339,Z1339⟩,⟨(R u107 Z2239 107),(R Z6736 u24 24),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2972,(R (R (R Z7369 u16 16) u64 64) u128 128),Z2972,Z2972⟩⟩,⟨⟨(R u76 Z592 76),Z4366,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u32 Z1534 32),(R Z5402 u84 84),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2435,(R Z6927 u16 16),Z2435,Z2435⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7485 u64 64) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4766 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1881,Z5648,Z1881,Z1881⟩,⟨(R u113 Z2616 113),Z7085,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3463,(R Z7638 u24 24),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3560,(R (R Z7665 u24 24) u31 31),(R u65 Z25 65)⟩,⟨(R u27 (R u23 Z954 23) 27),Z4810,(R u27 (R u23 Z954 23) 27),(R u27 (R u23 Z954 23) 27)⟩,⟨(R u102 Z1979 102),Z5841,(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨Z2668,(R (R Z7162 u64 64) u128 128),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z226 65),Z3848,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R (R u23 Z1172 23) u24 24) u31 31),(R Z5101 u78 78),(R (R (R u23 Z1172 23) u24 24) u31 31),(R (R (R u23 Z1172 23) u24 24) u31 31)⟩,⟨Z2093,(R Z6304 u24 24),Z2093,Z2093⟩,⟨Z2841,(R Z7304 u16 16),Z2841,Z2841⟩⟩,⟨⟨Z390,Z4194,Z390,Z390⟩,⟨(R (R u27 Z1381 27) u31 31),Z5281,(R (R u27 Z1381 27) u31 31),(R (R u27 Z1381 27) u31 31)⟩,⟨(R u45 Z2299 45),Z6790,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2997,Z7412,Z2997,Z2997⟩⟩,⟨⟨(R u76 Z616 76),Z4664,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5441,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2508 113),Z6962,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3210 u128 128),(R Z7531 u31 31),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3633,Z7695,(R u1 Z43 1)⟩,⟨(R Z1011 u24 24),Z4884,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u102 Z1995 102),Z5858,(R u102 Z1995 102),(R u102 Z1995 102)⟩,⟨(R u113 Z2720 113),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3881,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1307,(R Z5172 u78 78),Z1307,Z1307⟩,⟨Z2200,(R (R (R Z6492 u24 24) u64 64) u128 128),Z2200,Z2200⟩,⟨Z2878,(R Z7327 u16 16),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z437 65),Z4242,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u76 Z1455 76),Z5304,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u109 Z2322 109),(R Z6827 u24 24),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3077 u64 64),(R Z7432 u24 24),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z694 u16 16),Z4706,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u107 Z1815 107),Z5502,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2525 49),(R (R Z6991 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3324,(R Z7568 u24 24),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3715,(R (R Z7768 u64 64) u128 128),(R u1 Z91 1)⟩,⟨Z1114,Z4901,Z1114,Z1114⟩,⟨Z2044,(R (R Z6026 u64 64) u128 128),Z2044,Z2044⟩,⟨Z2771,(R Z7229 u24 24),Z2771,Z2771⟩⟩,⟨⟨Z328,Z4036,Z328,Z328⟩,⟨Z1323,(R Z5188 u78 78),Z1323,Z1323⟩,⟨(R u107 Z2226 107),(R (R Z6698 u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2942,(R Z7348 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R u76 Z500 76),(R Z4305 u84 84),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1510 93),(R Z5325 u84 84),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u109 Z2358 109),(R (R Z6882 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u45 Z3111 45),Z7457,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z775,Z4730,Z775,Z775⟩,⟨Z1866,Z5636,Z1866,Z1866⟩,⟨(R u113 Z2557 113),(R Z7037 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3395,(R (R Z7617 u64 64) u128 128),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z164,Z3795,(R (R Z7831 u64 64) u128 128),Z164⟩,⟨Z1137,(R (R Z5079 u78 78) u84 84),Z1137,Z1137⟩,⟨(R u102 Z2077 102),(R (R Z6246 u16 16) u24 24),(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨(R u23 Z2806 23),(R (R Z7264 u64 64) u128 128),(R u23 Z2806 23),(R u23 Z2806 23)⟩⟩,⟨⟨Z360,(R Z4162 u78 78),Z360,Z360⟩,⟨Z1343,Z5216,Z1343,Z1343⟩,⟨(R u43 Z2243 43),(R Z6764 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2978,(R Z7385 u16 16),Z2978,Z2978⟩⟩,⟨⟨(R u76 Z597 76),Z4452,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1539,(R Z5406 u84 84),Z1539,Z1539⟩,⟨(R (R Z2459 u16 16) u64 64),Z6932,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3180 u64 64),(R (R Z7500 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z894,Z4775,Z894,Z894⟩,⟨Z1885,Z5652,Z1885,Z1885⟩,⟨Z2633,(R Z7108 u24 24),Z2633,Z2633⟩,⟨Z3488,(R Z7643 u24 24),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3572,(R Z7674 u24 24),(R u65 Z29 65)⟩,⟨(R (R Z986 u84 84) u91 91),Z4831,(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨(R u102 Z1983 102),Z5846,(R u102 Z1983 102),(R u102 Z1983 102)⟩,⟨(R Z2677 u84 84),Z7167,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u65 Z233 65),Z3860,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R (R Z1249 u84 84) u87 87) u96 96),(R Z5122 u78 78),(R (R (R Z1249 u84 84) u87 87) u96 96),(R (R (R Z1249 u84 84) u87 87) u96 96)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6348 u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2861 u64 64),(R (R Z7308 u16 16) u24 24),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z394,Z4218,Z394,Z394⟩,⟨(R (R u27 Z1385 27) u31 31),Z5292,(R (R u27 Z1385 27) u31 31),(R (R u27 Z1385 27) u31 31)⟩,⟨(R u45 Z2307 45),Z6797,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u43 (R u27 Z3009 27) 43),Z7417,(R u43 (R u27 Z3009 27) 43),(R u43 (R u27 Z3009 27) 43)⟩⟩,⟨⟨(R u45 Z625 45),Z4676,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1755,Z5479,Z1755,Z1755⟩,⟨(R u113 Z2512 113),Z6967,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R (R Z3236 u31 31) u64 64),(R Z7541 u31 31),(R (R Z3236 u31 31) u64 64),(R (R Z3236 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3641,(R (R (R Z7711 u31 31) u64 64) u128 128),(R u65 Z63 65)⟩,⟨(R u93 Z1077 93),Z4889,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2018,Z5862,Z2018,Z2018⟩,⟨Z2734,Z7192,Z2734,Z2734⟩⟩,⟨⟨(R u102 Z283 102),Z3885,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1311,(R Z5176 u78 78),Z1311,Z1311⟩,⟨Z2204,(R Z6540 u31 31),Z2204,Z2204⟩,⟨(R Z2887 u128 128),(R (R Z7332 u16 16) u24 24),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z459,Z4247,Z459,Z459⟩,⟨(R u93 Z1495 93),Z5308,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2326 109),(R (R Z6847 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3087,Z7438,Z3087,Z3087⟩⟩,⟨⟨(R Z746 u16 16),Z4714,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u107 Z1828 107),Z5506,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2529 49),Z7003,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3337,(R Z7574 u24 24),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3756,(R (R Z7781 u64 64) u128 128),(R u65 Z117 65)⟩,⟨Z1124,(R Z5058 u78 78),Z1124,Z1124⟩,⟨Z2049,(R (R Z6098 u64 64) u128 128),Z2049,Z2049⟩,⟨(R u102 Z2776 102),(R (R (R Z7237 u24 24) u64 64) u128 128),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨Z335,Z4045,Z335,Z335⟩,⟨Z1327,(R Z5192 u78 78),Z1327,Z1327⟩,⟨(R u107 Z2230 107),(R (R Z6712 u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2958,(R Z7357 u16 16),Z2958,Z2958⟩⟩,⟨⟨(R u43 (R u27 Z528 27) 43),Z4318,(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,⟨(R u93 Z1516 93),(R Z5348 u84 84),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6902,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u109 Z3134 109),(R Z7464 u31 31),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z812,(R Z4753 u78 78),Z812,Z812⟩,⟨Z1873,Z5640,Z1873,Z1873⟩,⟨(R u49 Z2579 49),(R (R Z7056 u16 16) u24 24),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3417,(R (R Z7626 u64 64) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3813,(R (R Z7839 u64 64) u128 128),(R u76 Z172 76)⟩,⟨Z1142,(R (R Z5084 u78 78) u84 84),Z1142,Z1142⟩,⟨Z2081,(R Z6256 u16 16),Z2081,Z2081⟩,⟨Z2818,(R (R Z7286 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4170 u78 78),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1347,Z5220,Z1347,Z1347⟩,⟨(R u43 Z2248 43),(R Z6768 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2985,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2985,Z2985⟩⟩,⟨⟨(R u76 Z604 76),Z4464,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1563,(R Z5410 u84 84),Z1563,Z1563⟩,⟨Z2483,Z6936,Z2483,Z2483⟩,⟨(R Z3184 u64 64),(R (R Z7504 u24 24) u31 31),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z907,Z4780,Z907,Z907⟩,⟨Z1889,Z5805,Z1889,Z1889⟩,⟨Z2648,(R Z7114 u24 24),Z2648,Z2648⟩,⟨Z3495,(R Z7648 u24 24),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3536,(R Z7653 u24 24),(R u1 Z18 1)⟩,⟨(R Z930 u84 84),(R Z4786 u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u109 Z1930 109),Z5812,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2653,Z7140,Z2653,Z2653⟩⟩,⟨⟨(R Z190 u84 84),Z3827,(R (R Z7848 u64 64) u128 128),(R Z190 u84 84)⟩,⟨Z1147,(R Z5093 u78 78),Z1147,Z1147⟩,⟨(R u102 Z2086 102),(R Z6278 u16 16),(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨Z2834,(R Z7294 u16 16),Z2834,Z2834⟩⟩,⟨⟨Z383,(R Z4180 u78 78),Z383,Z383⟩,⟨Z1352,Z5243,Z1352,Z1352⟩,⟨(R u107 (R u76 Z2272 76) 107),(R Z6777 u16 16),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨Z2990,(R Z7399 u24 24),Z2990,Z2990⟩⟩,⟨⟨(R u76 Z609 76),Z4616,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R (R u32 (R (R Z1647 u24 24) u31 31) 32) u64 64),(R Z5415 u84 84),(R (R u32 (R (R Z1647 u24 24) u31 31) 32) u64 64),(R (R u32 (R (R Z1647 u24 24) u31 31) 32) u64 64)⟩,⟨(R u49 Z2491 49),Z6942,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3203,Z7517,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3615,(R (R (R Z7681 u24 24) u64 64) u128 128),(R u1 Z36 1)⟩,⟨Z998,Z4836,Z998,Z998⟩,⟨(R u102 Z1988 102),Z5851,(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨(R u49 Z2688 49),(R Z7174 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z249,Z3866,Z249,Z249⟩,⟨Z1254,(R Z5158 u78 78),Z1254,Z1254⟩,⟨Z2155,(R Z6458 u24 24),Z2155,Z2155⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7316 u16 16),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z399,Z4230,Z399,Z399⟩,⟨(R u32 (R u27 Z1418 27) 32),Z5297,(R u32 (R u27 Z1418 27) 32),(R u32 (R u27 Z1418 27) 32)⟩,⟨(R u109 Z2314 109),(R (R Z6817 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u107 Z3037 107),(R Z7424 u24 24),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u109 Z659 109),Z4698,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1772,Z5495,Z1772,Z1772⟩,⟨(R u113 Z2517 113),(R Z6976 u24 24),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3258 u128 128),Z7558,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3682,(R (R Z7732 u64 64) u128 128),(R u65 Z68 65)⟩,⟨Z1101,Z4894,Z1101,Z1101⟩,⟨Z2028,Z5867,Z2028,Z2028⟩,⟨(R Z2757 u38 38),(R (R Z7201 u64 64) u128 128),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨(R Z294 u78 78),Z3984,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1316,(R Z5181 u78 78),Z1316,Z1316⟩,⟨(R u43 Z2214 43),(R (R Z6600 u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2892 u128 128),(R (R Z7337 u16 16) u24 24),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z478,(R Z4254 u84 84),Z478,Z478⟩,⟨(R u93 Z1500 93),(R Z5314 u84 84),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u45 Z2332 45),(R Z6858 u31 31),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3100 u128 128),Z7447,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z755,Z4720,Z755,Z755⟩,⟨Z1850,Z5622,Z1850,Z1850⟩,⟨(R u113 Z2550 113),Z7022,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3363,Z7593,Z3363,Z3363⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3762,(R (R Z7795 u64 64) u128 128),(R u65 Z128 65)⟩,⟨Z1129,(R Z5068 u78 78),Z1129,Z1129⟩,⟨Z2058,(R Z6170 u16 16),Z2058,Z2058⟩,⟨Z2782,(R (R Z7247 u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨(R Z349 u87 87),(R (R Z4126 u78 78) u84 84),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1336,(R Z5203 u84 84),Z1336,Z1336⟩,⟨(R u107 Z2236 107),Z6727,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2968,(R Z7366 u16 16),Z2968,Z2968⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z4360,(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R u32 Z1531 32),(R Z5398 u84 84),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6921 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u109 Z3145 109),Z7480,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4763 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1878,Z5645,Z1878,Z1878⟩,⟨(R u113 Z2612 113),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3458,(R Z7633 u24 24),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3543,(R Z7657 u24 24),(R u65 Z22 65)⟩,⟨Z934,(R Z4796 u84 84),Z934,Z934⟩,⟨(R u102 Z1973 102),Z5838,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2662,Z7155,Z2662,Z2662⟩⟩,⟨⟨Z218,Z3832,Z218,Z218⟩,⟨(R u23 Z1167 23),(R Z5098 u78 78),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u102 Z2090 102),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u102 Z2090 102),(R u102 Z2090 102)⟩,⟨(R Z2838 u87 87),(R Z7298 u16 16),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z387,(R Z4188 u78 78),Z387,Z387⟩,⟨Z1358,Z5278,Z1358,Z1358⟩,⟨(R u107 Z2276 107),Z6784,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2994,Z7408,Z2994,Z2994⟩⟩,⟨⟨(R u76 Z613 76),Z4654,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R (R u32 (R (R Z1651 u16 16) u24 24) 32) u64 64),Z5438,(R (R u32 (R (R Z1651 u16 16) u24 24) 32) u64 64),(R (R u32 (R (R Z1651 u16 16) u24 24) 32) u64 64)⟩,⟨(R u49 Z2505 49),(R Z6959 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3207 u128 128),Z7526,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3619,(R (R (R Z7687 u24 24) u64 64) u128 128),(R u1 Z40 1)⟩,⟨Z1005,Z4874,Z1005,Z1005⟩,⟨(R u102 Z1992 102),Z5855,(R u102 Z1992 102),(R u102 Z1992 102)⟩,⟨(R u113 Z2714 113),(R Z7178 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3875,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u93 Z1287 93),(R Z5162 u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2178,(R Z6476 u24 24),Z2178,Z2178⟩,⟨Z2872,(R Z7322 u16 16),Z2872,Z2872⟩⟩,⟨⟨Z405,Z4236,Z405,Z405⟩,⟨(R u32 Z1426 32),Z5301,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u109 Z2319 109),(R Z6824 u24 24),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3067,(R Z7428 u24 24),Z3067,Z3067⟩⟩,⟨⟨Z688,Z4703,Z688,Z688⟩,⟨Z1781,Z5499,Z1781,Z1781⟩,⟨Z2522,(R Z6980 u24 24),Z2522,Z2522⟩,⟨Z3263,(R (R Z7563 u64 64) u128 128),Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z87,Z3707,(R (R Z7758 u64 64) u128 128),Z87⟩,⟨Z1105,Z4898,Z1105,Z1105⟩,⟨Z2038,Z5871,Z2038,Z2038⟩,⟨(R u102 Z2768 102),(R (R Z7226 u64 64) u128 128),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨Z309,Z4030,Z309,Z309⟩,⟨Z1320,(R Z5185 u78 78),Z1320,Z1320⟩,⟨(R u43 Z2223 43),(R (R Z6650 u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2924 113),(R (R Z7341 u16 16) u24 24),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4288 u84 84),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1506 93),(R Z5322 u84 84),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u45 Z2339 45),Z6876,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3104 u128 128),(R (R Z7452 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z772,Z4724,Z772,Z772⟩,⟨Z1860,Z5633,Z1860,Z1860⟩,⟨(R u113 Z2554 113),(R (R Z7033 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3378,Z7601,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z157,Z3773,(R (R (R Z7811 u31 31) u64 64) u128 128),Z157⟩,⟨Z1134,(R Z5072 u78 78),Z1134,Z1134⟩,⟨Z2068,(R Z6234 u16 16),Z2068,Z2068⟩,⟨(R u23 Z2797 23),(R (R Z7256 u64 64) u128 128),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨Z353,(R Z4140 u78 78),Z353,Z353⟩,⟨Z1340,(R Z5207 u84 84),Z1340,Z1340⟩,⟨(R u107 Z2240 107),Z6745,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2973,(R (R (R (R Z7376 u16 16) u31 31) u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨(R u76 Z593 76),Z4368,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u32 Z1535 32),(R Z5403 u84 84),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R Z2456 u64 64),(R Z6928 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3158,(R (R Z7487 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4767 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1882,Z5649,Z1882,Z1882⟩,⟨(R u113 Z2617 113),(R (R Z7094 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3464,(R Z7639 u24 24),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3561,(R (R (R (R Z7666 u24 24) u31 31) u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R (R (R Z983 u84 84) u87 87) u91 91),Z4811,(R (R (R Z983 u84 84) u87 87) u91 91),(R (R (R Z983 u84 84) u87 87) u91 91)⟩,⟨(R u102 Z1980 102),Z5842,(R u102 Z1980 102),(R u102 Z1980 102)⟩,⟨Z2671,Z7163,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z227 65),Z3854,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R (R u23 Z1173 23) u24 24) u31 31),(R Z5118 u78 78),(R (R (R u23 Z1173 23) u24 24) u31 31),(R (R (R u23 Z1173 23) u24 24) u31 31)⟩,⟨Z2094,(R Z6318 u31 31),Z2094,Z2094⟩,⟨Z2843,(R Z7305 u16 16),Z2843,Z2843⟩⟩,⟨⟨Z391,Z4196,Z391,Z391⟩,⟨(R (R u27 Z1382 27) u31 31),Z5282,(R (R u27 Z1382 27) u31 31),(R (R u27 Z1382 27) u31 31)⟩,⟨(R u45 Z2300 45),(R (R Z6792 u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2998,Z7413,Z2998,Z2998⟩⟩,⟨⟨(R u76 Z617 76),Z4668,(R u76 Z617 76),(R u76 Z617 76)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5442,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2509 113),(R Z6963 u31 31),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3211,Z7534,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3635,(R (R Z7696 u64 64) u128 128),(R u1 Z44 1)⟩,⟨Z1042,Z4885,Z1042,Z1042⟩,⟨Z1996,Z5859,Z1996,Z1996⟩,⟨(R u113 Z2725 113),Z7189,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3882,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1308,(R Z5173 u78 78),Z1308,Z1308⟩,⟨Z2201,(R (R Z6530 u64 64) u128 128),Z2201,Z2201⟩,⟨Z2879,(R Z7328 u16 16),Z2879,Z2879⟩⟩,⟨⟨(R u65 Z440 65),Z4244,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R Z1461 u84 84) u91 91) u96 96),Z5305,(R (R (R Z1461 u84 84) u91 91) u96 96),(R (R (R Z1461 u84 84) u91 91) u96 96)⟩,⟨(R u109 Z2323 109),(R (R (R Z6828 u24 24) u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3078 u64 64),(R (R (R Z7433 u24 24) u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z695 u16 16),Z4707,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u107 Z1818 107),Z5503,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2526 49),Z6995,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3325,(R Z7569 u24 24),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3716,(R (R (R Z7775 u31 31) u64 64) u128 128),(R u1 Z100 1)⟩,⟨Z1115,Z4902,Z1115,Z1115⟩,⟨Z2046,(R (R Z6028 u64 64) u128 128),Z2046,Z2046⟩,⟨(R u102 Z2772 102),(R (R Z7230 u24 24) u31 31),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨Z330,Z4040,Z330,Z330⟩,⟨Z1324,(R Z5189 u78 78),Z1324,Z1324⟩,⟨(R u107 Z2227 107),(R (R Z6700 u64 64) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2946,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u76 Z501 76),(R Z4307 u84 84),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1513 93),(R Z5326 u84 84),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (R Z6883 u64 64) u128 128),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨(R u45 Z3113 45),Z7459,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z776,Z4732,Z776,Z776⟩,⟨Z1867,Z5637,Z1867,Z1867⟩,⟨(R u113 Z2558 113),(R Z7045 u31 31),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3397,Z7618,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3799,(R (R Z7832 u64 64) u128 128),(R Z165 u12 12)⟩,⟨Z1138,(R (R Z5081 u78 78) u84 84),Z1138,Z1138⟩,⟨(R u102 Z2078 102),(R Z6250 u16 16),(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨(R u23 Z2807 23),(R (R (R Z7271 u31 31) u64 64) u128 128),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨Z366,(R Z4164 u78 78),Z366,Z366⟩,⟨Z1344,Z5217,Z1344,Z1344⟩,⟨(R u43 Z2244 43),(R Z6765 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2979,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2979,Z2979⟩⟩,⟨⟨(R u76 Z599 76),Z4454,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1550 93),(R Z5407 u84 84),(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6933,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3181 u64 64),(R Z7501 u24 24),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z904,Z4777,Z904,Z904⟩,⟨Z1886,Z5797,Z1886,Z1886⟩,⟨Z2645,(R Z7109 u24 24),Z2645,Z2645⟩,⟨Z3489,(R (R Z7644 u24 24) u31 31),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3575,(R Z7675 u24 24),(R u65 Z30 65)⟩,⟨Z991,Z4832,Z991,Z991⟩,⟨(R u102 Z1984 102),Z5847,(R u102 Z1984 102),(R u102 Z1984 102)⟩,⟨(R Z2678 u84 84),(R (R Z7169 u64 64) u128 128),(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R u65 Z237 65),Z3861,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1250 u84 84) u87 87),(R Z5123 u78 78),(R (R Z1250 u84 84) u87 87),(R (R Z1250 u84 84) u87 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6356 u24 24),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z7309 u16 16),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z395,Z4219,Z395,Z395⟩,⟨Z1413,Z5293,Z1413,Z1413⟩,⟨(R u45 Z2308 45),(R Z6798 u31 31),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u43 (R u27 Z3018 27) 43),Z7418,(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨(R u45 Z627 45),Z4680,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R Z1756 u38 38),Z5489,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u113 Z2513 113),(R (R Z6970 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3237 u31 31),(R (R (R Z7545 u31 31) u64 64) u128 128),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3654,(R (R Z7722 u64 64) u128 128),(R u65 Z64 65)⟩,⟨(R u93 Z1088 93),Z4890,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2020,Z5863,Z2020,Z2020⟩,⟨Z2736,Z7193,Z2736,Z2736⟩⟩,⟨⟨Z285,Z3886,Z285,Z285⟩,⟨Z1312,(R Z5177 u78 78),Z1312,Z1312⟩,⟨Z2205,(R (R Z6566 u64 64) u128 128),Z2205,Z2205⟩,⟨(R Z2888 u128 128),(R (R Z7333 u16 16) u24 24),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z465,Z4248,Z465,Z465⟩,⟨(R u93 Z1496 93),Z5309,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2327 109),Z6849,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3092,Z7440,Z3092,Z3092⟩⟩,⟨⟨(R (R Z747 u16 16) u31 31),Z4716,(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨(R u107 Z1830 107),Z5507,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2530 49),Z7005,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3352,(R Z7576 u24 24),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3758,Z7782,(R u65 Z118 65)⟩,⟨Z1125,(R Z5060 u78 78),Z1125,Z1125⟩,⟨Z2054,(R (R Z6100 u64 64) u128 128),Z2054,Z2054⟩,⟨(R u102 Z2777 102),Z7238,(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨Z341,Z4046,Z341,Z341⟩,⟨Z1330,(R Z5193 u84 84),Z1330,Z1330⟩,⟨(R u107 Z2232 107),(R Z6715 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2959,(R Z7360 u16 16),Z2959,Z2959⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z4334,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u93 Z1517 93),(R Z5349 u84 84),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6916 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u109 Z3137 109),(R (R (R Z7467 u31 31) u64 64) u128 128),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u76 Z821 76),(R Z4755 u78 78),(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z1874,Z5641,Z1874,Z1874⟩,⟨(R u113 Z2602 113),(R Z7057 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3451,Z7627,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3816,(R (R Z7841 u64 64) u128 128),(R u76 Z176 76)⟩,⟨Z1143,(R (R Z5085 u78 78) u84 84),Z1143,Z1143⟩,⟨Z2082,(R Z6258 u16 16),Z2082,Z2082⟩,⟨Z2819,(R (R Z7289 u64 64) u128 128),Z2819,Z2819⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4172 u78 78),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1348,Z5221,Z1348,Z1348⟩,⟨(R u43 Z2250 43),(R Z6769 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2986,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2986,Z2986⟩⟩,⟨⟨(R u76 Z605 76),Z4468,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R (R Z1571 u78 78) u96 96),(R Z5411 u84 84),(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨(R Z2484 u128 128),Z6937,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3189,(R Z7507 u24 24),Z3189,Z3189⟩⟩,⟨⟨Z908,Z4781,Z908,Z908⟩,⟨Z1890,Z5806,Z1890,Z1890⟩,⟨Z2649,(R Z7115 u24 24),Z2649,Z2649⟩,⟨Z3496,(R Z7649 u24 24),Z3496,Z3496⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38094 ok38094)
