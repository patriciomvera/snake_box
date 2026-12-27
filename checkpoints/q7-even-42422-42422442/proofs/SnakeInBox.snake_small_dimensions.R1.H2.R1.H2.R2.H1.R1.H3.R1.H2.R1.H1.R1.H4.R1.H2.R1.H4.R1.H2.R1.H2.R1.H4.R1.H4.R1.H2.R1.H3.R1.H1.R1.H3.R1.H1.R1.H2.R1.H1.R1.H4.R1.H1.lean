import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s28588 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522881) (lf 57349) (lf 57349)) (node (lf 1466531) (lf 16107044880) (lf 1466531) (lf 1466531)) (node (lf 8560262142083443769540) (lf 131956428636256) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577847527) (lf 9003074038853966594068) (lf 16577847527) (lf 16577847527))) (node (node (lf 110511187370119) (lf 3449251) (lf 110511187370119) (lf 110511187370119)) (node (lf 7315267627) (lf 109961363914776) (lf 7315267627) (lf 7315267627)) (node (lf 1712209) (lf 950367282910494732) (lf 1712209) (lf 1712209)) (node (lf 16175194319) (lf 101166478721066) (lf 16175194319) (lf 16175194319))) (node (node (lf 44533509398543) (lf 11274616867) (lf 44533509398543) (lf 44533509398543)) (node (lf 134702322573477) (lf 98966650126366) (lf 134702322573477) (lf 134702322573477)) (node (lf 2023641) (lf 1071984262045827155) (lf 2023641) (lf 2023641)) (node (lf 17114783975) (lf 8781713133058793504830) (lf 17114783975) (lf 17114783975))) (node (node (lf 88520954929301) (lf 1008922871206674499) (lf 88520954929301) (lf 88520954929301)) (node (lf 175926223028280) (lf 112162266251316) (lf 175926223028280) (lf 175926223028280)) (node (lf 1040479) (lf 93467883945996) (lf 1040479) (lf 1040479)) (lf 3162383))) (node (node (node (lf 1335443) (lf 3490125) (lf 1335443) (lf 1335443)) (node (lf 11342766215) (lf 1144019866924613648) (lf 11342766215) (lf 11342766215)) (node (lf 1679437) (lf 1080966173204283450) (lf 1679437) (lf 1679437)) (node (lf 108807751488355205353373736) (lf 936846589766008882) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 10403029131) (lf 107213658325008) (lf 10403029131) (lf 10403029131)) (node (lf 16040419471) (lf 7600923333064909127704) (lf 16040419471) (lf 16040419471)) (node (lf 62128917192777) (lf 127558315409512) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722695729) (lf 1098979471933243440) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12013756563) (lf 1008913530995081268) (lf 12013756563) (lf 12013756563)) (node (lf 66524816023593) (lf 837756400163045406) (lf 66524816023593) (lf 66524816023593)) (node (lf 6510288921) (lf 738665108900970504) (lf 6510288921) (lf 6510288921)) (lf 2056435)) (node (node (lf 7969822190145161560200) (lf 918817891967762448) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 55530505183301) (lf 9371810779537410097204) (lf 55530505183301) (lf 55530505183301)) (node (lf 843877) (lf 9002839847275296391180) (lf 843877) (lf 843877)) (lf 3408153))) (node (node (node (lf 11074084997) (lf 3359067) (lf 11074084997) (lf 11074084997)) (node (lf 26940786647049) (lf 1144037459110920208) (lf 26940786647049) (lf 26940786647049)) (node (lf 130306155323589) (lf 8265060189303468556360) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449960491) (lf 91270471270436) (lf 7449960491) (lf 7449960491))) (node (node (lf 1946263557) (lf 13087473688) (lf 1946263557) (lf 1946263557)) (node (lf 35737416572945) (lf 864783491727163420) (lf 35737416572945) (lf 35737416572945)) (node (lf 1008921229322191048) (lf 1826864) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1990771) (lf 1099005860212703280) (lf 1990771) (lf 1990771))) (node (node (lf 117110136283283) (lf 16107462768) (lf 117110136283283) (lf 117110136283283)) (node (lf 11585104751532957843482) (lf 98967321215016) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 614427) (lf 127552476479496) (lf 614427) (lf 614427)) (lf 14093884496544365527102)) (node (node (lf 1279072873654468620) (lf 10603446288) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1630279) (lf 131953878499386) (lf 1630279) (lf 1630279)) (node (lf 1925315) (lf 93468018163726) (lf 1925315) (lf 1925315)) (lf 3522847))) (node (node (node (lf 10134610055) (lf 3309929) (lf 10134610055) (lf 10134610055)) (node (lf 128105521160357) (lf 711652312061558808) (lf 128105521160357) (lf 128105521160357)) (node (lf 61028331806735) (lf 1080987063925211232) (lf 61028331806735) (lf 61028331806735)) (node (lf 15906726093) (lf 130852890460196) (lf 15906726093) (lf 15906726093))) (node (node (lf 9961593097067841052682) (lf 109964249595932) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 8929061900174174208146) (lf 17046683676) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8117540287063797563540) (lf 14966980688) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 64328208916533) (lf 129755123646526) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 10256524826167014998022) (lf 102262634922019) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 35738356244511) (lf 7822284270745919422504) (lf 35738356244511) (lf 35738356244511)) (node (lf 9224371956932425629850) (lf 765699906978791436) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 16175079617)) (node (node (lf 8191210140627843072142) (lf 92367030124560) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 99135754527527676485877828) (lf 139651399532616) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638241477) (lf 93468420816916) (lf 15638241477) (lf 15638241477)) (lf 3162419)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260741) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517145063557) (lf 900822184887795728) (lf 99517145063557) (lf 99517145063557)) (node (lf 8560262142083443769480) (lf 139654083887216) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15503777959) (lf 936838893184614436) (lf 15503777959) (lf 15503777959))) (node (node (lf 110512261111941) (lf 3187075) (lf 110512261111941) (lf 110512261111941)) (node (lf 3288637453) (lf 123155503644696) (lf 3288637453) (lf 3288637453)) (node (lf 53331750412361) (lf 14161133582) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114718439) (lf 127554758180906) (lf 17114718439) (lf 17114718439))) (node (node (lf 44533509398537) (lf 1008913530189774888) (lf 44533509398537) (lf 44533509398537)) (node (lf 134702322458773) (lf 105563719991326) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728663) (lf 6124949611188743929864) (lf 1728663) (lf 1728663)) (lf 66528306077753)) (node (node (lf 101715631349909) (lf 1144037463741677664) (lf 101715631349909) (lf 101715631349909)) (node (lf 12953575609) (lf 131953475846196) (lf 12953575609) (lf 12953575609)) (node (lf 2089183) (lf 9395634188) (lf 2089183) (lf 2089183)) (lf 3326223))) (node (node (node (lf 872488965) (lf 3457359) (lf 872488965) (lf 872488965)) (node (lf 1384489) (lf 109959216431120) (lf 1384489) (lf 1384489)) (node (lf 59928551661581) (lf 8855337980866691924032) (lf 59928551661581) (lf 59928551661581)) (node (lf 132506789388489) (lf 13959954512) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11476787339) (lf 1597456) (lf 11476787339) (lf 11476787339)) (node (lf 16040583311) (lf 9371810764144247308312) (lf 16040583311) (lf 16040583311)) (node (lf 101553310987325458780586000) (lf 1004403882979688484) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 13577312605488242360368) (lf 15570108464) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 29139004497941) (lf 12483584058) (lf 29139004497941) (lf 29139004497941)) (node (lf 11511308769138242388008) (lf 7600923336363444011038) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 15101272277) (lf 747672308155727880) (lf 15101272277) (lf 15101272277)) (lf 17114816699)) (node (node (lf 1946378251) (lf 83570936971280) (lf 1946378251) (lf 1946378251)) (node (lf 117111747322053) (lf 918833288083767348) (lf 117111747322053) (lf 117111747322053)) (node (lf 942187) (lf 127552744914956) (lf 942187) (lf 942187)) (lf 3522841))) (node (node (node (lf 13221601413) (lf 3408225) (lf 13221601413) (lf 13221601413)) (node (lf 57727112224777) (lf 10200776728) (lf 57727112224777) (lf 57727112224777)) (node (lf 130306155323533) (lf 8265096218100487585864) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726091) (lf 8707628904894762926116) (lf 15906726091) (lf 15906726091))) (node (node (lf 112159649513604) (lf 954870333587488792) (lf 112159649513604) (lf 112159649513604)) (node (lf 11216124835161333628944) (lf 918833285130780700) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 696403) (lf 127557509644336) (lf 696403) (lf 696403)) (node (lf 16577896691) (lf 127555295051826) (lf 16577896691) (lf 16577896691))) (node (node (lf 117110136283269) (lf 1335416) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015911276699) (lf 105564391079976) (lf 105015911276699) (lf 105015911276699)) (node (lf 1810643) (lf 720654015100207116) (lf 1810643) (lf 1810643)) (lf 17114816703)) (node (node (lf 34636696838159) (lf 918821190502694928) (lf 34636696838159) (lf 34636696838159)) (node (lf 13893181639) (lf 112163071557696) (lf 13893181639) (lf 13893181639)) (node (lf 8929278100447367282850) (lf 936826793187737614) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3309861))) (node (node (node (lf 1122313) (lf 3342703) (lf 1122313) (lf 1122313)) (node (lf 1044936279962468516) (lf 7084306412609045069848) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 100949364644900102929465358) (lf 1004393985495842824) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906676941) (lf 1044926379994775590) (lf 15906676941) (lf 15906676941))) (node (node (lf 113810124955787) (lf 123158389325852) (lf 113810124955787) (lf 113810124955787)) (node (lf 31339638579221) (lf 954875276826345500) (lf 31339638579221) (lf 31339638579221)) (node (lf 729159) (lf 15839420524) (lf 729159) (lf 729159)) (node (lf 16443662549) (lf 127556503011396) (lf 16443662549) (lf 16443662549))) (node (node (lf 10671546515) (lf 1008913531800387648) (lf 10671546515) (lf 10671546515)) (node (lf 1432179870104240158) (lf 7600959370658021179432) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 6510321693) (lf 882793497290637324) (lf 6510321693) (lf 6510321693)) (lf 3227907)) (node (node (lf 123708011454623) (lf 900818886352863248) (lf 123708011454623) (lf 123708011454623)) (node (lf 99135754527527676485861384) (lf 131955086458956) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906676901) (lf 936830091722620948) (lf 15906676901) (lf 15906676901)) (lf 3277113)))) (node (node (node (node (lf 1335429) (lf 3408201) (lf 1335429) (lf 1335429)) (node (lf 1026919682362613922) (lf 1080966172666970128) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 5302214667) (lf 7527172404258653405242) (lf 5302214667) (lf 5302214667)) (node (lf 66528037642341) (lf 93469226172458) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 900812293645844612) (lf 3383707) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11068532859376584917004) (lf 7084387477402337886232) (lf 11068532859376584917004) (lf 11068532859376584917004)) (node (lf 53331750412305) (lf 14966489108) (lf 53331750412305) (lf 53331750412305)) (node (lf 1974385) (lf 828760191729549360) (lf 1974385) (lf 1974385))) (node (node (lf 10035389090457605750792) (lf 1144021519011135528) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1098977826827436180) (lf 116558836432926) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2023575) (lf 8559919828922833928200) (lf 2023575) (lf 2023575)) (lf 13872496543863466033208)) (node (node (lf 101715631349897) (lf 83564762955792) (lf 101715631349897) (lf 101715631349897)) (node (lf 565315) (lf 7600896326860307644468) (lf 565315) (lf 565315)) (node (lf 12986944728738600517712) (lf 1062926485121531916) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3490065))) (node (node (node (lf 1409392645) (lf 3375445) (lf 1409392645) (lf 1409392645)) (node (lf 57727112241189) (lf 1080976068271767568) (lf 57727112241189) (lf 57727112241189)) (node (lf 100344827939109294114897932) (lf 8855355995265201438784) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1080992019110461640) (lf 16375873652) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1155085) (lf 113260637044752) (lf 1155085) (lf 1155085)) (node (lf 130854635782286) (lf 8855364980474223640600) (lf 130854635782286) (lf 130854635782286)) (node (lf 132505178595533) (lf 122606686961702) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192107217) (lf 936853181466918960) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 46731190509573) (lf 13087801408) (lf 46731190509573) (lf 46731190509573)) (node (lf 101716973658265) (lf 9371846796239801221150) (lf 101716973658265) (lf 101716973658265)) (node (lf 15101272217) (lf 93467615510536) (lf 15101272217) (lf 15101272217)) (lf 2056429)) (node (node (lf 10671579275) (lf 105557411463184) (lf 10671579275) (lf 10671579275)) (node (lf 117111478853765) (lf 1008905280631341108) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990885) (lf 7674701295563557027852) (lf 1990885) (lf 1990885)) (lf 3473693))) (node (node (node (lf 7231862348606289805445) (lf 3514795) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57728185999369) (lf 1008889885857382424) (lf 57728185999369) (lf 57728185999369)) (node (lf 130306960629901) (lf 8855446073854818779212) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040943787) (lf 1062939679261065252) (lf 16040943787) (lf 16040943787))) (node (node (lf 13691363460) (lf 83570937323544) (lf 13691363460) (lf 13691363460)) (node (lf 11289920812058490978322) (lf 12482723868) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1990867) (lf 14161477688) (lf 1990867) (lf 1990867)) (node (lf 16846315699) (lf 104465953177656) (lf 16846315699) (lf 16846315699))) (node (node (lf 954862087049461892) (lf 17046986878) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 138001260109995) (lf 123156577386536) (lf 138001260109995) (lf 138001260109995)) (node (lf 2056415) (lf 7674485122781442850828) (lf 2056415) (lf 2056415)) (lf 2089201)) (node (node (lf 10551960982613777367054) (lf 86869471903760) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 13893165191) (lf 131954281152576) (lf 13893165191) (lf 13893165191)) (node (lf 7047258181) (lf 114358739402766) (lf 7047258181) (lf 7047258181)) (lf 3309863))) (node (node (node (lf 22541666230281) (lf 3506545) (lf 22541666230281) (lf 22541666230281)) (node (lf 1400875) (lf 7527082313574408159256) (lf 1400875) (lf 1400875)) (node (lf 131405666967695) (lf 1062965519663857672) (lf 131405666967695) (lf 131405666967695)) (node (lf 69826572574799) (lf 129753513033766) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 13892706439) (lf 10603487262) (lf 13892706439) (lf 13892706439)) (node (lf 64324987412501) (lf 954876376337989660) (lf 64324987412501) (lf 64324987412501)) (node (lf 778263) (lf 15973736558) (lf 778263) (lf 778263)) (node (lf 16443416757) (lf 130855843250256) (lf 16443416757) (lf 16443416757))) (node (node (lf 31337759301653) (lf 1008916280780783688) (lf 31337759301653) (lf 31337759301653)) (node (lf 12819325087) (lf 900812292504485928) (lf 12819325087) (lf 12819325087)) (node (lf 15101305045) (lf 738667307924226060) (lf 15101305045) (lf 15101305045)) (lf 3326211)) (node (node (lf 123158188531864) (lf 1144013269854748688) (lf 123158188531864) (lf 123158188531864)) (node (lf 128107132035269) (lf 123159127523406) (lf 128107132035269) (lf 128107132035269)) (node (lf 1892455) (lf 8707664924895688933396) (lf 1892455) (lf 1892455)) (lf 3162431)))) (node (node (node (node (lf 1597575) (lf 3244363) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 927847081589604368) (lf 1368103) (lf 1368103)) (node (lf 13758980235) (lf 8855364999165921312826) (lf 13758980235) (lf 13758980235)) (node (lf 66527500509225) (lf 127554087092272) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 5033271307) (lf 3506559) (lf 5033271307) (lf 5033271307)) (node (lf 11476983951) (lf 8855274908481676066840) (lf 11476983951) (lf 11476983951)) (node (lf 44535388905489) (lf 14966587440) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129856913489) (lf 12348489776) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10134659219) (lf 13087703092) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023605) (lf 139648580960286) (lf 66524816023605) (lf 66524816023605)) (node (lf 8120901717) (lf 87970057420808) (lf 8120901717) (lf 8120901717)) (lf 8523833459)) (node (node (lf 7969714099905612644488) (lf 10200743952) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1630403) (lf 7600923348458071916596) (lf 1630403) (lf 1630403)) (node (lf 15101272273) (lf 97865930522636) (lf 15101272273) (lf 15101272273)) (lf 3277077))) (node (node (node (lf 4630683653) (lf 3539285) (lf 4630683653) (lf 4630683653)) (node (lf 31338833174537) (lf 1080977167783411728) (lf 31338833174537) (lf 31338833174537)) (node (lf 130305886871749) (lf 8855365002464456196160) (lf 130305886871749) (lf 130305886871749)) (node (lf 1080992019110232232) (lf 1071984265401319528) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 15944059559941) (lf 139648916504592) (lf 15944059559941) (lf 15944059559941)) (node (lf 7583703081) (lf 9372026936926361485336) (lf 7583703081) (lf 7583703081)) (node (lf 123709085556937) (lf 14966669354) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507057856721) (lf 936856480001851440) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 83418980840616371454885892) (lf 14228676692) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 105565532782744) (lf 9371900839435329765406) (lf 105565532782744) (lf 105565532782744)) (node (lf 761883) (lf 101164197019656) (lf 761883) (lf 761883)) (lf 137455329968348)) (node (node (lf 837756402512576650) (lf 131948911755280) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 7822338331541218279556) (lf 112162668904506) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990887) (lf 666610813397794830) (lf 1990887) (lf 1990887)) (lf 3408159))) (node (node (node (lf 9597689991) (lf 3228003) (lf 9597689991) (lf 9597689991)) (node (lf 101716168335497) (lf 86871619387416) (lf 101716168335497) (lf 101716168335497)) (node (lf 8707854109071898132620) (lf 8855446074954330406990) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941613) (lf 107763145932836) (lf 1941613) (lf 1941613))) (node (node (lf 17043571204103) (lf 1335324) (lf 17043571204103) (lf 17043571204103)) (node (lf 133603213598867) (lf 14227767324) (lf 133603213598867) (lf 133603213598867)) (node (lf 102762974726248130400632900) (lf 14966833214) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 66528306159669) (lf 134152767569976) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 2080579607) (lf 900827140340645946) (lf 2080579607) (lf 2080579607)) (node (lf 1126004372998013082) (lf 7600896320263237877800) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1728667) (lf 81373255860236) (lf 1728667) (lf 1728667)) (lf 17114603713)) (node (node (lf 105014166282383) (lf 918826688060915728) (lf 105014166282383) (lf 105014166282383)) (node (lf 57729796874309) (lf 116561655005256) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852564517) (lf 87970862727188) (lf 7852564517) (lf 7852564517)) (lf 3391789))) (node (node (node (lf 79790579942186610048679940) (lf 3252619) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 15771984011) (lf 810731503863889944) (lf 15771984011) (lf 15771984011)) (node (lf 8191291231262545068174) (lf 116007872364556) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13503584177088541540430) (lf 1044928579018031146) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 26939175854093) (lf 878307491057238046) (lf 26939175854093) (lf 26939175854093)) (node (lf 64324987297813) (lf 123153356161052) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038938879508502) (lf 936856480203276356) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8523817079) (lf 130857722298476) (lf 8523817079) (lf 8523817079))) (node (node (lf 10330573011789929414664) (lf 1008918479804039244) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1581121) (lf 1008898683561574440) (lf 1581121) (lf 1581121)) (node (lf 1810645) (lf 747674507178983436) (lf 1810645) (lf 1810645)) (lf 3227913)) (node (node (lf 417827) (lf 13690830864) (lf 417827) (lf 417827)) (node (lf 128107668971721) (lf 123159530176596) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040927463) (lf 114359142055956) (lf 16040927463) (lf 16040927463)) (lf 3408193))))) (node (node (node (node (node (lf 90117) (lf 3547567) (lf 90117) (lf 90117)) (node (lf 1351717) (lf 983056) (lf 1351717) (lf 1351717)) (node (lf 7969930299079227113608) (lf 15033368672) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040911047) (lf 765702107344224292) (lf 16040911047) (lf 16040911047))) (node (node (lf 110512261111943) (lf 3473785) (lf 110512261111943) (lf 110512261111943)) (node (lf 2885984269) (lf 112160387203096) (lf 2885984269) (lf 2885984269)) (node (lf 53331750412365) (lf 1044951121422778380) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114718443) (lf 104465013653546) (lf 17114718443) (lf 17114718443))) (node (node (lf 26939175837705) (lf 11274838056) (lf 26939175837705) (lf 26939175837705)) (node (lf 134702322573461) (lf 7084360459103108497438) (lf 134702322573461) (lf 134702322573461)) (node (lf 1777815) (lf 1071986467847127148) (lf 1777815) (lf 1777815)) (node (lf 139654554599654) (lf 8560226106682844512324) (lf 139654554599654) (lf 139654554599654))) (node (node (lf 88520954929289) (lf 1080980471888609364) (lf 88520954929289) (lf 88520954929289)) (node (lf 175926223028272) (lf 113261777895476) (lf 175926223028272) (lf 175926223028272)) (node (lf 778271) (lf 8707628891700623392780) (lf 778271) (lf 778271)) (lf 3211535))) (node (node (node (lf 1597587) (lf 3359055) (lf 1597587) (lf 1597587)) (node (lf 15503532199) (lf 918844280247222288) (lf 15503532199) (lf 15503532199)) (node (lf 42336231399437) (lf 7527172407557188288576) (lf 42336231399437) (lf 42336231399437)) (node (lf 132506789404873) (lf 12349341752) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11476770955) (lf 107214463729680) (lf 11476770955) (lf 11476770955)) (node (lf 12819161231) (lf 7822284261949826400280) (lf 12819161231) (lf 12819161231)) (node (lf 53331750363153) (lf 134154579869812) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129722499121) (lf 12751192112) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7748434236364146507923) (lf 1080971125033140276) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524816023577) (lf 9371783745845017919518) (lf 66524816023577) (lf 66524816023577)) (node (lf 8120901705) (lf 90169080578056) (lf 8120901705) (lf 8120901705)) (lf 2056427)) (node (node (lf 1269787) (lf 927825091356721168) (lf 1269787) (lf 1269787)) (node (lf 97926681079912863791333380) (lf 7527172400960118521908) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942181) (lf 104463000387596) (lf 942181) (lf 942181)) (lf 3424537))) (node (node (node (lf 13221568645) (lf 3391835) (lf 13221568645) (lf 13221568645)) (node (lf 57727649128485) (lf 131949449314320) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912724033677) (lf 8855355999663247949896) (lf 114912724033677) (lf 114912724033677)) (node (lf 7181262891) (lf 8560036937906308562980) (lf 7181262891) (lf 7181262891))) (node (node (lf 5167620109) (lf 878307490654584856) (lf 5167620109) (lf 5167620109)) (node (lf 62126769446953) (lf 92367030124572) (lf 62126769446953) (lf 62126769446953)) (node (lf 1080987069898670284) (lf 116011630624816) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 8255348851) (lf 1099008059235991600) (lf 8255348851) (lf 8255348851))) (node (node (lf 99516071190661) (lf 16107044931) (lf 99516071190661) (lf 99516071190661)) (node (lf 11585104749883086422042) (lf 7084360464600666636328) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1007643) (lf 129751499767816) (lf 1007643) (lf 1007643)) (lf 14093884494345342271550)) (node (node (lf 10478164980977407000588) (lf 837756396002066448) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 5302198343) (lf 12483231802) (lf 5302198343) (lf 5302198343)) (node (lf 1925283) (lf 828740400520232974) (lf 1925283) (lf 1925283)) (lf 3178789))) (node (node (node (lf 11208351879) (lf 3342697) (lf 11208351879) (lf 11208351879)) (node (lf 128104447385737) (lf 6641584554839210524696) (lf 128104447385737) (lf 128104447385737)) (node (lf 61028197556295) (lf 116009215262728) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175177957) (lf 134151425392676) (lf 16175177957) (lf 16175177957))) (node (node (lf 9961593097067841052678) (lf 112163272884252) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 1089973376418857106) (lf 918839882200645660) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9003002018649834406036) (lf 15570985064) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13724918087124272316468) (lf 130854635290686) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 10268893331) (lf 900827140743299136) (lf 10268893331) (lf 10268893331)) (node (lf 69823350956091) (lf 8265006128515753967656) (lf 69823350956091) (lf 69823350956091)) (node (lf 1810525) (lf 87970325856268) (lf 1810525) (lf 1810525)) (lf 139654084690112)) (node (node (lf 8191210140077751713934) (lf 12080021520) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 99135164195684672269221896) (lf 113263388508236) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638241445) (lf 801722100888240148) (lf 15638241445) (lf 15638241445)) (lf 3195187)))) (node (node (node (node (lf 1106053) (lf 3293509) (lf 1106053) (lf 1106053)) (node (lf 125906229469349) (lf 918836583665713168) (lf 125906229469349) (lf 125906229469349)) (node (lf 8560262142083443753096) (lf 17046683768) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9076870068535266164902) (lf 1062939682751217700) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 110512261243017) (lf 3219847) (lf 110512261243017) (lf 110512261243017)) (node (lf 7315267621) (lf 131951596797976) (lf 7315267621) (lf 7315267621)) (node (lf 62127843434569) (lf 116009215361044) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040911055) (lf 129753781469226) (lf 16040911055) (lf 16040911055))) (node (node (lf 10035244958226898321416) (lf 1080971124227833896) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 828761849185206420) (lf 109961766567966) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1826967) (lf 630578717843881992) (lf 1826967) (lf 1826967)) (lf 66527500640313)) (node (node (lf 119307817394325) (lf 131954482544752) (lf 119307817394325) (lf 119307817394325)) (node (lf 12953575585) (lf 12080578612) (lf 12953575585) (lf 12953575585)) (node (lf 1826975) (lf 882782497342357516) (lf 1826975) (lf 1826975)) (lf 3375377))) (node (node (node (lf 1409359877) (lf 3539279) (lf 1409359877) (lf 1409359877)) (node (lf 26940786663461) (lf 1144024264971190288) (lf 26940786663461) (lf 26940786663461)) (node (lf 100344237589254090412032012) (lf 900825486644019264) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132506789388457) (lf 15570567272) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 13624270987) (lf 107215269134352) (lf 13624270987) (lf 13624270987)) (node (lf 104465014505614) (lf 7600959361861928157208) (lf 104465014505614) (lf 104465014505614)) (node (lf 101553901350691461164236816) (lf 14161313828) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 13577312604388730732592) (lf 15838576688) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 46731190542357) (lf 12482797626) (lf 46731190542357) (lf 46731190542357)) (node (lf 11511308765289616048152) (lf 7822284265248361283614) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 14564368585) (lf 6789149491433807593480) (lf 14564368585) (lf 14564368585)) (lf 16846315707)) (node (node (lf 3959660571) (lf 1143997876691730448) (lf 3959660571) (lf 3959660571)) (node (lf 125907840344261) (lf 9371864822732938641460) (lf 125907840344261) (lf 125907840344261)) (node (lf 106994141370981130044981282) (lf 129751768203276) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375389))) (node (node (node (lf 11074183301) (lf 3440993) (lf 11074183301) (lf 11074183301)) (node (lf 31339370061833) (lf 918817891967795224) (lf 31339370061833) (lf 31339370061833)) (node (lf 130306960629957) (lf 8855446071655795523656) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726059) (lf 828752495148138532) (lf 15906726059) (lf 15906726059))) (node (node (lf 112159649513604) (lf 1008913529116033048) (lf 112159649513604) (lf 112159649513604)) (node (lf 1466419) (lf 927840484519739420) (lf 1466419) (lf 1466419)) (node (lf 679955) (lf 127558314950704) (lf 679955) (lf 679955)) (node (lf 16846332147) (lf 129754318340146) (lf 16846332147) (lf 16846332147))) (node (node (lf 810731505810817156) (lf 983107) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015911211163) (lf 109962437656616) (lf 105015911211163) (lf 105015911211163)) (node (lf 1810635) (lf 639588116121894924) (lf 1810635) (lf 1810635)) (lf 17114783983)) (node (node (lf 10551960965571011592206) (lf 927828389891653648) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 15503794375) (lf 113262583201856) (lf 15503794375) (lf 15503794375)) (node (lf 1876069) (lf 1062927584633159694) (lf 1876069) (lf 1876069)) (lf 3162407))) (node (node (node (lf 13745036271623) (lf 3375473) (lf 13745036271623) (lf 13745036271623)) (node (lf 1044928033423917192) (lf 756688308335345688) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100949364644900102929432590) (lf 122604673695752) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1080994218402152652) (lf 1062940778772693030) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 13892706443) (lf 131954482479132) (lf 13892706443) (lf 13892706443)) (node (lf 64325255864371) (lf 1008918473160097820) (lf 64325255864371) (lf 64325255864371)) (node (lf 974937) (lf 15838576735) (lf 974937) (lf 974937)) (node (lf 16443662517) (lf 129755526299716) (lf 16443662517) (lf 16443662517))) (node (node (lf 10671546503) (lf 1080971125838446656) (lf 10671546503) (lf 10671546503)) (node (lf 12953575611) (lf 7822320299542938452008) (lf 12953575611) (lf 12953575611)) (node (lf 6241820749) (lf 936836692819181580) (lf 6241820749) (lf 6241820749)) (lf 3252619)) (node (node (lf 105563922088088) (lf 927840484519739408) (lf 105563922088088) (lf 105563922088088)) (node (lf 128106595147973) (lf 13691191372) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443547845) (lf 1062930883168043028) (lf 16443547845) (lf 16443547845)) (lf 3359035)))) (node (node (node (node (lf 1597573) (lf 3424585) (lf 1597573) (lf 1597573)) (node (lf 1026913085091496068) (lf 1144016568389681168) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 99740291179273090748661770) (lf 7600959380553625829434) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66527500738601) (lf 11409817642) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 900812294652502150) (lf 3408255) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1351139265060618252) (lf 7379535382582227583000) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 62127843434513) (lf 1062965520469164052) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129856946281) (lf 11945787440) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10035389090457605734408) (lf 12080021539) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1098979476296204436) (lf 123155906297886) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 9076798002143725928598) (lf 639585917098639368) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 13872496543862660726840)) (node (node (lf 119307817394313) (lf 711652306021711888) (lf 119307817394313) (lf 119307817394313)) (node (lf 581699) (lf 837768494790950964) (lf 581699) (lf 581699)) (node (lf 1585320401457348696) (lf 1071933684510490636) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3522833))) (node (node (node (lf 2483134469) (lf 3391829) (lf 2483134469) (lf 2483134469)) (node (lf 31339370061863) (lf 112158239719440) (lf 31339370061863) (lf 31339370061863)) (node (lf 114912724082885) (lf 918839885153534016) (lf 114912724082885) (lf 114912724082885)) (node (lf 1080992019110461608) (lf 1044942876427747396) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 15944059559947) (lf 123158389325840) (lf 15944059559947) (lf 15944059559947)) (node (lf 130854635749518) (lf 8265096191712208519192) (lf 130854635749518) (lf 130854635749518)) (node (lf 123709085573321) (lf 1004403883113906214) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192074449) (lf 1044939574134423600) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 46732801187861) (lf 13423370312) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115288604825) (lf 918821193455861790) (lf 106115288604825) (lf 106115288604825)) (node (lf 14564270233) (lf 828737101985349640) (lf 14564270233) (lf 14564270233)) (lf 2007277)) (node (node (lf 12550660251) (lf 112155286536208) (lf 12550660251) (lf 12550660251)) (node (lf 125908377247941) (lf 1080962874669400116) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876163) (lf 7674728317161321299980) (lf 1876163) (lf 1876163)) (lf 3490077))) (node (node (node (lf 1006706695) (lf 3539297) (lf 1006706695) (lf 1006706695)) (node (lf 101716168335525) (lf 83570937004056) (lf 101716168335525) (lf 101716168335525)) (node (lf 8707854109071898132676) (lf 1008918474770874444) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16846250155) (lf 97867541135396) (lf 16846250155) (lf 16846250155))) (node (node (lf 1171471) (lf 107212585238552) (lf 1171471) (lf 1171471)) (node (lf 92487031319405306755432466) (lf 12885426204) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1728659) (lf 1044957721445335096) (lf 1728659) (lf 1728659)) (node (lf 9224480056519836713138) (lf 114361557975096) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 954862087250813060) (lf 17046683715) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 855786745484361882) (lf 131952670539816) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1826971) (lf 666609713886167052) (lf 1826971) (lf 1826971)) (lf 2089185)) (node (node (lf 88521357615247) (lf 11274616848) (lf 88521357615247) (lf 88521357615247)) (node (lf 1646665) (lf 12885884992) (lf 1646665) (lf 1646665)) (node (lf 7315693637) (lf 129751902421006) (lf 7315693637) (lf 7315693637)) (lf 3326247))) (node (node (node (lf 40133852274697) (lf 3178869) (lf 40133852274697) (lf 40133852274697)) (node (lf 10994736881380117200906) (lf 7600869289869380583448) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 131405532717255) (lf 950337596096102412) (lf 131405532717255) (lf 131405532717255)) (node (lf 13503584177088541573222) (lf 8707800042780114944038) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 13892837519) (lf 10940039198) (lf 13892837519) (lf 13892837519)) (node (lf 31339638464533) (lf 1008919572671741980) (lf 31339638464533) (lf 31339638464533)) (node (lf 974919) (lf 16376291444) (lf 974919) (lf 974919)) (node (lf 134705544077493) (lf 134154378182736) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 31337759301641) (lf 1080973874818842696) (lf 31337759301641) (lf 31337759301641)) (node (lf 17114325179) (lf 8265069178910537269288) (lf 17114325179) (lf 17114325179)) (node (lf 15101305037) (lf 90169349013516) (lf 15101305037) (lf 15101305037)) (lf 3547567)) (node (node (lf 303139) (lf 12482723856) (lf 303139) (lf 303139)) (node (lf 114912455598217) (lf 131955220676686) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449944167) (lf 101165002326036) (lf 7449944167) (lf 7449944167)) (lf 3244351)))) (node (node (node (node (lf 1204363) (lf 3342667) (lf 1204363) (lf 1204363)) (node (lf 1324080283297005574) (lf 1008911876090232848) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 13893197963) (lf 927843785873408058) (lf 13893197963) (lf 13893197963)) (node (lf 108807751488355205487820840) (lf 129753110380592) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 2885804043) (lf 3539327) (lf 2885804043) (lf 2885804043)) (node (lf 16040419495) (lf 837753101628162072) (lf 16040419495) (lf 16040419495)) (node (lf 62128917192781) (lf 1728672) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913457) (lf 855785088431358000) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10403094675) (lf 900827139937992756) (lf 10403094675) (lf 10403094675)) (node (lf 66524279119913) (lf 7379535385880762466334) (lf 66524279119913) (lf 66524279119913)) (node (lf 5973385241) (lf 10738532360) (lf 5973385241) (lf 5973385241)) (lf 8523833451)) (node (node (lf 7969822190145161576596) (lf 837753097467133968) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1663171) (lf 8265006135112823734324) (lf 1663171) (lf 1663171)) (node (lf 15101272225) (lf 9002812825677532119052) (lf 15101272225) (lf 15101272225)) (lf 3293461))) (node (node (node (lf 4630814725) (lf 3359063) (lf 4630814725) (lf 4630814725)) (node (lf 57728185999399) (lf 113257751363600) (lf 57728185999399) (lf 57728185999399)) (node (lf 112713566560397) (lf 927847084408291392) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080992018976014504) (lf 1071986464424575084) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1946296333) (lf 139651063988240) (lf 1946296333) (lf 1946296333)) (node (lf 4362477585) (lf 1143997876692516888) (lf 4362477585) (lf 4362477585)) (node (lf 132505178579145) (lf 116010825220144) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175177937) (lf 1044949469739221040) (lf 16175177937) (lf 16175177937))) (node (node (lf 83418980840616371656237060) (lf 15033720928) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1531963) (lf 1008893186003435550) (lf 1531963) (lf 1531963)) (node (lf 680011) (lf 8560117987306438590472) (lf 680011) (lf 680011)) (lf 2089087)) (node (node (lf 1279038238836817932) (lf 8053293072) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8412634141899923931268) (lf 113262180548666) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892547) (lf 87970460073998) (lf 1892547) (lf 1892547)) (lf 3440927))) (node (node (node (lf 10134560903) (lf 3309923) (lf 10134560903) (lf 10134560903)) (node (lf 128105521160359) (lf 6862900447727854010392) (lf 128105521160359) (lf 128105521160359)) (node (lf 8707854107422429315212) (lf 1080977168320561230) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584194637) (lf 114360215797796) (lf 7584194637) (lf 7584194637))) (node (node (lf 43432789811215) (lf 1597468) (lf 43432789811215) (lf 43432789811215)) (node (lf 837768498751226002) (lf 15033171996) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 102762089264516544363790356) (lf 14161576004) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 66528306045013) (lf 7674728341350577111096) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1677910023) (lf 918836589504331834) (lf 1677910023) (lf 1677910023)) (node (lf 1126002723126591642) (lf 7379562412976084877352) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 2056395) (lf 7674512144379207122956) (lf 2056395) (lf 2056395)) (lf 1974497)) (node (node (lf 8191075032088930599054) (lf 927833887449874448) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 44535120437257) (lf 123158724870216) (lf 44535120437257) (lf 44535120437257)) (node (lf 6778560549) (lf 10738630676) (lf 6778560549) (lf 6778560549)) (lf 3457325))) (node (node (node (lf 79791760605864921497911300) (lf 3375481) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1053944578863022218) (lf 9371756720948718764056) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8781650092566125297806) (lf 950360685840629772) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194347) (lf 1062942977795948586) (lf 16175194347) (lf 16175194347))) (node (node (lf 44531361898509) (lf 918821190502735902) (lf 44531361898509) (lf 44531361898509)) (node (lf 101716973740197) (lf 131949449314332) (lf 101716973740197) (lf 101716973740197)) (node (lf 1777875) (lf 1044949469739245648) (lf 1777875) (lf 1777875)) (node (lf 8523800691) (lf 134156257230956) (lf 8523800691) (lf 8523800691))) (node (node (lf 10330573028832560988180) (lf 1080976073842098252) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35738356228145) (lf 102266661453876) (lf 35738356228145) (lf 35738356228145)) (node (lf 1810637) (lf 91268860657676) (lf 1810637) (lf 1810637)) (lf 3293449)) (node (node (lf 1351843) (lf 13825064976) (lf 1351843) (lf 1351843)) (node (lf 119311039013001) (lf 131955623329876) (lf 119311039013001) (lf 119311039013001)) (node (lf 16577798375) (lf 127553281785876) (lf 16577798375) (lf 16577798375)) (lf 3440961))))) (node (node (node (node (node (lf 90119) (lf 3178821) (lf 90119) (lf 90119)) (node (lf 3557105701) (lf 17046683664) (lf 3557105701) (lf 3557105701)) (node (lf 8560226109437932765320) (lf 139653010145376) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040911015) (lf 90170691289124) (lf 16040911015) (lf 16040911015))) (node (node (lf 92919001325701) (lf 3506553) (lf 92919001325701) (lf 92919001325701)) (node (lf 7315218469) (lf 113259898847256) (lf 7315218469) (lf 7315218469)) (node (lf 62127843434573) (lf 1062965519932293132) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040943823) (lf 107763548586026) (lf 16040943823) (lf 16040943823))) (node (node (lf 44531361882121) (lf 13087604776) (lf 44531361882121) (lf 44531361882121)) (node (lf 101716973625493) (lf 810734802398773278) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728711) (lf 1099008065611399276) (lf 1728711) (lf 1728711)) (node (lf 66528440393833) (lf 8707908152260916215888) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 101715094462601) (lf 1080987068958376032) (lf 101715094462601) (lf 101715094462601)) (node (lf 1441187619047669808) (lf 116560312827956) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1843423) (lf 801717702841729036) (lf 1843423) (lf 1843423)) (lf 3244303))) (node (node (node (lf 7158066364012550996100) (lf 3408207) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15503515783) (lf 1008916274136809488) (lf 15503515783) (lf 15503515783)) (node (lf 59928820162629) (lf 7600959383852160712768) (lf 59928820162629) (lf 59928820162629)) (node (lf 132506789404841) (lf 12751994942) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 13624254603) (lf 286736) (lf 13624254603) (lf 13624254603)) (node (lf 16040583335) (lf 8855301930079440338968) (lf 16040583335) (lf 16040583335)) (node (lf 62127843385361) (lf 1004393987374891044) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129454063665) (lf 13153894448) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1220629) (lf 107214464286772) (lf 1220629) (lf 1220629)) (node (lf 66524279021593) (lf 7379562407478526738462) (lf 66524279021593) (lf 66524279021593)) (node (lf 5973286937) (lf 8560027915313891016712) (lf 5973286937) (lf 5973286937)) (lf 2056379)) (node (node (lf 2080612379) (lf 1008889885857349648) (lf 2080612379) (lf 2080612379)) (node (lf 97926681115941660810297348) (lf 7600959377255090946100) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 876647) (lf 107761535320076) (lf 876647) (lf 876647)) (lf 3473689))) (node (node (node (lf 10000375941) (lf 3318163) (lf 10000375941) (lf 10000375941)) (node (lf 31338833158153) (lf 1144046255204073488) (lf 31338833158153) (lf 31338833158153)) (node (lf 130306960662733) (lf 8855365006862502707272) (lf 130306960662733) (lf 130306960662733)) (node (lf 16040960235) (lf 765702099828031524) (lf 16040960235) (lf 16040960235))) (node (node (lf 81000833945388945089052676) (lf 900827138058944536) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 62125695639569) (lf 12080021532) (lf 62125695639569) (lf 62125695639569)) (node (lf 1080987069898670280) (lf 122608700391472) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 7852679219) (lf 101167015591986) (lf 7852679219) (lf 7852679219))) (node (node (lf 117108257235077) (lf 16107724912) (lf 117108257235077) (lf 117108257235077)) (node (lf 94905178124557991190806554) (lf 8855247895680004816936) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 104576584825608356753915930) (lf 134149546344456) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 115457101795695841518534718)) (node (node (lf 1279072873654419468) (lf 864777994168942608) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 6912811079) (lf 139650460008506) (lf 6912811079) (lf 6912811079)) (node (lf 1990851) (lf 9529851918) (lf 1990851) (lf 1990851)) (lf 3195173))) (node (node (node (lf 13356032135) (lf 3162479) (lf 13356032135) (lf 13356032135)) (node (lf 128105521160329) (lf 92369177608216) (lf 128105521160329) (lf 128105521160329)) (node (lf 100949364644900102929465414) (lf 122606285029384) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507057823949) (lf 828753594659766310) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 9961593097067773902854) (lf 116559171977244) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1482805) (lf 954868679756480540) (lf 1482805) (lf 1482805)) (node (lf 9002984002601856041108) (lf 15571083368) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13724904574675183108148) (lf 134153170223166) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10671562903) (lf 918841539252813888) (lf 10671562903) (lf 10671562903)) (node (lf 69823350956063) (lf 8855301938875533361192) (lf 69823350956063) (lf 69823350956063)) (node (lf 6510321749) (lf 828750301762093068) (lf 6510321749) (lf 6510321749)) (lf 3162371)) (node (node (lf 106113677910169) (lf 837768490630152208) (lf 106113677910169) (lf 106113677910169)) (node (lf 99135754527523827993837576) (lf 116561923440716) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16443613413) (lf 828743699055116308) (lf 16443613413) (lf 16443613413)) (lf 3178809)))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 1138821) (lf 1138821)) (node (lf 125906229436549) (lf 927843783054671888) (lf 125906229436549) (lf 125906229436549)) (node (lf 1663051) (lf 7379562422871689527354) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 91270202916902) (lf 1908841) (lf 1908841))) (node (node (lf 756688309476966532) (lf 3416479) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 7315267597) (lf 10201530392) (lf 7315267597) (lf 7315267597)) (node (lf 44535523123217) (lf 116008409235476) (lf 44535523123217) (lf 44535523123217)) (node (lf 17114718415) (lf 130853293113386) (lf 17114718415) (lf 17114718415))) (node (node (lf 10035389073414974177288) (lf 92367030124579) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1098979476296319140) (lf 112160789856286) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 2023623) (lf 76974940848136) (lf 2023623) (lf 2023623)) (lf 13872496543863466164312)) (node (node (lf 101715094446217) (lf 1144046255204073507) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953526433) (lf 139650057355316) (lf 12953526433) (lf 12953526433)) (node (lf 1843297) (lf 936825693676109836) (lf 1843297) (lf 1843297)) (lf 3408145))) (node (node (node (lf 2483101701) (lf 3293521) (lf 2483101701) (lf 2483101701)) (node (lf 31338833174565) (lf 927853678659469328) (lf 31338833174565) (lf 31338833174565)) (node (lf 100344827885064449117683724) (lf 7600977398250670227520) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 128108474212521) (lf 15839002732) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 11476885643) (lf 109964249595920) (lf 11476885643) (lf 11476885643)) (node (lf 130854635782310) (lf 8855337958876459368472) (lf 130854635782310) (lf 130854635782310)) (node (lf 114912858317001) (lf 14966620196) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507192107241) (lf 15972810800) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 46732801155093) (lf 13087752250) (lf 46732801155093) (lf 46732801155093)) (node (lf 106115288703145) (lf 8855301933377975222302) (lf 106115288703145) (lf 106115288703145)) (node (lf 14564368537) (lf 91268592222216) (lf 14564368537) (lf 14564368537)) (lf 16846250171)) (node (node (lf 3959676955) (lf 92361661317136) (lf 3959676955) (lf 3959676955)) (node (lf 112713432342661) (lf 8265069185507607035956) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892581) (lf 130851279847436) (lf 1892581) (lf 1892581)) (lf 3391773))) (node (node (node (lf 13221666949) (lf 3473761) (lf 13221666949) (lf 13221666949)) (node (lf 57728186064937) (lf 927825091356753944) (lf 57728186064937) (lf 57728186064937)) (node (lf 121509793800333) (lf 8265069198701746569292) (lf 121509793800333) (lf 121509793800333)) (node (lf 16846282987) (lf 11006246948) (lf 16846282987) (lf 16846282987))) (node (node (lf 13691363466) (lf 1080971123154092056) (lf 13691363466) (lf 13691363466)) (node (lf 11289668610479358230546) (lf 1008905279020367900) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 1745107) (lf 134154579509296) (lf 1745107) (lf 1745107)) (node (lf 16443662515) (lf 134152364916786) (lf 16443662515) (lf 16443662515))) (node (node (lf 954846693886673028) (lf 1597560) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 138001528610987) (lf 112161460944936) (lf 138001528610987) (lf 138001528610987)) (node (lf 2056413) (lf 6789041407241773760524) (lf 2056413) (lf 2056413)) (lf 17114783935)) (node (node (lf 10551960982613777399830) (lf 1008893184392282128) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 13490512007) (lf 116561118134336) (lf 13490512007) (lf 13490512007)) (node (lf 7315726437) (lf 1098956382188994574) (lf 7315726437) (lf 7315726437)) (lf 3211559))) (node (node (node (lf 13745036271621) (lf 3457393) (lf 13745036271621) (lf 13745036271621)) (node (lf 1044936279962468488) (lf 98966247473176) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 100949364644899552838074382) (lf 1004403881100640264) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1957999) (lf 8560118003799113007142) (lf 1957999) (lf 1957999))) (node (node (lf 10671480967) (lf 13087211548) (lf 10671480967) (lf 10671480967)) (node (lf 29140480991253) (lf 112158239719452) (lf 29140480991253) (lf 29140480991253)) (node (lf 729111) (lf 15839518828) (lf 729111) (lf 729111)) (node (lf 16443547861) (lf 127557308317776) (lf 16443547861) (lf 16443547861))) (node (node (lf 1253401) (lf 107215269593152) (lf 1253401) (lf 1253401)) (node (lf 106115691405471) (lf 8265042157312772997160) (lf 106115691405471) (lf 106115691405471)) (node (lf 6241820701) (lf 1062937482385784844) (lf 6241820701) (lf 6241820701)) (lf 3293443)) (node (node (lf 123156108132504) (lf 1008905279020367888) (lf 123156108132504) (lf 123156108132504)) (node (lf 110514274869385) (lf 139651667968076) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443547813) (lf 1098959680723877908) (lf 16443547813) (lf 16443547813)) (lf 3391803)))) (node (node (node (node (lf 1138823) (lf 3457353) (lf 1138823) (lf 1138823)) (node (lf 8412526037914533249156) (lf 900825483422728208) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13893214411) (lf 7600977394952135344186) (lf 13893214411) (lf 13893214411)) (node (lf 66528037642313) (lf 1310768) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 900812294652502148) (lf 3441023) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1351139264657915916) (lf 7527109335172172431384) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 53331750395977) (lf 122606553661476) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856946257) (lf 936846584397054000) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 3422724115) (lf 12080930868) (lf 3422724115) (lf 3422724115)) (node (lf 1515577) (lf 131951999451166) (lf 1515577) (lf 1515577)) (node (lf 6510288981) (lf 78074452492296) (lf 6510288981) (lf 6510288981)) (lf 13872496542763149099064)) (node (node (lf 119309428007049) (lf 756688302966505488) (lf 119309428007049) (lf 119309428007049)) (node (lf 614467) (lf 7379562419573154644020) (lf 614467) (lf 614467)) (node (lf 1585320401457348688) (lf 1098955282677366796) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3391763))) (node (node (node (lf 4630618117) (lf 3424597) (lf 4630618117) (lf 4630618117)) (node (lf 26940786663433) (lf 1144026463994478608) (lf 26940786663433) (lf 26940786663433)) (node (lf 130306155323595) (lf 7822347334334842257472) (lf 130306155323595) (lf 130306155323595)) (node (lf 8855486620552901755048) (lf 1044949473497514064) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1946263563) (lf 131952334995472) (lf 1946263563) (lf 1946263563)) (node (lf 4362477609) (lf 954846691940007960) (lf 4362477609) (lf 4362477609)) (node (lf 132505178595529) (lf 14161330214) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175194321) (lf 1062953972912341040) (lf 16175194321) (lf 16175194321))) (node (node (lf 83417800140907063963435012) (lf 13691805772) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105565532881064) (lf 9371864810638310735902) (lf 105565532881064) (lf 105565532881064)) (node (lf 761931) (lf 9127198728) (lf 761931) (lf 761931)) (lf 2007261)) (node (node (lf 12550627475) (lf 113254932381712) (lf 12550627475) (lf 12550627475)) (node (lf 117111747289221) (lf 105565599039546) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876131) (lf 8707800028486463782924) (lf 1876131) (lf 1876131)) (lf 3522845))) (node (node (node (lf 2617319431) (lf 3162467) (lf 2617319431) (lf 2617319431)) (node (lf 92919941079177) (lf 1143997876691763224) (lf 92919941079177) (lf 92919941079177)) (node (lf 8117504253868195217548) (lf 9371954907919625748556) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15772246187) (lf 101166076067876) (lf 15772246187) (lf 15772246187))) (node (node (lf 17043571204107) (lf 107212987154460) (lf 17043571204107) (lf 17043571204107)) (node (lf 102816485367955) (lf 13422362652) (lf 102816485367955) (lf 102816485367955)) (node (lf 1744981) (lf 1062965522885083192) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 127555697705016) (lf 2007157) (lf 2007157))) (node (node (lf 1237015) (lf 17047249022) (lf 1237015) (lf 1237015)) (node (lf 1126004372998078634) (lf 11275272232) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1728715) (lf 6567707499954620760076) (lf 1728715) (lf 1728715)) (lf 2089153)) (node (node (lf 105014166282395) (lf 837761893560287248) (lf 105014166282395) (lf 105014166282395)) (node (lf 57729259987013) (lf 139650862661696) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693605) (lf 8560226076996030562318) (lf 7315693605) (lf 7315693605)) (lf 3162411))) (node (node (node (lf 40134926016521) (lf 3277173) (lf 40134926016521) (lf 40134926016521)) (node (lf 12550758539) (lf 8264952076524132401176) (lf 12550758539) (lf 12550758539)) (node (lf 113813078204559) (lf 950340894631034892) (lf 113813078204559) (lf 113813078204559)) (node (lf 13503521126143666995278) (lf 828755793683021866) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 927828394254614662) (lf 10603749406) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 64325255864357) (lf 113257751363612) (lf 64325255864357) (lf 64325255864357)) (node (lf 581655) (lf 16376389748) (lf 581655) (lf 581655)) (node (lf 1103514964915290292) (lf 129757942218856) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 31337759285257) (lf 109964249989192) (lf 31337759285257) (lf 31337759285257)) (node (lf 140200551866527) (lf 8855364989270316662824) (lf 140200551866527) (lf 140200551866527)) (node (lf 1843421) (lf 7674584201973245181964) (lf 1843421) (lf 1843421)) (lf 3178761)) (node (node (lf 319523) (lf 12885426192) (lf 319523) (lf 319523)) (node (lf 128107668906181) (lf 13825409102) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047274535) (lf 8707691946493453205524) (lf 7047274535) (lf 7047274535)) (lf 3350935)))) (node (node (node (node (lf 1335435) (lf 3391821) (lf 1335435) (lf 1335435)) (node (lf 1324114368224616482) (lf 1080969471201902608) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 15772246155) (lf 954865383637680186) (lf 15772246155) (lf 15772246155)) (node (lf 108807456308923179341512744) (lf 130852622024752) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5033517067) (lf 107212584452112) (lf 5033517067) (lf 5033517067)) (node (lf 12819193999) (lf 9371783742546483036184) (lf 12819193999) (lf 12819193999)) (node (lf 53331750395921) (lf 1826976) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129856716849) (lf 936849882931986480) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12013707411) (lf 1008905279020367907) (lf 12013707411) (lf 12013707411)) (node (lf 66524279119897) (lf 7527109338470707314718) (lf 66524279119897) (lf 66524279119897)) (node (lf 6510288969) (lf 936836692550746120) (lf 6510288969) (lf 6510288969)) (lf 8523833403)) (node (node (lf 7969822186296669536392) (lf 864774695634010128) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1613893) (lf 8855301945472603127860) (lf 1613893) (lf 1613893)) (node (lf 15101206689) (lf 101164465455116) (lf 15101206689) (lf 15101206689)) (lf 3277079))) (node (node (node (lf 9463472261) (lf 3424599) (lf 9463472261) (lf 9463472261)) (node (lf 57727112241161) (lf 1080987063388209168) (lf 57727112241161) (lf 57727112241161)) (node (lf 130305886871693) (lf 8855392024062220468288) (lf 130305886871693) (lf 130305886871693)) (node (lf 1925227) (lf 747687701318516772) (lf 1925227) (lf 1925227))) (node (node (lf 42333143965709) (lf 107212584484888) (lf 42333143965709) (lf 42333143965709)) (node (lf 7583834161) (lf 10603446300) (lf 7583834161) (lf 7583834161)) (node (lf 132506252353741) (lf 122607894986800) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175145169) (lf 1062963868517138480) (lf 16175145169) (lf 16175145169))) (node (node (lf 99516071190675) (lf 15033983072) (lf 99516071190675) (lf 99516071190675)) (node (lf 34638576115755) (lf 1080950780041494558) (lf 34638576115755) (lf 34638576115755)) (node (lf 1007699) (lf 107761266884616) (lf 1007699) (lf 1007699)) (lf 14093884496544902529118)) (node (node (lf 10478164980977407000588) (lf 139646432673808) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8412670170696942895236) (lf 116560715481146) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892515) (lf 10738581518) (lf 1892515) (lf 1892515)) (lf 3473695))) (node (node (node (lf 11208302727) (lf 3178857) (lf 11208302727) (lf 11208302727)) (node (lf 128104447402121) (lf 7379409281792660979736) (lf 128104447402121) (lf 128104447402121)) (node (lf 8707854109071898083468) (lf 1144027563506466894) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175177963) (lf 127554355527716) (lf 16175177963) (lf 16175177963))) (node (node (lf 9961376916589078724614) (lf 107214866432028) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1089973376486105250) (lf 16107044892) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 102762974726248130400632852) (lf 14966882372) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 66528306044981) (lf 9003074058645175894072) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 2080563219) (lf 918841538850160698) (lf 2080563219) (lf 2080563219)) (node (lf 9224227823600260169882) (lf 7527136365566029725736) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1663131) (lf 9002677717688710758412) (lf 1663131) (lf 1663131)) (lf 1974465)) (node (node (lf 8191210140627843104918) (lf 1008898681950502928) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729259970569) (lf 131954818023496) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906709733) (lf 936836693356052500) (lf 15906709733) (lf 15906709733)) (lf 3178801))) (node (node (node (lf 79791760605869319544422404) (lf 3408249) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3288686629) (lf 102264782405656) (lf 3288686629) (lf 3288686629)) (node (lf 8781650092566125265038) (lf 14161117196) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507192058063) (lf 1098971775351783466) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 26939175854089) (lf 1080971123556745246) (lf 26939175854089) (lf 26939175854089)) (node (lf 101716973740181) (lf 139646433427484) (lf 101716973740181) (lf 101716973740181)) (node (lf 1827033) (lf 1062965524495695952) (lf 1827033) (lf 1827033)) (node (lf 8523800679) (lf 8707908142365311565886) (lf 8523800679) (lf 8523800679))) (node (node (lf 10330573028832560988168) (lf 1008919579315667022) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1441187619047669808) (lf 105565196386356) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 794719) (lf 8560036924712169029644) (lf 794719) (lf 794719)) (lf 3326217)) (node (node (lf 1368227) (lf 14227767312) (lf 1368227) (lf 1368227)) (node (lf 128107132035209) (lf 14228062292) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257863) (lf 129752305074196) (lf 15638257863) (lf 15638257863)) (lf 3473729))))) (node (node (node (node (node (lf 155659) (lf 3195205) (lf 155659) (lf 155659)) (node (lf 88255274414891845003001860) (lf 864793387331960848) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8560262138234951729288) (lf 16107110512) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577781927) (lf 11007164452) (lf 16577781927) (lf 16577781927))) (node (node (lf 110511187370117) (lf 3539321) (lf 110511187370117) (lf 110511187370117)) (node (lf 7315218445) (lf 116558433779736) (lf 7315218445) (lf 7315218445)) (node (lf 44535523155985) (lf 1098994316951322636) (lf 44535523155985) (lf 44535523155985)) (node (lf 140203773452495) (lf 114360618450986) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 44533509398541) (lf 918841537642201128) (lf 44533509398541) (lf 44533509398541)) (node (lf 134702591025317) (lf 102265185058846) (lf 134702591025317) (lf 134702591025317)) (node (lf 2023635) (lf 5239505895649074839560) (lf 2023635) (lf 2023635)) (node (lf 66528440393785) (lf 8781695128555888640080) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 88520954912905) (lf 123158389522528) (lf 88520954912905) (lf 88520954912905)) (node (lf 175926222979120) (lf 123157382692916) (lf 175926222979120) (lf 175926222979120)) (node (lf 1827023) (lf 828739301008605196) (lf 1827023) (lf 1827023)) (lf 3293455))) (node (node (node (lf 1089541) (lf 3440975) (lf 1089541) (lf 1089541)) (node (lf 1035920284480454790) (lf 1080973869248479248) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 44535388872717) (lf 7822320312737077985344) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108608430249) (lf 13154648132) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10403045515) (lf 548880) (lf 10403045515) (lf 10403045515)) (node (lf 16040386703) (lf 864774699392434200) (lf 16040386703) (lf 16040386703)) (node (lf 62128917192721) (lf 122606552743972) (lf 62128917192721) (lf 62128917192721)) (node (lf 13577312605488510795824) (lf 13959299120) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 46731190509587) (lf 12482723875) (lf 46731190509587) (lf 46731190509587)) (node (lf 11511056563710483300376) (lf 7527136360068471586846) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 8120901657) (lf 8707601867903835865096) (lf 8120901657) (lf 8120901657)) (lf 17114816755)) (node (node (lf 1946378259) (lf 1080947480969019408) (lf 1946378259) (lf 1946378259)) (node (lf 97926681115943859833552900) (lf 8265042163909842763828) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942183) (lf 114358605185036) (lf 942183) (lf 942183)) (lf 3490073))) (node (node (node (lf 11074117765) (lf 3375457) (lf 11074117765) (lf 11074117765)) (node (lf 57728185999397) (lf 139646433427472) (lf 57728185999397) (lf 57728185999397)) (node (lf 121510062301325) (lf 9371873840927309676616) (lf 121510062301325) (lf 121510062301325)) (node (lf 16846266603) (lf 93469494558756) (lf 16846266603) (lf 16846266603))) (node (node (lf 9463480452) (lf 918841536568459288) (lf 9463480452) (lf 9463480452)) (node (lf 62126769446929) (lf 864790088797028380) (lf 62126769446929) (lf 62126769446929)) (node (lf 1080987069898653896) (lf 116012436029488) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 7986896947) (lf 8707691962986127622194) (lf 7986896947) (lf 7986896947))) (node (node (lf 117110136316053) (lf 983075) (lf 117110136316053) (lf 117110136316053)) (node (lf 105015911276715) (lf 102265856147496) (lf 105015911276715) (lf 105015911276715)) (node (lf 1827037) (lf 9002947931467330224136) (lf 1827037) (lf 1827037)) (lf 17114816759)) (node (node (lf 1302559) (lf 900806791724777488) (lf 1302559) (lf 1302559)) (node (lf 98531217785703672605851654) (lf 109964048269376) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1597603) (lf 882783596853985294) (lf 1597603) (lf 1597603)) (lf 3260709))) (node (node (node (lf 7305658333200028598407) (lf 3285391) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 828755251310133384) (lf 6862945483724127797272) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 100948774286038799349235726) (lf 1004392885984198664) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16175177933) (lf 11140464678) (lf 16175177933) (lf 16175177933))) (node (node (lf 10671480971) (lf 116561319460892) (lf 10671480971) (lf 10671480971)) (node (lf 31339638579237) (lf 1080969471201902620) (lf 31339638579237) (lf 31339638579237)) (node (lf 9003002017000365523092) (lf 15838576723) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13724918087123332661300) (lf 114362363281476) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 10268893319) (lf 954870336271843392) (lf 10268893319) (lf 10268893319)) (node (lf 69823216705567) (lf 7527172394363048755240) (lf 69823216705567) (lf 69823216705567)) (node (lf 6510321741) (lf 10738565132) (lf 6510321741) (lf 6510321741)) (lf 3195139)) (node (node (lf 123705863954585) (lf 864790088797028368) (lf 123705863954585) (lf 123705863954585)) (node (lf 99135754527527676485877768) (lf 123158993305676) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906676933) (lf 9932505108) (lf 15906676933) (lf 15906676933)) (lf 3211577)))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 1204357) (lf 1204357)) (node (lf 810740302977712260) (lf 1008908577555300368) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 5302231115) (lf 7527136375461634375738) (lf 5302231115) (lf 5302231115)) (node (lf 66528037642343) (lf 11141382182) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 900803497552822404) (lf 3359103) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7315169293) (lf 139648178307096) (lf 7315169293) (lf 7315169293)) (node (lf 62128917192783) (lf 14161182740) (lf 62128917192783) (lf 62128917192783)) (node (lf 9372026984762366017742) (lf 134151828045866) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10035389090457605750796) (lf 92367030345768) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1098979476296319124) (lf 113260301500446) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1630359) (lf 7674476113383164837896) (lf 1630359) (lf 1630359)) (lf 13872496543863466164280)) (node (node (lf 119309428007061) (lf 1144046259834699888) (lf 119309428007061) (lf 119309428007061)) (node (lf 106115624272032) (lf 7084387492795500675124) (lf 106115624272032) (lf 106115624272032)) (node (lf 12986944728738600517712) (lf 1044912086343614476) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3457297))) (node (node (node (lf 4630585349) (lf 3342673) (lf 4630585349) (lf 4630585349)) (node (lf 22542605918217) (lf 1008918473160097808) (lf 22542605918217) (lf 22542605918217)) (node (lf 100344827939109294114947084) (lf 8265060184905422045248) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132506789159081) (lf 15973220462) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 13624500363) (lf 112163272884240) (lf 13624500363) (lf 13624500363)) (node (lf 130853293572238) (lf 900803496411463704) (lf 130853293572238) (lf 130853293572238)) (node (lf 123709085573325) (lf 1044957720103157796) (lf 123709085573325) (lf 123709085573325)) (node (lf 16175194349) (lf 16375513136) (lf 16175194349) (lf 16175194349))) (node (node (lf 29139004465157) (lf 12886237248) (lf 29139004465157) (lf 29139004465157)) (node (lf 106115288703129) (lf 864777997927317534) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101272265) (lf 8560036922513145774088) (lf 15101272265) (lf 15101272265)) (lf 2056437)) (node (node (lf 10671579283) (lf 229392) (lf 10671579283) (lf 10671579283)) (node (lf 125908377215173) (lf 927840487338524724) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925349) (lf 134149814779916) (lf 1925349) (lf 1925349)) (lf 3440925))) (node (node (node (lf 13221798021) (lf 3490145) (lf 13221798021) (lf 13221798021)) (node (lf 57727649128457) (lf 954846689523630104) (lf 57727649128457) (lf 57727649128457)) (node (lf 130305886822541) (lf 8855365009061525962828) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943819) (lf 1044925280483147812) (lf 16040943819) (lf 16040943819))) (node (node (lf 112159649513604) (lf 83570937061400) (lf 112159649513604) (lf 112159649513604)) (node (lf 11289920815357093109794) (lf 98964099989532) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 1728707) (lf 14161428530) (lf 1728707) (lf 1728707)) (node (lf 16577880243) (lf 9003074055346641010738) (lf 16577880243) (lf 16577880243))) (node (node (lf 954862087250813074) (lf 17046683683) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 102816351084699) (lf 116559507521576) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810587) (lf 78074720927756) (lf 1810587) (lf 1810587)) (lf 9408965512754617893054)) (node (node (lf 10551960982613777399822) (lf 1080950779503951888) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 15503843527) (lf 123158187999296) (lf 15503843527) (lf 15503843527)) (node (lf 7852597349) (lf 7674674275065304383502) (lf 7852597349) (lf 7852597349)) (lf 3260711))) (node (node (node (lf 40133315338245) (lf 3482023) (lf 40133315338245) (lf 40133315338245)) (node (lf 1044936279962452104) (lf 7084360455804573614104) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 131405666967751) (lf 14161084424) (lf 131405666967751) (lf 131405666967751)) (node (lf 69826572574827) (lf 114360350015526) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 113810124955783) (lf 139651063988252) (lf 113810124955783) (lf 113810124955783)) (node (lf 64324987412517) (lf 1144026463994478620) (lf 64324987412517) (lf 64324987412517)) (node (lf 680007) (lf 15973638254) (lf 680007) (lf 680007)) (node (lf 16443547829) (lf 129756331606096) (lf 16443547829) (lf 16443547829))) (node (node (lf 13745439023113) (lf 918844288233209928) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953575583) (lf 8855337967672552390696) (lf 12953575583) (lf 12953575583)) (node (lf 6241755165) (lf 6272631652368769122316) (lf 6241755165) (lf 6241755165)) (lf 3318163)) (node (node (lf 123158188531870) (lf 1080962874132037648) (lf 123158188531870) (lf 123158188531870)) (node (lf 128107132035271) (lf 116562057658446) (lf 128107132035271) (lf 128107132035271)) (node (lf 15369543845) (lf 97866467393556) (lf 15369543845) (lf 15369543845)) (lf 3506491)))) (node (node (node (node (lf 1204359) (lf 3539273) (lf 1204359) (lf 1204359)) (node (lf 1026919682161262724) (lf 918839882200645648) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15772262603) (lf 8855355991966666555450) (lf 15772262603) (lf 15772262603)) (node (lf 66528037642281) (lf 114359947362352) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1006739467) (lf 3473791) (lf 1006739467) (lf 1006739467)) (node (lf 12819194023) (lf 7600896311467144855576) (lf 12819194023) (lf 12819194023)) (node (lf 62127843418185) (lf 122606687879206) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856946225) (lf 1098976173398310960) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 82814444134824463330082835) (lf 12080144436) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 35737953542169) (lf 10604183582) (lf 35737953542169) (lf 35737953542169)) (node (lf 5973385289) (lf 81372987424776) (lf 5973385289) (lf 5973385289)) (lf 2056315)) (node (node (lf 6789122479188201341064) (lf 810731499300257808) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1614019) (lf 7527136372163099492404) (lf 1614019) (lf 1614019)) (node (lf 1585320401457315920) (lf 6789203536828359393292) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3195157))) (node (node (node (lf 2483200005) (lf 3473749) (lf 2483200005) (lf 2483200005)) (node (lf 57727649128487) (lf 1008919572671741968) (lf 57727649128487) (lf 57727649128487)) (node (lf 114912724082829) (lf 8265069192104676802624) (lf 114912724082829) (lf 114912724082829)) (node (lf 1049465172316979368) (lf 1071971071261786192) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 42333143932939) (lf 131954482479120) (lf 42333143932939) (lf 42333143932939)) (node (lf 3288670225) (lf 1080947481506611224) (lf 3288670225) (lf 3288670225)) (node (lf 132506252353743) (lf 14161362986) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175177961) (lf 1071961172301299760) (lf 16175177961) (lf 16175177961))) (node (node (lf 83418980840614172431630340) (lf 13826023502) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105565532881048) (lf 927828392710619166) (lf 105565532881048) (lf 105565532881048)) (node (lf 1007709) (lf 1044909887320358920) (lf 1007709) (lf 1007709)) (lf 1941725)) (node (node (lf 12550627467) (lf 123151744991248) (lf 12550627467) (lf 12550627467)) (node (lf 125908377182341) (lf 109963645616186) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925351) (lf 9002947933666353479692) (lf 1925351) (lf 1925351)) (lf 3359007))) (node (node (node (lf 2617368583) (lf 3195235) (lf 2617368583) (lf 2617368583)) (node (lf 128104447402149) (lf 6641539518842936737816) (lf 128104447402149) (lf 128104447402149)) (node (lf 8707800064226900869260) (lf 8265096221399022469198) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9224444023324234301610) (lf 8560118002699601379364) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 43431850270731) (lf 107214463729692) (lf 43431850270731) (lf 43431850270731)) (node (lf 133603213615283) (lf 13825064988) (lf 133603213615283) (lf 133603213615283)) (node (lf 64327135043605) (lf 14161526846) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528306159701) (lf 129754720993336) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1677910035) (lf 900822190994817082) (lf 1677910035) (lf 1677910035)) (node (lf 1126004372998078618) (lf 139649252048936) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 2056403) (lf 6789068428839538032652) (lf 2056403) (lf 2056403)) (lf 17114734817)) (node (node (lf 88521357582479) (lf 864783491727163408) (lf 88521357582479) (lf 88521357582479)) (node (lf 40136939708425) (lf 113263120072776) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564549) (lf 8707800029585975410702) (lf 7852564549) (lf 7852564549)) (lf 3375405))) (node (node (node (lf 40134926082057) (lf 3309941) (lf 40134926082057) (lf 40134926082057)) (node (lf 15772115115) (lf 8855247886883911794712) (lf 15772115115) (lf 15772115115)) (node (lf 8781650092566125297862) (lf 950350790235832332) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13503584177088541573198) (lf 11408900138) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 9346855575561) (lf 13087522846) (lf 9346855575561) (lf 9346855575561)) (node (lf 64325255864341) (lf 116556286296092) (lf 64325255864341) (lf 64325255864341)) (node (lf 974871) (lf 1062965523287736382) (lf 974871) (lf 974871)) (node (lf 2023543) (lf 130857453863016) (lf 2023543) (lf 2023543))) (node (node (lf 10330428896601853558792) (lf 1144024269602144328) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 17114325151) (lf 8855446054063609479208) (lf 17114325151) (lf 17114325151)) (node (lf 14832804045) (lf 8707601870102859120652) (lf 14832804045) (lf 14832804045)) (lf 3211529)) (node (node (lf 352291) (lf 13422362640) (lf 352291) (lf 352291)) (node (lf 119310502109321) (lf 139651802185806) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449927719) (lf 9002839851673342902292) (lf 7449927719) (lf 7449927719)) (lf 3375425)))) (node (node (node (node (lf 1597579) (lf 3457357) (lf 1597579) (lf 1597579)) (node (lf 10847144904496058220550) (lf 105561169854480) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8634004080183119200394) (lf 1008908579166224442) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 108807751488355205487591464) (lf 11946688562) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 9597722763) (lf 13086457872) (lf 9597722763) (lf 9597722763)) (node (lf 16040583339) (lf 7379562404179991855128) (lf 16040583339) (lf 16040583339)) (node (lf 62127843418129) (lf 116011631378500) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129722695761) (lf 1044936275599491120) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10403111059) (lf 1008905279020490804) (lf 10403111059) (lf 10403111059)) (node (lf 35737953443865) (lf 8855274911780210950174) (lf 35737953443865) (lf 35737953443865)) (node (lf 8120967257) (lf 6125057697579801018376) (lf 8120967257) (lf 8120967257)) (lf 2089211)) (node (node (lf 7969822190145161576584) (lf 900803493189845008) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 46734412161093) (lf 864790092555223092) (lf 46734412161093) (lf 46734412161093)) (node (lf 8302034753247350751392) (lf 7674674273965792755724) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3375385))) (node (node (node (lf 10000343173) (lf 3490135) (lf 10000343173) (lf 10000343173)) (node (lf 31339370061861) (lf 123153356161040) (lf 31339370061861) (lf 31339370061861)) (node (lf 121510062301381) (lf 1080969471739166784) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315742763) (lf 6789149506826970382372) (lf 7315742763) (lf 7315742763))) (node (node (lf 5167521805) (lf 878300893584719896) (lf 5167521805) (lf 5167521805)) (node (lf 7583703057) (lf 11274616860) (lf 7583703057) (lf 7583703057)) (node (lf 8855446076609906966728) (lf 1728560) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1085498367919587536) (lf 1098992666072973360) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 117108257235091) (lf 16107044899) (lf 117108257235091) (lf 117108257235091)) (node (lf 11585104751532957909018) (lf 1144001175227400222) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1007691) (lf 114358336749576) (lf 1007691) (lf 1007691)) (lf 14093884496544902398014)) (node (node (lf 1279072873654468628) (lf 810734797835190288) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 8412670172895966150788) (lf 123157785346106) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990891) (lf 936836692953399310) (lf 1990891) (lf 1990891)) (lf 3490079))) (node (node (node (lf 13355786375) (lf 3211625) (lf 13355786375) (lf 13355786375)) (node (lf 101716168319113) (lf 8855148807692109463576) (lf 101716168319113) (lf 101716168319113)) (node (lf 1695823) (lf 9371954912317672259668) (lf 1695823) (lf 1695823)) (node (lf 132507057873101) (lf 129753378816036) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 9961593089371192508422) (lf 107215269134364) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1089970077883973778) (lf 983068) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 9003002018649834406084) (lf 14161674320) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 66528305913909) (lf 127556100358206) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 2080563207) (lf 927843788759089210) (lf 2080563207) (lf 2080563207)) (node (lf 1564735) (lf 7600923341861002149928) (lf 1564735) (lf 1564735)) (node (lf 2056347) (lf 738678309214519308) (lf 2056347) (lf 2056347)) (lf 1843393)) (node (node (lf 8191210140627843104910) (lf 1080956277062172688) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 57729796874249) (lf 13422755912) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443580645) (lf 90169885884436) (lf 16443580645) (lf 16443580645)) (lf 3309873))) (node (node (node (lf 92919001325703) (lf 3424633) (lf 92919001325703) (lf 92919001325703)) (node (lf 3288686605) (lf 105563317338136) (lf 3288686605) (lf 3288686605)) (node (lf 8781650092016033906830) (lf 14966423564) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194343) (lf 97867943788586) (lf 16175194343) (lf 16175194343))) (node (node (lf 44531361898505) (lf 1144021518340046878) (lf 44531361898505) (lf 44531361898505)) (node (lf 99517816152213) (lf 92369580261406) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777863) (lf 1071972723750453328) (lf 1777863) (lf 1777863)) (node (lf 17114783987) (lf 8781695118660283990078) (lf 17114783987) (lf 17114783987))) (node (node (lf 10330573028832560971784) (lf 1008922871206674467) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1441187619047669808) (lf 109963242962996) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 778319) (lf 765688905688498188) (lf 778319) (lf 778319)) (lf 3195149)) (node (node (lf 1400995) (lf 15033171984) (lf 1400995) (lf 1400995)) (node (lf 128107668906121) (lf 139652204838996) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638257831) (lf 134150351650836) (lf 15638257831) (lf 15638257831)) (lf 3506497))))))
set_option maxRecDepth 524288 in
private def p28588 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41de264851902661b7c2b684dca01313348045075817a121c0874fad899a3eb2839c049018d3fa62be902f1fd23c72838c6a910db21bc436506f817a0712836c3af09bd41ae3fd83869eff13342bc86f11efd40c628d9030a05713342bc902a9e4f39a41288f26909f213c42887ff070d41a61608386a0cf199c832c57b0e71418e09581be9f7f160c7df5061899a40aa82fc0f703813ef61b0815907023ef47e9505d86ce3c8e2c08f22a0b740fc3884fdb8b023f6a82cc1490282009280fc1ab203d415e2bc8738a0ab02f40de5053882a1582828c6590e713f0e28f8f110dbe3f0a827c1330ada1b7c7e4504d8ce238ba810d0210e193c8e79181cca09714b40cd50498a9a153c1ab50478df20d8c7ed5045839a3ef41c250439f760e0a820c125037d3f1e2be8fc7205d40fe30f887c8fdb22343f64fd58992159478886df1fa920ee448883b09f140f637f87010b91138e29684e29003200c400503b912e20a64378828a0733c3481bc541038140d6039817ca0670b1c1c35031825605ea817c51f0ad2164a816c58b06ea3c5a815c14709c540a629190278c2a1c4a2c7c51d0942163a812c4d10ac1408e0528024a04313cc1f3501f825206fa80ec07302f1406e2f182109f6b3ed44474ff78b163fda80cc51d094616427fbc36d1e2d3f762b48fdc8f6f1fdc3ff889110a21edc4278ff703993e7e2668f9ea02f3f740ac8853039a1f0640187c0a02b15a42908fdd02f6404e42587a391021e8a7dfcfbf03993eee7dd888ea0231fdc1bf500f8b163ece1b88fb29fdf3fbc3db472789a21c9c369500d8b121ca41ba874ea017133427150098752137a803c4cd09bd4016428884e9f4b19143568fa4a007047416d5001835606fa7ffcfc50f413ee60d281591f720732792cf2502f502560ac8fd28127024c00580949ffb1edc4488ffb8fee0e0a7fcc66d0d513fde27685929feb1a0c34485c89fe701cc1f14ff182563f262648fc89f9716047e54fef9122211a7e5c593108e22443db888f1f953f3e28d84c91f9d3fb67888feb87023fa642788510ffd3f9e4238fe59122223a7f1c0f703793f860d9858b1e2e0d5c0b482de9fbf09dc2e44fdd8a42164a7edc73f111e22447ecc7f707013f5e1e484089fab188426e4fd38b060d840d681cc90670fa4419888d102120d644088349fa3132428a84dd0c423c427e7c4dd02f63f36419888d0f413f2e0e684f70e7d3f2626e883511021ebc0df47bf90a21efa7e3cf39037d3f1644687ac9f871c447e0c84f10a222127dfc3811f7b1edc7ddc8910fed3ee60df8fb78f6e3ed644887aa9f67059478b441d836e10742b04f618b0a3d827d8c3c307c53ebe0d881dc9f5b15dc1d484e09f570c8c293817c8f9701ec304c7cb11121dd2303c6090c0e144a7c5c1fd0c123e2a7d4c045019d1e9e42887a69f4f028c0634fa58bba19aa7d0c1ff1f413e8e3258fa1814609ea068c0ad0ac10336066800d01a10c0e100811d06063da27cfc57109c53e761c88429074d3e6e2b080a50876033a405c84510153e667bb87c29f2f033c7cac43d08a215827c9c04502953e461e680249f1f0e4426b83a49f1b17743194f8b80ca089a7c4c1b7036a00927c3c36b06a51dfe445877e8ecb1d94004421d83ea17dc10e4f85836a0d5a3b3c76700113e0e34d861a9ee33dc416443bf872e113c1df4f818722175c26b83a69eff14ac271444b889610e42b047e191121f823b9c7730f513df62ad845890ef1b9409c876f8ede21da7bdc397077d21d643388749ef307ec023820e90b307ec42c4f6383f63d8a7bbc8890f953dd62fc86329ee7191c32485609ee31f2c44487dc9edf07ec36685ed042e003c16f42cd822a0b327b6c397009e17bc1dd4f6b872e013c2f783bc8f3707d410e476f8ede1e6a3eac8890fa91f8e3e6845d91161f8a22bc45d0a96115a7b4c6cd05c13d9e0fd804f0bde084a7b2c655015e09ea42cc5ed0d9a0b8400782168ed71dac42c85aa9ec70b6c16e800f0b62085a7b0c5710a52167a7afc8910f6d3d762fc86309eb717843184f598d9a0c0437a4f5786420c8c5324f55864a29fa205c05508153d4e13682670bc618c27a8c0af0ac13d3e37c8713070a21fc44087fa902b21bc40a463b8d7a18e631d85ad0c71349611b822b1a493d362c284af082a11e21fac5871e650fae1fa83eb0a253d2e327868e8e571cb439585c89e933c840f18f4783620092205c5f5043d101620584ff08091d363a687628c9f193c32685609e8b14cc0ce4f438a66067a310c8490c3f223441945a18c42168430f4f418ada136c79fc1bd1e7b20d444087ae9e7715a40de85911e731eb444688489e6f103c215441b883611fa3a3c5890a261d1c2b044f189ee13c439f4f358b0e0f2420a84ad08f13cce1e4847c9e630f24797c585096611e2796c7250e713cae20a84529e530a841ac4f279a5234cc11d8d369e4b1edc448879e9e471cfc1aac7bf10a222620d0c1ab067d065e0d08503032d0d4e1aa855f06a53c860b481af03c53c7e2ef86309e3b0c641c04f1b8cc219a42e44f19858e127c05e810e9e2f06cc0ee4f158116101a789c3910942126c1d146958d321a5477a4f118afa14542b285929e1f2a345e9831717153c362b3849d08553c2e2be84a70a42165a784c5210b1d029605080a50ac1349e01d802f1a4d) (ReplayFast.packedGroup 6 0x1cf2893c04907754496232903b0e79448e27b8f088197027c0654fcd9f9a1372890c81307c5447e1ce812509c105f629286d509ce0e741f4817d07c544762ad845aa237207c3d8511980b2023a885c6f92215445e00b814aa22b20a43de5113a13a1582888c4490195421636a9084a21f0c740bd910d89ee1c42885c6710e7944262299107813e41ca881c56f1f8a1fd48815105834606f2881c1bd2203150421550ff88a6115c20c90fd808a031a87dc4170b9143e683b86df20b543de29f873ca1eb150c39f50f384ea0d62878c6f90e7943be1a88560a1db06cc0f150eb807e023a874c01b029505f627a870902f9439e27a83e2a1cb135c38650e38e3a438637c873ea1bf106422a50dd8786119a86dc0430771436628181e2a16b40241d490b4a1af05640d281caa1ab1a0423d50d38c421362868c5690b2606944238f5f0395433e7db81caa19b3f9c2c950cb8c3e21242c94837903e20da864c4db0c3e431e4248590a18b05a401250c38aba11fa860c6f109cd42fe2f583baa17b105423b50ab8786103c23350998a82119a849c0d3039540be0b48122a0330d7c0f1501589ce3db418948198eda20627f8c7a3103a149c84990309f9b3f340bc4f9d8146033a7a4c81d1e923e741ce86d509cd3f46328827a9f93013c2f782169f733f042cb4f9d8c2a1c527aacf5f108e165a7a4c813103a18541f084f30e253d0620784649e7715a48554d2590461192448c0970eca1f92446c4350ac1222e3b3877691130f242004881807e010c270405f80be144a43fc3cb0b910ebe26683ae90f30c5c84c486f8ada3f22434c57d2029160e2c18fb890cf15b47f847b78afa1eda432c58b1e91218e2648f4090b715f479d48578aca3f4242ac57d203121462be902e908b174c7ce484386423d52420c2351a490b360fc82cc881708f420541cf8b06073a10dc1f50435165e2be859685a307e416842cf83f20b3a169c1f905a509ce0fb827287470e441d143a587220e921d3c391074d119e2bf846689bb132426e44d9899213622cac57d0b291cfe2c0873e8397160c0e541d18b0607423a0c5810e811cf62c0873c8e8b16043a2446d8afe11b2235c57f08d511962bf846488d315fc234420783e6081a3cac8510f291e4642887908f6721443d9476990f21da23bcc8790ef1203e445880e8ecf222c3b348079116201a3cbc88b0f2d1f1644587c4903f21bc40f47db90de1f6a3c7c86f0f1d13e644084f8903b220443f479d911a1e7208bc88d022d1fd6446881c8fb322343ec4545912215123f5c8910fd51dc63fa8770907f1fd4434483d8fea218a417c7f5105d20363fa880c905b21144164787908a1e1a3bdc8450ef5058643381608fd3219c3f4479990ce1e622d5c8890b550f1e44483c68ecb22243b2481b911221923f8c8890fe11e0644487808b5721542d5481990b616aa407c8570b55151642085448f3b210c2a244f9907a13e23cac83f09f1104e40c84128ee3206c20943c7901e0f1a0b0c79d02c1045e3ca811680131dc400447698ed2002285dc6f920bb1c740d6905ca17317d410fc1f5043d163e2be858e839b160c0e650ab8a4216462be8590a0db006c17050098a5615dc80447438b021d0a809c57920d9137e25a84de9f5f162c7d750038402400a7c0c0391f013d662f68f589ed308047b44859860221627b7c3011edd106e2c3841a842f07ec10b421583f608521dec39707791b4e26886d28247134c091421183f60842109c1fb0425083e0fd820e844f07f4113459f8b0a167a273c4cd09cd138626684e089cb1334272441f8736107a1dcc39707710eee1cb83ba88f3161c23c427b83fe09ea23dc58708f511de2c3847688fb161c23e447f8b0e11fa3a7c5890e9d0b8610082e085c7080417142df84020b7a16dc20105b50b7610082dc83c3162c0f041db8b16076a78bc58b1e2d07762c581dc83bf162c0ef47278a5e42aa37fc6ff0e4d3e8e0ff8fa29ecb07fc7b24f218b163c820f1c58b03c53c26290857d02fa404c78450b7882a116285ac73308ad42ce2dc8632a0db1334376906ca163161c1e48512a15f0bdc17c8e54a15b135c66650ab8b0a15cc25c859e858b0b14354482190a22082854c1a5037d18d62f186349fbb15f47ee50a7880a100c2ef85fd0c65164e2be85928f5b22343d681c4a14b160c0ac81cca14715b40959000a03707ec80d509d8e461c842e448178a9e157c39c48139102204a401d01302ed198e331909c8f531ea41f18803102d428642990010f6b200c3da509f8ada04ac0bb8fff2001427632e85c889bf1a0426f50478b021c74823488f91221604447873ea1373f04389502b8ad21c740d583671f973f2c27684eb1e453cce296902a89bf162c0798f3289b7132426d43af89be40241d7866aa13304a484bd07b070d425603a8112a08b160c822509389ee1c4a848cfc50ff1423e1e183e6a11b208c3c550558ade41527e4c1331f911db600488450ed9405e2b481a50b06405a815c6f12055422e0ac817a89c713342bc84e2a11306dc20c8560a10f01c40be50858992049426e5083909222343d681c0a10321fc440906aa0df15bc83750718e2619c483888828f27200c3c948239122208a83fc5f90d1d05fe01e80c682ef05fc27681769f6716140f38fb2a0fb150c29b81bea0f705ec83cc7a30ff5)) (q (ReplayFast.packedGroup 6 0x48c672d8da705123a9a917c0c3017627e2916c0a521f93a6e7488e9b067a39d2915c1ab10dd38f611e8e3ca137147c30b909b0b2546768ce901ea453006c0a85227814a47fc06352258bd2084290bc04502a107162b780c3038506ee0dd8539038944b62fd870295670ccc1968ab314d93c2628f859295673c2455951238ace1642784c32d1e12278a873c04901953c263af92171fba21243fa8fc50ad2026419683151716439c7848b81017a489c26a85691fba21244258913122e3c245c0912d024a20742bc9122a25b02f47e29225225d3c267ee884b0f46204c40e85690a423c22873c481094e1274251849117122e045bf912d17053c262bb8f092246049490e817709ee01cc3888b7f0daa4022784c521073a0ea45bf807321ce3c22891c52109c2139c29586d516fe1c440399122a44b1e8c90e81bd236a05dc0ab815b035217440368073244940e642487f51f8a15a481c5227873a40e2912c0090749488e0fe81fb04d5488602584e6a43f012c02784e09f73147c2508fb9204d44b6317852b225944c63dc80bd0ade44c290ec52702f5486e29f8464a43320748145211a00e48448055217865a2e1a90ac1b303d9484e8059007023a4846026814aa41f15342a78358a41b0a6c1ac520b8446182a904c0bd09320432903c4c51f5a130a23ec47d08f6143c2ae81e29f5b14ac7d65205893e02f46c652038c1a1c4a900c5b70c6147fe022804909c13d1e2ee826a8f5b47940f081df02d63d1a04cc7ad06660cb404c8a6ca18f0e7c2b28f370fea431a8fec55b08a547ee1b681b306ad02663af87ad065a02645c351f78366077a8fac5030a1e101a04cc7ad065a02645c54ab590963cea04cc32d0f5a2e14290857d0f5a0cb418a856512262b140958ab516021d545c686f923523f740aa815702b6211c4248fc50c3e136c1c6875d1fee2e2404c8b7a956b05648d44ab3865a2b123d6d1f5156a0ccc3af8ab323ee1eb436f8565025a137430f887d10721dcc88747ad86661eb452451f98b7e1bd270fce1f1bb60bb470351f78f5a2b628fac7ad15bd47960d7816903b9432e2b290caa05f06bc81751d586da077a8dec1691fed2ad63d6875f15b51eb68ea875f237a0ccc55a91e518062ff428a83151bce1eb450151e5a37a0ccc54651a1817246828ded1d5071a47943aa831506661d7c5438ab30dbe04cc8de51f38c3a01ec8f8c77b10c147be4248fdca3db11c426151eb881e11a23d6c56923d605dc08481030f5947ae2b487a10f463f1442581c5020e3cea8deca89236e46f287cc51921f1413e28c904ea3d31c941ab51e78ce21d0a57bc1b505bd2ad655a8af7025a294a55ac12902662ad28f2c1291bb543160b590c4a3c71be457051e18c2a2c2a8efc36f03c147760d290a4a3b7207438951d9817a15bc0e051d78b7e19aa8eac333065a053a8e9c2a10e9d47368e691d523a639da8eac27d051236028e9c2831b11473672691cd1c8d474613e828b1d15473e1428eaaa39b09fc6b951cb809647262f682169567147c5594f2582b23c9485251c78a6e164a559c5190a4e2aca8e2c3f907de144a8e1c5fd0bf6144a8e0c479055211da81fd03f09b920de2b5842f106e13728dfc5e9042d46f62b2905aa3770e7c26d51b98df22ffa8dbc6f9151d46d6293881d0f461c4c27b817aa367056458b51b1894e16528d7c51f22cd42a62b490a8a33315a48cc8850a327464c20051ad825221a28d5c1ab03813cae3338f2a8c43188483b41538af6199c229414f82a6003c0a751a9825621a28d3c0f31e6946962b691991e213f8e006808e9f9b05640d2851b025615b47e684dd106220e47af87b51fc6072a8d1c129063a21a28d0c0bd016619be1d18009901a0022211c047018d02661c88fe50ada13240d5871d037a151439e80350132108c3374771815200923b5c0830049104e3b584128cdf19c43378770a33f03cc23f519d9e723f728cdc12b0ada3f748ccc8491f8a42a27e1c31d1f85465e36686f4a32b0ba419f5087864a421a8c9c0431ef546461cd8560a31f20f4004518d80ea04428c5c5650b21462628881e29f9706b41b3871d1f95461e2f49185808e085a8c1c6f90e214606041917f811200928bec6270c5a17228bdc22104cd45e632285c8a2ef09dc1ac517581b6072a8b9c5ff0016089a1ddc5e7077545c60d281cca2df40fc3864d69817a0e7c6b4515d903a204c27c871307ce055418a915ca2db1eac7af8823227f44fc0e5516b87a203c47a643e989ae0fa28b4c41908b53c5e1af8f16a2cf3ce42c95165a00a164a8b1c09f018d458640e8710a2bf1ca43a7515d80d2067a8adc3c908ed45662ae8458a2af036c0e751558aca145424a839f2191432e86584dca2a70ef42f38458a2a3078c8a7c0e701da009286ac4b1082a4352795c4b11e55408603a8619204145361108066a293162c28685052291452e23580fd0d5145263a781d50ac1451e27f850f03391dc63b880089ff3034c07e8ff908fd1eb62c887ad109145162f78f7aa28720a4426514182ca067a89fc4f508cd44f61ce8406a27719c4235846909ea15040e551398792130a89bc6450cd544d602e8268a2670e7436a9006a2633f140de50ff8a5615e433384bb1f5a0ea487f512f817a440a896c3a9111120ce1cf856b1066136a82dd05b09b944ae37c91298cda) (ReplayFast.packedGroup 6 0x12cc1e484010812010c3b552c986ca4b1e870854321494b1670a859d1d4d4b0e2ce8eeea5833d7c7f281cf0a86438295fc52706461c4a95ec59d1da54aee24f80bf0cb610c435592b9904221c295bc27b0b5e085a95ac399099e144a911c65b0d4d16f62da85bd0c62488a959c26107e20142091c2d5024536566ca84d71aa5048e0b1812280cf059c033514d879a4532958cea51d5e135c6f3525386c2494a957c059007a024219ac5330332066c0458334946f127c24d8485146d239647288e700494ab646d88d90049349633890710d5213a4692886aa0e31be4838470f8e1e13ac38a4833892e185441952ab86260c2c36682e291e723cc47b8024a527022c1988196a5230dc48fb52878d020fd293dc6f90e3a19c4892437f857a0dfa93cc52f0966167a934c36315c146ee27f859e8ad715ac8dd52678b7a07f40ff85c30d1e0ab2929c3631631421e2939086a04f147481348338a2e20ca112c1fd0449493e93d9278a48b00fc92251cf82d249a2265c2f724cd0f1e13e91ce822f132c08b439387260f1a91ec1652479491e0519252908b00d442250c98a2a15948644fc382ca3f0a433c52910cd472e18491caa02714ac80951a58e3a0d8c87046ff85ae1bfa8abc67124361d02789c13323491fbe19f87ef0fda1efc4498f12a03f3ff40e74fef8b1e1284426886d0d553f0e0f28ff69f5306cc2c587250af61582721c1b303b5347e207925e995b14a42b8900692e325c44c248419a3e32b44208e43048234ba78ad24f1d0d3c4e0d68e6986ce1cfc67ac4f703990d2e1a5856099e314cc1cb83990c5e3c52672c7250ac133161b3915682a70e5c1cd8152995f0e5c1cd857b0cce116a656cd1f1a6e393c1178e68994f3cec79c901e994b25941cf896699330a2c74c4c9586464872632c6f91f85219e2b884e08d5b146c433464d8bf219342e445518b2a3fbc0e7423f847e004c94e8fa718d508fe635929d01464a9411f8c65195231a49499291053608847d185510aa60d5c16b82d50c9607fc9438cf4847f32a494e92a518d63194051823f05ca1ab464c8b53194a1ccc64a4ca5994e4a9494e85870b0a1084224844f19c233142ed803b040e1f244058f130746122c5b94c998eba32a264acfa906251ab63ae92a518d6192c94e85870b122d4c64a8cf10d5a1a3c67285ad0d4a19ac2248ce0992b4a9494e85870b0a2d4c34e924719c131ae6608cad197131a61b58fa298cb32a41c68c9c847f32a411f8ca518d631a211fccaf195208fc1c68c9518ca3262657cca9195e31ae1c68c6aa50f154c2a8803d250e0ac4051802504f60b541ab4caf84ba32ba1dfc0490bce0efa67ac26f04ce17fc11085c9004a177c022831299bb088c133467b8cfe19ec2e44c91992233d426b8cdc88170bfc1ab41f583ea102a954c05d011931961208c6498d731ac64c52a783fe09ec2e08024995b09f465652a599da33041458cac92fb011c4be52a384b61afa936d26d040d4a862f1929f808e084a694c5231a514a6e2f1929aa53b31fc656828919814a6e13192998082084a12ec25d253149b63bd87c8997b16dc3354ca9a4da3272650c5ff18cd325e15586050d1d31b6302822698d708a464a822b0486325c94c8ca098cf1adc7c6423f98da08fc653824518d508fe125823f18cd31b665e8ca9048231b2659c3fd012108962dd8225004932c62ff8226994b329465e8ca7045a32c2652d29b194a08fc659529b846608ac65452998bfe4a5e02e822698d331a46588c6b045e329a634cc69045608d46334c6998d20904652529381524a4a94ac0f700a601e22a3c54709fa0bfc180900aa527161c2c5829919a6099a948c2690d5a0aca7cccf9924fd4a3e1b28363160d4a3602a9274a517015410f52898b1216143b152878b0e162c04f8cd2a50b3ddc3cd52838d364a062f9861ca4ff015c93a527d80ae086a93dc5870b162c3c2c3858906ce2fda93cc587177549de7bb821a8d5b17e42c385890c8a1ab434752758bee087a939c09f01e942e602b90b8a4e306942b481bc96eb12442538b74a31714548c5526fa1061652936c5850b1607ba935c83d0fa5334e02c80f4995f32bc6698cbd048632a2934cf210716076a933c2f31cc532be6578ccb048e329a657c23f049a32ba032c06500c611e2932c75d1c75498e03d9261901a1df27aac0db09223d540e7525f87861224233525d8d9a0b7a33ec67d079e11da332c577082a12c433283b308a5444e2bd9112a4b714742448590a4b3046c0538024a287123c33892590e7a13ac27985912286119292cc897113220a4802846509d2164292bc5691fd6164a92acd891c9a0a3c7554e3b8c9638e62f4866a96db185c30a8b6c9c3b38ec70e86a11c71494e02380cea18f23ac30a88e09ef721b44264e3d8af215ec7bd401d802200740634d29892a431a68fcd29048608dc1278d1e9a5338f412482311a5138f671e8d20a4a339746d482891d51493e72d82831b4d4936189811d05c5492e0f181eca493003400d814c802f002c00b814c92e3261c30a8970a48f11242615245830e0232921c04112fb17a4109496f92fa490c4b9849b12dd490e250849512f525f64c28971091625f2920cedf067a3a2291fc79310a548f60f281dca4772e2c5a08617171148e605e8112a46f17b41085235a45e2b42919c617168d))) (q (q (ReplayFast.packedGroup 6 0xc9484d5223857e488a9e4c2bf0d554f1e20a84ad22b54f160398110a65b01d430c83e68ccb199499650258b921cac812525b881e44fe06d913ea2431224890925aa75b12849d64fef8c2a3fba9d7d3af112545be2b4916724e113768b784dca787123c612536386624d8a811c50902ce408a9e0c2190cda0aba310c6211e2140fe8e186329a4b147c2b286df207e3492879cf8921e600929dfc61714dd4ef6389870d05ee06fa9ddc12b09b94ee605881baa76f04ac85453b5802200840a553b3824a06f29d8c6d523054b862b2812d0dbe4b829d7c7ed06814eb62448c3894df0ae487a4a69a75a29a418d8a6ea75b0c741928b42a75700b42ea8206a71b3f6c9c68380a75304749d3c04b02a14e9615e8e14a74746d43fd53a1857a0e0a9cfc4a10a4615e47a44e1b851e386a9cec4a10b2d4e6e36a93938af64e4a9ccc83f0fa54e5e0929000a17f138485f900aa3b7476c1c05395a2ca1ffa8edcfbf23b61fea9c9c6671e594e4678d873894c70c64190832314c5048e09e8122a38f147c8e340518a660514028538fa712214a820d0412015471e3fb87ff1fca40148e3538d8ff24e2e7e2907ca71320041d852c986322e1a947c365251d0b0e161861725914e1e0d28fbea70b1bc47cf53838ea62f829c0c6d51f3d4dfe3178762a6fb08d4946537b86f638529bcc20103fe0d4a82bc6f120ad40562bc9014a6ef1aec796537580c6089a9b9c5e70bca401a9b8c12521514dbe022814c9fff3ffc845536d80b200929b5c383212207027dacfb520014da607c81c0a6cf410c8d251c7a38e4382091c1b50245454e8a98454a6cb14d40e05363810a050c0cb4873a12245b22d5c5ab10e545b62b7916ca4af0d8492b47ef835a1fba38ac71507014d8640e86d522194d7e2d98024a6bb128c08946f38de60ece1d984e6a6b704948da535990020e0a9abc573097a167a9aac2b505760af44ef4cc5835a33129a9c2bb07054d467e2934f817607029a6d1ff01910ec615e838680a30ec444091ff243e01427fecffd0399446e207911b08554d2e24586a8a69314142b05347824a46628ddc573095e46ec85e5345858e036c80f5343895e167a9a0c5310b3d4cae1d98caca2434484425465f8b92197c32bc41704ee195a558c615176d2aae5588493094a2aaa558c99f0916268a556caad156212344d3510d89da443238ac7151f7d41ae36c82c720d511be2378512a6430b1c70a51db89ee476a8b6c0c30381458606d840f22da070289ec3c122791c563fd84ed26551b762b780bd058e070484883868db31854291881d0e2a13cc814412f85860e1a05bc56f034a0c6437c836522c24c8478e8fdb0db21b740ae815f0fee1fe43fd871b1fca3f1440e8743037e070438985f3025e02dc40c486f8a321b7c0d2886ea67f0c641918a6ca6670d8478e4d2586364cca4eac9d5081e0b0c30b8d24a67b103c9944fbb86422d421bfcfbb06fd45861b286f925860e0427691610ff51bbe37786eb0b914cee36a86591e594c7e18c81ad06c24c7c2768fbea63f0d840d683191e3a3efc99587fa8bd70f24259852f232610042f5931f0e714ce618c9046a66f0af491153358c1a1b5438653338c2e1c3a96dc72925b64cc61ac86558caa107a997c4871e6d4cb63958560a65720748865329890e119a7cfc5291f3d4c9e29783c90966100a7c8c3991f214c9618e8b7ca6471c941ac82770cd53fce24c8ff2a6431be4961519389660f2429791931fad4c7e2f385dd080144ce30680691fad1c5640e88130e2a44cc1f0531d8c2a1aaa98dc60d1fad429619185270df20d94852442f893e02fc32d842e89df13bc3ce53198c5e1afa5d0cb8f21762e8298bc36518094c5637786eb1fe91bb6376900a8edb1db43e852c79ebe3f949635277a4ee1dd2989ce551d8a0bb46f946078c0e089a988c5b30b7618ca95ac5bb0b8a1c0c95a530f8b6616ec318530da38618c282dc51920b54aee15f92baa28b013c8a250f58cb61aaa852c71110f63d7c7f290f521494c2e1048312868b07dc0fc8344a613012c8df524da49a0c322e1c11d05c116d62da85c30cd544d689a808304dd4c1e3678702a60b196c15f80bf1b21475e2d891d68863192c13d442d885a14d421853039fca4382980cbbf06ce301280ac6f120290d0e5438325169d0b2e1658342a5ff02641c743cd879a020c20352fd81b6119a97dc05901194be615f89fea5ef13f42b052f58bca179c2734c498a32148c62452f3879a1022891c48322454bc62f68214a5df0f4423f42d3822a0b4a966c6f925994bb605482b2a5d703c40125135a26a09ba974c51f0ace1b7c24a5287976e01cc4f944b5896a4a1a89ad135011d4b9e1b390e2a5cb0cb41c752e38df23022970c51f0b26212c40e87a3221d4b7e4a08945004944e620391390809434e0e580d308fd125624a839f21a6164296ec47b08fe0f2426352db8b121ca47a88358a5b301cc0be5015a01614ac80a51f98b5e47e296bc495144d4b5639c83af8a560eba969c20b06254b4632c86d50e714b3e4408198a59b056482e528f86c22f12591d28f24a62c8a7ebc52f09663f5a964c365111e13b47a752bda57a388a7ecc3651fb23d7c7f292c8a5970aec1c352c386ca3efc2a18fdaa08b4b0c7164fd986463f62447c6f906ca0e1482287f70a86223a3b5d17d0a5e) (ReplayFast.packedGroup 6 0x42c42a484d3204a00941d58087080551ce9458594a8e32804a37c0bb15b951b656e8753180215a4603885110923f14a35c1ab28c55196a328753180145860d280bd090e4582a34c569269d519e3aa8bd0a68f4d1c56e5465962a301c28f8add0ad2069491388491f8a518e9a78a00a8c3040c1c3535d80e64d72a2fc257055d223e0ac8323111d5176a1a8bf28f231e443ff545b8a1a100aa2cc44321cd067e0b2819ea07f178c81f500385fe400a9fec5d127f9515e0d9872906ea0d62935c21f24d6186a7ebc40f1fae119aa2ac6f90e85514e1bb80f30e9e156c2af847f0a1e078aa28d3c30ac13d0e198808b1e85200e4018592a89f3d9432580d104f55136137826d0412088487942c58c2e0b127f5cfeb1fb9512e07b8178a893130c80484c4a88f04947cf544586c22f0aa21c20103fe0d728e8c2bb116d471e9aa8b65a38e2d9415f89d6a38f0adc15c8a1c9d6f018c1564eb58632280a759ceb31d6e1a4c75a4e119c223812722c2871c89384670882831ac5408e0b190229c8f471c1c146959c8e1a5477686931ddd391e7788ef70d3e3be21e3ce4723a20f1c73b4e479c9a397c1408e469db303342bd80a49be73b646f950afa15e0bac17a8e52a15f39541778ec49db342bc76c544184b632c28eac1e923a950fe37c858ea87b01fc11080670566180c7a953438ae64d0aa1dc38d1c294ef628f81a50ad2164c424884b1f8a20749de5439a8520d6a9cad39507054596275916485870c84161543781e650d6257847a833f079c2989403033e0772a19d3ef108d433628f90cd234946268c4874ea8631424269855503c6114c22c8049229d50be1919046a85b3f148b6542b86ca33d47fd51218146108a85fc51d07864482440c881217d4dee0f881dc9c4b38949bd8e22a8530dac13d5427a5ea139c805844f0a56449a212c42507b60e8a7cccf99040d509606380a103b5508e00a800d012150867038e150456383a766cecd1bbe398c1788e529d9b3b346f782ef1bfd3b3617c82ed1d99507e07d8d628d9f0054006808c8d931b243678310a83b1b14168541b8bb20be401b8206a4b70ddc34680f308f940d62929034a23714cc7c880250102100a3b7c8231ebe069492d46e58ade3e7c6568125073a446c0dd4137822a135c36281370ede1b9209ac115026949c61e58406944f1a941ef8a269f173e2c11385ff080d433e8b784ed034a433c93854199f8a21242ca54178a3e43422a8c1a50aa14d7e81d928ba47e043a2d3cf770fc24a2c2d382d09f831be45c6458f8a3e18542c78fc10e19067e0cf819b00b200fc92c421583f64d7c10a4d29817e34a28efc16503ca477a967c52d028a4b3aa0ac6cd05b9504e029802901ee01eaa08c5d103ea503e1d188070f9950062ed87c5100e50041035255a0ee04cc41c87b5037544fe92a913e87cf13b427a83e6a5db4bb413d4f2983661ca4794900ca81b149427a817307cd418629690608f3708cc3cd540b8ca609eaa04cecd1cc60b9c76c4c4589223112a03d4051fce4692a02c51f0b2d4fbe4118fe508d14f1629383230e214e0609293808c8f192c3238358a5e30c1c9784e3f9c96395c11b8e3ea4ab4f1492a82891b554f16147828b1b1144fe72f93ef24a943de1bc933f1e1d160e0948582a11b208c7af913e911312b4444503b8ace12742ca4fd7a11a41d23a2c08b1fad13ce25193c488d311ac23484f321ed11b67ee8853100221247e288470fd615a438e836303560d041c1827f038107460e881cf09ea13dc2a0854308da40ec3a2540382ca079c0f05401825a0e929ffc0290b9a10a49fec3dd07454fee0998d58a7f306947fe53f7858e213c8d853f582563c92977c1592345489e2b48592a31b06b41b081ce89e30d9427850d382aa143c869514d81e24bba278cfe51ebe13c284cc2c1231913a62489099108e13a2624c08322992c8e9478b2289b3145426c456b8a3e312228bc5170ad5473e0d791cea2bb148c8ae514b8926452a7fcc0ff1ff13d262918f48a253133491350218a464082887c527221d3f869bc8fe0988b129c2518c44a22b0f04279912908fd39a60d68fe51ebe1c74734453586ca2ffa274c0db09224fcc2cb85390a6a13a40e7911525f94f961ce865927c94d669ac885289e3073c0e8854309e14fce24885952132211a22bc6bd0d6e115a9f8c68b08fd457e1b9915e99eb3d7c7f287410e86150c67a53ef851a35ca6e4d1cb26121ce21d9d1c90766085a6a8cd51020637225b8c9e100e62dc29e1c4d309a20b7a2d5c5ab0dc5455e3a184f322ad4bbe20a92eea75b4f0c9d68c28a78712849e152d3865a4b4a84cc8231ebe036c0e881cf09ea42629f6c7fb07614c969928a7ea7a70cc49e953eb8c021c0a314ccb10565188e31486230b9146462679190a7d3129c2cb53e7942a124461253e588b6115c20a84c4a7c73bec74782811d5d4f86251848914314f7e33384bb08a54f7626886f4a7b702047a2447b882a11ea7eac51f17123f545fd44d98aca13629ecc4d309a20b8a9a4c415269211fa9ebc4a709222fca9eac22100cd4f4e0458f448cfb01a40ce4665899a161c20a84b10cfa1992829c58720a54f461da84e0a277036c89d535b8a3e18549ce84a110964d6c7a452eb81d64baa9e7c6690425498e93183a2a79b18741d1880710bd43d615f90f4a797)) (q (ReplayFast.packedGroup 6 0x1334995943520a63d34301872a9c871ec440f87af102602dc5458add07aa2fa48048bdd0a4a01cc2468fb087ab15bc05e932e840b081460343ab82aa433a102c0b30ebe2f445fd8205016e2a2c19187530b3a166c60492e30b02411c5e090cf016e2a2c191851b15ba04ac2b684c902aa143c64a879f0f421dcc41d861f110e136c389839d07aa18342008bdc840b02dc54583230ea6302482383aa81672b7405b8a8b140230042be85690a4202cc2c888471092212c7f28fc50f4608145fd84c9025643241ce94051782390c1b68fd521da152c28181550a1e40c40bc806900e62f742018c070e0e20ec3aa857b18122fa426190550a864452721ca01180202cca028bc115ba02dc545812b0ad214842c8884b0f462f440f88e4302aa505e64a8c069fab02cc5fd9405178206cc56e80b7151604ac864839d0ad214842c8884b0f461b544a0894506da43b40aa817900d201cc0388bdd16a647d460386270c5a3f54395873906ae191c16b917ca80b2b7405b8a8b025615a429090a10b2108166008a0101662b7405b8a8b0ad214842c8884b0f46204c36a8205178215e49b88be920124ef65ee8073180e05f60be812502ee05e4384940ca6e32b7405b8a8b0ad214842c888491f8a06ac8ec420594021b5405b8a8b180214840598add0ad21644424884b0f4608145e8836d21da15e49a3c1550a062b7405b8a8b200e402c1ce812502f244bc03992fd97d240245ee52d9a0b2402a29fc5790ac108166008a0101662b7405b8a8b0ad214842c8884b0f46204c4248fc506f207c410283aba5222f02102c6d515ba02dc54581ab200247640928be9201215dc5ee92d9180d02de97e82050a7e2e241d58c09268e300405b8c07162a4ce48078bc0a5fb081456e8a010a7e2e2497e81e71802301c18c885110a6200496552fd840a0de458a81ef016f08141d58c0906ca14fc5c480b70fee3c7460340b795ba069410283ab18120d94500853f1712250c49f8f5f19ea07340e7866d09da034c06d8bf3286a2fa405b8c068c271eac7e28fe510921cfc27585928a7f0814500853f17820eac6048363180e0aec9b3453f8a7e081415d8a008a7f4d1c6008613040a0eac6048add14024dc458a8365034a3ccc29f80db17e612bc5f480bd17f62b742b6936a8a7f2b740d28481039e1ef43e088290f1e226c08780bd17d212e42578bdd17e6301c1e192fd0a7e43829b8d3471f6630029a3c3ab040a163484a532d82ca433e1b890eca16315ec9a440b38166128c5ee4613840a184c1d5909586f21d8a309ca01040a0eac6048add0c26079c58a8365034a42545f490b11ebe33d40e7866d01a6036ca2e50b1840a0eac60483650fee4d4a84ac61303ce2c5456e83ab1812081471fc56f017a06941b2888985764daa309c5310aea167a2a2c75f180108160378c0101031d7c5e8406f80de2f441028fc515ba15a4040946288c70adc84a431b810a0672102cadd0ad22124500885517ba1654059c49d27ae3cd45f4408195ba06940d58b151f862f02037cadd17a20eac604806f178202048158b1481032f041d58c090e3a2b740d58a0101a615a42c08941128a05940f2836f01e603b4073923d23ca2fcc9eb80250a9e4b3c6038bfb0a3e4b8ca0284c9108e2124425854527de3f1430f881d08c641dc41d8b892162050c9558041032d01be56e8bd11f862c540d28a0101a615a4603851f0b26505c424884b10a605547e2881d0f2642c4040806f0c1a02cc5ee84a3268e28043098fc3162a0dac069831b0409184e0698add053209b403480bb02190c6e3928add128225141a98359024251bc0868069289a06745c4852d02662fea102cadd0176433a059cadd01a6505c0aa853301164dc40ce406f97a2301c040822915ba15a4500851f0756164c425881d1f862c54069941702aa4b8c0b68943127e4ef4386871317120c9c3f38f3317f601bc5ee888927a501be2b485931096204c0af815d09ea128c1f383e100de135c3b380b3219d02065008add1f862c540d2851f01a6505c2b4859310923f14425881d2162204c27a836b16a608140408bdd09464cb2040c31b1712048c56e85690a3e0eac2c988530f26212c40e80d3282e05549718941128a0f4c29986130e1a1c94444819d0102021c87948898daa2b74a0b815f02ba147c092814728ca1b6c5fd461381a61834128824d0222120424e93d717d20f2407880eb1112102402192de840b2d4c5008add1f862c540d2851f0756034ca0b85690b2621247e2884b103a42c40af815d02aa4b8c389910d0c1a184c30c86d517ba14cca328125033a0204043894512823e245a9836b0e4a43cc1ac81230532083c5c482051c7d51965ee8add0ad2164c424861f1f8a06944a1893f20aa433c5f491a12012136c5fd50b187564b8c56e8315065e0ccc389910d17122d4c36a86df0c322fec5ee852d0af240248058be9204b049482a43ab8756519a343c8510642213a1d5ca0115ba1d4c6008569075612042ca88491f8a1a1c5e0874b83564d3a343c2bb28ca05941ba90ed01a62b743a98c010ad20eac24080bb28e50eae56e8753180215a4a368bc1075651940b2837521da034c50094710d070aeca3943aba8ca28040b2837521da06cc4a0894509464f5c5ee80e901de0eac24e8be887570f242998589082a4f1c341874b0d0e) (ReplayFast.packedGroup 6 0x20456e8c010ad2148479d88490c3e4eec5fd8fad17ba01cc0b9817b06da15dc42587a3268e139c6a28ef321da0ed404780ef289105f656e856928d505ee0b98081016e2a2c56e8c010ad2148479d88490c3e4eec5fd8a0117a207c40bd817d171105ee05b8a8b15ba3cec429880110961e8c4248fc50a4215a40948ca703762f0418b817b02ee040c0aa8f1706f905f605b81f101021bc47184173816e2a2c56e8c011e7621247e2856914022c540d2934e808702dc5458add18023cec4248fc51402010c088c1a523b1010e05b8a8b15ba300479d8849140202f47e281bb0086020405b8a8b15ba30042b485211e76212430f93bb17f604940948f7f1711010e58a8421016e2a2c5008bdd098e01cc0888043007a34fa021cb150222009c05b8a8b15ba30045008bdd00e6108426380bd1ad6343c0f88093007e010c020837926e208a46ad8db31aea2f0409483a1040e0db43e18db10fe20da2088ca0115ba02f421084c7016e2a2c6008f3b10a61e4c5ee8073241204440698941128a03248628d6b03e24dc45e0836d21d9044650080b715162f740398015001a023c69f408195ba02dc5458a0101022c540ac81a5022205f40b98c010ad23cec42388491ebe3f1482f81ca82e7280405b8a8b02fa01cc5ee80690222020458a86d507562fa40b9872687572b740d280b7151602f41d58bfb0256146c43180b3073a1eac993876f17e50eae56e80bd0ade069405b8a8b02b232b47cf839d024a44bc82a87b90f62390c0e5881f17e6034c215840d1e6105f60888add01022c540d280b71516056436a8a0102fa2fec1d58be90ade02f42088cad1f3e0e74092912f20aa1ee440887a10f62390c0e58179103e2fcc069852508563f545ee840d1e5d10465008add07562fa405e856f0222020458a81a5016e2a2c60090831e750eae5008081162a04440be8bfb016e2a2c0ac86d515ba40245ee8525075605e40928f9f1fe630044098ab4875728040408b15022205f45fd86d520122b740d280b7151605643cf87a31ebe212c8ba81cb1e762fcc0698c011e9a12bc7cf83d121d634fa0becadd034a02dc54581590ada04ac28d81790f3e1e843d18f5f1f8a187c42591750166415426d8f3b17e602c45f4839d180210542b984af08a9044656e8081162a069405b8a8b02b21b54500811102fa2fec095851b02f21e7c3d08f5f1f8a072c07d80b282fb280436a8081090202dc1e08c010a5215c42cf81738ebe07aa088cadd034a02dc545815900e6041407f8bdd03961ee47e280b317f60f048048c0117d240947cf40b38ada04ac0de4081940202dc54580b302fa2fec040811100d201b4039807100d604145a98bdd09020eac600857502e50eae05b8a8b0a362b740958943127e12748f7856d1f8a187c0de84db034e06a42eb866e82e71b5405b8a8b128225142978c070ebe167c36f8bd103b2074c3a98b89064630248238bc10e4a3cb41ab864705ae45f420284090bce21fa088c081016628040888bd10a8a03cc9eb4111816e2a2c0be8bfb15ba04440b98bc082230de40408add016e2a2c0be8bfb025602cc5008111180207c424e93d717d203a407784151f52134c6458c63007e4b7a088c7250366120405b8a8b0a362b74095856d0b161b544a089450aea301c36f8323171205dc79687a10ee61d4c30f888725c6136c389839d0c1a0f645ee852f0b3e10040ec850507920f2c1ac83570ac202bc16b8f1b0ca90206059817d17f611ac60080810ebe2f4406980b715162b740958a01180e0c8c0bb87a50f1e0aec08841738756427a040c46b1802020450080b7151601ac039817d17f6146c56e812b0ada250c49f817309e61e847e2861f0f52136c2eb876882e7280405b8a8b00e62f74035806d00d211ac600817d17f6146c56e812b0ada02cc0698943127e13d40ab81730fe620ac41c84db073a175c9938bf308ce103c208866e8fe7280440087b528c21ea60dd8adc89e702dc5458add0256505a235c0b7151605f45fd851b15ba04ac05980d31402250c49f918b2192214c2eb879308d602ec2794769a342069c0df461b8ed21fcc1b444f3821a216c036807300d6069c0d4866e88d72b7405b8a8b140205f45fd918b10923f14095906e82fb02cc06987a901e605f21e0c4a3093a4bf20bec0b71516300429086d515ba28044a1893f17e64f5ca248f3b108e212c429882310261e8c3c990dd024a0f045f490090aee2f74039925f0786423c279810d02ee05e40be841108d609342e785f30c3602e40ab815b231d0f0605b8a8b15ba3cec429879310921fd44238823017a103c1ea93291a3e04341ce83c117ba01a42958402a1bb02dc5458add27ae3cec42587a3102621243fa884710462fcc29086d51fe62fa41ea8d1f073a2f7429584e49fe71b5405b8a8b201215dc9de4fb181de41623d4c6d5195a3e7c092839d01662b7450094710376390c0798bf287570c8c6034205891a4372059c6d515ba02dc5458a01128225140598205195a3e7c1ce8125180e149c7f98bc1036647545e88323075606ec05e8be920123ec45ee8bf300e612341e187a902ed433e7cf812515ba2804a3781ba875702dc5458ff3178206cc8ea8bd11f3e04943d787a3075632527f9c0b715161d7c5e88323208e1d4c6044fd5816e2a2c1e083c917ba14947f94fb18ae2)))) (q (q (q (ReplayFast.packedGroup 6 0x3d2442587a3103a15e41d0849511c115ae2bc839709ce1bc446288bf06324e7a24ac12911fd12262bc839712e6262c4c2852309121254466859710923f144758569194e400449184bf824a430224ac3970a5a23ac7e384e087c70c8c18c88cd1e66248a0b7c599195e24844b784bf129a15ac98789370afe0e5c6628973130a260c4bd83c30992462c2b29155073e1254974884710963c0c38287091246204c30c883b1db60f8c485816f06622332662c599195e24844b784bf129a4c3c49983970c2a3c0c49a839f127124862cc8caf0af60e5c009839b003e1314825491b81b6375247fc32312424d6c48d45998ea6166247ec3970026008c4338cad0f7f1bc40a54599995e24c449b85991316263c8d288990f7e23fc66288fc91ff263c4c5942f11fe23322ccc599129923fe2c2906e9053404447f8361268a22ea2ccc931195e17042dd868f261e24dc2cc89770c2a24dc245930f10523bb244bc165256920a62ce8e2a8b33469444b886d1052225440986710df215fca17908f0786122c30a8f391e0e340444e85990b3a4572847c363115a0b1c9b34cc5998a22da657c75b195d12f61cb80130736007c25e4caf926624dc49e8caf1fe6147489188491f8a42360d5916c995f24d449b893d091214747f981ab0ad2165c4248fc5038202c4657507984ba0aca837c1650a624ad282fc867239632b282ac39700260e6c00f85730972412a79cc4930a4618541e18f38897b15cc25e904b818e1152821c12b127140d624488aca04b089c155501da15e5022808c1ad03562352479c0130046007c00c88f29fff1c7433887409ff7214c40088470fd606ac1b1834104fe0e0a097c31f025d3fce0098023003e00649564fe78e4a3f527efc52d09c13f562c581b323213f1e09281ab0ad23f1a088cfc5022119e60d2913122e119de94585908b4b19dc2d286789f6f3ffc0dd4fb18af2401a7cdd42d10913e462b4909b09ee21a27c7c25f25e13cee25387f08827438c7f38f0a878b0f0c1e284129e73452c8474147828e412a784c71d21c23f9c7844f2f9af2361c1168d709c83348c11a8e409e5715ec829466f891e19c43374f239a8a40421b4c12906d13c5e2048405075a3e4240ac3c3091619c490d90f08f4f03cc86a43e780e6185425290291106221440a87a707cd1fbe38e87ee9c871be418c938c8b5705cc23385d70b55380e38e8d0e9b6704a48544c07980e40ea6d8c0bd20763ce40dd4d618b2613b47e941d1892607426a2cfe5104619c4249915683a30d940e844efa4f613bc44947bd86c64d9a0e8c6710f7a036c0e84d0fa0861d02631c36307051496292901c9813487c8e44be986462fa20e6c1a521523edc0e64c079e724762600c57b1e552fee7ef82b097e700bc9fe43b9809a0ee25f4c1a50a364fd2332c5770cc92f76296858b02ca477c96792b5229d18de2dc8636978315bc8b045a180a60f7403d91f10b412e260248f9a96a717848934b1582ea00ac03e4aed88860332574c1950c0d04de2e9813695bb14b48034ab59c260a0470a4a8b80723e3a2d3c1150b4d292e2bb87729467178c8c24a0180b6061404649a18bea015c935486190be2184a00877b00f926460668d66928325045744943928602fc06189909287268405d8a4a928302fc4fe493f927e02ec05f8aec927f28cc06189ba90ff0334431c8631c2921de43b8d6104fa357a43bc28904fe380a431cd6704fe384a42dc4d70072045436282f110ed1e3606d81a501760aec087878b0f1a42347e29364907301cc19184a50c2a0e143fd88130f460f9e1f39034906f453c432482ba6c60092408c31723591fce1b28cf48fe315a40d580bb24dd1ef63e0889b0f7a20a406d87a98ce211a23d2c12527711dce02792208ed307c40f7816521d91d6686285128d070d947348ffa8cdf50cc8c545458922501a279c1a51ffa0e0c27b87f70ff23f947e2907d0e7d11ae2b480bb0d05119e09584da88230d9480b43c18b1a1d8a1dac56920010eae029815b02f1072e0ac81a506ca3c8a077c1b30ac102de1a790ee810302dc5458add01de22148028fdd180221f430f8fc50102280460385270ebe2f440b98bfb219e1bc40be8b8882e715b49dd40ef980e05cc5c480ef18021d7c5e88081016e072c54543a18646443464a40ef81de020456e80b7151628042b485211fba212430f93bb17f61bc41e0417381de020456e80b7151628041be8bd107421e8c4258fdd180205cc6038759063a4b8c38843a1816e2a2c56e81290102443c603437d82520c5c1be81bb0f5e3f143d187f902ee04241c3437d820e04141b4c38720f205da077c08115ba02dc5458a01008603bc5e88c0706d22e240e5817d90fa22144438fc50f4e20040be436980862b7405b8a8b28e20da443e8fc503760494095938517f50da60778bd1016e2a2c60380430102072e9e2875325c505f60948317037651840bb417b8a8220da0b9c0b71516149c60340ef8ebe010e56e80b7151628046008f3b10923f140218b89025203a605d81ba808705ec0b98081016e2a2c56e8c010ad2148479d88490c3e4eec5fd804317d215dc42587a31f8a28044a0894502fa2f041b680ef0de24d1c77990ed289203a47d840ef980202dc5458add1e7621247e280810ad2148430f93bb17f605f45e086f1140202dc545804317d2) (ReplayFast.packedGroup 6 0xd8c309934e891312c44fe8a87091214e45f744b193fa3f74429880117fa0c8c1c3856910923f140d581c1097e2ffc4238f5f012a2c4424491d9058e2fbc5f280810962496a2ccc68d28a515fe4288bfc82df1d440b780808a731a340b2837701e6514c0f1850d218512fe38e8ffa82df0ec41918bfc817315b405c81310379052e15a868680df01bc0a5875d1261052e037875b029624dc0b7893d12aa0d9425f8539034a4fcc44f44bf929a24dc0a5816f127a25541b2851f1eaa22a20b7c75100df020403787551262052c49b88a90926004c011801f00321e34956406f810224dc03785c10b761a3c826895480df05bc2cc89450b8216ec347882702de01bc0a5894d126e12fc33889890b3a24dc4a6814b00de05bc41385c10b761a3c25f8671038e15fc9878977091618540a581c7126e007c00c80f5123622ea25fc1c7105226242ce84bf0afe25da414c1d1038e1d8c2ce84bf0afe22b2413c06f126115fe3df81ea897f0f4c2458615261e3c1a0b7c14b00de16340e381ee82a702ec087406f8ebe24f42e085bb0eaa1a3c1bc814b129a24dc28f8153118205bc2cb88471ebe208c4aa816f00de44ec45444bd8c2e0ae435441538a3e1d540b6815902a612fc25e9227108e208c7f28955126620544a244bda61e15fc86388eb11de238433886f907860f5468084f882a7236c28f922710923f149db89388297052c496815311e606cc462415382a624f21eac827112a20520a9c8f31196054c7e1889682a7225c1ea894d126e054c45088d70b1a20a425e875d098922862489034897b147c2bf8597108e24cc1e18725002600640478d3f071a008c0a6836d0366007c2dd85b306b2031c45084bd04261d747a944bd83660e5c2dd80190536089c14c918921da055412b88af097a20ea457ccf907ba33ea450d13f113b1ccc189482986da06cc2e280230e4a22822b5d0070612138224ac2ff0602139a1eac8d706da47dc0d98153126e17143aa87251fce0d5c7f0920f05420a641c7875d0e6e026417d930f0929054e47f86d5072e004c011801f0032054c295890682a724dc1ea84810922120c0b78153115d0f5646d889707aa004c011814d115216341cd84cf1f5224d4009801f019202f43ae84c32086356a1eac8ff112e163449b80130736133c011801f113a12442b588c9231621247d487f5118e03240a688bd07aa02f426b88288ad71b541cb852b2012139445e856b118d23fe44b88d711fd241e80484e5024a4ab44548db1126923fe4608939129a147c46d88e78256432a465c8f3112e232c46bc5791fcd232e4658503036625342c689370736133c7d488d712ca259c1b8937b0a6622ac694896291af0e6c2678fa9119624d42818937090606cc0098023003e0064956837103c6034c23588a89197232c4a688db1272214442587a30b164ad40aa816511ae2302466c49108d5232e1cd84cf1f5224d43a887291faa15e41ba81b3129a147c49b84832246212c42687a310da232c876918902aa059433688cd11ce235c46f933711d5239e4b393371305233646193371199235e0958c951261232e49b894d0a3e448c423882309061d441cd84cf1f5216340698d1f23d619b48068511205a24cc26187bf03e123162c2839b099e15d467241cf834a073a45fc24d048e348245bc8530f260432451c7692521228616f83568cfb049433e4897829624b2442c4d71bf920a66ad875d0985164615f8d888ad704946d8414b929a052c7f945458ad2418a192c3251f21052e0a58755126e15ac2a285690a3e123c2c888471fca1c143f888ba8f7f14cc1cb83990802100c04593108e0b1c7488545458a8a02022b5c93d0ebe052a2a2c75d029512fe29583a18af20e5c00980230742138225ec6f912a912560098019011a210448589110ce238721c2c2c7070905be248848f116d052e4a6816f126224dc0a584950026008c00f8019255a24f425f8757097912fe3ab875b131250bc46544bd99e212fc2a291a511263f140d590470642242445091d9097a241a2a2ccf1097e1d6c4c444bf897e15a486688bb12220b0434344bf913e1514477414b929a05bc4988937097e052c454893d01023fcc1f1852f058e1ef42c288c10ea6225c41443e38646428c8489032829712fc4a68931126e052c47388e9113e23ac1638397195a1bc43a988d711de0c641b18f22829724e40b78931097e253449b80130a560e5c2bc84e10046401c378814b003e0f8c2cc898f131220a445d856b20aa079c05e80c91acd0f8e1b1904726724d9c1f182c7114516663a9893c8ad7262482a8bec897f24dc24ac0130046007c00c92ad1152122624887f087431efc803416f926e0e5c657859902de15e424483a1130e25d4247851d092a234c9ce88491f8a23b42b48ca7200212fc49244958a3a0e5c29688ed09c215a409290a127390e8649b8931195e16640b784890af20e5c1d0852d1e66401c36a84950ad61c1430a89328e0b1c3c18c89188ad7004c011801f003222148028851255912562cc893c874324dc4988caf0b3205bc2448579261e0e5c1d08971119623a42b584e70de212546fd456b91960c8c09283b5a36a4fb21d0c9370912147c2478597126e122424788491f8a0e84092856b076a22f22b5c57906464d6c1da88e08743212c2bc839709ce1b54378856b0646)) (q (ReplayFast.packedGroup 6 0x86266853e802300440108150838b04cc83b8f3d0389386e02091be9c1704cc2b68f3f20ed1eb68a787ac9c0b14b46d8442d892e0e7c2164d6d9eee4a32457ce05115e382c1448d6c9c0b381470d8d62930700f44639424850b260c1424e1181e601ba6d8c57918133f246044d7f8af2139a604cc09200d20862b48db0850b2084142828f1c890a166b882851afd37ee00781211f2d37de390906d281537ce15f80809bab006c00780c69b6346bc0e04d83801a48a265dc28d197535de2d785b120da09ea6bac5ed230935be020820e9abf02ec92a4d5d863a04a42938fb69ab72acc1374d57821203f46a84701860e48da319c5e30c651a26344870122bd355625386aa9a7706cc1ac4b6d96da2dda69bc16727b51e0e39290f28ecf1d9c122824b1c9d1d9e74f82411cad118e05d846281cb03943b387829a6715a49a7935308d6068c69944d990962074424861f0a3a13641ee870c9a67034c80c48b7916e462a410c9831ca239ec1418d908f6702f43d98821220247624f0c2bb056a2782697d445162d34ae2b490a11e2134a66018f1117f934860a789750619347e334845a8ddb15e4376431b86620c6a28bcf3d0a2d34762e980350745340e70b8d1d020635aa680cb491eae2d52304c0790c124a3265ec5ad197933fe2bd845899fb15d493c4cfb8af6115267cc05503ea0f7c01587ca99ef15a4a0c81ba99e314a49084ce58016445a662c00d21d1062680e81891d9932be18e812d0dbe37da2f0c5e10bbe401a64cc569233932562b4885498e3051409f91509887395464c8ed6988305548d64b6b8bd23d1a5b3c7eb0fed211615e80808edb0dc48a845a18e3a0d8c1c08fdb22ca1ffa213c4270d2e1a8c67f44279a061a7467e40938322024a0fcc1f918850ca602b876c83f30ca413f8cb70a0a141c21381f9108a1f8a0fccb67084e07e4194827f196e141428387e31ece323c6778ce30bd2329c66d80310d36084c3058041053231bc64481030b412d9e21381f9065209fc65b85590aae1334282850709f62d9c3f18f67191e338c2f48ca719b6084c305800d008210c46379271052e0f741ab8b6b09ae31025b3c7e3084e0ca413f8cb70a0a141c653860b04a61ccc2138ce3195e3342422d20b194d109e21387e3851a33a2213c1f904fe32dc0ff80b10aaa134426785490c96329c94d87e30c4a188c35c8f6708aa31bc66d8cdf07b6109c5b347e384fe32dc71d8421194e17fc94d81f9065213343998cb518de323c6778cf3020600a49be80550f9a1f44403877b1f021f8a0fcc28d19d207e411a82291886490c63741f9996a07e442285ff1956090c671484583f208a4113805d1956090463741f98452325494b827f196e325465381f9051a31c20fccce504fe32dc64a8ca7191e092c1278031016233a46798cd119c60bec14c8cc5199e322466d81f9022a025c029839109ae1d94402884499cb0c1c637824b19a133162aa84cd0a9245147b583f108b1329e0ff84d1099e192c2f485c8992b17fc64a824f19c5325663785ad04524a62545c23721710ca61948c428fc701ec5458cda86530ca418382fb04fe32dc0ff8651198a0b94150829b199e33cc6478ce319121f8c65a4329865233423f1c115046e42e43f1941c865309fc65b829f051a0ca43998ce8865309fc65b81ff0ca2310c1468c95194e0ca2662c4d1099e17e42f185c8994f33a46538caf8e1233ca653c1ff14d2338a194c329057a0dec04086af19ed0ca611982e509a2133c5aa832904161f942e48f770be21e6a64ac29b1969310e1448caa98830c046794aad8be6173c12687091f052aae26684d3274d2a2e1e98f6a94d317e4534493987ba24e2534c4d1099e17748bc4a6380a603f403d4a27807a133c269809f26d9289626684d326dd2766647817518dd19d627d92f68bef17dc93f93990ce9263e02b846124fe262e3e8878701bd26261ed842713b218bc511498784c23d9a143ceab1b120a1c73b498393060a24146827f1c91260e4c18d7704fa360a4c1c281051635ba4bdc32115fd25de25184a71885132e265849f09362892265ca23094e310223ac5870a0a11d42b0434d9be6132c6ef82f51bfd0d2e1a6834a92eb04740a649739b2a362a43bc8771c21054e15f8152874b0f741d2496f8212289a4a2c3751e5124e60179410926f00a494a48e78a2a239a42dc5d710b524d603f93d488cf146c23344258ba6109201dc5db007505ce28d81729267175c545492580823e3a32ac0af0ca9248e2bc92d49243152c96d45eb8aea17aa48dc3912341245e249913a89bb146426e4911801644d2132c26525650ece2bb83b29217161c9a44909893e488a483c49f21e923fe5558aac91e715ec9ef43a794c629a201dc03b074d232e134819104d5232624e935e918f00f48b148c5807a3e9a45dc04b060a083a457c28b051a357a456c57727a108ee11d88ad1e4e09341258d2e915b08ec6958e65049e39b211dc23b115a08d411b8d3a915b08ec699823d1d3d08ee119823b047234da241c48314712286108820f0b5e003413d48979aae35741758d54905314cc0438198904f36346ba828b1b6915fe48b87648aa316c485944bf8ad21542258d02d0a224032244c569035627f42448b1106c21edc2bf8383108e21247af8fc526d24632244c9fd035615a42448bff0e3a) (ReplayFast.packedGroup 6 0x1d4c0e781331122300c78888491f8a03a2448c1cf147e3c4442988010ea2290c75a83b0839f073c5c546ff96ce0e0a0e7c753039d0cae37586fe839f306c1728bff06f215b40f78c030a2a164c423884910a63d7c7e288010656224469793951fda4d4c15a81cf13a122461b98e2486570c5419889e1070d073e5ff816d0ada06948549171039e070409381311296251c195815f1121306e5ff853902ca306c5ff8c030a7201bc1bb81650e52048c0d990ed288645440698143128a140418d89e10a0214542b6859310a61e4c4008bff070e0c540ce8069140602ec085500f926a21927fac5010635306e501856d180614542c9884910a63f14400874b183612446994fc7858e020218dc14306353ede249878c97ff1d4c5ff484f96762c142c98317109d2ffe5ff8a8d1806466c58b4f9b8daa239a288c1b306ea4dec2888945179938c60958a7897ff0de41bb8e311a3214449bd81b317fd38c67188bff89aa2f0c5468bff214538c61bc871f03660ddc1ac82a1179938361bb859901e614440f04d299bb6389c26b8e309a331c7c3a74bff9f8a21246944bef9c1a386411e8d18977b10dc223856096231a340378ff495b3091472648c991922a1e3ad889a91932ff45438ad917f22144191885310020e1c15d89fc913702043e0cbfd0f8223245de8ad911363ecc588489b93fa0b1c3a98bff0a6a07445f781a528560e0c80f866d0ff2034c44d4bbd91922b644fe8bbd058e1ef43a98bfe91373f14a1a889a9f1f4cd413748c995b21f040218fb71f1e27f416380bd09122fe446480d3265a2c427c7cf8f1f6d1ede3db93a09f1f06945fc8f9b10a12f361ba88a28f831f04040489ba3b22f923e0ca8717fa2b647c785750646149c5e687250f8206cc3a98bff06e227f416383b101761fe43fd87d9103a460c36a8f2d0cb20d6413882928f832b647c78b110ea646e45ff8535111e4b1c8ee887b0f824afc44d869b28a921ce43983b0979b2b647c7875317993e3e0408a8717fa2b641918bf9271e3f7236ec1ab0db935f648492b9085d317e04480830f051e7e3cf87a11fca3f1483e910a89df1c742c084ee979b2ef4a178bfe89132ef42448bf895b3010c5e641118c2e421c27b92be80872b640218c5f1f862c447e3900f17ca27f481d81111091317e5de8f8718be1d845fc4c5f81022ef40218d7d1f8e2f944fe8c5f0ebe3e3a62fc7550ebe02f40d5856f18be420c6b04f8f9f1e2fe26becbbd162235f4815900f8ebe2fe2021c75f00862b62806c0bd1191010e543875d17f23f1c5f280cd13fa12740218be513fa12747ee884d10da214c3c988490fea15bc15f8909085e054c902866d081a034c7ffd2dd098533de0618cf690d304944344ffb8ab615741ab4fc78ebe3f1a7f9c38b1d453f1e2108fb797f205bc56c4f979cd2211c9f484ed09d641725b3cb67067d3e468f2914f03c135862b491b0911302ec44444bf835615a41b087b7070635840e0810701f212fa6b0c7ab1f8a3d7c4248d609f1f07940b2871d0ad22ff4784885101020d7c42381e11fca03cc8858bee82df05bc7c3c9fd0ad22ff47c2c85110923f143a54bd98df24f2a5a7cfdd10923f140d59468891312245e6416f82de2b62415c2c726b246c20b7c16f177911ae0b28faf105505be0b78bd9169e11aa7c1c33104123e023b4c2bf28e511ae2c68bcd1622403c1b8876913fa03cc069846b09222fba7c0c08504cd3d5e2a0934e9eab0c641c34f49a74202025eccbd902dd186e30d90e09afb1d545ff4bd99f862d3c5884b8589764c625a7c1a50ad22ff442888491f8a4d3c4fe453da10e13dc9e544638946118a232c849244d0d0e28790ec82df2f941a18ad9150e3f744298801179a2ef4232816f17fd11965e68fdd109620742c6873b0ec615ec3338f2d17fa1b5437c93c486872ef45f284650eaa14f45ff8a8715b227f41b6875d0ad23f74429879301022ff425386f90686026439281b306ae0b5c16a835928862f942bd8fe704ee02ec15f811300d201cca26917d17b114f63aa8bff0b1a1d745438ad903da15a40408b1117fa405c37c835f25fe0d0e1a1909b169d11965de857b0e4a1d743aa8bff0a7a06cc1b6835727863ea4829840d13fa2a1c56c8fdd108e208c0408b8517fa4f5c5f791a30ce213d4232453d950e2b647ee88491f8a35f4588453b8a7a14ea7a3c08b04dd3cde99e913d1e6d14ee29d91249e7f0d9c7ff4f3d8b021c742b784ef8e0a103c2774f298a62079c0b281989e4f15cc8294f2383fe08047c340ef8b160b7c16d93c30da203ba750c1fb03fe0f1a748c20103f63b3223ec3710d0211f26f2cde51d420bc47484f078a42200a1d3c3a71e1d3c0e7318eaf051236ba76dceaf04fa3a3a724ce491cb53a7e63682aa8c6f16c431b4e7b92fa0cb48c34e6d80aa17d48f94e6589fe14043054e579aa6342c0ba8d869c9f17fc9ba4e499d0e09f47534e459c0e384e709827d1c2911de1cc839b08ee01ba70ec261254136ce74c8d9d051a3b5a6c7c2d51f0936069808b128d931c9416b86eb0d921b4a6becdb3170908767b8821c9af31a04037867a9a233abc6d7827f1d1d34266848237046a3442684cd09049e35f265ccd0b1af208f46c74c7f9d32379c1748e928a7f330465c827f18fd0a1e143853f1b0209fc6d54d819d1614fe14682811b01))) (q (q (ReplayFast.packedGroup 6 0x4fe21bac75300d50da60a488ac862f12e418b43558b3a369a18bcfad0f4a42d204ac06b0a521d6c842837903d63d849a1848106d20d841ba8095062e291a04ac683058e26a451d809506aa3cfa1baca430f1a316a1b4c9d1167e2cf459b9087058e40d218bd34518b9073605e849f0ade40cc3fc87ff1f8a1ecc88f81ba80d7300c0e6806b062e3e1c60e4317839a2f0c18b8f330af206ac274852d06d2280c603837509c20e743a886650356301c2b48b8b17d6302c5fa8fad06c61c742d084f10c262f7c17491ab217e040c37f46658f4e2faa1bac375024a13c460544e9839a15a41b48bc3162e3f2c3a88c0a839b1ea4466908f062e11b4296836918062c5c4a48a03129a06942748c0717ea07345f586810cca453409288ad1f1111b60358bfc862f2a3418b87290f52300c208846d16410c5e39487a90f6a0c5c2b4852108223f7442786c3160a21240948fc5100606ec08189d0862f1ed43d4872917620c5c59d47b58f521ed43948411162d1ed63d4872900d623241b48b3b034a05641b291710f723f142bc86f11e5a199c8b68c528f530dd460547298e522a32371c5790dc51ca61ba872918062f0c2368c0a8e53300c03588c911ae1c940d9857906f222441b8850302d605a4a218c410dc71bc43c185c58292402a288c5b30b8a41b21bac75106d34254040836906ea42146978c030ad21edc58b437586d201ac44d85111e6615e42968539180615a45c58bc31406129c16391b127ee214c3da9001024a0ba4903900b282a3a521b4c08100d6226c1ba87a90a2215e429683690dda402c27083970dd21a241b987291292172413b86e286d3300c09f8145024a25243ed868d129a242c1b48bea8fb715a458b8bf52152123ca0c437586ea1ca40d994430a220594876858900d6226c29684cd17fe1a2403785170af21bb42b0900b12421ba487d47a98a2201ac799889a8a232a3460187a90a22511480b45118a222c5a3d4c5110f52300c5468b170822302a3d4ca8d0f52300c28891b310222e2a3d4ca8d180614447ee88491f8a0dcc9bc806b11361ca482b832b0d122c5c4a681a51e3645b45f545118a221ea460187db0ad22aec4d48ab710562a6a3edc5110f52300c7ee885310022f0c6058a03183602023d4c3790a2207c41b891f701a603cc6018a8d01023f744238fe51046302c5018bf527ae1ea2288ca8d01020de40f88c030a2238347ee88491f8a15a4035889b14062f0c25382c7200204949038e168e831674776473fa2d63e24793458397da12e45f04369893633da18bc3650b060c5c094853706d11bf66bc8bfa8df7051445646e386a62bdc1ac44659622457a0e6d0a9039a3f142768464868712bc20a837101e60d0c23c451b83660dc428d46e1817a40e481d451ba886454228bc13f028a453a278c3630ad21c74309900089d7153c0d1904086d33f6c1c084f709d641ea0e7c04f0809068623c806e82e707f40ff82aa80d7073c28b81cf09e20da4370857500d614c40f3875b0b3e426c0b98a03039e13c42b68b93176606ac1b182c71c064dac33880bd175e12bc5d4406b9406073c278851b03422a6c4b0806b0eb6308228dc1730a3629e2370c173039e2c140d08b2086d313c41b481730dc2280c15d837901d23f143fc8f0f070d1b0e582831714c119f633e810a8d5b0b1c33cc75b010105ce0e781730a2f0d940d28a03039715b4444417383962c5c0b984f103ce14c450181cf0ada16ac5e181ab0e3a15d43ad85171a1e167c040936b0ce202f45fa84af17d5145e27881e702ca14c416382c101022d549ab83311e862fac0cd8bdf017a049428b45ab86c62f0a0e5c4f106d205ce1728173151a073c1b281a5140615b40958fcd02b2477433c87b90f763f1430f87a30172119c29285d70746202443a86e30d861bec0e5451b8a36073c2b68bc31296251c2d5417382e61f6a2d5c1ab0e3a0d8c85186ad0f561ebc3f58fe5106a0d0419f873f0e82190436286fd0b551f6e50181cf0ada2f0c0d58363111105ce5018b170e4a13c42ba81b306e20d64546827102560aec05d80e90f5e1ec441a87db02e64cec14946e1826638c21b4cfb3162d01ae18b851b026615b4163903306d221e43fc807300d6055c7e2861f037605cc23386e11235426e5e181a18e3a0d8c099856d20021eac3f581a11f8a1fe47f2873f070213ac175922aa12306ec05d8a0298830de45c58f0f151a3104448508f86ca2c5a75aceb50619421e1b18365164142160d281ab164113c60e7856d18061454788884710923f1484288cd162e280c0d2836509e2070407c9394a10b300c78888491f8a15b45e1874b14052336601837914060dc445180d301e623345fa41cf839e302a841c0bb1b1141f61b18bbea0db35e41cd919f00dd418e0618a2ea0bb15640f145178a2e06ea82ac8cd1509413621b80cca097180c7a55043834a0d9444446ff83561c741b186fe8f17124c3c540e58a82150c0d481a722860392485c7250af645347c4802501d6242a3c5c1530ce24fbc3c550358ce2380a816c36313e540664f8866f13d513ce1b284f2a023079c9a14fed82f204140594eb5a10a0c2a631c4af217915ce20a84af0ae616140a1915322c648b42828f4c98370b1c6314bff81e64cb25b3c67117e120ae1b1882a93c307f40fd8266912306cc1b8937a839f) (ReplayFast.packedGroup 6 0x7445c183751c7e2e021bacf331232245439284cd0df61cfa0bec8ff02223ccc274817d00d619e42948571063207343d3417d82223ccc274806b0cf20b1c18c8f550d061fe47e28317270504660be8119138105f633c806b02223ccc08c86ad0ae214a40be81cd161905f608c89c102223ccc08c8b010cf201ac0888f3302321ab41638f550d061fe47e28317161505067e2831682333ecc088c06b02fa0c8c1ba89210dfe0ebc58383af0ae214a408c9385024a05f433c837512421bc4803839d0282052447e83b5201201ac1918929177227cc24f912f229e1fe443e87a1070a4874088835f02aa2d1c1f3cc49106d0ed61d7806b02fa19e41ba89210df20c8c5db83e713e50ebe08c86f108da40241da85711e5a01ac0be867906ea0c8c37f875b099a16141d78b0c88db0ed40be806b06460dd437f86f90cf20ec43fd881d20522c2a1bac75308da2fb41ba867902fa281403583230dba2f12236c1190ea61bc4804867900d605f41918a0507771a0c5f0437580d619e40be832302324e140a485710a521bc4803875b099a1614796875306ea2fb41dd83af875e21cc0d18f7286eb0ed408c875300d619e40be8323270a0494378900906ea4fb20bec46d02fa19e42d0c2bd0f7a29f2236c3b502fa19e408c9385024a0af42798a58876b1d6c08c85710a521bc48039385029213342c281b31e5a0ed47b983af07750f2e7da91a4876b06cc2d041198f1a0464236867900d60f2c37c83b513c50f2e2b8875300d60c8c29483ca88db01ac99f878d0ae204643ad8a77132e11b4538479f8df2103c33884850f3e487427a8f41224a4e2c41247a78ea62fb23c6c1190f1a27e4035831906f20cdc06680c31b391e3603586790f1a04643d386f907691e9e2b8875300d60c642948bed039a28123c6c679023201ac2b8852906322a0c0e6899889d31d4c5c643cb975607344f843b5858e1e321bac5270f4613a48458615166105f63a98a8e823323f42948571099a16140be84b920263eb480483a9216a331467293b50dd21ccc22991ff004a105c08c83ca82fb01ac99f83b50ea605f43d38375137e1bfc4f843758f4e0de429483b50ea605f43ad857100d607ac7b093430902221c4c88fd9138e0dd44e5499182fa23fe3a98a04910f273c3618a448f4f0ed43a9817d0f4e295c33d8a7a8f4f1d4c3d348798df240a49c488868f4f264c36189aa876b05f403583b506320c8c4cb43b58ea601ac2b8875b02fa1e9c26683b513de27a44f88615124213a44f283d503661c9482989ea876b05f44fb806b0eb605f43d38679025218541da47a7934e267c3d3875313551e9e37c902910f620747f283d5234a268c1a1899a82fb23f42948571099a16141bc817d0e4e12e48098fad20120ea40f590b5198a4ed4374873308a647fc20b90c5079717241e591c308011a0e252868282fb14a41bc817d03d61d4c9a188790eb61e9c52b8a7714e6074453d47a786f207ac7b0848100d64cfc3ad87a70d862a3a1bec61517c105f63ad806b267e23fc3a9899106fa251c5bd806b0df205f495f8ab101010df63a98b8d11fe1d4c035875b13220de419b933f06fa4af24c8c06b267e46dc4c890330ff620748148a80932329dc55c9339153123fe2b884cd03661c9482988ff10f301ac293875305761e3427b88791f8123fe3928379066e01ac99f875b0a5215c42c288ff017644a41aa8d6492c328d44a38a0a8caf1cb432b447d81e611f24a5c3511bed25262bd8d1e874b17441d245a785d2169a343c68700d51ef63de806a8edf121c3b74947a08e01aa288c3990a2110a62148d1c924350bc03544678ada119a212c02f0849242e437806a919b3fa403548ad80862b9237dc52d0df52186428806a909f2784a26483983ca2f721e2c54928610e561ca83c490574de48794037806e2182408c4871fad200e28590228b4f08e42d347ff858e20e23edc58721611ede8cc806a8f6b0de419b933f1c451ece05d89908f530c8c52c47a794be1a0c52e47a5814a4d323c6c06b06460e1c3fc87fb1f8a20740749381278919ee1b2806b0df24b0c9c68381024a1fec9b08f9e8cbf1cac33d865e8e534d443fc46ff80d6149c0d290a506ca1b54a238f248db311842fb46c386ca01ac18c8e431e3a4e1c09287fb09da3e7c40e93b08d5b0c64580468380d615c4294906a8ccb278c99989c087cb185429183e48c270c644f145e18bc24c322d5c06b26664c7c3fc86d51f8a4e5c7cf44e9903a46d49c0870e88db14a40e643758db20f52097cfc920bd02561918617274604ba035c46d06ea01ac3ad809509d2280c5f58c0b178602042b780bd0b5606ac163936a812b01ac294875b09d2280c1ba809518162f0c04085ab0e3a0b1c68786830ce22c5c8088bf4812b280c274837500d61d6c6058bc3010216ac38e8095058e343c3368671286e2fd2274c06b0eb6280c1ba8c0b09d22fac2b780bd0c260dc40358fb303661c942b8852906f202040e68f0f20ae4dcc991461380d62c5c84781a50d5a4daa2d0c725099a16143789057089632b2274c06b0a521d6c1ba87251406133427486fb1f66302c4a4894d01022c5c39f81d117e913c6862851a89d301ac294875b06ea1c945018571099a16145468c0b01020b1c27481b320a644a45fa80bb0f16124c0698355252113a658b91b3211e)) (q (ReplayFast.packedGroup 6 0x1e41dd84a92589046606080950cf21a4402887c10ada410a088c56d0ade2f92060c753140a1d4c04a86790d2201443e0856d01820694947888881831d4c502875300d604441918321062a19e406080950d2201443e0856d0e4a06944aa8b57151e222405d934f1f6e0d7c3d58bf71ebe0464066817717d90466091853122d620ac0a1831b010a451c0aa90931e99044633c80950d2201443e0856d034a0dd2060c11109d102763a88080812b027433c8119012a03042b889c28183027433c8119012a0b1c3de8b06813b01ac0a08315013a19e434880510f8215b408c80950182048c0ab897b13822c2c23680bb06be056c58680cd02ef127c1aa8d6682b7022c47b89c10e4a056c2498b0f264e45ac1d6882a82b712e42ba85851b4e337c76c80c7245a01241d741578cf201ac0288119012a1a443e0809d057a0c54392856d0aea0f4c30a8583138223dc587846d017612941af8157161a0e7c95d4157824610548b584af0ae620ac6d38047009222742294141823202540a08b0b0232025433c8691013a01ac06080510f82146437c83b10ff6207438986170c1a2bfc1988745257a27042498b0e828319e41f281188183046404a817c813b046404a837903d619e434880510f8201ac2ba80c1013a05044c989c7139204ac19192790f3e272a0a0c0c1023202541bc81eb0f65030608c809506f207ac3938b0b013b046404a867900d61ea41f240958182014404a875b113615b403581e70a6205940a0809d062a066c1e589f2813b044404a816503ce15d40608679028202740358157234a0d8c1bf41578a62167c24089e5141249e43938f43141a2754505409d828219e40608051012a1d6c44d856d00d613242ba81e70a62167c24081650df2160430a8157062a066c8a0812500d2137441986d70db627cc0d5871d234a0d8c44988950fda1e748ae83450682190c04e839482af01ac06081410cf21be4814887b1fca46944f941418cf2030402880950eb6226c2ba81e70a62167c240811100d60b1c3de814102ae0c541909141168e022c5db415780d6044404a857503ce14c42cf848100a21d6c44d80c1058e1ef40a0816502ae056c9198f43176d056e0358111012a15d40f385310b3e1204028875b1136030416387bd0282146437c90711e9e1c4c1af888328061e3c06980f31e32304c3938c1482af0b1c3de80c102222dea0a0c2c70a32079c0b2853103a2050418a819b22820494034883317764d0c5dc4141858e074430a81e70df240a47a7888306be1e3ca0191e501a603cc076909900de2e445ac895f08d503067d9809580a22324035814102ae1b6c191812b0cf20f8c28c8095057a0ec484b87f90ff6056c7e2861f0f4603a40dd846702ee03040619262828319e42d0867907c615d47f381b306e21c94a2185750b0a01ac1bc83b906b20d5c13a82d705aa050413b83211a022a044cc852f0ed602ec0e680cd0caa31f42b041418e4a0d5c16a82d706b209c415e944300d6014446485190df215d40a083b10daa1fe43fd87d9103a1c4c30b8f2d0cb2191c14989430176267c1b089948b07122c0e84571857a1ef21f1c06b07c60c8c3ad83e50101074630a81d088db01ac44493530a864c0c3fb43e590f201aa1f1c9990eb60aec04084a525890ee60888a6c833f436c1dc8f2882331d4c08c417d82222c0208cca0500a20464543856d02fa2f140d5888905761d2c1af8fc50ff20e1c18a895124a6500c708819e823328140be875b178a3f1c02888c902322a3c1f1806a82332ae44c6811882af15b40ab806a82fb1d4c0be8fb3163105f63a9875b02fa0aec15e8a4482fb05f45028a8f129e04621e5c12507950eee28c861521ca0f921dacbe900d50ebe298808b0972451c201438589164c721bac72920650d8629781cda2fa12e48c08f1682af04ac1918fcf09ee416a0a0d0810e2104660358323025615b428c9097070e13dc0ab815b0ff21fec82d8fc50c3e1e8c7f886db0376119c0bb83dd12350446028811112162a1a088c11111fe0444035831900a21be487c89fc822301ac18c805102320444035814102fb01445434141a4aa02f43d3411180d60c64028811102331be487c8a86822301ac02881111abe14c444d93570eae079c59c411180d601446af88c880a30444799805113c605f4028811902223ccc33c82c70f7a2dea028c1410d8601440358141267204644f9405180d6050437c831902320444294857126720d840288375206607343fb87f91fca3f1418b8b1d12ba256c0b281e71f2249e41af91e718290dd63ad85290ae213342c28b1f03ce3d8439392790902305c1ba8c1886c301ac0a093390632046408885290ae219e481981cd0d061fdc4ac8b1b12ae30440b281e70df64d0c7c88c1306be35120a0c75300d60e1418c811906c2050450985ab263e15bc36a900912c105061b0806b0cf20c642948571206607343fc814117d90d860358679070a0c6408c83af1456284c1b09333270e1fec27b9218875f01ac33c831907750e1647f806b063214a42b886792066073434187f91f8a0e141d7831716190ebe33c85290ae201ac18c81cd0d062c2c1c2c11103ce1d4c2c18f6086eb02f4372872f0f4a359a0e8c6710d5221ac4118fe51029046603581111e6604640be81d10c2619ea0e8c17d023219e436181111e66) (ReplayFast.packedGroup 6 0x40ac5024177806221840a581a5023221247e2856902bb4d3c4f9414b80d604640188569016a052c8668b06829702d458c41198232030404a8051016a052c198835f06f207bc712414b806221844248fc502be06948b6806b029604641af80c126f20d940ae890502fa2d320aec15d00d5057e01880b502be01aa08cc1190062218442988011e91046608c803110c20694429880110923f142b480b500a20de40f7935322da0e0c0e089f9051a199c7164119806221844298801016a4d4c4e040c180622184429880100d602d4060811902ee2dec25f866483970eec04041778062218442988011096207403580b5012a01441bc8319119a242c9998f550f6e2c8c2448929024a1d4429684e30dda020436a86e90e661c3c588869b0d423be2060c03110c221247e2884700d615a408c81a5038203041b292c1119a391c07c89e2818300c443088491f8a15a408c81a5018205dc9a789e282ef00c443087b7024a212c40e806b0a3e0254028837906322334485835f113614b427186ed0daa1ba4886871121a21bdc069817308ca1d8a060c03102321edc09288610182212c40e806b0a3e02543a8895512a22e3418c88cd12160d7c29a852d09c61bb436a86e9221a35e486880d30566088c37e411980622184429880100d602d435692cb13810306060803100d602d408c836502bf052c57f40c180620304422806b0ea205760a58b5682332184429880100d623341c083211681042e14e82868063014404a80310232042c1b281a513fe3ccc0e58bf8806301ac02892c9012a04640858365034a01ac37c80511fb60e04961938d0e2a14dc38d87190fee1fe4276815d02be049436a87f325823f148ed85f30382173c018809709c605dc485891f123a20620bbc97f1302206208cc11902ed05f619586890af63c6c79693150cae1bba0bbc05113fd046605a805106f207bc0e6875126420202085c051162602d604a80b505860464085806b0ad243344f94119821605f4430806b0216212c40e88491f8a15a4866851f0df20594028837916f624b44948319119a43e48c1835f09121b5429685790681042e03581b317fe4cb41b8806f01da042c39294430232048c3c1835905323e0c1ba411982162184425881d00d6147c309837103661c94a21806b0df2460c36a89e321f20b044fe410ba65a03b40698bff00de0dc40d9810b02461c941ac882b05323e0c08c886110a61e4c40088491f8a059415d83871a660c5424884a302ee14cc5b4410ba65a034c5ff886110a61e4c40088491f8a01ac0b282bb017634cc1c38f550376042c24884a3062a04940348f4517490b0e05a809500d6059402882c306360c547dd893d13fe24ec15d87bd177e06cc5ff932d06e2048c5f880d30eda1e2c0a18085041202049e98bdb1f0209bc1e18223053218ac408872b17ce0d7416b865e86370b0c03586f902ca014418d835f20fa43b40d98bff024624f44ff893b01a6039c5f8876d01760aec1c387fb0ffa20743c7810f021641d4240848d00d22f9c5ed86fb0a662fe478b851924050c6e03586f900a20c6a161c06b0df2014496482c317fe4cb406989ff170e2fc405d82bb21f24b2c3c58bf90ffa02043c7810f20ea12345f390ff17b50c6e7ed85430a6e22244ff42c380a201ac9648947177d0a4e69a80f71b8902d604a80b505260c6c29c8861109a21b4425881310923f1403585690a3e0594028836106fe1d441618081057a27cc4fd91ab2002123c058922f024a15ec9e9834513ed0b0e38f853900de0ddc0b281b3265a048ca2182c30ed90dfe18d806b06eb052c4e9436186362184429880100d6184c04ec3b101390c6e1bb853910c2214c3c9880110923f142b481651a660aec9a7849109460e1c0d1831503c6034c0bb853317ad0a4e502886110a61e4c40088491f8a15a40b28d3305764d3c9a9849109460e1c0d1835f062a078c06980f302ee14cc62340b580a227fc04a81cd016a0aec05d853906ee0594028806b1e661d4438f889b0ada0d841498bf1177e02043a584930f561ebc3d8882310261e3c436810f01a60dd40a1831b27a614045ed837f0e9d0dd60b2837703c615742a781e11e4214e45f8893b00de20dc1ba8c4922922f6c1bfc66d1e710dd629c806f06ee0594807429380a201ac5df874b1f8a1fe414943618e3e1d4429c806f02ca0144035932d0246034c28d894517e20204280849302a60c6c3c88292816b02540e6871f057602ec2c580510ea20d8444d80b5170d0d862968355828236221a2c3c30c2a0e149f283e0868313ac638900a85873fd44a242c197fe01bc996852d0af2145c80542939f7641a45a841d180a22efa0e6c051180905f64308853100221247e2806b029615a40b280bb1a661d2c0dd84a3024a2d1c9e98bb682ef02ec33e81ba826f00e409b415b8e123aa20abc0bb20c50506066857722510466160868681832184429880100d61a1c7aa8b40816b49540354095812a01441bc81f12749025605a809510c221247e28569018226649a781a514b1030603580950ad2433453e899900a20de40f880952522034c0799054816b027454740959512014604a80c100a204644fe8365076a15b403586f9034a163433c82c3057a4e8480f8ffd285613cc9b587fb09ea057c3388131016a030c40e881301be1e143c48779105e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4654388415f8e4a05743ae89ff1806020443782bf008614b4660835482bb02ec4ff4157812a05745898095170e025404e81111f86300c0ab815f00862f9c5df81ab0389057e04a809d022224ec60181e50af2057a0aec09513fe02545c38095013a04440ae80bb162615ec088809d012a300c49d815f9f862efc0d5836f23ca20e4705804282bb0794589414b8e4a0db48de8ff71fc2140c374921082230254544409d813a02563af8051012a052c3ad815d0222226c0d2803106ea057c4f38b9d172e0afc32d8bc123b2127c5cc87b10f1e207c4369239085a241c034931b1729057e1ba81a5006204cc0e187ab0f5e1ec441a878f103e21b483b8c3f143e30cc15f865b085a1dbc483849f247230ac8998c3a82bb1d6c1ba80cd1ace0dd406685290aea00c42ce8da702ba285c50e865b092e12146d58a1514324dcc89b866b0c92456a0aec375019a369c0188081093e2f220a5c14b0eb600c41958b7c82971d6c018814b13ce2e7405d82bf1c2a00c45cf8b9d0a5215d42c2815d02821c945c78ba11cd205543d5815f062e2e520aec59d216a369c2528b948297071c3ad852902960c6c2948585017605747b08d6708860cfc0a0415d817600c4040815d0b3a42d46d384a5178d057629485850311052e0188aa7154a07ac4ce82bf0681046672f82e71d950256028803100d614c404a8575070a1d6c2cf889b0902057408c8b03165e2cb459381330a321b7c06181c50cb605ea08cc05100d6057404a83850eb6226c01880cd06ea04645cf8c33187e4fec32d8dab23ae1ccc9848fb30b860e0c6b982ef1b3104662b6875b0062067c67e814b1f6604645cb8b99171e06ac160419f819a0dd43ad8031033e36941bf8119172e0e7c5ca437f98520e7c618437580620e020aec5750a6202541c2859f09021d6c44d80310e4e4d0c1ba816502ba37544c192171e5105762989343006215d42cf84810eb61c9c1bf80bb02ba164461f415d8a624d0c01885750b3e1204393867902322e640ae8b9482333ecc08c43858062079c5818b2f138a357c5954383806203346d783818176030c50b43619cc236b41418e8c812b1d6c0188361019a02544e28b2d017616421b0c53106c21d6c7b0848100621c9c9a18375012b3ecc04a437f943e286450a815d14390dd65978b29164a057459643618062079c4e280bb0a62079c01889c5160616143ad859d165a06246d38361093e2c9a0c4cdb11baa050439087250e5e0b840c443619b4e42d42528b2486831c9c9a18341153d0d767b9866a868b14a42ba85851baa05043978cf08683160c550433f8e5e32b2028cc050ebe014219ac4cd0f490cae44d81a50062413c5e9431b806227d218cc03117a50b0e18e8c028583121427741db82da0c7478741d180622df20e5c031179105de239851282bf13342c283d3094a18542f0874082331be42b68031026641dc36f883109ba2ed47f286150e0a057a04ac75f00622f4c0f385750eb61d7c01880510102046404a815f979633f45e3409588be01bc33886f903ce059496785310b3e120401880951f220d7c3a188931f8a05dc0af8a0682ef00c40d58bc70e4e3cf45e4415f83ce05940188c0d0e4e0cd460781250a2e15bc05e910503b504660f38165259e14c40188b7d0df2161495a80951f220d7c0af81ab0e3a438c44988950fda207408c833e82bf00c45da415d8df219c40ae83c30a75057637c85810c2a0f541e1915c829700c45e841198a4640a430a82eb0e1902760188bce812b00c4497406b806229fa028cbd5006300c40b6809502b206940358527064601442b4886124ae466c3db88491096214c46481251f8a1e8c400857903823eac1c3810300d202740a586f11efe139c1cb875126aa16f48b683b1146205f4508409d80d600c404a815900a2218442587a31f560c8c4298801070e06942b488491f8a070408184111409014604e8051006202540d2806b06463ef449d893d13fe2efc05d87511aba02045c3887302fa2f9a04ec031012a05640d2806b0646014498b8fbe812b02744308853100201ac0188323070e0aec04a89c0813b01445898095829600c40358323023221844298801013a046443088491f8a15a404a803102ba24848d580bb140905764308853100200c40358323178a3fac1c382bb2059046604a803100d60c8c0b6805102320ddc3a88bbf010206ac1d882bd10e61fe43fd87fd17ce3f1440e886d21462324378900917b640a430a86f70b3234645f8866d269502d66ce8e990512395204ac06b00620c8c0b6805106f222440aa815d235202d404a88c882bb0dc40d98379006205b4028889102d205ac0aa85030e4a510c018806b0a4e0c8c0b68051127a1b8c464812b212e0aec4ff40958af202520a5c03106f201ac0b6805103e21ed208cc03100a207444908c04818305a40d7937a816b00c40b686d50de2239c464409580d600c4191850302aa21a4805403182960464060803110c2212c409881d10923f144238f5f00d615a405a809500a20de40f7815d200204940af83312526065c0348177097e3f4c4fb84f509ee3ccc3a881cb091105de018886110923f142b4815d016a1d2c4e0415f80d600c40ae851f02be12fc92b832113a5057608c803110c221247e2856902ee06940ae4177816a0464583414b8062052c0bb84bf039b) (ReplayFast.packedGroup 6 0xdbc231832d140627cc7ee88491f8a211c7f287eb0ad206ac38e870521e227ec846866d01e619e40df82b10de2049413882cb061d118e2b484628e1f03cc037914e88c7280c5ec89d282e71cb48bb407781022a3c4cc8d6110a61e4c253836f0dc63c8403b817308c643b40b586ec8dff15e496c46ed83660dbc392835705ae0d6413b8275065a0afc05d811300d21bf43c186ed0412337237ec72500260e5c7ea88d7018e362c39a804312ea3652231c9991e7629f203bcd6110a61e4c25386e3109a21b415f80bb08c6044c0d987250dca01dc53286f3894e0b149df866d0ce22a143ed8a8280ef06cc1b7872506ae0b5c1ac827704ea43b40b5850f0a12140c03493791e42162c4698a6b00ee1bcc86246f7819a41347d446f3871a1bcc2d686f71ede3d9c94f82ff124625cc02146f78dee0c4c44e8735227e15845c4904d08051bde87e804d1f163cba379c2270b921bbc106901306264dbc79746ed84120b942e486ef25a600fc87e8d5b0bba44fa231cd61109a21b425385691e76118c54d8a67097a4efc3388a95234e2a5a015c0530ad206ec0e0802b01c91b961b791f70dc7034c0a946dd91ce010a33bc5690176129c33b46db882a12b479a9109216d0ede1db8d7e87cf05949e9813d0286453c1f346c389222f2a359d08d0cf119f62b48aa70cfa3c221ebc4c90256119c41d83d702f11ac68b3874a8d5b23a401889688d5311345c4446393362a4c231923f10a9118e533899b08c62a4a343c49118591a0e43b8431115d19f61b18a7e8cf7281479d8ae08b2307c42c8467982de15160d585448ccb123c25e465fa02e270232bc5770de519260c388808c8f103c3388d7c8c87325c15846358d16482a29bc53717a518ae18d89ae8c274c9478745e182da210c5e9417b857e02ec6ec817b1ac516f66db8d4702063afa2d5c5af2401168638e93ae8b3f0a848fb4591a3ca1eb22c0c367161115ce0188ad48ae300c4562456f806226ba2b6c031149114ee08081071a0d14e60828d4a8a6f00c456f4535919222b203bc07700e201d45574077945201dc4d444f381e607b21fdc3fb09e514a61618a3c80bb017430343a5805e0e92293c487093a30da291cc3f00622bea27bcdd5037113d67428de109ae3a3a277c4ef289d13ce7768d3f07ba3b9a277d2150ac113b613f8da683430e641cd81a089d700547f144e986960aca26eccab197e0a2463e44cb813e44421d6c3ad197d0f8e6ac8da509ae36ba1cac3951a6a36240828ea6850735641748d98803b007478d80cc845f39746d482831d1108ae117822b1ccd061602e818515d10dfe1bf8ea91d32094469a42438486393469a82491d510d161a283e31a690e1e0058015018d0a4e1c38292897f374c1408dc089533dc49be43e387c63a9a1c0c3811c29017e4dc80311439016e02d805e845f08ac1178e4c875f01541d744979a52010a244c54d1ef912162a6911c8907153c8ac447382ca078a0efc1f103bd11b60f7812e88d72764668441185ea3bca1fec4a509950b7692682dc80cb105403243fb87f63ba41ef8d3c87f70f641ed8d4085cf0b9c72982e91bbd0b9e17382f31bdd0f96280945a845f08bc69a4293852636221f1c0ff1b890f2e0c981830a250e561e5839487c3162c3ac43d5a18a078a1e5c1090206369a1a2c3451a7e040468a4381870236f21ddc3510da20b8a1dcc04125510ed6023804f08b50ec68e8896a875f00a403d43ad83f231f21cacd0d020e34fa1c3c3871a1a03e468a438781fa040c6a7406180c203d21c2c1091c510e0e6798cdb09ae323a1c0c0fd1a350dfe1bf8d4104963b521bfc24f049a34e21aec28b1de90cae02e803d0655090e1218d23049e3972121c24304823502115ce41048208ac696433787ba0cda1aac3d307b62d4c7754345821203f46e840018bea187442e885f1eee201c10f800107450d0634e808083b70ff40ed4191832207c20edc6b303b50cfe3589136866f00bc2e88a6323e24a0a195ca0101220fec3034317807a32ca0e2c1c505df12744bb42c3890628c2160c69325010a3e04b8a8b00ae262a0edc5f904c618d20e2c1c509364b5a0e2ca310942288a0e1cad324d22b420c4c9bd017e2bba0bdcdd526dd01460288b870ebe07420afc65b1b55052e796873928160f1a097cab51c59044620b8f6528523fea04acf2d28161ce2028c051025205b404a81110eba04bc0a780431bce05ec6fe87331bfe1b7c51f815f18c104be028816d025202540888579025e331487e818926124734218814b03da067e70a8d670512381a0a5c57902da052c1c682c301690626143913f1b92055e392940a825f15e40948de7025e37f43998d7f284e3f246ac82891bbd04be145828d0502377c0ab8d58812b04a40b680310ebe1d6c097814f1192379c0bd8dfd0e6637fc36f8095143d05ee145828d0502377c9fd8157a2423782097c12902da04bc1a2815702f614a4266875b0aea1614398873326e632b4678811b08960d720bdc75f02da04bc1a2833703b6367472a828f1dad055e7cf873302ad04460188a1b03e202ec6ed81111acd057e15f8de682af377c6fe828f1ab1044666290fc813b00c45a44095857e30fa028c095170e055c0d28111013a0254028815d02be300c98086f9177e1c749738e6921761fbc449887b0f5613b43f681bb05e2)) (q (ReplayFast.packedGroup 6 0x1de0188063176a04f42b48f8500ed04f6031831a82534f849f340c180c60f0203bc063063101d603a83e880d700c449840638eaa1d741b7802b03ca018c199838e80c70dbc0158077065e018c0f291e502ca3ebc0f0805901823f0c16d818d00d6163409480f324ce2dd438780870c7213147108e091c6a3774176923a825300ac03b832f00c607948f281651f5e078402c80c10b1648f42ac81852841018e1b7802b1f8607948f281651f5e0784035858d01e603b40379267004a018c5ba8129008e012c6818829098904a65ba858d0252131441480450d0504a670b83851a7d018e01581e502ca48f40f080f324ce01bc8f28faf01da0094035807700c615642c5858d027a04a4023804b17de1b744148103020e131469f413d8abe15642a788410c72154489683eb0a6647148e190a71f1a1ce2094c6390a6640fa031c02b247a15642a781e502ca07848f2832f0b1616340fe82a700c61c3c07994410c0e4b3c299818f008631142628ddd1c6a38dc70b8d3f02661a6c1278b4480ef0dbc03b802a8183010410a406b86de00ac035833300ef07941c7406b86de00ac03589d3010207940b2923d23ca07842a780d301e603b40379267106e4b3c021901902663494501406b805607940b2832f028e010c03b936303ca0dbc8f2806a80ef030401581e502ca0cbc0a38043065e3f0c0f2816506de477c07691e500ee066c2998091001e010495540c1805607940b2832f028e010c0cb813d00ef050c035d1df01e6034c38788b9116a19bc458402b80ee0304035802b0c261634018816a818300c40158a7e80ef01dc015c7550eba00aa038c38d04dd00ae0158fdd10961e8c0388081025220744248fc501820db40d9872506b20d5c035856921220c748d192e1221e0c948da86151e0e055402186d50c1a01a40ee81e30af2484c14c82a109fe1404295860b071a3d4c5a540718eba06fc0158fdd10a61e4c03580c106da06cc3928357278600ac04084a701760afc0a981130292034c034807116fe3c845a082df24ba2acc2df89230086053c72b812b0dee37a2060c02b0ad23f74424884b103a1e8c060812919322f144f98bc318ca0c7488780431e0e1b5494390090a562ee47d8839d093a44ba060c0c1005601ac5a78b7a818303040dfc06b13c503060158c9913e500ae3aa8a8f0eba0204060836d03662664035872506ae4f0c2c581c70b1a3584253884910a63f1430f87930dca06fc8768f210a060b7c92e85b10056070483b80430af2484a0e0c6910e4a0d6405d82bf03821cdc9918f9509de10d46c641c18e7215ec53880cd260900ae46788d1005506fe25386e28057129c05d82bf02a600ac08940c18eaa29f454780c1035626646038a83037e15a4546885110923f1480081251f5a1d7454080810df250fc17b8fb8837f03040218133037e215c36f8a9a837f03040998d2a82d732648d6815511222ed2060c06b14d901de03581d080db222c03e406b80da1d44035406d80ee06cc035806d0b1a14441b8889102e603049bc850302aa05ac16587250f060d5c16b81bf0396070446441cb9fba212c3d18031025640c40e59155062a0c7c6808679178d06fe036858d037e4e4c7cd88c883831bc42bc85c4837f2244281837126f214441b4859080ef01dc0e08fdd10923f14035803100da15a42c681ab0e96423435981bf0de215e4092900b0a062f24333881726f60d7c5108f09143d0706018806d15222aa4018867c80ef00c40368bb480d701b42c6806b06e212c40f8807680d701b4258806b010200c45da8fdd109a21b44248fc507421c7c1bb80310b1615a40d58545037e070444d8125099a15e482b900b1efe35fc97a8659289e14042cc8d19275a19b489b86a7088209fc74344b18b1a01b43b143a18daa1bc4473889a859701ac036c75d00d9052664a923f26b901b63aa806c80ef12c42cf945680db02040a484a700ee3f74429879300da0b2c1d0867b17890b2e7ee884b0f4615a4605853d16ad01b60a484a700ee3f744298793059601b41d0c36f03661c941ac827506ae0b549bc80bb057e1bb437e800b02d6146a036c4a71fba214c3c988491f8a071c79d80bb057e054c089805300da0e8444d80530ad224ac493928701ca4ecc7bf43a190923f14059892b124e03962b480e48597052425380771fba214c3c988491f8a211c7f282cb06de071c05d82bf02a61fc408980d300e2014c0368b470e4a4de487681b30a0605ac1ac817304ea14d42a1889b07421bfa2a1c0310166240448185430352069c30d453580a615a40188b71121a243c491853501ca02ca0a4c14900ed13de2968648830b0ccc0c2432b814213da088c4190221096612c832a851f03e4147413785e204da18fc31f0bc1184e87b8612866f093c19b42c18b9a0b021dcc25507711c567998e048a23171c28845478a8e08fa389c4871e6d133e00d8dfa820b04144c443c5899e0f12388c23d1cd91b766848cb888c708f467c43b7846e26820a4ca050596052423142cb8daa1bc436e41499fba211c1658a030df20cb40d9836f0e4a0d5c16b82d506b209d40b993791fca208c454867913ee20541eb89fb008603cc266857920ae0f548298149076e19aa33cd3790e4a45f462f884e87af3f7442587a310262074424861f108e14842be84a10c2a40a4a0683d68597) (ReplayFast.packedGroup 6 0x9c400486591e5a15ec59a88fb0179002601782bf07224f241488bf303e6002205ec4a7072215a40724077810202f401580430a2a002c2b4859300ea04ac52c832f094e01dc426886d10a61e4c39280bb057e044c034836b1b1e2c3447b93bf120e2bfc306884e817b00ac0218515001615a42c98755109201dc426886d0fea2cfc59980bd166616340738909085e191c069866d081a4b7459b40778102010c095802b14b20cbc00580bb008614542b4859310a61e4c25382bf022601a4073802b025629640938131024a213443688470eaa451c06b807682831c3496893c8821f3fbc99d943e81af034c47a88f11632035c58784151e6a47847fc40d78ce212f406b4075808614542b4859310923f140a390a901021d540a08bc50282051c02185150ad2002c2c9884710463d7c087816d05ca245c5dd8bc30df2249c49584a7024e14542b4859310923f140d280b9109a21b442987931096204c40e803101760afc073811301b203543b287750fca01d40a9807c80eb129c1628075277e19b45db93c71771054e193902680eb145425190210c3201d20a3c00b028e010a072c0bb057e039c08981bd00a603920a3c02b028e2c1a06bc0531fca208c40a80d700d9043e00580430a2a15a42c988491f8a043c059812b0b1a00ac0f685690e9605ec58f410f8086145400587550ad2164c4248fc502a61d2c0878a9c82a700ac52d8f3b14bd05265bd902b1719051e28a85690d61050602185150ad21ac4005411782561ee43dd8fc50f463fb2087d02b14f902ce42587a310923f144238f5f034a04ac0ac90d7289602ca005c0430016043c08b41298af64e4208bc02b137e18844e8410f9e26002c4f1410d80562c02072c02f01c9002e3ae800b0eaa2812033c167189250f2005c081021e010c28a8569021a3c4442388491096208c7f2861f103a04a41978123022e280c45486f906d6002c0a3878302ce05044fd866f102a034c62489f68017010c28a810f021a15a439d8f111092187c094884d10da280c1b5884b103a274c37c86170e1a1b540a989fb11520cbc1c7814900ce002c0b289f9093629ba0b2c57b279e3cb2005ca0313a6185c005820d05723aa47ba862880cf161c392811702463ad418982d70286062c0c381810f0600541e88067044a1c0c28985550ab2483423f41538ce219920a4c51514061be4788884b103a274c30b870d0daa212445485690c3e045c09180d321a219bc0aa89fb01e21e0c0a1813d1e8a18e415c8ea882530cec50186f9114a229c0948998828f08240428f8f018105060788148806b3c444258a8f129e254c01a413d808200fc189413385724ac208bc20103f63ad201ac1170069043e3aa810e825318841eb80359e22212c3d188490c3e3f144238f5f034a145409588e702b2435c0598467064a00d208bc61511ce0f5c3838ff0821f043c4f940358dae05e41d58097282600d43ba87e10eca0b3c08b410f839a043601589c080ef00ac58b40638fd20c9a015c0630ea200aa031c13d00c600ac2c68077179a034c2b480bb0102039e25387688183050c985402b80c600c45ea8077025200ac06081b321fe162c392802109be0dc432a8358805700ac03b8bff027a00ac094853300ee018c2b4803101ce30d40b78491081e40ec05e932d108e212442980d310461fd43c9842f201a043461e82b700d205045b040e7827a3c4442487f51f8a211c41180770e4a039c01581290a6606cc031856900620304996837101a6510c05d80e9021e127480688b7056e01a40998b99168605063178712826706cc1b89443265a034c42487f5108e208c037853307ce0d5c0b98b5f05ae188c389410f80de30b45cb849107ce51cc15b8b5c81cf01dc0158bff084205bc09e8f11108e3f94424861f00ee15ec7f3872510a61e4c7e28823025206cc015816500c6162c0188141265a0dc406980e7288602ec0a9810f116e0adc03481330976199c1e28fa9082e051c0748b99168611a43368b84828f12ec299812327263c5c8e186ee826700c42918b6520ee0f9c5ce40e9826603a20a0c06300621b0a094c07700562ffc09e80770366018c015858b0ad200c403781290b2a211c42488230fea1c940c681470a5a3ccc2bc8021081a4cb41b88db10282034ca2180bb0a2e13841ce8f0d030a05ac1028c22830b199c219882682d7162c0a3813d00ee018c01881290e4a15e4015852d066a163426081b3004210342b485951096207442487f5184a30b428e80bd02d610ac61d8d6b0daa1be427b870d07ba34fa0a3c13d00c600c409485690b2a21247e28847104601bc03b802b265a034c0a3818f037e061403185690b2a214c3c980bb00564cb4069810f056e03b41b888490c3e06cc0cb41bf80623094616839f0dc1063e09e803100c601dc09485690b2a214c3c980bb00564cb4069810f056e211c411814701da0dc4424861f1f8a01bc0d9818f032e40dc92f41978e4a510c0188b5b185641dc5ca81230f060d6414c8f82831f04f4018806300ee04a42b48595017600ac99680d3108e208c0a388b7031a309461d86f927361362060c73b0181063609e8063006204a42b4859510a61e4c4248fc5108e208c03b802b265a034c0a98c39185206167ab925e82d70dd429684e31f6204941ce910282930f4449a4147806230d40b790ab184d))) (q (q (ReplayFast.packedGroup 6 0x4c4014225802620aa10ac01322350836009864c840b004c88941fd802649620f9c0131f110786009909c83a3004c82c41cd802640f20e5c0130e5507260098864838b004c2e44025802600920e0c1a115f106fe10792250422003c2d8836b05be412479641a59cba0d7475440db81b62b420d0c2e500a1057e2088e5a813b027455f4159998642b4646412b98a6196c6304117822e04ac76382f11db904ae08b82f705d23b3a08bce011be20bac6fa40c9822e0324095848709223142095c529022f28dc08b848f092628ba08bca37145a129c62640c998b20b0c24e8c4e811f40bc3874011811e0044497408f80622362037c1ff03f64732008c75d03fe07ec1e385b503fe07ec8e683c7089e24543998e91276a049c008406b8a9a47f2011c01303fe1dc200fc0091589004e46d80130af20e5c00f852d09c20494011401f803e00ac47b8013072e008c0928d7f0de2007c4a688c125de2462011c023003e00ac47b4023803e253428f916f017622a200fc1c90ebe24f200cc44910ed004e46d80311262236c00980091279004e03783970026008c00f85bb0b660064064806b095e12cc318811711da239447188e1218e0e7c04741178062045c3af896c822f032401881170ebe25aa08bc03100de01ac25981170ebe258a08bc0310b6616ec064806f00d612cc31884af072e1854047875f1949023e2ce8e3280d7023c3af806b11f200c446a406b80d60324037839b0732470408b803102be23ba08bc08f0ebe004c011896d12ce06fc28c814d0342034c46f81cd03d6074486b81a50256056408b8ddc837f03242dd85b30ebe1efc0e6896b0c62258c30a84a5038a3aea0afc37900620d940e681bf11da23ac4478eb1117a12943df88e0819301bc25b81c0811f01bc1cb80130736007c2dd85b3011e032406388db005622cc05d815f180233ec25689710c6236a20afc0bb005617042d989790eba2614335815e81931d7c047c06b00de161c0e586ad0aea3f9c0e681e1011e23bc46f88dd11c20d8c064906f1179032647687ff0eb623aa047c1cb0d5a07840e68013004600c44b380c9029a023c0e841e180de004c1cd80230b8e1c3c798408f825600c4009801912c6023c0398d16819300c403781cd072e004c00f853103ce4d0c67e80c912ca35a44b1406b91b61d5403541dd86da34ea0e8c8c3006222f20e6c89f006222aa0e5c0130046007c00c802b255907260098023003e00644988031255907161d882bf057a22aa0e0c68108ed06fe46f889f058e23aa0dec55d0a9e12e422a41a98eba02020d3cf330011065e1b385a121c5063e7f2912a831b09d4278418585023a2474787091d010606617803115d505ee249848d185105e60bc80f90202367a0bccdcf020e35320b9c75b03dd05be89f8fa7078d05ae2f18f5c82cf014456641658e660c3206dc0db15c1049e2bb8adc81ab049c06a41539376002451f4149a2fa09bc488917e828f26bc01589fe828329240158a88826326ec0158a3e824f0bbc1fe8c4b09323142089cddf1cb2135c731410f81064bca086c10d0a1e0f44432410d883611fc2ae83d481d3283c52089a5139a4b3451f40e78ace3c22072c00900a1036e1b38abc81b319bc57e40d780122d4206ac1c513fd02f65bc802b158502e65bc8009158502ce5a8807780122afa03ac48f094e26d2036c38d1c1d00d61468ea680131d74004400b8b26211c58b8e691785002604080350012010c28a85690016164c424861f20ee01d403681a5180e2e0203ac00b094e010c28a85690b2621247e2806d034a02e4059861f006a41dc426886d10a61e4c425881d0eaa00242bd80750e4a3f0405d82bf0cee05048b7811301b2035430b8615024e01f43ba89130afd01d603680430a2a15a42c988490c3e00d483b875500120522036c0350012010c28a85690b26212430f9077021900d60218515001615a42c988491f8a03a45c580098102002c02185150ad2164c4248fc50012069405c80b3005601d439280bb22de04940938f2300ee00d407380d501b214542c988530f26129c15f8113109a21b442487f50eaa132405e8953129e01b45f640bd819a0dac2c988530f26129c15f811300d2039c069884d10da21243fa88471ebe1c942c680d70a96153c90780db065e451c6c684c709863ffc7a28ff9053602f4306861704da2d3206dc58d03da1bcc9728a64806b010c28a800b017645bc092856901ce164c4298793094e0afc08981a510923f1405c80b30eaa0cec264857b01ae01a400580db01a6010c28a85690b26213443682e5006a2fdc19784151e6a451c1be8ff881af039c06a80d901b6164c4298793094e0afc089884d10da212c40e88490fb2211c7f2872506760b942be86f9021e050430786110c2e01f43ba87770faa0e4c3e284f9040e07248708cf50e361a4c139829080ef164c4298793094e0afc089806901ce036c069884d10da21243fa88471ebe1634546832f228e01dc0668d8d098e130c7a28beb017b2424217866d081a434a03bc593109a21b42bd894d17ea105423f866d0d161a1435386ef20a101b69df865b085a01b2004c0810016010c03b88570ad214542c988490c3e136c36a80750eaa213443688530f261fd43ec8fc506d6129c392802b0ad202ec15f80e7037a044c0d185410352069c0298359085e) (ReplayFast.packedGroup 6 0x3c0c9288709071a02d225bc4b70d4a1a6c77844b7896e3a9a26ccdad0d361a646c644cf810200cc6ce8b5509970ae41238d70899321fc3ae8e3b019a067a260ce8709da3a9a205c217065a084a1aed1cd0ee6013c025835d0085046e090811b061d07f60f980a703fa102c0dc406d80da01da25ec3111d9a1112259c3c70e6612ca128c251117d12de34c8eac89670f1c0d48c6b239a12448e68737008a044a258c7371ee619ac13ec7311f29044e8e69427239a010c1df92b109ea09f408944a18e4a089a193c08b0779023634c832680eb023403a849315e510be772842f1da10f4664f8c8b09ae328a078c3d101e211e2245c4b1091612845d644b1974e123c5d2408d80ea26da02dc05b0119125ea0585608923033406384510e620292246c5e9090f012c109447f8ae22b1a23bc64b285111be22480cc88d31c94a2891e888cf1ae489f44558ae2014456344458ae21d745be442f8e123b7a102c5af0409004e0ff801285eb00bc17a418d83fe0632060c331018110b602384ca8857080436681c4858b363c162442989a6133a20dccb7082f32fc1408ce8881f011c2074411850e108c1e3440f80820e521f1d28510b90ec613a802487430bfc9844179995633a41458cbe81f705e46c38dc301f63a721cfc39f074235240838dba87430404a0f40f781ee34fc1d883e31a2503de07b83a0881b350c69a828b1a45102e090830e86d717a41b543fd80562b02193c02f064d0fae02a87cb26f90d6e0f9835a87d33324665856087cf31ec65d8cd487c7355c29d418d8bf206321f0c25f1add0c8e191856c87af2f3c0158ad287ab088401243c5830e07c21e0cbe513fa12742438c568763040407d8d0a81ef03fc07b43a19aa2042429c42498ece0e841248e4a8757161c23743a5888a22321d0c24f0ecd0e7e70b8d6b01f236fa1cdc39b14360e7624f80808737127424d8a1c87330e6461b849314350e66253848f143104fe09f802481ef355c6a880f71b190e5e2f19185050d0e4e7708e8305023a8a1bfcec31d7e1a7c760437d83660dc48f4437795e22bd45268caf15950db63558f7b0b2d08162db841704090dae2f186be86cf182c0e243359d46368c13f8e82864f17441ec85f327990bd62e883dd0e2108e611c8e6685df03cc086428f86020bfc1ae423ba5da0ab2116c4e50669089e1c380c703e6028c1ac41a9996e32fc13e8caa8297052c05183c683174ac427a8281110a3baa099c56b181101b6130825f04a60cb404c8fc9071a38ac1c68d1b071a135471383a5100a3ddc0fa806c80cb01943478eb70c850196032831b055500ce03b81331c9a00cc058913f28763a64123822d24a23284733403380ee04cc72680330162473489f864b0eba1d7c39987311e06176455f943b1d322d4417a8009040e135449187c70c7221d492887090dcd04ce0588289026601dc89f87331cc61cc43af875d239a192c55f8e07071a39545a88009124618e4928870916a904ce15c81a881af020415c8b4080ef0de41b38077239617b491b86f11eb2084c94c929f05ca009c3ae875f0e6636cc099818b051a3b2c6fe80d71a85062e6d98f6706f23a4c6f38ea51a6a05d40c588051012169c3f48e67064e04ac1bf418b9d564ffc21484251d520f4c31d8ea6826701dc2f6929f246e1bc47ac8d9906ce01dc39985ed253e36cc3af8213004e48dc172929923960de46c48d591a1a035e0ba824b064e1f9c3cb813501ae2992095c5ff0c6501de7b380770bd2084c0258d7f0eba1d7c09580b90266002456f4133808604cc630412b80ee17a41098f67009635fc3af812b030b26bc00489fe825701dc2f482131ece012c4be8d7f00861d7c3ae8659030a0adc4b980bb15b63c44426886d025602020c2c043157e002405d8b77057e25ca095c6171aa901de03b929f0b5e16b42d8812b1f4204bc1c5818a82b7056c9f18185037f3b5c3848ef483174a7c2d78fa10b5a011c1c39163204904ae0fd87251e5a04a4923812f0716483a03bc817037e3d9c1b5838b00ee1c9482b840b066901de7b38077009604aa03bcf6700ee04ae6bf833480ef0a1c10985af04f6006c00a8f651ece25242f1836b07161d7c3ae81fb248a01dc26391f522720bbc0c581ec80ef084c2d785ad0eaa1d743af836706d60e2c1438f651ece2524113868f08be178c14d823b04f602a423c840509fe03547d880771bae36d475e8f05051e39ca03bc0d51dda01dc0954227850e084c2d7827b002a16b411392ec82572db4095436b850e1d7c3ae83671ece0e3c1b5804b042616bca1480a9015e252414f92dd1ffe0324714436b9afe125a0dfd2251ef206fc450828686d31c94a1c91e886cf22ec7b387011afe010c1c68d2886bb344495883e304fe378426b8e84866b0c7c021415ba7c6056c74c43339cfa39d43848e7883bb1c940ee41a79b02069c06d432f93ba00ac4d640d79e66035a16dc121069e4aac16d432584724a3218fd2b107c60a346fe8eeb09ae3bea0d6ceef1cb60a2c7534197835a065a122c62f010101f60ba824524da01f218ece2d1c0e0a2c70a418d8ca20712009c0130319052600981488637004c975410d80260432094c01302510076009801c8633004c1f0417d802605f2177c013106d0b3e00991508597004c33142c58026213a161c0130ddd0a4600990c484e7)) (q (ReplayFast.packedGroup 6 0x414c2678127068e067c1c680b502be048c18981870286089410a917b0172115c31c40b9a4a2136c12880b882bf0e3405a80431e0609f4004875d158a26bc04084a702bd09f613e84e105ee2b345d682bf0176124c6c644e18dbe1d540e0427d93da1b7c51f4199891a137c098843d04fa3e8c05183510cea13847ca850b03311386284819982fe43f40cc838d033909f609884df18d606a413e44df896613662af85530ab2153c1a7944e899f028c86f44c989923bea265c2f91bcd1326731828b1d5d123689f814b0af60332236cc4304962b62235ccc5024e360a1acceb306b21a8434b8efe86b30d6477e43678a0a13441b343998a42147c52943598d363c02178ccc50e2a360a177c66d05dd05163338130821b19b4086413f828a04fa0bbc68f0b0e05dc2b042e9805201e2095c2570255045e08b82f1051a0ba46f242f185e2225a17bc4450101004e0d983711b1e004c1ac421f80ea00c41cc403987b21a5434f82a1053637ac6e58e511cd600e411880570bea503c10f424984a20922167c291059d0ba623582f705d23a5a235cded05d6378a178c2f11b360ba46d042f185ee0bc46cb42858152027c142442d815a3d42213c2bf057a27d220bce9905d63a4a204d3310ac1101e17f819d06eb095494b417b82f630e42528c2485971ce41658762839f01040e740bf86ea02fa065c04701950ff6173830b08890f9e2938180879b157ca2740bf936202fc57143bfa24211b21d8d29f2532343219ec56f13ad0c361868444866707bc1fe8b6286533bd449c8eea8613029420842e785ce4c4a11ccd3504723a62156cea51a6a3aa449c8e6684ff194432283c684d30164012422d80fe0092087c4cd09a607940a6409b84d2043c04d84cd228a15542a4822d22421ccc22c4269821e09a4184809b099a451422183ac84d3133404d85ef27b9043e04d810f130e026c02785ef021e102c26691450a0a13ec7e48f670662097c2048c9b097207c2087c09b021e13442f78f670c5e189c1168ca7031a132a116c4cd196e106c1df827e821f08b40fd809b099a45140278f6709a6134417185570a9213ec39c83bf088209fc08783b1196d091614b8286845b32fc04d804f099a45140fd84d309f63d9c156841b04d208b463e84430146337c01286a3048a043a156c09b1f920c3c7b3804f099a4514269850509f60efc220827f196e329c313840901160532116c09b1ece013c26691450bde07ec26884d309f6106c1348c850886028c012810f0c5e0634213808081370ccc04d822d091a09961348c7c845b141c27d822d01360c1418482650a0a1004203833304fe32dc02582ad09a6082c1e6825500460cf4134846b194d09a63f18cbe84cb08b4199827f196e026c18482ad0aae14142a484fb2536100c216873883f3095c950409b997e08b41f3830103f209a465b8265082e07ec51381f712fa4a6c12a8c8f19b6338c6678c89196a00e41c8811501360ca4545426984d208b2235c33f0c1507e611681f904d309a41d6442d8d7238ea0fcc22d07ce13ec2828403080e07e42f681fb18fa106c94f8a69085a517a1f3ccf3197e336c13283d3191e0e0c4998039101a1df40fd84cd0a0a13ec4fe83e70806337c513810119110f9e26689fd04d2011c11682ad07a6142420d80cb056e17a44be833f1912298c9e982af077231ba134c2ad248d09961d6822c82b3056413281f9190d09960ac81f918ea135c640422d899a13ec1998aab04ca01048e4820f237e0f840458269063e08b4464847e84d30f9c26784c918ea0bdc643426589f6141420385e308062aac19984d1099a142410b901b04ca3d1437a84cd070611ac13444cf87ce324c17b8d048993196414683e7191a0bdc6664333819a0ab615684b90976155426985050a0e152427d84c908b617a4267840700824a6413f808b0106097c12a8cb70046329c30583330ab2142414f924b071d133e2f4827f196e329c31380770426003421886890ec5132e6748cbf19de1a5c04044c9855a112424dd121083510be13f8cb6867b321c6408c7b18f231dc6418c730bae1c241db82bf140509fe63e827f197d0cce0f88c9a855b141427d840325361002134c043154600c452741fd9d1209fc75441498936129c4d941318292033409891cd0bd2085c39b873306b9052613480cd026205242648033065a1d7415681fd07161ccc1a980811a22132c217923506663b143848ec886670cf49208e8d0d360cca265c93f029107f60668131029200cc8e682690992095c0fe42ada39a0bfc80a8043228a0a3e14791cc84d3033409891cd0bd21abc89b41498eba05220fec38b05590526264838b010209a489b80cd099605246d4869b1b59052606681310a7e052403b8269226e19ac0fd84c918f20e3439b87331ee60d748df82ad056208840e981fc899709a489b814900ee095c09882ac84d317a40a4c131019a4732098c733019a13241c69265016a137c26781e503d2162c32581ff0eba1cdc39891d70cd602042ee925109b6132c09880bd057e09a463c829b0532513c26c91cf04ea052426344df8992192c066893f0eba38ec33585dd09bd133e3af84ce89bf179426d44cf8eba13240f6864b019a38ec33585dd0bca136c267893f09bd133e928829b11960e3426744dfa4a202040f684d9071a131c7a384ce89b7) (ReplayFast.packedGroup 6 0x33a4676816b044b05bc01e826f13a505ae89080470846458c050864f0c85052e03d838b0eba17e40a5868f04fe194402392a104ae458c155414b8bf21d741128447095a3c7c0b5814a844b17e43ae857b082a114c36d8f5a840b0a6473841fd870e49ca076c0ed1df507a64fe8857095507760f7819e83a331ac0d4922c839f028c0508c6b03523e520e0c50706cd06860f78e44833b12fc6e24199a4c2298a035c3c7227e033405180c7009206640359066833707bc18e4199a27e0334223814a830f40741864185871a01ea0acc601260d053e01e809f04d1050e7b28fc9076a116c05192b6827b110c0248f9c825f09b4111826f0416072c1624117861e045c222412184be4a62071cf65092d03861a58496800b038400280e282231a4c75640ed9d5e0a346d740e998aa19c462640d98d7a131206bc287078e011c8e4839702b502f67558ef50d363be205cc1fd1b51004618880108167011c73d80c724920c3a046c047092101ee70a80b300f602f40228c69011a0e3c05c80b300f6034e05190fc817b02cc03d80a308460c7205cce1f15661ccc25e831101ad02366348e7b071d01ee059812f0262113c22484211c2a384c7038e291c4e25f473d8229071e01ec68d826304aa38ac70785d107b21a942fa83e30c3901ee1148e29070a00bc1ed808d1c1e015493b807a811b08a412b8e2b011a0a9471740b390c6326c64e8061033e02cc0988045022217a439b80770e660d2c97f838f0ee6102a059c061026201140888c9d033e17a4218800d015202b48df821325ca0a7c3af875d0e621f6c39b8071815a00342b080bd0136131426740619c5a38541468d66808b01840908039008a011c10080a1070e0092030c045007204c439983a108a2509c22785e900860e0c03884b10ec20182038c58500c101b6023916280c30184022803902621ccc1d08451284e010c036838b0262113c694406d8eba00e402280471cf617a4100838f094207b49ec858b096101966e68dc709ae36e2030c04500724484023916302620e84228843d12fa39ec10087310cea09cc0cd819d071603b2022c039074204c4399875f0e6e1d543ae80770166019426c808100da01147e491bf1afe003400780410132010c97f8c91017233ec2aa841505be16e47a58071039e095c15980d301b207940308f4481b3010c06c80e9027a00240d08a74827b29441bb866f14a90366021813d001203641bb413d83822ec2074c043195e007a038c077013201047a9829900e102e621a8468808b01b43ae873700720e8403284d9010202cc098873100ee1d7c399820105f6082416a838f017202f4022804301d205641d240e9808633ec2678415004a0b3c0f6807f030a0afc4b980bb00ea3ae42de84d71bd102f621c84410896008404d915281730e842c5850b0a8e010c6488f6b27a607b2036c7370072019426c80b302621984398875d0eaa1d7c0368f6508620e3c33a800d003602a48df82e327b216e4829944f0d1e162c28582b3080e07b2032c0b3007204c439980b9085e14fc33087310eba1d5439b875f06ba46fc05e8441089603a4090820105c616e409e81b100ca009209ec335023b069c0f640ed84aa0aaa074c42f0e6214fc09880390e661cdc1ae91bf017a112c2208439074202cc05c838d0ebe08040ee81f303da34dc8309152817301b41c740b380720e8405c803902621ccc39b83a1071603a48df875507120d7c398875f09b20dbc23b8347053a10649ec944f0cea142c2a3819b008602cc2208c9081d3003423b835c81731cdc01c81310e660d748df80b9017b01141478042817300e409887330e6e0e2c1ae91bf0eaa10bc29f835f0e6201dc3af8441089604841a480b906de06e405380b2817341849498f6a81670e7c4cc89af0cbe03a2038c0f7030901162bb84948073011401c804d8e6644fa01cc0450e660c74066838d071601143668201084201341e392a502f2028c0598351069e1aa45de81ad040a1d7401c85df031a10ac04085fd0bfe42f415988c7070e43f4206826701ea18e40f48fad00ea0024236832f09262dca01cc1ad078e028c1c681a521fa05fc2068071080a0f7c124896f16de3a942e88038816701341e38179254a0e3402282011f420c0c16d8204809b1ccc022c48d02620134266857701660e2c05c858b017a47342279427008a48b480391630abe436205ec0b301720e341c5848d02620134804857702861d7c10084d9033204f42739007023a140c0f180a9053203b487581d104ce0b7c31b84db108202f209ec4d9026215dc266844f08724a7439885608173050c3af81ed01671234098804d0aee13340a184b30172401c05984fd071e061c1a386d1289d02e6227819e816715dc273811d05fa3e4c0cf404d891a04c4059844f087a11440268043028612cc7d1835109b23274214856126de0f42059c19f009b050c3af848d026208041c684b3044a053c18992491a4210c409e804d06a20b5c05c8457025202042ff8267006602cc15c8f2e829f053c1a6801f803e2e1a112c19903d9085624582f6833304c426c8fa306a2028c21e84510b16158421490fd09a20c4c16f4187871e0d1c16e4143891a1cdc0a140b9816a09bc05c4143833247340a1815f86a2502c00d83ba8287123409884df0332473494e84dd0ebe08041d2844b289e)))) (q (q (q (ReplayFast.packedGroup 6 0x17403c866d0d7e4a6c12b92a11a863d9c6d58457020a3baa002c00706823bba001c0071dde017403c866d1ce23aac34e8027005200cc6a1937d09521f443e9882d107a000c770837b1dae098477a86bf00d20f7c4b784632506108420283a90b9e07a2001c00300f20a740368286800700cc6a18e710052001c7778eab0d3a01746e986d9131e190400180971d1600146d540339ce200a40138eab000e3bbc34e80790cda010494d825f1dea3b5c02f8ee10066374c157827100ad00ce019810a80bf0dec0314033812601e2014ceab000e3bbc03c81070202103c6d591631ba5009e75580071dde1a7402e80791ece3bac0138107020204246d58dd31a860ec406592af2542172c21083d300023bd2013c0791ece3bac0038eef1d561a7402e866d13be1afc1b5929b0426350c01383db07d5001e0198d431d56001c0818dab01fa374c0368078800f00bc02e833d005e27d475582bd005e001c35e805e800f3aac0038ed706f63b840198d431dea09b41518dd3066e3bac5768244800f00cc6a18eab00ba01e4336809104c2094c77a80bd1ce20bd49be84a91dd61f343e880310efe1e5c3bd811900d23f246d5842105ca0c1401483af018a37f41e980071ed6135409c409180ba00bc19e4033805e01e404882870066024e02091628067024403c93c1006639c2048c0791d5619b494d8ef5017a17cc048825f04aa3b5c73880931df62ab442e8f770f35024e03c804104e24a6c77a825f1dae095473880571ba602a402c80230be6472c8e48dfd05ca0c04765902f0f36334c3e687d3053a117c22e883f1dc21694166837b0b01015e2f9805d00f2080c6738ceb1516015c3e687cf0fa63ddc22e883d107e1f745568efb239647246fe82e506023b2c08a82cd05a2168c2d486c7076e4a0c2fb86730e160f0c0cb809310761e543eb8899052a469407c82c8812705c40b040918cda01e494d80bd1dea0104755805d0426083c2d785cb0bda3bec71680911ba603747388a8b076e1f4c0df883d01260f4c94140dd806601e2048c05900464bec14c829d02464bb202ec2291d56024402e80dd1a85017603c80911d5608a402e83b91ce208dc0a5405d81be3b5c0ca822900f202440238a011d5633a467681631dea08dc02e8e7082c708a403c92a10121037e755824d049608cc77a81631a85024675580df1a86024476b824d04663bd40b1c25d1ce1024603c80df1a8602446e98eab1b5603e44928dab1d5608a494c88bb1ece0ad46b7831f13fa195c01780be81bf3aac1148079049e08d477a8e710bc645cc10940918122350c7558229049e08d477a8e4f1ce1024603c822901be3aac0fd814f0122052e9508ef4812308a402092fb02c60164048853319d233b411b86071ce1037e03c8eab050e0a647388237029501e672f807901be05d40cc8d4300b244fc1148ce919da0c5c77a8231048e071c738419984823aaa0bac3c7227e05d44628d4282eb05d47388e2d00f20a1489f83c71d56037c72f8ce919da00b49be87cd28b243f43e28eeb1bfa506c2ed8efb040e0b941768ecb070e06640e980cd1baa2ef41a88f68833344fc939802f033612bc066417580f20a641e3412d8902411206fc0df0332350a06fceab00f20f1c1028079227e397c1208eef021200b41f583db220e3baa03cce5f227e3aac1e381991a8600b41208079000b3aac777869d1ba603f4051866d19d233b400281751dae037c73883eb0db20f7c1ed863d1dea3bac13d8355089a10ec27440df9d563bbc34e8dd308c203f433680df08f6033206fca392546276a002ceef0d3a118407e8053000901e66e98eab0332350c07e8e5f048200b4029913f078e028c096816d01be01e473887770f8a04f410c8eeb1dae176c10382f3043904b66e98eab0332350c07e8e5f048200b4029913f078e028c4cc813d1dd6176c19b8ef502ea3b5c10c8e7124ea0fac7cc87cd07a6201c87e8eeb1bfa04b44fe803b10ce108435e84c682eb05d410ed0fd1bf908667558dd30332350c89f83c7027a3bac19b8ef501fa397c120825b04321af44ef42198d2206148e341c784b23b5a0ccd13f02d700f40b7414ba5363bd208ccef505ea3bac22180691ecd037e11a80550c11037612782411dea4a8472f406980d23bd411482190bea0bd40fa826d1dd61f4c7b68fc9107a0f4c183861d0b9e3bea002c0790eea1dec7bb878110361f7c93f80050b4a0b247388365052e3b82031c233043900ce020837504aa16b4109402f8eaa00bc0668032805f00bc019c2871b561d7c755875d01020ae415f807b19d233b401982a1053619446e98e71012e015c93e87d10ef61e1c06f80dd08be071c34781ed0c02180c0b683cb126e350a019d13f1b561d7404080bd2536350c03182570065018e3ae80811d563be434e8eef057e1d7c03d838b0572061476b8e710566015419287d10ef60ebc17483d302da13cc262402f9d561d7404082b900f60e2c0c28ed706f200bc77c869d1dde110c775814b2242028c46280391cbe046487e8d431a4e176c1038dfd0f8e05d4031414b878e01b4158402f88423aac3ae8081057201ec1c5814b1dea1a94777844708860e1c775816b08e2374c1129121055631b412a8d4317e60f740178198844b3aac3ae808105720afc0c2822482d73aac3ae8081057e01ec1c582b9030a) (ReplayFast.packedGroup 6 0x14945ed4051835600244108fdd0e2a2a32015c08f001e002c3aa802100f60144034802b023901a6007808f0eaa1d7404080211b024484034814680a3012c0284097804201dc105800f0eaa017c75080330012415c5e187170e4607844288223108e2f140c7823a811f017c01983930042002c8e58ea100f6025c13d940b0b6e16fc0949247011d025e02f8033072601ec051808f805e3fcc1468da2801f002c0078ada80a30bc495b400f801e2b443aa875d010201ec570805103ca2b7c5248413028d01464d78f971579003e568802100961d543ae808100f6017c750803301b60794570871d15be29240a391e31e16211c7f287050e7a0bbc56b400b8eaa1d74040802100ee017c7508033030a003c028800b01662b4406d8ac50412025c04780431e22211c7f28adf15c21c7438290f1021a2b5a059c0090ad215e404b8fc91b622e2c6bf802f0a56035c7e086d50cb6050c2c78ba280170144010807b001e017c005802b00121c540f640978de20c3a005c75515c22b4401983931eca01dc0c280970166448400540b384120ed456780e71591025e2b187351e120c3c567400b8066336456883931eca1d74040807b030a025c8e4872f075a1584056800a812f0c3c562400b99b20e4c7e8940b01c64adc059905703a6010c2b285151e12002a028cadb0eaa00cc0c2805f00a20c3c39a872f012e0a1c1d68f65017a09ec05685610b16360466c40bd80be06143aa8051061e008403b8209012e0a1c7b283ad0e5e1cd4375875d01023a8401985b70ca202f40548703011e36041ac8cd90b5615840dc811f238a33fc8ad8da3018603a477140bd850e194475080b31b0240bc13c83d5056502ce1ac812b0565025e01091210e5e1cd43aa803300be106c1c98d810b160c22010c185001e017c1e3913f254a00e47b280b11f42194c048830b0eaa059c56280e50042068c4108b8a81230f1c069913e801f017c0c2800f078e44fc01c80d305cd003e0c2802f05ca3f240078217239216c404885c305c235dc00d828727c6033c049c18b0766010a048c2e5001e085c2d791c901223e849f1841705023a041758e7e812336cc076841705d60a346cc400f85ca0034007804700960a1c6d9827b0b7e0b8463f828d0505018e399901c80bf04c42bd873100be00747d184311eca137494e80d080bf0614399807b028a02040228033026219a402f806303ca024403d81e50b1601148c280b3099a0232048c6591a2202440158ad1073200ac0a38adf057e129c74d870906d902460a38adb00d34be4841406380be1cc439980450066061403181310af619a419a9185061e335c66c922c80c71ccc3aa81311b02036c0048063149646fa031c755023a01ea02fc1850e6605143aa80810e620114019807b026215ec2188f65001a006c05691bf0cea0c3c02f8063034e36040a6802102661104670848f249d018e218800d0b16043ca27405f99ae3364a2740578af61ce409480450da500ce1c5807a803b018c0084019830a01140b24011a39a006403483c70e621ccc3348661006615ec3b1823f035207447ca8011039a06841c384911c8a07540e981f11a32030474f4019878e00648e6875300d215ec1e38731003a02042138733006608fc21e844f1baa01e402b81a91f2a02947d4817f1c9234d472281d3012200c444d805f13e902460ea81c31d45015e916805703ce289200ec3c70cd201a4019823f239a00740d484b0803b0f1c8e68091003a1cc43998033047e15ec2ac922d06220cac1a4838724e60ac2048d1cd003a07f40d48033047e0f1c21e87311baa1d4c03486610d1e1814399857b0ac20294916831103720d24155401d81220f1c39887330cd2198403480330af61a2c8e68dd5003a3d3407581a903a23cac00881c50d9206e200ec23f0e6237543a987330cc215ec27f850f0a1a14140bb80a5245a0c440dc82d70039024625783c70e6219a40348033047e15eca1a93c72376318c2cd850f0a0a0f3c23a930d01d6024478a8361045e1a640404091847e375491681b90d920072034c667078d00ce01980630af60f1c33387330e6201a404884270101024672684cb1db501e6656876280d307448e640198b3a0062032c3cf0c6900ce0318065088a00cc3b1406580c600cc2c6845480c70f1c2bd87330e6247340e790fd0225017e07f806480671d540198753034100ce0d483c70b121c7c8e68f95035e10f42bd80ef03a21d4c01987331d990046100801080bb2f1c5e98bcb0b062f5202bcf6126824dba019c47f0ae200ac5cd402983821582001c12304590006017862b00063be46748ea11d5600bc01480330d6a00046e980fd01f2350c7168dab007a015c0ed8ef5032207c40f78ed70306064c1268081058e0ccc045807f098a07243a683aa80af3aac0008dd301f236ac07e816b1a8500060018ef9054200a40018ef900661ad48f6828708863bac1538e71013e3aac1548471098a0f4c210802f1d42015c77a83290ba208dc6a18001029e334c1638169035e47949bd808b0665015e01480031df200cc35a91ed086e111c23884c5005e33a467685f907de0fe471681ef03a6075c3a38f4a804f011c0134033825a00a67558eef020e36ac0808dd30212350c7508dd5029d009e15083c6800f1cbc002c0a502fd000e00180051d55000e00180071dde)) (q (ReplayFast.packedGroup 6 0x47e13b8286823300e41498113050e02a41ca827b0102120401c82bf1c2a4b1426180cf17fe018a089c03905260e5408991cd0c960a64115802f01322dac233866a822700e405e8113022b32fc0818c7c822700e41ca85e9017a120414981130a7e045433587371ee6046443f92c5023b074c01541198072040c6b381d30b3a00aa08ac6bb0729044e01c8395021b1aec71d40bd872a34d4686810d05760afc05d80010d7602f206fc0df1be5043e000840d0502491c69840df8122033423784bb0002019c1458281021e037a062c0c51d5a1a8477b40d79a6a035c754410f821e4484698410fa2423a241ee8e84820f34d41408d3081ff03fc35d8001021e019c08680390d76000400783dd0226040c0308da50b3a041a089cea50eb6041a087c001001e173434883d30072042c2fa861d10ba3ddc0fa810d9a6a0a34686410b9a5a399c0818d7a820f44fc7b38fc904da0cc4082c06300c1040694e856081ff024401c8345072a439c00f809081cb0c5418980e4808717ec2fe83cb0085037e20681a507ba396206bc3dd1d49031634b86931d51030e4a280d68183037c06180c1094e031202ec52f08010026004805c80f3002403c40fb8012066a07cc00903b903c6004937e81df00241df40eb801205ea074c009059502fe00480be81cf002410f40e580120e9a071c0090789037e004839a81bb00248e340db8012060206cc00902e5035e0048bcc81a7002445140d180124a22067c00903dd032e00481ea818b002461840c3801230ba060c009142d02f60048ae68167002419c4099908209ac017404f85ae0d6a00fc667003e157c03a8483227e12ec0278fc880eb007c0509072803f199c00480bd003e12ec04c80b3087e027465484330ac23dac2f78fc90d7a1ad414381fb03c21cbc7998157044613ac1368e65060a402a027d0571ed5007e00480990eb6007c03d8099091202f47e4804f03f602cc3ad906719fe415c18391cb08323dac14893d3001207c403a8e22817b026489f40b381323d9c0598441227d02ce04c8f6701664a7489f84dd089502ce04c8667091102660598f670bde07ec04c80bd0c4a078205ec0b30bde07ec04c844f08861afc33f81e08167026422783c70146055a04cc44f013205e404ec4cd01363daa04cc43b089a158404bc0091951024e36586d1061d02461fd840500cd023e045806680f7002429b4077801229fa03ac00906460f5a025c001009636ca034c00908e6077a033c57300122f1a031c00903e1016e7538d3507b63a9201ec03d008244fa02cc54f0366513a022d13f1f420f1a01cc0090c5500ce00483e7093a1a1a017c00901390066004876280230044004804d00323d9c2f6821100de15ec399845b0ec605f47b2401980320042015c00903de218a00cc735001200643788209060e32a42f6806f0e661cbc3b1826502fa3d942b0845b08b202b41de83f107e609b41108025035e007e0f78060803300242f6806f002200642bb8c090a021ccc3b186e908ca050a00ccfc9002215ec2f6873308b6050c37a80090d9a1d8c1b98ffa80231ccc143400b801207ec0ff8010801300240c2807b006600e4015875f00164de41a98ffb0e4a47a40569215005e04c432580630e660064022801f09c6049c491813f088203c410a9230808b1d7c0c2800b001200e401991e906a602b487e802f0032018c8248733284e007a017c07b0ebe002c0048039006647a490a8353015a061489f816f019a43f437d802e80870ffc02d402f86160b9c00f402b87fa061c399809080433d9c45d8701063d002603b803300121d7c00540098042082c004804703f6458c89082270396088c15540218012011c7e491871aea448421180cd27c611ac04940098ebe002c0178077065a01ec019875d00560d4c8f487251b1e0114004820903f607cc040904923f609dc11082b303da26bc02c831b1e660afc09780750086183403386ab0cb2008439c80d90c4e0b0a033c871200a3c4456d4045841207ec02281f2801300bc03b820903f6002c015803323d207cc1a9875d065a01ec00480458542019c90a4009805e01dc10481fb001600ac01991e903e608843aa875d0e4a02046c7807b23f60acc0f6831b1e6600240228b6718090116004804502ba364a022c00925f100ae017800b00ee082410582ff0e4a0c04022802a805f3f24017930900d21ccc6bf4069805e46fc00681310cc2002c034804506d101a603b802f2612051402281a30132020404b801e805f002c3928fc9050e061403d80690a9e068c2ae834f1b92116c3ae8081011e025c017865b1701025e0218c7f057e054c82789ae811f1c5490a406980161c947e4803306ae3dbc796857900864ea418f405f851a000202bc70901f501460008de10502379a025c709001d00d60008021806a369a007cda9051a3aa2005c02100be01dc00588591ec6400c1058209001e44840af802ba0ae1ce40218e3d063d003e010807700163d8c104805f050e458c019820b10b21d5475082ab0562088c0ac81e100ae0332005c75d0042017c01981850016012c8e5802b050e458c00780511786025c06b4051983e056c09582aa801f01ec010800b0096017c015828722c602c4047800f2396205c0928755006606ec3d78fc50f4621240288d8103ca473c0f180cd26de05548048141028e) (ReplayFast.packedGroup 6 0xe4040807b094a185c033802f0e4e022c0654043a46249448e6929d09ba01641a1808108961294033805d209612da019c03f001600ec91891cd0c9601bc02180330cd200640e680c28067035406480f3006500fe005803b239a008413a929d09ba1c94333875b008601641b8847d081100ee35d800b239a008401d803f0986010c1b880f300d1010e00580f8807f002c048403b803a002c92884dd086a3ea407c84b900b50076005800f0042177494d84dd253a4734325803b0d7219ac21a801d04ea0d2c7d480f9001e12bc3a98cd320fe41e201dc6b70016003c94d804d003a1c94005800f2536473432585dd0cd648c494e84dd007603e402c8f2b009500ee00e800b001e4a6c8e6864b0bba19ac9188039010212940338727007600fc043808901ca02cc05a403b8e4a002c007929b239a09d494e84dd00de00ec0948c670116020c065802505b20df201dc62700850076005800f25364a7426e80210075002e00788c5001e00e401080cd0016199c00e8449089e10f404b808d2536141404d8a2708f2019c04982bb01d6337a049c5590aae330c66383d907d102462ce819e810b018c431407d8b3a218a03bc59d00c101ae13a806b0049008e32580a900460a746c7827a809307cc7b9804880e7369472c82891d4901163ad8044805317a43258e3b015e1abc014406d8a5604ca035c09709a606d40708d8e80d3162c0698069079a142482e405f8602472202dc067008b0114040404b81ce0202019c5b5197a475c1e4802107ea11e489b8fa50d1a156c2f385e500ba03a2018cda500be3a92016cea900be36a2010c7370af215ec0189145009612042ba854d0072033402a8067020a0a1c39a853300424a6c2f180f707ca018420180cf079200b41e080f1090e0c7a010c03900aa019c0668481228a041429984050802022c1e4802f00660f0403d8021064236ca02ac4a30932036a018c737009615d42bd8735007201ac060839d010200c40a480da8097012c0588737227e15e42bd914500961cdc2ba800f0e6a014e058922f12820c7c0718060809715ec06680390aea15ec39b8035020a012c2638d8901ba022c007404b8e6e1cd407686bd00f644fc6c482b7005e003c12f804a809f0bec1828d85026e354a024c1c50396013a023c49f09262f8a022c61500f5000e04280028077473489f8731289d00b60ec91d2804f185c03d400f801e009c016844f019900b6013802d01221adc0078039005a0d1404880270bba00ec6f98cc1197e385425881d3019d00ee007802d01220e1c01385dd00720d1404f8585006e016c65f8e1500ce4c9c25881d301e900de6f98038805b009c237800e804f009c007806d0059009e0228047001e00b404b803b006e07e406b8067004e00e400083810092111c25684bb0972108c077806301420294034853301021d249388f4b01890126066800e808f009c576800e808b003c0168097007600dc0fc80270072037ca2c8443027a067407e810e807700b424d800e806f003c0168047004e00e475080cd084644848b184210886111c05280372542178c01d862703c100ee000800f004e110c0838039033a03f475285d3072239dc31f81f7005a108401b8a331c3a399c35e82390bc6014c750803b01260834157403b8bc6472c17f8eaf1d261b1410d87cd101e17c43184037801e037c156402d804e00e400783c7027a00b415f80df0d7a0202016c3c7001e011414d8ead004e04f47528e4d0146103400090fd0532379c6e28053005a035c0d28243006e0b02016c00f070e01140168229196100b6013800f019a1af402285ff081a0f1c14c8dc500a6028c87e8de70842000472685d5005a04f4752802f04b6310c17993ab00fa1f241e9880b00763c7c9584045801e009c1e3813d1c9a028c2068039000208ac733804500ce01cc06b80cd018e43f401784471bce026403b804900aa4eac2df86c10d9a1f0c7d08e930fc20cec169407790ce3f7c031831c80ab399c2ef8de700921bd402a8f83006201da04ccde71c9a01ac26484e725620be444d80559bce393401683c700024eac3e187c71eee1e6409d813525623a4c2ef86cd031a4a3475640498bbe393417282ed232e3a4a022c3d30456000472685d5081a00b40078027078e04f475280a302f23a84066904d21fa026401784211f5a12e43168627074603ec05e880b1f521f24022820705ca47e2013c0390002003c1a2809f00aa108c8b18411081a012401381091d4a3ab42128299100a08ac6b68e6680ab040c1e9800f00720d1404f80011d4e34fc0d682b7050243f47438df905423bc414c8e6f00aa4df43e887d30ef620f458a82c11da638747764103801e00e41a2809f00ce040c21181ac8207040c01c800f068a027c08484230819040e01c8345001e441c02d40ff857e129475340bd83c2419204ac097289d003e01c839501fe003c35d8435017a04541498103012a14fc4318731023a0e9204ac64b0152025413d41038902167496281031acd025601c8fa9019e020415f8e14801f00e41ca80610b3a0a4c14380a901fe0a6400780110af6025207fc11900720a4c08982870532003e0858001017a0e5435e80ff047a003a08cc0390526044c1ca8119023e0a1c14e80bb0ea6130c07980bf819e018205dc03901020afc6c48ea3017602fc91a83630311))) (q (q (ReplayFast.packedGroup 5 0x2401e8021078e106c94d8005012e0334063807b00ea106447980a528461cbc12f815a800b002420d800f00420344003871f0009001e00483c7001e0064003825f124a0f8417d8f6701ba22ec9f18f9f1d4a014426b889b10b63a4a003c0d100f6003c00483c72536106c010800702b5002600480150022192c13d80ad001a3d9400e800b00de003c0108731004617a41098095012e005c2838ca70cce0194038402389ba040200bc0ad001a084c12a80970051002600a80110c9609ec054800d1eca0074005800f00421614398875b0ea6513c283850509ba329c04e93f10bd2084c090809b1c76482c267829f010216747128037001100560058015098247342f4800f0082084c00b86670eb600e402a808f0109005e399800b239a17a40078121003a02e4688803700f61c2474c4015801647342f4800f024201041098e1b085e14fc0378021002a1cc439986bb002e046c012807f00fa021200bcf73074a38e200ac7310016007405c842f0a7e1aec00a8441074a06c401581bd00b5005635d800b239a17a4007804104260954217853f00420cfc71c8f73014e0aba008c00b00de003c0108725006601042f480970046004400a8275085e0d6c844841d00be4ddc3354011801e00cc70d8041001601bc2f48213000600ec011810d007e003c0198e1b00821c94005806f0bd2084c001803b0026032c64d8023012e04840108667088210d4008817d00d602dc1878079002d00fe007800b00de00cc70d85e90082084c00187250076004c0658023003a01ec01f8667097200dc04080670c2a386201fc0330eb638ea01dc023001e00cc70d80970bd20104109801d001601bc010842f017202143ad804500ce12e40418cbd0091008e01985e9001e01041098e1b001601bc01d80230eb600fc0018084807f008c00587331a22003c00e80b9085e00cc2f4809702421c9401c8021036e1584055805700f5008e13a803b004600cc2f4800f0082084c70d8725001601bc0019119002600e406c839e80471974333800f0066386c2f4804104261c94005806f0042020c035802304ea12d420f403b801e00cc70d85e90082084c392800b007200ec01f80670116020c031808500460e7a01fc08101fe00e201dc03b001e00cc70d85e90082084c392803f0e4e022c00980ca807f00dc00e803900ce016c75d84a5010100ee00780331c36025c2f4804104260074005806f004238ec65e842f01720124041805a80671c9400e800b00724734928864b007648c401f8033008619ac2f385e500e632b41ec80670bd6011c04040438042002c0198753007600fc918801d24a21c9400780390086) (ReplayFast.packedGroup 3 0x1c036808b020a1d6c8c98081008e01dc01a40078012001489f800f000204846d9803d042e025c109929b005a09941438ea10042019c022810500fe01ec38480ed0e5e472c02f842d00064a9c81780be800300240028287227e003c01085ed0e72055c00090130e2a13aa000c009000a0a1c010913f0bda1ce40ab8031001e4a6c01680390002082c01786cf056e05b4076800701021d6c029807b1b221c240278db2800f00bc0048005001e44fc94d8027005900060048005050e008439c815700361c7c796800f227e4a6c016803d07c2252c0a88117000202ec04086a1053e0442002c005014605fc0074005801e)) (q (ReplayFast.packedGroup 2 0x4846d98fc9012e4a6c0168265050e00f47508021020a1d4c0228037010201ec033870909721c9c1fb83ed06fe122434a80cb0dd610b49f58318800300240028287227e003c01e8ea100420004242845b22d21ce47b291c90bda004c109800301960182000c00f0012001489f929b007a00e401080010426) (q (ReplayFast.packedGroup 1 0xb400085ef1f9204846d980070006451403d86f10e1203b2003c009000a44fc0008f670bde003c01e8715064d000e000801f0012001489f800f0bde) (ReplayFast.packedGroup 0 0x1e0024002913f2536)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28588 : (runProg 6 (evenMask 217) (s28588,get4 s28588 0) p28588).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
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
  have Z2071 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6629 := (m.poolC false [33, 39] [40] 0 0 (by decide))
  have Z6653 := (m.poolC false [39, 51] [40] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h16 h22 h27 h30 h64 h72 h78 h87 h88 h91 h94 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s28588 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3619,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4845 u27 27) u72 72) u91 91),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1884,(R (R Z5698 u27 27) u91 91),Z1884,Z1884⟩,⟨(R u113 Z2612 113),Z7288,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z176,Z3861,Z176,Z176⟩,⟨(R u22 Z1099 22),(R (R Z4993 u27 27) u91 91),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z2049,Z6074,Z2049,Z2049⟩,⟨(R u87 Z2823 87),(R (R Z7588 u30 30) u94 94),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z363,(R (R Z4265 u27 27) u91 91),Z363,Z363⟩,⟨Z1342,(R (R Z5235 u27 27) u91 91),Z1342,Z1342⟩,⟨(R u107 Z2229 107),Z6677,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3042 107),Z7812,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z592,Z4675,Z592,Z592⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z5590 u27 27) u91 91),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z6962 u30 30) u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3677,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 Z968 87),(R Z4867 u72 72),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1943,(R Z5747 u124 124),Z1943,Z1943⟩,⟨Z2654,(R Z7347 u16 16),Z2654,Z2654⟩⟩,⟨⟨(R u65 Z225 65),(R Z3988 u72 72),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1190 87),Z5014,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2066,(R Z6276 u16 16),Z2066,Z2066⟩,⟨Z2853,(R Z7650 u88 88),Z2853,Z2853⟩⟩,⟨⟨(R u65 Z449 65),Z4452,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1431,(R Z5265 u124 124),Z1431,Z1431⟩,⟨(R u43 Z2249 43),(R Z6781 u88 88),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨Z617,(R Z4743 u72 72),Z617,Z617⟩,⟨Z1743,Z5616,Z1743,Z1743⟩,⟨(R u49 Z2490 49),Z6999,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3733,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1001,(R Z4897 u72 72),Z1001,Z1001⟩,⟨Z1981,Z5791,Z1981,Z1981⟩,⟨(R u49 Z2694 49),(R (R Z7402 u30 30) u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u22 Z264 22),(R (R Z4076 u27 27) u91 91),(R u22 Z264 22),(R u22 Z264 22)⟩,⟨Z1218,(R Z5078 u78 78),Z1218,Z1218⟩,⟨(R Z2097 u72 72),(R (R (R Z6460 u30 30) u88 88) u94 94),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2893,(R Z7680 u88 88),Z2893,Z2893⟩⟩,⟨⟨Z495,(R (R Z4498 u27 27) u91 91),Z495,Z495⟩,⟨(R Z1490 u30 30),(R (R Z5340 u27 27) u91 91),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2310 45),(R (R Z6851 u30 30) u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3235 u64 64)⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R (R Z4772 u27 27) u72 72) u91 91),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1784,(R (R Z5659 u27 27) u91 91),Z1784,Z1784⟩,⟨(R u113 Z2516 113),(R (R Z7098 u30 30) u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3799,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1030,(R Z4934 u124 124),Z1030,Z1030⟩,⟨Z2006,(R Z5863 u124 124),Z2006,Z2006⟩,⟨(R u126 Z2768 126),(R (R Z7458 u30 30) u94 94),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R Z324 u23 23),(R Z4156 u78 78),(R Z324 u23 23),(R Z324 u23 23)⟩,⟨Z1305,(R (R (R Z5137 u27 27) u78 78) u91 91),Z1305,Z1305⟩,⟨Z2203,(R (R Z6580 u30 30) u94 94),Z2203,Z2203⟩,⟨Z2966,(R (R Z7772 u30 30) u94 94),Z2966,Z2966⟩⟩,⟨⟨(R Z533 u27 27),(R Z4541 u124 124),(R Z533 u27 27),(R Z533 u27 27)⟩,⟨Z1575,Z5376,Z1575,Z1575⟩,⟨(R u109 Z2328 109),(R Z6919 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u128 Z3310 128)⟩,⟨⟨Z775,(R (R Z4796 u72 72) u124 124),Z775,Z775⟩,⟨Z1858,(R (R Z5679 u27 27) u91 91),Z1858,Z1858⟩,⟨(R u113 Z2551 113),(R (R Z7218 u30 30) u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3637,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z923,(R Z4850 u72 72),Z923,Z923⟩,⟨Z1888,(R (R Z5704 u27 27) u91 91),Z1888,Z1888⟩,⟨(R u113 Z2617 113),(R Z7301 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z183,Z3866,Z183,Z183⟩,⟨(R u22 Z1107 22),(R (R Z4997 u27 27) u91 91),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z2054,(R (R Z6134 u30 30) u94 94),Z2054,Z2054⟩,⟨(R u87 Z2831 87),(R (R Z7600 u30 30) u94 94),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z372,Z4296,Z372,Z372⟩,⟨Z1353,(R (R Z5248 u27 27) u91 91),Z1353,Z1353⟩,⟨(R u107 Z2234 107),Z6717,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3067⟩,⟨⟨Z603,Z4708,Z603,Z603⟩,⟨(R u128 Z1658 128),(R (R Z5594 u27 27) u91 91),(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R (R Z6973 u30 30) u88 88) u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3684,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z989,(R (R Z4873 u72 72) u124 124),Z989,Z989⟩,⟨Z1962,Z5757,Z1962,Z1962⟩,⟨Z2666,(R (R (R Z7364 u16 16) u30 30) u94 94),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4004 u27 27) u72 72) u91 91),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1194 87),Z5020,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2071,Z6312,Z2071,Z2071⟩,⟨(R Z2865 u64 64),(R (R (R Z7655 u30 30) u88 88) u94 94),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z471,(R (R Z4470 u27 27) u91 91),Z471,Z471⟩,⟨(R Z1435 u27 27),Z5270,(R Z1435 u27 27),(R Z1435 u27 27)⟩,⟨(R u107 Z2269 107),(R Z6794 u88 88),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u45 Z627 45),(R (R Z4748 u72 72) u124 124),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1768,(R Z5629 u124 124),Z1768,Z1768⟩,⟨(R u49 Z2499 49),(R (R Z7004 u30 30) u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3759,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1005,(R (R (R Z4909 u27 27) u78 78) u91 91),Z1005,Z1005⟩,⟨Z1985,Z5802,Z1985,Z1985⟩,⟨(R u113 Z2713 113),Z7419,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z4100,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R Z1226 u23 23),(R Z5119 u78 78),(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6474 u88 88),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2921 113),(R (R Z7700 u30 30) u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z505,(R (R (R Z4502 u27 27) u91 91) u124 124),Z505,Z505⟩,⟨Z1504,(R (R Z5353 u27 27) u91 91),Z1504,Z1504⟩,⟨(R u109 Z2314 109),(R Z6885 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u128 Z3241 128)⟩,⟨⟨Z741,(R Z4776 u72 72),Z741,Z741⟩,⟨(R u107 Z1815 107),(R (R Z5664 u27 27) u91 91),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2521 113),(R Z7112 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3495⟩⟩,⟨⟨⟨Z141,Z3825,Z141,Z141⟩,⟨(R Z1037 u88 88),Z4942,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2020,Z5976,Z2020,Z2020⟩,⟨(R u126 Z2777 126),(R Z7507 u88 88),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z341,(R Z4172 u78 78),Z341,Z341⟩,⟨Z1310,(R Z5166 u78 78),Z1310,Z1310⟩,⟨(R u43 Z2212 43),(R (R Z6586 u30 30) u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u126 Z2978 126),(R (R Z7777 u30 30) u94 94),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u107 Z551 107),Z4572,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R Z1593 u23 23) u27 27),Z5383,(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨(R u45 Z2333 45),(R Z6925 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3321⟩,⟨⟨Z813,(R Z4829 u72 72),Z813,Z813⟩,⟨Z1863,(R (R Z5683 u27 27) u91 91),Z1863,Z1863⟩,⟨(R u113 Z2555 113),(R Z7232 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3653,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z931 u86 86),(R Z4855 u72 72),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R u45 Z1905 45),Z5717,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2639,(R (R Z7320 u16 16) u88 88),Z2639,Z2639⟩⟩,⟨⟨(R Z190 u72 72),Z3881,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u22 Z1118 22),Z5002,(R u22 Z1118 22),(R u22 Z1118 22)⟩,⟨Z2058,(R (R Z6200 u30 30) u94 94),Z2058,Z2058⟩,⟨Z2840,(R Z7633 u88 88),Z2840,Z2840⟩⟩,⟨⟨(R Z378 u16 16),Z4312,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1358 u94 94),(R (R Z5252 u27 27) u91 91),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u107 Z2240 107),Z6726,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R Z3075 u64 64)⟩,⟨⟨Z608,(R (R Z4733 u72 72) u78 78),Z608,Z608⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5601,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2457 u16 16),(R Z6978 u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3397⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3707,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z993,(R Z4879 u72 72),Z993,Z993⟩,⟨Z1969,Z5764,Z1969,Z1969⟩,⟨(R Z2675 u124 124),(R (R (R Z7368 u16 16) u30 30) u94 94),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z247,(R Z4022 u72 72),Z247,Z247⟩,⟨(R (R u87 Z1198 87) u88 88),Z5038,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2078,(R Z6356 u88 88),Z2078,Z2078⟩,⟨Z2869,(R Z7661 u88 88),Z2869,Z2869⟩⟩,⟨⟨Z477,(R (R Z4476 u27 27) u91 91),Z477,Z477⟩,⟨Z1453,Z5284,Z1453,Z1453⟩,⟨(R u107 Z2275 107),(R (R Z6809 u30 30) u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u128 (R u126 Z3186 126) 128)⟩,⟨⟨(R u109 Z659 109),(R (R Z4758 u72 72) u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1772,(R Z5644 u124 124),Z1772,Z1772⟩,⟨(R u113 Z2508 113),Z7010,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3455⟩⟩,⟨⟨⟨Z87,Z3763,Z87,Z87⟩,⟨Z1009,(R Z4916 u78 78),Z1009,Z1009⟩,⟨Z1989,Z5828,Z1989,Z1989⟩,⟨(R u113 Z2720 113),(R Z7430 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u86 86),(R Z4111 u124 124),(R (R (R Z299 u72 72) u78 78) u86 86),(R (R (R Z299 u72 72) u78 78) u86 86)⟩,⟨(R Z1278 u27 27),(R (R (R Z5127 u27 27) u78 78) u91 91),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6534 u30 30) u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2937 113),(R (R Z7733 u30 30) u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4510 u27 27) u91 91),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1510,(R (R Z5358 u27 27) u91 91),Z1510,Z1510⟩,⟨(R u109 Z2320 109),Z6895,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u128 (R u126 Z3292 126) 128)⟩,⟨⟨(R Z749 u16 16),(R (R Z4781 u72 72) u124 124),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u107 Z1828 107),(R (R Z5668 u27 27) u91 91),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2525 49),(R (R Z7139 u30 30) u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3505⟩⟩,⟨⟨⟨Z158,Z3831,Z158,Z158⟩,⟨Z1042,Z4983,Z1042,Z1042⟩,⟨Z2032,Z6014,Z2032,Z2032⟩,⟨Z2795,(R (R Z7535 u30 30) u94 94),Z2795,Z2795⟩⟩,⟨⟨(R u87 Z345 87),(R (R Z4205 u27 27) u91 91),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1317,(R Z5172 u78 78),Z1317,Z1317⟩,⟨(R u43 Z2221 43),(R (R Z6592 u30 30) u94 94),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u126 Z2991 126),(R (R Z7784 u30 30) u94 94),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨Z568,Z4604,Z568,Z568⟩,⟨(R u87 Z1612 87),(R Z5387 u124 124),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2356 109),(R Z6934 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3327⟩,⟨⟨(R (R Z829 u72 72) u78 78),(R Z4837 u72 72),(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨Z1875,(R (R Z5688 u27 27) u91 91),Z1875,Z1875⟩,⟨Z2575,Z7244,Z2575,Z2575⟩,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3665,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z936,(R Z4861 u72 72),Z936,Z936⟩,⟨(R u109 Z1925 109),Z5734,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2648,(R (R Z7338 u16 16) u88 88),Z2648,Z2648⟩⟩,⟨⟨(R u1 Z201 1),Z3885,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u87 Z1186 87),Z5008,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2062,(R (R Z6248 u16 16) u88 88),Z2062,Z2062⟩,⟨Z2846,(R (R (R Z7643 u30 30) u88 88) u94 94),Z2846,Z2846⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4424 u27 27) u91 91),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1426,(R (R Z5257 u27 27) u91 91),Z1426,Z1426⟩,⟨(R u43 Z2245 43),(R (R Z6767 u16 16) u88 88),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u45 Z3117 45)⟩,⟨⟨Z613,(R (R (R Z4739 u27 27) u72 72) u91 91),Z613,Z613⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5610,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u128 Z2478 128),(R (R Z6983 u30 30) u94 94),(R u128 Z2478 128),(R u128 Z2478 128)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3715,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z997,(R Z4885 u72 72),Z997,Z997⟩,⟨Z1975,Z5770,Z1975,Z1975⟩,⟨(R Z2679 u124 124),(R Z7389 u16 16),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z258,(R Z4046 u72 72),Z258,Z258⟩,⟨(R u22 Z1214 22),Z5053,(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2086,(R (R Z6416 u30 30) u94 94),Z2086,Z2086⟩,⟨Z2878,(R Z7667 u88 88),Z2878,Z2878⟩⟩,⟨⟨Z484,(R (R Z4492 u27 27) u91 91),Z484,Z484⟩,⟨(R (R Z1464 u91 91) u124 124),Z5302,(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R u45 Z2301 45),(R (R Z6839 u30 30) u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u126 (R Z3209 u94 94) 126)⟩,⟨⟨(R Z665 u78 78),(R (R Z4764 u72 72) u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1779,(R (R Z5655 u27 27) u91 91),Z1779,Z1779⟩,⟨(R u113 Z2512 113),(R Z7041 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3769,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1023,(R (R Z4925 u27 27) u91 91),Z1023,Z1023⟩,⟨Z1993,Z5843,Z1993,Z1993⟩,⟨Z2734,(R (R Z7454 u30 30) u94 94),Z2734,Z2734⟩⟩,⟨⟨Z305,(R (R (R Z4142 u27 27) u78 78) u91 91),Z305,Z305⟩,⟨Z1299,(R (R (R Z5132 u27 27) u78 78) u91 91),Z1299,Z1299⟩,⟨Z2176,(R (R Z6572 u30 30) u94 94),Z2176,Z2176⟩,⟨Z2950,(R (R Z7739 u30 30) u94 94),Z2950,Z2950⟩⟩,⟨⟨(R u43 Z519 43),Z4520,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1516 u94 94),Z5366,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2324 109),(R (R Z6908 u30 30) u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u128 Z3300 128)⟩,⟨⟨Z758,(R Z4791 u72 72),Z758,Z758⟩,⟨Z1849,(R (R Z5674 u27 27) u91 91),Z1849,Z1849⟩,⟨(R u49 Z2531 49),(R (R Z7176 u16 16) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3528⟩⟩,⟨⟨⟨Z162,Z3854,Z162,Z162⟩,⟨(R u87 Z1084 87),(R Z4988 u124 124),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z2044,(R Z6054 u88 88),Z2044,Z2044⟩,⟨(R Z2812 u23 23),(R Z7573 u88 88),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨Z356,Z4216,Z356,Z356⟩,⟨Z1327,(R (R Z5184 u78 78) u124 124),Z1327,Z1327⟩,⟨(R u43 Z2225 43),Z6629,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u43 Z3005 43),(R (R Z7791 u30 30) u94 94),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z587 u16 16),Z4632,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1625,(R Z5409 u124 124),Z1625,Z1625⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z6947 u88 88),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3353⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4841 u27 27) u72 72) u91 91),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1880,(R (R Z5693 u27 27) u91 91),Z1880,Z1880⟩,⟨(R u113 Z2602 113),(R (R Z7259 u30 30) u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3620,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z883,(R (R (R (R Z4846 u27 27) u72 72) u91 91) u124 124),Z883,Z883⟩,⟨Z1885,(R (R (R Z5699 u27 27) u91 91) u124 124),Z1885,Z1885⟩,⟨(R u113 Z2613 113),(R Z7294 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z177,Z3862,Z177,Z177⟩,⟨(R u22 Z1101 22),(R (R Z4994 u27 27) u91 91),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2051,Z6082,Z2051,Z2051⟩,⟨(R u87 Z2828 87),(R (R Z7597 u30 30) u94 94),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z365,(R (R Z4267 u27 27) u91 91),Z365,Z365⟩,⟨Z1343,Z5237,Z1343,Z1343⟩,⟨(R u107 Z2230 107),Z6690,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z3047 u91 91) u124 124),Z7818,(R (R Z3047 u91 91) u124 124),(R (R Z3047 u91 91) u124 124)⟩⟩,⟨⟨Z596,Z4680,Z596,Z596⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5591 u27 27) u91 91),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6967,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3680,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z969 87),(R Z4868 u72 72),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1950,Z5753,Z1950,Z1950⟩,⟨Z2660,(R (R (R Z7353 u16 16) u30 30) u94 94),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z226 65),(R Z4000 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1191 87),Z5015,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2067,(R Z6286 u16 16),Z2067,Z2067⟩,⟨Z2856,(R (R (R Z7652 u30 30) u88 88) u94 94),Z2856,Z2856⟩⟩,⟨⟨Z455,Z4456,Z455,Z455⟩,⟨Z1432,Z5267,Z1432,Z1432⟩,⟨(R u43 Z2250 43),(R (R Z6784 u30 30) u94 94),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨Z618,(R Z4744 u72 72),Z618,Z618⟩,⟨Z1754,Z5617,Z1754,Z1754⟩,⟨(R u49 Z2492 49),(R (R Z7001 u30 30) u94 94),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3735,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1002,(R (R Z4898 u72 72) u124 124),Z1002,Z1002⟩,⟨Z1982,Z5792,Z1982,Z1982⟩,⟨(R u49 Z2700 49),Z7406,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u22 Z267 22),Z4084,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1219,(R (R Z5085 u78 78) u124 124),Z1219,Z1219⟩,⟨(R Z2099 u72 72),(R Z6466 u88 88),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R u49 Z2898 49),(R Z7683 u88 88),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z499,(R (R Z4499 u27 27) u91 91),Z499,Z499⟩,⟨(R Z1491 u30 30),Z5342,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u45 Z2311 45),(R (R Z6852 u30 30) u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R Z3236 u64 64)⟩,⟨⟨(R Z696 u30 30),(R Z4773 u72 72),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u43 Z1789 43),(R (R (R Z5660 u27 27) u91 91) u124 124),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2517 113),(R Z7108 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3800,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1031,Z4939,Z1031,Z1031⟩,⟨Z2008,(R Z5966 u16 16),Z2008,Z2008⟩,⟨(R u126 Z2771 126),(R (R Z7459 u30 30) u94 94),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R Z325 u23 23),(R Z4160 u78 78),(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R Z1306 u91 91),(R Z5149 u78 78),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨Z2204,(R (R Z6582 u30 30) u94 94),Z2204,Z2204⟩,⟨(R Z2968 u62 62),(R (R Z7773 u30 30) u94 94),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨(R u107 Z542 107),Z4556,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1576,Z5377,Z1576,Z1576⟩,⟨Z2329,(R (R Z6920 u16 16) u88 88),Z2329,Z2329⟩,(R u128 (R Z3315 u124 124) 128)⟩,⟨⟨Z776,(R (R (R Z4826 u27 27) u72 72) u91 91),Z776,Z776⟩,⟨Z1859,(R (R Z5680 u27 27) u91 91),Z1859,Z1859⟩,⟨(R u113 Z2552 113),(R Z7227 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3555⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3639,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z924,(R Z4851 u72 72),Z924,Z924⟩,⟨Z1889,(R (R (R Z5706 u27 27) u91 91) u124 124),Z1889,Z1889⟩,⟨Z2626,(R Z7303 u16 16),Z2626,Z2626⟩⟩,⟨⟨Z187,Z3868,Z187,Z187⟩,⟨(R u22 Z1108 22),(R (R Z4998 u27 27) u91 91),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z2055,(R Z6170 u16 16),Z2055,Z2055⟩,⟨(R u87 Z2832 87),(R (R Z7601 u30 30) u94 94),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R Z374 u16 16),Z4300,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R Z1354 u94 94),(R (R Z5249 u27 27) u91 91),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u107 Z2237 107),(R Z6719 u88 88),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3072⟩,⟨⟨Z604,(R Z4712 u124 124),Z604,Z604⟩,⟨(R u128 Z1661 128),(R (R (R Z5595 u27 27) u91 91) u124 124),(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6975 u88 88),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3392⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3688,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z990,(R Z4875 u72 72),Z990,Z990⟩,⟨Z1965,(R Z5758 u124 124),Z1965,Z1965⟩,⟨Z2667,(R (R (R Z7365 u16 16) u30 30) u94 94),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z233 65),(R Z4012 u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u87 Z1195 87) u88 88),Z5022,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2075,(R (R Z6314 u30 30) u94 94),Z2075,Z2075⟩,⟨(R Z2866 u64 64),(R (R (R Z7656 u30 30) u88 88) u94 94),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z472,(R (R Z4471 u27 27) u91 91),Z472,Z472⟩,⟨(R Z1437 u27 27),Z5271,(R Z1437 u27 27),(R Z1437 u27 27)⟩,⟨(R u107 Z2270 107),Z6796,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u45 Z628 45),(R Z4750 u72 72),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1769,Z5631,Z1769,Z1769⟩,⟨(R u49 Z2505 49),(R (R Z7005 u30 30) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3760,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1006,(R Z4913 u78 78),Z1006,Z1006⟩,⟨Z1986,Z5807,Z1986,Z1986⟩,⟨(R u113 Z2714 113),(R Z7424 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z4104,(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨Z1254,(R Z5120 u78 78),Z1254,Z1254⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6476 u88 88),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u113 Z2924 113),(R (R Z7701 u30 30) u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z506 u78 78),(R (R (R Z4503 u27 27) u91 91) u124 124),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1506,(R (R Z5354 u27 27) u91 91),Z1506,Z1506⟩,⟨(R u109 Z2315 109),(R Z6889 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u128 Z3242 128)⟩,⟨⟨(R Z746 u16 16),(R Z4777 u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u107 Z1818 107),(R (R Z5665 u27 27) u91 91),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2522,(R Z7114 u88 88),Z2522,Z2522⟩,Z3498⟩⟩,⟨⟨⟨Z146,Z3826,Z146,Z146⟩,⟨(R Z1038 u88 88),(R Z4949 u124 124),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2021,(R Z5984 u88 88),Z2021,Z2021⟩,⟨(R Z2783 u86 86),(R Z7508 u88 88),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R u87 Z342 87),(R Z4176 u78 78),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1311,(R Z5167 u78 78),Z1311,Z1311⟩,⟨(R u43 Z2213 43),(R (R Z6587 u30 30) u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u126 Z2979 126),(R (R Z7778 u30 30) u94 94),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨(R u107 Z556 107),Z4576,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u87 Z1600 87),Z5384,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 Z2334 45),(R Z6926 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3322⟩,⟨⟨(R (R Z824 u72 72) u78 78),(R Z4831 u72 72),(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z1866,(R (R (R Z5684 u27 27) u91 91) u124 124),Z1866,Z1866⟩,⟨(R u113 Z2556 113),(R Z7234 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3654,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z932 u86 86),(R Z4858 u72 72),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1913,Z5718,Z1913,Z1913⟩,⟨Z2643,(R (R (R Z7323 u16 16) u30 30) u94 94),Z2643,Z2643⟩⟩,⟨⟨(R Z192 u72 72),Z3882,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R (R u22 Z1119 22) u30 30),Z5003,(R (R u22 Z1119 22) u30 30),(R (R u22 Z1119 22) u30 30)⟩,⟨Z2059,Z6218,Z2059,Z2059⟩,⟨Z2841,(R (R (R Z7634 u30 30) u88 88) u94 94),Z2841,Z2841⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4421 u27 27) u91 91),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1359 u94 94),(R (R Z5253 u27 27) u91 91),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u107 Z2241 107),(R Z6736 u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R Z3077 u64 64)⟩,⟨⟨Z609,(R Z4734 u72 72),Z609,Z609⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5605 u124 124),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6979 u88 88),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3708,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z994,(R (R Z4880 u72 72) u124 124),Z994,Z994⟩,⟨Z1970,(R Z5765 u124 124),Z1970,Z1970⟩,⟨(R Z2676 u124 124),(R Z7378 u16 16),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z249,(R Z4032 u72 72),Z249,Z249⟩,⟨(R (R u87 Z1199 87) u88 88),Z5042,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2080,Z6364,Z2080,Z2080⟩,⟨Z2872,(R Z7662 u88 88),Z2872,Z2872⟩⟩,⟨⟨Z478,(R (R Z4480 u27 27) u91 91),Z478,Z478⟩,⟨Z1456,(R Z5289 u124 124),Z1456,Z1456⟩,⟨(R u107 Z2277 107),(R Z6819 u88 88),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u128 (R u126 Z3195 126) 128)⟩,⟨⟨(R u109 Z660 109),(R (R Z4760 u72 72) u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1774,(R Z5647 u124 124),Z1774,Z1774⟩,⟨(R u113 Z2509 113),Z7016,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3764,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1017,(R (R Z4918 u78 78) u124 124),Z1017,Z1017⟩,⟨Z1990,(R Z5829 u124 124),Z1990,Z1990⟩,⟨(R u113 Z2725 113),(R (R Z7435 u30 30) u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z300,(R Z4112 u124 124),Z300,Z300⟩,⟨Z1279,(R (R (R Z5128 u27 27) u78 78) u91 91),Z1279,Z1279⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6552,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2942,(R (R Z7735 u30 30) u94 94),Z2942,Z2942⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4511 u27 27) u91 91),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1513 u94 94),(R (R Z5359 u27 27) u91 91),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2321 109),(R Z6905 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u128 (R u126 Z3293 126) 128)⟩,⟨⟨Z752,(R (R (R Z4787 u27 27) u72 72) u91 91),Z752,Z752⟩,⟨Z1837,(R (R (R Z5669 u27 27) u91 91) u124 124),Z1837,Z1837⟩,⟨(R u49 Z2528 49),(R (R Z7141 u30 30) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3506⟩⟩,⟨⟨⟨Z159,Z3842,Z159,Z159⟩,⟨(R Z1068 u23 23),Z4984,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2034,Z6030,Z2034,Z2034⟩,⟨(R Z2809 u23 23),Z7553,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u87 Z346 87),(R (R Z4206 u27 27) u91 91),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1321,(R Z5173 u78 78),Z1321,Z1321⟩,⟨(R u43 Z2222 43),(R (R Z6594 u30 30) u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2992,(R (R Z7785 u30 30) u94 94),Z2992,Z2992⟩⟩,⟨⟨Z573,Z4608,Z573,Z573⟩,⟨(R u87 Z1613 87),Z5398,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2357 109),(R (R Z6937 u30 30) u94 94),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3339⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4838 u27 27) u72 72) u91 91),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1876,(R (R Z5689 u27 27) u91 91),Z1876,Z1876⟩,⟨(R u49 Z2576 49),(R (R Z7248 u30 30) u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3670,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z957 u23 23) u27 27),(R Z4863 u72 72),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨(R u109 Z1931 109),(R Z5735 u124 124),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2650,(R (R Z7339 u16 16) u88 88),Z2650,Z2650⟩⟩,⟨⟨(R u1 Z206 1),Z3886,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1187 87),(R Z5009 u124 124),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2063,(R (R (R Z6258 u16 16) u30 30) u94 94),Z2063,Z2063⟩,⟨Z2847,(R Z7644 u88 88),Z2847,Z2847⟩⟩,⟨⟨(R u65 Z437 65),Z4436,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1428,Z5259,Z1428,Z1428⟩,⟨(R u43 Z2246 43),(R (R (R Z6770 u16 16) u30 30) u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u45 Z3119 45)⟩,⟨⟨Z614,(R Z4740 u72 72),Z614,Z614⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5612,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u128 Z2480 128),Z6990,(R u128 Z2480 128),(R u128 Z2480 128)⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3716,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z998,(R (R Z4886 u72 72) u124 124),Z998,Z998⟩,⟨Z1976,(R Z5771 u124 124),Z1976,Z1976⟩,⟨(R Z2680 u124 124),(R Z7392 u16 16),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u22 Z261 22),(R Z4048 u72 72),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u22 Z1215 22),(R Z5055 u124 124),(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨Z2087,(R Z6454 u88 88),Z2087,Z2087⟩,⟨(R u128 Z2880 128),(R Z7673 u88 88),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨Z485,(R (R Z4494 u27 27) u91 91),Z485,Z485⟩,⟨Z1466,(R Z5304 u124 124),Z1466,Z1466⟩,⟨(R u45 Z2306 45),Z6843,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3211⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R (R Z4765 u72 72) u78 78) u124 124),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1780,(R (R Z5656 u27 27) u91 91),Z1780,Z1780⟩,⟨(R u113 Z2513 113),(R (R Z7056 u16 16) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3773,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1024,Z4926,Z1024,Z1024⟩,⟨Z1994,(R Z5847 u124 124),Z1994,Z1994⟩,⟨(R u22 Z2750 22),(R (R Z7455 u30 30) u94 94),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨Z309,(R (R (R Z4144 u27 27) u78 78) u91 91),Z309,Z309⟩,⟨(R Z1301 u91 91),(R (R (R Z5133 u27 27) u78 78) u91 91),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨Z2177,(R (R Z6574 u30 30) u94 94),Z2177,Z2177⟩,⟨Z2960,Z7748,Z2960,Z2960⟩⟩,⟨⟨(R u43 Z521 43),Z4522,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R Z1517 u94 94),Z5373,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2325 109),Z6911,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u128 (R u126 Z3304 126) 128)⟩,⟨⟨Z772,(R Z4792 u72 72),Z772,Z772⟩,⟨Z1850,(R (R Z5675 u27 27) u91 91),Z1850,Z1850⟩,⟨(R u49 Z2532 49),(R (R (R Z7179 u16 16) u30 30) u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3531⟩⟩,⟨⟨⟨Z164,Z3858,Z164,Z164⟩,⟨(R Z1093 u86 86),Z4990,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z2046,Z6062,Z2046,Z2046⟩,⟨(R u87 Z2817 87),(R Z7574 u88 88),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z357,Z4221,Z357,Z357⟩,⟨Z1335,(R (R Z5187 u78 78) u124 124),Z1335,Z1335⟩,⟨(R u107 Z2226 107),Z6653,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u43 Z3011 43),(R (R Z7792 u30 30) u94 94),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R Z588 u16 16),Z4636,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1630,(R (R Z5587 u27 27) u91 91),Z1630,Z1630⟩,⟨(R u126 (R u109 Z2363 109) 126),(R (R Z6950 u30 30) u94 94),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,Z3357⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4842 u27 27) u72 72) u91 91),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1881,(R (R Z5694 u27 27) u91 91),Z1881,Z1881⟩,⟨(R u113 Z2603 113),(R (R Z7260 u30 30) u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3632,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u22 Z894 22),(R (R (R Z4848 u27 27) u72 72) u91 91),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1886,(R (R Z5701 u27 27) u91 91),Z1886,Z1886⟩,⟨(R u113 Z2614 113),(R (R Z7295 u16 16) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z181,Z3863,Z181,Z181⟩,⟨(R u22 Z1102 22),(R (R Z4995 u27 27) u91 91),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2052,Z6086,Z2052,Z2052⟩,⟨(R u87 Z2829 87),(R (R Z7598 u30 30) u94 94),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z366,(R (R Z4268 u27 27) u91 91),Z366,Z366⟩,⟨Z1347,(R Z5244 u124 124),Z1347,Z1347⟩,⟨(R u107 Z2232 107),Z6694,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3054,Z7833,Z3054,Z3054⟩⟩,⟨⟨Z599,Z4696,Z599,Z599⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5592 u27 27) u91 91),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6971 u88 88),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3682,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z981 87),(R Z4871 u72 72),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1955,Z5754,Z1955,Z1955⟩,⟨Z2661,(R (R (R Z7362 u16 16) u30 30) u94 94),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4001 u27 27) u72 72) u91 91),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1192 87),Z5017,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2068,Z6296,Z2068,Z2068⟩,⟨Z2859,(R (R (R Z7653 u30 30) u88 88) u94 94),Z2859,Z2859⟩⟩,⟨⟨Z459,(R Z4460 u124 124),Z459,Z459⟩,⟨Z1433,Z5268,Z1433,Z1433⟩,⟨(R u43 Z2251 43),Z6788,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u126 (R u109 Z3141 109) 126)⟩,⟨⟨(R u45 Z622 45),(R Z4746 u72 72),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1755,Z5618,Z1755,Z1755⟩,⟨(R u49 Z2495 49),(R (R Z7002 u30 30) u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3756,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1003,(R Z4900 u72 72),Z1003,Z1003⟩,⟨Z1983,Z5798,Z1983,Z1983⟩,⟨(R u113 Z2708 113),(R Z7411 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z269,Z4088,Z269,Z269⟩,⟨Z1220,(R (R (R Z5115 u27 27) u78 78) u91 91),Z1220,Z1220⟩,⟨(R Z2100 u72 72),(R Z6468 u88 88),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R u49 Z2902 49),(R (R Z7688 u30 30) u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z500,(R (R Z4500 u27 27) u91 91),Z500,Z500⟩,⟨Z1492,Z5348,Z1492,Z1492⟩,⟨(R u45 Z2312 45),(R (R Z6854 u30 30) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3237⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z4774 u72 72),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u43 Z1792 43),(R (R Z5662 u27 27) u91 91),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2518 113),(R (R (R Z7109 u30 30) u88 88) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3818,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1035,(R (R Z4940 u27 27) u91 91),Z1035,Z1035⟩,⟨Z2017,(R Z5968 u16 16),Z2017,Z2017⟩,⟨Z2772,(R Z7502 u88 88),Z2772,Z2772⟩⟩,⟨⟨(R Z326 u23 23),(R Z4166 u78 78),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1307,(R Z5151 u78 78),Z1307,Z1307⟩,⟨Z2205,(R (R Z6584 u30 30) u94 94),Z2205,Z2205⟩,⟨(R Z2971 u62 62),(R (R Z7774 u30 30) u94 94),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R u107 Z545 107),Z4560,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1582,Z5378,Z1582,Z1582⟩,⟨(R u45 Z2330 45),(R Z6922 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3317⟩,⟨⟨Z809,(R Z4827 u72 72),Z809,Z809⟩,⟨Z1861,(R (R Z5681 u27 27) u91 91),Z1861,Z1861⟩,⟨(R u113 Z2553 113),(R Z7228 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z929,(R Z4852 u72 72),Z929,Z929⟩,⟨Z1890,Z5708,Z1890,Z1890⟩,⟨Z2628,(R (R Z7308 u16 16) u88 88),Z2628,Z2628⟩⟩,⟨⟨(R Z188 u72 72),Z3875,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u22 Z1111 22),(R (R (R Z4999 u27 27) u91 91) u124 124),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z2056,(R Z6186 u88 88),Z2056,Z2056⟩,⟨(R u87 Z2833 87),(R (R Z7602 u30 30) u94 94),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4301 u124 124),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R Z1355 u94 94),(R (R Z5250 u27 27) u91 91),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u107 Z2238 107),(R (R Z6722 u30 30) u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z3073 u64 64)⟩,⟨⟨Z605,Z4717,Z605,Z605⟩,⟨(R u128 Z1670 128),(R (R Z5597 u27 27) u91 91),(R u128 Z1670 128),(R u128 Z1670 128)⟩,⟨Z2435,(R Z6976 u88 88),Z2435,Z2435⟩,Z3393⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3694,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z991,(R Z4876 u72 72),Z991,Z991⟩,⟨Z1966,Z5761,Z1966,Z1966⟩,⟨Z2670,(R (R (R Z7366 u16 16) u30 30) u94 94),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z237 65),(R Z4016 u72 72),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R u87 Z1196 87) u88 88),Z5025,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2076,(R (R Z6316 u30 30) u94 94),Z2076,Z2076⟩,⟨Z2867,(R (R (R Z7657 u30 30) u88 88) u94 94),Z2867,Z2867⟩⟩,⟨⟨Z475,(R (R Z4472 u27 27) u91 91),Z475,Z475⟩,⟨Z1450,Z5273,Z1450,Z1450⟩,⟨(R u107 Z2272 107),(R (R Z6797 u30 30) u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u45 Z634 45),(R (R Z4752 u72 72) u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1770,Z5633,Z1770,Z1770⟩,⟨(R u113 Z2506 113),(R (R Z7006 u30 30) u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3761,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1007,(R Z4914 u78 78),Z1007,Z1007⟩,⟨Z1987,Z5818,Z1987,Z1987⟩,⟨(R u113 Z2718 113),(R (R (R Z7425 u30 30) u88 88) u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u86 86),Z4108,(R (R (R Z297 u72 72) u78 78) u86 86),(R (R (R Z297 u72 72) u78 78) u86 86)⟩,⟨(R Z1275 u27 27),(R Z5122 u78 78),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6486 u88 88),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2928 113),(R (R Z7703 u30 30) u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z507 u78 78),(R (R (R Z4504 u27 27) u91 91) u124 124),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1507,(R (R Z5355 u27 27) u91 91),Z1507,Z1507⟩,⟨(R u109 Z2316 109),Z6891,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u128 Z3244 128)⟩,⟨⟨(R Z747 u16 16),(R Z4779 u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u107 Z1819 107),(R (R Z5666 u27 27) u91 91),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2523 49),(R Z7116 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3500⟩⟩,⟨⟨⟨Z152,Z3829,Z152,Z152⟩,⟨(R Z1040 u88 88),(R (R Z4979 u27 27) u91 91),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2022,Z5992,Z2022,Z2022⟩,⟨Z2787,Z7526,Z2787,Z2787⟩⟩,⟨⟨(R u87 Z343 87),(R (R Z4180 u78 78) u124 124),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1315,(R (R Z5169 u78 78) u124 124),Z1315,Z1315⟩,⟨(R u43 Z2214 43),(R (R Z6588 u30 30) u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u126 Z2989 126),(R (R Z7782 u30 30) u94 94),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z565,(R Z4580 u124 124),Z565,Z565⟩,⟨Z1601,Z5385,Z1601,Z1601⟩,⟨(R u45 Z2336 45),(R Z6928 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3325⟩,⟨⟨(R (R Z825 u72 72) u78 78),(R Z4833 u72 72),(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1867,(R (R Z5686 u27 27) u91 91),Z1867,Z1867⟩,⟨(R u113 Z2557 113),(R Z7236 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3656,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z933,(R Z4859 u72 72),Z933,Z933⟩,⟨(R u109 Z1918 109),Z5725,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2645,(R (R (R (R Z7334 u16 16) u30 30) u88 88) u94 94),Z2645,Z2645⟩⟩,⟨⟨(R Z193 u72 72),Z3883,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R (R u22 Z1120 22) u30 30),Z5004,(R (R u22 Z1120 22) u30 30),(R (R u22 Z1120 22) u30 30)⟩,⟨Z2060,(R Z6236 u16 16),Z2060,Z2060⟩,⟨Z2843,(R Z7637 u88 88),Z2843,Z2843⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4422 u27 27) u91 91),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1413,(R (R Z5254 u27 27) u91 91),Z1413,Z1413⟩,⟨(R u43 Z2243 43),(R (R Z6739 u30 30) u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R Z3078 u64 64)⟩,⟨⟨Z611,(R Z4735 u72 72),Z611,Z611⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5608,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6980 u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3403⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3710,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z995,(R Z4882 u72 72),Z995,Z995⟩,⟨Z1972,Z5768,Z1972,Z1972⟩,⟨Z2677,(R Z7383 u16 16),Z2677,Z2677⟩⟩,⟨⟨(R u22 Z255 22),(R Z4034 u72 72),(R u22 Z255 22),(R u22 Z255 22)⟩,⟨(R u22 Z1212 22),(R Z5044 u124 124),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2081,(R (R Z6366 u30 30) u94 94),Z2081,Z2081⟩,⟨(R u128 Z2874 128),(R Z7663 u88 88),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨Z480,(R (R Z4484 u27 27) u91 91),Z480,Z480⟩,⟨(R (R Z1461 u91 91) u124 124),Z5291,(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R u45 Z2299 45),(R (R (R Z6820 u30 30) u88 88) u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u128 (R u126 Z3196 126) 128)⟩,⟨⟨(R u109 Z663 109),(R (R Z4761 u72 72) u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1775,(R (R Z5653 u27 27) u91 91),Z1775,Z1775⟩,⟨(R u113 Z2510 113),Z7023,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3765,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1018,(R Z4920 u78 78),Z1018,Z1018⟩,⟨Z1991,Z5831,Z1991,Z1991⟩,⟨(R u113 Z2726 113),(R (R Z7444 u30 30) u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z302,(R Z4124 u78 78),Z302,Z302⟩,⟨Z1286,(R (R (R Z5129 u27 27) u78 78) u91 91),Z1286,Z1286⟩,⟨Z2155,Z6554,Z2155,Z2155⟩,⟨Z2946,(R (R Z7736 u30 30) u94 94),Z2946,Z2946⟩⟩,⟨⟨Z512,(R (R Z4512 u27 27) u91 91),Z512,Z512⟩,⟨(R Z1514 u94 94),(R (R (R Z5360 u27 27) u91 91) u124 124),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2322 109),Z6906,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u128 (R u126 Z3294 126) 128)⟩,⟨⟨Z753,(R Z4788 u72 72),Z753,Z753⟩,⟨Z1840,(R (R Z5671 u27 27) u91 91),Z1840,Z1840⟩,⟨(R u49 Z2529 49),Z7158,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3517⟩⟩,⟨⟨⟨Z160,Z3847,Z160,Z160⟩,⟨(R u87 Z1082 87),Z4986,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2035,Z6034,Z2035,Z2035⟩,⟨(R Z2810 u23 23),(R Z7568 u88 88),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R Z348 u72 72),(R (R Z4207 u27 27) u91 91),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1322,(R (R Z5175 u78 78) u124 124),Z1322,Z1322⟩,⟨(R u43 Z2223 43),(R (R Z6596 u30 30) u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2996 u124 124),(R (R Z7787 u30 30) u94 94),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z579,(R Z4612 u124 124),Z579,Z579⟩,⟨Z1614,Z5399,Z1614,Z1614⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6940,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3351⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4839 u27 27) u72 72) u91 91),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1877,(R (R (R Z5690 u27 27) u91 91) u124 124),Z1877,Z1877⟩,⟨(R u49 Z2579 49),Z7253,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3672,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z958 u23 23) u27 27),(R Z4864 u72 72),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨(R u109 Z1936 109),(R Z5740 u124 124),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2651,(R (R Z7340 u16 16) u88 88),Z2651,Z2651⟩⟩,⟨⟨(R u1 Z213 1),(R Z3976 u72 72),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u87 Z1188 87),Z5011,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2064,(R (R (R Z6260 u16 16) u30 30) u94 94),Z2064,Z2064⟩,⟨Z2850,(R Z7646 u88 88),Z2850,Z2850⟩⟩,⟨⟨(R u65 Z440 65),Z4449,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1429,Z5260,Z1429,Z1429⟩,⟨(R u43 Z2247 43),(R Z6773 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u45 Z3121 45)⟩,⟨⟨Z615,(R Z4741 u72 72),Z615,Z615⟩,⟨Z1731,Z5613,Z1731,Z1731⟩,⟨(R u128 Z2481 128),(R (R Z6992 u30 30) u94 94),(R u128 Z2481 128),(R u128 Z2481 128)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3719,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z999,(R Z4894 u72 72),Z999,Z999⟩,⟨Z1979,Z5775,Z1979,Z1979⟩,⟨Z2681,(R Z7399 u88 88),Z2681,Z2681⟩⟩,⟨⟨Z262,(R Z4052 u78 78),Z262,Z262⟩,⟨(R u22 Z1216 22),(R (R (R Z5061 u27 27) u78 78) u91 91),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2089,(R Z6456 u88 88),Z2089,Z2089⟩,⟨(R u128 Z2883 128),(R Z7674 u88 88),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨Z488,(R (R Z4496 u27 27) u91 91),Z488,Z488⟩,⟨Z1477,(R Z5307 u124 124),Z1477,Z1477⟩,⟨(R u45 Z2307 45),(R (R Z6849 u30 30) u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z693 u16 16),(R (R Z4767 u72 72) u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1781,(R (R Z5657 u27 27) u91 91),Z1781,Z1781⟩,⟨(R u113 Z2514 113),(R (R (R Z7059 u16 16) u30 30) u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3793,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1025,Z4928,Z1025,Z1025⟩,⟨Z1995,(R Z5851 u124 124),Z1995,Z1995⟩,⟨(R u126 Z2762 126),(R (R Z7456 u30 30) u94 94),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R Z321 u23 23),(R Z4148 u78 78),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R Z1302 u91 91),(R (R (R Z5134 u27 27) u78 78) u91 91),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨Z2178,(R (R Z6576 u30 30) u94 94),Z2178,Z2178⟩,⟨Z2961,Z7764,Z2961,Z2961⟩⟩,⟨⟨(R u43 Z525 43),Z4524,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1518,Z5374,Z1518,Z1518⟩,⟨(R u109 Z2326 109),Z6915,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u128 (R u126 Z3305 126) 128)⟩,⟨⟨Z773,(R Z4794 u72 72),Z773,Z773⟩,⟨Z1853,(R (R Z5676 u27 27) u91 91),Z1853,Z1853⟩,⟨(R u113 Z2549 113),(R Z7182 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3545⟩⟩,⟨⟨⟨Z165,Z3859,Z165,Z165⟩,⟨(R u22 Z1096 22),(R (R Z4991 u27 27) u91 91),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2047,(R (R Z6066 u30 30) u94 94),Z2047,Z2047⟩,⟨Z2819,(R Z7576 u88 88),Z2819,Z2819⟩⟩,⟨⟨Z359,Z4240,Z359,Z359⟩,⟨Z1336,(R (R Z5191 u78 78) u124 124),Z1336,Z1336⟩,⟨(R u107 Z2227 107),Z6658,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u43 Z3016 43),Z7808,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R Z590 u16 16),Z4656,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1646 u16 16) u30 30),(R (R Z5588 u27 27) u91 91),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6954,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3359⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4843 u27 27) u72 72) u91 91),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1882,(R (R (R Z5695 u27 27) u91 91) u124 124),Z1882,Z1882⟩,⟨(R u113 Z2604 113),(R (R Z7261 u30 30) u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3633,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z907,(R Z4849 u72 72),Z907,Z907⟩,⟨Z1887,(R (R (R Z5702 u27 27) u91 91) u124 124),Z1887,Z1887⟩,⟨(R u113 Z2616 113),(R (R (R Z7298 u16 16) u30 30) u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z182,Z3864,Z182,Z182⟩,⟨(R u22 Z1105 22),(R (R Z4996 u27 27) u91 91),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z2053,Z6094,Z2053,Z2053⟩,⟨Z2830,(R (R Z7599 u30 30) u94 94),Z2830,Z2830⟩⟩,⟨⟨Z369,Z4284,Z369,Z369⟩,⟨Z1348,(R (R Z5247 u27 27) u91 91),Z1348,Z1348⟩,⟨(R u107 Z2233 107),Z6713,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3056,Z7834,Z3056,Z3056⟩⟩,⟨⟨Z602,(R Z4700 u124 124),Z602,Z602⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z5593 u27 27) u91 91),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6972 u88 88),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3388⟩⟩,⟨⟨⟨Z35,Z3683,Z35,Z35⟩,⟨(R Z986 u91 91),(R Z4872 u72 72),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1956,Z5755,Z1956,Z1956⟩,⟨Z2664,(R (R (R Z7363 u16 16) u30 30) u94 94),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z231 65),(R (R (R Z4003 u27 27) u72 72) u91 91),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1193 87),(R Z5018 u124 124),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2069,(R Z6304 u88 88),Z2069,Z2069⟩,⟨(R Z2864 u64 64),(R (R (R Z7654 u30 30) u88 88) u94 94),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z466,(R (R Z4469 u27 27) u91 91),Z466,Z466⟩,⟨(R Z1434 u27 27),Z5269,(R Z1434 u27 27),(R Z1434 u27 27)⟩,⟨(R u43 Z2252 43),Z6789,(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u45 Z625 45),(R Z4747 u72 72),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1756,Z5620,Z1756,Z1756⟩,⟨(R u49 Z2496 49),(R (R Z7003 u30 30) u94 94),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3758,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1004,(R (R Z4902 u72 72) u124 124),Z1004,Z1004⟩,⟨Z1984,Z5801,Z1984,Z1984⟩,⟨(R u113 Z2712 113),(R (R Z7414 u30 30) u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),Z4092,(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨Z1221,(R Z5117 u78 78),Z1221,Z1221⟩,⟨(R Z2101 u72 72),(R Z6470 u88 88),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨(R u49 Z2908 49),Z7693,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z501,(R (R (R Z4501 u27 27) u91 91) u124 124),Z501,Z501⟩,⟨Z1503,(R (R Z5352 u27 27) u91 91),Z1503,Z1503⟩,⟨(R u109 Z2313 109),Z6872,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u128 Z3238 128)⟩,⟨⟨Z724,(R Z4775 u72 72),Z724,Z724⟩,⟨Z1807,(R (R Z5663 u27 27) u91 91),Z1807,Z1807⟩,⟨(R u113 Z2520 113),(R Z7111 u88 88),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3493⟩⟩,⟨⟨⟨Z139,Z3823,Z139,Z139⟩,⟨(R Z1036 u88 88),Z4941,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2018,Z5972,Z2018,Z2018⟩,⟨(R u126 Z2774 126),(R (R (R Z7503 u30 30) u88 88) u94 94),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨(R u87 Z340 87),(R Z4168 u78 78),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1309,(R Z5153 u78 78),Z1309,Z1309⟩,⟨Z2206,(R (R Z6585 u30 30) u94 94),Z2206,Z2206⟩,⟨(R Z2972 u62 62),(R (R Z7776 u30 30) u94 94),(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩,⟨⟨(R u107 Z547 107),Z4568,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1588,Z5382,Z1588,Z1588⟩,⟨(R u45 Z2331 45),(R (R (R Z6923 u16 16) u30 30) u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3319⟩,⟨⟨Z810,(R Z4828 u72 72),Z810,Z810⟩,⟨Z1862,(R (R Z5682 u27 27) u91 91),Z1862,Z1862⟩,⟨(R u113 Z2554 113),(R (R (R Z7229 u30 30) u88 88) u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z930 u86 86),(R Z4854 u72 72),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R u45 Z1892 45),Z5709,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2633,(R (R (R Z7311 u16 16) u30 30) u94 94),Z2633,Z2633⟩⟩,⟨⟨(R Z189 u72 72),Z3880,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u22 Z1114 22),(R (R Z5001 u27 27) u91 91),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2057,(R (R Z6198 u30 30) u94 94),Z2057,Z2057⟩,⟨Z2834,(R (R Z7603 u30 30) u94 94),Z2834,Z2834⟩⟩,⟨⟨(R Z377 u16 16),(R Z4303 u124 124),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1356 u94 94),(R (R Z5251 u27 27) u91 91),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u107 Z2239 107),Z6725,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z3074 u64 64)⟩,⟨⟨Z607,Z4720,Z607,Z607⟩,⟨(R (R Z1672 u88 88) u94 94),Z5598,(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,⟨(R Z2456 u64 64),(R Z6977 u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3696,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z992,(R Z4878 u72 72),Z992,Z992⟩,⟨Z1967,Z5763,Z1967,Z1967⟩,⟨Z2673,(R (R (R Z7367 u16 16) u30 30) u94 94),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z239 65),(R Z4020 u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z5026 u124 124),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2077,Z6332,Z2077,Z2077⟩,⟨(R u128 Z2868 128),(R (R (R Z7658 u30 30) u88 88) u94 94),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨Z476,(R (R Z4474 u27 27) u91 91),Z476,Z476⟩,⟨Z1451,(R Z5274 u124 124),Z1451,Z1451⟩,⟨(R u107 Z2273 107),Z6801,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u128 (R u126 Z3185 126) 128)⟩,⟨⟨(R u109 Z657 109),(R (R (R (R Z4756 u27 27) u72 72) u78 78) u91 91),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1771,(R Z5635 u124 124),Z1771,Z1771⟩,⟨(R u113 Z2507 113),(R (R Z7007 u30 30) u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3762,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1008,(R Z4915 u78 78),Z1008,Z1008⟩,⟨Z1988,Z5819,Z1988,Z1988⟩,⟨(R u113 Z2719 113),(R Z7429 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z4109 u124 124),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R Z1276 u27 27),(R (R Z5124 u78 78) u124 124),(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6498 u30 30) u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2934 113),Z7728,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4509 u27 27) u91 91),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1509,(R (R Z5357 u27 27) u91 91),Z1509,Z1509⟩,⟨(R u109 Z2317 109),(R (R Z6892 u30 30) u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3263⟩,⟨⟨(R Z748 u16 16),(R Z4780 u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u107 Z1827 107),(R (R Z5667 u27 27) u91 91),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2524 49),Z7131,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3503⟩⟩,⟨⟨⟨Z154,Z3830,Z154,Z154⟩,⟨(R Z1041 u88 88),Z4981,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2028,(R (R Z5994 u30 30) u94 94),Z2028,Z2028⟩,⟨Z2789,(R (R Z7533 u30 30) u94 94),Z2789,Z2789⟩⟩,⟨⟨Z344,(R Z4188 u78 78),Z344,Z344⟩,⟨Z1316,(R Z5171 u78 78),Z1316,Z1316⟩,⟨(R u43 Z2216 43),(R (R Z6590 u30 30) u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u126 Z2990 126),(R (R Z7783 u30 30) u94 94),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z567,Z4592,Z567,Z567⟩,⟨(R u87 Z1606 87),Z5386,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2338 45),Z6933,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3326⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R Z4834 u72 72),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1869,(R (R Z5687 u27 27) u91 91),Z1869,Z1869⟩,⟨(R u113 Z2558 113),(R (R Z7239 u30 30) u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3660,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z934 u86 86),(R Z4860 u72 72),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u109 Z1924 109),Z5728,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2646,(R (R Z7337 u16 16) u88 88),Z2646,Z2646⟩⟩,⟨⟨(R u1 Z195 1),Z3884,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1185 87),Z5005,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2061,(R Z6240 u16 16),Z2061,Z2061⟩,⟨Z2844,(R Z7641 u88 88),Z2844,Z2844⟩⟩,⟨⟨Z429,(R (R Z4423 u27 27) u91 91),Z429,Z429⟩,⟨Z1425,(R (R (R Z5255 u27 27) u91 91) u124 124),Z1425,Z1425⟩,⟨(R u43 Z2244 43),(R (R Z6755 u30 30) u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3105⟩,⟨⟨Z612,(R Z4738 u72 72),Z612,Z612⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5609,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6982,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3712,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z996,(R Z4884 u72 72),Z996,Z996⟩,⟨Z1973,Z5769,Z1973,Z1973⟩,⟨(R Z2678 u124 124),(R Z7385 u16 16),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z256,(R Z4036 u72 72),Z256,Z256⟩,⟨(R u22 Z1213 22),(R Z5051 u124 124),(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨Z2083,(R (R Z6414 u30 30) u94 94),Z2083,Z2083⟩,⟨(R u128 Z2877 128),(R Z7664 u88 88),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨Z483,(R (R Z4488 u27 27) u91 91),Z483,Z483⟩,⟨(R (R Z1462 u91 91) u124 124),(R Z5295 u124 124),(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u45 Z2300 45),(R Z6824 u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u128 (R u126 Z3198 126) 128)⟩,⟨⟨(R u109 Z664 109),(R (R Z4763 u72 72) u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1777,(R (R Z5654 u27 27) u91 91),Z1777,Z1777⟩,⟨(R u113 Z2511 113),Z7025,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3767,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1019,Z4924,Z1019,Z1019⟩,⟨Z1992,Z5838,Z1992,Z1992⟩,⟨Z2731,Z7448,Z2731,Z2731⟩⟩,⟨⟨Z304,(R Z4140 u78 78),Z304,Z304⟩,⟨Z1287,(R (R (R Z5131 u27 27) u78 78) u91 91),Z1287,Z1287⟩,⟨Z2175,(R (R Z6570 u30 30) u94 94),Z2175,Z2175⟩,⟨Z2949,(R (R Z7737 u30 30) u94 94),Z2949,Z2949⟩⟩,⟨⟨(R u43 Z516 43),Z4518,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R Z1515 u94 94),(R (R Z5362 u27 27) u91 91),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2323 109),Z6907,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u128 Z3298 128)⟩,⟨⟨Z755,(R Z4789 u72 72),Z755,Z755⟩,⟨Z1841,(R (R Z5673 u27 27) u91 91),Z1841,Z1841⟩,⟨(R u49 Z2530 49),Z7159,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3527⟩⟩,⟨⟨⟨Z161,Z3848,Z161,Z161⟩,⟨(R u87 Z1083 87),Z4987,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2043,Z6046,Z2043,Z2043⟩,⟨(R Z2811 u23 23),(R (R (R Z7569 u30 30) u88 88) u94 94),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨Z354,(R (R Z4208 u27 27) u91 91),Z354,Z354⟩,⟨Z1323,(R (R Z5180 u78 78) u124 124),Z1323,Z1323⟩,⟨(R u43 Z2224 43),Z6614,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2999,(R (R Z7788 u30 30) u94 94),Z2999,Z2999⟩⟩,⟨⟨(R Z586 u16 16),Z4620,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u87 Z1618 87),Z5408,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2360 109),Z6942,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3352⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4840 u27 27) u72 72) u91 91),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1878,(R (R Z5692 u27 27) u91 91),Z1878,Z1878⟩,⟨(R u49 Z2588 49),Z7255,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3675,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z960 u27 27),(R (R Z4865 u72 72) u124 124),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1939,(R Z5744 u124 124),Z1939,Z1939⟩,⟨Z2653,(R (R (R Z7344 u16 16) u30 30) u94 94),Z2653,Z2653⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z3980 u72 72) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1189 87),Z5012,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2065,(R Z6266 u16 16),Z2065,Z2065⟩,⟨Z2852,(R Z7647 u88 88),Z2852,Z2852⟩⟩,⟨⟨(R u65 Z443 65),Z4451,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1430,Z5264,Z1430,Z1430⟩,⟨(R u43 Z2248 43),Z6779,(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u126 (R u109 Z3134 109) 126)⟩,⟨⟨Z616,(R Z4742 u72 72),Z616,Z616⟩,⟨Z1742,(R Z5614 u124 124),Z1742,Z1742⟩,⟨Z2483,Z6995,Z2483,Z2483⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3722,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1000,(R (R Z4895 u72 72) u124 124),Z1000,Z1000⟩,⟨Z1980,(R Z5783 u124 124),Z1980,Z1980⟩,⟨(R u49 Z2688 49),Z7401,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u22 Z263 22),Z4072,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u22 Z1217 22),(R (R (R Z5076 u27 27) u78 78) u91 91),(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨Z2096,(R (R (R Z6458 u30 30) u88 88) u94 94),Z2096,Z2096⟩,⟨(R Z2889 u88 88),(R Z7676 u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z489,(R (R Z4497 u27 27) u91 91),Z489,Z489⟩,⟨(R Z1489 u30 30),(R Z5311 u124 124),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2309 45),(R (R Z6850 u30 30) u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3234 u64 64)⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z4771 u72 72),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1782,(R (R Z5658 u27 27) u91 91),Z1782,Z1782⟩,⟨(R u113 Z2515 113),(R Z7062 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3794,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1029,Z4933,Z1029,Z1029⟩,⟨Z1996,Z5856,Z1996,Z1996⟩,⟨Z2763,(R (R Z7457 u30 30) u94 94),Z2763,Z2763⟩⟩,⟨⟨(R Z323 u23 23),(R Z4152 u78 78),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R Z1304 u91 91),(R (R (R (R Z5135 u27 27) u78 78) u91 91) u124 124),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2202,(R (R Z6578 u30 30) u94 94),Z2202,Z2202⟩,⟨Z2962,(R (R Z7771 u30 30) u94 94),Z2962,Z2962⟩⟩,⟨⟨(R u43 Z530 43),Z4526,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1572,Z5375,Z1572,Z1572⟩,⟨(R u109 Z2327 109),(R Z6917 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u128 (R u126 Z3306 126) 128)⟩,⟨⟨Z774,(R Z4795 u72 72),Z774,Z774⟩,⟨Z1856,(R (R (R Z5677 u27 27) u91 91) u124 124),Z1856,Z1856⟩,⟨(R u113 Z2550 113),(R (R Z7193 u30 30) u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3550⟩⟩,⟨⟨⟨Z175,Z3860,Z175,Z175⟩,⟨(R u22 Z1098 22),(R (R Z4992 u27 27) u91 91),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2048,(R (R Z6068 u30 30) u94 94),Z2048,Z2048⟩,⟨(R u87 Z2820 87),(R (R Z7579 u30 30) u94 94),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z360,Z4252,Z360,Z360⟩,⟨Z1341,(R (R Z5196 u27 27) u91 91),Z1341,Z1341⟩,⟨(R u107 Z2228 107),Z6662,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3037 107),Z7809,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z591 u16 16),Z4673,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1647 u30 30) u64 64),(R (R Z5589 u27 27) u91 91),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6959 u88 88),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3373⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4844 u27 27) u72 72) u91 91),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1883,(R (R Z5697 u27 27) u91 91),Z1883,Z1883⟩,⟨(R u113 Z2605 113),(R (R Z7263 u30 30) u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3618⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28588 ok28588)
