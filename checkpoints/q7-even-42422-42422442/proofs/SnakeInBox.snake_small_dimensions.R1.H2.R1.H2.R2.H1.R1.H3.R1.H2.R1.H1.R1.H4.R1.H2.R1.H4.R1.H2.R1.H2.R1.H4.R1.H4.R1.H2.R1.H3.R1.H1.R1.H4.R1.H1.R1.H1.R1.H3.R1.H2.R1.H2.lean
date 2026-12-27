import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s31452 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 57349) (lf 57349)) (node (lf 127005875314855) (lf 102262634922019) (lf 127005875314855) (lf 127005875314855)) (node (lf 125908377247941) (lf 7822239236948668891180) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892547) (lf 17181696060) (lf 1892547) (lf 1892547))) (node (node (lf 110512261243017) (lf 3506497) (lf 110512261243017) (lf 110512261243017)) (node (lf 7315234829) (lf 7527046284777389129752) (lf 7315234829) (lf 7315234829)) (node (lf 51132458639373) (lf 116561655005256) (lf 51132458639373) (lf 51132458639373)) (node (lf 132506789159081) (lf 78069352218636) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 117108257235091) (lf 3482023) (lf 117108257235091) (lf 117108257235091)) (node (lf 135802505339063) (lf 9372026936926361485336) (lf 135802505339063) (lf 135802505339063)) (node (lf 132506252353737) (lf 9371810782835944980538) (lf 132506252353737) (lf 132506252353737)) (node (lf 17114718443) (lf 101165807665208) (lf 17114718443) (lf 17114718443))) (node (node (lf 10671579275) (lf 13087637548) (lf 10671579275) (lf 10671579275)) (node (lf 69823350956091) (lf 9371954882630858309662) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101272217) (lf 8855446073854818779212) (lf 15101272217) (lf 15101272217)) (node (lf 13872496543863466033208) (lf 7231979461982978293816) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1597587) (lf 3473689) (lf 1597587) (lf 1597587)) (node (lf 7046766629) (lf 1008916274136809539) (lf 7046766629) (lf 7046766629)) (node (lf 15503843527) (lf 8855337969871575646252) (lf 15503843527) (lf 15503843527)) (node (lf 7315693605) (lf 738678308946083848) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624500363) (lf 3391821) (lf 13624500363) (lf 13624500363)) (node (lf 16040419471) (lf 10201530392) (lf 16040419471) (lf 16040419471)) (node (lf 61028197556295) (lf 123159530176596) (lf 61028197556295) (lf 61028197556295)) (node (lf 15906726059) (lf 140748494503948) (lf 15906726059) (lf 15906726059))) (node (node (lf 10268893319) (lf 3383707) (lf 10268893319) (lf 10268893319)) (node (lf 66524279136281) (lf 8264916051025648255006) (lf 66524279136281) (lf 66524279136281)) (node (lf 102762974708232082422267924) (lf 9371900854828492554298) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 141303419363565) (lf 140751448309840) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 86441664369572064459407374) (lf 1144021519279570988) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17114341567) (lf 6863008542915004121128) (lf 17114341567) (lf 17114341567)) (node (lf 1826971) (lf 9372026969911710318676) (lf 1826971) (lf 1826971)) (node (lf 16846250171) (lf 140750642249788) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 13221666949) (lf 3162407) (lf 13221666949) (lf 13221666949)) (node (lf 1044928033423917192) (lf 1144046259834699888) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 110514274869385) (lf 1080958476622889004) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047274567) (lf 7674593206973476683784) (lf 7047274567) (lf 7047274567))) (node (node (lf 113810124955783) (lf 3539287) (lf 113810124955783) (lf 113810124955783)) (node (lf 925737) (lf 8264979098121896673304) (lf 925737) (lf 925737)) (node (lf 8781650092566125265038) (lf 9371783759039157452854) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 15906726061) (lf 801728704132038670) (lf 15906726061) (lf 15906726061))) (node (node (lf 10330573028832560971784) (lf 878307490654584856) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1531963) (lf 7527091324072197799966) (lf 1531963) (lf 1531963)) (node (lf 974871) (lf 8265069192104676802624) (lf 974871) (lf 974871)) (node (lf 7852679219) (lf 1062939679261163556) (lf 7852679219) (lf 7852679219))) (node (node (lf 123708011454617) (lf 13826023502) (lf 123708011454617) (lf 123708011454617)) (node (lf 4362575929) (lf 9371810772940340330536) (lf 4362575929) (lf 4362575929)) (node (lf 1827023) (lf 950352989393338382) (lf 1827023) (lf 1827023)) (node (lf 115457101795695841518534718) (lf 8707908152260916215888) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 11208417415) (lf 3424567) (lf 11208417415) (lf 11208417415)) (node (lf 1417261) (lf 9371657641756916432920) (lf 1417261) (lf 1417261)) (node (lf 5302231115) (lf 113262180548666) (lf 5302231115) (lf 5302231115)) (node (lf 66527500754985) (lf 7231979435594699227144) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 3422724115) (lf 3342691) (lf 3422724115) (lf 3422724115)) (node (lf 1089973376418857106) (lf 8265060162915189489688) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 62128917192781) (lf 9371873831031705026614) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826438291535) (lf 1153051256911921172) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 7969822190145161576596) (lf 864780749256523806) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 138001260109995) (lf 7822284265248361283614) (lf 138001260109995) (lf 138001260109995)) (node (lf 9076798002143725928598) (lf 9371864833728054919240) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8523817079) (lf 1062942977796046890) (lf 8523817079) (lf 8523817079))) (node (node (lf 95119098552453) (lf 17046683715) (lf 95119098552453) (lf 95119098552453)) (node (lf 1663171) (lf 9372026945722454507560) (lf 1663171) (lf 1663171)) (node (lf 843877) (lf 950367284923760682) (lf 843877) (lf 843877)) (lf 17248952513)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244301) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875298439) (lf 1144021520219095098) (lf 127005875298439) (lf 127005875298439)) (node (lf 8412634141899923931268) (lf 9371765739143089799212) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925283) (lf 140751447679056) (lf 1925283) (lf 1925283))) (node (node (lf 900812294652502150) (lf 3195205) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 59927477723149) (lf 8855211858086892765208) (lf 59927477723149) (lf 59927477723149)) (node (lf 100344827885064449117683724) (lf 139651399532616) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1049465172316979368) (lf 90170691190796) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 14295408773) (lf 3252619) (lf 14295408773) (lf 14295408773)) (node (lf 7010591510958326464662) (lf 7379454321087469649950) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1080987069898670280) (lf 900822188109135930) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16040911055) (lf 140749837697080) (lf 16040911055) (lf 16040911055))) (node (node (lf 10805797013) (lf 837764099630121004) (lf 10805797013) (lf 10805797013)) (node (lf 34638576148511) (lf 94569274638376) (lf 34638576148511) (lf 34638576148511)) (node (lf 761931) (lf 1144026463994839116) (lf 761931) (lf 761931)) (node (lf 2056315) (lf 9002866893062316474424) (lf 2056315) (lf 2056315)))) (node (node (node (lf 2483101701) (lf 3359007) (lf 2483101701) (lf 2483101701)) (node (lf 101716168335525) (lf 1008918479804039244) (lf 101716168335525) (lf 101716168335525)) (node (lf 1646665) (lf 8855355984270085161004) (lf 1646665) (lf 1646665)) (node (lf 15906709733) (lf 882793497022201864) (lf 15906709733) (lf 15906709733))) (node (node (lf 5167751181) (lf 3408207) (lf 5167751181) (lf 5167751181)) (node (lf 16040583311) (lf 7527091320773662916632) (lf 16040583311) (lf 16040583311)) (node (lf 100949364644900102929432590) (lf 131956428636256) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15772246187) (lf 140749434142732) (lf 15772246187) (lf 15772246187))) (node (node (lf 10671546503) (lf 3506559) (lf 10671546503) (lf 10671546503)) (node (lf 66524279021593) (lf 102265185058846) (lf 66524279021593) (lf 66524279021593)) (node (lf 972894631594852500) (lf 1080966173204283450) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 141303419363537) (lf 7231871364596804927524) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 8191075032088930599054) (lf 12483584058) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 140200551866551) (lf 9371765736944066543656) (lf 140200551866551) (lf 140200551866551)) (node (lf 2056395) (lf 1144037459111116896) (lf 2056395) (lf 2056395)) (node (lf 17248985325) (lf 140753326932028) (lf 17248985325) (lf 17248985325)))) (node (node (node (lf 1006706695) (lf 3326247) (lf 1006706695) (lf 1006706695)) (node (lf 10994520700901422022666) (lf 6198817661073102192664) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 114912455598217) (lf 105565330604086) (lf 114912455598217) (lf 114912455598217)) (node (lf 6912794663) (lf 1153014972222357512) (lf 6912794663) (lf 6912794663))) (node (node (lf 1006739465) (lf 3539291) (lf 1006739465) (lf 1006739465)) (node (lf 63225878470707) (lf 7527136356769936703512) (lf 63225878470707) (lf 63225878470707)) (node (lf 53331750412365) (lf 9371810780636921724982) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057823917) (lf 1098966279539032078) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 101715631349911) (lf 107212585238552) (lf 101715631349911) (lf 101715631349911)) (node (lf 33539064487979) (lf 9371765731446508404766) (lf 33539064487979) (lf 33539064487979)) (node (lf 1777863) (lf 8855392024062220468288) (lf 1777863) (lf 1777863)) (node (lf 16577880243) (lf 1153029267752779812) (lf 16577880243) (lf 16577880243))) (node (node (lf 352291) (lf 15033172035) (lf 352291) (lf 352291)) (node (lf 141300197744801) (lf 9371846801737359360040) (lf 141300197744801) (lf 141300197744801)) (node (lf 12986944728738600517712) (lf 122609506451536) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9445881521099734106334) (lf 1153051260938453072) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1677795335) (lf 3277113) (lf 1677795335) (lf 1677795335)) (node (lf 7315234859) (lf 7084306412609045069848) (lf 7315234859) (lf 7315234859)) (node (lf 13893214411) (lf 12483231802) (lf 13893214411) (lf 13893214411)) (node (lf 66528037642281) (lf 7674728314962298044424) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10403094675) (lf 3342697) (lf 10403094675) (lf 10403094675)) (node (lf 31339772796967) (lf 7822347312344609701912) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510223433) (lf 9371900852629469298742) (lf 6510223433) (lf 6510223433)) (node (lf 13503584177088541540430) (lf 1062939682751217700) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 1269787) (lf 1008913529518686238) (lf 1269787) (lf 1269787)) (node (lf 1126004372998013082) (lf 9371810767442782191646) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 8120901717) (lf 927851482454802504) (lf 8120901717) (lf 8120901717)) (node (lf 17114783987) (lf 8707691962986127622194) (lf 17114783987) (lf 17114783987))) (node (node (lf 8412490009117514285188) (lf 864791194952532022) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 46734143692805) (lf 105564659515436) (lf 46734143692805) (lf 46734143692805)) (node (lf 942183) (lf 1071972721200316458) (lf 942183) (lf 942183)) (lf 3162371)))) (node (node (node (node (lf 1597573) (lf 3178773) (lf 1597573) (lf 1597573)) (node (lf 31338833174565) (lf 1008913531800387648) (lf 31338833174565) (lf 31338833174565)) (node (lf 5302198343) (lf 7822257251347178405932) (lf 5302198343) (lf 5302198343)) (node (lf 8929278100447367282850) (lf 855758700151930888) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1812045835) (lf 3342661) (lf 1812045835) (lf 1812045835)) (node (lf 15839109290) (lf 102264782405656) (lf 15839109290) (lf 15839109290)) (node (lf 130305886871749) (lf 131955086458956) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449976939) (lf 104464342564876) (lf 7449976939) (lf 7449976939))) (node (node (lf 1677910023) (lf 3449251) (lf 1677910023) (lf 1677910023)) (node (lf 9076653869361651826838) (lf 9371702681051725103134) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728707) (lf 8855355991966666555450) (lf 1728707) (lf 1728707)) (node (lf 62129856946281) (lf 17181179964) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1310874) (lf 927836092177694764) (lf 1310874) (lf 1310874)) (node (lf 11732696719620923932726) (lf 109962437656616) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 1007699) (lf 9371900865823608832078) (lf 1007699) (lf 1007699)) (node (lf 2089211) (lf 8707800052675719594040) (lf 2089211) (lf 2089211)))) (node (node (node (lf 4630618117) (lf 3490079) (lf 4630618117) (lf 4630618117)) (node (lf 128105521160359) (lf 113262784872526) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729259970569) (lf 8855364991469339918380) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443613413) (lf 6125057697579801018376) (lf 16443613413) (lf 16443613413))) (node (node (lf 5301723147) (lf 3375445) (lf 5301723147) (lf 5301723147)) (node (lf 130854635782286) (lf 8855256894083166552088) (lf 130854635782286) (lf 130854635782286)) (node (lf 114912858300559) (lf 139654083887216) (lf 114912858300559) (lf 114912858300559)) (node (lf 13429734148749317144620) (lf 1062950674377408524) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1253401) (lf 774708756306296856) (lf 1253401) (lf 1253401)) (node (lf 106115288719513) (lf 113260301500446) (lf 106115288719513) (lf 106115288719513)) (node (lf 778329) (lf 8855337980866691924032) (lf 778329) (lf 778329)) (node (lf 141303419314385) (lf 765702100633337892) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10805829785) (lf 12886237248) (lf 10805829785) (lf 10805829785)) (node (lf 12819292319) (lf 8264979106917989695528) (lf 12819292319) (lf 12819292319)) (node (lf 6510321749) (lf 936823494854443016) (lf 6510321749) (lf 6510321749)) (node (lf 16779215084) (lf 8560226103384309628990) (lf 16779215084) (lf 16779215084)))) (node (node (node (lf 2617434119) (lf 3326251) (lf 2617434119) (lf 2617434119)) (node (lf 11611234443) (lf 6862900447727854010392) (lf 11611234443) (lf 11611234443)) (node (lf 128107132035209) (lf 116560447045686) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040911047) (lf 7231952413996934955016) (lf 16040911047) (lf 16040911047))) (node (node (lf 106505) (lf 3440993) (lf 106505) (lf 106505)) (node (lf 11289920815357025861650) (lf 7527172385566955733016) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 62127843434569) (lf 900819989085880374) (lf 62127843434569) (lf 62127843434569)) (node (lf 15906676941) (lf 8707691943194918322190) (lf 15906676941) (lf 15906676941))) (node (node (lf 101715094446217) (lf 878296495940796446) (lf 101715094446217) (lf 101715094446217)) (node (lf 32439015923739) (lf 7822257243650597011486) (lf 32439015923739) (lf 32439015923739)) (node (lf 2023635) (lf 1080969471739166784) (lf 2023635) (lf 2023635)) (node (lf 66528306159701) (lf 1044926379994873894) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1400995) (lf 16107044931) (lf 1400995) (lf 1400995)) (node (lf 1153027620231119008) (lf 918826691014000680) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1585320401457315920) (lf 122606552842276) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 9408965512754617893054) (lf 1153052362060709992) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4899151881) (lf 3195197) (lf 4899151881) (lf 4899151881)) (node (lf 33538124898317) (lf 7822176175558769311768) (lf 33538124898317) (lf 33538124898317)) (node (lf 13893197963) (lf 113262583201856) (lf 13893197963) (lf 13893197963)) (node (lf 108807751488355205487820840) (lf 8707800026287440527368) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1220629) (lf 3244397) (lf 1220629) (lf 1220629)) (node (lf 30239992635415) (lf 8265096191712208519192) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709085573325) (lf 1080963974181027894) (lf 123709085573325) (lf 123709085573325)) (node (lf 16175194347) (lf 93469226270762) (lf 16175194347) (lf 16175194347))) (node (node (lf 3959644179) (lf 1144021518340046878) (lf 3959644179) (lf 3959644179)) (node (lf 1423172670715281452) (lf 7600977379558972555294) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 6510288921) (lf 9371900862525073948744) (lf 6510288921) (lf 6510288921)) (node (lf 16577781943) (lf 1153035865762168882) (lf 16577781943) (lf 16577781943))) (node (node (lf 10846928731713944436742) (lf 927841584031490102) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 97926681115941660810297348) (lf 116559775957036) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 106994141370981130044981282) (lf 1004417078461595704) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3227907)))) (node (node (node (node (lf 1597575) (lf 3277079) (lf 1597575) (lf 1597575)) (node (lf 7046766631) (lf 1144021520621748288) (lf 7046766631) (lf 7046766631)) (node (lf 98531217785703672605851654) (lf 9371783753541599313964) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047258181) (lf 7010402333927667777544) (lf 7047258181) (lf 7047258181))) (node (node (lf 10403045515) (lf 3408201) (lf 10403045515) (lf 10403045515)) (node (lf 11476983951) (lf 113259898847256) (lf 11476983951) (lf 11476983951)) (node (lf 129756332400842) (lf 123159127523406) (lf 129756332400842) (lf 129756332400842)) (node (lf 7449960491) (lf 747687700647411724) (lf 7449960491) (lf 7449960491))) (node (node (lf 3691241495) (lf 3187075) (lf 3691241495) (lf 3691241495)) (node (lf 35737953558553) (lf 7379472335485979164702) (lf 35737953558553) (lf 35737953558553)) (node (lf 64327135043605) (lf 927843785873408058) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584194665) (lf 140750643003460) (lf 7584194665) (lf 7584194665))) (node (node (lf 10551960965571011592206) (lf 1008913530458210348) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953575607) (lf 123156577386536) (lf 12953575607) (lf 12953575607)) (node (lf 1007643) (lf 1144027563506466894) (lf 1007643) (lf 1007643)) (node (lf 17114816755) (lf 1153049060304551992) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 10000343173) (lf 3227941) (lf 10000343173) (lf 10000343173)) (node (lf 128104447385737) (lf 1080987068958376032) (lf 128104447385737) (lf 128104447385737)) (node (lf 99135754527527676485877768) (lf 9371900847131911159852) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443547813) (lf 8560027915313891016712) (lf 16443547813) (lf 16443547813))) (node (node (lf 10671480971) (lf 3359063) (lf 10671480971) (lf 10671480971)) (node (lf 7583834157) (lf 7379535382582227583000) (lf 7583834157) (lf 7583834157)) (node (lf 131405532717199) (lf 7600896327959819272246) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175177963) (lf 17180360716) (lf 16175177963) (lf 16175177963))) (node (node (lf 10330573011789929414664) (lf 878301993096364056) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105565532897448) (lf 10604183582) (lf 105565532897448) (lf 105565532897448)) (node (lf 680007) (lf 8855355995265201438784) (lf 680007) (lf 680007)) (node (lf 1153054011731804368) (lf 8560118002699601379364) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 123708011454623) (lf 13423370312) (lf 123708011454623) (lf 123708011454623)) (node (lf 9371810785588751548574) (lf 7379562412976084877352) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 778319) (lf 122606552645644) (lf 778319) (lf 778319)) (node (lf 14093884496544902529118) (lf 1153052359242137662) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 11208302727) (lf 3162419) (lf 11208302727) (lf 11208302727)) (node (lf 129204227498123) (lf 7822131139562495524888) (lf 129204227498123) (lf 129204227498123)) (node (lf 8560262138234951729288) (lf 139650191573046) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9076870068535266164902) (lf 936823494652952584) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1225023080049508360) (lf 3539297) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 133603213598867) (lf 8855337958876459368472) (lf 133603213598867) (lf 133603213598867)) (node (lf 7583965263) (lf 9371864823832450269238) (lf 7583965263) (lf 7583965263)) (node (lf 1957999) (lf 8781695092272004923406) (lf 1957999) (lf 1957999))) (node (node (lf 119307817394313) (lf 13087522846) (lf 119307817394313) (lf 119307817394313)) (node (lf 105015911276715) (lf 9371783745845017919518) (lf 105015911276715) (lf 105015911276715)) (node (lf 1826967) (lf 7822338331533634011208) (lf 1826967) (lf 1826967)) (node (lf 16443662549) (lf 7674728331454972461094) (lf 16443662549) (lf 16443662549))) (node (node (lf 10773348923201055662114) (lf 983107) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 565315) (lf 8855392010868080934952) (lf 565315) (lf 565315)) (node (lf 1153045214564909264) (lf 950357389318963242) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 141304358904033))) (node (node (node (lf 110511187370119) (lf 3211583) (lf 110511187370119) (lf 110511187370119)) (node (lf 3020201997) (lf 9371702677753190219800) (lf 3020201997) (lf 3020201997)) (node (lf 42336231399437) (lf 12885884992) (lf 42336231399437) (lf 42336231399437)) (node (lf 128108608430249) (lf 1153049057083326472) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10182981044251920580612) (lf 3211631) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 93696104730989123407757334) (lf 8855446045267516456984) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 132506252353743) (lf 7527136375461634375738) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203907735759) (lf 140748898172970) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1269907) (lf 1144021519011135528) (lf 1269907) (lf 1269907)) (node (lf 173727132655660) (lf 8855392005370522796062) (lf 173727132655660) (lf 173727132655660)) (node (lf 15101272277) (lf 1144024264971583560) (lf 15101272277) (lf 15101272277)) (node (lf 66528440295481) (lf 936849882932019256) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12282306727) (lf 878307492936286266) (lf 12282306727) (lf 12282306727)) (node (lf 112713432342661) (lf 139649520484396) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876163) (lf 129757338239036) (lf 1876163) (lf 1876163)) (lf 3318163))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 155653) (lf 155653)) (node (lf 12282290311) (lf 102262634995770) (lf 12282290311) (lf 12282290311)) (node (lf 117111747289221) (lf 8264961094718503436332) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892515) (lf 950373883335802942) (lf 1892515) (lf 1892515))) (node (node (lf 756688309476966532) (lf 3522881) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 33538124849165) (lf 7600833261072361553944) (lf 33538124849165) (lf 33538124849165)) (node (lf 59928551661581) (lf 123158724870216) (lf 59928551661581) (lf 59928551661581)) (node (lf 1080992019110461640) (lf 855761998686830604) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 14295408787) (lf 3228021) (lf 14295408787) (lf 14295408787)) (node (lf 105015642841239) (lf 1143997876692516888) (lf 105015642841239) (lf 105015642841239)) (node (lf 1008921229322191048) (lf 7822320309438543102010) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16040943823) (lf 855785095008075832) (lf 16040943823) (lf 16040943823))) (node (node (lf 12550660251) (lf 819749701120606252) (lf 12550660251) (lf 12550660251)) (node (lf 35738356211743) (lf 1080950780041494558) (lf 35738356211743) (lf 35738356211743)) (node (lf 14564270233) (lf 9371954907919625748556) (lf 14564270233) (lf 14564270233)) (node (lf 113643491687329514818043960) (lf 7674701319752812838968) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 7158066364012550996100) (lf 3490073) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825541129) (lf 109964249989192) (lf 3825541129) (lf 3825541129)) (node (lf 13893165191) (lf 9371846803936382615596) (lf 13893165191) (lf 13893165191)) (node (lf 7852564549) (lf 747685508200841224) (lf 7852564549) (lf 7852564549))) (node (node (lf 909820593553129611) (lf 3440973) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 12819161231) (lf 139648178307096) (lf 12819161231) (lf 12819161231)) (node (lf 100949364644900102929465414) (lf 131955623329876) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16846282987) (lf 93462515236876) (lf 16846282987) (lf 16846282987))) (node (node (lf 12282175639) (lf 3408255) (lf 12282175639) (lf 12282175639)) (node (lf 35737953443865) (lf 8855211861385427648542) (lf 35737953443865) (lf 35737953443865)) (node (lf 134704738771093) (lf 8855446063959214129210) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507192107217) (lf 140753058922600) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 88521357582479) (lf 12215148598) (lf 88521357582479) (lf 88521357582479)) (node (lf 140200686117023) (lf 7084369471799921393704) (lf 140200686117023) (lf 140200686117023)) (node (lf 1728715) (lf 1144030862041350228) (lf 1728715) (lf 1728715)) (node (lf 17249034485) (lf 1062963868517138492) (lf 17249034485) (lf 17249034485)))) (node (node (node (lf 13221798021) (lf 3211559) (lf 13221798021) (lf 13221798021)) (node (lf 1044936279962468488) (lf 139646433427491) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 128107132035271) (lf 9372026947921477763116) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047274535) (lf 8560036922513145774088) (lf 7047274535) (lf 7047274535))) (node (node (lf 13892706439) (lf 3359067) (lf 13892706439) (lf 13892706439)) (node (lf 925761) (lf 8855274908481676066840) (lf 925761) (lf 925761)) (node (lf 8781650092016033906830) (lf 7527136373262611120182) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 130307900154029) (lf 828750301896310798) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 88520954929301) (lf 918841536568459288) (lf 88520954929301) (lf 88520954929301)) (node (lf 34638710399027) (lf 7822239229252087496734) (lf 34638710399027) (lf 34638710399027)) (node (lf 103367511432038938879508502) (lf 927847084408291392) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16577896691) (lf 1071946878650122276) (lf 16577896691) (lf 16577896691))) (node (node (lf 1008911880453079192) (lf 14228414548) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1441187619047702584) (lf 7527172394363048755240) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 2089183) (lf 1071979316391034894) (lf 2089183) (lf 2089183)) (node (lf 141304358985975) (lf 8781695128555888640080) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 13356032135) (lf 3506487) (lf 13356032135) (lf 13356032135)) (node (lf 3020251173) (lf 92369177608216) (lf 3020251173) (lf 3020251173)) (node (lf 7181279307) (lf 116560715481146) (lf 7181279307) (lf 7181279307)) (node (lf 66528037642341) (lf 7674701293364533772296) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1812127763) (lf 3178857) (lf 1812127763) (lf 1812127763)) (node (lf 8929061901273685835922) (lf 8855355973274968883224) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6510223437) (lf 8265096208204882935862) (lf 6510223437) (lf 6510223437)) (node (lf 13503584177088541573222) (lf 765702107344224292) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 7969822186296669536392) (lf 878307491057238046) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 855786745484361882) (lf 8265006123018195828766) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1777753) (lf 7822347338732888768584) (lf 1777753) (lf 1777753)) (node (lf 8121147447) (lf 140748897353770) (lf 8121147447) (lf 8121147447))) (node (node (lf 125905692598437) (lf 17047249022) (lf 125905692598437) (lf 125905692598437)) (node (lf 1613893) (lf 1144006672785539112) (lf 1613893) (lf 1613893)) (node (lf 876645) (lf 950373881993625642) (lf 876645) (lf 876645)) (lf 17248821441)))) (node (node (node (node (lf 1106053) (lf 3293453) (lf 1106053) (lf 1106053)) (node (lf 8486322021408760414342) (lf 900825489529700416) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8412670170696942895236) (lf 7379535393577343860780) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990851) (lf 140753462091886) (lf 1990851) (lf 1990851))) (node (node (lf 900812294652502148) (lf 3227973) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 130303739125925) (lf 774702706844860440) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939109294114947084) (lf 113263388508236) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1080992019110232232) (lf 93469226123276) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 954846693886673028) (lf 3375481) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9076653869361651925158) (lf 8264898036627138740254) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1080987069898653896) (lf 9371846811632964010042) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 17114718415) (lf 104464342564924) (lf 17114718415) (lf 17114718415))) (node (node (lf 10738679956) (lf 878304193461829676) (lf 10738679956) (lf 10738679956)) (node (lf 69823216705591) (lf 100066832859176) (lf 69823216705591) (lf 69823216705591)) (node (lf 1007709) (lf 8265096221399022469198) (lf 1007709) (lf 1007709)) (node (lf 8523833459) (lf 1153025970560024632) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 4630585349) (lf 3408159) (lf 4630585349) (lf 4630585349)) (node (lf 92919941079177) (lf 112163273244748) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729259987013) (lf 918828890037256236) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443580645) (lf 936836692550746120) (lf 16443580645) (lf 16443580645))) (node (node (lf 9887797121270128132100) (lf 3440975) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 104465014505614) (lf 7600878297068635340824) (lf 104465014505614) (lf 104465014505614)) (node (lf 100949364644899552838074382) (lf 15033368672) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1941613) (lf 101159096745996) (lf 1941613) (lf 1941613))) (node (node (lf 12282224791) (lf 3539327) (lf 12282224791) (lf 12282224791)) (node (lf 11511056563710617518104) (lf 105563719991326) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1098997070630109332) (lf 9372026955618059157562) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 141303419347177) (lf 7674593222366639472676) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 8191210140627843104918) (lf 12482797626) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819325087) (lf 7084387486198430908456) (lf 12819325087) (lf 12819325087)) (node (lf 1663131) (lf 1144046255204139120) (lf 1663131) (lf 1663131)) (node (lf 140754267570412) (lf 140753461166140) (lf 140754267570412) (lf 140754267570412)))) (node (node (node (lf 2617319431) (lf 3162411) (lf 2617319431) (lf 2617319431)) (node (lf 10994736881380184383522) (lf 6346391613663047041048) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 128107668906181) (lf 109963377180726) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040927463) (lf 7674647250169005228040) (lf 16040927463) (lf 16040927463))) (node (node (lf 122893) (lf 3318163) (lf 122893) (lf 122893)) (node (lf 11289668611578869858322) (lf 8265006119719660945432) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 62127843434573) (lf 7822320307239519846454) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175177933) (lf 140748226936846) (lf 16175177933) (lf 16175177933))) (node (node (lf 88520954912905) (lf 1144003925751349272) (lf 88520954912905) (lf 88520954912905)) (node (lf 33539064487963) (lf 7084387480700872769566) (lf 33539064487963) (lf 33539064487963)) (node (lf 2023641) (lf 954868682172563520) (lf 2023641) (lf 2023641)) (node (lf 16846315699) (lf 7674674288259443916838) (lf 16846315699) (lf 16846315699))) (node (node (lf 417827) (lf 15033983072) (lf 417827) (lf 417827)) (node (lf 141300197695649) (lf 7822338313941447966760) (lf 141300197695649) (lf 141300197695649)) (node (lf 12986944728738600517712) (lf 17181179987) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9445881521099733975230) (lf 1153052360450097232) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1677795333) (lf 3391803) (lf 1677795333) (lf 1677795333)) (node (lf 33538124898341) (lf 7379454317788934766616) (lf 33538124898341) (lf 33538124898341)) (node (lf 15772262603) (lf 139650460008506) (lf 15772262603) (lf 15772262603)) (node (lf 62129453998121) (lf 8560172030501967134728) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 12013707411) (lf 3391851) (lf 12013707411) (lf 12013707411)) (node (lf 34638441930791) (lf 8265069170114444247064) (lf 34638441930791) (lf 34638441930791)) (node (lf 7583965257) (lf 8855446061760190873654) (lf 7583965257) (lf 7583965257)) (node (lf 13503584176538450182222) (lf 140748495519780) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 2080595987) (lf 1080971123556745246) (lf 2080595987) (lf 2080595987)) (node (lf 1126002723126591642) (lf 8855337962174994251806) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 5973385241) (lf 8265096218100487585864) (lf 5973385241) (lf 5973385241)) (node (lf 16577880247) (lf 1153022671622438962) (lf 16577880247) (lf 16577880247))) (node (node (lf 1026913085091496068) (lf 878307492667850806) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 55531042086981) (lf 109962706092076) (lf 55531042086981) (lf 55531042086981)) (node (lf 843843) (lf 1098994318964588586) (lf 843843) (lf 843843)) (lf 3187075)))) (node (node (node (node (lf 1138823) (lf 3227925) (lf 1138823) (lf 1138823)) (node (lf 57727112241189) (lf 1080971125838446656) (lf 57727112241189) (lf 57727112241189)) (node (lf 6912811079) (lf 8264979109117012951084) (lf 6912811079) (lf 6912811079)) (node (lf 1876069) (lf 936823494652559368) (lf 1876069) (lf 1876069))) (node (node (lf 2885787659) (lf 3211591) (lf 2885787659) (lf 2885787659)) (node (lf 129753983303844) (lf 105563317338136) (lf 129753983303844) (lf 129753983303844)) (node (lf 130306155323589) (lf 13691191372) (lf 130306155323589) (lf 130306155323589)) (node (lf 8255283307) (lf 114359947362316) (lf 8255283307) (lf 8255283307))) (node (node (lf 3691192343) (lf 3473785) (lf 3691192343) (lf 3691192343)) (node (lf 9076653868811560468630) (lf 94568603549726) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990867) (lf 918836586618650682) (lf 1990867) (lf 1990867)) (node (lf 7584211053) (lf 936853186835775550) (lf 7584211053) (lf 7584211053))) (node (node (lf 1261716) (lf 954857689941966892) (lf 1261716) (lf 1261716)) (node (lf 106115691405495) (lf 112161460944936) (lf 106115691405495) (lf 106115691405495)) (node (lf 679963) (lf 8855446074954330406990) (lf 679963) (lf 679963)) (node (lf 2056435) (lf 9002947957855609290808) (lf 2056435) (lf 2056435)))) (node (node (node (lf 2483200005) (lf 3522847) (lf 2483200005) (lf 2483200005)) (node (lf 128104447402121) (lf 1080980471888609364) (lf 128104447402121) (lf 128104447402121)) (node (lf 57730333810761) (lf 8265096202707324796972) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906676933) (lf 6789140484234552836104) (lf 15906676933) (lf 15906676933))) (node (node (lf 2080497671) (lf 3391829) (lf 2080497671) (lf 2080497671)) (node (lf 130854635749518) (lf 819738703118647320) (lf 130854635749518) (lf 130854635749518)) (node (lf 114912858267791) (lf 17046683768) (lf 114912858267791) (lf 114912858267791)) (node (lf 110016382146554406048989228) (lf 140749836845068) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 31337759301641) (lf 878296495538143256) (lf 31337759301641) (lf 31337759301641)) (node (lf 101717107875993) (lf 116558836432926) (lf 101717107875993) (lf 101717107875993)) (node (lf 729159) (lf 900825486644019264) (lf 729159) (lf 729159)) (node (lf 1153054011731837160) (lf 8707628904894762926116) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 12953329823) (lf 12885450816) (lf 12953329823) (lf 12953329823)) (node (lf 17114325175) (lf 8855274917277769089064) (lf 17114325175) (lf 17114325175)) (node (lf 6510321741) (lf 950373879711924232) (lf 6510321741) (lf 6510321741)) (node (lf 17181868268) (lf 8707800055974254477374) (lf 17181868268) (lf 17181868268)))) (node (node (node (lf 4765048839) (lf 3178801) (lf 4765048839) (lf 4765048839)) (node (lf 15772000427) (lf 7084261376612771282968) (lf 15772000427) (lf 15772000427)) (node (lf 8560262142083443769540) (lf 123157516910646) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040911015) (lf 7674674271766769500168) (lf 16040911015) (lf 16040911015))) (node (node (lf 5435924489) (lf 3473761) (lf 5435924489) (lf 5435924489)) (node (lf 102816619585683) (lf 7600959361861928157208) (lf 102816619585683) (lf 102816619585683)) (node (lf 5436465225) (lf 9371846809433940754486) (lf 5436465225) (lf 5436465225)) (node (lf 15906676909) (lf 936826793187835918) (lf 15906676909) (lf 15906676909))) (node (node (lf 119307280490633) (lf 10603487262) (lf 119307280490633) (lf 119307280490633)) (node (lf 94905178124558541550665754) (lf 8264979101420431556638) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1728663) (lf 9372026958916594040896) (lf 1728663) (lf 1728663)) (node (lf 66528306045013) (lf 1062940778772791334) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1466531) (lf 16107724912) (lf 1466531) (lf 1466531)) (node (lf 140750441922720) (lf 9371864816135868874792) (lf 140750441922720) (lf 140750441922720)) (node (lf 123709622460577) (lf 1004417077119418404) (lf 123709622460577) (lf 123709622460577)) (node (lf 17249067249) (lf 1153052362329145452) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 4899282953) (lf 3244349) (lf 4899282953) (lf 4899282953)) (node (lf 59927477723179) (lf 8264898033328603856920) (lf 59927477723179) (lf 59927477723179)) (node (lf 8634004080183119200394) (lf 116561118134336) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 108807456308923179341512744) (lf 8781587002582412951560) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 46730922074131) (lf 3309933) (lf 46730922074131) (lf 46730922074131)) (node (lf 65424633258023) (lf 8855392002071987912728) (lf 65424633258023) (lf 65424633258023)) (node (lf 132505178595533) (lf 9372026953419035902006) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203907735783) (lf 855777398426681386) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 3959644171) (lf 13087604776) (lf 3959644171) (lf 3959644171)) (node (lf 1423172670715281452) (lf 8855355976573503766558) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 8120901705) (lf 8855446071655795523656) (lf 8120901705) (lf 8120901705)) (node (lf 1144050111280365750) (lf 1153049059901898802) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 10847144912192706764834) (lf 1008913531129298998) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 97926681115943859833552900) (lf 123156845821996) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892581) (lf 140751649833016) (lf 1892581) (lf 1892581)) (lf 3252619)))) (node (node (node (node (lf 1204363) (lf 3375385) (lf 1204363) (lf 1204363)) (node (lf 57727112241161) (lf 918844288233209928) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893181639) (lf 7527172396562072010796) (lf 13893181639) (lf 13893181639)) (node (lf 7047258149) (lf 7674485120582419595272) (lf 7047258149) (lf 7047258149))) (node (node (lf 11476787339) (lf 3424585) (lf 11476787339) (lf 11476787339)) (node (lf 16040419495) (lf 116558433779736) (lf 16040419495) (lf 16040419495)) (node (lf 129756131049668) (lf 131955220676686) (lf 129756131049668) (lf 129756131049668)) (node (lf 109412288176133265261412394) (lf 765702099425329164) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 84022336846697872777953286) (lf 3219847) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 66524816023607) (lf 7527046288075924013086) (lf 66524816023607) (lf 66524816023607)) (node (lf 102762974726248130400632900) (lf 8265096210403906191418) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584194641) (lf 1044949473497514064) (lf 7584194641) (lf 7584194641))) (node (node (lf 10551960982613777399830) (lf 1080958479508570156) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115691372703) (lf 131952670539816) (lf 106115691372703) (lf 106115691372703)) (node (lf 104576584825608356753915930) (lf 1008922872817385556) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114816747) (lf 1153051259327840312) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 11074084997) (lf 3260709) (lf 11074084997) (lf 11074084997)) (node (lf 128105521160329) (lf 123158389522528) (lf 128105521160329) (lf 128105521160329)) (node (lf 99135754527527676485861384) (lf 8855446056262632734764) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15369543845) (lf 8707601867903835865096) (lf 15369543845) (lf 15369543845))) (node (node (lf 113810124955787) (lf 3408215) (lf 113810124955787) (lf 113810124955787)) (node (lf 925741) (lf 7527109335172172431384) (lf 925741) (lf 925741)) (node (lf 8781650092566125297862) (lf 8264979114614571089974) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507057873101) (lf 140750239547404) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10330573028832560988180) (lf 837753097467224088) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 105565532897432) (lf 139648580960286) (lf 105565532897432) (lf 105565532897432)) (node (lf 778263) (lf 918839885153534016) (lf 778263) (lf 778263)) (node (lf 1153054011597586640) (lf 8707691955289546227748) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 12953329817) (lf 13691543628) (lf 12953329817) (lf 12953329817)) (node (lf 1581121) (lf 8265006128515753967656) (lf 1581121) (lf 1581121)) (node (lf 1040479) (lf 116009885581324) (lf 1040479) (lf 1040479)) (node (lf 14093884496544902398014) (lf 1153035866970128452) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 13355786375) (lf 3195187) (lf 13355786375) (lf 13355786375)) (node (lf 12550758539) (lf 8264852997332330070040) (lf 12550758539) (lf 12550758539)) (node (lf 8560262142083443769480) (lf 105565599039546) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1908841) (lf 1044909887320457224) (lf 1908841) (lf 1908841))) (node (node (lf 1204243) (lf 3162467) (lf 1204243) (lf 1204243)) (node (lf 837769598262853778) (lf 900803496411463704) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 53331750395977) (lf 7822347328837284118582) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826572574827) (lf 140748226986004) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 119309428072601) (lf 819744752982736926) (lf 119309428072601) (lf 119309428072601)) (node (lf 105015911211163) (lf 7379562407478526738462) (lf 105015911211163) (lf 105015911211163)) (node (lf 2023623) (lf 8265060189303468556360) (lf 2023623) (lf 2023623)) (node (lf 16443547861) (lf 1153029267886997542) (lf 16443547861) (lf 16443547861))) (node (node (lf 88255274378863047984037892) (lf 1597560) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 581699) (lf 1008898683561574440) (lf 581699) (lf 581699)) (node (lf 1013431976446263456) (lf 950360687853895722) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 141304358904001))) (node (node (node (lf 110512261111943) (lf 3350935) (lf 110512261111943) (lf 110512261111943)) (node (lf 7315234853) (lf 94568200896536) (lf 7315234853) (lf 7315234853)) (node (lf 44535388872717) (lf 139650862661696) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789388489) (lf 1153051256106614792) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1243039678052057092) (lf 3285391) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 105015777091763) (lf 1008889887468552216) (lf 105015777091763) (lf 105015777091763)) (node (lf 123709085556937) (lf 8265006138411358617658) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114734831) (lf 97867272781874) (lf 17114734831) (lf 17114734831))) (node (node (lf 1269899) (lf 11543085091) (lf 1269899) (lf 1269899)) (node (lf 1564735) (lf 954849990474891294) (lf 1564735) (lf 1564735)) (node (lf 14564368585) (lf 8265069198701746569292) (lf 14564368585) (lf 14564368585)) (node (lf 66528306077753) (lf 1044936275599523896) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 11342766215) (lf 954870335869190202) (lf 11342766215) (lf 11342766215)) (node (lf 125908377215173) (lf 6863008545114027376684) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876131) (lf 17180549180) (lf 1876131) (lf 1876131)) (lf 3326211))))) (node (node (node (node (node (lf 90119) (lf 3383707) (lf 90119) (lf 90119)) (node (lf 15503646887) (lf 107214866939962) (lf 15503646887) (lf 15503646887)) (node (lf 8412670172896167502018) (lf 8855256905078282829868) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990891) (lf 140751649882174) (lf 1990891) (lf 1990891))) (node (node (lf 900803497552822404) (lf 3547567) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 59927477723173) (lf 7822194189957278826520) (lf 59927477723173) (lf 59927477723173)) (node (lf 100344827939109294114947140) (lf 131954818023496) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1080992019110461608) (lf 936826793187459084) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 10268876933) (lf 3277173) (lf 10268876933) (lf 10268876933)) (node (lf 105015642742935) (lf 92369580261406) (lf 105015642742935) (lf 105015642742935)) (node (lf 1080978823360118984) (lf 8265042167208377647162) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 140203773452495) (lf 882806692772347960) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12550627475) (lf 878301994438541356) (lf 12550627475) (lf 12550627475)) (node (lf 69823350956087) (lf 9372026940224896368670) (lf 69823350956087) (lf 69823350956087)) (node (lf 1008925627771322520) (lf 1080976068808933452) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 13872496543862660726840) (lf 8560145035292481929272) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 1089541) (lf 3522841) (lf 1089541) (lf 1089541)) (node (lf 7046897705) (lf 1144024269602144328) (lf 7046897705) (lf 7046897705)) (node (lf 15503777927) (lf 7600977387255553949740) (lf 15503777927) (lf 15503777927)) (node (lf 7852564517) (lf 828750301493657608) (lf 7852564517) (lf 7852564517))) (node (node (lf 5167489035) (lf 3457357) (lf 5167489035) (lf 5167489035)) (node (lf 16040583335) (lf 6863008534118911098904) (lf 16040583335) (lf 16040583335)) (node (lf 100948774286038799349235726) (lf 14228062292) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943819) (lf 1062942977795899404) (lf 16040943819) (lf 16040943819))) (node (node (lf 10671546515) (lf 3441023) (lf 10671546515) (lf 10671546515)) (node (lf 66524816023593) (lf 774706005379743774) (lf 66524816023593) (lf 66524816023593)) (node (lf 134704470204565) (lf 1008908579166224442) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419363561) (lf 6789149506826970382372) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 105014166282383) (lf 13087719478) (lf 105014166282383) (lf 105014166282383)) (node (lf 12819325111) (lf 8264961092519480180776) (lf 12819325111) (lf 12819325111)) (node (lf 2056403) (lf 1080987063925211232) (lf 2056403) (lf 2056403)) (node (lf 17249034477) (lf 140751447654460) (lf 17249034477) (lf 17249034477)))) (node (node (node (lf 882795696851320965) (lf 3227943) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 1044936279962452104) (lf 139646433427523) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 119311039013061) (lf 1144008871808794668) (lf 119311039013061) (lf 119311039013061)) (node (lf 7449927719) (lf 1153012773199069192) (lf 7449927719) (lf 7449927719))) (node (node (lf 13892837519) (lf 3391835) (lf 13892837519) (lf 13892837519)) (node (lf 1369155863667114024) (lf 837753101628162072) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 1712209) (lf 7600923349557583544374) (lf 1712209) (lf 1712209)) (node (lf 16175177957) (lf 87970460172302) (lf 16175177957) (lf 16175177957))) (node (node (lf 101715094462613) (lf 1008913529116033048) (lf 101715094462613) (lf 101715094462613)) (node (lf 34638710399019) (lf 8264961087021922041886) (lf 34638710399019) (lf 34638710399019)) (node (lf 1777875) (lf 9371873836529263165504) (lf 1777875) (lf 1777875)) (node (lf 16443662515) (lf 140748494700580) (lf 16443662515) (lf 16443662515))) (node (node (lf 303139) (lf 14228676692) (lf 303139) (lf 303139)) (node (lf 106115691389089) (lf 8855337967672552390696) (lf 106115691389089) (lf 106115691389089)) (node (lf 1826975) (lf 116009886548010) (lf 1826975) (lf 1826975)) (node (lf 141304358953199) (lf 1153049061915164752) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 7305658333200028598407) (lf 3178809) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4094009387) (lf 6715371531134182948888) (lf 4094009387) (lf 4094009387)) (node (lf 7181295691) (lf 123157785346106) (lf 7181295691) (lf 7181295691)) (node (lf 66527500738633) (lf 8707718961494147710984) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 3422740499) (lf 3211625) (lf 3422740499) (lf 3422740499)) (node (lf 1499191) (lf 918817894920978456) (lf 1499191) (lf 1499191)) (node (lf 7583965261) (lf 8855392018564662329398) (lf 7583965261) (lf 7583965261)) (node (lf 13503521126143666995278) (lf 90170691387428) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 7969822190145161576584) (lf 918841536971112478) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1126004372998078634) (lf 8855301933377975222302) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6510288981) (lf 8265069196502723313736) (lf 6510288981) (lf 6510288981)) (node (lf 8523800691) (lf 1153025969620500522) (lf 8523800691) (lf 8523800691))) (node (node (lf 774711505958748292) (lf 837769597188259894) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 46734412161093) (lf 100067101294636) (lf 46734412161093) (lf 46734412161093)) (node (lf 942181) (lf 1044951123436044330) (lf 942181) (lf 942181)) (lf 141303419248833)))) (node (node (node (node (lf 1138821) (lf 3326221) (lf 1138821) (lf 1138821)) (node (lf 1384489) (lf 918841539252813888) (lf 1384489) (lf 1384489)) (node (lf 8412670172895966150788) (lf 7527109346167288709164) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990819) (lf 639585914816921608) (lf 1990819) (lf 1990819))) (node (node (lf 1138699) (lf 3260741) (lf 1138699) (lf 1138699)) (node (lf 11611226276) (lf 9371720692151699734552) (lf 11611226276) (lf 11611226276)) (node (lf 100344827939109294114897932) (lf 116561923440716) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1080992018976014504) (lf 101165807632396) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1237015) (lf 3408249) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925142) (lf 8855193846986918133790) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 696403) (lf 7822338323837052616762) (lf 696403) (lf 696403)) (node (lf 9372026984762366017742) (lf 114359947362364) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10738679956) (lf 918828892922937388) (lf 10738679956) (lf 10738679956)) (node (lf 69823216705567) (lf 102265856147496) (lf 69823216705567) (lf 69823216705567)) (node (lf 761883) (lf 8855392031758801862734) (lf 761883) (lf 761883)) (node (lf 8523833451) (lf 1153029269094957112) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 1409392645) (lf 3440927) (lf 1409392645) (lf 1409392645)) (node (lf 128104447402149) (lf 1144026468625399884) (lf 128104447402149) (lf 128104447402149)) (node (lf 40136939708425) (lf 9371864818334892130348) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241477) (lf 1044923083607834632) (lf 15638241477) (lf 15638241477))) (node (node (lf 1171471) (lf 3457359) (lf 1171471) (lf 1171471)) (node (lf 130854635782310) (lf 7822239225953552613400) (lf 130854635782310) (lf 130854635782310)) (node (lf 114912858300615) (lf 139653010145376) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129722712141) (lf 855785088431357964) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 12282159239) (lf 139651063988259) (lf 12282159239) (lf 12282159239)) (node (lf 11511308769138242404392) (lf 109961766567966) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1098995421161226388) (lf 1144016568390189114) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 132507057856721) (lf 8560036937906308562980) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 8191210140627843104910) (lf 13087752250) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114325179) (lf 7379535391378320605224) (lf 17114325179) (lf 17114325179)) (node (lf 2056347) (lf 950352988990685192) (lf 2056347) (lf 2056347)) (node (lf 17181917428) (lf 140753863868476) (lf 17181917428) (lf 17181917428)))) (node (node (node (lf 2617368583) (lf 3195179) (lf 2617368583) (lf 2617368583)) (node (lf 10994736873683535806474) (lf 86871619387416) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 128106595131529) (lf 112162400469046) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257831) (lf 1153019370268934152) (lf 15638257831) (lf 15638257831))) (node (node (lf 122889) (lf 3375457) (lf 122889) (lf 122889)) (node (lf 11289920815357227327522) (lf 864774699392434200) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 5436465229) (lf 8265042165009354391606) (lf 5436465229) (lf 5436465229)) (node (lf 16175177901) (lf 1153019370671587342) (lf 16175177901) (lf 16175177901))) (node (node (lf 101715631349909) (lf 1144021517937393688) (lf 101715631349909) (lf 101715631349909)) (node (lf 67624059232307) (lf 7379535385880762466334) (lf 67624059232307) (lf 67624059232307)) (node (lf 1777815) (lf 1008911877701107776) (lf 1777815) (lf 1777815)) (node (lf 9224480056519836713138) (lf 8560118003799113007142) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1351843) (lf 16107044899) (lf 1351843) (lf 1351843)) (node (lf 106115624272032) (lf 8265060171711282511912) (lf 106115624272032) (lf 106115624272032)) (node (lf 1585320401457348696) (lf 17181179999) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9445881521099197104318) (lf 8781713156148537688168) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 40133852209157) (lf 3506491) (lf 40133852209157) (lf 40133852209157)) (node (lf 24741897609229) (lf 7527028270378879615000) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758980235) (lf 109964048269376) (lf 13758980235) (lf 13758980235)) (node (lf 66527500509225) (lf 1153029265873731592) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 12013723795) (lf 3178861) (lf 12013723795) (lf 12013723795)) (node (lf 65424767508519) (lf 927825094175735832) (lf 65424767508519) (lf 65424767508519)) (node (lf 7584096337) (lf 1008906380142968886) (lf 7584096337) (lf 7584096337)) (node (lf 140203907735787) (lf 936839992696242214) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 2080595979) (lf 89620801847326) (lf 2080595979) (lf 2080595979)) (node (lf 9224227823600260169882) (lf 900806794946347038) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510288969) (lf 8855392028460266979400) (lf 6510288969) (lf 6510288969)) (node (lf 17114783975) (lf 140749434224690) (lf 17114783975) (lf 17114783975))) (node (node (lf 1026915284114751620) (lf 918841538581725238) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 46734412128261) (lf 112161729380396) (lf 46734412128261) (lf 46734412128261)) (node (lf 942187) (lf 140751649718314) (lf 942187) (lf 942187)) (lf 3195139)))) (node (node (node (node (lf 1204359) (lf 3277077) (lf 1204359) (lf 1204359)) (node (lf 3825541159) (lf 105564055994432) (lf 3825541159) (lf 3825541159)) (node (lf 6912860231) (lf 8855274919476792344620) (lf 6912860231) (lf 6912860231)) (node (lf 7315726437) (lf 140746615259144) (lf 7315726437) (lf 7315726437))) (node (node (lf 5033271307) (lf 3342663) (lf 5033271307) (lf 5033271307)) (node (lf 15839109284) (lf 109961363914776) (lf 15839109284) (lf 15839109284)) (node (lf 1062963875027697860) (lf 139651667968076) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7315742763) (lf 129753110380556) (lf 7315742763) (lf 7315742763))) (node (node (lf 2080563219) (lf 3506553) (lf 2080563219) (lf 2080563219)) (node (lf 1515577) (lf 6715389548831227346974) (lf 1515577) (lf 1515577)) (node (lf 1728659) (lf 9371864826031473524794) (lf 1728659) (lf 1728659)) (node (lf 7584211049) (lf 140750240350270) (lf 7584211049) (lf 7584211049))) (node (node (lf 1310868) (lf 954870334929666092) (lf 1310868) (lf 1310868)) (node (lf 12953575611) (lf 113260972589096) (lf 12953575611) (lf 12953575611)) (node (lf 1007691) (lf 9371954909019137376334) (lf 1007691) (lf 1007691)) (node (lf 2056427) (lf 1153035866164822072) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4630683653) (lf 3178789) (lf 4630683653) (lf 4630683653)) (node (lf 101716168319113) (lf 116561319755860) (lf 101716168319113) (lf 101716168319113)) (node (lf 99135754527527676485877828) (lf 8855392013067104190508) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906676901) (lf 738665109706276872) (lf 15906676901) (lf 15906676901))) (node (node (lf 5301723143) (lf 3424597) (lf 5301723143) (lf 5301723143)) (node (lf 368681) (lf 9371765728147973521432) (lf 368681) (lf 368681)) (node (lf 131405666967695) (lf 7084387493895012302902) (lf 131405666967695) (lf 131405666967695)) (node (lf 13429720636300764741676) (lf 114354578489356) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 31337759285257) (lf 10939990040) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115288604825) (lf 123155906297886) (lf 106115288604825) (lf 106115288604825)) (node (lf 974937) (lf 9371846814931498893376) (lf 974937) (lf 974937)) (node (lf 1085498367919587536) (lf 1153014974101405732) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 15100813471) (lf 13087801408) (lf 15100813471) (lf 15100813471)) (node (lf 140200551833759) (lf 837761897721184296) (lf 140200551833759) (lf 140200551833759)) (node (lf 6241820749) (lf 936823495659749384) (lf 6241820749) (lf 6241820749)) (node (lf 2089087) (lf 1153035866567475262) (lf 2089087) (lf 2089087)))) (node (node (node (lf 9597689991) (lf 3211569) (lf 9597689991) (lf 9597689991)) (node (lf 102815948431499) (lf 7379409281792660979736) (lf 102815948431499) (lf 102815948431499)) (node (lf 7969930299079227113608) (lf 131953610063926) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577781927) (lf 8560117987306438590472) (lf 16577781927) (lf 16577781927))) (node (node (lf 663565) (lf 3490145) (lf 663565) (lf 663565)) (node (lf 133603213631667) (lf 7822320290746845429784) (lf 133603213631667) (lf 133603213631667)) (node (lf 62128917192783) (lf 8265060179407863906358) (lf 62128917192783) (lf 62128917192783)) (node (lf 15906480301) (lf 140747018305550) (lf 15906480301) (lf 15906480301))) (node (node (lf 119309428007061) (lf 10940039198) (lf 119309428007061) (lf 119309428007061)) (node (lf 94905178124558541550600218) (lf 8855274911780210950174) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827015) (lf 1144019866925072448) (lf 1827015) (lf 1827015)) (node (lf 1675403390463279188) (lf 1098969576328626214) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 1351717) (lf 983075) (lf 1351717) (lf 1351717)) (node (lf 140750441873568) (lf 927833890268758056) (lf 140750441873568) (lf 140750441873568)) (node (lf 141302345441441) (lf 1062972118612672548) (lf 141302345441441) (lf 141302345441441)) (lf 17249067233))) (node (node (node (lf 40134926082057) (lf 3277117) (lf 40134926082057) (lf 40134926082057)) (node (lf 59926403964941) (lf 8855193843688383250456) (lf 59926403964941) (lf 59926403964941)) (node (lf 1679437) (lf 123158187999296) (lf 1679437) (lf 1679437)) (node (lf 132506789404873) (lf 9002947931467330224136) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 46730922074117) (lf 3342701) (lf 46730922074117) (lf 46730922074117)) (node (lf 93696104730989123407855638) (lf 954846691940007960) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709085573321) (lf 1144014369366933558) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192058063) (lf 936842191719497770) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10404224882845061103626) (lf 954870334661230632) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 173727132655674) (lf 918821193455861790) (lf 173727132655674) (lf 173727132655674)) (node (lf 5973286937) (lf 1080973869785677896) (lf 5973286937) (lf 5973286937)) (node (lf 66528440393833) (lf 1153052358436831282) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10847144904496058220550) (lf 107214598504502) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 117111747322053) (lf 131952938975276) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925349) (lf 116012436029500) (lf 1925349) (lf 1925349)) (lf 3260675)))) (node (node (node (node (lf 1335435) (lf 3408153) (lf 1335435) (lf 1335435)) (node (lf 3825541157) (lf 954873085252239432) (lf 3825541157) (lf 3825541157)) (node (lf 15503794375) (lf 7600959372857044434988) (lf 15503794375) (lf 15503794375)) (node (lf 7852630117) (lf 1152999579059339272) (lf 7852630117) (lf 7852630117))) (node (node (lf 13624270987) (lf 3457353) (lf 13624270987) (lf 13624270987)) (node (lf 12819193999) (lf 123155503644696) (lf 12819193999) (lf 12819193999)) (node (lf 129756332400836) (lf 13825409102) (lf 129756332400836) (lf 129756332400836)) (node (lf 16040960235) (lf 90163980304396) (lf 16040960235) (lf 16040960235))) (node (node (lf 10268893331) (lf 3416479) (lf 10268893331) (lf 10268893331)) (node (lf 31339772715033) (lf 7600833264370896437278) (lf 31339772715033) (lf 31339772715033)) (node (lf 102762089264516544363790356) (lf 8855392020763685584954) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7584161873) (lf 1062963872007028816) (lf 7584161873) (lf 7584161873))) (node (node (lf 10551960982613777399822) (lf 94568939716652) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 140200686117047) (lf 11275272232) (lf 140200686117047) (lf 140200686117047)) (node (lf 1827019) (lf 9371954912317672259668) (lf 1827019) (lf 1827019)) (node (lf 17114816699) (lf 1062953972912341052) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 13221568645) (lf 3309861) (lf 13221568645) (lf 13221568645)) (node (lf 828755251310133384) (lf 1144037463741677664) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 114912455614661) (lf 1008900882584829996) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892455) (lf 1153011673687425032) (lf 1892455) (lf 1892455))) (node (node (lf 13892706443) (lf 3424599) (lf 13892706443) (lf 13892706443)) (node (lf 532521) (lf 7600896311467144855576) (lf 532521) (lf 532521)) (node (lf 8191291231262545068174) (lf 8855274924974350483510) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057873069) (lf 140751447654412) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 84628054252196339615170568) (lf 837753098071392280) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 101717040758936) (lf 6863008537417445982238) (lf 101717040758936) (lf 101717040758936)) (node (lf 974919) (lf 9371864829330008408128) (lf 974919) (lf 974919)) (node (lf 1990771) (lf 1153022670682914852) (lf 1990771) (lf 1990771))) (node (node (lf 15100813465) (lf 13691805772) (lf 15100813465) (lf 15100813465)) (node (lf 4362592317) (lf 8855301938875533361192) (lf 4362592317) (lf 4362592317)) (node (lf 778271) (lf 14965768204) (lf 778271) (lf 778271)) (node (lf 14093884496544365527102) (lf 1153049061109858372) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 10134610055) (lf 3227955) (lf 10134610055) (lf 10134610055)) (node (lf 15772115115) (lf 8855148807692109463576) (lf 15772115115) (lf 15772115115)) (node (lf 8560262142083443753096) (lf 109963645616186) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 66528037642343) (lf 1062924286098374664) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1543675923) (lf 3195235) (lf 1543675923) (lf 1543675923)) (node (lf 1089973376620322978) (lf 9371846792941266337816) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 62127843418185) (lf 8265069186607118663734) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826572574799) (lf 1153022669609173012) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 6789122479188201341064) (lf 878301993499017246) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 138001528610987) (lf 7527136360068471586846) (lf 138001528610987) (lf 138001528610987)) (node (lf 1630359) (lf 8855355999663247949896) (lf 1630359) (lf 1630359)) (node (lf 134706416615636) (lf 1153019372550635562) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10773348921001831055364) (lf 17046683683) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1614019) (lf 9371954888128416448552) (lf 1614019) (lf 1614019)) (node (lf 1153045214564909216) (lf 116009885728810) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 141304358772929))) (node (node (node (lf 92919001325701) (lf 3375425) (lf 92919001325701) (lf 92919001325701)) (node (lf 4094009357) (lf 6715389545532692463640) (lf 4094009357) (lf 4094009357)) (node (lf 59928820162573) (lf 112163608428616) (lf 59928820162573) (lf 59928820162573)) (node (lf 132506789388457) (lf 87970459795468) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1243039678253408260) (lf 3342703) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 101717107957927) (lf 9371954879332323426328) (lf 101717107957927) (lf 101717107957927)) (node (lf 132505178579145) (lf 8855301948771138011194) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175194319) (lf 855781796473192498) (lf 16175194319) (lf 16175194319))) (node (node (lf 1532059) (lf 11544059948) (lf 1532059) (lf 1532059)) (node (lf 35738356244535) (lf 8855446048566051340318) (lf 35738356244535) (lf 35738356244535)) (node (lf 14564368537) (lf 8855365009061525962828) (lf 14564368537) (lf 14564368537)) (node (lf 13872496543863466164312) (lf 1062950674377441336) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 15503532199) (lf 1008913531397734458) (lf 15503532199) (lf 15503532199)) (node (lf 117111478853765) (lf 7527091331768779194412) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925351) (lf 17181597756) (lf 1925351) (lf 1925351)) (lf 3350935))))) (node (node (node (node (node (lf 155655) (lf 3178765) (lf 155655) (lf 155655)) (node (lf 15503515783) (lf 1144016570873266234) (lf 15503515783) (lf 15503515783)) (node (lf 7822338331541218279556) (lf 819749698234925100) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925315) (lf 140751649931332) (lf 1925315) (lf 1925315))) (node (node (lf 900812293645844612) (lf 3178821) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 59926403915789) (lf 8264916047727113371672) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344237589254090412032012) (lf 13422755912) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8855486620552901755048) (lf 140747017928716) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 14295441557) (lf 3309941) (lf 14295441557) (lf 14295441557)) (node (lf 135802505322663) (lf 7084306415907579953182) (lf 135802505322663) (lf 135802505322663)) (node (lf 1080987069898670284) (lf 8855337977568157040698) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 17114718439) (lf 936849888300892216) (lf 17114718439) (lf 17114718439))) (node (node (lf 12550627467) (lf 837764092583575587) (lf 12550627467) (lf 12550627467)) (node (lf 69823350956063) (lf 1144001175227400222) (lf 69823350956063) (lf 69823350956063)) (node (lf 778333) (lf 9372026965513663807564) (lf 778333) (lf 778333)) (node (lf 13872496542763149099064) (lf 8707718987882426777656) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 1409359877) (lf 3244315) (lf 1409359877) (lf 1409359877)) (node (lf 7046766601) (lf 954875284275494988) (lf 7046766601) (lf 7046766601)) (node (lf 8486430125394151096454) (lf 8265060173910305767468) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6778560549) (lf 855771899257929736) (lf 6778560549) (lf 6778560549))) (node (node (lf 5167489029) (lf 3359055) (lf 5167489029) (lf 5167489029)) (node (lf 16040386703) (lf 7084369463003828371480) (lf 16040386703) (lf 16040386703)) (node (lf 100949364644900102929465358) (lf 139652204838996) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943787) (lf 140748897206284) (lf 16040943787) (lf 16040943787))) (node (node (lf 12282159251) (lf 3473791) (lf 12282159251) (lf 12282159251)) (node (lf 66524816023577) (lf 100066161770526) (lf 66524816023577) (lf 66524816023577)) (node (lf 1098997070630109380) (lf 9371954898024021098554) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 132507192074449) (lf 747687702123823140) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 105014032031887) (lf 12482723875) (lf 105014032031887) (lf 105014032031887)) (node (lf 105015911309471) (lf 819747499211669544) (lf 105015911309471) (lf 105015911309471)) (node (lf 1728667) (lf 9372026976508780085344) (lf 1728667) (lf 1728667)) (node (lf 16846332141) (lf 140753058463804) (lf 16846332141) (lf 16846332141)))) (node (node (node (lf 1105927) (lf 3309863) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 139651063988344) (lf 1400875) (lf 1400875)) (node (lf 128107132035269) (lf 102266795671606) (lf 128107132035269) (lf 128107132035269)) (node (lf 7986798631) (lf 7674611221371986198536) (lf 7986798631) (lf 7986798631))) (node (node (lf 927828394254614662) (lf 3490139) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1466419) (lf 9371783742546483036184) (lf 1466419) (lf 1466419)) (node (lf 44535523156041) (lf 864791192066850870) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507057823949) (lf 936836692953399310) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 88520954929289) (lf 1080971123154092056) (lf 88520954929289) (lf 88520954929289)) (node (lf 67624193466427) (lf 819742001653530654) (lf 67624193466427) (lf 67624193466427)) (node (lf 1827033) (lf 8265096213702441074752) (lf 1827033) (lf 1827033)) (node (lf 16846348531) (lf 8707718976887310499876) (lf 16846348531) (lf 16846348531))) (node (node (lf 319523) (lf 15033720928) (lf 319523) (lf 319523)) (node (lf 141300197744825) (lf 900812292504485928) (lf 141300197744825) (lf 141300197744825)) (node (lf 1843297) (lf 116012436684880) (lf 1843297) (lf 1843297)) (node (lf 141304358887615) (lf 8781713142954398154832) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1122313) (lf 3211577) (lf 1122313) (lf 1122313)) (node (lf 3020251149) (lf 6862945483724127797272) (lf 3020251149) (lf 3020251149)) (node (lf 5302214667) (lf 131953878499386) (lf 5302214667) (lf 5302214667)) (node (lf 66528037642313) (lf 1153025967338799112) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10134659219) (lf 3228009) (lf 10134659219) (lf 10134659219)) (node (lf 34638441930803) (lf 9371864807339775852568) (lf 34638441930803) (lf 34638441930803)) (node (lf 62128917192777) (lf 954863184614424630) (lf 62128917192777) (lf 62128917192777)) (node (lf 13503584177088541573198) (lf 936838893184614436) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 7969822190145161560200) (lf 954870333990141982) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1126004372998078618) (lf 864777997927317534) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 5973385289) (lf 8855365006862502707272) (lf 5973385289) (lf 5973385289)) (node (lf 8523800631) (lf 1153035865225297962) (lf 8523800631) (lf 8523800631))) (node (node (lf 1026915284316102818) (lf 878304194132918326) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 42336097181701) (lf 102266124582956) (lf 42336097181701) (lf 42336097181701)) (node (lf 876647) (lf 1062965521945559082) (lf 876647) (lf 876647)) (lf 1157564758318907584)))) (node (node (node (node (lf 1204357) (lf 3522833) (lf 1204357) (lf 1204357)) (node (lf 2751782949) (lf 954870336271843392) (lf 2751782949) (lf 2751782949)) (node (lf 1630279) (lf 7600896322462261133356) (lf 1630279) (lf 1630279)) (node (lf 1597603) (lf 87970057125896) (lf 1597603) (lf 1597603))) (node (node (lf 1006739467) (lf 3293509) (lf 1006739467) (lf 1006739467)) (node (lf 129753983303844) (lf 100065759117336) (lf 129753983303844) (lf 129753983303844)) (node (lf 114912724082885) (lf 123158993305676) (lf 114912724082885) (lf 114912724082885)) (node (lf 1925227) (lf 10737909772) (lf 1925227) (lf 1925227))) (node (node (lf 2080579607) (lf 3424633) (lf 2080579607) (lf 2080579607)) (node (lf 9076626847213796245654) (lf 756691606870229022) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1745107) (lf 8265060181606887161914) (lf 1745107) (lf 1745107)) (node (lf 1974385) (lf 129753110380604) (lf 1974385) (lf 1974385))) (node (node (lf 10738679956) (lf 918841537910636588) (lf 10738679956) (lf 10738679956)) (node (lf 69823216672799) (lf 105564391079976) (lf 69823216672799) (lf 69823216672799)) (node (lf 680011) (lf 954876378753957966) (lf 680011) (lf 680011)) (node (lf 8523833403) (lf 8560226100085774745656) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 2483134469) (lf 3473695) (lf 2483134469) (lf 2483134469)) (node (lf 101716168335497) (lf 113260637388878) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729796874309) (lf 8265069181109560524844) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241445) (lf 140748226887688) (lf 15638241445) (lf 15638241445))) (node (node (lf 2080497675) (lf 3539279) (lf 2080497675) (lf 2080497675)) (node (lf 130853293572238) (lf 8264961083723387158552) (lf 130853293572238) (lf 130853293572238)) (node (lf 131405666967755) (lf 16107110512) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129722466349) (lf 936849882931986444) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 6715326495144419672198) (lf 878288798956634136) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106115288719529) (lf 112160789856286) (lf 106115288719529) (lf 106115288719529)) (node (lf 729171) (lf 7600959383852160712768) (lf 729171) (lf 729171)) (node (lf 141303419347153) (lf 1153012775078117412) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 8191210140077751713934) (lf 12885426211) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140200551866527) (lf 7527109343968265453608) (lf 140200551866527) (lf 140200551866527)) (node (lf 1126021966727823514) (lf 855758701561626632) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 17181917420) (lf 1153029269497610302) (lf 17181917420) (lf 17181917420)))) (node (node (node (lf 4764852231) (lf 3244331) (lf 4764852231) (lf 4764852231)) (node (lf 12550774955) (lf 6715326495137909162008) (lf 12550774955) (lf 12550774955)) (node (lf 128107668971721) (lf 113261912113206) (lf 128107668971721) (lf 128107668971721)) (node (lf 16577847527) (lf 7010591485112017682440) (lf 16577847527) (lf 16577847527))) (node (node (lf 663567) (lf 3408225) (lf 663567) (lf 663567)) (node (lf 11289920813158002606098) (lf 9371810764144247308312) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 53331750412361) (lf 8855337975369133785142) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507057627309) (lf 7674674275065304383502) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 119307817394325) (lf 774708756708950046) (lf 119307817394325) (lf 119307817394325)) (node (lf 34638576115755) (lf 7527109338470707314718) (lf 34638576115755) (lf 34638576115755)) (node (lf 1728711) (lf 9371954901322555981888) (lf 1728711) (lf 1728711)) (node (lf 2007157) (lf 1153022670817132582) (lf 2007157) (lf 2007157))) (node (node (lf 1368227) (lf 16107462768) (lf 1368227) (lf 1368227)) (node (lf 140750441922744) (lf 8855355982071061905448) (lf 140750441922744) (lf 140750441922744)) (node (lf 1585320401457348688) (lf 950352990869733412) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9445881518900173848766) (lf 1153051262549065832) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 2751668233) (lf 3178813) (lf 2751668233) (lf 2751668233)) (node (lf 59926403964965) (lf 7600815246673852039192) (lf 59926403964965) (lf 59926403964965)) (node (lf 15772278987) (lf 112163071557696) (lf 15772278987) (lf 15772278987)) (node (lf 108807751488355205487820872) (lf 8560226073697495678984) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 12013756563) (lf 3195245) (lf 12013756563) (lf 12013756563)) (node (lf 34638307680295) (lf 9371873814539030609944) (lf 34638307680295) (lf 34638307680295)) (node (lf 114912858317001) (lf 9371954895824997842998) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507192090831) (lf 801734202898137130) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 3959676955) (lf 107212987891742) (lf 3959676955) (lf 3959676955)) (node (lf 35738222026797) (lf 9371846796239801221150) (lf 35738222026797) (lf 35738222026797)) (node (lf 8120967257) (lf 954873080219074632) (lf 8120967257) (lf 8120967257)) (node (lf 17114783927) (lf 1153025970157371442) (lf 17114783927) (lf 17114783927))) (node (node (lf 1368103) (lf 927841584031383587) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 113261241024556) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942147) (lf 140751649783858) (lf 942147) (lf 942147)) (lf 3219847)))) (node (node (node (node (lf 1335431) (lf 3293461) (lf 1335431) (lf 1335431)) (node (lf 2751782921) (lf 107215269593152) (lf 2751782921) (lf 2751782921)) (node (lf 5302181895) (lf 837764096744439852) (lf 5302181895) (lf 5302181895)) (node (lf 7852597349) (lf 720654014831771656) (lf 7852597349) (lf 7852597349))) (node (node (lf 2885804043) (lf 3375433) (lf 2885804043) (lf 2885804043)) (node (lf 12819194023) (lf 112160387203096) (lf 12819194023) (lf 12819194023)) (node (lf 114362968260804) (lf 116562057658446) (lf 114362968260804) (lf 114362968260804)) (node (lf 8255299691) (lf 17181179916) (lf 8255299691) (lf 8255299691))) (node (node (lf 2080563207) (lf 3539321) (lf 2080563207) (lf 2080563207)) (node (lf 35737953558569) (lf 6862963501421172195358) (lf 35737953558569) (lf 35737953558569)) (node (lf 1744981) (lf 8265069188806141919290) (lf 1744981) (lf 1744981)) (node (lf 7584211025) (lf 936856485370658884) (lf 7584211025) (lf 7584211025))) (node (node (lf 1302559) (lf 1008900885470511148) (lf 1302559) (lf 1302559)) (node (lf 140200686117051) (lf 116559507521576) (lf 140200686117051) (lf 140200686117051)) (node (lf 614427) (lf 1080977168320561230) (lf 614427) (lf 614427)) (node (lf 2056379) (lf 8707908139066776682552) (lf 2056379) (lf 2056379)))) (node (node (node (lf 4630814725) (lf 3195173) (lf 4630814725) (lf 4630814725)) (node (lf 128105521160357) (lf 1144030866671910996) (lf 128105521160357) (lf 128105521160357)) (node (lf 99135164195684672269221896) (lf 954857687056285740) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443547845) (lf 7674584199774221926408) (lf 16443547845) (lf 16443547845))) (node (node (lf 5301854223) (lf 3473749) (lf 5301854223) (lf 5301854223)) (node (lf 532525) (lf 7084387477402337886232) (lf 532525) (lf 532525)) (node (lf 113813078204559) (lf 7527109351664846848054) (lf 113813078204559) (lf 113813078204559)) (node (lf 13429734148748914294828) (lf 129749620326412) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 10330428896601853558792) (lf 13087473688) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 864792845495894168) (lf 131951999451166) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 729111) (lf 8265060184905422045248) (lf 729111) (lf 729111)) (node (lf 1153054011731837136) (lf 7674674287159932289060) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 123705863954585) (lf 13423108168) (lf 123705863954585) (lf 123705863954585)) (node (lf 17114325151) (lf 9371783751342576058408) (lf 17114325151) (lf 17114325151)) (node (lf 794719) (lf 1004417075240370184) (lf 794719) (lf 794719)) (node (lf 69827243663423) (lf 1153049060707205182) (lf 69827243663423) (lf 69827243663423)))) (node (node (node (lf 10134560903) (lf 3326257) (lf 10134560903) (lf 10134560903)) (node (lf 129205167038635) (lf 7526983234382605828120) (lf 129205167038635) (lf 129205167038635)) (node (lf 8560226109437932765320) (lf 12214796342) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15503777959) (lf 1153022668803866632) (lf 15503777959) (lf 15503777959))) (node (node (lf 663561) (lf 3514795) (lf 663561) (lf 663561)) (node (lf 133602945163411) (lf 8265042148516679974936) (lf 133602945163411) (lf 133602945163411)) (node (lf 6510223439) (lf 918834387595395126) (lf 6510223439) (lf 6510223439)) (node (lf 8855504637150434525356) (lf 1153025967741452302) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 101715631349897) (lf 10603749406) (lf 101715631349897) (lf 101715631349897)) (node (lf 94905178124557991190806554) (lf 837756400163045406) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 2023647) (lf 7600977402648716738632) (lf 2023647) (lf 2023647)) (node (lf 1675405039932047444) (lf 140748628918310) (lf 1675405039932047444) (lf 1675405039932047444))) (node (node (lf 10773096719422698307588) (lf 1335416) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1597507) (lf 9371873823335123632168) (lf 1597507) (lf 1597507)) (node (lf 141302345375905) (lf 950352991003951142) (lf 141302345375905) (lf 141302345375905)) (lf 17249067201))) (node (node (node (lf 92919001325703) (lf 3309885) (lf 92919001325703) (lf 92919001325703)) (node (lf 4094009381) (lf 756688308335345688) (lf 4094009381) (lf 4094009381)) (node (lf 59928551710789) (lf 131954281152576) (lf 59928551710789) (lf 59928551710789)) (node (lf 132506789404841) (lf 1153035862943596552) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1243006692703223812) (lf 3162479) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 93696104703966975552176150) (lf 9371900836136794882072) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 132505178595529) (lf 7379562422871689527354) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175194343) (lf 1062942981286101034) (lf 16175194343) (lf 16175194343))) (node (node (lf 1302683) (lf 1008913530189774888) (lf 1302683) (lf 1302683)) (node (lf 173726931304492) (lf 9371864810638310735902) (lf 173726931304492) (lf 173726931304492)) (node (lf 8120901657) (lf 9372026963314640552008) (lf 8120901657) (lf 8120901657)) (node (lf 66528440393785) (lf 855785088431390776) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 88859811120682653817520134) (lf 1144021519950659638) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125907840344261) (lf 11543707692) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990885) (lf 122609505796156) (lf 1990885) (lf 1990885)) (lf 3293443)))) (node (node (node (node (lf 1597579) (lf 3424537) (lf 1597579) (lf 1597579)) (node (lf 2751766537) (lf 1008916274136809507) (lf 2751766537) (lf 2751766537)) (node (lf 13490512007) (lf 8265042159511796252716) (lf 13490512007) (lf 13490512007)) (node (lf 7315693637) (lf 7674512142180183867400) (lf 7315693637) (lf 7315693637))) (node (node (lf 11476885643) (lf 3375437) (lf 11476885643) (lf 11476885643)) (node (lf 16040583339) (lf 131951596797976) (lf 16040583339) (lf 16040583339)) (node (lf 1695823) (lf 139651802185806) (lf 1695823) (lf 1695823)) (node (lf 15906726091) (lf 1062939679260966924) (lf 15906726091) (lf 15906726091))) (node (node (lf 10671562903) (lf 3359103) (lf 10671562903) (lf 10671562903)) (node (lf 66524279136297) (lf 7822194193255813709854) (lf 66524279136297) (lf 66524279136297)) (node (lf 102762974726248130400632852) (lf 954865383637680186) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13577312605488510992464) (lf 1071971071261786192) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10551960982613777367054) (lf 107213927415852) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953575583) (lf 139649252048936) (lf 12953575583) (lf 12953575583)) (node (lf 2056415) (lf 1080980466855444564) (lf 2056415) (lf 2056415)) (node (lf 16846315707) (lf 140750239547452) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 11074183301) (lf 3326245) (lf 11074183301) (lf 11074183301)) (node (lf 1044936279962468516) (lf 131954482544752) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 128106595147973) (lf 9371954890327439704108) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449944167) (lf 6789149491433807593480) (lf 7449944167) (lf 7449944167))) (node (node (lf 10671480967) (lf 3490135) (lf 10671480967) (lf 10671480967)) (node (lf 7583834153) (lf 7822257240352062128152) (lf 7583834153) (lf 7583834153)) (node (lf 8781650092566125297806) (lf 837769594302578742) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15906726093) (lf 140753326931980) (lf 15906726093) (lf 15906726093))) (node (node (lf 10330573028832560988168) (lf 864780748853870616) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 105565532782744) (lf 7084369466302363254814) (lf 105565532782744) (lf 105565532782744)) (node (lf 581655) (lf 7822347334334842257472) (lf 581655) (lf 581655)) (node (lf 8255348851) (lf 855774093315112996) (lf 8255348851) (lf 8255348851))) (node (node (lf 15101075617) (lf 13825761358) (lf 15101075617) (lf 15101075617)) (node (lf 4362592313) (lf 864783495485456424) (lf 4362592313) (lf 4362592313)) (node (lf 1843423) (lf 116012436029452) (lf 1843423) (lf 1843423)) (node (lf 14093884494345342271550) (lf 1153051260133146692) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 13355835527) (lf 3359031) (lf 13355835527) (lf 13355835527)) (node (lf 8633913990596238000266) (lf 711652312061558808) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1663051) (lf 112162668904506) (lf 1663051) (lf 1663051)) (node (lf 66527500755017) (lf 140746615652360) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1812111379) (lf 3228003) (lf 1812111379) (lf 1812111379)) (node (lf 1089971177395601554) (lf 7600977376260437671960) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 5436448841) (lf 927841586850152502) (lf 5436448841) (lf 5436448841)) (node (lf 69826438324303) (lf 140747420958740) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7969714099905612644488) (lf 878304192522305566) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 102816351084699) (lf 7600923336363444011038) (lf 102816351084699) (lf 102816351084699)) (node (lf 2023575) (lf 918844283200045128) (lf 2023575) (lf 2023575)) (node (lf 2023543) (lf 1153022671085568042) (lf 2023543) (lf 2023543))) (node (node (lf 10773348923200854310916) (lf 17046986878) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1630403) (lf 1080956277599633448) (lf 1630403) (lf 1630403)) (node (lf 1153045214564843680) (lf 950363986388828202) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 17248952545))) (node (node (node (lf 110512261111941) (lf 3440961) (lf 110512261111941) (lf 110512261111941)) (node (lf 7315365933) (lf 6862963498122637312024) (lf 7315365933) (lf 7315365933)) (node (lf 59929625468997) (lf 113263120072776) (lf 59929625468997) (lf 59929625468997)) (node (lf 128108474212521) (lf 828740400519954444) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10268876947) (lf 3375473) (lf 10268876947) (lf 10268876947)) (node (lf 105015777091751) (lf 1080947481506611224) (lf 105015777091751) (lf 105015777091751)) (node (lf 132506252353741) (lf 864793391090106426) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203773485263) (lf 140749435043890) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10671579283) (lf 11543273516) (lf 10671579283) (lf 10671579283)) (node (lf 35738356244511) (lf 1008893186003435550) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101272265) (lf 9371873843126332932172) (lf 15101272265) (lf 15101272265)) (node (lf 13872496543863466164280) (lf 140749836877880) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 100616656707719) (lf 1080971125435793466) (lf 100616656707719) (lf 100616656707719)) (node (lf 125907571875973) (lf 7600878308063751618604) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990887) (lf 17180647484) (lf 1990887) (lf 1990887)) (lf 3482023))))))
set_option maxRecDepth 524288 in
private def p31452 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d52166c90910e500b606f82291c820b341778e63046e00b4737873f208a2f9c01f835b032500b606f82cd05ca08dc737873f041a0a2c72c8e711c261c64016907d1c3d0b363ab80df046e39bc1148e410c86071c39f820d039a0b3483782cb0bca17b43a08e1f000e39d401f81f70c7207b4420828b0fd639c470988ed0e32420a3abc0df041a08a472082371cde190c42d87ef10861d52016c86f1022038401680f706e204c41dd833a8eab071c0f981f505de0134731829d1c351cfe72c827d1c25188e32290b08923071c17581f303e219140268e730542386a240c90911e107ae0e68fd883cf12442d740df839a037c13081e7210a037e8478e751cb242640f5800f004a010c01f8e131cd2037c70f40fd9232216206fc5190c46394c0e68db51b62037c1bc8377077a0d0473180fd0ff2038472582fb05b503f60e6873d0e82392c17d82de81bf146431183d910e61fcc409888b120603ec07e83f107e61d5406e80df0aea120423c873f0b36232430ec13f0bdf200c41241eba11e39d48548e710c3a420470f81cd1b6622342f685ef210e07ac734862f0a3200d473787190d6223c43f9888b12060fc43ab866d215d22368478e75215239c430e90811c3e421c7348519006a22342418e12a1630a7c73949078b5212623fcc75501f61fe448350a38eaa11d485150ad8d2218fc85650ab839a42aa856c6b10be223b448c88daa15718bc0f55081839a421c0f5862f0c6a39bc22b90ab0e76426472987e121020cfa855ce710e3232145cd866d195d426684c908f1cea39dc8568e6f0e5636cc8478e75215600fc70f80431cd214648568e6f213218d48588215214a3902858c03f008642be2968b96a15b08943bd8b9ca1574264854c635214f07340f550a58c9a1a12851c5170a32103473450a180be158284fc3dd081942760318560a133421c72c83c1211e39d473890991c260734734909d1c3e00fc0f5488d87b20fcc3aa888d11f6241284ec48300620f6430e851906f20fcc8278872a1370a9473148ef8d620b1484a88eea13339c43178e6f0e3208945cd8b8f0fc21cea847ce59211e424c1459099049e384c73890871cd212742418c5ea133423c7098639039a0d040f5800f209a425e72583431cc60a74820509592362152849c639212307340f3508f9c8e18e40e68e59211e0d041a48e4b209a003c0f5508f9c26396472381c920da423c1dd83c1077a2e347298e63074a0ce2847ce131cb2072415e906ca11b03ac826508b9ce623d61548e1a8ffb1ff447a508992322102843c1cd008618ec0f5507d90a641f2422c7f3108941160e681ed0c7639a431a8e711c2612742419045208523862f887fd11c142167098635050239c2841c6b308ea120c8128e68a1030534715507f8d2a092a83ec2c5077638ac0a6833aa0f7210448c88528413184401182090c22008c3b89079825a0c4283bc1cd0c721d140f6800f05bd41d670990738126099c12450719086246c426506f81c20b2a836c09304e20dc4124906310dd41ae0e681eca0d3418c403506787ba010c31d8408a0cb0f74021863b0815205e0e381f28ff31fe440b50639232212a830ce710c6a07b282fc8431236216a82ec007059d416e2a68310a0b311b424c5057802a107c085858308b5415681081929017232c40550538af614aa828c809209f2424445504d8e8a0b820f2c1cd03c9412e4789049921220e2823c6a90142097a822c65b131a07b431a8e7105421c6439a8c2891bf1fcc46f85f0a087384c820c0cb1c3540fe2bc85daa07b072402681f4a077248441450398a8620b448888bca06f1d143ae5035a06a40dc6ae84cd1acd40de27284d91aad2996192831b064e299281ac4eb09be134c6be5033954201c464350318096190c0fa502f848608f4317868290ff05ec05085ae9003243c488887e8bab16fc2ea85d30f9216a425d468d8d1a2c245b6866916d51ffe48989150ffe200444e8823087214fc09e4b0f92022272586cb2d1672199c59b468d8d1a2c3c3338b0c8d1b19ac3368b828d171a342f9868aa05b16fc28785790ac138e610c820f1c7106a60bb81a8a05717048065029889610fc2b04f978e3a1c6c7cb50278d461c323a3c5610b5e1d1c308879b0ee511763d0879f0c2106060bf81af0302008a22bc45d0a92115a812c3dd0a4a18dc20646a5839a18ec0f646a38d4a1a8c2d750238b06058a810c17902f6008a80fc58302c94076467901b923a22ca80cc1810145405e2308486a02b11c4261453b8a8214ec3dd50138b82106c23484ef097940463cb900f849e0da2806c41b0981402e3ce87cca01316fc27d85d8a00f1e5c3d8500588d21252801c5c30ede1e743e882a106d140062de8577021e0c9c0cf8fff827e3ff6414892110353fee2de816f0f1e06747fcc7bb06cb20c446b892882cf1dc4308415d82ce15340ae436386ca16b41b1417f824a05fc0d74ff783c619fc11f4ff58c561a0a7f9c6bf0da218427f8c6c10da618427f7c18303553fb604084589fd7276c4eb86109fd315dc19087808b0f0e0c7f045318a1a14c42c3851e9fcf16dc2b285b10b993f960bb81aa9fc72a8463c831918ad3f8608c819a9fbf39cc3898e709fbb16dc27685710ba13f6e2d985b709c617262b885c89fb300fc0f64fd783920d141254fd581d60b7a0edc1c503b5) (ReplayFast.packedGroup 6 0x39641de862303ad0bc60128e3701d6387c019884b108239040e285e30bce07d4002804d1c360bc41a082f31c8e0d647318e5904ee0ef40ee8623907217ae484887306e10bce0e2826304910bc60758e1f0036074c0128e37006607142f181dd10722424439868f05e2391c34c82631ce6092415485eb1cc50bc614e825f1cc6098472c83bd06f10bb60128e37038a0b9417e8e41041e07ca06fc57b0ac100b60209024804b037c106873f005a391c0e48025045208b47298e6f1cb20f041768e63068a41d442587eb10a60b1438a8e731c26032c1538e1a85db384c06f80250452394c72c83c1045a39bc0168e470e7e083404982f110961fac42982c50e2a0bb2178c025005a391c0e4873f049a1a64176c2a51ce507b648488e6830b061c0c28022804b39641768e2b077a398c06f820d0e7e00b47238e41004a08dc73786430c4607b40e48e130126093442687ef108623e40fa903d008e386c0d282f11ce61c54372849f018d0bc672080df004a08dc7378643041a00b472381c90e7e188c7098093049a21343f78843207a386c72c82ed077a0bca176ce5901be083439f802d1c8e390401282371cde190c31185e50fd6214c16287151ce6384c06582ed05e1188e0168e470d3239cc72080df004a08dc7378643041a3964709809305da398c1548e1b0eae40f2176c02d1c8e07241a283bd20d900960128e53005a390472381c901be08341768e6305d607cc42187ef109a41d42f5c3451cb117960e48841109607d41c8c00504990bb60128e53005a390472381c90e7e037c10685e51ce61a641c881f303ea40f41768005008e093442687ef11f217ac70d802d1c8e39cc34c837b03da072473b8e591c2638ac0d283c9018e2cac24f86eb1ff641b21c8c02d1c8e39cc34c81c90e7e210c3f7884d072209322f5c3c11cb100967298e41004a0bac73186451ce617961549042804b00b472380250723024c70942f38552398a012c0df1c82191473985e7005a391c0e4873f041a093442687ef108607c40268e1b0552398c720802d1c8e072406f820d0e7e179c126884d0fde210c0f8805110961fac4328853004a191432386490486196c7298db51b620efc162832d065615dc2a188b9100a23fc311871e804b39043228e730c7a17ac2f385e101be090c3178e53005a391c0e4873f041a1fa40128043007e384c8218e691c3e024c15482f3049a398c725884b077e1fac4298887058a1c3c817842907e2145c28c90371ce90bc647a8e6283db1fcc2f283911c960bc400d800d005a390472381c901be08340e682371cde07b432185f703e60b9416f47f385e200343f4c0df039a090c31781ec8bcb0bc4046800d005a391c0e4873f039a17921c8c2f1011a00340168e4703921cfc0e683910bcb210c3f7884d049a1a548304391811a0bcc178800d005a390472381c90e7e037c10681cd03e607d481e82e505d20bbc0038e1b1ca6398c05c8237055239bc73987150d320934425884d109e1fac3f787f310a623e442e82c50dc60eec3da83b906820b443a081ed0c7239d2179c02d1c82391c0e4873f01be08342f385e90c860934737884d109e08dc3f787f31ca6210c42e82f285e300b47208e470392037c10683911c961fa4426884f0fde1fcc421885d05e217a43218e6f046e394c179c2e920ba07c2178c02d0722392c3f4884f0fe6217442687ef11f2210c42587eb11c6214c7208e4703921cfc06f820d1b6a36c40f981f5207a0b9417482ef05e60bc400380531c36394c73180b9046e0aa47378e730e2a1a6437182c50f6a0eec1dc834105a217943a086730ce215cc2a1878111721fb6490890a8fd300b472381c920ea0d2472c43918722396406f808d003600b47208e47039208340e68db31b6e384c3ab81f3207a0b9470d82db05be027404c879f0b5d1d5e0168e4703921cfc42187ef109a41d412683450d32398c73982a920810e4672c808d005a390472381c90e7e037c10685e70c7a1914321824d1ce639bc425884d046e1fac3f78e5310a621e41e082c50e1e1d5c738869d1c26032c70d80bd05521c3473187b5068a0bac1c84757805a188e355829085f71fa4004402d8eae00b472980df041a07343f6822d0c5e39040f6904305420a7473183bf0922188c4208fdf0fd61a8443782fb0e7e0d041b98e588c47037c3f6822d1c8200b4729873f041a0efc31147ed8eae00b4729873f01be39bc121829703f2398c5f282e71c9641dc73a877b17ed1d5e0168e531cb20f04145873f01be083482182a105320a747ef8e411cc6188e162907b09210d7e248804d1cc6188c0fa402d805a384c150904083171fb4004402d81be08dc7378e730e2a00b41a0873f039a062c5fa87350c6a1a840f682fb801a097a0c5c0df046e39cc016828b1cb239c439a8e13212e037c11b8e6f0e2a27443488615068208a472081c70e7e07340c583bd215a398c39e82fb05b9062e06f82371cde185439f820d11dd00b606f8757208608dc7378e730e2a0a74731802d0516093c39a8c66805b037c11b8e6f0eae39cc38a802d1c961cfc0e68be717ea0d7c39a87391cb218d41de81ed17d200fc1e5818a8eaf037c11b8e6f0452390432181c70e7e08341508e1b009a07d442087eb10de0a7c7318e59077a0dca016c0df041a08a472082371cde190c01687eb1082)) (q (ReplayFast.packedGroup 6 0xc2e177878086130c242af830a9cb339643be4ff99ff2066a845c76f2079421608381230afa058281ec5c30fae40f2418c5c51061025e1d48096a1071d841c08822a103406c486507d8fc20f52829c50f20a521ae48e886aa0eb14341f2851a90bf248442f506f82ee0642380c70120c141b643a890a9173248445c8542a0c31da43b68610a0bb1eb43d7869d0c621b5a822c5991081410e3a78780a08316fc280857f0bb1220e4428882a07f249c456c901115940f63c887caa05f01c409f5025872e0f4a7f7c5b70ec61e3c1c587bb10f217327efc7e30bb93f663ea85dc9faf15cc73ac6670f0920e622e8838873705dc1cd4e738a2616ba41cc3a506ce0da416a88389ce340840c84e698172008a731c39907a1396629e84389ca713fc2ec4e4b8a7e04e2723c071027139062b684e90b9538de490891f10b5387e412810f11b2066c419c8851065218648888609c3704ec709c8d11b6f244440f46579242195a1c8c391033536d63cb87ac9b670b1c1b34db190fa220449088d7105223540cd858d0b99204e1c2881310b52416089838912050e8e2e183a31fc9223e4478828920715c42db816f1192066a47fc79b0f321842295c50f0a5523d61fa852691e30f0478148ef8a1e149a473c8d711a923267fe813a916b043c3f948b38b860edc37d87ce8117107c2b040898112002c04548998e021c1c30846f38df61f22376c6ed0de61842446c5bb1119223e49088cc8caf16ec32b439b8b8a0e6c09581aa911b173446689210caf20a448f8656910f06f40c7468f8ad61434347473f8e7e22ca43cc8cd10eb248448f48658f2e217636587ae90b716ec3b383850f7521660c185c51fde0d9c092812b05bd21364668fe69097041c0c748418b761d9c1c787ba907309743084831874e04ac7f748258ae21732411c7bb1027247c490887d0785201608280ff0045200e20d845a8fe716f41bf816f03351fbe21d88b3123a22623f4c91111691d5628685650a3e40747f3473f923a248a347c51f027622cc48e881c8caf066c2a087ba8c470eb43e545ed8c961f222f5c8d71061178e3c0849191aa235c48a439187860dce414892110f90d7e091876f06190d662df903e85e315ec29442ed87ea14a2125c3270aee04fa0efc6570caa158204bc79d00c31dbc3e54003804a38dc34782f1012e398c72c83bd03be390417680611c96009471b81c506b2000c1b9886f1232212c1258e470532410a001c1c50bc617b40014359812e398c72c83bd05da17ac42e42f1812e398c72c83bd05da188a177c9150597235c41141df804a38dc10780611c96025c73182ef05da07141ac88351232210442c81f1000e0b2a001c1df00060b42176c0971cc6018472583431cb107ce0e2834f04de41fa0eec5250eb907660e281dc812f025c10680251c6e08741078e531c820bfc73b83c70671025e0128e37038a07647208297054a0a8c7238e731c36098c04b884f121220e41ac41d99cb207cc72380251c6e09ac0f98e47004a38dc1ac81d9106a386c48c82a905e107ce0308e4b004a38dc14f8e730c8a1d544208919106a1a3c1ac4061804a38dc0e280611ca6087439f87ef106a246442087e91c8207cc73182ed1c8e0a741af8e1a85db07cc73187e91c821cfc3f788351232018472980251c6e087417681d9211507ce3f48e410e7e1fbc41a8919109621040308e53004a38dc10e81c505d612440f981f11c8e179c1c847e98e7e1fbc41a89191096009471b81c51c26032c70d82a7053239cc72386990fd11fbe0308e53004a38dc10e83588fd7027c2d742cd859a20e23f4c09304991c7e0e9908c812f1a6404b41d9809a07143f481f50bc2179c0ec871f012d1fa60e288411086246448d8835109a07642f180968bab15242a585d48eaf23ec43a4097812e093239ec3d909060fca38fd06310691bae0e9874505bd1ad60e9874b05bd191e465888e8c4b422441a440d838a077a179c41d08b5079e38881e681b71c448564063883e008a030c0251c6e036c1078e41041a0bf40e982211cde1934105806100c600546d98db705be17dc3a48561067a160c34440db81b6103417945e5838a0762206c0db004a38dc14d82971ce6398c72c82770bca1c3c7ef87151cde18a411890a485e7391c72c80251c6e098c20688351232212c17980971c360a9c1518e731cc61a647eb45e5881a0ef441b909505890bce0128e3704ee071412682f30d320d1484d8e7281b7036c48c88351cb210360128e3704ee0d660128e37038a075c0128e37005e384a077c1c50c4a076206dce4101de036a178ce7305db191434c85e483cf1a4435840ef909621040128e37038a0b9417681f10bce1914002804d1ce6386c0f3824d01dd079e0128e3704c603be1508e4681b739040e980251c6e036c16d82df0e8a39d434780251c6e18941a081c501de391c1ac8e631cb20ef431181d881df212c420824b0492179c00281f481b7212c0e980251c6e071400d800f0042036c07780eb1c3e00cc178864705ba17dc302873d0e961d1473a862503ba20e441d890911f623c440a89050dd6009471b862503ce39c485186b483cf009471b80331b6636dc07d85170a3239a40f3840c8dd7009471b826104c6097c7234647804a38dc323868f84ee3962323c341004a38dc70f8033038a092c72383591cc6) (ReplayFast.packedGroup 6 0x166e2cd8914a277166c4945137a26e1f4289cc125004544de36c84a8a26b224c49287c0a26718dc204513188d212ea897c78f07123fe2896c461094944ae2cb84a4a25305f40c751278b96407428f5125869a21ea891c7910f9944863ea8096a23f07e4159511d83f20c4283cc1ff20f143e687c877ca1ab1d3c7f450579176415c86a83e30e9e14b288dc1f90485204617d8810a19f433c09f46a580861a92867cdb7219d44663c887caa1ff12442e850f98a7a10d286ac6670f0d433e46885d0a0ff40ec839c8cd0ba1415e44d88bb0cce10d429e8784a0631e443e450258dda1f227fdc46109453fbe02084089c8307e41844e3988da008a6d8c41b08a5248618e90f8923b00e401e8528923704b448cc05b0ac124460938022921f16e487f49098b6e36c23ffc5750ffd24060059056830317140c048fd82de435247dc567219d1d562d8875491ef15bc7f748eb837641ba474c38d1ff523762db8e4091b71f5c81241e78c2a079a39ec61f0e79235e10b8e388437086c81848c7839241ca462c1c920fd06762de819c83e3071c0f845d18b6e1742167c1cb059d0b460e582d083eb071c0fa424d83920932124c1c904910fbe1ec83ee87e30f641f843f387b20fca290c50d0a4112962dc84a48a3f143428f451b8a1a146a2e7c5b70b9d1eee2dd87ba834316f40d041998b7a06620cfc5bd033d1ef62dd87bc8f7316ec3dc47c18b761f02255c5b9095512a62dc84a8894716e425144a78b72129a0ebc1c503ad166e46b859a904f235c41347f192121fc245ec91b1179062e48d818a9113246c4444871923621c241bc91b106d229648088a49127244444948bb9222243a34dc91d0d35225648e889491432474450487b924222ea3fdc87b0ff5230e43d88fc918321ec474489190f6224208dc8fb023521a647d8868902b23ec40a45f1923217c217dc91905f522fe48c88f68d3723ac34d45f191b617c245ec8dd0be1166e463859a9177230c2cd4895918a166a2a1c8c10a85224e45e8542904f22fc2a148199176150a20cc89308311fee44a841882eb209c0ba411b9032046a004c7fb00111fd63fa80088fe31fc400451178ec244563c790a582de4292889c64303ef071c0fb51118232066e2de819aa21f15c42e5c5b70b9523d62bd88f4a21b05dc0d8811f03551efe2dd87be9fd31d8c7f445878b7a161a2f6c5c30bd9403627b900ca1671e4485943a383660e8a178c50f05e13f662e18fd89fbf16fc7ef41a98b8a06a2885c639206d41360e9904ca017170c80550158b824052202c3dd0809102e1ee840a8e9b144c3a641e9839a07a2105c1cf0415177e2df85de8bb716fc2ed45d98b7e1762296c50f0a5914a6287852888e70f84239440787ba101a204c3dd081112f62e084bc884f0f7c213425f83a2097a25fc5c1097d12ee2e084ba8983170426044c38b82130a3e8c5c30fa11f262e187c88f9b170c3e642e183a60b82171c1d305c50b7e0e982de85b7074c16d42dd83a60b727eac1d31fa93f962e28fe4835717140d541ad8b8a06b23e5c5c30f951f3e2e187ce911715fc445509b874e426a1cdc1b30735422e1ce908aa08f074482350098afe40220bfc5c502fd44260118805220f04740af50cf89be433a882c177220704ac1d881af8b8a06ba347c5b10d1d440620e8560a1ff06642cb84a4a1fb118424250fb802a042a87cc1130b9315c42db813f1c26172287bc5710c3a3f9a87ac4690931187630e88d89207043c48150c9a0da1e02729c11305f1149e287875b0a4d17b63b685ec8ddb1d6c3ac86ec91ab1ae4830488b8b7e13ec2ed44818902222a412c5bf1ca51a1e31786868c47170c3ce8622903f16dc41288d511a2235c4888915103e432244ec9010a7a227421c50c98aee0ca403a866d219117362db85cca1e70c7c3b18780a1e315dc19480750cda43be09f82ef0f0943b62788494a1d716f4087819aa18b133c86248a781e214aa3f6c7ed114d43a63ca87930c21439e2d687b09137244444d50e59c2604da19bc3371efd438e36290e2a193432409f50e38d721842806c6fd2019420e2dd90828de71f4c3c886f2984f131c61350e18f220edc85950838f1e420a2eec5bf0fbe177286fc7851216247e49085bb123e1eea86ec5bf0bb943362e186fb21991bce2e186f2a1b712443c250d98f1e16ec1c587670f75223644690d78a6e14d47fc50d58ade1e3c1c6888ca1a70c7c868c7630f09433e336807307ca10ea030c5c5076a0182866c3b70f99432e0a08896a01b1714062900c8a3b143428e41b78b8a16040db85dca19315043c250c78d3a4182862c411087120a6414892112161e12465c3e508691fde00488cb0fed42fe3cb90be9c3f16f470f50c38c521842860c10f027542fe1d690b2a17b01bc09f4fe18b7a0e3c7f040978b86025a85dc43921732c3c41048858d163c8a407c885101d050649088a6826f050429b8136a16f1f7c82050b38b8642ca85ac4fd093923d628788f485db143c17650b38fa61bec3e650b18cd21e12293c3fb0a4d42be27b902aa15b1b2c3d843918b7a0e421b9c37f021e0f0c1b987f2a0070ea40c19003213542961c68ff98b763fe2846c577211942068408780904716ec41150a380e203c409c509b8b8a04ac0c181aea1331f841e7509788d216ba84ac2a7211f0cfc188508d8276))) (q (q (ReplayFast.packedGroup 6 0x1e441e2905d0f9924c65f98a7b12622fc47ee88d11b6e226c45d8beb18662fda91bc3a10e161f3a90dd03b236d456e2af81ae986713b48ad4c0180e2199c8b149879fce260e1c4816f119a40ec888493197d224c4619898317e5261688a8c12930729ec2a58c0117ee2fc40d98983162613b48458fe711a222ec467901b119a16c428685b70a9a152c214810f24322e244c2874f0a3e146c07a80f307b2486c4c38bf8a43715342a5839322392616276810f24322e2484588752076486c1e4911c93073f9c4c288d11176233481d918b0e9e3fa44c1920a98030f1481e8c00926324c45f94c0390c621842f58993924a4112498cbe91262300c619899314f548ce0b7838d0f1e22324c9cbe9132648cc5f849978ec21e024c3c10f01e240ec8d28761130e265a91ac1f9047d48ce7ee88cf203616c428f80f1119a40ec0d9922f17f22c4c918d1a517cd013e45e804f083148be0be8192a37f090c03d807f0045264e5f4899317e22fa45fb91bf17d248b60d98b12a37f16c42868fdd11a236dc467901b119a21d481d84ed0e9e16dc08792191712486c1e4898112fa2fe43b091a511722f9c207817d0f2e0da41b3825d05aa487409d8139245646fa90ec0f10325486e3d68db50f12487460c816f243643aa915c6790cfe18424cbc8b90efa197490780af016e02cc4cac7fb0011264e7ee898583662f94466887520762fe48228b12926324c44cc8997245124c64c28931126648a24c2d203130a26544c99228930b422c7f388cd11a240ec45d898324163fa49064983a11648ac7f48983130a48a61d09228a457422c4cf899d180e48a41bd8397222205bc60b5229a3161e443eb921f8f5e18c481e90c70f99480e3a7918b8fae42963c887ac980730cc1e283cb243e30045438c3f03662c840879203214a1d3c8c58c03065e2e249098c3ca317480c852918b182605f43cb922786ce1ebc3a292258c621d72852cdb50f5a304c3c490a4a4071d8461e4c01862a48943a79203150a30e40d98fdd163e2334468810f207621d46db813f208a01bc600832f1711480e53d8fe711a222ec901832f171248445fb5203862a480c5fb5225879648945428c39036636d47ee8b1f1822233481d91a4a44b489419782c1171148962d883cb1b6a488e5fb8be717ca23dc5fc521f87960f146198791207a1f343b68769243e26644cb87af0f5a4886318869d0c21487e1e2903d0ebe0f2c3c8908b0f5a1d3c90f8a85180230dc7ee84911fd1487e18a8fe711a222ec3c08bf6a43b1d843dd921b86f60f3a90cc06f0652172290bc29b062148563ce8366a42701bc9088329122a0b2c09f5211865219a43c351b3816e46cc253520f833205a40c9520d83662c92905c1b3162946fe0338135237d482612e8368a40f02dc0cc51a582de4692902c399079d30ce9028a850ae230ca902c56b0aca2a1a901cfe711a222ec3c0876317c943de03790f6924301bc49046ff8e0a1bfc30852018c6610228ffc7c90f961b641bd91f7095147f62138560a3f704648c551f9816e453a8a1c51b228612328fbc8af106606728fac767112624928f9c3e3093546f68de8198a3e311b424d51ef9066245a8f6c91523d7239c2e651e991761e028f3c79d0fa147962ad845aa3c7106c25d51e18b2a122a87cc8bb113643e28efc8e70b9d235636288d4a3bb118443d51db8a96157c0af51d98b5612628ebc6370815475605b819ca3a710447fd51d18b62159426d83e52279473e2058633093147360d791cb817202fc011514789e611a48a351c98822243a8e3d18f0f6140162799004a38b0ea43e851c38aa21f428e0c63b213d416636584fd20b146fe8dc851c91a722b446951bd8a7e12928ddc4c91ff546e61f18458a36f0e240b79110a213048488451b58dba12a4253853f2367165c0cc51b180b208fa8d7c55b098546b63c887d322d5456e038915a9b630fd46d851ab8b521ec23f7c3e50b6a1fbc28e51a9816e23a2840d0810a3d469e078915ca34b0e3487551a3894640fc3dc51a1821e02dc09c919f9b6e457a060c0c10351455627b9154a33b14042bf85daa33705dc0d5c12b076206aa8cbc411016e465c8af51998cb6465e44d8438a32b226c21b4e4b887610e428c8e4aa32704ac3b783b5061945762ba874f0a5a0f8c21d915d086d464629f813ea31f16a424d420184021dc432c518d8ede0ed43e8517d82fa1e5c8be518b82de44ba8c4c055010945e63b09178a30f043c487c0b7121d46163ce87caa28305f43ce9140a3071f2c3e4837b0db2067c2539181915a20ba045c05d011545fe87485aea2fb1ebc3d685af0c621a7c36b517b8a821e028bcc6dd0f7145de2ca87b8a2eb16643dd517384b60da28b8c81b22df40ec43a9045a08a3f828b6c7d50f2245ae3b783b30f9545a62bc85d888df184423786ef0975459e3b087b8a2cb21048368fe8a2c7454417790d0a2c300e4042515f905a22ac4874e399c7216ba8aec53f0ef604fa8adc5710cce10ec21c853f0a7a04e428c877ca2b31e3c8abc7610f751a8e3a788a689731a8c25c8472a1a30c848685155883612f28a9c46d092d45460898321027d453e20884a4a29b22f4472514b807a101a8a4c6671cb124460968910a28f1bf425f514590f217328a1c8a5116d45063e484af0b5d44fe0f78240a27b147480d88cf0b95) (ReplayFast.packedGroup 6 0x240c5a4412f827a04bc1cf83c706f60cd419780f1062a3f7c2ef92870ac64ad466592b10016003401c803f018e0644120816903de1a3c3b1842c8d1f1a3c593810f119243aa347caab2522293a216c42d0232044c526442d85f2218c16585eb02764444526413d825e0e7c1d083c706f60cd4197928d01e20c5409e842d0d1e3f7c2ef856315424ad466592b10016003401c803f018e09040f78cd1257e30d2668ccdf25222d1a665c67d0e5a1d743c987ae986b49dc17c468f862a03c40c885ad0f5a1d3c34745318082427a216c3150dfa4a1c21685310d0213dc39c4531a57e0c5495592af0a61206603885c88a6334946d48afb16fe23248d2413d8a62177c28084f9027914c621687671b524af4696442da54633b209ec53d0a6a177c262813d0ece337c6688b4723422aca09ec53d0a6a2c0c6cc88191af104be1cf83a1078e0dec19a832f251a03c418a812f186a3f7c2b1857f085a14c409e8b030ece2aca09ec5310a8204f43b38cb2903346845c3413d99be334465f8cf519e21e3c36e87bd124a36dc038813c8a632a842988cdf19a232fc67a8cf1168e339c2dc84110f1e1b74087850d226914c695f8cb3190e329428685bb18d232bc64e878f0dba104489a442d8bbe03c4962842d0a622ac49648ab48a632a8c54a8a9f0cce1e14485887521b21efc36e8abc885b03c42ef92c5085a14c466d8ce519d2332c36e86670f7e1ffe83687848a63329c6408c631946199c9398784885b03c42ef92c525961ffc64492b7022610b480d890d0f06199c658442d8a1a14c4290842d027a206c2f788b9122e4932216c42d08624b1a3ffc1130bbe131407888190ffe31fc36e87bf124a22ec95b87808fff16ec28686670f0a1ffc485890d10ea22e480d87bb085a162c28e48198b76044c2868c851032242c45c8411193520660898c9b0f0a16ec28684111032150c449901b0bde249409e84310a3a162c3dd52cb98b23154964d2c9121621d43dd87bf0f1e1b7465c52c98f0a199c62552c79172242c3c152c5898a14f43b192950ec233845a48cd3234301c48d052c38b161732960c7bf10f2172a95fc1190226297a95ecb87120a2c0a95dc5690aee2bc295cc5b50a3d30d619a83c7065e03c4946837b07420e7c18a8c35256f1d3c95ac7ad256716b40c8412f866a04bc958c10b02f20642957cc691542240c59c52a7a54e12f2956c5b10a3d4aae9558d9b0ade15dc2b98ad6a55715942b5856715ad366e57a85711b354a9e15484baa2cb18e43ae4c35a2ca30d42cc912ea5434a8462352a3997e2d1c4818ab2a2cb30d459a8cad1956314c8b28a9c986b1a3c2b792a3188e4a9c63144438c5630d2097c3c7007200fc0c885ab0b5a1eb43d786310eba17fc0978297053e0a7412084bf0986110c7fa412f866a0f1c0c885ad0f5a1ebc318875d0e8618142d585a7001e0cbc1cf800b025e00fc02080390b820a3436b849709e213bc2c28561096638bc0668ecaa25f2cd46568c651956314c54e810f0ec244ba954c5e5059b0b341bc52a78ec64202952c767123f247c2e5468f9542315c6528cab02261a3a951d2a10ec6420454d890316654a865478903164d4a7e94a8781121621d48408af721b22ab2840c5b121014a360be928d0321386e70d8fdaa53b044c09d528d865e0f141e5928ca53705f40c8529987ca147294bc781092312442e552958ec21d8c55a52938ec21d8c6775291816e385a947c79d24d61f2c3a48fd4a51b05f46da879706ce4a2e3a28fd4a513043c5a3528789f2177a942c58d0b163fe2941c395201d4a06127836aa4ff095c308527d8226423293dc76318b149e627f85dea4ef218c165813aa4eb15fc86e5273a0da4362938c7632192436270bce7d01a2385a937c41b09ee116a484c383023224241e1526d81020ccc091901ea4d705f490a526987fa04241785267898215242ec5257a4ae114a930c7fd0d65241e27f86cb120e2172918c6cb2009247e48f88cca44f36dc4688fe6a43f1e441cb921f1b69431e31890c698671e441e28c33207a1eb43d786bf0c624182911c00d010930f620891a09877026c0114c3980f6008a61bc393079d30d631487b298230314261493197d206fc4984c0589f22c8637e8738963f1dbc9274985a30212a2498c93117d206cc602908b163e30ec5438b21187e30f43f0810f0ec2488c4c24b1fa11606cc58f8a851512292c5468a8b0b621f8447e922314fd2c7e84581b3244e2c7c61c8c35186e043c3f09223222e3042913c1b317ea1f849118b1321162fe491c9230a44705f43cb8393241b489c6da520b87324262602d22917e606cc6028a85149629f49308a8c980b2fc460285b1244542f619490bc980b06cc602920d24162c8c3f08fe71b6a23443a788bb1fd130163cb817d180a49963f08db5072a0d9c931c74524b130166218c0524c33f9c92fd16f1199497627984bea4b70e541b352599faa064a914d18b0fae1e443d786310eba18343059228a4af00f484f5255a3161f5c3c887af0c62170c0be839720160da481e869d03a21544830925387c216ba928c32f079d493e37d87cea49b10ac3c1524b91820022924c9830b99491e3ed8397248b1bec805524389223f9a920c3e3092d48fe1ca83cea47b16c42e5523b8df212ea91cc88f1fcd24c65f481bf126141763a78db49867)) (q (ReplayFast.packedGroup 6 0x234497284c50ba136c62bd8197254215bc2d985cd11a222ec6db90b301e214ac3a787810ebe1d8481e8c5893b327541e38c33035a01ac09783150ec636c473a89d9236e04643b187d7208a322462e838f18063f843cb82f502d236ca822c1190ade15ec42c88a7124a234482285cd21ff16cc64a48a7917636dc4534e758ade139c87f8e7490b315ec47a82ed0e9e03c442c5033838e072c17b4db180d627541e38c33035a0cd418a8db1071e1f5c5514db182321d8c2b789d9236e066c54881690b1a1734466885f10ea0bd482282c7242a2a8a4ecc56f105a40ec45d88cd0f0a1c742e849d580d60cbc4ea87e118a927561e383150fc204643b187d719620e3c60191fb05ea319c0be92b680d701ac4ea87e1195d275603583cb186606b419a8aa10ae20cbc0cb928918ae0c547ee88cd11a240ec6db91b7027631a4078912880d730cc0d68335154215c41978197251227544ec8c57025e145c18a8db1206649c48a1858d02da05ac2e585c911a201ac0348db70fea04ec40a80faa4e315ec2b8882d207636dc466813b221e03c42d982ed1925450e8db8fe1222206646348cb306f602dc9385033954215c40cb90330b9204fc2c6881b228640ec1bd9110a5cb49a42bd83f505da454c081802300f6107c22a4db1898a138c27684e909ae324c6578c87193a1a042bd8db0986706fc619514396722a8464390330aea04fc8a1881b18d240ec0a08fe1239232cc938d27119394b860e981d106c626a293bc82f115a20b42de9276a17315dc3338071027e42e421d527d992a317c9388c8aa4ef02dc20888930b1e1292938c70b201542ce2bb813a986704bc600c5791fbd236e2bb8c00914f15dc7f486a3027521663b1927c835b4b841978c53066a2a744e589c7195604bc18a88a718ca06b41e58c331b6a32b43a78fe9121640ec43a904525cd06b63cb81130ec615dc4e3850f07a6236c3f08cad19524b946008b35190617140c1885906ce0da40d685af0c0a1d1412d80c511ea11ca453c12f25c20cd454e832f18a6044c6558577062a42cc1e987d70fc232b465490d9180249c44928c830e9e36dc2bd88a7027542ce09792e1066a2a741978c531956272c4e38315186632b408987630aee436449288bb1b6e1e0409d92770e9e03c48298c8298670f2c859903d0f2230cc3b4876d1fe21eba973c1b3166939a615d8bf2824b04949698fe502ee06b408481291cd14b961c791fb18060bd47858c65058e0d8c1278bf304fa3a42971c78120da1ee2970c32f18a632ac3b1839f07420e5459a8cad23f6319296fc50925b6141a96ec17f25ba06bc0c085ab084612f296ec55d025212f42388022a5b715ec17652d58d3e11ca968c109032940963c888d52049492e83087cea4531f2c380c7010f992aae2b885cc953719cc460883e885b492c339412f866a2aac216832f151e2a7409792d115224b545268987153533463c7891e885b2aac0978335065e334496892d518ca48a421652438a9a157422c4cd1825e0cbc6688c57194a4b4496a8c69130e2ce291cd23922213346097832f19a23144921874f25b62ccc7f4890b20764b448db8c62a5b704bc96a5243825e4b546688b3319a20cbc628812f02264b448c58c63222e329a668c12f065e16c4668874f24864b4496a918b188e2c9c47e8c58a48733443a7812f2316490c2d888f71fce233481d8875208a4b4496a8b28a4874b4496a8c6b130e2cea668ccd124863fa289fc1131b6e218409f82f900ce44fa668c5b1025e0cbc96892d5188e2c9c47e816f18b233441bd923921d54b66302875ca1031d8484052d78fc22172668c7d719a14b560d992d2824b04947f252d382ee063a968d129078a0f2c0be879724194b3e1278290a59b1b543d752cb8daa126a2f1c5cd0e9e178a964c4b50a0d4b1e26492c588c2129a95fc74f21194af636687ae955706fc55552bb849e0d8a95bc2c7255f1e5c1b352a38b521f32950c113021e2c9a944c113251144e60949138a53f1b643e452919962199c644528d8d9a1eca93bc57700e24542939c0c5035949360388e4aa44f181436b522582f211cc2d7514396722a8495f90331ffe46da4c2c9850341332e1d087ce955704bc0ca48c98b6a0f948a1486382322324888412fa51a0cd4078832f062a04bc1e283cb037e06cc6688ccb1556218a89ac6cd052904f689a813d18b144d689a8c6b07122cea89ac38b071e2ca209ec13d188d098e89a826304f209dc75151a18f261d7289ad1351d3609f4798513584ce099474e512f8bfe1d7287dc00b21f5339e01f8c358c7241aa097c12f20de30d43f183d299cb003400d810a99a3462c3c8903d0f5e1d0c9124c35825e0cd494680f1065e0c541e987d7186a332e6558ccb196631a41c592ae999732fc67a8b47071a4a8a61ac335025e0f4c3eb928d065e218c197928d01e20cd418a8aab955631645518c6b120a2cea555caab186a311c593838d254130d62b78c351522044c913813a986b16c447b4aab95363144599890518c5218e632842d966a05bc897413d871a2c9a097c335251a0cbc18a83c707420e7c09e812f085a1a3e2b792ba885b4ad43a780f106f610b4347927d10c5240e366828e90c703c421688631582420455f486381e24a7c54e468f988e2c9c547837b01e2240c629442d8ec64a5494987611982) (ReplayFast.packedGroup 6 0xe343dd93618a82066a9afc06f0b914d760ea826f050a3cca1adc35b0b5d4d6e1cc83d29fdb160c1ee83df0d023fb29a5c5c30a220f7c3b7934aa6b30f84288935782fa4d563cb85aea3ab0e348ea53538b12129a90fc57d243d4d463c885c3269f0f8428881770b5d4d361ee83e10d96126a9a5c1230ac13b0605b8ec0944b28b451283e5146d4d2619390b2a68f07e41d28310a68b149420553438b023f629a0c87921b1223e447819c9c3f41fc0cf4df78b16166470f4dd5837624c26e8cdd104ee09fc6ea4dd39bee374a378c6f70de2184299fc1f9061d4cf60fc83b89b871b7405b8dc2a677074c0e8836a8437071c10d53398b8616fc3f34df784ee37da6fcc1d104be181c0114dd19bf209ec6e853378b6648ca99ac29d06d536f63a082d09b734cd46de82771b714cd613c827d1ba14cce110827917114cc60b790ea841708cc105530f8f5a4c3c3d8532f9a022da265ac38d1969082e3268059041543be08790eea65b1a44359532b8072021a994c59f257947ee3b391faa64f1c54162512586964492992c387070a0e0459e53238b6248ca5e0c38d17814c861c7838b16954c7e02593109a030e24680531d85d6205a98dc69904994c6630d87150c7e2a6c2f253178e2a18fc3395315870e2eda989c84503e94c4632281f4a61f1b343f3530d809a190c0fa530b919a48f62b2923ca61323044245307805e075a982c58121b94c0e3f092b6a0971884980904b0d654c0601781daa5ff112483352fd8bc2179c35952fb8126093297cc1bb03294bde05b84d720fe067297ac411099e1292979c0c521350a962af87c9054a1f2a6b3cd671aba133c6be4d5789c2355a268c4cb09a2356a6abc4d509ce355a6b3c4c909b6359a978c6f5084212ea977c0bb20311136226862d007a102a976c1bd233923262b388c881d303a404c8022a5d715b42e840db8c2a036a974c5330a7e172c447819aa1f315cc33390f8a5cf135436e92e70f7214d429e85cb11a6128a973c927125222b447384a30a66172a972c03d0c5a113420452e39f221c647c752b78d4218d414586d6a5431d84971521f820e14a279ac4290d053cc631986370f6538c61108219044e38c2750cea11e8a09e475c4ea184ee09f475042758da21eba135c26b1e6a3a9c1418f6284d709d4138826b1d4109d690f8f4484df4a8413a8ea304de3a7213ac2751e614a8675b8f4104da3d82799d2a104e20a0c79952a19d4a09ac74f528984261792942c7910f5d3e760a580829e8f005c00c90609e7f3e747a3827f1e7d3e7613b827b1f3949f61a48f64a24f159489352718fae422c1e983cf0376429292fc4f10bb1487e75c826d1ec545360e08fdea2873a2c1358e889e630a1c798513f825e0cf2852c049067912462488784a08b15bc33490db0b9940f631a9090a04b15e486e41ad8ade1732024c335035a01245268c33836641ba4eac4a7120b16242e541ad986606b4024812f065e0c544ea89049fc31a0493749d593aa41ba482cb39120a2c9a73ac5b30b952756024832f13aa06cc59349d5809227546d9c1b31671275661981ad009204bc18a81b3120b24d44828b2c926b15c427480710ba2384c8a84905822615ec42c88a7165e1c1e4688fda8d7f1cec25a873285db4534339416b839e073412040fb807e010c294406b8dda2a8a024c0fb0d7e01240b58c33035a01ac17686bf0dda325461981ad00d60bb4376856f025e0c542e8885909d23222376c1190ec615bc1c7928502d91afe176811900d61d8c4ea8c33035a15bc19a831515460e3c35f92850b9905ae1768c33035a01ac2b783350b6605ac0b68aa28d7f1d8c46688d110ea22ec86c878120ba2a420b6d25f0b9905ae61981ad0b6601ac2b785cd009330cc0d6812f05da046403587630ade16dc28b8315119a234481d885f1b6e46dc81990b3027e03c4024838f245e31aa07dc2ed13aa30cc0d6806b0ade1afc2d987070b9a1bb44684049804e43ac0cf859302da05ac024889301f60f6c4084707986606b42d982ed13aa01ac2b78335126a24dc90f8701a4922a4235fc12f05da27540358c33035a0cd418a86bf126a24dc54b921f1b662a4454f87630ade46dc73a882d152a22ec82188f48d7f1ed4176806b0ec6275461981ad0ade04bc18a86bf1cea1c04376882d11a217342e8858d09aa44441bd927d10b2495462e4701a36e20b4376c8bb21aa429235fc12f13aa1bb464889cf13a61e443d787ad0da21afc3ac90610c221c1c3e446ed8f22275442e89d50e0230cc0d68791025e01ac17687630ade0c544dd89bd243e317c4828389236e03c441688bb0dda196c3c1874f0f591bb689f90670dda14b2380c791025e1a0438089bb137a27663d790250f591c0627e86cb0e750bb64ea806b032e30cc0d6812f066a0cbc18a8a8f25422764625870105da3132376d0250dda1cca380cc4b0b6615ec18a85271fc231641d0879113462694380903c9fc315bc3b092330b9a311c4688db51176410a6d9c79110b9276661981ad066a0cbc5478197254201ac2b789d911a236c627485d093b30cd41978a8f186606b42b783151b6e40ba4eacc33035a01ac197831513aa27646d88c4b1cea1d843eb8c589b630cbc0cb833513b22a3c95083c7186606b4035812f062a0bb46d88c4c85db15ec4d189a50ade0bb407890b31b6e)))) (q (q (q (ReplayFast.packedGroup 6 0x234481d814111760e6484c86f1062a1e043bf85410a7a196c487873909ee2bba9ffd23315214fee7ed88cd11a240ec43a8db727eb043c9fa53f3a7d64fcc9fc85b327f54f761cc93dca7fb13dc9c053fb9522422c47e8aa2a7f30e4c0be87e127b61e5c3d783670d8a0b543ae53f39fb623446db88cd10ea40ec08793eb27e64fd69fa8761234a4f0c1bd90bd0fc249445c653f5821e42f49fa933106f6422c5cf87e124a14fd68458c6aa7e73f6c4688db7021e0e4c9f9876127ea4fde3a793daa7eb3f6c46888bb0ade4f7a9f9d3ef07261f8485e9251173d26560578994a7e30b4c8df53ef8fb6025a9f5d3eb151d4fb618a8780a7d716cc2b785cd119a40ec9178c47234a4cc41bd927118b14fa63f0923ea7cb311c9f29330a7cf1d849f293c28d7b1af4308505b8a96416a8d8d1b101094f961bd9098a7c70e348ac4b1f87320f321cec39d0fb62c7a821c31520854f8637c87910f92235646a87aea7bf1e049eec31521314f6e3f08db4a70713dc9c14ab1956230cc63b51ff816e47fa558cab118ed4f663198530a7af041c97c53d587ca3eea9e7c4bf0986106c28553c980e245729e3c07117894c0e1948b9aa437419c2964ab19562486c59b908b260632a42d98c67246632c2981c1bb2535486e90d8b36a4b715f41a8521b995216cc2b785cd119a40ec9e2921b26ea4f2290dd25519612ac65588b3699e70cbc88d4ccfa56e32f63d88be18b5a064a558cccf17c22be42d98af90ade2ac49e785cd24aa233490d8ac297c3333c0878475197a05f43cb925524b6369c6798fdb0642234445d8db71fd243448a890b30e9e196c03380f11b6a1ec489483c907960da485e9303048a2f8292dccbd0f2e05f40878761278a33ac1908c03071e0bd4163925aa78b1bb462a4ccf999e4f1c9e253d3821e03c490753d18aee04fc3c280670cb6090a9e3c10f21164f1a9e2cccf21164f12667cccf153e32a47ed88d11b6e15dc3cb817d07260d9c16a82d306d24f4490e90c0a7a30c541948b9b13a646fe0e881f904ba096c91591be999f333c59b53c99a5646dc67953c39bee1eea667d3c3199e2a7c65ed3c9231649c43a7837b197a3f6c6544cbd919a234481d88bb26623fa465e4ccfa786495466753cd9faa1bac2fb86050dae1ec2667d3cd279e32a408785770b662aac4688db7027e01c46bb86ed199d4f3e57c8b010dda2ac29e6ca9f064231529e5c74f0f614f0e84593c3278a4f2608793c798ce445c65853c595f22c0456185b311f94f0e9e18c84a68f152c2a69346a78715cc0be8a9f1952043c26d92eb00e223446db921d02714f060839133123a057a992c10f22292d661c1837f19812d269928b4916b14efe2bf84f510054a7e3af929e9e073c0c2eb8f82a30b4ea42df87d523094ef615e82b717114eee23080b70332460425253b3a07621d49d9528182fa1e5c9404863870e0e442cc88229083044c09d88631036166443a8840a7730dbc1b95185875a45f42a89184a3c3162c8f053b78206042401153b582fa0e948084c39a45615fc27a841b08a6116c01e8c38a7670e1c9d8d1570b3243aa9d7c37f021e4cc47fe824aa75b40ec43a819d0b32455a9d5c577064e1e12877c57721dd44663ea911891ff19dc33e88fea7530eb43ce93a4a74f07e4488825105554e960be900ea74705ec0c853a184be17d4835522587be14442b0510780361454912416b8bf6180c341816a820315f40809106a267487c2be913306a144262a69108a73f17d42fe8688a73b0484032539b87ca19b47de539982f611c4051539783a6073c1875395883e01929c9c38707022ca25a4c37f16914e4622d84550c5a427a9c7c2b717cd4e364e589c710094e2e2c1815f02c2020419c5389857a2e927b3cf671ee20d247d253878b06487c083844902bd1e1e28685b511291dfe3bf85350f0d4e1626e86670fdd4e0e37e91e2a23b21d4436495d8ec2256e36e87bf207e4b1245ec33302c91b6e1d9876f02460ccc88e46ad817a405234dc95b12ba008a320c12100f2057a1edc10703290d46083852a80a71d842b487810ea240cc17c82f50ec216ec28685690b6a209c3c2878107b6190402986170f1e16ec33481f5108622f435686db08c61a6c1a88894a5b317d496c53818dfa40aa9bfc57f09ea176a98cc5b5253129ae334866714d52d261be838116914b8e1109318a0970a1c8254f979f2e4b8a840c56f2101241e3ef8906a17b15dc85e52118aee48428b1c57722c51fbe2b387eea6f315dc9bc5321870a4c8297dc26725f5359e6ab8d6689a313542684f9d80723e72893c5b1224d4a2630d92889b371a3c6cd50d18aee43428a8c57722a11fee1ed87fa88330f6c20c53458c6e4d12977c47125dd1cf6018873ca27b15942d8913ca6cb06f4982514d8b024532293c57b0a4d21b63c7838122ad0d4e1a9886d10d617ac491936481bf143c06f537d8a1e12e62d7809d09714dee02d8441084d4de63b183210f054dde23092f4a5cf1e3c97348f1877a23c29bac3a124e127f64fe8a3d23f627ca9b9c395079943b61ee83e121d94dc62bc88eea6df02a44644ed98cce3b629b6c3dd07c2126a7e1c5c126b13f067e087131f854dae2fc860b0c0e18047f553698ec2334276cc6dd016e3b629b3c5ad0f5d38c62d8891e91af38c446b8f2d043e390a9b2c16f26c7) (ReplayFast.packedGroup 6 0x1d261608a72861b15dc087908d02761d842f78bdd122e484212bc3bb032e0e5c11682f1061a3acc7ea83930f2e05f41b382d503a60da40818109139639a412a93ed04ae1b4c104430d88ea0eec0cb83970e1e08b4178879702fa040c078830d072a0d9c9d293cc861b49543cb83bb032e0e5c1c993a5061a1d8484682bb150d0c3615d8c3e85e34dd411680f10776065c1cb830d05e214a619793fa85e308b407882f1061b3f54949908d15390bc61cc82f1045a040c08483bb032e0e5c2948291052a0744186871f1c824fc2294c2bb0a510bc6902822d08ea0eec0cb83971cd21b4c08487a50e920a2c853839905e1155e20f80de85e30f340c481f905e215642ab83108e9308b43d483bb032e0e5c73483990206042414681d1061b09443a48eb3061a3e223a4c1f906120b84305874920f11abe2fb92268bfb1a8412f422da45e08b2246c1d305a60822244c4890b121232187c30f071a0e24677430f9a4e0e3c65d422d8776065c1cb822d27f50c361868afd071a2b02186c10f0aee484c923422d809208b2178c2ad26fa0aaa166cfe923de46da116d375045a0eec0cb93fb072d08b623a81950776065c1cb82cd061a064c14a85ad02f207840f1921b0f5e41341e4830f2436064c0bc904d02d208b49498a9d0aee043c3c0890b122a40ec1658199019a04fa116c1cd061208b40ff82f107ba4152186c2cd032a0eec0cb83970e1e14a43578ee10792064c2d681790f621d6c82685fd20d603ec2a5854d061a3f547c38f7d251e3da22fec841061f39047ea42cd841a11d41dd8197072e17f40c985ad02f20b343d494030a5a414c0f0803d282e08f40fc8fd4859b0f3c3d6904d059a0a2c1878f7f1ebe3dac1a48c64859b0f3c13083bb061e3b747bf8f3d00660b340eb45fda40611d41dd8197072e1c3c36b86a10a52098c90184750e1e1b5c2fe906b008649a4296850b1fea1ea464184e50cce3f12294cc13150e4fac61f430f87323f52116c70f0a1610247cb8529045a152c2a6830e9e77091411e864d1fe921067be88411e75500e3d49203280538b60378e2ca83318a491a44b1896216baa0bc70f08ea142ca0b4e598ae6199c26e8e58a82f13947c95415807e042a846c10f2119504e05b84a4a81f015404153ff95ee0f9456e53fb85822e62759ceb315393f567ea8a9ca7ef1dbc9f7c1f9024f0c24188812705c14f9e1018310a7cb043c903528f86863192923cbdd071a2ec27e4c7151f313e6e2a385ae9dc311d47708f9b153a139409a8fc91cf6142c22482f0a40718c4319852c9fab0c846294e138ad215cc6b5484184ee2fca40fc41f08b5178e3a79126872f2ac440f85e3072e2102380c4c91ce90e5e38080f11c260b941cb806a8e0303c4709856f0b661c02709c1191fb60c8470990b290832a74558881f0bc604643b180f106424fdc42043978fb60e5c94747698ed23f52420c5e3064215dc40f80f1240621049235203864204643b192032119491e19081191a4e46dc7fe90b2986f18d48354841871e21022f1c81f1562491c9f28a8f1562207c92393e50ade16cc9f393ef0ec230dc18a85e327b54fbe9f78aa2a7db040c08482950522078c12b825527da4eda9f3d3e50b664ffc1ce8aa2a7cb15bc0788fdb119a234443a8db721820c549f293fb24aa4f9a9fdc56f01e23f6c4688db7281e43029f2c56f01e23f6c4688db721820c54466903b27f64f92a08d117188d41e683c8022a48f491c54e53ed84121dac83c524795624fb49238ab1103e4fb46568c530ec2043c078940f27ef4fdc846540f862a30de3f08c36a7db4fb48458c52a7e318e48534eb386522e6240fc81f166a4fc440f8ab1281e3aca90dd0532435503e54e9247195a264c45d93f71fd1503656091fb15f9264e4168992a81720b4a04cdb72179501e1d08f9ea80b108c2615403a0a610242964eb3953a3acc6325401878a3c42759ceb327d632b43f086cd25093ace19082e5214a2fcc3f080a91d654fe617c8b9927eb07bc9e853f1903e2cd440f93f115394fce22f9382a7e3207c5588c53073a48bc9f6c10f18ca445c65653eb8ec24c929f4c4df08224eea9f0c24f05594f7e16a93f0a7bb030c011481f9562207c9ee8a4d02260c843b185b309c63f6c90c87e1119a2344582885f117636dc02493d1079e07bc1bd82f8a7bb207c55893df0ade16cc2e688cd207646dc9ee8a90a7bf15bc7ed88d111763fa4466903b236e16cc0b6874f24064f6c63553dda7ee1d8c2b785b309c6172c46888bb27da4fa240fd3e1149a4f8455893dd164e207c59684e31fb601c484593eb11a24f7c44d8db722b9207e2d98393165a1f8440f925116094f8655893e127e546c68d88244a7e716cc547839d154623f49178a90a7c32ac49f08fdb11a236dc4668875207648bc9fa53e1a7ba138c7ed88cd10ea050481d810f0b66312c4d289a3103e47245c58c4f00921f849f093e7a7ce31629eed3dd149a4f7459393eb20a6422c3a7922f27bf15bc2d98b3b1652138c7ed87610f1e247c468837b11764f7a9f5d3f921161f842b785b316762ca42718fdb0ec21e3c48f88d106f622ec9288b0506521e043a78be10f594d6e3f0935aa7bb4fac9f9905305e21d3c1ee83fb245e4fec3ac94010ec215bc2d985cd11a222ec9ee8780a803422c3f0856f0b66252c2e684e3119a)) (q (ReplayFast.packedGroup 6 0x31ac63389ad13522352946c89d18ce4e3c3a787df25194a3e3b08862a49f1a8c161924f216e043c88b8cb10faa1e443d6916d0e9e0b3462a524f8d46043c9d79117249d495e2da9074a49f01c46448c85136e26e446a52258dba4b1445788ad1066249c0cc859922cd460e27a841b0afe495c9df50b98c6618a42294fc98aee22ec6db8785027e196c03393be902b139485c46a398b61a8c1908c4922da2052351c8150f221f540b7810f0aee1a8c91284e5249e15fc2ec84f518e2118405b93bb0332460c29e882d105e1dbc45d88ad06761e14962865b1f91493e272810f18da42e4639522598ee42dc0b7810f244a4fa463646a38faa45a43519225249e13d4638524f8faa45a4262810f05de31b2912cc770baa31c2351c7d522d213142bc816f0d4542e61f290b8a1670f9426f8f190ba63eea351c10f0aee02dc9dd81990a7a20b445d8db70f021a8c85951758ede0ecc3e8513b8ede0ecc927489d864e15dc3b0838722e92086877889d104117563ec86f909f24a1c2ea85d88f931dbc3e450f38fb24102177d0b905de0f8c3a7937085df15dc0388667027e0bbc3bf505f8d021cd27eac76f07661f3a40ac10f18b6445c63d40f78fea205407b4edd8ec60c6c3c046838c521a0a1c8c31b02320e42168c327117636dc43090d11fd24d2412582f505f21d0407082d099f70e1c1c18cee85a30b4482f821a91ab1e443e988d50de517ee54e804f0bf631d467d90bf27523b746544f6ba7522fa276ec2b917e533ee2fd804f18ea0c9c087857702fa32b41c38cfa9cd31d6c36987b09cc7043c2bb8cfb9392206c4fed21d0275272681d88752761245e3b087970db21efc49288bb0f021d3c6da87210f61025e3e980968bf7319454e85fb1faa013c19d810f18ea314c1bf93b90ec62fcc73491b7104e20b465488bb1b6e218415f93f88bf731942fd804f08ea05bc63a8a9d064e15dc08793b9033639a49d78bf3105a20bc3c8876f00ce22ec6db88ad027603c44138ca9057e2e641d981f90fa21b643858c9908c2132c25192c50a7a02b43c287810556196c3a78ccf0481209e3c887d325791e1e3c7913b10d91a1601687b08cc31ebc3d687591fe1180e0bd85ae8bf7013c63a837f18c9155e45688b688c7118c67d83871a4d118e1bf838d1a9d08b64888556809f08b48a6804e863f17e43008684859318043058773244905ae2fd86030d05014e0bd85a702464e5c912891b1009013e11681bb253608b418f810702d6014c0dd93750b7a4a4c1878cad07aa0c5419a8c65173205bc3c7915712462494494886b117621842f58edd122e10a465089c918a614342b4878702320bd4879878508c2118c41381a105921d4c330804e922f4a4c70987850cda320a0b5c053045a06ec1988e6280a708b40dd8053066205ac89480ff122d05ae3eb822d00a60cd418a83bb0fc22ac45cc8669063e041c6568c651f1215a46504053845a06ec1e68395045a1f841dd8ab127ae05ac7b587d700a505ae18f822d037606440bd816b00ee4e320b5c22d063e06ec0c8817b13fa407c0b549fd82424e320b5c22d037606440bd87d7079a3dac94d831f06f6041407f83bb0fc22ac40b589fd004644240fd81650a924e7405680c309ca32b44ae8c989ed708b40dd8b1e863f4be41164053994232b45cc8c5318ca0c7c0294a6f8b2a121a442c31106121dac170422d845a3dac537928f0fc606fc7ef857f0e1e4f9c5358884a7cf04bc906539b80e639aa9bec3e509ba199c2b4816f0f1e455c4928929113617ac21a843b0a7e03340d051c18086470256ac4070082065255cc407080a419c01e862d048929be0df8475251e3f7c3f1920d07a6152c2b1857f062a04bc901837b242629bc579937d15b129be23a92130bbe4a1c53787910f5e1c8c3e44a6f811216f453793e727da2ae456a939b15a54fb633680731f1239b41f28abea7cf4ffc56e80731cd929be2de8a7114ce29bc53c939b8a1a16d49f6537d94ea1a2c9cd528f837e48340978fdf0fc6480c2bf83d301120e84097928f0ec24df49f353ed82de1e3c230913b22ad4f9e08791151c5e01c45d6528fa51e4df60378e2ea51f2f24923c0711c5d489e0448e2ea4273cc4202520d837e1f8c1ea4f898ec21e3c1c690de9ed708b47c48f6b240705f43cb929b07960f149064053871a1e3c8ab892510c222ec49489230232014a7c4cf6b1f1205f411683bb032e0e5c1ca9202a423300c1c782f4a2eb1e04485903b10ea45d48755203a02241e615d89309f134dcc7b5d3751cd13da603790ee9ebf11443454edd8392072c1ab4529807e30da116c2f1045a1d3c76e90071dba05f41dd8197072e14a4387822d0e9e11d40c981030f2e36d41e583c906d20d9c7af928327993d7e7af86a103a204247b486d70c66096c47793b71222152c9f34f6985aa1a84369825509193d7e1ee93590a8e23ba770c0eb05c13b76116874f231639a66328cad27d62a72294ce69214a39a41dd81970a520e5a759c7710ed63fc23ffc7610ffe455a734c3cd072a08b43a7918b163e319465691fb18a52a1e3ca825e8fff19a43ff422d85e208b2186cce720ce4dc2178c1bf1801095e224891d081108b6116810305e2095c18689178f2e05f494d83cb078a36d4420c6eb06cd0c36178925504ae0c5411680f10776065c1cb832f061a) (ReplayFast.packedGroup 6 0xaf41d28b990fda0ccc55c8ca107ca3e021a8ccad061a160c542874f06a229c42ab87610b7a3194650816f11d214342da80b705861e1c64c93f319512a160278a7108c6155c1868a85155a32b42c18a99230614dc29982c3057a33746918bb11a2e02047f04a85995a155c1868a71157a0c946328b99150a21b42fd892301e2041c80d92b919412af68c182c3057a348c5ee8bb0953333ec949858315322e943c080811fc22af2538c557009e1e5c538874f19d736d43d887e70d9a0adc5f94a958ee24402538c557061a2a5429b85330ad22a1467d8cdd14e202042c18ceb05863f846544ceb927a362a66ec0b708c24482542c5691942041c5424bdd81020ccc340911a95ef041c0c94a958aae2a5457b8aad174b4a4c3c088bb058633ac4c98da695ef013c54a87e71b6a1e5c3d78631061a160c2ab8123195a29c46548761070e17ec8f4810719321d742e0841b0a261dac2b04abf8bfe182c41c4a95861a160c2ab8a95252633ec54c80810d0249bc55e8aad0f012af6485903b157a33bc6ca8119016e067a55ec8bb1216264c9d680b719b92ab618d8c5295332a64192831b17492a66949878111760af49c4899317b92a561868a95020e32841868a9501e2160c2ab92b9116232b4538838701021a049d6926f016e326254ac557061a2a162fd8a71857a2e6249ec107245d24ee2be9133123a058a3f6c57d020e44cc48e87d982460ccc0b1469f80c61582311c3a5274917ee09180810666408a2abc04f18e90c3602785fb05de188c186855726f90c36186862305de1fb43ec847505861a7a3ecc2ef0c460c343ec87ed85862a7c2ea816f056e45b4547811927d2209c541430d8c460bbc9be82ef061a155e85b8a94861b188c177937d1532137c2b9830d0c460bbc3ef87ed062a0c6c1928a7109f224ec0be87971b6a228c3d7874f0d56155c1c38a85230e24f2538c7df085211d42ec8a9124263eec1f28aad268e29c23f6c7df09be15cc8c2893b0f2e36d445187af0e9e1aac2ab87610fda2ba449ed36f1505155e2148af70b6a155a49dcac7157e24f449d8abd0ec2029a8c2c7df09be10a423a84f915221e5c90988a31f760f94542c2b715092a66186862305de2a648c251958ae616d41f2851b0ef610d28c2c4df0ae60b0c5808af30ec221b488b83e511d243ce492853f019a465254cc62305de4ec43ef837f02de13e42ec85490dfa1304056819d0e6e20cc15b86cd125621b4546469fa30a2b0a186c62305de0c3434f8a9521e64df234fc69f061a188c1778a9515462a6485b8761070e47a454f469fa532188c177937c861b188c177937d05de188c9c6830d0fb205bc1bf91b115310c363ef847508524e3428785bf27622a440be87970b5e228c3d781930d3e11cc53d830d249d4ec65518a9923531d848d4538d85864a6454f537d85862a7a94cc7df09f245a2053c5b50ad2143426684610b7a10441f289b1115222ac450901b1126121c94c8115022e029c05280f6a58b0e349be528d8e9e1dfa927c0a104c549160fc8240a44b196c8fcc74f0ef9232e26e88caa3ef15fc27a85d8a3d3139405b895aa36302dc8fb89b0a30f02dc9d688b10b6a15a490e929886cb16342c5819d06ca455a8c1c76110da4454492853723d144860cf91811be51fb62b989b10fda1e02354c6a908e5155e57b8aef27fe26c42ab851aa173226c21a47d98fb22a427e4c73f0a3537ce26684a49363137c23091f88d471d84474462395260bbe4d882ef0d461f546da879d0f5e18c40be933b0b7e4d6489083270f3a16fc19d8df30c451f663ec8e63875a491261cc5790a5526c635182ef18720b0c4d84c3d8afe106c27a8454987305f408793b3103630e2031c3df00c530e690e934893630bbc3518797056e2fe465888a38fbe4af2244c2d113250bbe351847505de12248799184902b0c84624448985de1a8c0be881509120ca419088a318f51b5e3cb83692022097436b48a3821e2e3c4da89b11892228c3cb83a506d20d9c12e825b05aa0b4c61c48a3919231c2244cc3d102a0bbc2bf86a302fa043c23a879709ca31ec3b088c918e2106c27a8fc91146398c3a787b10d5642e48c1865b21de019c068845507c61222731d21d2119232627288c8987b0bbc934850f102a1a8c0be85bf08ea1e5c9ac8527267616bc63d8e6306f60da41b380a10d5211cc27a8c3d067613948088eaf228302a45f44c3d85aa0b4c2468c39067d232605b9224902b0bbc85b8c7685df1a8c1778815064244846244815902a1c3c351817d05de1e7499d85bf08ea44849ac87d5067613946da87af1be63e5431885af0a0a1a7c83091408c4716bc34f90610c45205617786a302fa15dc0c980f118da31dc26f80710baa30f463842ef8d460bbc18a832906422e3c624881518ee0aec9da8be8902b31b43cb817d08ea1f7c6da87af0e9e1aac36684df17d202a44648c73032604248b4830d0e5a46c2177c10f230e0bbc639881518d90bbe8c386a309ca1e5c0be810f08ea064c08480f105de34d43b0924ea30f1a8c3cb817d18ee31b43ef8db50f5e1d3c35586cd230e137c5f4936f18e5461e2bb8475230e1d840c980f10212493e846874f26e248043d85187821e354c69a87df09be01c48b4813f09f2206c6a2903b028210448c346a38d46493c161928c8cc343a4330528da51a))) (q (q (ReplayFast.packedGroup 6 0x43c875837b24a232542d985cb243223445eb8db70dfa4264158831504be43040bd921c8c0733646708ab50b66170408790eb0dfa48641bd8ba921320ac4097904704be143c301541b82de505c0cc810f1545505e42e94038ade43fe81d88cd21fe172a9fdc5a9093213f49c6c5ad0b524e340c953f98ade05bc8de8c94a7e7217464a51bd89ae16cc2e588cd207605048de4e738c221174739523b8b1a172a8dec461221f02dc8de4ccb833246cc2c68141119a443a37cd23b0ab61be24eac82f207622b446689d48df31be4665523b88d213cc91d53ed8f5e1eb4362875c9c2707e470953e98f2245d29e6d29b18b5437e3c790dea2e706148b98022a1a719a486951f9a3f21eb282bc7910fa6217272cc4db1b6e226c45d80f120ae04d48ae8e58a77f07e411e509f8c66427a69ccab11a714a260be933a9a030fb46808cc89feb2a4c1948b8e8f574a2478446838d063fd43d553b986360c9c55751c58ede47129d9cc6719624c8c65153b19fce328a9c6c49b271301049a251b1a3622b1a9bec7f318d5415e273857320ad4dbe07593cc9c27090c11e867d20d5242e4858e131229474664a91d1194d4c564618848a5c70dfc98a51eb89b646525e6c04f179922068f58880a3db1d8486f87850b1647b286fc76121bd4b161bf838718d54a5e01f81e4a5270c941938a62a5130f04788526f82320e0c0cf4e1390ea239c709525783a6073c189524f809e323a5acc38716b1484664493231901342e1bf83871a1547a613b92e2a3a7013c56850c98ec2432443651cf875a3f667ec854b22312a3e10b931e80d701ac54751b9a76e414a8d8c8cd10ea21b455151879e421f1c789518583fe4e528c1c0ad202545ee4788f0aa25b074c0e88362a2430a5488dc03f27e1440662f901318c143ce3ac8cfaa1731df43b08c7a9b1b10442638436915f22bc41981989adb199c3368bbc9ac7358c27384cf1b19358e6b684d51ac53f260cb839719213ec62d581909f030fd424b4f0599f2445c69e4e13a586455a6f9d1cf092d189694486252225362e056819e9ad713a421b4d1b8db62e2268bc16f23a9011648e80fb0089341626391d299f722648ba4ceb9132479a666c56f070e1d8408793b31bee2a164668a851ff132d61fa921e9907153c2d74c13864e0dca5eec4f10bb52e962c085da957b02dc64b4ab984763c6a556cb930db62a5a116d269045a4eda54ccedd1216245481d88e70b0e2a162c685cc94df1b3c24c4a218ade4a5a50fc53722f524263859174916f103c8dc48a586363142186c31b064e2a3a07bc4c92259029e2b7831b1211013e18680f7037a0f6c45280a7009e31ca452c30d01ee06f405383db116e2292486d21f2266041c01e815c914b0b0c65147ef864a2e5a1f6c38f1969029e05388a5061a03dc0de804f116e0fb463b8c7b18da4a6c9628c5a87db22dc18680f7037a029c452804f26fe31ec63b929b18e21d848f4838d18b5029e486831b114a0c9450f83ed18960c3407b81bd0b02176c05393650fbe3154962929b188d0fb618680f7037a243418a8581024605940338161020a03c42ed88a5064a0c6c50f80a7098a4d943ef83ed270a26dc4dc8b9100ee39c21f6c3870ad232143f7877b07d9029e18a84c50b0204c462c8c8913ba2784091816102ca03c403393850fde32c43bc84f9014e327a50fc0f7061a06f48ce937f143e1d841c38a2124da31548f48c4e94432e548f48b9a943f2e7c9368c58921b243418680f726ca287c3ef8a20943f229418680f70b0206f42ee8a1e94430b0c3b08c55023247ec9088c67058e0adc9408bf4943f0b0c658490d85860c3407b88b70246145c2c081bd08ea243464283e5057a2e6c19981611e0a0414203490d837a49b415e8b9a916f0c3407b87df26c9229607b830d0f0f1f549b2455788c237ca1a8c5ab097503de2ab80f7056e0b0c5f98827195103de656855706a21e1c1868a6f114a1d84027878708c60d442ab830d026211d407b890d062a0c6c45b8cbb021a4452486c475061a04c42ab83510f0e013c23188a501ee487c8339183056e0b0c60991351a4503de709890d23f603dc1f68ce2921b384c68283ed1a3522961a8830d08ea048c4868315116e328450f84df121a11d4186835102460c5445b88a50ef6384c2ab878707ca31943b0886d222a249429f90b8943f0d4464148b7820e24ea452c5570f0e0d4454243ed89be1d842da83e50a3622c445b88a5207621d49d68b0f01921eec21b85990a7e066a07bce130ec2287c6828a211ad621b447491150b6a248c05980af022a406c28d92b907da03da542ce1318ca3284641886d0b6a0f947e4490d8f0e0d442ab830d121a29be3a7925b1c261d846328ca1190621b4474911507ca137c879490d8ec21e1c1a88557061a11d48c18d05057a15cc5d887810fda243468d901b24ad1e1e65685570f0e2ab454248a5916222dc43a88a514de1eea542c7870aae05f41a8804f150a1d3c3cb8cea950b155c1c38761061a2bdc70987811216243445d88752036264c3dd8ce3199a162c83a47878aae0e1c1a8804f0f0e0c946418a8509be1d3c3bd8db50f2e1f9c3d8872b0e5e0e947d84a858aae0e1c3b0830d08ea2e6464187ed0ae632841f285b50a3622c443a93ad0f7e02b436c8a71874a447a3c3c557070e0d4418684751906) (ReplayFast.packedGroup 6 0x36dc466903b0ade04d43b086ed222e27246238c5106f605f43cb837907d740441b382aba6de064a09acc59064246dc860841918d501162b7810f026a13b47ee88d11176226c6db8703217a4dd432e80450dae0aac9da82bb17d50aae3b0839306824b840be810f055625cc3cb83eb06d20d9c18a825b04ba0b54169848c85571d841979269072605f43cb8527276a0aac83587b1244a48d236bc39302fa2e7c4f18c890f2e0cbc1b493df06cd01161c9834125c215bc08784ed1fba234445d889b1b6e1c0c85e817d0dae1d843fb89b917221e5c197934706d20d9c12d825d05aa0b4c200875b0412100c08480448fef05f4287810f24d215ec96d88f507ea03c4081874f02721df4033865b08b21554031846d26a91b5e1c9817d173e32243cb92db11ea0da408187590dad1c0e0389149234e04e236bc32f13c646fa1f5c17d0f2e149c36b922f07d61ec2331c0890d16235a200c2d5080214aa246c52724d20822200c10911de100424646498a4e49a432483150411197608783990cba445c3318761021e15bc88b8fdd11a236dc85e88bb073226a44d68b8d18be0cbc4648c610fee317493487030efa196c679806700f604e4810921c8e0726b44d4874f0e064a423fbcfdd11a236dc2b78e591c8d1c0e0fc926920a6040c4428911017a4e9a331cfdd11a236dc44d88bb09da15bc85e8b8d065e07e418486632292317496d871f11e9198e3a788f518ba428c9e4465d8cba043c7ee88d11b6e42f444d88bb119a0e6481d84ed0ade277c6358b9f13c632540b7832f237a066464f80ad03f20acc18487030e120aec5fc86632292322429392690c224e9c16b88848cc73f74468874f249a03c472c9053191119760878fdd11a236dc44d88bb119a40ec276856f18d605bc0cc80ad016e327c8098c8922924f24078924c8c934b6c47a83eb81e24afa09ac3eb02691066078922e87d706ec1dd93b520f10de67ee88d1113622ec467901b119a13b42b7837922921df432e866308310de60dd879707761d3c3d886d520f10aae3cb8369256e506436b4135821e4dd42b785bd09da3f7446688cf11a240ec80d88bb113604d48a482ab0ec246943be865d0cc6318c4d389ab083214348938c5f117203d4079899527a50aae1cc82ab194e043c7ee88d11b6e42f4467901b119a0e6481d84ed05ca0eec2b785b1224e146c5cf89e113ba31ac64a80f501e601240b783eb033207e405980af06121fdc41e884710ee0aec0ec81f106f23c9c8858f54855715bc2768fdd11a222ec44d9149119a40ec08782ab1a4235c40b78199015a02dc8098d90855715bc2768fdd11a2043c6db90bd119e406c2d891270a362e7c0788049270104d60878fdd11a236dc85e889b1176233c45088cd073221d481d84ed037615bc2de8f290ec246946318b8d135226b465e850d0b6201240fc8c5f11720c249e888c924221dec09a938d027104d64d589a70e9e146407a80f327a604d405680b3015e392c155800918ba333c3fd823f047a192422892e51eb132f63a790bd171a26a44d6804903f20c249088cbd25230aec5f3521181e243ec67280eb0272008c033803f04793ca63a79375021e3f744688db7217a226c4668399207613b41728ca70ea648445cf89e113ba31ac024816f033207e405680b3015e0aac92680f10a3203d40798ccf03160bec11f823d108620d497281f103b23ca2926cfdd11a236dc087856f019a04e2908c10f0ade31ac0b78199015a02dc64f9013252249349084419a07611d408785bd0a1a16c4893851b117203d49e983ef016e02cc20c4995919202cc4ca53dd817a4f729c6c0cd01a206642cb859909161c4c8b3538187c64e040dd83bb197a41e220cc88908314e061e780f10f5249669208192997b1b5465e52418b56126a91fc6d5032603c48f9913ca433156c03251e381e2490428e50ffa1fe45528d9c0b725e9455626b91b290e321c44215045865241128a4c071229143fe29f84a8a1774f4c09c502ba2ea1e649fb4dd388d213bc8f14d6187324942670c4690daa1ebc3d9849909de4e32590c6cb129711a42798498920b20bc81d88ad119a241425244718b824d643cb87af0d721b140be933b10ba252c26284e309d2358457784710dfa40ac91f80c3245e4edc9014aef8b824bc4739494b8ade252c2d985cb11a236dc91780f1247e0c54860494b8f2e4fca40cc17d0f2e1674239910701420dac1b483930dd5180e26b87970f5e1ae436286cd02fa4cec42e8db5145a30b41ca923f06ce480c3a2850f0c221bc492c85af040a1dc492885550cb240f43968dd28563180c15885a9164202b440c8aef129a252c37e84c3084243a43628bd788861cca40cc16f0ade043ca0191b721d60dec85d85b3243233849288bd722aa426440c8bc899c333848aa909919a6206618a8818a17735fc66c91550dfa49446b084c317a601c4336840f217642f2590c2b10b5205bc2b78b2115ce2bbc2d985cb119a234481d889b236e06640ce8ab50a7e0dec9c1925115ba29e4039866d08712c862b7810f21fe0662158c85d0562180e26284e309d235fc5738d610c0602b49c04603821e05bc0cc882d1b6e42f45e9868116410ac63d786b90d9a21740b7941b015a505c8db8603283a2bbc37e83990b820ac4823825f098605ec641541d8f5e1ae4366885d0ade)) (q (ReplayFast.packedGroup 6 0x496c3a78123121e322490f83e311a2139c658490fa43e0f8c92d874f020e15f42b7890f1b620e1c3b0856f119a234481d88751176226c8ab87810b320c540cd81630a7e019c6b5490f996a15bc48785d109da3212487ccb5020e233443a886d245e3172273c4e721f1100e4238397006a15bc48785d109d2100c65a8c88921f00d41cb884708061b2c90f83e324b61d3c65a8107119a234481d81411912243c4a58c9e921f226c45d857d024615bc2678411086e019c0b18315143e243a201d25b243e0f8c3a78cb5020e15f4091856f0ec20e1c4f085cd0ba216342c584c50f76249449488bb0bd61e040ce832509d2487c20183dd24b618dc65a81070afa143c4db8b9113ba25cc2e0846925e240848bf49e1870e1d842b788cd11a240ec43a93ad1176226c8ab87bf015a1e042cc86d9062a066c20081630a7e019c6b589dd816e31fa48bd22f1b6a03c43a792ac91f3043c9be43978ade0e5c2e88fe7008a211c47c86cb122e32d44ee48f9898a127424c846909d223e41fa84d71a5d27762768d48922f13a42768d3091f3135c69f4397806a011442388f9072d206624d849d08d21422368c12306664cfa1cbc04510ee206401a884711a222ec0228917075249ac16a817d0f2e0da42e19359238a025c3b7812305360e5c36d83110da235b418a928d0f61245e3cb88190852211c46888bb006a01142b785c713ba1f9c6da87af0e9e1b5448b8333245e052c2948f3a93bb1e5c40c8429108e233c80d88cd028201142b786cb0f621d3c91780f1020e04149a292ad0936401469f845f236526562fc860b0eb925ce03b87d8922f35b485c4819908e00d4022881911f346b436d8c7705822e3a464d1750e1631c240cc819008a21de466887510ed229636590b4892b1b2c27e8494910b144c3ae487798f64f8c62d4819806a211c091817d0f2e20643b783a9238a0da4439d22f029a485a40cc17d0f2e4cec0228035119a21d4423887311a222ec2b785c7245e052c08280ff029e20640be879726761b2c3d8874f18da416427e806308b6196c85c48198fce36d413a881890e7496c90f87590c6e0f741fa8a0b127a33dc9f18d350f2233ea423c0450b8e065c0e1482982fa1e5c6da82752676206655f875c8d8f01e481144bf8f6a1d843f391f8856311a425f40358ade00d415886ed0d8e2a64381874f19620adc3c88bf50ff71b543d8478d9fd22a4a363c78d0ade1b1c3fbc4ed0ba11b1e0cb85c7008a070c3c682b10fee03c4083818918e613b436382bb17d11fde466903b236e48bc62d478d806a011463b4703863615bc1c180a70ec60afc15c86eb0b9a17442c6871d1052161a375c76302322334468903b10be22ec8db819f05f21e141bb804d0c864c4c43946d7893a126429291aa8d8f1b5491f91270b524f2a158c2b1006a19761618c548a3716c428d452788d2320c2614397a67633aa08ac1fb273900d6022856f0b8e065c3658397006a1bb454c874f20ae1ec43cb81c324b6329c4c38c6a806b00d482b8c58806b0e5c0cb85c7008a070c01a86cb022a2bdc62885b12466311a08ac3870ade05a42d592f7093213cc6274035a0ae31641cb8387032e171c02281c30d961e5c3d8874f02fa15bc91780f1020e03fc3aa80350dd622942e8836b06ce245c26b829d0802336a01ac8cd006a02cc9d640358ec21c3c46688cf11a240ec43a93ad203622ec8ab87bf015a02dc057877d0b32162c3c686d90c7e1b940cd88f9022a100466d89ef13e2146c28f803503150e5e02282b10dda415c63d42b1989201162e38197077606ec022870f072e0ac429381bb152d0e4e49484e90617239c2e842b185621bb43b085c703760eec0cb80450e1e0e5c2b7810f222e19743f086c706160e6484c8d61062a2ebc03790bd21de206c6db865b10ea23442e685d10b1613143dc86d90e710c2e02281bb056219743f0856f0b8e0eec0cb870f072e1d84376810f222e1b1c1c9925127b61d3c1858b928d8f32dc35dc17d0f2e499232ec2b1008a1f84365885d0f2e1ecc3a7810f222e1bb4623810f0ec215bc32e830b86520c2c85e465d821e445c6b08b8c8c931a042294603820604244888884880311a492e42b18b8e06ec1dd8197008a1c3c1cb82b10fc24dd42008ae688e3170484b42b18b8e06ec1dd8197008a1c3c1cb93750fc2149c15884710f2e4f6c6bf87af0c061ae440c42b18fc234549fc82b08a4f0114246c7e108031b2c42e93fb0f650fae234938284bb170423484f325e2401436386bb1ce501160dd8045153e01149ba825d278a32c212ec1bb008a0fac0878761222e12346338797072605f41b4825d04b60d9c16982d52676043c1dd856f0b8e3f244e98649190a13a4878806b0ba22e6c18a88cd11a207e49a384012076050445d874f0eb647243be88391936196c3b8870908421962246c10f222e319c2469303194643dc5cd448da40615bc0fc8797072605f41b3933b021e328c4e98fe711a236dc908922e87d701149ba8cb086f311a42778f8080d713a403890ce808b01149ba806a826b02dc8da406b8ade13b42e888cd10ea06ec551806b27c62a449da82bb14f5011608793750ade01141bc84ed1fba233446888bb113636dc381903b021e15bc09a87610dda445c4e48c471346312c1bd817d0f2e1fdc1f54379a6ea01140878fdd11a2) (q (ReplayFast.packedGroup 6 0xd42b783250636325462c8c6b173e16cc271816f06fe173497488cf11a2406c44d82d50bf6115c08382c327650b5664a8c890fda465465342098146032410280350ade32542d985cd119a46c481d88f8814703241028035008a15bc2e38761070e19ec051820905aa1e043a7835f0b66173491988cd10ea455c3c487ad0f621f9c366938e86bf00d410280c904121d842b783870cf6028c16a87810e9e496c8f6865b0dda01140cb8c4d097e0ccc0408243267a393c0688eac85ab1bb41c387610ade0c9416a835f0b66173491988cd188e26b44d48b8d10ea4eb404085fb0f7e02b405b86d9230a3184402841b0d590d7e376841918be041c91982d38b623232051c205070e19ec3b080c9006a15bc05187810e9e082492d83930b661734466887522ae1e242ca4209999a082454b40a3840a0e1c33d8761019200d42b782d305aa0d7c1c985b309c61734919891f119e234462e8c630b32406c44d80a28727317c991839286bf041c1af42d58dda0434091941085a7333416a8209a66e2a42064c035008a171c3cb884705a6081401a856f072e32542d985cd014e00d44238397019224f41048c5888af160c2b783250636325462c8b9f0b66138c04086811fc217ec2e68c9f01e2041c46688cf08c202dc65381412036129445b851c872f211c0648797040a00d42b78761070e1bb433d83970b6617344668875275a1efc05686d9215e115c8f687810cb61d3c3d886cd0d0a4ef41998081048a14a42fd44578ade00d41028847019224f41cb85b30b9a233481d838710ea455c2cc819b021a1d843df86d9275a02b485788cf20361bb43cb8315064a24040408681204603c43428675122e4ab428e874f07c61ec439784568d0b02dc627467b8ade242a20cc325189a17ec5c942d5864e2a5a064c205006a211c0be8af70f2e106406482d50b2b15bc2d985cd11a222ec46788a1119a21d43b08387275a455c3c0874f0f621aac27180cb23c103262b785b30b9a234444d88cf203622844668875064a0c6c27182d50ec20e1c9d691570f7e02b42cc85950db24ba40648675232a29c45c84675870e21d43b087bf0db24eb40568a710fdd032627185b30ade312c62883e50191106664a83978dda313415b93b517d90b56644841923a1081601a8045040a15bc33a8c6e840b211c01a80450b8e1e5c10282d38fce36d43d78631127a1d743a292810d5d08160228847040a00d449e83970413160c0be879726760e941b3836905a60b5412d93ed245e052c082806327221cc4397868508b108163cb8847006a01142b7893d18de16cc2e688cd119e234481d88751142406c44d8c7b0ec208148ab8599033614fc271820914421d3c3d886ab0d9a45048f0420998da47ac6394205808a00d4423893d18de31ec3b083970ade16cc2e688d1117605f43cb933b032e0dec1b3836905a60b549f6867b0f021e143a7865b0f621b3435c86c50e422fa412d869f207a08149178db9029a4d641044205801600443088771040a19641598421018d1a7e19992350a5248ba33dc045006a211c49e8c6f0ade16cc2e688d1113619ec6368c7311f62e3a33dc315008a211c1cb922f029604149da8e128ceb16cc43b85cc8a3f37dc087856f0ec227245424487890e067225fc4bf057a2f4a25fc4bf0b6248cc15e8bae897f0af45e54487a5d212fa064c4370192121a25fcfe711a2226c274856f019a10da1c9c56f1a1a35641c9886c8407193c3b940a78ade0c6c1c18203014d0ae633d82b888db160c9218162872f31243768c7a86bf496c821893a857319d43084203857a0adc37540a3a5d2465201ac035057201142e3819703861e440518341072e041407f814d0312053c9a581230ede4e5c2e183b306be0c4417082030a2638e21cbc56f072e028c2368035032e171c02281c305721b6c3c891750e16139c2e884c51fce048c3b783b324ae1f2c2e181930b4e16ac0bd8179092e12fc6b1858307f21a7a273c37f02de233481d819d057a2402236c2b9235a00d2051c2b90f2200d40cb85c7008a070c091876f076645d492b84e7020a03fc0a68189029e0c449a5820305360a9c011846d0145139e15c8035032e171c02281c30db646b41cb922f080512fe92d92df0f521262201cc67057e2e32185c51124a50ae61cb8035008a171c201830b097e1f9c414856f18d605bc1bf92f72766327c15c8ce117f112fe1cb8403061615bc6538fe7119a40ec25f816f06fe067497b80ad228e327a25fc403061631ac36587970f621d3c2b78ca7080316c47f388cf2036106428f430b88060e5c01a8475008a171c20087e710520e1c2b785c727660c2c2d88fe7246623344688875275a22ec05b9157015a44043c48c5d0cce12fa185c56f18c64f8c276830b125110061cb840309ce1002487c14b048510063b0856f080223347f385d118c613a426b88e91902460c64b4401870e1d842b78875275a455c43687bf015a166436c92f708023182273c397108e100c36583870ec215bc3cb87b10e9e265448785cd1fce17442c587bb124a22ec3be865b09ce13a4640490f8d961e5c3d8874f070e1d842b788cd119e21d49d6901b0f7e02b436c8401245e03c49568abc920302dc5ca44e782fa1e5c99d84fd20b248bc0a589011009100e01a884702460e5c2b78cb50806243c6448db1196a) (ReplayFast.packedGroup 6 0xd41c4837f198e1dbc8ba86d911f6234c482448788da06ec04b80350cea121c26b851a890f00d423681bb012e19d4243816f1a8636643c7888d0cae16c44668d8f108e252a28dc0350376121c28d85268ceb34b467f8d190cd70e1c320c4d70b130814293c8cd0b11121e1c684868a3740ec68b8205090f0dfc6aa446d880200d455044018b8e065c09881c326ea01b21d4d07f26610e5e89f833a86f32d645a443758aca146a196c56726310c962c1864085f70c8445342d58642216213ac4d324ed08269688e70831746bc3e740b38fb61be2057c56d09d202dc464406d8b8e025c01a837900da23347f38d1f1b46366c1c686750b122c846c7406d86f2065c2e381c30776025c01a903b08da01b405782d5230609d2057c035012e065c2e381c307760de4236806d028240ec5628d1f0ed21c2408785710b62233c234901309de406c05691e3241d01b681d85c725560ea433a88d11b6e08242468275236e2c0c5218a451b56368c05780b3021e01c4035806d027203cc0c5886705820cb2104c5c7255619d44688db7158a34b45008a031a3e34a41048397021e01ac201806d01e60c9405780b303160bec433886f065a0dd4106866b01121a2c72d4379812e00d42368527119a211c20083790ed20b54419892b0ee62c0c5768aff071a02dc26b86dd090d1dce2b88fdd0ba2135c6cb4769958a3f7469444019aea3f7456d42d585aa1002384cd2d1a52346427681348a4f00d42388cb3091b05bc43a903b0f1e4d8a238c035012e31a2236c1970b8e12340e144019b32469457643a99af22b6c8d28d0884eb05bc0ce8199071a09d21cbcac50412043c2b8813885ab02dc0b791d5033209d60878b02841334240388ac4812f0e5c04b82d50412025c2e1935902fa1e5c99d8397006a0ea423885150a26100438286ff1fe609d43d887c7108110060be8797006a0e5c04b8209075211c42a88772875324f482b82c319e2367c6cb83830751082604b90570f2e0e5c0dd80351aa20824276876f238a241436c88cd028223ec3858d428413415c3cb817d198e354408c84ed120a233481d8141075a08246a184710e16470a104c79702fa0d9c8aa86d90fa21da49174097872e06ec04b84010f2e05f42e3846d0b8211c49ac850f0412205204bc401012e0e5c0dd803502fa1e5c99d85c71276245c2e0847126b2144c10487e70f5e1c247f9420988d21e5c99d820888030e5c0dd80350a4e05f43cb933b0b8e355450b840108d211c4287881504131b2c279820904ba1ec431b8aee8a4f0e5c0dd80350a4d0e4e08c83928a4f1e5c0be8d55198e10048b78471119a143c7f38d4a8753135c43b930a812f0ea43cb8397037605f401a85c70a4e11b423880970a1e20563f3882888db0e5c01a846d1fce211c48583871029252e65a8d689217368c65a8d7888db00d464e88cd08da21da293c79702fa24ec48b85c108e2242c2934917922e23347f38847102b16246b48cb51b1d162605b84d7102a17442c685890a6606748c09412922f21dc48b493b87060e1c67a49179b3245bc66f43a9872e06ec01a83a89217139c99a836687531e5c0be85c71aaa100423880971ba6143c3f38d331a9615b41d444019a8602dc26b8905119a100481d8141236a3542482cfe725d624066a58cb51a6510063cb86cb0f621d3c49e8d4b0aca1002457c0b7115e129a47dc0b726a623e605b84d7102a173c1bd88cd0fa240ec0a086d921fd1ae68b786b89193104448248b78d9e126a32bc3870cad21de26b820490e706740cf85990a75211e27492ea902b135c2e7820511991fbe36784fd09311fb636792ce8eff1c242614773875a479a381d03b10ea1ef43df859926c11bbe14890a905191bae1408e9c8d7323342e746af8042004408546ad81d6505234fc1fd04851a1667385290f6119d67f385d109da367a32ec4ed1b2d17ee0688e848b2b01c45e344e78a2a144c16f44bf807630d2243c7bd0f7e16642a0853d130911b61c38cb28833206c6db903b11a2106222bc81b027d0c76037831c88332aac2c690ea880715c4087838f0ece05b46fb858d1ff10ea67f3901d122d0e5e0cb85c7038600d40be879725064b5c65782bb17ed0e4e3b38ff886bf477c494406d80da03d409c431d863a04fa192c10f11a236dc466903b217508263d086ef012d08160a0903b016e029e0cf819d0a7e44aa051c10f033d025e2e0846909e6320c8984035908e025c0518791006a081405391ad0ade1b6c8ba870b041216cc2e684e7080508260988c91057e2ab2053c56f064a08242d985cd014e1972192c56f064a16cc2e680a7134a268c46a4325937626f446a4205908e028c01a820505ab1e448e2817d07520da4091876f10e5082662687031921025e0518791006a01142b780970412316c637816f237a2322104c045006a028c04b856f04110aae040846c8413316c6378c490b66492204bc5c7040a025c69c82bb1ed508160be879127520eb485f82ab24d5032640a8a92814700d42b782050192028c10482d5064a32542d985cd119a40ec635816f06fe067405680b70586327c9fe8cb0864b3254192856f0b661734466903b18d632242718ca702de0dfc1f28486864b15bc64a85b30b9a234445d88cd2076496c3a78a990efe287c62c87f30fda32243368bb685ab082405180c9040a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35c408280ff0592272c4e391ca910f104426984a885932c841648d7101fe04140d8811f0352278c4ef91ca9063229c91e42c9910e135c6b8810701fe04140d8811f035220c46b880ff020a06c408f81a9221a48f4466887506f6466c1d5894b059243644d642c98b6215943da82c923961e3c4d448879ae203fc0828d750362047c0d489c1137e472a418c9c51386472a164d19b2396252c95289de818316c457340bb81761e1c0d889e313be047c0d48177110d02ee0d88ba50592030405d895b09e220c464b495b836205dc42540bb81820b242c0811f03624f044e289c30175030616480c103622e9408f81a9015a44341bd919d11164dfc9c38ca3191a257464b42c98362256c44582c9137635fa164c1b1023e16043c3895b26fe0b248ce914d018206a4056910d06f6275c4e7895d137d35fe0d8811f229a16043c382c913af06c408f81a9233602e405f880527150b262e2919b0591256e6ba80c10ad206c42c0910d06f645342ee883118fe326c638866723360eac6278c610636437a418c581036217748a680c1174a131408f81a9015a44344188927115a256c36e84a908220b0c636495b8b0206c42ee811f035205dc4e789d3110f02e405f8805110d20c63b0837b22ae1efc3c786dd0756319a060c1b1174a13142c0811f035202b4886837b0bba32bc060888b26fe324c64e84610dba256c2538767115a315c49388310f7a1e3c63440c18b0206c42ee8caf13ae276c5d284c5023e06a4056910d06f6321c05d84f1193a1b7420884a9115a249c3de87bf0f1e1d9c634883118ad02ee0d88ba50b02177408f81a90a0a030405d88051ae135d60d8811f018a06a26b8c1b125a535b62db91bb253e224a6b5c1830b5d062e951818a83731f8c2ef413983723f7a09bc4d3229d04ce8ae80f1026e04e43bd8132856302b438582b09ac700d489445e3898a178a6acd10902c9354636a91c69a933ec424d4d3983a6073c1844a318c8a1a645184d35836206a2698c1f5261219c2697c387021e3372690c7610921345601a804e9a1b0edc06287d10b5216b4261855d035d33ee040901e818304840604cf7a1ca17323f5d0470d421fac12f4cf38a0e23d4284436d83a607441b64cf1965a0f945994ceb8a260b8266fc0592655336e63c8c6f199f013c5954bbda77a2fa415a82bb177932f682880aa996f02640bb80c68963073c0e882ae834f069c2584c838cd20ca47b44c819f5a1dec7d3415b82b605242b04c7d828221d47fd8c518a7a1ee2625c39f07a52f2e3f29278975f0e7c0d983cc86a71e3c0b7838d06a51b460628472897f060c5d744ad83f248d425f8242884f048c368926d00ee0b842ff85130e9615842d784ad084d2ebe1d59010856313c41584b598f1e204a5a4c1b521b92c861db910c914f229c4664ae78ade45144364ad5874e44324f0c3b113c12afe0908079203d2af608983210275204e18c881290471d8419388228a4f149c24688cc955b050c073810a9557456c3e84a99864e420a2f5c4c91cea17ac46648f1a2f623c41df8f008ff30e5412f47418e8203843fc4a8594e23c2c1a1834f1de129c61a183491de529be76580cb1d2d09ce009800d010509be1378f33051209cc74d468b8e264cb2227c44f0d15076630d81d8948b08440ec4a4390922144518c1f5000a0932517c5ad035d287e18c929c941718b43444a038aea40ba500c071244d27c63f2928693df0e7c93949e1825603144eec177035d275623a851707ca2b5471449c98fbe4a1a0e0c1c12609256e265895a936f107422c49a38e2a1c647e9495d89962572248c56f0921261684390a70c5e1162124c24920e2205a4b9c76124f5252e4d289a3239524f638b87151f890b763a282dc927711a42798a6e80c31e443e980609113138c2748c7c9083186410d83ef1112210a0abc15701051bae42086ea922f14dc29f8438826715d429f81330871242e10a931c920b371c6e485ae920317149a748fb919221e443648c98ade1742453c14110ea12aa446c577064e1e02439c1bb06624212437c03b2155219e110930090b33ce410c8f24908309ec13b82791d6d1bae420827f0dd5210674f827d1e81077e0ef91fc90531e443ea87ac861b0eec1868fe2902b1d9c17c48118f2e1eba3e0c6f10e6503e640880f88f772f843d747738b66138c2e745eb8b7216cc8ee4599a7fe2b9a29cd0a50675128629c84a1112912ae25484a70a7a45da0d0c4ab0f76249449488930bd6164c0d044ab8b32164481c81a085a3233443a886d11a21d84089838505a106760cf819d0a7e15042cb8599095640fc3e04487919a121a3b4c1bf21b91c260da8fe48ceb0a2c61b451b86fe05bc2b793af21d640ec06b9072816705bc1bf819c812f0e1c28d406d806a025c03681bb108e3f9c4804097816606ec466903b08da025c01a8cff236e331c33a86f98e164fa233ac097006a33fc2468d548167233481d846d0802025c01a85c7032e070c0368675236e0e840598ab315fe1dbc3859237079640ac1608a768ceb100404b8035158919761bf85888a4f05bc3c790d70ba1146e43a903b10e5121e0cf819d0a6e48ea238c82f13aa22b429984a888db00d4243846d098a135c274865d146228bc6b486cb0932229423583f720c21bca236c46d006a3272236c4870f2211c423685890376) (ReplayFast.packedGroup 6 0x2d639b82b70d9a21e2058c56d0e0223340a09377016a02c4267841108c2504c68286d911b2220c46885b3068216e43c887d31c123eec3e687c91ada0f9c1bd82e31ee2072c89280e507861fd418d8327023522de9a689bc90f3267c47d89a0815f28ec4b78a2309ae0dfc057486f81061152432c3dd07c222da324c3dd07be15fc2808648904b05bc08793ba90473c2c5388efc902305bc9f2469b9e223be41a48efe84df4d74137452f82de0b948fd881086bf0d7c86c40a78b66118426b85b902de02dc05391bd0a5e22522c4c0110042007c00c8c550d3613642c4481d93da207451648219382007c00c84d7016e02bc23680c7247a3b1c50e84fd1465207608991f521b1204651e8a37247227da379c16f247112260388488861716fc0be830a8dcf1e5c37346e982fa0ee2373c5c503060c2a35ec23910dd1a0e2b690c48bdf1b9c2f386e88b2f0dfc695458d821e371a16ec6c90d79059e3b787e6824f1d1416e904d024e00840b345438d2a4bea245c0cb1c1d122620883e508c2363486584a4873f1e3c8ab887903590ac636e8c7c84eb04e45f9419d89aa1b74418416b8f1e208a09cc16b033a09d409c81b5017638e43f18be90faa1f7c2a1929b056104e60b5819d09122fa409c854d073e1c22244c1b509110ac64cd82b10916044c50182cb11b6206c88e8c1489170c6418d8a8a891340940db898c85631d9c3b18c448493190c124427582d62f920cec19d037e2c4c0ce816b037a39645f285c704ea2a2471487df104a21942a58a7f0de647ec5fc427597d20e0c2e3831904ea013c0d082b1216e1f7c48985d50de6152c4128c251b92306a158c5c71852310c3ea9009184201c46e49001056230c20d0c763070604640d04275937609d45fa90b717d509d608c8319131e280c40d881d207622848db926f0b0e032c067858d0b2e09d4355848b18561b2c62042758f5e20443c88c18834347ec244419d82d609d42c085db098a17748a68be92686171c0d08b1518aa3024603819d009e2ffc2788bfc834316042ee914d17d20684258c2c3164506862c085db0bba45345f493431c72245c0d08c4523f64a6c60b41a1823216f42e385730ec60b0c6148c4309e230c420880b7034109d60b584b1149629f46cb82750fc61f7c5f4854385862a2213ac5c71516013c54087631c7215cc2ef84f125362a0c53f8275236d12c671c84290aea01c43418b25162a044c8a891630ec617bc25887df139237346e5854316391a0e71c842913224094500895b0d06301c62088211e1204bc72c4821862a0c649068be88d07264471c84291402177c038882111b61a0c9ba8f2317d2199c8e793af182920868128e3910424f9c5f449919c721f8c3ef87d517d2236c410c98f18aa2084603498f821e45bc18c8d3491b731146048a8d11b6310a4c6c397061a3c2248bc383070e30220b5c16b22da2fe2489c5c7009e30b45f4936520122a34611807110424ebc62188651831109e0629146859701c433384eb1fae244c48a8b0f0596245a0b5c16b14f626445f4816b084e263c4ad810f2536263488b899b858631024c8c98f1c7210a40b587e31ac228024adce3908521f7c4e480711c5e29bc02a8cb712b5263e21381bf17d2263c5fb87df021e171c027889d222e1d3c6da89071819263e0df860917d126361618c148c130b0c5fa4427884e06d45894427a3362c4a0b5c1bd23362c4c0b5914d277a2fa2180c3010ac105ae0de81230b0216fc199816102ca041407f807702d61e5c9ac83a5251245ca0b5c581037a048c199816500ee058408285dd1c7226a42df85c7084e1dc472d816b09e22634810899f009e263a0b5ccb7130240844ce84290f6a18240b5899b13221c3476c4e5b837a06424c6c99d009e2632614cc41009e30a2213c1230666058407f816500a6109a4ddc7df188121364dd884c9c8f16043f287689a6b206c5014c038232300c40a419d870e0672255c11f1a69067636e84ab016e067271ccbeb1c8e38e472cc2c317d1392e1938bf69c8f46745fa42ed8ea61d441764e3997d615fc7ef4e299502013c5454e1384ea224c2c992069bef10446974dc9816e134c208810f233e280a341c7910bda437493a854b20621c9c3414dc78aea01c48cb44b196462c943338b18803b005c00e80c70961077e84e81de890f0dac3a293ec815f02dc0578877090d36f66de8f4b041e3cda6dec21d042a3caa6dcc73b24421ce26d8c2211e9936ae01c810a9b3f044c5014d998ae20c76089831c824b06cc1cf81249b2f29f408c8a4a8d1317fc3444d9187ca39aa490c4e31241309e09781bf204927663c889d8983f307c2678c26983f307c2648c1a8a8710442a14d8f917e1b926bfc57d11dd35c613086a49a634b8c58240e181c236f25d2c6431a61277e01e920084db09b477182831de109b6138826d1dc9275e4eb827d04ce3bc24ebce8f04ca3a2a4e2c4290109270e4e289c2938f1d2c17049c58502099c77b49c39d2a09a47454821821e15dc193866709d601c44108a02937f1b344084917922e280a17dc11305f526ee1c38702880f44cc20349a9837a2e92255c833125620bc45680b70dba12aa3f9c92310561e3c29d87f2814f22a441580a692bb15ec044495ba2c206324a5c7e12579229e03884d301b10b2689c8560817706c408f81a90176)) (q (ReplayFast.packedGroup 6 0x36b2025c2110a1e00040258a4503b236b43138de5089a3782003cddf05d6084440b8ddf05d608442f4873d1bb20b3c00381f08e7b154418a855303de0c44273470d8a8a3e6a380d3150dc91b9e1328eb68d530c8c5ce469b89d213b46ae46838a1e16ba32ec56720e9192668a8d368c0f13942768d5a896f17042a784b70b5d0d7659a8d1519550d6e1ae835a8c03060c90a402b80562102293c37f0a4d17ae2b791ec80d715d403545df8aee2af22c4c5b31241045603b81148a5f09e443341d78c4e075a050c0a10d511406876802689ff15cc8a444d59dba1e32029c5a100a504d626c8134894315c470d43f3a5263fd21f6c38707d9075e01b83f28067186c0198a9b03ad125611b93f089031864241873d0e32120435b44718c42076a113c471044e08941118e42844f11c471f82271e9911c610a82170432395222ac455041e085442c445588aa08746d844559e4a089479641e5a12207942fa800d04bd0fe678e84831e2d0f5e2a985ae8617126428483f90935062e162907b102d01161db870b018a062c68687c31555009e0138797061601121a6c79711450116022802707ae4dac1a6802707ae4dac1e8c03525350d3600885f926b2013c51488650d9626648358dd0808b011494d80268697152c8184045804e0d341e880270f2e01141858a38808b181c300870d07a2011401389c106961b7451e85bf26b10d2e1a5933926b10f461eb803526d501161eb936b008a11543038601004e4954386847107a206fc51e4471837e28e21e8c02707a2270222ac6070c02009c92a870d07ae065c9b589c1003e00643f19359008a28f451c80c71b8510b62bf876887af2564373802687a31b741a5434d8b864d621a5ce0b26b1009e01389ac863f043c05b84d708e2332a013c02726d50bd62c183dd07be114c22a8081063d0bc63c7917881630e2c48f402786960bc417a80b1004e1f84027834d0022006427f81bf1796021450d924712850d364e5834b85e20bd4058802713821f8401a856f02de372c1a5810f222e0d344a58865104e1e242f58a2c869b0d04303860b0042007c12f82e10d350d2e3f08dcb1e220d04303801f0696097c49982651df10d2e4a588650f1217ac4a142f193a6270417884d501620d2c46488cd091a009c3eb89e285e30bc44e5434b85e20bd4058802713820d2c1e8834d128a043c88b8a3d2316422c3a782cd13e50d3601a834d1e46083418f43d1928e043c88b8a412316422c3a78c55236e47bc9bc434b85e20bd4058802713820d2c334834d128a043c88b8811147a20b48c5908b11761d3c7f489f2869b05bc01a84d51192233481d848d236e0d341bd90eb1272422c4a6434da4e20f444bc832f13ed0d2e4a3810f222e4dd452042f1804e0bc44ca81bf0fc64ad217ac2f50162065c01389c1003e0064063834d069602dc19881bb07ba487c76189951d921ddc47489e2869745341a683dd243e0d2c1c4852e8697065c1a5858913e50d361ee921f132a462a17ac0271c8e272c00c80b1032e007c063870f07ba487c0b78027138215bc8de82f5069702dc0dd83410c1600841708ec106863b1217ac9c109ae065c43b88cd247a208451341cb8fc205c60d98c4a816325646198027804e072a057c2c31481009e9b580af136a270417a80271fda135c47d8500804f27044da936b05ea009c26b88fb0cba1922013c9c1136a02bc9b580b105ea0d3409583270ade1c3c21485b907ba0f5c1f08061092a24041a58789125a325426b84610b661c0446688cf11a2050445d8db70762277405684a7094a14fc29e8415082e12849a4824b217a1e14446817102e6009c30b842c869b26d49b582f50a360bd44da936b138202c426b88fb235a25c21a5c8fb099226f217ac0af05ea02bc1a589b4816302bc4da80b105ea0d2e9768fed057a25da17ac4ff139502c69b580af136a27042ef89a50e1e10a4058820d09ae0df418d87630ade16e41eb85d111f6233446888d92076217c45d8db7110646dc76e87850786185c324811322a2287c81982f905ea009c321834d06961d04176850d0b62119443d4649925e4d444a6458f8af623ba058c3dd00220f7c00c80830b1e15ec22a8459098a1cb447d80b113c5177e9b580af136a0f7490f8fed0b1f163c15e89748b1f16c45738501857a4ef4413897889ff0f7400883df003215fc324850110dd125e1ee83e1259512261be86f287cf25a40278a28815f02bc0e5c9d3058626d20d4c2c312d5039648081b5256502be4da80af1372039441382b70271046e2638411104903963ef83dd07c2039427f849681cb270407293650822171c4a18949129a134c230886d009e249c49788ad036a2d24252854d015a06a2072c9c101ca046c19383e7098e072a1f3cdc912c9072e208882512b1046e2088a2b12de131c41240e58aea27040da919b1692177c812854d098a06a405680e51456122451a40e58aea10442dc80e5094a163c230881c81cb0c9c45588ad1b6e249c4368d9f13ed02be05789b881631e443e987ae815f272c45b89c108ea26d4281856d0e0223340a0937710ea02c405680af26a2291c86c910513e902d609589dc816315b438088cd10ea21b40a08d050db2234444d846108ea133c20883dd07ae182c0109413016225c448080b50f4a1cd432d8683086a01c4512921f1299) (ReplayFast.packedGroup 6 0x2b1c1bf8a6088df156c3b5846e929b032c70e494786362c9a4a1c3b7069d0db689c836c9273032c76b492188c2248246dc5f90c16236a499c7d313b124be1ef83e110250d3e1a79228925b0fd424e4927a1d2228a490c4c7229d247e1dc83791f3d0db60c183ab06da4732469c4c9258e234c2e74917897a009a489c5ad261d23f636692ce91c30e141c08cba91b7099c1f08c11004d230e1438e8e916f1b7c37088e0915747ec69148998f1238da441cb4d07ca2d3a1adc31906b522060c183ab201d21e61f28b6c90ef33b41be8d24877f3e7c1df8f7e90df1e443e847cfa0621b0483047cd8f9e1f342af8a2e90d31c2c01388988e771b2433e873a869b0d3409c416582420592433c9b12302345a432c7191e35216625d88518b5216ac1b344f389e648c4798860c90830e24a03483b8a8223a2412c7e32409208e4c187f69043123446687f70a6e14d488a481d87963c2a10ac21508a9204e2618026902313f482f47f5a17a150482246c38d86094c14847c98ec60c849e8435b870a15c41e1835b1025162e2b8885b0632044c49289291b6e239c09f80d70ba1028e7ff80a286b7162c440430783763c42182c0a106b5077e182830703bd1f1e05085ae89cf171416f82db09ce1d2c6b547c383a2098c146897c844f1154113803b21511e6e2b88cf68f330fcc7f146a987e62a843548c7889231d8c24846898bee1a223c6c79706d509961328f6304fa3a9a111c2670559085610a878d041608741078f4e842b3cf411182151c7a082c797478d843e087472b477b87be0f8425d80268eef1ddc13e827f1d611dde75582811ef91dd61878b4516a60e2c5c047578cee1ce204fc09f032119762da865c8e831cdc325873a8de31e4c3ac87ac89b7307c6178c2509b63072373cc630e823292133c6fd004e1bc2132c26704ca3ae2306c5a925e243a2134c2690c1a099c373460d84d23d8413e8ea484d309fc14082691d450b5e306876b00460b5c3a647419666329c47e8ca08bf7035c06685fa8e7b05f41b4434b86964372392c07116111c463cc87430fa1042e812936502151b1e2d692cc8d6b0d8c35a83688d6f1e5c3fd46b389da138c5e7432f90462a1419783451ddd1ac69e38a748d270484363468f8ec215bc510858b2541193626288c88c270e149524431919a1dca191cf7b077a3e1218bc43114ca0c8c18b8ab28c0312e40d745f18ebe14f489b45e982560ec48e645e5a6e23fbc61c45e18aea226c6db9191086d0ebe1d7860088f71c44996444d8c3e00c41f744339c5603447494431886229a45328a76886310c45d18321177d10c618c8a65174d0fe61fc8e9286e3366c34785650ad62bea1a7c7990f362264925432f950a3bea195cf9f06563db20e7c1cf03a20ab2195c34f1ec5056e20e815a85d30cbc9f742e79dc20c4a167c51519d50aae7e18026854713c487a42318892452a108c297048507de389869109061aca0f8c1d10a26144435090c283cf086498641d9842a0ba40eac645102d055e34c931b0e2a18fc42888c30dc504be1129326805300ec11a8156800f001c6e78dbb005204bc0e2c5a70a1e145401d810b02960642097c0d11b5903be11b90aa811b446c0c9404d807a427a025c61b0426190c339400783aa0a34003403782a236aa015c431005500a62d38192800f377413b850f000e376c0148de504422e240978be9077a377c6f685a5006e37a43e3804b0f6204e439087e68097377413b8ded0a1e001c6ed80291bca08845c4812f17d20ef46ef80371bd21f1c30d85e5107e23043fe874f1bd2143c6ed8b89025e37b43d481391bce1f9c38c86b10d6e1ca42f386931bc619cc338843309b64a8461f403780523794110861b1bba09dc28780071bb62e240978be9077a179441f88c10ffa20d40e287150c7e47a433885730c7e37b42d2850f17e225fc5fa80371bd61d443ba81390be21ec43e986cb17e61a5c5fc8bed09b638c201bc7a903ce379a014cddd04ee37b40038ddb0a26143c01b8dd7041e2e2411d812f1b5a2fa401483bd1bbe012c6f48a8f108620dc0ed80ef0c261d746f5404b8e4a1f1c09c87e6806f377413b80071bb6169c2d282311712087c6d6820b05fe0bf46ef83691bb20d0c5f34007800e375c6ee8277043a00dc025883b106e21a442a8dc5011a01346e0408d819636ea026c2a30c9a37741e081cf0b4e169428985151bbe0da4026808d02620cac17282e705c63762046cddd0782144c288850f1fe224c2026cddd07820b146f387130099012e10e804a806f00dc6e281f71b5a08746ee82771bca186c2f2883f11821ff404681d90892378c06a8dba811b001c6eb81f71b5a016410e8ddd04ee379430d85e5107a202c1e081cf062a0754288850f0a2a37846dd828d266624c46f6807d02960aac01181f1011a02aa0fbc21d1bba09dc18a81d500ce09141468b8883e311d423d84831bc6379c2eb872f0a15076601e850f23ae452c2058deb08ea18cc3bd8de70e324bf4338404d854e37a2003c1d9000e0ba46ec851305ca14541718ddd068220ec3ab83c104ee0dc2003c1d9106a42240038211102e07c4322804d1bd20aa46e041d98422012a003c211000e210c41b804b9b764c1c1418ddc806f00bc6dd40079bbe0bac108850f000e03f441a804b222607dc6f285e1148a00dc0148de1089a))) (q (q (ReplayFast.packedGroup 6 0x5c456a909b07364bcc05f818b02fe4bcc1d382e50e1e08340fc8f57039e08bc21486811f4e190c40b88491182012c3398f450c321a947d0422f8a063e9415b84da839f44b446d8881049e4f843cf86f704ce0b74117417f92ea0cfc7bf417182d60d7400e817102fe31d20d2c4290a0505fe1d58f9f1cc6314c1c28cac82d70d7400e817f25e605aa0bfc01d06ba046c0b5817d07560314127817f0d69046e6fe8e0122f9007600e8353003a046c0e781a507623e7c886817113c204ac0bb81af017e062c656838118c9062e172870f1a6e35042668fa50a060abc10681f90d023d5c7d3864303150abe5658bbb00de397c22880831f4e00ec1c941a5839e007418b82af1f3e06941b9ced501963ae218bcf11036631d20d2c1a51e21073e08d913b039d08be0f1828e839f00740bb811b11661bec59083b7219a01142a5855f0ab63e7c3e68027074602e463a831710ee4ee40e78f7f128623fc39987390d9218cc2818a8708b208bc156411b803a046c1a9c1b51e210c1e2688d6509ba35ea08dc16b02360072157c8e106e6349a08dc11b047631d406284ab13c20abc183835286e70df467743539a4a33b45ac8da8860f4ee451442af95822bec57e93b9210508ee0bb804482d7141c7d2816b1b0213346c9416b8a0e3e942728990823706cc788401d82d60c1c1578373003a08ec08d904106a6165c1e386491926197c6968df71a31197e45a882f115a26c464e46499af2357c6848d69264a14f46974597821e013c193928f19290d4e820936506a60f1c231859715da2b944338b028b2f013c64a91a915bd118e8e98ada878f13e41e1cfa5066f035475c411ba0824d94515810f0b2e34ec67f8d330236137c27c8fa4847741049b2823b066d0e461c88a5500e6292211dd36505ca410452683c300e2397c04481f91eae0adc59c820d064e3dfc11d82351f4e3d1432f8665102e210c41b93011d710f0e5b78b6d15322d3219bc2e50e1e2da45298b5d16962d6c3c7833709be08340fc8fa516ce3d5c27c876116be118420891a30c8a062e50e818a872301bc3924373803a0d5648f83730c91007615785d5004e1bec00e88d486a72b140278aba823734ec699811b1a850cde04489c91cbd0c5e18b8336855f27cc1c883c702462cd42318a01105605bc43187f30f1e0d4c24682bd10d60b1c43e83550786091c18a888303f24cfc3af88e9015a033c06682af1f4a397c37e80810a05220e5e68bda90c7360c0278da887232cd4500816f227620ac1bf8841072232aa420ccd5009e33b21e3c91f06e62d8a1c9c2211e890c1e4fb8307166a28040b78f11037628946d4838d0f1e0e4c50d439d80e62b5a183c9f702d60c1c43188a914020e741e3884119d90f1e02783c690c70c1c52d8b7f073a2d1419090a51efd0dce1dc8d011f3d05ae5118a2706e605ac4418863058632ba431c04f192a1d844cd810f064e218a4cdc2c315c5220e515810f18f2165e0278f0482d72cac1618597170a29745aa816b170521e65ba887916f520064418b508c932da41dc8b3f26423e7a1b9ca23144e19244008a2d145e3c441618a371a520dcc18c899a946f304c68a8d10945f288c5138a2d0c92200478888290e9e45b45178fe3145128be68a8cf9059a330a516c649100228ac1618ae3009e2bfa515cac9009e2b32400c8290e9e28ac516916d145e2d5462a8b83064e0df43b18800945f0b0c516cb6722da2cfc1908a289457294c1618a5c8c9319245158f11144a32aa515ca5b16c62d4c5c08a9916fd192651588a91e2228046558c130c9122a64548ae094571e448b58b6314b62dfc1938a2986763dfa513c9f726ea288c7888b35144a36a469291fb071a286a512cd151b06343c9f58ae094474d941838f11144a288c68a8d3705863602512cb6305862df2511cd4d0586369250ec0a91d71286e7cf839919d92806687804f1a490f1e1e38cd49323141c6bd84d91f490f1e1c48321078d20ae69b804f1a991dae230882a80eb01d4500899107022c44037876a932326445a64a019392294a03aca0125c6342c1c380750ed528064e48acf071a2ada2cbca1b1402165c6a94a1b96ca2e141c08b5494030e1c1c68cfc93ef06fc78849f383863c424f6c29d1f3d2766834931a86bb3c441ae8c8e93ab2b8452d88a9809e2bea36ec6151749128e23086dd099616ec44a88a912463144251482b8b7a225441588a9221d09e613c8ee491873c3c4618ee4903b085c79743c793aa20741e3940093ab3c047bf83c91eed0e3e1c7839293a7117c8f949c980e201bc5dc481d903a3e7a4cec45d133927063ad90f28c03171430049bb8ec60c6c3c249b787723e2a3c5c6cd200d036e3c580da934b480414a490f829a243a4d0c6c11fe248ac4db41fd83fa088a4cfc7df0faa32c2280c57907ba009c28088ef0f52497a4ced27f06d1266e8b68c5490030f0c400888c933301c40398a78932301c40398a66931b0e3c60149798d9e4fea4bbc6450dc9014e0a8805292eb0eec35447c3839a1f0a4b2c7e107a511ee30a847a862f0eec18b48db87be236a1a5c7d506951136241844c8a5f186c29741338ae604ca301cd390c05256e21489d489ff13ac27f41a78b82069a177c13105dd014e0a9805289030a0424047f3871a1fca2c6c4d30b19122e70b80cd091511be3b8846e8ed7) (ReplayFast.packedGroup 6 0x3b416d4225a1d21d347f8420b9aae0c1a0f9c1f30415088601d90a6843b05dc374421987be0f8448b420b9d02033c75a41f78026488a0f9c0d501963b4a0edc1db032907b61368e8e83cf1b4c3e741db832605dc0e141d988a202220ebc55f243107566558321153907263c892cc838f10a428541c180ae24620bac03b27e1021e30583e110d2021a0b8c4eb0c0d05ae5e1807114d9049e0e9812682b30a7c1a740f9839a03e20abc5c50591051e89c81ae823729dc18f8bd481c70d843a582e2812b031c04a90a081bb0adc50940a5a6ca10b4044409580ba031a048c4f7004e0ae2043c3df1025012e214840880630a5c1e7402f8c8a1c0498f401d83a2117454340058786086c002802f0076014401780050c6a086c01d81cd003a3ae42498fa1006211d40488fab0e46012c7d38619012a3d8c04980ab014a20244038429108a418c12688c70bce0d040438f570432079c40b8ed505ca12d48c480270a1206dc0e0835505520d3a04ac0911f56051c75c4091805e001431a821b0076007475c84931f4200c423a80911ec60a2c0f48235012a0a741824091812627640554005805e007475c84931f423a84002880920920aba002c0051f5600bc00e8ea11d72124c7d0803108ea032c0558ed501260242002c02f003a3a847a28eb909263e840188475055e20d441e90891016032c0558ed5000a024c7b182991eae083c988402f805e0f0a048c2a11ec500be7d480e31f4e185438c802f0436007423a8eb90502024408d8fab010e3d5c10c864301ba3d8c0a3c2a10609046e7d4801d043600bc0718eb901220a047d3871908ea1a4431f847b11da1ff48449063117e215c0438f570432079c51881d50dc60b1476a8f63070a27b2043c03b00b208ac0434091843602440b540f98c72099a071c02f0d7a086a025c4510095037634a9261148500be7d48f45003a11d475c8295005e3d5c0718fa70e32088482586910d2a3eac14d8f62805f00bc13d8621003a11d41078471106a20fc83187fd0a860372071c21b1e8a00bc13d8621003a11d41058233171208747bf82ff05fa3e7c7b6840d106a20fc83187fd03e60376065868b01c502561df83cf17d1023e223906680971c9c11740018c36190c02588e311ca422441b81f50002076a014c4e30d35007600e8fa100523ae410d8449012900760148eb90436023c01d80911f520144014821b0852023c75c80911f520f0c2288fa70c32131401883d9003a171c07c8f630392024c05285b301963b5406e8fab0e2a1a6431f931b02ae213c0f6904f11be4c5c33783f10eca08943a88a2081f300ec33a4091885205c430f844d0502191c06a80a5019623cc7d280931daa02447b140e39f56046c7b1408f84363ae40148429003a171c7a28627011e3ea406a8fa508a23e9c2978221107e230406593171daa3eac06ec723259102960188cbd07dd023e7a28031085205c422682870c8e2244479880d0156024c0478f631daa024404ac0d51f49024622882a11f4e11ec7d540299d72086c0148fa1229600f489980cb23123b52014c21b1d7207dc1478091007600a4028c261186d00a638783e301aa3e9439687231f4e3eac30c8051101207b44228fa70c7e00ec0658f111daa01548c480870052487c106822b1efe19c47ab81d91902442c7b64051807600742e380cb1daa01548c480870a0608341158235093e12cc7ab8f7f026200c430c801d1bfa37ec6ff8e011e2206ec0a581b102b2051c76f85610ebe02540528773119a21d4028931711c6230484488bf10ae07544bb85ef025e1a5c42d4051838e0f642b6842b07ca22e402880dd01f102560658ed5003a02ac0028093174a3d8c14e8035077e2d72048c28f0e1e07dc75c801d0b8e3d147508627055e20d441e883f106e412483188bf1016191c460885501aa3e9439687230a063e9c7d5849f044218fc98b8671085615b40658ed51bf637fc4238f11119a234401a80910b6611e4052931b1ec60a747cf85ef058a23ec3b087b7112621ec0718174812300c46fd8dff0156075c04880950b6221ec34b86e4855f3d143138031081907de75c821b066e3e9414781f7003a171c28182af060b032c76a42af8076015435f8239010d07de14783371d72086c033801d052a3ea42418281183615b43878fa50c3e171c28180cb108e127c76a88d1096a1afc44d8fab0cb61a440fb843911da104c6c7428f866e3e9400e85c70a1508be32582390d0d05c623e84831f4a05ae2248fa082370a8476a401d82d6007408d817126ca4104044821b9cbe073e0688eb882e305c44fb8bbc82e3093c0be8db5011a0a3209cc3a518a9046e0b5801d023605c409c81cf17d205f40c98ea119ce36d209cc01d02d6046c0b8817d043604e43cb83688273086c1df817d1bfa380409c8237180a1e5c3e341399d4204e210dc17d1bfa38041d2821b045e36d483b878c845f09ac09c421b853a0a7c18284f924cd05c6387820d068209841278f6302e20b144299063118e3ae20b8c24f068205c489683bf274a086c3cf8fa90d92088c114828c82e34d941d28170823700740be811b202205f41d28db524c64a0210dcf6304c21aac462828f109e08a411b8235108a3d5c7d3821b1cbd073e0df8c2707a9062e3168fef032505fe2318a5482e30eec19d830d1efd05ae0b5835d003a)) (q (ReplayFast.packedGroup 6 0x15c4297897116ee43a47ed84db0ee22344086854111761e0c32d866d0e662dbc32880de83b31ecc3a789950eba17cc2218db90e66131436c8b3b0d1e2ce20c5ca5f14ae29843b0811b89c616cc51040a78fc206fc812935b072d0246037894b0fc2209c198854303724d6c1e280a7012231946558cad0bce2e62048c6cd0f660a440e885bd12f21d3c3c987950f124d9c413831515fa2b0457d8ae1128a0e340b7811b0eb643a43a087c115c229cc32d809103b2062c56b839d0ae639946d78e610c1611fc23b859a82372b040b789450d9a1ecc3ae8af10be6110c28685b51b721ccc26286fd0ed62baa053c06f03721f8436687b305224d6c0e8894b12f2209c1988543062a046c3ad8035014e043c1478307234a40ec4668fdb19250c1e1e5852e851f344c26d8bb4814f1e2432380a7129229dc1838ae502de183427b90e909c616cc56d828f0dea4ba42b688dd0e664664468411b80de1f8436687b3052207444a589790f261e2441383310a860c548b289950eba17cc22183991b721ccc4b284c50db21bf414d80350236235c03380a7021e1724169c5b305a5029e323830715da029c57241b986620cf2037c04900dd02c652b85b3016102965818d890cba33d2039c6d51a9206440ca852521cd01be198806f00e606fc7ef81b90fc615fc22780a50d1a0e4473c407380de01cc5be82c1161501ce9ba830b00de0cc45828315077601cc1608b8280e701cc042cab116e501ce27686690c3e295c53085b31a4101be18593750662150c18a8335037e30047ef81b90fc6158c2bf844f014a0214037834100e6165453b434197b218645e7407380e638bc9f5824c80e729e45358f8880df484c18a8597068201cc2f3806f1aee361c4ad8da080e72b8c5798ad900e619b46c843418cd23e24716859927362b72042c31506822edc5338bb3176a02145d6434185822b0c68e8d111a0e01bc4ad433586164dd41988543066a0d042ad833126ea150c185833506820c5422b8da906c22bea22bc33126ea150c18583350c920d06185831507760d04359845717c620845ef4457862a0eec1a084eb119220844688bd314f236dc2d9845686830d041e5882115fe13fc6c243cb960613fc6c443418582134455893eb1b0d0cd618a83bb0c4e2e3419a8d290c862b1219ac61b0bde15043b0861d158d0c2e19a81bf0daa0cd41e592cd19c216e42d4830a866b1b540c8865f03290cc60dd83310fc21b344a5896526ce1ecc148879310960a7c5eb875c86634dd48a68331066a150c18a83bb0cca19c41a08621966a493c65543418d2a25cc31083410bde2e2a34acb39195e208465943418ade18844118b3b06822c12345c84116891a1e0b7838923f648e46d146718c4e2ca46358c690dda311a337cd1f1a5a15942d884b48ccb06ec19a81910daa4be432fd12121cd19764c18fda823700d408d464b821e42f47fe819a87e30fc46d440b18ade298452b8a4f252a138c058464993aa179c4314615820e49a430a4647958a00d4528431d9976349c8b8831c8c4f34943138b528c87043c30e462d955e293c55a8821154918762b8806f0c3a3f72313c04f1a1d18865588c908c3f3f742f788d10a82502230dcab11a2116562ca8e2e8c331ac44ad8bc48c2b0c94810448389c6120a305c7610f05181e93e8f6e8bdf15bc33490db0fed0d5e43583568bcf4694087940a889b1d8464142558082113210fc255043e20722dcc7b327e20a522cbc28f1c5d163673380d11d75095671e820f1c89061e24982948037061c00d82548ab7220c5854543849e0124285452f962200d45f1450ba45e1bbc01f828c89ff043c26d44f380de0362275cab1179d136e2d984e326bd13465588ae2898f05f43cb9282896b173446684b5091a45bc65f44b596ae10245a344b396522c9c2048b3a890713b45b9447d958e2c044118ab4810f17e4043447b818608ca0bad11b02ea0572238c68108b108ce211811483df0c340f7823288c71a0c96c4457996232cc3fa8b9e84ab095435a444da0ce2692186c1130f910ac626582b08003084c00043058ace232a12bc44d10b908c612b82308433086496e423386420c12064c30d0191082e1058232845f1454117444da69a13ca174c39905d110e62d988d285af182c16b4227841a089a215c0c5004e472a209c7a12411103613185fd0dd510268a290d887e347ec67643efa076362a1f6cb69006a3552194c329216104ce0388132816b0ed405a43d989d601c445d889b1b6e04cc27f43c78e163f521e1c5f3225d0efe05b883b19b90e9e3a7865c86f3253470a431786f20c5a1d1cebb01aa3ed2165c41109a616e42bb810f016e37242c6915f0ef2384a042c7610595015e2bc891d00ae0212199cc951676013c659416182460ccc0b0405780ae016c81640c981923f8a1c9c04f19190d86087932500de123429a845685730ae46aa435d9d2203447134355960e2f045d543539c4a03447464317862e4cbc664431787da0c5a183c30714bd0d063c7838b0ffd0c5e9908b3e860f2c0c1c68ac4860b1d8c72942ffa1b22ca217ecb3d10da2d1a171c86d20da223216dc12311790b2606780d51c190ae65b4804f1a790abe5158a52851f01bc0398ada850f165453b424d93322f220acc70b004e07440ac42339ace35cc6c084c71b2508be0bc85ae81db) (q (ReplayFast.packedGroup 6 0x2fbc5f5897f12f6229c49084cf08224bd40388467086e0fa472580ab14061e6c404811106cd067653d8bef0852426c056827509ae05b45f48275033a15942d885cd11a222ec41886df0dc225fc4bd8bf70ec24eac44693bd041a0bb20cfc275162600d45fb416d8a2e0eec6ea816d04ea16c4919929b17cd05b60b6839b162505b65f282750aca16c40b68c331625066e15f8d1a831715c4089831906b6205486c813f06ee21c45474171837a0f6a07dc0fb0219049e36b91d90325045649e8fd10e3a3f2a086cfc10e2e1c6c7e640fb8e2a1c747e340bd817a032c0678eae817b3b3c06a8e7e81632d7401a8d3a814b09dc13f8ee881233a3c13b8e88811b09b48a181ec810b32cc59c8c5708062a8203fc95512b2008a039c1d518a501be36a92cd0d8e064c8c787b30f263cc40ee406d80de02444128073036601fc655807f167201bc0488073098e482c03f908b077602140368c69246620842d98d84810b02448458cb280ff01fc59a80730122422c0dd84c700fe0e64037920b010a3904163808d014a4fac63240a583f20e640378e411a72422c51e80a50daa1b0c14a81e3024e04343fd408d95fa275456086d50f1e4f8c0b7838d0522248c1238356810b02140468da727d6348a046c085195a11349f58bb0810b1d2457c407f80e600d4048806f24162cdc0588091010a07e42b78073006a0e64263806f24161fdc27688cd11a221d444d80fb165225643c782f122ce2cc436c911f055a02f4061808d165e01fc5868b2d00e20e74678843a80ff094c0fc839900de390469c8ff7024e04343d88eb305160ba49df807f05ad04363c990e90ee20ba207dd08b167502c61988072811b34e436a8dd3052a20640f090650c064152042c073037600d4037809124160eec52680b101f6021436a8295210e49040468d5081f71d842b787f711a222ec0868b04816301cc048908b006a2cea053c57d210e03ec9f88d7e812301cc0d980a701222c9a053c073037e01cc0488db300e606cc05384c726ea024459d8b3500de0eec058811521321f84366837b0f6619ec86a4115926a02145aa8b6b05aa23dc2d88b7881633f74466887505fd029e03980a7098e4dd404881b314b62944530856f07160e7c86c878f0b6224a40588a5911ce1b5442387f714aa06e452e4091814e01cc0488115098e4dd40df8197197633bc16c93eb155d04560488197014e01cc9ba84c7022a06fc16c4135960647ec562411580e606fc0cb8775281a15dc08a864b02de0c7208ac3210ec604640378cad132647ec4c688bb1b6e4fd45d84091832e029c039803501222acc2b8840119ae16cc9ba84c7096a33d2048c073014e065c01a83bb26ea01b4263809123f6100c32340a7837601ce037920d014e01cc1858b34821b15dc1944073814e01bc83e9375163e0c2c9b983cd042204540868b8312de2d1c5ab934100e50436037907d014e4dd458f830b26e60f34108811509060dec2e383bb010a04d408685b3165d04363b0856f19a24b0459e8a510642043209ac06f20fa1d842b78483026a33441478b3c826b4f5c169411596ee2e1c2d9856f096501ce276896d1fba48f452f8b7b00e60d82086c7150921029e0378b1f00de483408a810d26ea33b46d480a723f6349208ac10d26ea01bc83e811518aa33d44109373197d04560869375032e04548b791fb119a1dcc053866f00e6344a08ac10d26ea029c6968687236e01cc81d84311b110436037920d26ea065c08a810d03161a2c36a807325364acc0ca87b11a92338c65d80f10e9e0f8c2b493e30e7e1482086c06f20fa045462a93a309da15bc2e888cd2076050443a810d104204d40b880a713ce279465c8aa5079a08441bd93ad0e0602b436c93cf0b56063c160880504662e820b8c76106f24f0a086c56f00de41f408a8c5509da1744468889b119a40ec9ba8197014e33040b783cd04220dec66c90eb033618b4086853f05822ea467d93d719a633a43338304822b4dd4037907d07760454558819f253605c20cfc6ed1b0e1b540398191256606543d891d91b4203c42f14115a6ea01bc08a804f0316029c1e6821123f6343a0c5c8630daa01cc94d8191256606543d891d91a92367418780f10e9e13141f193890ad2148427788b1040a365208ac76302324e8c9ba85bd00de41f427686ed0ade232441188cd11a240ec45d8db721a6062c1bd9111033e05a42c980ad031e22e4078840f0bbe4dcc23e8a0714122edc08a880484231b540c892b3032a1ec48ec8d49052a0a449c48449088e084488d41719156369a014c02902e235cc26f8d80866306ec198439d965a0f6459b4397809e2aa21bcc37b03150d9e07a80f30fe10d86425861512190d0630a884a866b0de406680d11d0d0b6616c8d24860f0c1c0c94331806a2932185c06f175d0c1e36791d885b30fc45bf428f96521bb463541d980f6207a00dc01b08ba0614011836705b226720b2c07702c906060ec855d084606020ecd015098616ac0a341b989fa24b20c5c06f0799029e0379372814b218c5c0406f809201bc1cd833d11d601be024806e81230294696406f80de0cc40538091166a0cc403780a70122252c3f086cd0f6625e43c99329104e0c540dc829103a24d6c0ec875b16721d3c0c585710f120a3c3b087812542245436c88e70c9a1cda147c74f0316) (ReplayFast.packedGroup 6 0x43446cc80f10e9e01a4642861720a6328c28688b9082a19cc471908901fa07d417b82f906fa0382072c177008a326c1db80870f2203743b7886f0db232bc2e18c77153e15c44e889cd063e135c59b85d10256233446889dd028222ec0569095110e12a425385f1041a3214207841508ca4eac44680df05da328a043c0dd18ee02ec59b808d196202bc633837f0f22021c3208c551212326a06ec0dd01ca30cc59b40e5953e03940578c6718aa46dc416903b1b6e23346cc8fdb173632440468cb108021f5c02483d481cb02348458cb081bb02ec59b808d1962021c8458c54810f02ec59b80af18ce05bc1c491b7247240ec65188cd0ee6211c043408d815e319c3c7816f011a31dc32b9233119a16cc2d88c911946037454f8ccd195d037665a8847190902360468c55015e319c1c68caf22b2147c4948a9f11ce21cc9d840af87a232ba046c6ed195d021e6428cb5192101fe65793eb00534a6c63340278022074461d4021a07a058200fc71f1dc21d2c3d84019802206440ca8105204100462fc801100fe01b4835801900420aac00f8df900c209bc01483dd0bf2004403f806d20d6006401082ab003e37e403080270b820f8404387a90f4a14b434181890119021e008807f00da17e48358ea100c101fe4da807f13b600a404389cb0a0203744ac408780fe03944e5407f855626b44ed807f0e9e021c193856f2192276c043851b12b24d444f1408780520f7490f893680ff00a41ee921f126e00a41ee852d01e2163c4ed83271372211c03890e48053009c014807f09f2049203fc1a9010e01fc0578a1880ff01fc01485c703520aac0138111142e27e43b0804f264a28344a084f11351044603f80290b8e0adc030849713b6037602789bc80ff067c0088021003e006403f402983520aac0cf8087005225bc4b1896712be25c406089688053021c4f181a9055600a450789f926462842014c11103520aac0cf8087004e0f741c3802901ba48c4161819881bb067c09981b28053009c1f083df098a1dec95386fd0fce3c5406e81c300c20bd436a8028822306a40cf8087004e4db40d9811109da13143bd86d90dfa284c4b58a41109a28ca088d36d033e06cc043811113c604ce16981a9055648cc4fc89fb0266213446686d9033a025a088c1a90556067c043896312be25c41c0819f010e25bc4b3895f12e225a42d8811083530aac00f801100da01842fc906b0819067e480906f17c206c43574199947e27fc51c88fb148102ce0bb81b50321021e0ea87d30f22009c2e0851107c216bc0b493510556067c9ba81dd010e125c0d940878352009c307870b010e1dec8ba80ad098a07b4466903b033202cc08c89ea816702cc2c389e683db232491e8a3483bb4dd40ea87d301ba01820eac02705560044010801f0032075467080611bf209920eac19f26a206cc15593750022008400f85f9003207740ea882700c237e4835826a83bb009c51a8a0512de285c24483c713e907569a8937503aa06a60d4896283ab067c9a881b30ade0b4c3c880270b8214441f085af02d2183c38580870ef6448c05684c506f6223c2e541b387ce28ea0cfc99510510676056892e83374ea4030416184d20a4403040dd85760372099c2d30b9d049637e877a81570a4c137806180c202ac05d8a7a81572fdc58980ab07a209d2055cb1301562f9c0998bf704ea15bc4c08be512fa208c1c486f317ea24cc5f840ab815604cc092908b03362fa2092c133235a2fd2055ca7b00c302ac5fc812521160184092817d200604c413a85c703860642030c12500c22fa4845813280c302ac5fc8be702c204941618bf500c22c4a0b0c2750a362fda092c12517d22f940b0819d033e0e0c1be8b16833f04940998be502c22fa40cf894f12a22354258419f8632044c13a8571083204fc06680d71c3d067613a85c7024a04c40b081c325350586099812517d24384304412581562fe45f28bf7024a0c8409887d70a723c22092c125077604c40d9893102c248b46038275080209d46158fdb119a40ec8db8c1682c309d401a8b15126a2c642bd82d505f61c1c58d413381562fe2092c0ab24aa2fe2055c133024a02ac5f8827517ee1bb45f2819d17d2333415e8a7b171215f40838160833b09d40998bf70dda2f943b0812501562fc44398a7b021e4fac5f3912901e2067484684a100d61d3c5f688f517d506760998bf704ea1bb45f280ab17e221cc53d851f06f6049418a83cc824b04940cf413396260496092817701562fc453d81b11095049609980ab17e225f40d9817713de009c092413384ea15c40558bf117d22fdc3b0819d03aa0dec1c08385131626245fd812b13c2277460780bf0172135c2e888d11176226c6db888d02661d3c0ee41d597ee2fa4193819d0ec209d433d85eb111a1d3c0ea8be683bb46e460541d581562fc413a8ae711f616cc38e8bed17ea13a426b88f5084e31fa0cec79725120aac0bb80ab17e20eac1b4825b245e0424081836c82db15c42c582d1258504462b79368815702ac94d8110815702ac0d8819e815729ec055827502da2fa45f285650b6217344688db7119a21d442f83850ece062c3df40ab8156044613a85650b621734466887502da2fa45f3886d17ed02ae0cf89e1033a29ec84d80ad04ea15942d885cd11b2203c4688db7113623340a0816d17d2))))) (q (q (q (ReplayFast.packedGroup 6 0x10b414e80c301360a3c017827704f6084406b8e5c805f1bf4061842d00020a3c100829d0136127c38782791c6a3d0c10b802f0d223d043958f44851f13e44d4809b081a1bac0be872b032647dc8b0427984fe084406b8e3a842313e40e886a1078a1cac314817d22d208442d48851206e1eb2100c001085a0a641008279051e3c9c13e8e98851f09dc13d8f530e563d5a13ccf2d04ee3d42100c65b01a71f7c6024091812209f413c4001815e0314000829d00da175418b84f91352032419d8f8301aa3ab2000c1d10dfa000410084f904a6034c2fb828e8403108405240d384d2037433e8734814b19dc1004001815e01b421680c505320a74061809b0dfa13e40e880d3052a0be4148844d000209a421086590e56176419f905a800313e417c829100da00042ae908e800301b437e844f09f20bfc2ea870f097616ac0c98f9d03aa4f6461e8689180a235c19f80a508620d5403a8323000638cc7288e3f085e0002227c4f900da0cfc82d85da841f388c1078e20889b13e44d4443b8842282a069c06d015e17540628317085a0a7437e84f901a601fc39a40d3852a01b439591f709f20ce42ec85810f3202247568e4f01a63e0a218cf031d5a034c727442d89f21bf404d8431085a10de1e2828a886313e437e829d0fbe17643cb92990f5a15248858858885b1f7c39b437585ea12720c2c18506d50c4e33b869e804b0b242fd8024859317ec16442839e1a3a4c1418ee685e30ce419d815104810ba62e282e882e7454c0ea415f8a8e15640af40f58ede0c4a079ce9301963b1a004c8cd10ea0bc401484d70f1e233c80d81410b6214342b789af136616dc365813718da229427e83e3093214741ba845f01ea03cc3a8875310f6129445b8173001104de468889b119a050403881370822274c21b418d827206321d4c5710751105e8708c7a8013105c004441986422ce20c1c7970e7904360c183ab255d03ee07d87190219098614f814683170adc0c5402184c20082030ce6900c11036130840c858f0b1c030406f80de018212ac25500c1100e3f780608037006c0304401a5760182183c30700c10fc62858060830f061c030406d80da0182112c22500c107260e48060803b098400e43e992260182149c29300c10f9e3c5806087c323f4030428f851e01821efc9bf00c1079e0f3806087bb1cec03043d9a59a01821e5c2610fd50f1613085fc84d309a4030439d84c24a5a1c5cd5100c10e2613087f886ff0984256437984c22a1a1bbc93b00c10db6377806086d30984342436784c230d21b0c7ed00c10d6e451806086af098429441ed83da01821a7d28100c10d0613093a08663098481e432984c2339a18fd13500c107ae13081ea863b0984823430fa0220182070c0e100c10c2e360806083c30784030430584c241aa145c28b00c1094e129806084a30944030425984b201820f4c26103d10bfe367806084bf098412f4295852a018217dc6d300c1078e0f1806085f31b24030428d851a018217bc7fb00c10bd636a806085d304ac54a42dd9e621d6c9b842d9a76a018216ac62300c10b4e25f806085a32e645ce803516090796036909303c90b3613f8e9484e3397c72482711c290796036903d059a07940b042cd80da40f4803401180220d02163c0110cc1006e008801a857f00449ee418180220602112c01104490076008801c82af00440ab41478022051a155c01113810a4e00889a085230044237428f8022249a0f3c01103cd09d6008860c84df00442f4426d80224732135c011069d09a600882dc84bb0044871424f80223562123c011227108ce00891b8845b004412e421180222bba104c011045907d600888d483db004475941dd802244220eac011276d06ce008891081d300440744185802206120d4c0110411067e008922a833b004437f4199802243a209cc011100904ce0088838824b004483041118022415207ec01120410396008874681c300447f840dd80221842011c011004502be1278060814b0fcc4ba8bbe811b02944614087811a021c26684d71b01023626c84e509da35ea043cd9309c635f203fc6cd00c101a64818060808b1e7494440298052021c59b4029808a32a40348a9f26ca06f40144069811a31dc0348cb100fe32bc44e874f27d636d4633407f811a01fc63b408d808a32a40df808d153e4a6c633806919624fac657408d808a45346544069808a32a40348c770fba021c59b8caf0f0e1da42168a9f0a9632141659237193501a60438b37008a32a43c38069153d021e02280b3195101a6034804519520eb41d98c6718aa20a43a782cd195d01fe0228ca9005206f454f8069133e32bc9f58c67034204e2014c045005232a2034c045195201a40438029811a01fc6578a9f009e16046488bdd193602dc3518028811b01144cf8ca8810f01146549365153e3f6403f8cb080d301a46588045195206f454f8caf113a4fac68a82b70e9e319c64886b700c101a600880451952273c3da899f1052446489190c72509011665780451962023459b80dd18ee021c54f85710b8e0c9c0b687e718aa278464d84d711f6174463388d1117641744cb4045810e2a7c06e8c77195e011459b80af0a36319a022c0dd18ee021c54f8caf064e15c42db8177008a326c26b85d1119a234442f88bb1b6e039462a81130bbe3fa48a88763126a) (ReplayFast.packedGroup 6 0xc6c478846d167109a61dd85c70342076c2e880f1119a234443a8db7143e2a8c86c8a9084c702ec10b8263020e06542368b3911f62ca2131d065071635243a7924108da064c5998b3901e24202126c13f000201fc11683bb0b8e140c1268fa31e3a0ef41e08fb31f22087429c814d032508b60008377111208b212ec0010ee623446db88cd10ea217c2d98767070a08941af87bf03160f8459480bb152108b603f8377027e00042e38113045a04fc0008377022609341c2822504ba2ce42b788fb063619ec4cb8b290e9e0f9a12ec3bb0176031406485391da2032c758424d8b8e036c116cc95191232cc2d98973063624d45108aa30e9e02ec803925b167631ac4c386e681b71d9c1c2822501b602ec16981a10ba22334468885f10ea36dc86c87bf03162a4206dc3850ece2ce44a38b2f12ae254c2b785eb0b66184c06d92c0844b1bb435c85b31925044e000813f18b2315c47d8c4707ce0b4c1a78b272516358a035c11300d5085e62c8b3b193e0e0c32041ff85420a7c4ee4135815e0fc2000c001195607fc05d8a9d027e32b43b083bb056e0b4c03f8c65070221b415e8925173222ec6db8861111a1d3c3d8813502560ec40fc831f040b1e4c3e181e30332076c3b882e6826b2a74655813518a507fe09f8001195a32ac59a862103fe326405b86a318ca0adc1b041ff8002188415b8376800304fc483800101660cca0f5c0a125aa02aa0efc195073a0242017c02f1d41007602a801c834315c42b78aa082ff1d3c803413f8f8607d209ac53903dd045e0de801881af1f0c0cc40a3871201b2044c263051901a60e9874501b9016e07e85ae80af0bec112404780da0fa200bc7910555000600087df208202cc59680010fbe4d940598a4d002e0adc1ad40178fbe4104483808900e2028c02b9213000201a405993650f2e005c03f80471cbe39b41b78800808f01fc0fb83c504c9005e3ca87970f2616b42d485a5242601c49b285bf0f661d3c06b8fa11cda3c647df801d002e011c0ff805b1eb6015408b85d312361dc406e84430c723ef47a4828503d5045e7dd84bd09a6137c5b840d790f220043b082e280af41049b289070a2e143c37882dd01ae17943e1810f0ee219dc02b8e791c2a045c3d38be11cf63fbc2408e6c822f16fc1ad87af079609c2087c25d03321eba051c7df000201a405993650f6a0eec5a383270146035c19d8317136d028e48387df016600040348b4109be02245a3832700e241049098b4307ca17847d08e6d1f1a249411a82fd1e9209dc1a6406980e215d40898319027e0adc40d889906b50006034800101461f7c8208907056e0f7c03f87b30e9e227468c8d131bee3422034c0a3070e02243ef878f27d6469441982b712560d6c03f87bd0f261e5436c8733088619dc7f5400181121f7c00082b709f20d6c1ee8069039a09d2051c7df208202cc9b289070b8e043c05184f900024a64909811715ca1d8409a8abb11d202b410b41358f2e05f42438db4822f013c26f93d515e9043e48385c702fd028e1c387df20824d9448380a30a2e0b7406b85e50e9e043c1168ae4821f4d942e3804f15da068420883be81471f7c8209365120e171c90980a307262bd2051c9070fbe4d9405190b3152d028e2e389070fbe4d94051813501120e1c087820d152e1764262904126ca1c3c2df85c7009e16d41f28aed1c0e3ebc208820508c233740ef8897113e121408b8f5b0dba10d209ac3971565043e8209365120e158c29b85330a6a176488a84f9021e04d42b9856703434d9457a80d71589043e82085770aea15ac68480d71add028e3ef80a30ac6176427c82e5070e410405993650f6a0eec483810f01ae0cec06489b6821f14cc08c8387021e04d42b38c8d19ba2ba209acad119ba2b4a087d1fb131e15ac15b83df1a05028e08c80a313261fa445d87df208202cc9b287b5120e171c087817f082204d402789bb15be196c6024135a082171c4839365016605fc576813515ca4a646da83a715e9043e8fd898f056e06841ef8d088147028c2c98591071d035e48392990a1e16fc1a69357245e028410940a38b761d9c4498992811302243ef9365057a298a044c0b301120af45824089857a022412687df208202cc9b289070b8e02dc1c380d720022f1c6fb8bd081131f7c9b29041011202cc48385c709f217642b18269070e043c15e80d71cbe39dc1e080cf014509a63ef84f90bb2152400093652082022405983910dfa12ec2d4827106b5093615e8b9484471bac14a41fd8f3e07e40fe822304d2078c055422d913a2b7c8d48aba842f13e437e926683fb17fc2f981fc82e70fd40b992da842705841ab826284230bfc24e420185fe0a520f5c2130c4903ce07980cf01aa39f20b5c1e1052904ce2fd82c90005000627c86fd00021f7c93340d3a48a0cec122402f83d6064a00ed1610325000627c8299085a26a4017801d0002083419f8dbc803b06fc4f840018dfa10b400080d301860a3c108802f09f2000c4d480c505320a7404d81d102d619dc33e823d003a080425b84bb063a04cc19d420182fa10320b5c4f903a24e7c12f817d02d644c421d822c82d713e44d4820102d50846820872b0dd5080627c89a90baa171c9cf8391049a097c1008f3f070e013c5df42018d121cac8b4879727d9035e1c8816b009e0a1a017c0d30002)) (q (ReplayFast.packedGroup 6 0x741ce92f8805f2e645828b8b173e1bb45ce401f800200240dd907c803b0024000806d03760242004c001003a012400482230d42426414b80a3047a08fc34081f68013000403680090cea0d5c006922f078900260178001003a0124018801f001201b43bb803b00e600d4042403b964e1064526403180da0f3414e8395091600ec04f8340803b00040f287e1005e007c036809104461aec1e2809b04e604cc00e833d05a200c422a402f8396000200fc0010736000400d800100da1f846b0839907a60ad4168401d8e5a088a004c0010fb60e8429c83ce8003000400f8c6f003a1f4c63d8c7900122cac0178c5b0d4602b405b914718e100be000801f18de241c63a8c7900120f4459540098012000400f8c6f120e31d400e8c790ade1f4c63d86cb084e02ec63884d70ba223344688875117600bc62490d909aa05fc62d402f82ee17143b0856f0d96440c05c8161005e401c3a789970efa0c54354865b06fd00be1bc831d04be118c8564009800200743e98c7b18f21d8400f8c6f120e31d42b786cb0f860d841bb8c5b02c231c43c7825109ae17444668875091a43643dc8b2b189205dc05d910303262a4c05680bf03aa0024639401f8002007c63c8ccf000202cc63a401f80021dcc4668875005e2cac00f8c4900d6316c86c841680d702ec04b80c900d5025e1d58177082611d40bb85c50f2e060c95791070142139a00fc001005e2cac05d8a9302ee1dcc46c880f119e228446681410b66138c23a89e10762440c63880ad0172248407b8c6d081e007c08c8413015211cc06c901709e61e5c03383e3171e1c34238401f800200bc5958177220602b405d89e118e210e436c8773119a050407b84150a7a14fc207892101720ec40958a930b8a23446db84750f86025c5c781f9014a31e415680a1003e15442d7819906f2078c18f401f800231b42b8877311a236dc45d88cf114216cc27189b3135e1c3c06f831118e60c54510878502760bb428c8691003d025e00090bd18f100be00e85b300021f4c63d8c79246600d49e6401d800200bc63a890701664d946378b2b20822a4c636807109be007463882cb18f10076820936509f21bf42ec800324ce15241a8801c805f00040178b2b0f8607d463d8c790dda00d462480970c823c5463883a504ae316c99b8c6e812f00043e181f518f60e349e6406b80022a4c4f0900d189201ac636402f8182000405d8177005e025c5c7833f0d523e5415a84e300de31ba04bc74f0002171c3e180cf012e31ca067c6f10eb6043c1338756818300048708c7b01762a4c2b88177098a31e43b088c911a222ec017874f132e1df418a865b018203241f9837f18e648d403f86f101f21cca060c5c7017605dc017874f012f1d5407881da805f1ecc03f86c5005d007e26490fc80371f9472381bf07aa0f4c1cc8538800304fc00d8cb30036007c000813f0f8600d494d8191032a4b14635817b0c820af428d8c9f173e2a8c23d81388037007c1c38001003602b404b88cd01820d940d640c18002007c00d80ad012e233442387730cd6324c64e83eb190d006e00f80010cd6030415b801b00020b6464e8c6906ee4ff444485268183000400f866b00361f0c6668035057a030415b807f2746033c5c68c61152205ac23d80fd0319033e29380cf0d45030615b82d8803f0adc00f813f1676006c00082d916724e4c594839f11f616cc27484d7165e0304596401f81a60c540bb80bb00360adc03f82d9076225d4720801f0325034e00d89e1003605dc88180ad076204ac05d85c5077600042e3813f0f86068406d8cb31546327c26b85d1119a23440a088bb1b6e044c15b8135192a10e42ab86d90a7e14f426d824b0f0a2e7c033865b01a607e40f082ad04de0284102822e826b000426b813f05fe06e409b8c888227006c15b811881b702ec00081a1003605dc88180b9017e02b438787c3056e046406d8773119a23440a088751176044c6348c6113562a444d387610f0a1e0449084390aae18fc3a78c5d0dbe14fc11984db05da318a089c5b309c60e044368cd1193a14f42ab40db80360adc08c80bb000206840bb9103017e02b406d88cd11a221d46db811307021e3c436853b13fa2a82089c00118c2317c54884d705fe04dc089411987621f0c16a80af03fa04d2089c1b918b9036e3e188471fce174426284d71916325c0b98c7e80370adc09f8001045a044c12681b90036036c64a821716761dcc9fe838302320fbc46640db803608b41268001022606e4112825d165d006e03f813f0002093405d81a10ba2234445d8113119a217c43a8db7031626ec32d853902da08b40dc87c301b63254551858922a207bc5cf806706fa05ac1868245062631ac0fd81e30035036e29c83bb01920e1406d8f86831732cc5508767070a062c3df416d81760dec1d582bd02da31a486c8cb282db07bc86c816d152107be5cf81ef154506e6000837705fe080427e8307042206e4201816101e200fc1f190871f6244f4408846d155a07fc599424d822608b4000813f09c6135c0608c951926322c376900d165d0306000813f06ee0bfc1b08c9d193e06e463080c1192d044e000811309c6135c6268377189d08b6126822d0225093600084c511120c1c10882ff04021b5c832422d845a0eec000813f00fe09341b0820104d202ec13183b9062a) (ReplayFast.packedGroup 6 0x42e790871d1e4503de07b804881471e440d7409788b2054204ac715005101d627e815080a747dc0a8401d853a0222004c195001200740c885ad223642a43d840098f8601d4044819100124a6c18f82230d420bec029848b00b2025c04a906f06ba04dc0d7821e80b3049405840538322002411182fb01121a842d385a10f86065401c80fd00a604940e08153026a036a029c1910f86065401c80fd00b20024111831f00ea16842d38047035e028c0f681c100a6148c06d40a3842608543d581dc80eb064400481e9044601d417d8191032a00e4111817900ce036c085857906b20bd4051823111dd01d60c8817d03d202240bd8067016601d404a80970112122c1ae80c7054200049bf834b0cc604da04bc29d0915025614c848a80eb07a41118067001601d43188633012d01d60c8800903d2169c0be85ad016605ec03380890b7e122c14e835d01860a8414c82230d421f0c12780950fa215fc09b8075041d093e7a381ed027907a60ca801d2236429c00e80670c76025e9b880da801305f40bd8195081a007400481e9012e0582126c1af04971e443d840d986b2036207dc5c701da089a028c22f1b69004e3e180190f22170c1ed801303220bd417b85a70b5635240ca849925b24e241fb843d088a03ea009c0130016092c044805106ce1ec2125c3c504be4b643d84245848e049430087d0800f001c70183451be908f617a8222846f106c0a8422f800206ba116c57f02a100c61508088802f00c400b42278062336a042c031010901ce0188072826f00c409b40c980620322112c0310571088601882ae83b700c40ed4075806201d20b3c03102cd08760189338842f00c4177421380620ce2108c03112c1082e0188a14838700c40e14207806224fa102c0311991080601889e883ff00c463741fd806234da0fcc0311a8507de0188d3e83eb00c463841ef806235120f5c03116bd07960188cc483c700c46a041e18062351a0efc0311a9507760188b8e839700c458341c980622a9a0e2c031159d06fe0188c5a837b00c419f41bb80622a4a0dcc03118f106be01887e6835b00c45b341a180622d8a0cdc03116c106360188b2a831700c41dc417f806235520bac03118f505ce0188cc682e300c46a6416d8062353a01dc50f00764192040c08102a105ae14c808882b3094c04840ad828e07aa022c04501590546076815082ab1f540e44151806231b2056c3ad0faa027c4148631015900862128020828f0944044414582ee051a0a1c29b048502e605c8251203105060188c74827f00c462441238246047416f413b82424272082c143020a4e8c0ee40ad8f3a02b209bcd3106a904d62be895c823310a49c441178546476481341138f860372087c71d009103ee092856081f308d411040f793463f443898fce81eb17140bb83d7035d03b6161804880db152c8f2406780da019a06dd2b1032901b60df806c81231d643ad80dc80db01b44eb806d01b602440c8929b02f610da06dc0db1e1e09f474a40db81b60a2416640db85023a3a06cd1c111164192069c25103a9033e150826081830edc388405f813a017c16b4063876a018a055c1250fa1023618180ec80c704ac07a4049800200a201bc0371d7e09fc75c4037850209f47d4401f8e6a03ec01440178f22005c88d833f067205140a6916b22ea0ecc3d480ab053603d438f808d0335005e03187a902c2018c3d487910182005c14e82a122ea1c4419d81070eba459431582f0802f018c3d48017046e088a00bc7c300c61ea406087d30faa007c19d801704460ecc3e18329007e442c02480f4803f03043e18151028a0534083810504820ca49d18fb1027200dc23d93951be60954105800307f2007a060c0bb044502c614e82a110dd018e3e1879122d60cec0a68155028a170c942810701fe04140fa863125b21d7413581250a260dec818856102b21c2c10982f5274604e403180b1206a461a05dc229223502de1ec82f5231d019e0de819100ce06f42d6817d02f606541b4840c80cf019c2c081bd0bba26a43c385bf274602ec06080b7020a03fc0a287c3004602c40c885a706020872060c88b03220bd46a4819521ce088c2929064817706f406081710176222c17a90651a91030611182f5017744342c081bd0bba00a42e382c319b500de3e1810501fe00dc09c8065272a02c49c48d4880cf1f0c9b280670f5206f42c08117044605940ba4067822e02dc0828581037a004c1278067157e059466f89a90bba3d7c0788171005206440ef90e705ea089c5ce8b91172e4e145c940b7837a0652058c0150846018c28240ada0161f2c34e812481530afca02802281471ea4111409f8faa4a12024c0490365025e2fa825e810b02c469b407387da353a035c50f0a2a505201dc06b0a1e00ec31d888480d700ec6b8850f2382169417b404984a2058201dc5a7032607342d285130a1e153c2a2803f038a11644c2862f060a1d7414987b0806301b4015c001057600a2010c2070cb1007e78b8eed00563c6a00ec03f0329006e0438904801318d401f81e88003000400d8021001200040368265000201b400e8357003e0f240ca401f803a00040368021003e0cc2010c0090111007600e8009000201b40558021003f012484c401d80120004036801d0792270a00ec0010012099403640098002007c024800900da))) (q (q (ReplayFast.packedGroup 6 0x214c09740318062056c024403185063b9c7498f0d00fa03cc219801d001200c414c8f13260e3c7c77683bd106a20dc322908910aa242c1628f070e2a2ae20adc02b051610cc78e800904721c6c43240fd845a176a03ec20d001101de19783630175006e07c801b01f9017e385806c803301f403b805f003102ee07681be80c702d40bb879100ae064c8c6871f0542464c03180bb0111022e045856082b3031488140cf83a2033a093c11d024d01be015806e82ab00ac16340478056011a0a8c02b047902de01580b6829300ac1ba414780560c3a09ec02b05a5048e08e87ae80c300ac030411f80560c2a08ec02b05e9043e01582fa821710a4284410788521612080c429080903fe214840a81fb116c0a840f988a6054207bc3fd02a103be27b815081d3111c0a840e18892054206fc3f502a10366225815081af10fc0a840d3887a0542066c68102a102f633c8150814f0fec0a840a587fe054204ec67f02a102462288150811f11140a8408b883e054203fc41d02a101ee210877e80f300ac16c406d8056079c942405f8296044202ec0af06d5016e015815480af00ac17a824a806713ec0a84027804e03340688e82804f38440658e18804700ac05740118046004429c91c1008618ec84380ef20ce00ec00d802700ae016c21e805d005601fc29c81cd2436017c2ce859f0b4200ca02fc02b03da037c104812b03864e8a02dc02b061615ec0e682f308b60764012819901c202442aa805f00b5015e01191c1008618ec84380ef20ce15ec01d81cd0036015c03c806d05e6200c0ec819900b602840b040798f664d9c016819280db419c21e8057004e008c0088539008647040e6806d02ce093406f802d025a0442036d067087a009c01180110a7218ec84381cd0e5202940cc87b100bb00b40ed40578022167c2d087b1005a08540c74027816603ea011d1c10046419c01390870c76073401586790eb20374070825302c1008e013808f0c76419c8e081cd003600ac90d90870d0219e41638199043a1ec41858025004604940d780d900ae0624341405780560c2c04e84730186027411940238086421c83386810c7647040e6802b0cf20b1c10e8199243615ec01d90290116039c011809d00b5009e31d91c1039a00ac01382c700361a7c84340278036009c84387a90486015c0b082990049015e013802d002201360ed85d70329009e0e6863b0086419c008801b004e01b402687b10332195412190a6809b0734015830b00fe07b409281af0bae03241a94027a382010c31d921b039a419c00d802b004e01fc3d2821d00ae10f406f80e7009a175c02e848a809b006c02191c120ce18ec90d80270f4a00ac03f821d009a015e015857b039a0bcc22d8057083e03ac011817b0d060274012404d805601fc8e0804324360734833843d01be039c026805d80ba01e4011404da382419c21e80df00560a2c03f8043039a004400d848b19e6070c9cc8246804f486c0e687b10b3e1e440cc841d01be039c20e80df0af60bcc11785d70916017401340118036010c01d91c120ce18ec026807b24361d64053857b039a00440b186930ab204740118161005621fc12c87a301ae067c121865301ed00460268011013316840c9401180360734021803b2382419c053804d243601ec0088495045202640b087590af61f6406986a7040602f2069c01b039a010c01d91c120ce029c026921b00f6004424a82290132007c07b85d7045d02660b0802b250a02642e186a70f8a02f60ad80908133056420e876d0cb100468e09067039a0042013c161004e122a03dd21b0eb2029c0e6802b06161e9c070819f083a01ec0af83250202476c0ae848b004608a404c84b90cb101ee90d8759039a00ac070857b014e0c2c0cf82f3083a1e9c3d4828b00fe1f6403d822902920394069922f017903962e1876d0ac1034e2e281b70ac2141c3278335034e0ab205ec18b027a163203dc7d902c61a4c121811f024606141528653031604f40148fb70e2a3ee203cc0e9013a00ca026c107238100ce3d6821d0d05006e00d803d080e01e4019814b01fe1f0c9d180228067006c01e840700f21f0c088401b803601ec111401b93be1104224803d00560134185807b25ca1f0c05e87a9005a0244019801b0192034a00dc7c30af6143c015807f03da0ba48b487c30a1e006c0e1821280671ea48b4802b06161f0c048863d085215ec28781bd0a72083417481c31dd63b6c08580331e4502f605e87c3005614e40f6807f0036037c0a381b2817b02f402480c9058600ac0dc81ff09ca3e3c79b8f791f26185c33492a881a73e640878f94817b1f0c01581ed0af6143c03f801b0382037c09581b301ca45a43d2887f011101ee01e802b039a18ec01d91c120ce4bfc22080d300fe0a2c1b680f900f602f400d80c903da037c09580e50b8e03f40f983c1044d03960e181a8803716fc2ce859f0b42170410a801a817b00ac03f80bd0b7e17040438df0817b02f40e680e501be03f608881a903aa068c04e81c300b61e948b440e5805602f403f857b039a157c0f680fd0222075404e805b01ca1e9432791690976021c7ca42158b8a16fc0e14213838206a2069c16120ce470401e81cd0056421c03d80d30221083e000824c83d3124c84f41dd89ea054208ac86f035e04520a9ce4d01a23aa209ac58302a1) (ReplayFast.packedGroup 6 0x4600780df0002141c006808f01c203a400d801d04a6094405780a701ee00bc0e880d30046090400c801103260afc054802d056616a40104023801e037c0008507001a0384074801b003a094405780f7005e07440698299052e130c0c085ab15ee008a017c1d105360a7c1508241028a0004283870b004f04dc01340218a56075403281d7004204a409680dd0e9a02341d6802e805316ac2988192804b000428340238386064200ec00d0111006e00082c1005100662d581790151003e000800f001a061c0e3401582aa1c14036400f802618cc249804b008204042bc92d10bae48bc295803d001e003400a80bb043600748268056802b175c19a4013801a088a008c01502060442006c017002100163c887d50279000e001855d0aa60014006855f0a9a0744111803f0031001600681d1000a000c094855d221a0314009801b066a1c8439784c0803700e44e280ef0431004e0018005001a03140e880b300fa08ec0d78ea1066a094401c8246801b001400187c325de091c01f8088800b001400b8003025215742a6910d02ee02cc044803f0002141c00681a30321003604480250106271411c801a800b000c00280170142000c09580e70abe15742a9854d02ee17142d780e30026074400683728027074405980170142000c2af855d0aa6153400980390033055c0158250802704cc0d285070e5e1cc41118097007e35c405c8156801b0cd4006801300720d0c0ab825b0175004e49c8eba801b3b340658ea8800b068c8374003800227740018039221a503c0068235000a1c243e18089044600ac0d7810f0031003601180130019008e4ee800300aa443401c89c5281e00143848177019a027411c80bd035e1f0c0448223023a066404d86a103e20912009c9dd0006443401c940f045605aa006c0010086443401b86ad0612000c4ee803900aa2714002870902ee17146d58515001a004c0268237005200ec08f8022802700a42a581af022a004c3c88600809b03e400b91c0801b031400640378006277401c910d047e503a001c9dd018a00040028709014605dc886804319ca000c03585c50b5e005c05092d502c1000e00080050e1205dc2e282230f4a00ac00980870a0e02b400185af01a236fa011c0130f4a441a001c0870a0e000a00fc001001b004c283400582ee277400f800d001e00e40268005004601340bb89dd003e00340078039030600162e28063000a00dc02d85af05c218143684063938e086c02dc0570175013600f8041016d00de05d82cf00b5007e00f910d13ba013405d8063006e01a41b14037815e00dc1ab8ea0809b018c037807f054201a47d580bf039e0cdc72f804d138a024403a80951f4d01fe0318069065501be031806f00fe3d941a480691edd01fe1508fb9017e16341d189c5012201d404a8fb680df018c1a1806f054201a47548f75017e054c4e280d5009a024403a80951ee501be1a1834500c63d74034c0eb0855018e0e981d1225a02ec1958063068a0d0c7ae406383a6074489680bb0c0e0caa00fc9dd018a007a02dcdef0686381200fc001003d015e2c6834302a501361d18ebd1f4a3dc413e834301e602ea00fc7090a0e021c7d28fb5003e01340758f710686043405d401f83a60744896801e809b10ac4ee404382ee040c08487c304d9007e7b380ba802f0004009c013024e04748ec8193093246ac0a48119002e04d4037822d035e03641e1846b0c6e01a47d880430051005e08e8013093246ac09381490c6e1d743a18fb123b2064c0208aad078604642d1806f043a158406b801700b6045c00f404383860ebc031803b819214e47cb401780de06bc009811d093247640c991ab002e047400991d9032612648d581490232168c09386370eba1d0c037821d1f6201045568561078643d49bd80d70076421c0a8403b823a05740a1801e8033094c02c401380ae054431c803b00fe123c0218013003200cc06f80db0b8a05dc8d085ae8033004c03f8057023a046402687ba8027015c0a8863900fe010c04580190025022e09a857d01fd0066015825102b9004e3e1815100fe421c03380430076015c31c80130132044400c80df08f6030200cc0ff0eba1d0c04540138f86054403f90870032019c02b86390a4a0464082813900ea03a4091801302ca07ec487407f82a200ec02b8639023a1f0c24d925923e202dc6a4859d08d2446c2eb807f243e053c0a58139029a02c43a1875c816304ec04582430e62042a03fc0b7023a35242eb925900ae057403f854b0a9a148c083814703860edc05889dc80ff01fc08e80b71a92175c0ad40c18002042a03fc0b7023a35242eb815124b200fc02b849b08d616ac8f8803b0c7205743e180750386033c12380c100fe03940d740c1822603040d74013829a06bc94d80128247468409140db8386036a02bc11d0f66439c02b85d70321015e08e87b300ae08ba0aec11d02c100ee08e85a30076126a0adc001093611a4085414780ea06ba09ec5ed1e6901760a3805d074a4a2a097c1ef21b20792090c039138903ce1d58400811704840454093827a02ea03ec02b051500c603e8031011101f6015800900fa00c477a8f0d025e3a4c079843301260aa41538239046a3c4c7768f1b1e0e0d141758248825f3c7c015800900623bd47868e930866024c11c823526363c6c78390630782)) (q (ReplayFast.packedGroup 5 0x78c01d802f000e0072004c00d001e002400e8041007e004200bc0470371004600381c2801f000c0ba400d8082003c016803b002d0026004800d001f466c0c6400d800606c403986db0036072a004c041005a00ec006804b00110036020802d0b66065c0018073005e1dbc3c888f88013009c0044003801e000c03381b1001a1ed40144003800606ec1ed802100ce05040208039001a0134008923d119a21d40c687b5001a05dc25581ab018a04ba010c067001a07840268011033635d40fb4011808216cc2308044801f000c0dd400d8006024c00685c700ce0152006c7b5001e0044015802100460032014c0290066011e01a818c8007014409880470386024c00180410f1e01440988047038605dc01c81710b6615c473a8409119a05cc02c815903f1000e02080510262011c0e180930072050402087610aee05dc2d98cd106f6000a028c047036a018a025c0c10061009601e80250061011e0208051008e41bc0c88013032a01a40b4878f01e214342da805b009606b40fc8065065a1234458404b80820144023906f00d216d4286819102d2004c3c7805b032a03c410b81eb00ca01c402540698082077c10b819a80cb077407e4047828201043da803b026201441b88e75119e406c2d9906f0322004c0ca8047246603c43a792b90335018601c801680a31f0c9d1906f25663ec40ca806103aa0144031c5c700b9014602087b5007208bc7908155003e030c03d404181da0102024cf1908f23a5a013c13501020b6a005c3b70015005e00f8030800f1e44095817727d202d41da80510542001c00b8027009100160028048804b005c012804880bb005c113405b8946012202cc2b10091015e00b822480ab005c1104051802e1802027c82300910136410804880974e140244045a5ce0122021c0170971010600b81fe807f132c024403d89ba012201dc4e1009100e62728048806f199c0244033805a0682017c1eb006a07e2016c01703fa013c0b84029835a05c400b8197010a4cdc03940278e1e4b22002c70f0009009638781c68047017405d402180a202ea00ec0790175006602280ba80274a6c05d40118f2e02ea007c17d0175003691780ba801705dc001c0030325000600080b3001e00cc07d40018036003c07480e1001a00741298251015e00440c3800105320904009863303d2002c00c829d03a2031c0778059026e06bc2c64019818a0092000c01d001e0384074800d0032090414d81870022034c0008507098616a401486330c6e1ec200cc00f002200340c3801b003a02bc00c81e90445006606980e1014a0104111833500522f84397850709860a7c38580f5004d) (q (ReplayFast.packedGroup 4 0x1468a8194800b00040dc8009000a001e01a80410b8e0092002c009032e001c001803300ae003c00481970006015c000810f006600143ea81b9006e0034003804103121e4401e85c10f8601b400a819d0a26010c2d790fb095e04842fd8e6e801f1c2c1a540018022003c2e38001045e1e440dc80090ade00340038909009e0722008c041001e171c000822f037200ec0048007001a0ea41bd8011041e01043a787910e1624243e8875f0192046a008c041001206e400780350076001c1d4837b0b8e00041178791021e047c00b807703a6004200bc1d100231c2c0554001808206e4007803b0ade39d44678009006a16cc015800d02de16f40018011038a0ea40188f111b960d1c00080491129004600383c70372003c2b78009009e001c100805e801f00240cb8007000600cc02b87d500a500360dc800900ce00b42b7804f027e001c00186f902e9002e004819700b900260c680070476003a003c00701660104003806703ea00241088207042e082a004c5c70006015c04f811f021e00643c887d500da049436c818d0082118401c816f115e14fc8ff40078006001c019800b02d9001e020801f007200c40208009003e00e40038003036200340bf81c5045e081419085391f2900360058009802e018402040078082000c006800903de) (ReplayFast.packedGroup 1 0x7681b90016002401a80130012065c0018005000200cc04f8056800300040dc80070011001602081b90012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31452 : (runProg 6 (evenMask 217) (s31452,get4 s31452 0) p31452).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1854 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4485 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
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
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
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
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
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
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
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
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h26 h64 h70 h78 h87 h88 h90 h94 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s31452 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3337,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z971,(R Z4541 u124 124),Z971,Z971⟩,⟨Z1774,Z5448,Z1774,Z1774⟩,⟨(R u113 Z2513 113),(R (R Z6600 u64 64) u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z187,Z3618,Z187,Z187⟩,⟨(R u24 Z1111 24),Z4958,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1961,(R (R Z5619 u26 26) u90 90),Z1961,Z1961⟩,⟨Z2673,(R (R Z6892 u70 70) u94 94),Z2673,Z2673⟩⟩,⟨⟨Z489,Z3830,Z489,Z489⟩,⟨Z1393,Z5053,Z1393,Z1393⟩,⟨Z2092,Z5716,Z2092,Z2092⟩,⟨(R u87 Z2828 87),(R (R Z7353 u16 16) u94 94),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4320 u26 26) u90 90),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1576,Z5306,Z1576,Z1576⟩,⟨(R u107 Z2275 107),Z5828,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R Z3075 u64 64),Z7741,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3436,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z1002 24),Z4603,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u107 Z1827 107),Z5477,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2529 49),(R Z6764 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3672,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1190 87),(R (R (R Z4988 u26 26) u90 90) u124 124),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2008,(R (R Z5638 u26 26) u90 90),Z2008,Z2008⟩,⟨(R u113 Z2714 113),(R (R Z6945 u64 64) u70 70),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u107 Z547 107),Z3881,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1423,Z5217,Z1423,Z1423⟩,⟨Z2179,Z5742,Z2179,Z2179⟩,⟨Z2868,(R (R Z7387 u16 16) u64 64),Z2868,Z2868⟩⟩,⟨⟨Z750,Z4368,Z750,Z750⟩,⟨(R u87 Z1607 87),Z5352,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2321 109),Z5859,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 Z3151 109),(R (R Z7781 u64 64) u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3498,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1038 u88 88),Z4720,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1867,(R Z5503 u124 124),Z1867,Z1867⟩,⟨(R u49 Z2578 49),Z6800,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z344,Z3724,Z344,Z344⟩,⟨(R u24 (R u8 Z1220 8) 24),Z5007,(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨Z2047,Z5662,Z2047,Z2047⟩,⟨(R u126 Z2769 126),(R Z7057 u16 16),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R Z591 u16 16),Z4084,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1466,Z5250,Z1466,Z1466⟩,⟨(R u43 Z2224 43),Z5769,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u49 Z2902 49),(R Z7457 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z822,(R (R Z4444 u26 26) u90 90),Z822,Z822⟩,⟨(R u24 Z1636 24),Z5381,(R u24 Z1636 24),(R u24 Z1636 24)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6118,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3237,Z7833,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3575,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1095,Z4936,Z1095,Z1095⟩,⟨(R u45 Z1892 45),(R (R Z5601 u26 26) u90 90),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2637,Z6856,Z2637,Z2637⟩⟩,⟨⟨(R u1 Z414 1),Z3774,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1305 u90 90),Z5031,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2063,Z5692,Z2063,Z2063⟩,⟨Z2804,(R Z7289 u64 64),Z2804,Z2804⟩⟩,⟨⟨Z614,Z4214,Z614,Z614⟩,⟨Z1510,Z5271,Z1510,Z1510⟩,⟨(R u107 Z2241 107),Z5795,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u43 Z3005 43),(R Z7601 u94 94),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z921,(R (R Z4467 u26 26) u90 90),Z921,Z921⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5414,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2490 49),Z6422,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3375,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z982,Z4552,Z982,Z982⟩,⟨Z1780,Z5453,Z1780,Z1780⟩,⟨(R u113 Z2517 113),(R Z6669 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z192 u72 72),Z3633,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1115,Z4962,Z1115,Z1115⟩,⟨Z1966,(R (R Z5624 u26 26) u90 90),Z1966,Z1966⟩,⟨(R Z2678 u124 124),(R (R Z6917 u16 16) u70 70),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u78 Z503 78),Z3854,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1407,Z5199,Z1407,Z1407⟩,⟨(R Z2100 u72 72),(R Z5722 u124 124),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R u87 Z2832 87),(R (R Z7361 u16 16) u64 64),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u78 Z698 78),Z4326,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1584,(R (R Z5314 u26 26) u90 90),Z1584,Z1584⟩,⟨(R u45 Z2299 45),(R Z5836 u124 124),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3105,Z7746,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3460,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1017,Z4632,Z1017,Z1017⟩,⟨Z1837,Z5484,Z1837,Z1837⟩,⟨(R u113 Z2549 113),(R Z6772 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3682,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u87 Z1194 87),Z4994,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2021,(R (R Z5643 u26 26) u90 90),Z2021,Z2021⟩,⟨(R u113 Z2726 113),(R (R Z6991 u64 64) u70 70),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u107 Z556 107),Z3885,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1433,(R (R Z5236 u26 26) u90 90),Z1433,Z1433⟩,⟨(R Z2203 u110 110),(R Z5747 u124 124),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z2874,Z7404,Z2874,Z2874⟩⟩,⟨⟨Z772,(R (R Z4426 u26 26) u90 90),Z772,Z772⟩,⟨Z1611,Z5362,Z1611,Z1611⟩,⟨(R u109 Z2325 109),(R Z5867 u124 124),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u126 Z3195 126),(R (R Z7793 u64 64) u94 94),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3506,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1063 u23 23),Z4921,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1876,(R (R Z5588 u26 26) u90 90),Z1876,Z1876⟩,⟨(R u49 Z2591 49),(R Z6817 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u8 Z354 8),Z3741,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1267,Z5013,Z1267,Z1267⟩,⟨Z2051,Z5671,Z2051,Z2051⟩,⟨Z2773,(R Z7066 u16 16),Z2773,Z2773⟩⟩,⟨⟨Z597,(R Z4112 u124 124),Z597,Z597⟩,⟨Z1471,Z5257,Z1471,Z1471⟩,⟨(R u107 Z2228 107),Z5775,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u113 Z2934 113),(R Z7473 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4451 u26 26) u90 90),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1661,Z5389,Z1661,Z1661⟩,⟨(R Z2456 u64 64),(R Z6272 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3258,(R Z7839 u64 64),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3585,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R u24 Z1099 24),Z4942,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u109 Z1918 109),(R (R (R Z5605 u26 26) u90 90) u124 124),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2646,Z6863,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z437 65),Z3800,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1362,Z5036,Z1362,Z1362⟩,⟨(R u8 Z2067 8),Z5697,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R Z2812 u23 23),(R Z7303 u16 16),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨Z618,Z4236,Z618,Z618⟩,⟨(R Z1516 u94 94),Z5276,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u43 Z2245 43),(R Z5799 u124 124),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u107 Z3037 107),Z7693,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z932,Z4474,Z932,Z932⟩,⟨Z1746,(R (R Z5433 u26 26) u90 90),Z1746,Z1746⟩,⟨(R u49 Z2496 49),Z6438,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3412,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z991,Z4572,Z991,Z991⟩,⟨(R u43 Z1789 43),Z5458,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2521 113),(R Z6723 u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3641,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R (R Z1145 u70 70) u88 88) u94 94),(R (R Z4980 u26 26) u90 90),(R (R (R Z1145 u70 70) u88 88) u94 94),(R (R (R Z1145 u70 70) u88 88) u94 94)⟩,⟨Z1975,(R (R Z5628 u26 26) u90 90),Z1975,Z1975⟩,⟨(R u49 Z2682 49),(R (R Z6924 u16 16) u70 70),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u43 Z521 43),Z3861,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1411,Z5207,Z1411,Z1411⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5728,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2841,(R (R (R Z7369 u16 16) u64 64) u94 94),Z2841,Z2841⟩⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110),Z4342,(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110),(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110)⟩,⟨(R Z1594 u23 23),(R (R Z5343 u26 26) u90 90),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u45 Z2307 45),Z5842,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u126 (R u109 Z3134 109) 126),Z7755,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3465,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1024,(R Z4664 u124 124),Z1024,Z1024⟩,⟨Z1853,Z5490,Z1853,Z1853⟩,⟨(R u113 Z2553 113),Z6779,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u8 Z304 8),Z3707,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨(R (R u87 Z1198 87) u88 88),Z4998,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2026,(R (R Z5649 u26 26) u90 90),Z2026,Z2026⟩,⟨(R Z2756 u62 62),(R Z6997 u70 70),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z565,Z4062,Z565,Z565⟩,⟨Z1445,(R (R Z5240 u26 26) u90 90),Z1445,Z1445⟩,⟨(R u43 Z2211 43),Z5757,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z2883,(R Z7414 u94 94),Z2883,Z2883⟩⟩,⟨⟨(R u78 Z804 78),(R (R Z4430 u26 26) u90 90),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R u87 Z1615 87),Z5368,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u45 Z2330 45),Z6005,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),Z7803,(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3525,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u87 Z1071 87),Z4926,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1882,(R (R Z5592 u26 26) u90 90),Z1882,Z1882⟩,⟨(R u113 Z2613 113),Z6841,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z3760,(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨(R Z1279 u26 26),Z5021,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2055,(R Z5677 u124 124),Z2055,Z2055⟩,⟨(R u126 Z2777 126),Z7133,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z605,Z4196,Z605,Z605⟩,⟨Z1483,Z5262,Z1483,Z1483⟩,⟨(R u107 Z2233 107),(R Z5783 u124 124),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2949,(R Z7534 u94 94),Z2949,Z2949⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4455 u26 26) u90 90),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1674 u94 94),(R Z5394 u124 124),(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6316 u94 94),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3263,(R Z7847 u64 64),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3599,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1103,Z4946,Z1103,Z1103⟩,⟨(R u109 Z1931 109),(R (R Z5610 u26 26) u90 90),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2650,Z6870,Z2650,Z2650⟩⟩,⟨⟨Z459,Z3813,Z459,Z459⟩,⟨Z1374,Z5042,Z1374,Z1374⟩,⟨Z2077,(R Z5702 u124 124),Z2077,Z2077⟩,⟨(R u87 Z2817 87),(R (R Z7323 u16 16) u94 94),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u45 Z637 45),Z4252,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R (R Z1540 u14 14) u26 26),Z5285,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u43 Z2249 43),Z5806,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u107 Z3045 107),(R Z7722 u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z957 u23 23),Z4487,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1755,(R (R Z5437 u26 26) u90 90),Z1755,Z1755⟩,⟨(R u49 Z2505 49),Z6548,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3427,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z996 24),Z4588,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1807,Z5463,Z1807,Z1807⟩,⟨(R u49 Z2525 49),Z6740,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3653,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1186 87),(R (R Z4984 u26 26) u90 90),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R (R Z1993 u70 70) u110 110),(R (R Z5633 u26 26) u90 90),(R (R Z1993 u70 70) u110 110),(R (R Z1993 u70 70) u110 110)⟩,⟨(R u49 Z2694 49),(R Z6932 u70 70),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u43 Z531 43),Z3866,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1419,Z5213,Z1419,Z1419⟩,⟨Z2175,(R Z5735 u124 124),Z2175,Z2175⟩,⟨(R u24 Z2853 24),(R (R Z7382 u16 16) u64 64),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R Z746 u16 16),Z4352,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u87 Z1603 87),(R (R Z5347 u26 26) u90 90),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u45 Z2311 45),(R Z5851 u124 124),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u109 Z3143 109),(R Z7762 u64 64),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3491,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1031,Z4696,Z1031,Z1031⟩,⟨Z1862,Z5498,Z1862,Z1862⟩,⟨(R u113 Z2557 113),Z6788,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3716,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u24 Z1216 24),Z5003,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2038,Z5656,Z2038,Z2038⟩,⟨(R u126 Z2762 126),(R (R (R Z7008 u64 64) u70 70) u94 94),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R Z587 u16 16),Z4076,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1461 u90 90) u124 124),(R (R (R Z5244 u26 26) u90 90) u124 124),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u43 Z2216 43),Z5764,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z2891 u88 88),Z7448,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z813,(R (R Z4436 u26 26) u90 90),Z813,Z813⟩,⟨Z1621,Z5373,Z1621,Z1621⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6044 u70 70),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3232 u64 64),(R Z7816 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3553,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1078,Z4931,Z1078,Z1078⟩,⟨Z1887,(R (R Z5597 u26 26) u90 90),Z1887,Z1887⟩,⟨Z2626,(R Z6850 u94 94),Z2626,Z2626⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3764,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1299,Z5025,Z1299,Z1299⟩,⟨(R u8 Z2059 8),Z5686,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2787,Z7164,Z2787,Z2787⟩⟩,⟨⟨Z609,(R (R Z4204 u26 26) u90 90),Z609,Z609⟩,⟨Z1503,Z5267,Z1503,Z1503⟩,⟨(R u107 Z2237 107),Z5790,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u126 Z2978 126),Z7546,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R Z905 u26 26),(R (R (R Z4459 u26 26) u90 90) u124 124),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5404,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2482 u110 110),Z6406,(R Z2482 u110 110),(R Z2482 u110 110)⟩,Z3298⟩⟩,⟨⟨⟨Z176,Z3608,Z176,Z176⟩,⟨(R u24 Z1107 24),Z4951,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1950,(R (R (R Z5614 u26 26) u90 90) u124 124),Z1950,Z1950⟩,⟨Z2664,(R Z6877 u64 64),Z2664,Z2664⟩⟩,⟨⟨(R Z481 u14 14),Z3820,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1385,Z5047,Z1385,Z1385⟩,⟨Z2083,Z5709,Z2083,Z2083⟩,⟨Z2821,(R (R Z7331 u16 16) u64 64),Z2821,Z2821⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4312,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R (R Z1545 u14 14) u26 26) u62 62),Z5299,(R (R (R Z1545 u14 14) u26 26) u62 62),(R (R (R Z1545 u14 14) u26 26) u62 62)⟩,⟨(R u107 Z2269 107),(R Z5815 u124 124),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3061,(R Z7735 u94 94),Z3061,Z3061⟩⟩,⟨⟨(R u87 Z967 87),Z4516,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1770,(R (R Z5442 u26 26) u90 90),Z1770,Z1770⟩,⟨(R u113 Z2509 113),(R Z6588 u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3339,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u87 Z979 87),(R Z4543 u124 124),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1775,Z5449,Z1775,Z1775⟩,⟨(R u113 Z2514 113),Z6606,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z188 u72 72),Z3619,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1112,Z4959,Z1112,Z1112⟩,⟨Z1962,(R (R Z5620 u26 26) u90 90),Z1962,Z1962⟩,⟨(R Z2675 u124 124),(R Z6893 u70 70),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u78 Z492 78),Z3845,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1398,(R Z5055 u124 124),Z1398,Z1398⟩,⟨(R Z2097 u72 72),Z5719,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R u87 Z2829 87),(R Z7354 u16 16),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u109 Z660 109),Z4322,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1578,(R Z5307 u124 124),Z1578,Z1578⟩,⟨(R u107 Z2277 107),Z5831,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3076,Z7742,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3437,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z1006 24),(R Z4612 u124 124),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u107 Z1828 107),Z5480,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2530 49),(R Z6765 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z244 u70 70),Z3674,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u87 Z1191 87),(R (R Z4990 u26 26) u90 90),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2017,(R (R Z5639 u26 26) u90 90),Z2017,Z2017⟩,⟨(R u113 Z2718 113),(R (R Z6962 u70 70) u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u107 Z548 107),Z3882,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1430,Z5218,Z1430,Z1430⟩,⟨Z2197,Z5743,Z2197,Z2197⟩,⟨Z2869,(R (R Z7391 u16 16) u64 64),Z2869,Z2869⟩⟩,⟨⟨Z755,(R (R Z4422 u26 26) u90 90),Z755,Z755⟩,⟨Z1608,Z5353,Z1608,Z1608⟩,⟨(R u109 Z2322 109),(R Z5861 u124 124),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u126 Z3185 126),(R Z7783 u94 94),(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3500,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1040 u88 88),(R Z4725 u124 124),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1869,Z5505,Z1869,Z1869⟩,⟨(R u49 Z2579 49),Z6801,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u87 Z345 87),Z3733,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u24 (R u8 Z1221 8) 24),Z5008,(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨Z2048,Z5664,Z2048,Z2048⟩,⟨Z2770,(R Z7058 u16 16),Z2770,Z2770⟩⟩,⟨⟨Z592,Z4092,Z592,Z592⟩,⟨Z1467,Z5252,Z1467,Z1467⟩,⟨(R u43 Z2225 43),(R Z5771 u124 124),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u113 Z2921 113),(R Z7458 u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z828 u72 72),(R (R Z4446 u26 26) u90 90),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R (R Z1648 u16 16) u64 64),Z5382,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6160,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3238,Z7834,Z3238,Z3238⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3578,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1096 24),(R (R Z4939 u26 26) u90 90),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u45 Z1898 45),(R (R Z5602 u26 26) u90 90),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2639,Z6857,Z2639,Z2639⟩⟩,⟨⟨(R u1 Z417 1),Z3793,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1306,Z5032,Z1306,Z1306⟩,⟨(R u8 Z2064 8),Z5693,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R Z2809 u23 23),(R Z7294 u16 16),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z615,Z4216,Z615,Z615⟩,⟨(R Z1513 u94 94),Z5272,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨Z2242,Z5796,Z2242,Z2242⟩,⟨(R u43 Z3009 43),(R (R Z7604 u64 64) u94 94),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z922,(R (R Z4468 u26 26) u90 90),Z922,Z922⟩,⟨Z1731,(R Z5416 u124 124),Z1731,Z1731⟩,⟨(R u49 Z2491 49),Z6426,(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3378,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z986,Z4554,Z986,Z986⟩,⟨Z1781,Z5455,Z1781,Z1781⟩,⟨(R u113 Z2518 113),(R Z6708 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z193 u72 72),Z3635,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1128,(R Z4963 u124 124),Z1128,Z1128⟩,⟨Z1967,(R (R Z5625 u26 26) u90 90),Z1967,Z1967⟩,⟨(R Z2679 u124 124),(R (R Z6919 u16 16) u70 70),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R Z509 u90 90),Z3858,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1408,Z5203,Z1408,Z1408⟩,⟨(R Z2101 u72 72),Z5724,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨(R u87 Z2833 87),(R (R Z7362 u16 16) u94 94),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u94 94),Z4328,(R (R u78 (R Z718 u70 70) 78) u94 94),(R (R u78 (R Z718 u70 70) 78) u94 94)⟩,⟨Z1585,(R (R Z5340 u26 26) u90 90),Z1585,Z1585⟩,⟨(R u45 Z2300 45),Z5838,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u45 Z3117 45),(R Z7747 u64 64),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3462,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1018,(R Z4640 u124 124),Z1018,Z1018⟩,⟨Z1840,(R Z5485 u124 124),Z1840,Z1840⟩,⟨(R u113 Z2550 113),(R Z6773 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z272 u14 14),Z3683,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R (R u87 Z1195 87) u88 88),Z4995,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2022,(R (R (R Z5644 u26 26) u90 90) u124 124),Z2022,Z2022⟩,⟨Z2734,(R (R Z6992 u70 70) u94 94),Z2734,Z2734⟩⟩,⟨⟨(R u107 Z557 107),Z3886,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1434 u26 26),(R (R Z5237 u26 26) u90 90),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R Z2204 u110 110),Z5749,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z2877,Z7405,Z2877,Z2877⟩⟩,⟨⟨Z773,(R (R Z4427 u26 26) u90 90),Z773,Z773⟩,⟨(R u87 Z1612 87),Z5363,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2326 109),(R Z5870 u124 124),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u126 (R Z3205 u110 110) 126),(R (R Z7795 u64 64) u94 94),(R u126 (R Z3205 u110 110) 126),(R u126 (R Z3205 u110 110) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3517,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1064 u23 23),Z4922,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1877,(R (R Z5589 u26 26) u90 90),Z1877,Z1877⟩,⟨(R u113 Z2602 113),Z6833,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z3756,(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨(R Z1275 u26 26),Z5016,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2052,Z5674,Z2052,Z2052⟩,⟨(R u126 Z2774 126),(R (R Z7067 u16 16) u64 64),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z602,Z4118,Z602,Z602⟩,⟨Z1472,Z5258,Z1472,Z1472⟩,⟨(R u107 Z2229 107),(R Z5776 u124 124),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u113 Z2937 113),Z7525,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4452 u26 26) u90 90),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1670,Z5391,Z1670,Z1670⟩,⟨(R Z2457 u16 16),(R (R Z6289 u16 16) u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3260,(R Z7841 u64 64),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3591,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1100,Z4943,Z1100,Z1100⟩,⟨(R u109 Z1924 109),(R (R Z5607 u26 26) u90 90),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2647,Z6864,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z440 65),Z3803,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1365,Z5037,Z1365,Z1365⟩,⟨(R u8 Z2068 8),Z5698,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R Z2813 u23 23),(R (R Z7306 u16 16) u64 64),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R u45 Z631 45),Z4240,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R Z1517 u94 94),Z5281,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u43 Z2246 43),Z5802,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u107 Z3041 107),(R Z7696 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z933 u90 90),Z4476,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1748,(R (R Z5434 u26 26) u90 90),Z1748,Z1748⟩,⟨(R u49 Z2497 49),Z6442,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3415,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z993,Z4576,Z993,Z993⟩,⟨(R u43 Z1792 43),Z5459,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2522,(R Z6725 u70 70),Z2522,Z2522⟩⟩,⟨⟨(R u1 Z200 1),Z3644,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1146 u70 70) u94 94),(R (R Z4981 u26 26) u90 90),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z1981,(R (R (R Z5629 u26 26) u90 90) u124 124),Z1981,Z1981⟩,⟨(R u49 Z2686 49),(R (R Z6926 u16 16) u70 70),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R u43 Z522 43),Z3862,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1412,(R (R Z5209 u26 26) u90 90),Z1412,Z1412⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5729 u124 124),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u24 Z2844 24),(R Z7371 u16 16),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110),Z4346,(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110),(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110)⟩,⟨Z1599,(R (R Z5344 u26 26) u90 90),Z1599,Z1599⟩,⟨(R u45 Z2308 45),Z5843,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u126 (R u109 Z3137 109) 126),Z7757,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3467,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1025,Z4680,Z1025,Z1025⟩,⟨Z1854,Z5494,Z1854,Z1854⟩,⟨(R u113 Z2554 113),Z6783,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u8 Z305 8),Z3708,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z4999 u124 124),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2029,(R (R (R Z5651 u26 26) u90 90) u124 124),Z2029,Z2029⟩,⟨Z2757,(R (R Z7000 u64 64) u70 70),Z2757,Z2757⟩⟩,⟨⟨Z573,Z4064,Z573,Z573⟩,⟨Z1447,(R (R Z5241 u26 26) u90 90),Z1447,Z1447⟩,⟨(R u43 Z2212 43),(R Z5758 u124 124),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2888 u88 88),Z7419,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u78 Z806 78),(R (R Z4431 u26 26) u90 90),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R u87 Z1616 87),Z5369,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u45 Z2331 45),Z6006,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),Z7804,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3545,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u87 Z1072 87),Z4927,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1884,(R (R Z5593 u26 26) u90 90),Z1884,Z1884⟩,⟨(R u113 Z2614 113),Z6842,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u8 Z366 8),Z3761,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1292,Z5022,Z1292,Z1292⟩,⟨(R u8 Z2056 8),Z5679,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R u126 Z2778 126),(R Z7139 u94 94),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z606,(R (R Z4201 u26 26) u90 90),Z606,Z606⟩,⟨Z1489,Z5263,Z1489,Z1489⟩,⟨(R u107 Z2234 107),Z5785,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2960,(R Z7535 u94 94),Z2960,Z2960⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4456 u26 26) u90 90),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1675 u88 88) u94 94),Z5396,(R (R Z1675 u88 88) u94 94),(R (R Z1675 u88 88) u94 94)⟩,⟨Z2479,Z6328,Z2479,Z2479⟩,⟨(R u126 Z3292 126),(R Z7850 u64 64),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3601,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1104,Z4947,Z1104,Z1104⟩,⟨Z1939,(R (R Z5611 u26 26) u90 90),Z1939,Z1939⟩,⟨Z2651,Z6871,Z2651,Z2651⟩⟩,⟨⟨Z463,Z3816,Z463,Z463⟩,⟨Z1375,Z5043,Z1375,Z1375⟩,⟨Z2078,Z5704,Z2078,Z2078⟩,⟨Z2818,(R Z7324 u16 16),Z2818,Z2818⟩⟩,⟨⟨(R u45 Z638 45),(R (R Z4264 u26 26) u90 90),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R (R Z1541 u26 26) u62 62),Z5288,(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,⟨(R u43 Z2250 43),Z5807,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z3047 u124 124),(R Z7726 u64 64),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z958 u23 23),Z4496,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1756,(R (R Z5438 u26 26) u90 90),Z1756,Z1756⟩,⟨(R u113 Z2506 113),(R Z6566 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3432,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z999,Z4592,Z999,Z999⟩,⟨(R u107 Z1815 107),Z5473,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2526 49),Z6742,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3654,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1187 87),(R (R Z4985 u26 26) u90 90),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R (R Z1994 u70 70) u110 110),(R (R Z5634 u26 26) u90 90),(R (R Z1994 u70 70) u110 110),(R (R Z1994 u70 70) u110 110)⟩,⟨Z2705,(R Z6933 u70 70),Z2705,Z2705⟩⟩,⟨⟨Z533,Z3868,Z533,Z533⟩,⟨Z1420,Z5214,Z1420,Z1420⟩,⟨Z2176,Z5738,Z2176,Z2176⟩,⟨(R u24 Z2856 24),(R Z7383 u16 16),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R Z747 u16 16),Z4354,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1604,(R (R Z5348 u26 26) u90 90),Z1604,Z1604⟩,⟨(R u45 Z2312 45),(R Z5854 u124 124),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 Z3145 109),(R Z7765 u64 64),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3493,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1035,(R Z4700 u124 124),Z1035,Z1035⟩,⟨Z1863,Z5499,Z1863,Z1863⟩,⟨(R u113 Z2558 113),Z6789,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z341,Z3718,Z341,Z341⟩,⟨(R u24 (R u8 Z1217 8) 24),Z5004,(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨Z2043,Z5658,Z2043,Z2043⟩,⟨Z2763,(R (R Z7015 u64 64) u70 70),Z2763,Z2763⟩⟩,⟨⟨(R Z588 u16 16),Z4077,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1462 u90 90) u124 124),(R (R Z5246 u26 26) u90 90),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u43 Z2221 43),(R Z5765 u124 124),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R Z2892 u88 88),Z7449,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u78 Z815 78),(R (R Z4438 u26 26) u90 90),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1625,Z5377,Z1625,Z1625⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6050 u70 70),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3234 u64 64),(R Z7822 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3555,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1082 87),Z4932,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1888,(R (R Z5598 u26 26) u90 90),Z1888,Z1888⟩,⟨Z2628,(R Z6851 u94 94),Z2628,Z2628⟩⟩,⟨⟨Z406,Z3765,Z406,Z406⟩,⟨(R Z1301 u90 90),(R Z5026 u124 124),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2060,Z5687,Z2060,Z2060⟩,⟨Z2789,(R (R Z7187 u16 16) u64 64),Z2789,Z2789⟩⟩,⟨⟨Z610,Z4206,Z610,Z610⟩,⟨Z1506,Z5268,Z1506,Z1506⟩,⟨(R u107 Z2238 107),Z5791,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 Z2989 126),(R Z7551 u64 64),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z906,(R (R (R Z4460 u26 26) u90 90) u124 124),Z906,Z906⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5409 u124 124),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R Z2483 u110 110),Z6410,(R Z2483 u110 110),(R Z2483 u110 110)⟩,Z3299⟩⟩,⟨⟨⟨Z177,Z3613,Z177,Z177⟩,⟨(R u24 Z1108 24),(R (R Z4953 u26 26) u90 90),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1956,(R (R Z5616 u26 26) u90 90),Z1956,Z1956⟩,⟨Z2666,(R Z6880 u64 64),Z2666,Z2666⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3823,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1387,(R Z5048 u124 124),Z1387,Z1387⟩,⟨Z2086,Z5712,Z2086,Z2086⟩,⟨(R u87 Z2822 87),(R (R Z7344 u16 16) u94 94),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4317 u26 26) u90 90),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1572,(R Z5300 u124 124),Z1572,Z1572⟩,⟨(R u107 Z2270 107),Z5818,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3067,(R Z7736 u94 94),Z3067,Z3067⟩⟩,⟨⟨(R u87 Z968 87),Z4532,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1771,Z5443,Z1771,Z1771⟩,⟨(R u113 Z2510 113),(R (R Z6597 u64 64) u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3341,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u87 Z980 87),(R Z4544 u124 124),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1778,Z5450,Z1778,Z1778⟩,⟨(R u113 Z2515 113),(R Z6626 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3620,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1113,Z4960,Z1113,Z1113⟩,⟨Z1964,(R (R Z5621 u26 26) u90 90),Z1964,Z1964⟩,⟨(R Z2676 u124 124),(R Z6895 u70 70),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u78 Z496 78),Z3847,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1403,(R (R Z5195 u26 26) u90 90),Z1403,Z1403⟩,⟨(R Z2098 u72 72),Z5720,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2830,(R Z7355 u16 16),Z2830,Z2830⟩⟩,⟨⟨(R u109 Z663 109),Z4324,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1579,Z5309,Z1579,Z1579⟩,⟨(R Z2294 u124 124),(R Z5832 u124 124),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R Z3077 u64 64),Z7743,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3439,Z35,Z35⟩,⟨(R u24 Z1007 24),Z4620,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u107 Z1830 107),Z5481,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2531 49),(R Z6769 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u8 Z251 8),Z3675,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u87 Z1192 87),Z4991,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2018,(R (R (R Z5640 u26 26) u90 90) u124 124),Z2018,Z2018⟩,⟨(R u113 Z2719 113),(R Z6967 u70 70),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u107 Z551 107),Z3883,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1431,(R Z5219 u124 124),Z1431,Z1431⟩,⟨Z2201,(R Z5744 u124 124),Z2201,Z2201⟩,⟨Z2871,Z7401,Z2871,Z2871⟩⟩,⟨⟨Z758,(R (R Z4424 u26 26) u90 90),Z758,Z758⟩,⟨(R u87 Z1609 87),Z5358,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 Z2323 109),(R Z5863 u124 124),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u126 Z3186 126),(R (R Z7786 u64 64) u94 94),(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3501,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R Z1041 u88 88),(R Z4727 u124 124),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1874,(R Z5507 u124 124),Z1874,Z1874⟩,⟨(R u49 Z2588 49),(R Z6805 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u87 Z346 87),Z3735,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u24 (R Z1223 u23 23) 24),(R Z5009 u124 124),(R u24 (R Z1223 u23 23) 24),(R u24 (R Z1223 u23 23) 24)⟩,⟨Z2049,Z5665,Z2049,Z2049⟩,⟨(R u126 Z2771 126),(R (R Z7059 u16 16) u94 94),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z594,Z4104,Z594,Z594⟩,⟨Z1468,Z5253,Z1468,Z1468⟩,⟨(R u107 Z2226 107),Z5773,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2928 113),(R (R Z7460 u64 64) u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4448 u26 26) u90 90),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1657,Z5386,Z1657,Z1657⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6242 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3242,(R Z7836 u64 64),Z3242,Z3242⟩⟩⟩,⟨⟨⟨Z139,Z3581,Z139,Z139⟩,⟨(R u24 Z1097 24),Z4940,(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨(R u45 Z1904 45),(R (R Z5603 u26 26) u90 90),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2642,Z6859,Z2642,Z2642⟩⟩,⟨⟨(R u1 Z420 1),Z3794,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1360,(R Z5033 u124 124),Z1360,Z1360⟩,⟨(R u8 Z2065 8),Z5694,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R Z2810 u23 23),(R (R Z7298 u16 16) u94 94),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z616,Z4224,Z616,Z616⟩,⟨(R Z1514 u94 94),Z5273,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u43 Z2243 43),Z5797,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u43 Z3011 43),(R Z7611 u64 64),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R Z930 u90 90),Z4470,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1742,(R (R Z5431 u26 26) u90 90),Z1742,Z1742⟩,⟨(R u49 Z2492 49),Z6430,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3380,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z989,Z4560,Z989,Z989⟩,⟨Z1782,Z5456,Z1782,Z1782⟩,⟨(R u113 Z2519 113),(R Z6713 u70 70),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z194,Z3637,Z194,Z194⟩,⟨(R (R (R Z1142 u70 70) u88 88) u94 94),Z4965,(R (R (R Z1142 u70 70) u88 88) u94 94),(R (R (R Z1142 u70 70) u88 88) u94 94)⟩,⟨Z1969,(R (R Z5626 u26 26) u90 90),Z1969,Z1969⟩,⟨(R Z2680 u124 124),(R (R Z6922 u16 16) u70 70),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z512,Z3859,Z512,Z512⟩,⟨Z1409,Z5204,Z1409,Z1409⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5726,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2834,(R (R Z7364 u16 16) u94 94),Z2834,Z2834⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u110 110),Z4338,(R (R u78 (R Z719 u70 70) 78) u110 110),(R (R u78 (R Z719 u70 70) 78) u110 110)⟩,⟨Z1588,(R (R Z5341 u26 26) u90 90),Z1588,Z1588⟩,⟨(R u45 Z2301 45),Z5839,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u45 Z3119 45),(R Z7753 u64 64),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3463,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1019,Z4648,Z1019,Z1019⟩,⟨Z1841,Z5487,Z1841,Z1841⟩,⟨(R u113 Z2551 113),(R Z6774 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z300,Z3684,Z300,Z300⟩,⟨(R (R u87 Z1196 87) u88 88),Z4996,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2023,(R (R Z5646 u26 26) u90 90),Z2023,Z2023⟩,⟨Z2737,(R Z6993 u70 70),Z2737,Z2737⟩⟩,⟨⟨(R u107 Z558 107),Z3970,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1435 u26 26),(R (R Z5238 u26 26) u90 90),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R Z2206 u110 110),(R Z5751 u124 124),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z2878,Z7406,Z2878,Z2878⟩⟩,⟨⟨Z774,(R (R Z4428 u26 26) u90 90),Z774,Z774⟩,⟨(R u87 Z1613 87),Z5364,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2327 109),Z5978,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u126 (R (R Z3207 u94 94) u110 110) 126),(R (R Z7796 u64 64) u94 94),(R u126 (R (R Z3207 u94 94) u110 110) 126),(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3519,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1065 u23 23),(R (R Z4924 u26 26) u90 90),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1879,(R (R Z5590 u26 26) u90 90),Z1879,Z1879⟩,⟨(R u113 Z2605 113),(R Z6838 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z3758,(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨(R Z1276 u26 26),(R Z5018 u124 124),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u8 Z2053 8),Z5675,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R u126 Z2775 126),(R Z7127 u64 64),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z603,Z4120,Z603,Z603⟩,⟨Z1473,Z5259,Z1473,Z1473⟩,⟨(R u107 Z2230 107),(R Z5780 u124 124),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2942,Z7526,Z2942,Z2942⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4453 u26 26) u90 90),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1672 u88 88) u94 94),Z5392,(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6291 u16 16) u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3261,Z7843,Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z156,Z3595,Z156,Z156⟩,⟨Z1101,Z4944,Z1101,Z1101⟩,⟨(R u109 Z1925 109),(R (R Z5608 u26 26) u90 90),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2648,(R Z6868 u64 64),Z2648,Z2648⟩⟩,⟨⟨(R u65 Z446 65),Z3810,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1369,(R Z5039 u124 124),Z1369,Z1369⟩,⟨(R u8 Z2069 8),(R Z5699 u124 124),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2815,(R Z7314 u16 16),Z2815,Z2815⟩⟩,⟨⟨(R u45 Z633 45),(R Z4242 u124 124),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1518,(R Z5282 u124 124),Z1518,Z1518⟩,⟨(R u43 Z2247 43),Z5803,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3042 107),(R (R Z7704 u64 64) u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z934 u90 90),Z4484,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1749,(R (R Z5435 u26 26) u90 90),Z1749,Z1749⟩,⟨(R u49 Z2499 49),(R Z6446 u64 64),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3417,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z994 24),(R Z4578 u124 124),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u43 Z1801 43),Z5460,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2523 49),(R (R Z6730 u64 64) u70 70),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3651,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R (R Z1147 u70 70) u88 88) u94 94),(R (R Z4982 u26 26) u90 90),(R (R (R Z1147 u70 70) u88 88) u94 94),(R (R (R Z1147 u70 70) u88 88) u94 94)⟩,⟨(R Z1990 u110 110),(R (R Z5631 u26 26) u90 90),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R u49 Z2688 49),(R (R Z6928 u16 16) u70 70),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u43 Z525 43),Z3863,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1413,Z5210,Z1413,Z1413⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5731,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u24 Z2847 24),(R (R Z7376 u16 16) u64 64),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110),Z4348,(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110),(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110)⟩,⟨(R u87 Z1600 87),(R (R Z5345 u26 26) u90 90),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 Z2309 45),Z5846,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R Z7758 u64 64),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3488,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1029,(R Z4684 u124 124),Z1029,Z1029⟩,⟨Z1858,Z5495,Z1858,Z1858⟩,⟨(R u113 Z2555 113),(R Z6784 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u8 Z307 8),Z3710,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨(R u24 (R u8 Z1213 8) 24),Z5001,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z2032,Z5653,Z2032,Z2032⟩,⟨(R Z2759 u62 62),(R (R Z7003 u70 70) u94 94),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z579,(R (R Z4070 u26 26) u90 90),Z579,Z579⟩,⟨Z1456,(R (R Z5242 u26 26) u90 90),Z1456,Z1456⟩,⟨(R u43 Z2213 43),Z5760,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2889 u88 88),(R Z7422 u64 64),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u78 Z807 78),(R (R Z4432 u26 26) u90 90),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1617,(R Z5370 u124 124),Z1617,Z1617⟩,⟨(R u45 Z2334 45),Z6007,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3211,(R Z7807 u64 64),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3546,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1076,Z4928,Z1076,Z1076⟩,⟨Z1885,(R (R Z5594 u26 26) u90 90),Z1885,Z1885⟩,⟨(R u113 Z2616 113),Z6843,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z3762,(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨Z1293,Z5023,Z1293,Z1293⟩,⟨Z2057,Z5682,Z2057,Z2057⟩,⟨(R u126 Z2780 126),(R (R Z7144 u64 64) u94 94),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z607,(R (R Z4202 u26 26) u90 90),Z607,Z607⟩,⟨Z1490,Z5264,Z1490,Z1490⟩,⟨(R u107 Z2235 107),(R Z5787 u124 124),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R Z2971 u26 26) u62 62),(R Z7537 u94 94),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨Z883,(R (R (R Z4457 u26 26) u90 90) u124 124),Z883,Z883⟩,⟨(R (R Z1677 u88 88) u94 94),(R Z5400 u124 124),(R (R Z1677 u88 88) u94 94),(R (R Z1677 u88 88) u94 94)⟩,⟨Z2480,Z6336,Z2480,Z2480⟩,(R u126 Z3293 126)⟩⟩,⟨⟨⟨Z161,Z3602,Z161,Z161⟩,⟨Z1105,Z4948,Z1105,Z1105⟩,⟨Z1943,(R (R Z5612 u26 26) u90 90),Z1943,Z1943⟩,⟨Z2660,Z6872,Z2660,Z2660⟩⟩,⟨⟨Z474,Z3817,Z474,Z474⟩,⟨Z1383,(R Z5044 u124 124),Z1383,Z1383⟩,⟨Z2080,(R Z5706 u124 124),Z2080,Z2080⟩,⟨Z2819,(R Z7326 u16 16),Z2819,Z2819⟩⟩,⟨⟨(R Z639 u14 14),Z4292,(R Z639 u14 14),(R Z639 u14 14)⟩,⟨(R (R (R Z1542 u14 14) u26 26) u62 62),(R Z5289 u124 124),(R (R (R Z1542 u14 14) u26 26) u62 62),(R (R (R Z1542 u14 14) u26 26) u62 62)⟩,⟨(R u43 Z2251 43),(R Z5811 u124 124),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3054,(R Z7731 u64 64),Z3054,Z3054⟩⟩,⟨⟨(R Z959 u23 23),(R Z4504 u124 124),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1768,(R (R Z5439 u26 26) u90 90),Z1768,Z1768⟩,⟨(R u113 Z2507 113),(R Z6578 u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3433,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z1000 24),Z4600,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u107 Z1818 107),Z5474,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2527 49),(R Z6747 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3656,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1188 87),(R (R Z4986 u26 26) u90 90),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R (R Z1995 u70 70) u110 110),(R (R (R Z5635 u26 26) u90 90) u124 124),(R (R Z1995 u70 70) u110 110),(R (R Z1995 u70 70) u110 110)⟩,⟨(R u113 Z2708 113),(R (R Z6937 u70 70) u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u107 Z542 107),Z3875,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1421,Z5215,Z1421,Z1421⟩,⟨Z2177,Z5739,Z2177,Z2177⟩,⟨(R u24 Z2859 24),(R Z7384 u16 16),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4358 u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1605,(R (R (R Z5349 u26 26) u90 90) u124 124),Z1605,Z1605⟩,⟨(R u109 Z2319 109),Z5856,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 Z3147 109),(R Z7772 u94 94),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3495,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1036 u88 88),Z4708,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1864,(R Z5500 u124 124),Z1864,Z1864⟩,⟨Z2575,(R Z6792 u64 64),Z2575,Z2575⟩⟩,⟨⟨(R u87 Z342 87),Z3719,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u24 (R u8 Z1218 8) 24),Z5005,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z2044,Z5659,Z2044,Z2044⟩,⟨Z2764,(R (R Z7026 u64 64) u70 70),Z2764,Z2764⟩⟩,⟨⟨Z589,Z4079,Z589,Z589⟩,⟨(R (R Z1463 u90 90) u124 124),Z5247,(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u43 Z2222 43),Z5767,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2893,(R Z7452 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u78 Z816 78),(R (R Z4440 u26 26) u90 90),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R u24 Z1627 24),Z5378,(R u24 Z1627 24),(R u24 Z1627 24)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6068 u70 70) u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3235 u64 64),(R Z7826 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3557,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u87 Z1083 87),Z4933,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1889,(R (R Z5599 u26 26) u90 90),Z1889,Z1889⟩,⟨Z2633,(R Z6852 u94 94),Z2633,Z2633⟩⟩,⟨⟨(R u1 Z408 1),Z3767,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1302 u90 90),Z5028,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2061,Z5688,Z2061,Z2061⟩,⟨Z2795,(R Z7256 u64 64),Z2795,Z2795⟩⟩,⟨⟨Z612,Z4208,Z612,Z612⟩,⟨Z1507,Z5269,Z1507,Z1507⟩,⟨(R u107 Z2239 107),Z5792,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z7587 u64 64),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R Z907 u26 26),(R (R Z4465 u26 26) u90 90),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5411,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2484 u110 110),(R Z6414 u94 94),(R Z2484 u110 110),(R Z2484 u110 110)⟩,Z3300⟩⟩,⟨⟨⟨Z181,Z3614,Z181,Z181⟩,⟨(R u24 Z1109 24),Z4954,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z1959,(R (R Z5617 u26 26) u90 90),Z1959,Z1959⟩,⟨Z2667,(R (R Z6885 u16 16) u70 70),Z2667,Z2667⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3825,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1388,Z5050,Z1388,Z1388⟩,⟨Z2087,Z5713,Z2087,Z2087⟩,⟨(R u87 Z2823 87),(R Z7345 u16 16),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4318 u26 26) u90 90),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1573,Z5303,Z1573,Z1573⟩,⟨(R u107 Z2272 107),Z5819,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3073 u64 64),(R Z7737 u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u87 Z969 87),Z4536,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1772,Z5446,Z1772,Z1772⟩,⟨(R u113 Z2511 113),(R (R Z6598 u64 64) u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3372,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u87 Z981 87),Z4550,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1779,(R Z5451 u124 124),Z1779,Z1779⟩,⟨(R u113 Z2516 113),(R Z6650 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3632,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1114,Z4961,Z1114,Z1114⟩,⟨Z1965,(R (R (R Z5622 u26 26) u90 90) u124 124),Z1965,Z1965⟩,⟨Z2677,(R (R Z6900 u64 64) u70 70),Z2677,Z2677⟩⟩,⟨⟨(R u78 Z498 78),Z3848,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1404,Z5198,Z1404,Z1404⟩,⟨(R Z2099 u72 72),Z5721,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R u87 Z2831 87),(R Z7356 u16 16),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u109 Z664 109),Z4325,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1582,(R Z5311 u124 124),Z1582,Z1582⟩,⟨(R u45 Z2297 45),Z5834,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3078 u64 64),Z7744,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3445,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1008 24),Z4628,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1833,Z5483,Z1833,Z1833⟩,⟨(R u49 Z2532 49),(R Z6771 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u8 Z260 8),Z3680,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R u87 Z1193 87),Z4992,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2020,(R (R Z5642 u26 26) u90 90),Z2020,Z2020⟩,⟨(R u113 Z2720 113),(R (R Z6970 u64 64) u70 70),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u107 Z554 107),Z3884,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1432,(R (R Z5235 u26 26) u90 90),Z1432,Z1432⟩,⟨(R Z2202 u110 110),Z5746,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z2872,(R Z7402 u94 94),Z2872,Z2872⟩⟩,⟨⟨Z764,(R (R Z4425 u26 26) u90 90),Z764,Z764⟩,⟨Z1610,(R Z5360 u124 124),Z1610,Z1610⟩,⟨(R u109 Z2324 109),Z5865,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u126 Z3189 126),(R (R Z7790 u64 64) u94 94),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩⟩,⟨⟨⟨Z88,Z3505,Z88,Z88⟩,⟨Z1042,(R Z4728 u124 124),Z1042,Z1042⟩,⟨Z1875,(R (R Z5587 u26 26) u90 90),Z1875,Z1875⟩,⟨(R u49 Z2590 49),Z6812,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z348 u72 72),Z3739,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1254,Z5011,Z1254,Z1254⟩,⟨Z2050,(R Z5669 u124 124),Z2050,Z2050⟩,⟨Z2772,(R Z7062 u16 16),Z2772,Z2772⟩⟩,⟨⟨Z596,Z4108,Z596,Z596⟩,⟨Z1470,(R Z5255 u124 124),Z1470,Z1470⟩,⟨(R u107 Z2227 107),Z5774,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u113 Z2930 113),Z7464,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4450 u26 26) u90 90),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1658,(R Z5387 u124 124),Z1658,Z1658⟩,⟨Z2435,(R Z6270 u16 16),Z2435,Z2435⟩,⟨Z3246,Z7837,Z3246,Z3246⟩⟩⟩,⟨⟨⟨Z141,Z3582,Z141,Z141⟩,⟨(R u24 Z1098 24),Z4941,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u45 Z1905 45),(R (R Z5604 u26 26) u90 90),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2645,(R Z6862 u64 64),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z434 65),Z3795,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1361,Z5035,Z1361,Z1361⟩,⟨Z2066,(R Z5695 u124 124),Z2066,Z2066⟩,⟨(R Z2811 u23 23),(R Z7301 u16 16),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨Z617,Z4232,Z617,Z617⟩,⟨(R Z1515 u94 94),(R Z5274 u124 124),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u43 Z2244 43),Z5798,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u43 Z3018 43),(R Z7622 u64 64),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z931 u90 90),Z4472,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1744,(R (R Z5432 u26 26) u90 90),Z1744,Z1744⟩,⟨(R u49 Z2495 49),Z6434,(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3399,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z990 24),Z4568,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1784,Z5457,Z1784,Z1784⟩,⟨(R u113 Z2520 113),(R (R Z6715 u16 16) u70 70),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3639,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1143 u88 88) u94 94),(R (R Z4979 u26 26) u90 90),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z1970,(R (R Z5627 u26 26) u90 90),Z1970,Z1970⟩,⟨Z2681,(R (R (R Z6923 u16 16) u70 70) u94 94),Z2681,Z2681⟩⟩,⟨⟨(R u43 Z519 43),Z3860,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1410,(R Z5205 u124 124),Z1410,Z1410⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5727,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2840,(R (R Z7366 u16 16) u94 94),Z2840,Z2840⟩⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),Z4340,(R (R (R u78 Z720 78) u94 94) u110 110),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨Z1591,(R (R Z5342 u26 26) u90 90),Z1591,Z1591⟩,⟨(R u45 Z2306 45),(R Z5840 u124 124),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u45 Z3121 45),Z7754,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3464,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1023,(R Z4662 u124 124),Z1023,Z1023⟩,⟨Z1849,Z5489,Z1849,Z1849⟩,⟨(R u113 Z2552 113),(R (R Z6778 u16 16) u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u8 Z302 8),Z3688,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R (R u87 Z1197 87) u88 88),Z4997,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2025,(R (R (R Z5647 u26 26) u90 90) u124 124),Z2025,Z2025⟩,⟨Z2750,(R Z6995 u70 70),Z2750,Z2750⟩⟩,⟨⟨Z559,Z4056,Z559,Z559⟩,⟨Z1444,(R (R Z5239 u26 26) u90 90),Z1444,Z1444⟩,⟨(R u43 Z2210 43),Z5754,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2880,(R Z7410 u64 64),Z2880,Z2880⟩⟩,⟨⟨Z776,(R (R Z4429 u26 26) u90 90),Z776,Z776⟩,⟨Z1614,Z5365,Z1614,Z1614⟩,⟨(R (R u109 Z2328 109) u110 110),Z5997,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨(R u126 (R (R Z3208 u94 94) u110 110) 126),(R Z7802 u64 64),(R u126 (R (R Z3208 u94 94) u110 110) 126),(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3521,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u87 Z1070 87),Z4925,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1880,(R (R Z5591 u26 26) u90 90),Z1880,Z1880⟩,⟨(R u113 Z2612 113),Z6840,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z3759,(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨(R Z1278 u26 26),Z5020,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2054,Z5676,Z2054,Z2054⟩,⟨Z2776,Z7131,Z2776,Z2776⟩⟩,⟨⟨Z604,Z4194,Z604,Z604⟩,⟨Z1477,Z5260,Z1477,Z1477⟩,⟨(R u107 Z2232 107),Z5782,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2946,(R Z7530 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4454 u26 26) u90 90),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1673 u88 88) u94 94),Z5393,(R (R Z1673 u88 88) u94 94),(R (R Z1673 u88 88) u94 94)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6298,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3262,(R Z7845 u64 64),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3598,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1102,Z4945,Z1102,Z1102⟩,⟨(R u109 Z1930 109),(R (R Z5609 u26 26) u90 90),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2649,Z6869,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z449 65),Z3811,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1371,Z5041,Z1371,Z1371⟩,⟨Z2076,Z5701,Z2076,Z2076⟩,⟨Z2816,(R Z7321 u16 16),Z2816,Z2816⟩⟩,⟨⟨(R u45 Z634 45),(R Z4244 u124 124),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1521,Z5284,Z1521,Z1521⟩,⟨(R u43 Z2248 43),(R Z5804 u124 124),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u107 Z3044 107),(R Z7711 u64 64),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z936,Z4485,Z936,Z936⟩,⟨Z1754,(R (R Z5436 u26 26) u90 90),Z1754,Z1754⟩,⟨(R u49 Z2502 49),(R Z6530 u64 64),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3418,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z995 24),(R Z4580 u124 124),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u43 Z1802 43),(R Z5461 u124 124),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2524 49),(R Z6732 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3652,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1185 87),(R (R Z4983 u26 26) u90 90),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R (R Z1991 u70 70) u110 110),(R (R Z5632 u26 26) u90 90),(R (R Z1991 u70 70) u110 110),(R (R Z1991 u70 70) u110 110)⟩,⟨(R u49 Z2692 49),(R (R (R Z6931 u16 16) u64 64) u70 70),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R u43 Z530 43),Z3864,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1418,Z5211,Z1418,Z1418⟩,⟨Z2155,Z5733,Z2155,Z2155⟩,⟨(R u24 Z2850 24),(R Z7377 u16 16),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z724,Z4350,Z724,Z724⟩,⟨Z1602,(R (R Z5346 u26 26) u90 90),Z1602,Z1602⟩,⟨(R u45 Z2310 45),(R Z5847 u124 124),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u126 (R u109 Z3141 109) 126),Z7759,(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3489,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1030,Z4692,Z1030,Z1030⟩,⟨Z1859,(R Z5496 u124 124),Z1859,Z1859⟩,⟨(R u113 Z2556 113),Z6787,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u8 Z309 8),Z3712,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u24 (R u8 Z1215 8) 24),Z5002,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z2035,Z5655,Z2035,Z2035⟩,⟨(R Z2760 u62 62),(R (R Z7005 u70 70) u94 94),(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4072 u26 26) u90 90),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1460 u90 90),(R (R Z5243 u26 26) u90 90),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u43 Z2214 43),Z5763,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2890 u88 88),Z7447,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z810,(R (R Z4434 u26 26) u90 90),Z810,Z810⟩,⟨(R u87 Z1618 87),Z5372,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6008,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3226,(R Z7811 u64 64),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3551,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1077,Z4929,Z1077,Z1077⟩,⟨Z1886,(R (R (R Z5595 u26 26) u90 90) u124 124),Z1886,Z1886⟩,⟨(R u113 Z2617 113),(R Z6847 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z3763,(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨Z1296,Z5024,Z1296,Z1296⟩,⟨(R u8 Z2058 8),(R Z5684 u124 124),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2783,(R Z7151 u64 64),Z2783,Z2783⟩⟩,⟨⟨Z608,(R (R Z4203 u26 26) u90 90),Z608,Z608⟩,⟨Z1492,(R Z5265 u124 124),Z1492,Z1492⟩,⟨(R u107 Z2236 107),Z5789,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R Z2972 u26 26) u62 62),(R (R Z7538 u64 64) u94 94),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨(R Z904 u26 26),(R (R (R Z4458 u26 26) u90 90) u124 124),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1678,Z5402,Z1678,Z1678⟩,⟨Z2481,Z6350,Z2481,Z2481⟩,(R u126 Z3294 126)⟩⟩,⟨⟨⟨Z175,Z3603,Z175,Z175⟩,⟨(R u24 Z1106 24),(R Z4949 u124 124),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1949,(R (R Z5613 u26 26) u90 90),Z1949,Z1949⟩,⟨Z2661,(R Z6873 u64 64),Z2661,Z2661⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3818,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1384,Z5046,Z1384,Z1384⟩,⟨Z2081,Z5708,Z2081,Z2081⟩,⟨(R u87 Z2820 87),(R Z7328 u16 16),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4296,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R (R (R Z1544 u14 14) u26 26) u62 62),Z5291,(R (R (R Z1544 u14 14) u26 26) u62 62),(R (R (R Z1544 u14 14) u26 26) u62 62)⟩,⟨(R u43 Z2252 43),Z5813,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3056,(R Z7733 u94 94),Z3056,Z3056⟩⟩,⟨⟨Z960,Z4512,Z960,Z960⟩,⟨Z1769,(R (R (R Z5440 u26 26) u90 90) u124 124),Z1769,Z1769⟩,⟨(R u113 Z2508 113),(R Z6580 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3434,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z1001 24),Z4601,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u107 Z1819 107),Z5476,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2528 49),Z6758,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3671,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1189 87),(R (R Z4987 u26 26) u90 90),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1996,(R (R Z5637 u26 26) u90 90),Z1996,Z1996⟩,⟨(R u113 Z2713 113),(R Z6942 u70 70),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u107 Z545 107),Z3880,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1422,Z5216,Z1422,Z1422⟩,⟨Z2178,(R Z5740 u124 124),Z2178,Z2178⟩,⟨(R Z2861 u64 64),(R Z7385 u16 16),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4360 u124 124),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u87 Z1606 87),(R (R Z5351 u26 26) u90 90),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2320 109),(R Z5857 u124 124),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 Z3150 109),(R (R Z7775 u64 64) u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3496,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1037 u88 88),(R Z4712 u124 124),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1866,Z5502,Z1866,Z1866⟩,⟨(R u49 Z2576 49),Z6796,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u87 Z343 87),Z3722,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u24 Z1219 24),Z5006,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2046,(R Z5660 u124 124),Z2046,Z2046⟩,⟨(R u126 Z2768 126),(R (R Z7033 u64 64) u70 70),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R Z590 u16 16),Z4082,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1465 u90 90) u124 124),Z5248,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u43 Z2223 43),Z5768,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u49 Z2898 49),(R Z7453 u94 94),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u78 Z819 78),(R (R Z4442 u26 26) u90 90),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R u24 Z1630 24),(R Z5379 u124 124),(R u24 Z1630 24),(R u24 Z1630 24)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6078 u70 70),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3236 u64 64),(R Z7829 u64 64),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3572,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1093,(R Z4934 u124 124),Z1093,Z1093⟩,⟨Z1890,(R (R Z5600 u26 26) u90 90),Z1890,Z1890⟩,⟨Z2636,(R (R Z6855 u64 64) u94 94),Z2636,Z2636⟩⟩,⟨⟨(R u1 Z411 1),Z3769,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1304 u90 90),Z5029,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u8 Z2062 8),(R Z5690 u124 124),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2801,(R (R Z7264 u64 64) u94 94),Z2801,Z2801⟩⟩,⟨⟨Z613,Z4212,Z613,Z613⟩,⟨Z1509,Z5270,Z1509,Z1509⟩,⟨(R u107 Z2240 107),(R Z5793 u124 124),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2999,(R Z7596 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R Z908 u26 26),(R (R Z4466 u26 26) u90 90),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5412 u124 124),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2485 u110 110),Z6418,(R Z2485 u110 110),(R Z2485 u110 110)⟩,(R u126 Z3304 126)⟩⟩,⟨⟨⟨Z183,Z3616,Z183,Z183⟩,⟨(R u24 Z1110 24),Z4955,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨Z1960,(R (R Z5618 u26 26) u90 90),Z1960,Z1960⟩,⟨Z2670,(R Z6891 u70 70),Z2670,Z2670⟩⟩,⟨⟨(R u78 Z486 78),Z3826,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1391,(R Z5051 u124 124),Z1391,Z1391⟩,⟨Z2089,(R Z5714 u124 124),Z2089,Z2089⟩,⟨Z2827,(R (R Z7352 u16 16) u64 64),Z2827,Z2827⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4319 u26 26) u90 90),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1575,(R Z5304 u124 124),Z1575,Z1575⟩,⟨(R u107 Z2273 107),Z5822,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3074 u64 64),(R (R Z7740 u64 64) u94 94),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z970,Z4540,Z970,Z970⟩,⟨Z1773,Z5447,Z1773,Z1773⟩,⟨(R u113 Z2512 113),(R (R Z6599 u64 64) u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3335⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31452 ok31452)
