import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s32068 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260711) (lf 103366038880306) (lf 57349)) (node (lf 999886538786652302) (lf 9371954874934276915216) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 11585104750433446281242) (lf 1008906378532012078) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 6241820749) (lf 950362886474530852) (lf 6241820749) (lf 6241820749))) (node (node (lf 40133852209157) (lf 3490127) (lf 7674692304856976687146) (lf 40133852209157)) (node (lf 1400875) (lf 9371810764144247308312) (lf 1400875) (lf 1400875)) (node (lf 13893165191) (lf 8265006136212335362102) (lf 13893165191) (lf 13893165191)) (node (lf 1892551) (lf 1062965523153518652) (lf 1892551) (lf 1892551))) (node (node (lf 918828891648401540) (lf 107215269134364) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 25841409253391) (lf 918839882200645660) (lf 25841409253391) (lf 25841409253391)) (node (lf 1712209) (lf 113263388508236) (lf 1712209) (lf 1712209)) (node (lf 892977) (lf 91268860657676) (lf 892977) (lf 892977))) (node (node (lf 83417800140907063963435012) (lf 1144037463741677664) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 64325255864357) (lf 900812289283047464) (lf 64325255864357) (lf 64325255864357)) (node (lf 103367511432038938879508502) (lf 1071972719187050508) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 991297) (lf 8707709957593427836942) (lf 991297) (lf 991297)))) (node (node (node (lf 1335435) (lf 3260721) (lf 130857722298476) (lf 1335435)) (node (lf 95119098552453) (lf 711652307900809240) (lf 95119098552453) (lf 95119098552453)) (node (lf 11658630518499183001628) (lf 1117004865827602478) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 12986944728738600517712) (lf 950367284655325222) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 92919001325701) (lf 3473755) (lf 8707746005082144538672) (lf 92919001325701)) (node (lf 33538124898341) (lf 864777994168942620) (lf 33538124898341) (lf 33538124898341)) (node (lf 1663051) (lf 900825483422728250) (lf 1663051) (lf 1663051)) (node (lf 136354878521512) (lf 1099008065611399276) (lf 136354878521512) (lf 136354878521512))) (node (node (lf 927820697673220230) (lf 100066497314862) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 3288719377) (lf 1117015860944044060) (lf 3288719377) (lf 3288719377)) (node (lf 6510223433) (lf 139654620758136) (lf 6510223433) (lf 6510223433)) (node (lf 13724918087124272316468) (lf 7674584201973245181964) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 3691192343) (lf 9663905808) (lf 3691192343) (lf 3691192343)) (node (lf 846776247694688404) (lf 864783491727310888) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1777753) (lf 950362884998135822) (lf 1777753) (lf 1777753)) (node (lf 3211529) (lf 6936723450620822208532) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9463472261) (lf 3391803) (lf 801730897383931940) (lf 9463472261)) (node (lf 88859811120682653817520134) (lf 94568200896536) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 35738222010417) (lf 17046683694) (lf 35738222010417) (lf 35738222010417)) (node (lf 1925351) (lf 950362887279837232) (lf 1925351) (lf 1925351))) (node (node (lf 9597722763) (lf 3342701) (lf 8707746011679214305340) (lf 9597722763)) (node (lf 90673421238059478307651596) (lf 94561892663324) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100344827939109294114897932) (lf 17046683706) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1941613) (lf 93467615510536) (lf 1941613) (lf 1941613))) (node (node (lf 10035389090457605750796) (lf 12080930868) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 105564995944592) (lf 6715425577628246376478) (lf 105564995944592) (lf 105564995944592)) (node (lf 1008921229322190992) (lf 1004400582565707784) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023543) (lf 846753699786588172) (lf 2023543) (lf 2023543))) (node (node (lf 10330573028832560988168) (lf 94567664025616) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 16577388723) (lf 136350717116456) (lf 16577388723) (lf 16577388723)) (node (lf 16711950553) (lf 950373880517230612) (lf 16711950553) (lf 16711950553)) (node (lf 3178773) (lf 93469494558756) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4764852231) (lf 3260741) (lf 792724797640802342) (lf 4764852231)) (node (lf 31339370061861) (lf 9150404799263056248856) (lf 31339370061861) (lf 31339370061861)) (node (lf 117111747322053) (lf 109963242962996) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564517) (lf 936846585403932722) (lf 7852564517) (lf 7852564517))) (node (node (lf 80999653353768227677749252) (lf 3408255) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915460010125) (lf 918833285130780700) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854109071898083468) (lf 139650862661696) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449731119) (lf 846751500763332616) (lf 7449731119) (lf 7449731119))) (node (node (lf 936845489248239752) (lf 12886237248) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1089971177395601554) (lf 109961766567966) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 102762974726248130400632852) (lf 14966423564) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905708437720) (lf 130851414065166) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 15944730714125) (lf 918813493921529872) (lf 15944730714125) (lf 15944730714125)) (node (lf 66524816023605) (lf 9371864818334892130348) (lf 66524816023605) (lf 66524816023605)) (node (lf 2056413) (lf 14966816828) (lf 2056413) (lf 2056413)) (node (lf 3522845) (lf 97867943788586) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 155659) (lf 3195179) (lf 13153894456) (lf 155659)) (node (lf 417827) (lf 756688302966538264) (lf 417827) (lf 417827)) (node (lf 35738222026805) (lf 116553870164014) (lf 35738222026805) (lf 35738222026805)) (node (lf 15101305037) (lf 1062965521542905892) (lf 15101305037) (lf 15101305037))) (node (node (lf 40134926082057) (lf 3424597) (lf 6936777509209513541680) (lf 40134926082057)) (node (lf 90068884478223274941366282) (lf 9150503878454858579992) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12101460473106039095364) (lf 109963377180726) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16577781927) (lf 1098994320172548156) (lf 16577781927) (lf 16577781927))) (node (node (lf 43433863553039) (lf 1597468) (lf 43433863553039) (lf 43433863553039)) (node (lf 11142049619144025096206) (lf 1116998268757737500) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 44535523155985) (lf 139651667968076) (lf 44535523155985) (lf 44535523155985)) (node (lf 1990771) (lf 9395699724) (lf 1990771) (lf 1990771))) (node (node (lf 117110136283283) (lf 684626310076760080) (lf 117110136283283) (lf 117110136283283)) (node (lf 64325524299797) (lf 1116985074618056744) (lf 64325524299797) (lf 64325524299797)) (node (lf 2023641) (lf 950340894765252622) (lf 2023641) (lf 2023641)) (node (lf 3195139) (lf 96766955749396) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7158066364012550996100) (lf 3277107) (lf 7674593222366639472676) (lf 7158066364012550996100)) (node (lf 99517413499013) (lf 9150296712871999160344) (lf 99517413499013) (lf 99517413499013)) (node (lf 12685050028) (lf 1117005965339246638) (lf 12685050028) (lf 12685050028)) (node (lf 123709958095056) (lf 1071972720931880998) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 110512261177481) (lf 3440993) (lf 1071954575231483954) (lf 110512261177481)) (node (lf 59927477723179) (lf 92362064068636) (lf 59927477723179) (lf 59927477723179)) (node (lf 13758980235) (lf 12885426234) (lf 13758980235) (lf 13758980235)) (node (lf 7315742763) (lf 6051162634893771505672) (lf 7315742763) (lf 7315742763))) (node (node (lf 1187857) (lf 109962102112302) (lf 1187857) (lf 1187857)) (node (lf 3288702993) (lf 756691601904173086) (lf 3288702993) (lf 3288702993)) (node (lf 114912858317001) (lf 950337595827666952) (lf 114912858317001) (lf 114912858317001)) (node (lf 136905641320661) (lf 6936723446222775697420) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10268893319) (lf 7379409277394614468624) (lf 10268893319) (lf 10268893319)) (node (lf 1098981675319459988) (lf 8265006128515753967656) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 5973385241) (lf 1071972719321268238) (lf 5973385241) (lf 5973385241)) (node (lf 3178765) (lf 7231916391796985692180) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10000375941) (lf 3178813) (lf 846766893926121508) (lf 10000375941)) (node (lf 819747502366670982) (lf 10200924184) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 12953559217) (lf 9150404814656219037748) (lf 12953559217) (lf 12953559217)) (node (lf 1990891) (lf 950373882396278832) (lf 1990891) (lf 1990891))) (node (node (lf 10403045515) (lf 3228021) (lf 8781713131959281877052) (lf 10403045515)) (node (lf 130304007577771) (lf 954857684640038940) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912724033677) (lf 109964048269376) (lf 114912724033677) (lf 114912724033677)) (node (lf 130307900154029) (lf 103363220307976) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 97316511015053) (lf 1144021519950659638) (lf 97316511015053) (lf 97316511015053)) (node (lf 32439284441139) (lf 98966650126366) (lf 32439284441139) (lf 32439284441139)) (node (lf 696403) (lf 1004406080123928584) (lf 696403) (lf 696403)) (node (lf 17114800375) (lf 8707709956493916209164) (lf 17114800375) (lf 17114800375))) (node (node (lf 972861642219094152) (lf 900799095143514128) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35737953558581) (lf 11543101484) (lf 35737953558581) (lf 35737953558581)) (node (lf 16711884953) (lf 1098994317488193556) (lf 16711884953) (lf 16711884953)) (node (lf 3326229) (lf 103365099356196) (lf 3326229) (lf 3326229)))) (node (node (node (lf 10134610055) (lf 3408201) (lf 6936777503711955402790) (lf 10134610055)) (node (lf 10920724719606218145828) (lf 900803493190123544) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 125908377247941) (lf 9150593965840568942644) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876165) (lf 116011093688376) (lf 1876165) (lf 1876165))) (node (node (lf 95117487743115) (lf 1597475) (lf 95117487743115) (lf 95117487743115)) (node (lf 6936768500368374268044) (lf 1144013269854748700) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100948774286038799349235726) (lf 112163608428616) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139654017663206) (lf 8707709954294892953608) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 10134659219) (lf 13423370312) (lf 10134659219) (lf 10134659219)) (node (lf 31339638579221) (lf 9150512888952648220702) (lf 31339638579221) (lf 31339638579221)) (node (lf 8117540287063797563540) (lf 1004396184787566604) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17114816747) (lf 6936714440123032567822) (lf 17114816747) (lf 17114816747))) (node (node (lf 10478164980977407000588) (lf 7600923328666862616592) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 35737953443865) (lf 123156845821996) (lf 35737953443865) (lf 35737953443865)) (node (lf 2056415) (lf 15839518828) (lf 2056415) (lf 2056415)) (node (lf 3473695) (lf 114360618450986) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1204357) (lf 3326251) (lf 107764756545596) (lf 1204357)) (node (lf 1466531) (lf 83566776254488) (lf 1466531) (lf 1466531)) (node (lf 33539064504349) (lf 1008911876090232878) (lf 33539064504349) (lf 33539064504349)) (node (lf 778319) (lf 1004396186532397094) (lf 778319) (lf 778319))) (node (node (lf 79791760605869319544422404) (lf 3359063) (lf 846773490995888176) (lf 79791760605869319544422404)) (node (lf 1053936882281627786) (lf 116558433779736) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14027399367) (lf 9371864823832450269238) (lf 14027399367) (lf 14027399367)) (node (lf 15503794345) (lf 1071972722945146948) (lf 15503794345) (lf 15503794345))) (node (node (lf 113809185431691) (lf 13087522846) (lf 113809185431691) (lf 113809185431691)) (node (lf 26941189365801) (lf 1144024264971190300) (lf 26941189365801) (lf 26941189365801)) (node (lf 6510223439) (lf 136353267253326) (lf 6510223439) (lf 6510223439)) (node (lf 16443662515) (lf 130851279847436) (lf 16443662515) (lf 16443662515))) (node (node (lf 117110136283269) (lf 83572547584016) (lf 117110136283269) (lf 117110136283269)) (node (lf 134702859460787) (lf 7084360464600666636328) (lf 134702859460787) (lf 134702859460787)) (node (lf 1728663) (lf 1004392886386851854) (lf 1728663) (lf 1728663)) (node (lf 3285391) (lf 114359142055956) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483101701) (lf 3506485) (lf 6936741473815424745508) (lf 2483101701)) (node (lf 8412490009117514285188) (lf 7084306412609045069848) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114341535) (lf 1117009263874179118) (lf 17114341535) (lf 17114341535)) (node (lf 942183) (lf 122606955462698) (lf 942183) (lf 942183))) (node (node (lf 7379454313395251101828) (lf 3162467) (lf 9002857882564526833714) (lf 7379454313395251101828)) (node (lf 59926672416805) (lf 864783491727163420) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928820162629) (lf 13690830906) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726091) (lf 78074452492296) (lf 15906726091) (lf 15906726091))) (node (node (lf 26939175854089) (lf 116559171977262) (lf 26939175854089) (lf 26939175854089)) (node (lf 4362477585) (lf 94568603549726) (lf 4362477585) (lf 4362477585)) (node (lf 114912858284177) (lf 14966390792) (lf 114912858284177) (lf 114912858284177)) (node (lf 136905641074869) (lf 765688906225369100) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 12282224791) (lf 756683905322778640) (lf 12282224791) (lf 12282224791)) (node (lf 31339772698647) (lf 109962437656616) (lf 31339772698647) (lf 31339772698647)) (node (lf 8120901705) (lf 950349691261059092) (lf 8120901705) (lf 8120901705)) (node (lf 3326221) (lf 8707664924895688933396) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13221666949) (lf 3375425) (lf 7674692301558441803812) (lf 13221666949)) (node (lf 1035927981061849222) (lf 9150395792063801491480) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1614019) (lf 900818886352912436) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 1071979318672736304) (lf 1990819) (lf 1990819))) (node (node (lf 7453250302387237781643) (lf 3252619) (lf 8781713142954398154832) (lf 7453250302387237781643)) (node (lf 103915460059277) (lf 105557411610652) (lf 103915460059277) (lf 103915460059277)) (node (lf 130306960629957) (lf 7822347334334842257472) (lf 130306960629957) (lf 130306960629957)) (node (lf 1067481769849749676) (lf 6272631650169745866760) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 114910844559503) (lf 918841539252813888) (lf 114910844559503) (lf 114910844559503)) (node (lf 92487031319406406334308386) (lf 1116979577060016158) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1990867) (lf 1062972116733624328) (lf 1990867) (lf 1990867)) (node (lf 17114783975) (lf 8781532961585907662860) (lf 17114783975) (lf 17114783975))) (node (node (lf 118757524668552) (lf 1143993478645399568) (lf 118757524668552) (lf 118757524668552)) (node (lf 35737953558569) (lf 100067101294636) (lf 35737953558569) (lf 35737953558569)) (node (lf 680011) (lf 14161362986) (lf 680011) (lf 680011)) (node (lf 3473689) (lf 134151425392676) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13356032135) (lf 3375437) (lf 1062940778772758566) (lf 13356032135)) (node (lf 97318121824393) (lf 10201022488) (lf 97318121824393) (lf 97318121824393)) (node (lf 8412634141899923931268) (lf 9372062981116543303732) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676901) (lf 122609505796152) (lf 15906676901) (lf 15906676901))) (node (node (lf 112709673787525) (lf 10939924496) (lf 112709673787525) (lf 112709673787525)) (node (lf 8707709974640019669132) (lf 954863182198259740) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 131405666967751) (lf 116561655005256) (lf 131405666967751) (lf 131405666967751)) (node (lf 1144045712696983758) (lf 6051171644292049518604) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 12013756563) (lf 13826023502) (lf 12013756563) (lf 12013756563)) (node (lf 64325524299827) (lf 123155906297886) (lf 64325524299827) (lf 64325524299827)) (node (lf 729159) (lf 116007872430092) (lf 729159) (lf 729159)) (node (lf 17114816759) (lf 6936723447322287325198) (lf 17114816759) (lf 17114816759))) (node (node (lf 10478164998020038557708) (lf 109960827043856) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 94298575369917379513745432) (lf 918833285130780718) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 2056395) (lf 950350791846445092) (lf 2056395) (lf 2056395)) (node (lf 3195173) (lf 97868346441776) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204359) (lf 3522863) (lf 134153036005436) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 1116976278524887064) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 33538661785629) (lf 1008916274136809518) (lf 33538661785629) (lf 33538661785629)) (node (lf 1827023) (lf 116009617260582) (lf 1827023) (lf 1827023))) (node (node (lf 110510650499207) (lf 3539287) (lf 7674692308155511570480) (lf 110510650499207)) (node (lf 26941055131685) (lf 139648178307096) (lf 26941055131685) (lf 26941055131685)) (node (lf 14564335817) (lf 123157516910646) (lf 14564335817) (lf 14564335817)) (node (lf 16711753897) (lf 1071979320820219984) (lf 16711753897) (lf 16711753897))) (node (node (lf 113810124955787) (lf 13087604776) (lf 113810124955787) (lf 113810124955787)) (node (lf 26941189333009) (lf 1117005965339246620) (lf 26941189333009) (lf 26941189333009)) (node (lf 5436448841) (lf 136353669906516) (lf 5436448841) (lf 5436448841)) (node (lf 66528306159701) (lf 6493992581253686394892) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 954862087049461892) (lf 79168729743376) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 103915996881045) (lf 7527091329569755938856) (lf 103915996881045) (lf 103915996881045)) (node (lf 2023623) (lf 1004399483456716814) (lf 2023623) (lf 2023623)) (node (lf 3350935) (lf 6567779561946705330196) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 3506487) (lf 6936768495413189017636) (lf 4630618117)) (node (lf 56628540203047) (lf 774702701878804504) (lf 56628540203047) (lf 56628540203047)) (node (lf 17047224478) (lf 15033172014) (lf 17047224478) (lf 17047224478)) (node (lf 1925349) (lf 950357389721616432) (lf 1925349) (lf 1925349))) (node (node (lf 1138699) (lf 3342691) (lf 1062952873400696888) (lf 1138699)) (node (lf 33538124849165) (lf 1116985074618007580) (lf 33538124849165) (lf 33538124849165)) (node (lf 100344827939109294114947140) (lf 1117015860944044090) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943787) (lf 7231790284410349322248) (lf 16040943787) (lf 16040943787))) (node (node (lf 44531361882121) (lf 136352529055790) (lf 44531361882121) (lf 44531361882121)) (node (lf 106114751766673) (lf 918821190502826014) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709085556881) (lf 1004396184519131144) (lf 123709085556881) (lf 123709085556881)) (node (lf 1117027414004367540) (lf 6936768482219049484300) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 31337759285257) (lf 92368640737296) (lf 31337759285257) (lf 31337759285257)) (node (lf 11437512781245968695318) (lf 113260972589096) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 14564368585) (lf 950357387842568212) (lf 14564368585) (lf 14564368585)) (node (lf 3440913) (lf 7231970434992514236436) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1006706695) (lf 3522881) (lf 8707800041680603316260) (lf 1006706695)) (node (lf 22542605918217) (lf 7084369463003828371480) (lf 22542605918217) (lf 22542605918217)) (node (lf 46734412161093) (lf 7822284277342989189172) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852630117) (lf 122607492333618) (lf 7852630117) (lf 7852630117))) (node (node (lf 24740957921293) (lf 3219847) (lf 24740957921293) (lf 24740957921293)) (node (lf 97318390243469) (lf 136347495284764) (lf 97318390243469) (lf 97318390243469)) (node (lf 8117504253868195217548) (lf 116561118134336) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1957999) (lf 6936723444023752441864) (lf 1957999) (lf 1957999))) (node (node (lf 114910844559497) (lf 1008913531800387648) (lf 114910844559497) (lf 114910844559497)) (node (lf 819754100241744018) (lf 7600923336363444011038) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 51132995510293) (lf 1004380791624548364) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528440393785) (lf 91268994875406) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 3959644179) (lf 100065222246416) (lf 3959644179) (lf 3959644179)) (node (lf 66524279136297) (lf 109962706092076) (lf 66524279136297) (lf 66524279136297)) (node (lf 104576584825608356753915930) (lf 14161428530) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3391773) (lf 11140530214) (lf 3391773) (lf 3391773)))) (node (node (node (lf 40133315338247) (lf 3359055) (lf 6936768498711723900970) (lf 40133315338247)) (node (lf 11879653541) (lf 7822284261949826400280) (lf 11879653541) (lf 11879653541)) (node (lf 5302198343) (lf 918834384642457654) (lf 5302198343) (lf 5302198343)) (node (lf 1892455) (lf 130856849883192) (lf 1892455) (lf 1892455))) (node (node (lf 918813498284261508) (lf 10939990040) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 61026184060971) (lf 112155286781980) (lf 61026184060971) (lf 61026184060971)) (node (lf 8781650092566125297862) (lf 9372062992111659581512) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 909393) (lf 6493920523659648335884) (lf 909393) (lf 909393))) (node (node (lf 29139004497941) (lf 15033172003) (lf 29139004497941) (lf 29139004497941)) (node (lf 33538930286629) (lf 810740295393460264) (lf 33538930286629) (lf 33538930286629)) (node (lf 679959) (lf 1004410478438940684) (lf 679959) (lf 679959)) (node (lf 8523817057) (lf 6936768483318561112078) (lf 8523817057) (lf 8523817057))) (node (node (lf 1288081172555055118) (lf 9150512881256066826256) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 67624059232307) (lf 100059450884142) (lf 67624059232307) (lf 67624059232307)) (node (lf 1810525) (lf 1004399484933111844) (lf 1810525) (lf 1810525)) (node (lf 3326245) (lf 129754184122416) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 90117) (lf 3326247) (lf 129754318340146) (lf 90117)) (node (lf 303139) (lf 136349106503696) (lf 303139) (lf 303139)) (node (lf 11585104750433446215706) (lf 12214255662) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 6241820701) (lf 1004406082002976804) (lf 6241820701) (lf 6241820701))) (node (node (lf 22541666230281) (lf 3539279) (lf 8707709972986590625834) (lf 22541666230281)) (node (lf 32438747504683) (lf 109961363914776) (lf 32438747504683) (lf 32438747504683)) (node (lf 8486430125394151096454) (lf 9150449851752004452406) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892519) (lf 1062972120223285308) (lf 1892519) (lf 1892519))) (node (node (lf 1171471) (lf 112161125400604) (lf 1171471) (lf 1171471)) (node (lf 61026049810471) (lf 927847081589604380) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535523156041) (lf 116561923440716) (lf 44535523156041) (lf 44535523156041)) (node (lf 7315529777) (lf 93467883945996) (lf 7315529777) (lf 7315529777))) (node (node (lf 83418980840614172431630340) (lf 16644595832) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64325255864341) (lf 927833887449923624) (lf 64325255864341) (lf 64325255864341)) (node (lf 1777875) (lf 1071979316256817164) (lf 1777875) (lf 1777875)) (node (lf 794689) (lf 8781496933888400261134) (lf 794689) (lf 794689)))) (node (node (node (lf 1597579) (lf 3162419) (lf 134156257230956) (lf 1597579)) (node (lf 125905692598437) (lf 7084261376612771282968) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115557138605) (lf 13690830894) (lf 106115557138605) (lf 106115557138605)) (node (lf 1013431976714764496) (lf 950373881725190182) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 110511187370117) (lf 3318163) (lf 9003074054247129382960) (lf 110511187370117)) (node (lf 24741897609229) (lf 900806791724777500) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302231115) (lf 918839882200645690) (lf 5302231115) (lf 5302231115)) (node (lf 136354744303784) (lf 1099008066416705644) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 927828394321764490) (lf 10939220014) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 3288703017) (lf 15033171996) (lf 3288703017) (lf 3288703017)) (node (lf 53331750363153) (lf 116010288668720) (lf 53331750363153) (lf 53331750363153)) (node (lf 112434528969722038816768052) (lf 8707601870102859120652) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 3691241495) (lf 6198817656675055681552) (lf 3691241495) (lf 3691241495)) (node (lf 1098981675319574692) (lf 1116985074618155048) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6510288981) (lf 1004406080526581774) (lf 6510288981) (lf 6510288981)) (node (lf 3227913) (lf 6567833605142233874452) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10000343173) (lf 3440955) (lf 6936777502612443775012) (lf 10000343173)) (node (lf 88859811120685952352403462) (lf 83566776401944) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4362575929) (lf 819754092120686644) (lf 4362575929) (lf 4362575929)) (node (lf 1990887) (lf 1004406082808283184) (lf 1990887) (lf 1990887))) (node (node (lf 10403029131) (lf 3285391) (lf 8781532987974186729532) (lf 10403029131)) (node (lf 97318390292645) (lf 900814488306286620) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306155323595) (lf 7527172407557188288576) (lf 130306155323595) (lf 130306155323595)) (node (lf 7315693613) (lf 96766150443016) (lf 7315693613) (lf 7315693613))) (node (node (lf 10035389090457605750792) (lf 13087703092) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 105564995911824) (lf 7379508364282998194206) (lf 105564995911824) (lf 105564995911824)) (node (lf 1008921229322158224) (lf 116007603994632) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8121147447) (lf 1062926485121597452) (lf 8121147447) (lf 8121147447))) (node (node (lf 10330573028832560971784) (lf 819734300642885648) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 135801968418983) (lf 139649252048936) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101272217) (lf 1062965520469164052) (lf 15101272217) (lf 15101272217)) (node (lf 3227925) (lf 96768029491236) (lf 3227925) (lf 3227925)))) (node (node (node (lf 9597689991) (lf 3293509) (lf 6936768496512700645414) (lf 9597689991)) (node (lf 26940786647049) (lf 100065759117336) (lf 26940786647049) (lf 26940786647049)) (node (lf 125907840344261) (lf 112162266251316) (lf 125907840344261) (lf 125907840344261)) (node (lf 6778560549) (lf 1062965522482430002) (lf 6778560549) (lf 6778560549))) (node (node (lf 81000834017446539126980612) (lf 3441023) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304812884133) (lf 927840484519739420) (lf 130304812884133) (lf 130304812884133)) (node (lf 1695823) (lf 7600977402648716738632) (lf 1695823) (lf 1695823)) (node (lf 69826438094895) (lf 1062924286098341896) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1204243) (lf 13087801408) (lf 1204243) (lf 1204243)) (node (lf 1482805) (lf 9150503881753393463326) (lf 1482805) (lf 1482805)) (node (lf 134705007206549) (lf 1004392886252634124) (lf 134705007206549) (lf 134705007206549)) (node (lf 2056315) (lf 6125057700878335901710) (lf 2056315) (lf 2056315))) (node (node (lf 33537051025429) (lf 9664151568) (lf 33537051025429) (lf 33537051025429)) (node (lf 31339638497305) (lf 113261241024556) (lf 31339638497305) (lf 31339638497305)) (node (lf 1810587) (lf 14161576004) (lf 1810587) (lf 1810587)) (node (lf 3359007) (lf 11408965674) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244331) (lf 13959299128) (lf 77978150488493595035746308)) (node (lf 1351843) (lf 774702701744455704) (lf 1351843) (lf 1351843)) (node (lf 35738222026797) (lf 136347495383086) (lf 35738222026797) (lf 35738222026797)) (node (lf 14832804045) (lf 1062972118612672548) (lf 14832804045) (lf 14832804045))) (node (node (lf 79790579942186610048679940) (lf 3473749) (lf 7231925414389403238448) (lf 79790579942186610048679940)) (node (lf 90068884532266470469812234) (lf 112160387203096) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 99135164195684672269221896) (lf 9371846809433940754486) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15503777959) (lf 950373883738456132) (lf 15503777959) (lf 15503777959))) (node (node (lf 43433863667727) (lf 139651063988252) (lf 43433863667727) (lf 43433863667727)) (node (lf 11142328842871013457958) (lf 12885426204) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 53331750412361) (lf 116562057658446) (lf 53331750412361) (lf 53331750412361)) (node (lf 7852679219) (lf 103363488743436) (lf 7852679219) (lf 7852679219))) (node (node (lf 99516071190661) (lf 684626311284719632) (lf 99516071190661) (lf 99516071190661)) (node (lf 93091568025198314593337364) (lf 11274666024) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1777815) (lf 14161133582) (lf 1777815) (lf 1777815)) (node (lf 3227907) (lf 97866467393556) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1089541) (lf 3309875) (lf 8707610890496253411364) (lf 1089541)) (node (lf 125906229502117) (lf 86871619387416) (lf 125906229502117) (lf 125906229502117)) (node (lf 105565801316524) (lf 13825065006) (lf 105565801316524) (lf 105565801316524)) (node (lf 123709958062288) (lf 1071979318001647654) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 110512261243017) (lf 3473761) (lf 1098976173398360114) (lf 110512261243017)) (node (lf 59926403964941) (lf 810740295393411100) (lf 59926403964941) (lf 59926403964941)) (node (lf 13893197963) (lf 918844280247222330) (lf 13893197963) (lf 13893197963)) (node (lf 7449960491) (lf 6272523563778688778248) (lf 7449960491) (lf 7449960491))) (node (node (lf 9346855575561) (lf 109964249595950) (lf 9346855575561) (lf 9346855575561)) (node (lf 35737416572945) (lf 7600815249972386922526) (lf 35737416572945) (lf 35737416572945)) (node (lf 123709085573325) (lf 1004380791356112904) (lf 123709085573325) (lf 123709085573325)) (node (lf 136905641320629) (lf 7231871351402665394188) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12282175639) (lf 7526983229984559317008) (lf 12282175639) (lf 12282175639)) (node (lf 1499191) (lf 9150449844055423057960) (lf 1499191) (lf 1499191)) (node (lf 6510288969) (lf 1071979316391034894) (lf 6510288969) (lf 6510288969)) (node (lf 3195149) (lf 8707655917696434176020) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074117765) (lf 3277117) (lf 936838887815708708) (lf 11074117765)) (node (lf 1035927981128999074) (lf 6715425574329711493144) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 12953551024) (lf 100067638165556) (lf 12953551024) (lf 12953551024)) (node (lf 1925315) (lf 1062965522348212272) (lf 1925315) (lf 1925315))) (node (node (lf 11476787339) (lf 3277173) (lf 9003074060844199149628) (lf 11476787339)) (node (lf 103915460059301) (lf 11543085084) (lf 103915460059301) (lf 103915460059301)) (node (lf 130306960662733) (lf 7822338327135587500096) (lf 130306960662733) (lf 130306960662733)) (node (lf 130307497500845) (lf 114358336749576) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 114908697059469) (lf 1335354) (lf 114908697059469) (lf 114908697059469)) (node (lf 32439150206995) (lf 9150404802561591132190) (lf 32439150206995) (lf 32439150206995)) (node (lf 679955) (lf 950367282642059272) (lf 679955) (lf 679955)) (node (lf 16712130791) (lf 8781496932788888633356) (lf 16712130791) (lf 16712130791))) (node (node (lf 118757524684948) (lf 1008885487811018768) (lf 118757524684948) (lf 118757524684948)) (node (lf 31339772813353) (lf 1144008871808188460) (lf 31339772813353) (lf 31339772813353)) (node (lf 761931) (lf 14161313828) (lf 761931) (lf 761931)) (node (lf 3375385) (lf 107763145932836) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11208351879) (lf 3424585) (lf 7674647266661679644710) (lf 11208351879)) (node (lf 97318121824421) (lf 918817891968040984) (lf 97318121824421) (lf 97318121824421)) (node (lf 117111747289221) (lf 123157382692916) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876133) (lf 122608163455032) (lf 1876133) (lf 1876133))) (node (node (lf 112709673787531) (lf 107212047613968) (lf 112709673787531) (lf 112709673787531)) (node (lf 8707709976289488486564) (lf 100059450884124) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100949364644900102929465358) (lf 7822347338732888768584) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 131407344877774) (lf 8781496930589865377800) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 10403094675) (lf 1144024269602144328) (lf 10403094675) (lf 10403094675)) (node (lf 64325255864371) (lf 113260301500446) (lf 64325255864371) (lf 64325255864371)) (node (lf 9003002018649834406036) (lf 950356287794053132) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139654823035114) (lf 8707601871202370748430) (lf 139654823035114) (lf 139654823035114))) (node (node (lf 10478164998020038606868) (lf 8265006115321614434320) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 66524816023593) (lf 136350985551916) (lf 66524816023593) (lf 66524816023593)) (node (lf 1728715) (lf 15973638254) (lf 1728715) (lf 1728715)) (node (lf 3490079) (lf 129753781469226) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335429) (lf 3375405) (lf 114361826410556) (lf 1335429)) (node (lf 1351717) (lf 864774695634042904) (lf 1351717) (lf 1351717)) (node (lf 33539064438813) (lf 1116998268757737518) (lf 33539064438813) (lf 33539064438813)) (node (lf 1040479) (lf 950356289538883622) (lf 1040479) (lf 1040479))) (node (node (lf 79791760605869320014209030) (lf 3408215) (lf 936845484885475376) (lf 79791760605869320014209030)) (node (lf 1053936882281627786) (lf 123155503644696) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 13490512009) (lf 113261912113206) (lf 13490512009) (lf 13490512009)) (node (lf 16711983305) (lf 1098994320709419076) (lf 16711983305) (lf 16711983305))) (node (node (lf 87420906365063) (lf 92369915854888) (lf 87420906365063) (lf 87420906365063)) (node (lf 26941189365777) (lf 1117004865827602460) (lf 26941189365777) (lf 26941189365777)) (node (lf 53331750412305) (lf 139651802185806) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880243) (lf 134149814779916) (lf 16577880243) (lf 16577880243))) (node (node (lf 810731505810817156) (lf 774698303697944592) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 99517816152213) (lf 98967321215016) (lf 99517816152213) (lf 99517816152213)) (node (lf 1827015) (lf 1004393985898496014) (lf 1827015) (lf 1827015)) (node (lf 3293443) (lf 129752305074196) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630585349) (lf 3359031) (lf 8707628904894762926116) (lf 4630585349)) (node (lf 8412526037914533249156) (lf 7822176175558769311768) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17114259615) (lf 14227767342) (lf 17114259615) (lf 17114259615)) (node (lf 942187) (lf 1004406082405629994) (lf 942187) (lf 942187))) (node (node (lf 7379454317793297612932) (lf 3195235) (lf 8707800049377184710706) (lf 7379454317793297612932)) (node (lf 33538393350157) (lf 900812289282998300) (lf 33538393350157) (lf 33538393350157)) (node (lf 44535388872717) (lf 1144026463994478650) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726059) (lf 6124958618387998687240) (lf 15906726059) (lf 15906726059))) (node (node (lf 44531361898505) (lf 116561319460910) (lf 44531361898505) (lf 44531361898505)) (node (lf 91880723694654925561987088) (lf 86865311285278) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 123709085573265) (lf 950349690455752712) (lf 123709085573265) (lf 123709085573265)) (node (lf 134705544077493) (lf 6936741460621285212172) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12282159239) (lf 7084306408210998558736) (lf 12282159239) (lf 12282159239)) (node (lf 65424767508519) (lf 7822338313941447966760) (lf 65424767508519) (lf 65424767508519)) (node (lf 5973286937) (lf 950350790772703252) (lf 5973286937) (lf 5973286937)) (node (lf 3162383) (lf 846758097833099284) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221798021) (lf 3408193) (lf 8707709969688055742500) (lf 13221798021)) (node (lf 1384489) (lf 98966247473176) (lf 1384489) (lf 1384489)) (node (lf 1630403) (lf 12080070708) (lf 1630403) (lf 1630403)) (node (lf 1597603) (lf 1098994319367241776) (lf 1597603) (lf 1597603))) (node (node (lf 1155085) (lf 3408249) (lf 1155085) (lf 1155085)) (node (lf 130304812884139) (lf 109955994992668) (lf 130304812884139) (lf 130304812884139)) (node (lf 121509793800333) (lf 8265069192104676802624) (lf 121509793800333) (lf 121509793800333)) (node (lf 130307833036972) (lf 6567779555349635563528) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 97316510998665) (lf 954868685058244672) (lf 97316510998665) (lf 97316510998665)) (node (lf 92487031301390908245950482) (lf 10603675678) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1728659) (lf 1071972718918615048) (lf 1728659) (lf 1728659)) (node (lf 17114783927) (lf 8707800028486463782924) (lf 17114783927) (lf 17114783927))) (node (node (lf 2080612379) (lf 7084360451406527102992) (lf 2080612379) (lf 2080612379)) (node (lf 35737953558553) (lf 11543199788) (lf 35737953558553) (lf 35737953558553)) (node (lf 1007691) (lf 14966669354) (lf 1007691) (lf 1007691)) (node (lf 3490073) (lf 93469628776486) (lf 3490073) (lf 3490073)))) (node (node (node (lf 7305658333200028598407) (lf 3391821) (lf 7674692302657953431590) (lf 7305658333200028598407)) (node (lf 11879653543) (lf 7379562404179991855128) (lf 11879653543) (lf 11879653543)) (node (lf 8412670170696942895236) (lf 139650057355316) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547845) (lf 129756532932664) (lf 16443547845) (lf 16443547845))) (node (node (lf 112711552868493) (lf 13087408144) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707709976289488437388) (lf 1116992771199516700) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912858267791) (lf 9371900862525073948744) (lf 114912858267791) (lf 114912858267791)) (node (lf 909421) (lf 6936615359831718608908) (lf 909421) (lf 909421))) (node (node (lf 7748434236364146507923) (lf 14228414548) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 29140480991253) (lf 136350046027806) (lf 29140480991253) (lf 29140480991253)) (node (lf 974937) (lf 122604942196748) (lf 974937) (lf 974937)) (node (lf 17114816751) (lf 6936741461720796839950) (lf 17114816751) (lf 17114816751))) (node (node (lf 1302559) (lf 9150503874056812068880) (lf 1302559) (lf 1302559)) (node (lf 94300641436780481776877608) (lf 927840484519739438) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 1663131) (lf 1004393987374891044) (lf 1663131) (lf 1663131)) (node (lf 3227941) (lf 11811618864) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1335431) (lf 3178801) (lf 129755526299716) (lf 1335431)) (node (lf 88255274414891845003001860) (lf 10200776728) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 95507501207548606221221916) (lf 1117002666804314158) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 2089183) (lf 122606687027238) (lf 2089183) (lf 2089183))) (node (node (lf 92919001325703) (lf 3359067) (lf 8707709976285125509168) (lf 92919001325703)) (node (lf 33538393350187) (lf 774706000279355420) (lf 33538393350187) (lf 33538393350187)) (node (lf 14027399305) (lf 136351656640566) (lf 14027399305) (lf 14027399305)) (node (lf 136354878750920) (lf 1098994321514725456) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 113810124955783) (lf 11544059948) (lf 113810124955783) (lf 113810124955783)) (node (lf 3288719401) (lf 13825064988) (lf 3288719401) (lf 3288719401)) (node (lf 44535388905489) (lf 139652204838996) (lf 44535388905489) (lf 44535388905489)) (node (lf 66528306045013) (lf 6567779557548658819084) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 954862087250813060) (lf 864770297587531792) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 134702859460773) (lf 7822239234749645635624) (lf 134702859460773) (lf 134702859460773)) (node (lf 1630359) (lf 950357387439915022) (lf 1630359) (lf 1630359)) (node (lf 3514795) (lf 738671706507608084) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483200005) (lf 3211577) (lf 7674638258362913259556) (lf 2483200005)) (node (lf 88858040197222780681601030) (lf 6715389545532692463640) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 139650863120542) (lf 1144037459110920238) (lf 139650863120542) (lf 139650863120542)) (node (lf 1990885) (lf 1004400585250062384) (lf 1990885) (lf 1990885))) (node (node (lf 1006739467) (lf 3178861) (lf 1071960072789655608) (lf 1006739467)) (node (lf 59927477723173) (lf 11274616860) (lf 59927477723173) (lf 59927477723173)) (node (lf 100344237589254090412032012) (lf 15033172026) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846250155) (lf 7674512142180183867400) (lf 16846250155) (lf 16846250155))) (node (node (lf 44533509398541) (lf 1335342) (lf 44533509398541) (lf 44533509398541)) (node (lf 106114751733905) (lf 1116979577059917854) (lf 106114751733905) (lf 106114751733905)) (node (lf 123709085524113) (lf 950356287525617672) (lf 123709085524113) (lf 123709085524113)) (node (lf 9150688575524852891828) (lf 7231916387398939181068) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10330428896601853558792) (lf 9371702673355143708688) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11437512781245968597014) (lf 9150539916047970631720) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 16711885013) (lf 116008409301012) (lf 16711885013) (lf 16711885013)) (node (lf 3457297) (lf 8707709960891962720276) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2617319431) (lf 3547567) (lf 6494019617145101828134) (lf 2617319431)) (node (lf 31339370061863) (lf 7379517368183718068248) (lf 31339370061863) (lf 31339370061863)) (node (lf 97926681079912863791333380) (lf 9150449850652492824628) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693637) (lf 950362887414054962) (lf 7315693637) (lf 7315693637))) (node (node (lf 42333143965709) (lf 3416479) (lf 42333143965709) (lf 42333143965709)) (node (lf 130304007577765) (lf 376860) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707800064226900869260) (lf 9150593972437638709312) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449960527) (lf 8707610875103090622472) (lf 7449960527) (lf 7449960527))) (node (node (lf 792713258540826760) (lf 1116998271643877440) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1089971177462849698) (lf 8265006123018195828766) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 64327135043605) (lf 950340894631034892) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121131065) (lf 93468018163726) (lf 8121131065) (lf 8121131065))) (node (node (lf 10671579283) (lf 9371765723749927010320) (lf 10671579283) (lf 10671579283)) (node (lf 66524279136281) (lf 7822338316140471222316) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827037) (lf 1728568) (lf 1827037) (lf 1827037)) (node (lf 3440925) (lf 103365233573926) (lf 3440925) (lf 3440925)))) (node (node (node (lf 22541666164743) (lf 3408207) (lf 8707655929791062081578) (lf 22541666164743)) (node (lf 11342749833) (lf 8265006119719660945432) (lf 11342749833) (lf 11342749833)) (node (lf 13893181639) (lf 954863182198292534) (lf 13893181639) (lf 13893181639)) (node (lf 7449927719) (lf 134154579509304) (lf 7449927719) (lf 7449927719))) (node (node (lf 7527046280383705464964) (lf 10201096216) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941189316623) (lf 136347495383068) (lf 26941189316623) (lf 26941189316623)) (node (lf 8191291231262545068174) (lf 139651399532616) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 909361) (lf 6936642381429482881036) (lf 909361) (lf 909361))) (node (node (lf 46731190542357) (lf 15033720928) (lf 46731190542357) (lf 46731190542357)) (node (lf 33538930286613) (lf 819747494782418984) (lf 33538930286613) (lf 33538930286613)) (node (lf 974919) (lf 950373879980359692) (lf 974919) (lf 974919)) (node (lf 1040481) (lf 6936777490517815869454) (lf 1040481) (lf 1040481))) (node (node (lf 1288081172555022350) (lf 113259361976336) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 67624059232299) (lf 900819985864507438) (lf 67624059232299) (lf 67624059232299)) (node (lf 6510321749) (lf 950357388916310052) (lf 6510321749) (lf 6510321749)) (node (lf 3162407) (lf 130853695766576) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 90119) (lf 3424553) (lf 134152364916786) (lf 90119)) (node (lf 319523) (lf 139647641436176) (lf 319523) (lf 319523)) (node (lf 11585104749883086422042) (lf 109955995090990) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6241755165) (lf 950367284521107492) (lf 6241755165) (lf 6241755165))) (node (node (lf 40133852274697) (lf 3375445) (lf 8781496949281563050026) (lf 40133852274697)) (node (lf 90067113590792198824411146) (lf 9371846792941266337816) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1646665) (lf 105565330604086) (lf 1646665) (lf 1646665)) (node (lf 16040911047) (lf 1071972722408276028) (lf 16040911047) (lf 16040911047))) (node (node (lf 25840603766799) (lf 123156241842204) (lf 25840603766799) (lf 25840603766799)) (node (lf 61026049810447) (lf 954868679756480540) (lf 61026049810447) (lf 61026049810447)) (node (lf 53331750412365) (lf 123158993305676) (lf 53331750412365) (lf 53331750412365)) (node (lf 663601) (lf 96766418878476) (lf 663601) (lf 663601))) (node (node (lf 99516071190675) (lf 17046986878) (lf 99516071190675) (lf 99516071190675)) (node (lf 33538661720085) (lf 954855485616799784) (lf 33538661720085) (lf 33538661720085)) (node (lf 1827033) (lf 1098994316951322636) (lf 1827033) (lf 1827033)) (node (lf 3162371) (lf 90169885884436) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335443) (lf 3195187) (lf 6272640672762163413028) (lf 1335443)) (node (lf 99517145063557) (lf 7526983234382605828120) (lf 99517145063557) (lf 99517145063557)) (node (lf 12886450356) (lf 954876376337989678) (lf 12886450356) (lf 12886450356)) (node (lf 1013431976714764496) (lf 1062965521677123622) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 92919001391241) (lf 3375457) (lf 846774590507515954) (lf 92919001391241)) (node (lf 59926403964965) (lf 927828389891653660) (lf 59926403964965) (lf 59926403964965)) (node (lf 13893214411) (lf 954868679756480570) (lf 13893214411) (lf 13893214411)) (node (lf 1925227) (lf 1099009165123027054) (lf 1925227) (lf 1925227))) (node (node (lf 927828394321764486) (lf 13086703662) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 35737416605713) (lf 16643981340) (lf 35737416605713) (lf 35737416605713)) (node (lf 5436416017) (lf 950336496316022792) (lf 5436416017) (lf 5436416017)) (node (lf 13724904574675183108148) (lf 6494001588452941152268) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10268893331) (lf 6346391609265000529936) (lf 10268893331) (lf 10268893331)) (node (lf 1098981675319574676) (lf 11274764328) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 5973385289) (lf 1062965520066510862) (lf 5973385289) (lf 5973385289)) (node (lf 3293449) (lf 792714902036152340) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074084997) (lf 3506491) (lf 7231925407792333471780) (lf 11074084997)) (node (lf 100616656707719) (lf 864774695634190360) (lf 100616656707719) (lf 100616656707719)) (node (lf 4362543153) (lf 7084369478396991160372) (lf 4362543153) (lf 4362543153)) (node (lf 1892547) (lf 950367285326413872) (lf 1892547) (lf 1892547))) (node (node (lf 11476770955) (lf 3441009) (lf 8707800054874742849596) (lf 11476770955)) (node (lf 103915728511147) (lf 918828887084204060) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912724082829) (lf 7600959383852160712768) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315497005) (lf 97865662087176) (lf 7315497005) (lf 7315497005))) (node (node (lf 10035389090457605734408) (lf 12215148598) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 864788446778294416) (lf 7527082316872943042590) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1008921229187940496) (lf 122604673761288) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8523800631) (lf 7231970430594467725324) (lf 8523800631) (lf 8523800631))) (node (node (lf 84122774184073) (lf 79168729890832) (lf 84122774184073) (lf 84122774184073)) (node (lf 12282290327) (lf 819749693805674540) (lf 12282290327) (lf 12282290327)) (node (lf 16711885001) (lf 1062972117538930708) (lf 16711885001) (lf 16711885001)) (node (lf 3277077) (lf 97867541135396) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208302727) (lf 3342661) (lf 7674638259462424887334) (lf 11208302727)) (node (lf 31338833158153) (lf 9371765728147973521432) (lf 31338833158153) (lf 31338833158153)) (node (lf 112713432342661) (lf 113261777895476) (lf 112713432342661) (lf 112713432342661)) (node (lf 1941733) (lf 1071972721737187378) (lf 1941733) (lf 1941733))) (node (node (lf 81000834017453136196747268) (lf 3473791) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 130303739076749) (lf 954862082686615580) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535523139599) (lf 8265060189303468556360) (lf 44535523139599) (lf 44535523139599)) (node (lf 140203773485263) (lf 7231970428395444469768) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 3422724115) (lf 918844286085726280) (lf 3422724115) (lf 3422724115)) (node (lf 33538930286643) (lf 112160789856286) (lf 33538930286643) (lf 33538930286643)) (node (lf 134704470204565) (lf 950350790235832332) (lf 134704470204565) (lf 134704470204565)) (node (lf 8523833403) (lf 6272631653468280750094) (lf 8523833403) (lf 8523833403))) (node (node (lf 33537050976269) (lf 7379562399781945344016) (lf 33537050976269) (lf 33537050976269)) (node (lf 66524279119913) (lf 9150539918246993887276) (lf 66524279119913) (lf 66524279119913)) (node (lf 1827027) (lf 14161674320) (lf 1827027) (lf 1827027)) (node (lf 3408159) (lf 103365502009386) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1106053) (lf 3260715) (lf 15838576696) (lf 1106053)) (node (lf 1368227) (lf 83565970948120) (lf 1368227) (lf 1368227)) (node (lf 35738222026781) (lf 475182) (lf 35738222026781) (lf 35738222026781)) (node (lf 123160135106764) (lf 1071972720797663268) (lf 123160135106764) (lf 123160135106764))) (node (node (lf 79791760533807327459983364) (lf 3490133) (lf 7674647272159237783600) (lf 79791760533807327459983364)) (node (lf 94569476931722) (lf 9371864807339775852568) (lf 94569476931722) (lf 94569476931722)) (node (lf 12101460473106039095304) (lf 9150503894947532996662) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16711999689) (lf 1062965523690389572) (lf 16711999689) (lf 16711999689))) (node (node (lf 81605370723237347941498886) (lf 1008895937332641822) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11142328842871013425166) (lf 1117002666804314140) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 5436465225) (lf 9371900865823608832078) (lf 5436465225) (lf 5436465225)) (node (lf 8255332403) (lf 107761535320076) (lf 8255332403) (lf 8255332403))) (node (node (lf 117108257235077) (lf 7084234350616960499728) (lf 117108257235077) (lf 117108257235077)) (node (lf 103915996995749) (lf 1144006672784932904) (lf 103915996995749) (lf 103915996995749)) (node (lf 1728711) (lf 14966439950) (lf 1728711) (lf 1728711)) (node (lf 3252619) (lf 9932570644) (lf 3252619) (lf 3252619)))) (node (node (node (lf 872488965) (lf 3326259) (lf 6494019616045590200356) (lf 872488965)) (node (lf 6641602578041397330052) (lf 6715371531134182948888) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953510047) (lf 1144027563506122798) (lf 12953510047) (lf 12953510047)) (node (lf 876645) (lf 1098994318696153126) (lf 876645) (lf 876645))) (node (node (lf 6198790635083801870468) (lf 3514795) (lf 7674692309255023198258) (lf 6198790635083801870468)) (node (lf 33538393350181) (lf 819747494782369820) (lf 33538393350181) (lf 33538393350181)) (node (lf 1679437) (lf 13422362682) (lf 1679437) (lf 1679437)) (node (lf 16040960235) (lf 6936606350433440595976) (lf 16040960235) (lf 16040960235))) (node (node (lf 26939175854093) (lf 113260637044782) (lf 26939175854093) (lf 26939175854093)) (node (lf 4362477609) (lf 9150341752166807830558) (lf 4362477609) (lf 4362477609)) (node (lf 114912858316945) (lf 950340894362599432) (lf 114912858316945) (lf 114912858316945)) (node (lf 136905641205973) (lf 6494019602851450667020) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10671546515) (lf 9150296708473952649232) (lf 10671546515) (lf 10671546515)) (node (lf 31339772796967) (lf 105564391079976) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120967257) (lf 1098994317085540366) (lf 8120967257) (lf 8120967257)) (node (lf 3244301) (lf 801722101290909716) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221601413) (lf 3309885) (lf 1062939679261130788) (lf 13221601413)) (node (lf 1035920284480454790) (lf 810731499703140376) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1597507) (lf 9371765743541136310324) (lf 1597507) (lf 1597507)) (node (lf 1925283) (lf 1062972119417978928) (lf 1925283) (lf 1925283))) (node (node (lf 11476885643) (lf 3309941) (lf 9003083068043453907004) (lf 11476885643)) (node (lf 95119232770189) (lf 98959536537628) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510062301325) (lf 9150503900445091135552) (lf 121510062301325) (lf 121510062301325)) (node (lf 130307833233612) (lf 129751499767816) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 97316511015049) (lf 1597498) (lf 97316511015049) (lf 97316511015049)) (node (lf 32439284424723) (lf 100066161770526) (lf 32439284424723) (lf 32439284424723)) (node (lf 1745107) (lf 1004417075240370184) (lf 1745107) (lf 1745107)) (node (lf 16712130743) (lf 9002857861673805905932) (lf 16712130743) (lf 16712130743))) (node (node (lf 972861642219094152) (lf 1116971880478523408) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 31339772813337) (lf 98967589650476) (lf 31339772813337) (lf 31339772813337)) (node (lf 1007709) (lf 14161330214) (lf 1007709) (lf 1007709)) (node (lf 3408153) (lf 114360215797796) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13355835527) (lf 3457353) (lf 846767993437749286) (lf 13355835527)) (node (lf 92919941079177) (lf 954846689523875864) (lf 92919941079177) (lf 92919941079177)) (node (lf 8412670172896167502018) (lf 9371954894725486215220) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443613413) (lf 116011630624824) (lf 16443613413) (lf 16443613413))) (node (node (lf 112711552835723) (lf 864780748316999696) (lf 112711552835723) (lf 112711552835723)) (node (lf 8707655931444491223180) (lf 900819985864507420) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100949364644900102929432590) (lf 8265069196502723313736) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139654017663182) (lf 8781713103371979554824) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 12013707411) (lf 13691543628) (lf 12013707411) (lf 12013707411)) (node (lf 33538661834789) (lf 116558836432926) (lf 33538661834789) (lf 33538661834789)) (node (lf 9002984002601856041108) (lf 1004399483322499084) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2089087) (lf 6494001589552452780046) (lf 2089087) (lf 2089087))) (node (node (lf 10478164998020038606860) (lf 9150449830861283524624) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 66524816023577) (lf 139649520484396) (lf 66524816023577) (lf 66524816023577)) (node (lf 2056403) (lf 15973736558) (lf 2056403) (lf 2056403)) (node (lf 3522847) (lf 130853293113386) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1597573) (lf 3506477) (lf 129754989428796) (lf 1597573)) (node (lf 88253503491431971867082756) (lf 918817891967795224) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 35738221977629) (lf 12885426222) (lf 35738221977629) (lf 35738221977629)) (node (lf 778271) (lf 1004399485067329574) (lf 778271) (lf 778271))) (node (node (lf 79791760605869320014209028) (lf 3424599) (lf 1098975073886732336) (lf 79791760605869320014209028)) (node (lf 128654337392778) (lf 136349643374616) (lf 128654337392778) (lf 128654337392778)) (node (lf 14027399365) (lf 116560447045686) (lf 14027399365) (lf 14027399365)) (node (lf 16711983273) (lf 1062965524495695952) (lf 16711983273) (lf 16711983273))) (node (node (lf 113809185431687) (lf 878307491728326696) (lf 113809185431687) (lf 113809185431687)) (node (lf 3288719405) (lf 13690830876) (lf 3288719405) (lf 3288719405)) (node (lf 5436465169) (lf 123159530176596) (lf 5436465169) (lf 5436465169)) (node (lf 9224480056519836713138) (lf 6125057699778824273932) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 954846693886673028) (lf 79167924437008) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 134702322573477) (lf 819747495050919976) (lf 134702322573477) (lf 134702322573477)) (node (lf 2023647) (lf 1004396184921784334) (lf 2023647) (lf 2023647)) (node (lf 3318163) (lf 134150351650836) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409392645) (lf 3408183) (lf 6567833613938326896676) (lf 1409392645)) (node (lf 8412526040113556504708) (lf 9150341748868272947224) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12886392990) (lf 1144030862041055278) (lf 12886392990) (lf 12886392990)) (node (lf 106994141370981130044981282) (lf 1062972119015325738) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7379454317793767399558) (lf 3228003) (lf 882808885621522488) (lf 7379454317793767399558)) (node (lf 59927477755949) (lf 918826688060915740) (lf 59927477755949) (lf 59927477755949)) (node (lf 59928820162573) (lf 13825065018) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846282987) (lf 6936615357632695353352) (lf 16846282987) (lf 16846282987))) (node (node (lf 44533509398543) (lf 123156241842222) (lf 44533509398543) (lf 44533509398543)) (node (lf 106114751766697) (lf 864777994169073694) (lf 106114751766697) (lf 106114751766697)) (node (lf 123709085556937) (lf 1004392885984198664) (lf 123709085556937) (lf 123709085556937)) (node (lf 1117027414004498644) (lf 8707628891700623392780) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 6715326495144419672198) (lf 7600815242275805528080) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11437233557518980268054) (lf 112161460944936) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 8120901657) (lf 950356288330924052) (lf 8120901657) (lf 8120901657)) (node (lf 3375377) (lf 1062930883168108564) (lf 3375377) (lf 3375377)))) (node (node (node (lf 7231862348606289805445) (lf 3440961) (lf 8781496945983028166692) (lf 7231862348606289805445)) (node (lf 26940786663461) (lf 9371756720948718764056) (lf 26940786663461) (lf 26940786663461)) (node (lf 1663171) (lf 7379562419573154644020) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 1099000916437008432) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 15944059559947) (lf 3449251) (lf 15944059559947) (lf 15944059559947)) (node (lf 130303739125901) (lf 113254932529180) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886822541) (lf 113262583201856) (lf 130305886822541) (lf 130305886822541)) (node (lf 1067481769849749676) (lf 6936714436824497684488) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 114908697043081) (lf 954870336271843392) (lf 114908697043081) (lf 114908697043081)) (node (lf 92487031319405306755432466) (lf 1144001175226892318) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1744981) (lf 1071979315988381704) (lf 1744981) (lf 1744981)) (node (lf 9372063017957968363702) (lf 8781713105571002810380) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 3959660571) (lf 7527082309176361648144) (lf 3959660571) (lf 3959660571)) (node (lf 66524816023607) (lf 105564659515436) (lf 66524816023607) (lf 66524816023607)) (node (lf 614427) (lf 14161412144) (lf 614427) (lf 614427)) (node (lf 3522841) (lf 96768163708966) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1122313) (lf 3457357) (lf 8707709970787567370278) (lf 1122313)) (node (lf 11342766217) (lf 7527136356769936703512) (lf 11342766217) (lf 11342766217)) (node (lf 8412670172895966150788) (lf 864791188308705334) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547813) (lf 129757338239032) (lf 16443547813) (lf 16443547813))) (node (node (lf 112711552835717) (lf 756688304778575896) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941189349415) (lf 12214255644) (lf 26941189349415) (lf 26941189349415)) (node (lf 131405666967695) (lf 123158724870216) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449976913) (lf 8707502790911056789516) (lf 7449976913) (lf 7449976913))) (node (node (lf 1220629) (lf 14228676692) (lf 1220629) (lf 1220629)) (node (lf 64324987412517) (lf 139648580960286) (lf 64324987412517) (lf 64324987412517)) (node (lf 729111) (lf 950362884863918092) (lf 729111) (lf 729111)) (node (lf 1148555360443678942) (lf 8707628892800135020558) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10551960965571011592206) (lf 112159850332176) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 33539064487979) (lf 954862082686615598) (lf 33539064487979) (lf 33539064487979)) (node (lf 2056347) (lf 1004396186398179364) (lf 2056347) (lf 2056347)) (node (lf 3260709) (lf 103365904662576) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1597575) (lf 3211569) (lf 130855843250256) (lf 1597575)) (node (lf 88255274414894044026257412) (lf 1143997876691763224) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11658630518499585720364) (lf 13422362670) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 1826975) (lf 950362886608748582) (lf 1826975) (lf 1826975))) (node (node (lf 110511187370119) (lf 3391835) (lf 8781496952580097933360) (lf 110511187370119)) (node (lf 26941055131661) (lf 86864505847836) (lf 26941055131661) (lf 26941055131661)) (node (lf 14564270217) (lf 9372062982216054931510) (lf 14564270217) (lf 14564270217)) (node (lf 136354878750888) (lf 1071986467847127148) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 711647915559436422) (lf 13087637548) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 35737416622097) (lf 1144027563506122780) (lf 35737416622097) (lf 35737416622097)) (node (lf 6510223437) (lf 136354475212896) (lf 6510223437) (lf 6510223437)) (node (lf 66528305913909) (lf 738667308461096972) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1237015) (lf 918813493921284112) (lf 1237015) (lf 1237015)) (node (lf 134702859460757) (lf 9150404808059149271080) (lf 134702859460757) (lf 134702859460757)) (node (lf 2023575) (lf 116008006647822) (lf 2023575) (lf 2023575)) (node (lf 3547567) (lf 6936714443421567451156) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 3277113) (lf 8707655926492527198244) (lf 4630683653)) (node (lf 88859811120685952419553314) (lf 7527046284777389129752) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 17047142558) (lf 16643981358) (lf 17047142558) (lf 17047142558)) (node (lf 1876163) (lf 116010288349232) (lf 1876163) (lf 1876163))) (node (node (lf 2885787659) (lf 3244397) (lf 1098981670956531768) (lf 2885787659)) (node (lf 59926403915789) (lf 1144006672784883740) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827885064449117683724) (lf 16643981370) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15772246187) (lf 90169080578056) (lf 15772246187) (lf 15772246187))) (node (node (lf 44533509398537) (lf 1597486) (lf 44533509398537) (lf 44533509398537)) (node (lf 105564995944616) (lf 10603577374) (lf 105564995944616) (lf 105564995944616)) (node (lf 1008921229322191048) (lf 1004399483054063624) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1103514964915290292) (lf 8707655913298387664908) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10330573011789929414664) (lf 6715389541134645952528) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12282388647) (lf 116559507521576) (lf 12282388647) (lf 12282388647)) (node (lf 14564368537) (lf 950362885400789012) (lf 14564368537) (lf 14564368537)) (node (lf 3522833) (lf 8781496937186935144468) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1543626759) (lf 3178821) (lf 6936741474914936373286) (lf 1543626759)) (node (lf 26940786663433) (lf 7527091320773662916632) (lf 26940786663433) (lf 26940786663433)) (node (lf 97926681115941660810297348) (lf 105565196386356) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693605) (lf 950367285460631602) (lf 7315693605) (lf 7315693605))) (node (node (lf 42334217707533) (lf 3359103) (lf 42334217707533) (lf 42334217707533)) (node (lf 103915728511117) (lf 139646432821276) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707854109071898132620) (lf 123158187999296) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523735119) (lf 6936741458422261956616) (lf 8523735119) (lf 8523735119))) (node (node (lf 7674638247921714299016) (lf 1116999922857476160) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 8929043885775664726162) (lf 9150449838557864919070) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762974726248130400632900) (lf 1004384090159480844) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13872496543863466033208) (lf 96766553096206) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10671579275) (lf 864770297587777552) (lf 10671579275) (lf 10671579275)) (node (lf 35737953542185) (lf 9150503889449974857772) (lf 35737953542185) (lf 35737953542185)) (node (lf 1810643) (lf 1826872) (lf 1810643) (lf 1810643)) (node (lf 3473693) (lf 130853024677926) (lf 3473693) (lf 3473693)))) (node (node (node (lf 40133852209159) (lf 3440975) (lf 6936777505910978658346) (lf 40133852209159)) (node (lf 11879653513) (lf 9150449835259330035736) (lf 11879653513) (lf 11879653513)) (node (lf 13490512007) (lf 12214288438) (lf 13490512007) (lf 13490512007)) (node (lf 1958119) (lf 950367286131720252) (lf 1958119) (lf 1958119))) (node (node (lf 918828891648401546) (lf 13087473688) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 61026184060967) (lf 475164) (lf 61026184060967) (lf 61026184060967)) (node (lf 8781650092566125297806) (lf 8265069198701746569292) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449747505) (lf 8707529812508821061644) (lf 7449747505) (lf 7449747505))) (node (node (lf 46732801155093) (lf 15033172035) (lf 46732801155093) (lf 46732801155093)) (node (lf 64325524332597) (lf 92362869424168) (lf 64325524332597) (lf 64325524332597)) (node (lf 581655) (lf 1062965519932293132) (lf 581655) (lf 581655)) (node (lf 1040449) (lf 846754799298215950) (lf 1040449) (lf 1040449))) (node (node (lf 10671579279) (lf 116557896908816) (lf 10671579279) (lf 10671579279)) (node (lf 11584825526706189451290) (lf 927841584031383598) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6510321741) (lf 116009483042852) (lf 6510321741) (lf 6510321741)) (node (lf 3211559) (lf 134152230699056) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 155655) (lf 3162411) (lf 12616958008) (lf 155655)) (node (lf 352291) (lf 711652306021744664) (lf 352291) (lf 352291)) (node (lf 1548349) (lf 113254932627502) (lf 1548349) (lf 1548349)) (node (lf 15101305045) (lf 1004417077119418404) (lf 15101305045) (lf 15101305045))) (node (node (lf 40134926016521) (lf 3391829) (lf 801737494453698608) (lf 40134926016521)) (node (lf 90068884532267570048622626) (lf 7822338305145354944536) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 44535120437257) (lf 7527172402059630149686) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911015) (lf 1071979319478042684) (lf 16040911015) (lf 16040911015))) (node (node (lf 43432789811215) (lf 1335324) (lf 43432789811215) (lf 43432789811215)) (node (lf 61026049777679) (lf 1008911876090232860) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436465229) (lf 136353133035596) (lf 5436465229) (lf 5436465229)) (node (lf 1657385143260282928) (lf 97865930522636) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 117108257235091) (lf 17047249022) (lf 117108257235091) (lf 117108257235091)) (node (lf 64325524299813) (lf 1008898681950552104) (lf 64325524299813) (lf 64325524299813)) (node (lf 1777863) (lf 1099000914021089292) (lf 1777863) (lf 1777863)) (node (lf 3187075) (lf 93468420816916) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597587) (lf 3227955) (lf 6936723459416915230756) (lf 1597587)) (node (lf 125906229469349) (lf 7600770210677578252312) (lf 125906229469349) (lf 125906229469349)) (node (lf 12886450348) (lf 1008919572671741998) (lf 12886450348) (lf 12886450348)) (node (lf 123709958095064) (lf 1062972118746890278) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 110511187435657) (lf 3408225) (lf 936846584397103154) (lf 110511187435657)) (node (lf 33538124898317) (lf 10603446300) (lf 33538124898317) (lf 33538124898317)) (node (lf 15772262603) (lf 1008911876090232890) (lf 15772262603) (lf 15772262603)) (node (lf 7449976939) (lf 76974940848136) (lf 7449976939) (lf 7449976939))) (node (node (lf 927828394254614662) (lf 105557613084718) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 4362477613) (lf 17046683676) (lf 4362477613) (lf 4362477613)) (node (lf 6510223377) (lf 1004379691844468744) (lf 6510223377) (lf 6510223377)) (node (lf 13724918087123332661300) (lf 747674507715854348) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 10671562903) (lf 7084261372214724771856) (lf 10671562903) (lf 10671562903)) (node (lf 1098977826827436180) (lf 7527136365566029725736) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8120901717) (lf 1062972117136277518) (lf 8120901717) (lf 8120901717)) (node (lf 3326217) (lf 6936768486617095995412) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221568645) (lf 3522875) (lf 9002812838871671652388) (lf 13221568645)) (node (lf 127005875314855) (lf 1116976278525034520) (lf 127005875314855) (lf 127005875314855)) (node (lf 1441187618913452080) (lf 7822239241346715402292) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1892515) (lf 1004410480854859824) (lf 1892515) (lf 1892515))) (node (node (lf 13624254603) (lf 3482023) (lf 8781587031169715273788) (lf 13624254603)) (node (lf 97318390292621) (lf 927836086473162780) (lf 97318390292621) (lf 97318390292621)) (node (lf 130305886871693) (lf 8265042170506912530496) (lf 130305886871693) (lf 130305886871693)) (node (lf 13429720636300764741676) (lf 9127264264) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 79724190736521) (lf 13087719478) (lf 79724190736521) (lf 79724190736521)) (node (lf 1466419) (lf 9150395795362336374814) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 950362884595482632) (lf 1728595) (lf 1728595)) (node (lf 16712130803) (lf 7674692288364302270476) (lf 16712130803) (lf 16712130803))) (node (node (lf 84122707067016) (lf 864770297587679248) (lf 84122707067016) (lf 84122707067016)) (node (lf 1107986125593821334) (lf 1008900880973807660) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14564270233) (lf 1071972719723921428) (lf 14564270233) (lf 14564270233)) (node (lf 3293461) (lf 11006312484) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13355786375) (lf 3375433) (lf 801731996895559718) (lf 13355786375)) (node (lf 31339370061833) (lf 864774695634288664) (lf 31339370061833) (lf 31339370061833)) (node (lf 117111478853765) (lf 116560312827956) (lf 117111478853765) (lf 117111478853765)) (node (lf 2007269) (lf 1098994319501459506) (lf 2007269) (lf 2007269))) (node (node (lf 81000834017453136398098436) (lf 3539327) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 130304812884109) (lf 12080021532) (lf 130304812884109) (lf 130304812884109)) (node (lf 100949364644900102929465414) (lf 9150503904843137646664) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140203773452495) (lf 7674692286165279014920) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 82814444134824463330082835) (lf 954873085252239432) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 31339638579237) (lf 9371864810638310735902) (lf 31339638579237) (lf 31339638579237)) (node (lf 9003002018649834406084) (lf 1004393985764278284) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114816755) (lf 6567779558648170446862) (lf 17114816755) (lf 17114816755))) (node (node (lf 10478020865789331144716) (lf 7527136352371890192400) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 66524279119897) (lf 116559775957036) (lf 66524279119897) (lf 66524279119897)) (node (lf 1827019) (lf 15839420524) (lf 1827019) (lf 1827019)) (node (lf 3440927) (lf 107763548586026) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1138821) (lf 3309867) (lf 16375513144) (lf 1138821)) (node (lf 1400995) (lf 819738698689249304) (lf 1400995) (lf 1400995)) (node (lf 33539064504365) (lf 954868679756480558) (lf 33539064504365) (lf 33539064504365)) (node (lf 794719) (lf 1071979317867429924) (lf 794719) (lf 794719))) (node (node (lf 79791760605864921497911300) (lf 3539285) (lf 9002812845468741419056) (lf 79791760605864921497911300)) (node (lf 128654404575394) (lf 113259898847256) (lf 128654404575394) (lf 128654404575394)) (node (lf 12101460473106039078920) (lf 112162400469046) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16711999657) (lf 1062972120760156228) (lf 16711999657) (lf 16711999657))) (node (node (lf 87420906365067) (lf 10940039198) (lf 87420906365067) (lf 87420906365067)) (node (lf 1450033) (lf 13422362652) (lf 1450033) (lf 1450033)) (node (lf 44535523123217) (lf 123159127523406) (lf 44535523123217) (lf 44535523123217)) (node (lf 16577896691) (lf 129751768203276) (lf 16577896691) (lf 16577896691))) (node (node (lf 117110136316053) (lf 9150269686876188377104) (lf 117110136316053) (lf 117110136316053)) (node (lf 103915996995733) (lf 810740295796162600) (lf 103915996995733) (lf 103915996995733)) (node (lf 2023635) (lf 950349690858405902) (lf 2023635) (lf 2023635)) (node (lf 3260675) (lf 103364025614356) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1409359877) (lf 3375413) (lf 765702100364902436) (lf 1409359877)) (node (lf 8412526040113757855906) (lf 756688304174596120) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 17114341559) (lf 1008922871206674478) (lf 17114341559) (lf 17114341559)) (node (lf 876647) (lf 1004399485335765034) (lf 876647) (lf 876647))) (node (node (lf 7379382255801213173892) (lf 3539297) (lf 8781496953679609561138) (lf 7379382255801213173892)) (node (lf 26941055082509) (lf 92362869375004) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928551710789) (lf 1117004865827602490) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846266603) (lf 8707493781512778776584) (lf 16846266603) (lf 16846266603))) (node (node (lf 44531361898509) (lf 113262784528430) (lf 44531361898509) (lf 44531361898509)) (node (lf 3288670225) (lf 92369580261406) (lf 3288670225) (lf 3288670225)) (node (lf 123709085573321) (lf 14161084424) (lf 123709085573321) (lf 123709085573321)) (node (lf 136905641205941) (lf 6567806579146423091212) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12282159251) (lf 86871082516496) (lf 12282159251) (lf 12282159251)) (node (lf 65424767508531) (lf 9150485872852442087464) (lf 65424767508531) (lf 65424767508531)) (node (lf 6510288921) (lf 14161182740) (lf 6510288921) (lf 6510288921)) (node (lf 3293453) (lf 6936777493816350752788) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11074183301) (lf 3350935) (lf 1098968476816965668) (lf 11074183301)) (node (lf 8486322021408760414342) (lf 7084360455804573614104) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 565315) (lf 864790088797077556) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 1071972721602969648) (lf 1990851) (lf 1990851))) (node (node (lf 13624500363) (lf 3342709) (lf 8707800059272789360708) (lf 13624500363)) (node (lf 130303739125925) (lf 3892690972) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306155323533) (lf 112163071557696) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307833233580) (lf 130851011411976) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 114908697059465) (lf 900827140743299136) (lf 114908697059465) (lf 114908697059465)) (node (lf 92484965266054652776169490) (lf 954849988058759198) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1728707) (lf 1062965519663857672) (lf 1728707) (lf 1728707)) (node (lf 16577880247) (lf 8707745985290935238668) (lf 16577880247) (lf 16577880247))) (node (node (lf 118757524684936) (lf 9664053264) (lf 118757524684936) (lf 118757524684936)) (node (lf 66524279136309) (lf 819749694074175532) (lf 66524279136309) (lf 66524279136309)) (node (lf 761883) (lf 14966636582) (lf 761883) (lf 761883)) (node (lf 3424537) (lf 129753378816036) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11208417415) (lf 3539273) (lf 936839987327336486) (lf 11208417415)) (node (lf 11342766245) (lf 1116976278525132824) (lf 11342766245) (lf 11342766245)) (node (lf 7822338331541218279556) (lf 136351522422836) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676933) (lf 116012436029496) (lf 15906676933) (lf 15906676933))) (node (node (lf 95117487743109) (lf 878307490117713936) (lf 95117487743109) (lf 95117487743109)) (node (lf 8707709976289488486540) (lf 918834384642424860) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 131405666967755) (lf 113263120072776) (lf 131405666967755) (lf 131405666967755)) (node (lf 139654017630414) (lf 78074720927756) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 12013723795) (lf 13691805772) (lf 12013723795) (lf 12013723795)) (node (lf 33538661834773) (lf 9371900839435329765406) (lf 33538661834773) (lf 33538661834773)) (node (lf 9003002017000365523092) (lf 950357387305697292) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 14093884496544902529118) (lf 747675607227482126) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 85837127663780156267462668) (lf 105562780467216) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 66524279021593) (lf 900818886352863278) (lf 66524279021593) (lf 66524279021593)) (node (lf 1728667) (lf 16376291444) (lf 1728667) (lf 1728667)) (node (lf 3178789) (lf 134151828045866) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138823) (lf 3457327) (lf 130854501072956) (lf 1138823)) (node (lf 88255274414894044227608610) (lf 954846689523630104) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 35738221912093) (lf 954873077803057198) (lf 35738221912093) (lf 35738221912093)) (node (lf 1843423) (lf 950357389050527782) (lf 1843423) (lf 1843423))) (node (node (lf 84122371432583) (lf 3473751) (lf 7231970450385677025328) (lf 84122371432583)) (node (lf 1417261) (lf 9372062965723380514840) (lf 1417261) (lf 1417261)) (node (lf 13490495625) (lf 9371900852629469298742) (lf 13490495625) (lf 13490495625)) (node (lf 15369576617) (lf 1071972723750453328) (lf 15369576617) (lf 15369576617))) (node (node (lf 113810124972175) (lf 11275624488) (lf 113810124972175) (lf 113810124972175)) (node (lf 35737416622121) (lf 1144026463994478620) (lf 35737416622121) (lf 35737416622121)) (node (lf 53331750395977) (lf 9371954912317672259668) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007157) (lf 6272631652368769122316) (lf 2007157) (lf 2007157))) (node (node (lf 954862087250813074) (lf 819734300642738192) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 134702322573461) (lf 7084369471799921393704) (lf 134702322573461) (lf 134702322573461)) (node (lf 1826967) (lf 950356287928270862) (lf 1826967) (lf 1826967)) (node (lf 3326211) (lf 6493992585651732906004) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483134469) (lf 3424567) (lf 792723698129174564) (lf 2483134469)) (node (lf 30239724216359) (lf 92369177608216) (lf 30239724216359) (lf 30239724216359)) (node (lf 17047224502) (lf 1117015860944044078) (lf 17047224502) (lf 17047224502)) (node (lf 1892581) (lf 1071979318270083114) (lf 1892581) (lf 1892581))) (node (node (lf 7379454317793767399556) (lf 3309923) (lf 936852081955274808) (lf 7379454317793767399556)) (node (lf 59926672416781) (lf 954855485616750620) (lf 59926672416781) (lf 59926672416781)) (node (lf 59928551661581) (lf 14227767354) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943819) (lf 81372987424776) (lf 16040943819) (lf 16040943819))) (node (node (lf 26939175837705) (lf 123158389325870) (lf 26939175837705) (lf 26939175837705)) (node (lf 97318390276241) (lf 900806791724908574) (lf 97318390276241) (lf 97318390276241)) (node (lf 114912724066449) (lf 950350789967396872) (lf 114912724066449) (lf 114912724066449)) (node (lf 1117027414004498612) (lf 792710503989641228) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1253401) (lf 8264898028930557345808) (lf 1253401) (lf 1253401)) (node (lf 11437512781245968695334) (lf 9150512894450206359592) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 15101272277) (lf 1004399483859370004) (lf 15101272277) (lf 15101272277)) (node (lf 3408145) (lf 1098959680723943444) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1105927) (lf 3506497) (lf 9002857874867945439268) (lf 1105927)) (node (lf 31338833174565) (lf 819738698957897752) (lf 31338833174565) (lf 31338833174565)) (node (lf 1613893) (lf 7527136372163099492404) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 116010422566962) (lf 1876069) (lf 1876069))) (node (node (lf 15944059559941) (lf 3187075) (lf 15944059559941) (lf 15944059559941)) (node (lf 103915728511141) (lf 116553870065692) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854109071898132676) (lf 8265096213702441074752) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307430383788) (lf 8707601867903835865096) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 114910844559501) (lf 1008911880586788928) (lf 114910844559501) (lf 114910844559501)) (node (lf 133602945179827) (lf 7379562407478526738462) (lf 133602945179827) (lf 133602945179827)) (node (lf 48933972254741) (lf 1098994316682887176) (lf 48933972254741) (lf 48933972254741)) (node (lf 2039929) (lf 9003074034455920082956) (lf 2039929) (lf 2039929))) (node (node (lf 3959676955) (lf 98965710602256) (lf 3959676955) (lf 3959676955)) (node (lf 31339772715033) (lf 7527172396562072010796) (lf 31339772715033) (lf 31339772715033)) (node (lf 1007643) (lf 14966718512) (lf 1007643) (lf 1007643)) (node (lf 3375389) (lf 97867675353126) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13745036271623) (lf 3490125) (lf 8781496947082539794470) (lf 13745036271623)) (node (lf 97318121808009) (lf 7600923333064909127704) (lf 97318121808009) (lf 97318121808009)) (node (lf 1630279) (lf 900819985864540214) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 130856044576824) (lf 15369543845) (lf 15369543845))) (node (node (lf 774698310208405636) (lf 1008895936929988632) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 26941189349391) (lf 105557411708956) (lf 26941189349391) (lf 26941189349391)) (node (lf 131405532684431) (lf 136352864600136) (lf 131405532684431) (lf 131405532684431)) (node (lf 7449976881) (lf 81373255860236) (lf 7449976881) (lf 7449976881))) (node (node (lf 46731190509587) (lf 1144030866671910996) (lf 46731190509587) (lf 46731190509587)) (node (lf 64324987412501) (lf 94569274638376) (lf 64324987412501) (lf 64324987412501)) (node (lf 680007) (lf 950367282910494732) (lf 680007) (lf 680007)) (node (lf 1040505) (lf 6567833601843698991118) (lf 1040505) (lf 1040505))) (node (node (lf 1288081172555055126) (lf 9371864802941729341456) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 33539064487963) (lf 12080021550) (lf 33539064487963) (lf 33539064487963)) (node (lf 9224371956932425629850) (lf 950356289404665892) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3309861) (lf 107763951239216) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204363) (lf 3244337) (lf 134154378182736) (lf 1204363)) (node (lf 99517413531813) (lf 711652307095502872) (lf 99517413531813) (lf 99517413531813)) (node (lf 11658617006051033448476) (lf 1144024264971190318) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 1843297) (lf 1004406082137194534) (lf 1843297) (lf 1843297))) (node (node (lf 84122371432581) (lf 3440987) (lf 9002857881465015205936) (lf 84122371432581)) (node (lf 59926672416811) (lf 819741997224149020) (lf 59926672416811) (lf 59926672416811)) (node (lf 7969930299079227113608) (lf 139650191573046) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 126459139653800) (lf 1071986468652433516) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 7600770206283894702214) (lf 98966985670702) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 4362477615) (lf 14227767324) (lf 4362477615) (lf 4362477615)) (node (lf 5436448785) (lf 139653010145376) (lf 5436448785) (lf 5436448785)) (node (lf 64328208916533) (lf 6936714439023520940044) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 2080579607) (lf 1116971880478375952) (lf 2080579607) (lf 2080579607)) (node (lf 134702322458773) (lf 100066832859176) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798002143725928598) (lf 122605076414478) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3178761) (lf 8707601874500905631764) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630814725) (lf 3359035) (lf 9002803831672416895012) (lf 4630814725)) (node (lf 88859811084653856798556166) (lf 7822194189957278826520) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1581121) (lf 1144050653250650158) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 122607358115888) (lf 1876131) (lf 1876131))) (node (node (lf 2885804043) (lf 3309933) (lf 7674728343549600366652) (lf 2885804043)) (node (lf 59927477723149) (lf 94561087356956) (lf 59927477723149) (lf 59927477723149)) (node (lf 100344827939109294114947084) (lf 1144050653250650170) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9224444023324234301610) (lf 91268592222216) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 82209907429028706310520840) (lf 878307492533633076) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 97318323159184) (lf 1144001175226794014) (lf 97318323159184) (lf 97318323159184)) (node (lf 941365585509941392) (lf 950357387037261832) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1117027413064843444) (lf 9002803818478277361676) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 10330573028832560988180) (lf 7379472327789397770256) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12282388631) (lf 123156577386536) (lf 12282388631) (lf 12282388631)) (node (lf 15101272265) (lf 950367283447365652) (lf 15101272265) (lf 15101272265)) (node (lf 3424531) (lf 8781532965983954173972) (lf 3424531) (lf 3424531)))) (node (node (node (lf 2617368583) (lf 3227973) (lf 6567833615037838524454) (lf 2617368583)) (node (lf 31338833174537) (lf 7822239225953552613400) (lf 31338833174537) (lf 31338833174537)) (node (lf 97926681115943859833552900) (lf 7527172400960118521908) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564549) (lf 950373882530496562) (lf 7852564549) (lf 7852564549))) (node (node (lf 42334217805837) (lf 3383707) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304007577741) (lf 98959939239964) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854107422429315212) (lf 136352327729216) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523735087) (lf 6936768480020026228744) (lf 8523735087) (lf 8523735087))) (node (node (lf 936845489248256136) (lf 12885426211) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1089970077883973778) (lf 105563719991326) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 102762089264516544363790356) (lf 14161117196) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16712130805) (lf 103363622961166) (lf 16712130805) (lf 16712130805))) (node (node (lf 86871821664394) (lf 900799095143612432) (lf 86871821664394) (lf 86871821664394)) (node (lf 35737953542169) (lf 112161729380396) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810635) (lf 14161510460) (lf 1810635) (lf 1810635)) (node (lf 3490077) (lf 96768432144426) (lf 3490077) (lf 3490077)))) (node (node (node (lf 40134925950983) (lf 3457359) (lf 846770192461004842) (lf 40134925950983)) (node (lf 792726454291169416) (lf 105563317338136) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 15503843527) (lf 7527136373262611120182) (lf 15503843527) (lf 15503843527)) (node (lf 2023655) (lf 950373883201585212) (lf 2023655) (lf 2023655))) (node (node (lf 918828891447050372) (lf 107213658325020) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 61026184060943) (lf 900825483422728220) (lf 61026184060943) (lf 61026184060943)) (node (lf 8781650092016033906830) (lf 9150512914241415659596) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 893009) (lf 90169349013516) (lf 893009) (lf 893009))) (node (node (lf 46732801187861) (lf 15033983072) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339638464533) (lf 864783491727212584) (lf 31339638464533) (lf 31339638464533)) (node (lf 974871) (lf 1062972117002059788) (lf 974871) (lf 974871)) (node (lf 991329) (lf 7674692289463813898254) (lf 991329) (lf 991329))) (node (node (lf 10671546511) (lf 123154966773776) (lf 10671546511) (lf 10671546511)) (node (lf 11585104750433446281258) (lf 954863182198259758) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 6510321693) (lf 122606552809508) (lf 6510321693) (lf 6510321693)) (node (lf 3227943) (lf 11945836594) (lf 3227943) (lf 3227943)))))))
set_option maxRecDepth 524288 in
private def p32068 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x72a90dc617243548ae27a8122a453029c87c48d3a1ee234a913c09f012e00a2912c3b924471004910c835243f236c420521d8a9211642ae483391be20ca90dc5c30c4d224646f88910b0148661b68fc690b3216c42c521791ca21fe463887ea42b02140e0521382f606fa908c0db1e1d316e3a183cf18b5483e1a481d0a41b045c875520b8d061a7a904c74d0ec1481e04281bca40b19ac11752038b56148c310516f8a9a45ba3f6c85b0fd94806803901907023f22312c6090a72189241bc8d5106d47fe45491fd91aa1f3a464c8d1119147560d091fca3a7183c0eb8621114a237c0cf91d28fc747543f151fd8b5e183c0eb91e503ed47ee3b487670ca947e600f80fea3ef0c1484e456b8a9a182c2b551f58a9a15aa2b3c4610acd47ce33286cea3e315342b351ef82da0d628f6c1d5081a07aa8f5c1eb23d31f643e651e783a6067c8d381f6a3cb43940df40b7833e471a05ac0b5001a02da8f1c67d23c3199434f51df8e561cbc32a51dd82f646de2a491b6a3b70d243f581d1115a21128ecc5c90395475e1e683b8a3ab237c45251d38fc607da8e8c5c9235d472630b91c8a39f07740878200a37b16a42a491bca39b22b442b48dd91be23728e5c12b03d147262dd86070c4d471e30a81d703ed47162478887910e470e46d8868a38317248d9488991aa22228dfc8db11c146f62b081bf2377221c46d87cca373221c46d87e4a36f15848dac88911aa1f6c0f551b3834e072a8d8c67d0ee946be0d581caa35b041c0a146b58a9a1cb435a8654a35722b43f547d991b61f628d4c1d321ba469e0f591a58fc6237c3eb46d78c2e1b5a8d1c74923431cc48cfc5bb0ec146762d78620843300fc10c51138c1611842b4468b818a444a344c68b0d12167a8cdc6b90dd14666326864100ca09328cbc04901fd1f4e45687d2a32b199434e42d18cce1a72149c20f018a0b441495131859244c28c9c2970d9d464633686cea31f052407b51818d0646028c6c0cd0bed462e359828e8203031414640fd81fa003c08051898c821b3a8c3c5c50b3d46162e481cca3071c4c3b0518180d60942895c63b225545fe332868304e61a728bec211077a1a0c139824a872f08441cb517b8ce61cda8bcc6ad05e145de3558305017e0a228bac68304e6450a425c8c3109545ce33e86e8872f05b41cb9118a2e302fc1808288a2df181c2b5516d81960a428b5c8070fdd45a6006811c90c7228c4314b91a27e1fba555cb91171e103455551678d521b1a23ec47d00514596227855b08b9458e1018661070e085a8b0c0bb025a03828afc6670d3d43ee02885650331233e02890fa8f331e64467515d8d5a1b3a3d5c8d90f55456e21786e8a2b3192437447858f0a002a8abc12d0665455610283ad06a11fee3fd88d710360cca3c4c7890015454e33886ce83ff07fc08e447588a2135423a5151889e197c2ad845ea29f082c02783990469208e14b844f0daa197c2ad84ad0f0e117a3eac8d710451e763ce87d4919b17c426e47958f2a23328a6c45108e9452e038859ea29319f434f51458cfa1a72892c8611197230c4654791841644923c3c1650e16082442e88610f0e1e4441187c5119645141a9514787b61c8a8a2c72307b6060a8a1c06b04994506124824b002e190414a48c18f32230289fc8d70ff51ffe10580530cee08ca3c6c78d0ffd44f640888b98c6a1e6445c406d88a601b427b8685090544ee35482868d631abc35885f6a2731ff4404c8d910111386135820b227208c431b863909c144e6006800f049a1904148513782ca0d3a414c791105144d60f280bd054e106c1429133900e2122898c6b30d9d44be40387a8a25b1144029867708e144ae32486cea2531144029867708e51f1e35982928f2b1e543e3480791ae201a893c75b0e45209646c8824a24b19ac11851238412001c02b83530756093a890c279222d138612680170521136e27085df09b5447e45f86c68f5f228c3d7511d88862c2a88dc7ad10bf234442f51198e220d7a88bc20b00a619dc11851158ab628fa3f9c8d10fe51af632e803b0439033e35e80cf052522d63c688b50c69444e35c82908daf181c2db86248da71b4c31c86d6a223081c02f8301047d443e3da910d91be1f8a092c6690d35048e0918017024928b61f583d507da28b2885c3d907de2962884c27f0cd61a6a883c0cb0d660a52882c6ad0de121b6463886c8d47185c2df853b0c491a8635186370d41440e30b854d0b6e167a880c6170b82189a87fc2050406081c81250fd8d721baa723ce471c8a167a87dc4510aca19cc23a4a1f820a287a35ac6b70d6a17da513c5c70399287e50f8109144d43e62e381cea1ef236c44350f58c06157c0f490f3911243c646a87daa1df1f6446d88a69103128c25d479b8f362202876c5bf0c2e14bc87485df0c4543ae30c847b094a14a427d50e988f6185c29784fa9d8b185c29a86090c453afe7638ebf075a3b12377c6b905291bb637786410dd9439e0e090e58fc6237c3e550e38b92073a0e8c1d5082210020e3c1d10b16071a870c6670d35437e198851f01b6050286ec61503a6436a62dc349077131261a484090715298622785210a3a116a528ca511892320c1e68c5a94a329f453083c914a131261ef83d31891436e0d181f6a1b3030c06385f6a1af05b41ae50d584060862869c04901f1) (ReplayFast.packedGroup 6 0x31260cf8107037a47f462452d5a1ee1582969c479020e4b4462452a9a5521582968c86b09194b3e2df8626a59b17c426f52cb8eea1b640fd84eb259321fc3f452c7899e03ea92ac71724a946ee023804109b51d3e02480f68e2b46ec0dd44a7894e19521abc74f06ae1c52962c66721c2190c39a52c3891e221e443855c98931f9c43e8c48a58311ec27d52bf8952136295ec1a107b6070295dc47909d14ae6023846e8367030407f41af836606ba95bc19f03a607d2273d21709cd4ad643a888a91a7180422c88d324f5470e24491c309714ace0b5820091c71efc471876e8e7f1b8427647398e7e18ec39c52b18b8218aa957c5d509d14ab62b7912d07510fe61fc8864a3a718140bd921308b2474a44ec79311394aae3348470a55346ec0de529f80a619dc11a52918946139a932c39304de0f1a901c5ff254d06468f891f5032211c28f3c05108e1477625284faa3a746ec93d519d83a64a1a8c5c6090c4545c636e84e6a28319a4236513b8f161eb289bc6070c4d44d61eb919ca247010c023856880cf019c2cf510b88d247c20d7c1af005143d625c84e710f221c2411c36b10451ad639486b49893184494f48df8b7a4a4246dc60324c9236630a91e691af180c8ee478786d61e1a46ac20d224523461039134918f152487a48c38e8a48ea45bc5af23a522ce1e48c489163183c90142198cc60862456c20f2281040616381009147083c8c548a1840a45c244fc3eb2215226e104913690b7081c89d46bd84061af20fcc61503f108ee102823a86a708241a9435184120d421aac20906a90d3e104834e847f081411f4243840a090a11ec20504790a261038288850b081c142428b840e0a2a143c207050d116e227845a88bb113c22e445f889e117a10bc203042d0876101821c89d3184427445618a9215822aec5490ab907d630a81f483f718540fd476f8c261dba276c61109d9139e30884e689d71844275421b8406086a10ac2030429211e42d88468fbf22b43ef478b91a21e2a3e1c8d10f851e8e46887a2912f236444d478991b21e223f8c8d90fe121d646388748f77231c3dd47bf91aa1efa0b3c8d502cd201646a8804912b236c44a487391b621ca432c8df112d20fe46f883e909f213c43247a591461e9241ec8c310791f1646187c48c6b235c31a478591ae1e123d9c8d70f6518d64588634913b22dc31a489b916618d22ecc8a10bb1226644f85d8912f226c2ec4895913a17622c0c8970b01224e44c85808f7f22542c04797912616020b3c7bf02cd002e3cb800a8f1f1e3c005478b8f16002a120c205048107de30a81f6a54f16bc310c60f0c41159e2dc860b0acd46c630d91b08c4b185c31251ef842247ba8a8c03d22a146061069180a2ef081c8bb516d841e45b28a1c20d22851a2e107868aa20f083c883511984224462952c68721f91bbe10786ee846b082c11a4233841608ca236c45108d911ce22884728e2b154438a41738aa605ca117c20b045d08c61058230845b082c116424f841a093a128c20d04a10a36107828c8c53185c31446278c2e189a311c6170c450936106824c849708341254249841a09222b7c54d0add15a62a685688adb15342b6446f88a211ba238c45108e113ee30c84fa8c57185c315448388a6120a14ac20f05290a3e107828e8523083c14844fd8c3213f227cc61909f113fe30c84fe8eeb186c3ba435f84220d7a1b0c21106c10d76108835c86b308441ac435b84220d6a86bc21121ad4a8e0d590e2840318741005175841a45d2067c20f019d138616184e09d8b16fc76252a1834a072294fc1f50baa13a28cec1a10b5e183c0e091ff23394a768e78028a537010405652998cce1cd494bc6430d3946c63a891b0a52b186423d859ea527487c3f252918396073c0c39226a39f18748e751bd87ae06848de528f8ab6394a43bc8ad10ed470e8e18872a51b19ac34f528b83560732469c88709111d76469875ca513182429584d6a50f18540cf81f6a50b180c0bd91eca40b082c90251cd8a5a135a435c8d510d5157e2a4817b23da43cc2af47eb8fd647342235241a4e6111a3f0c85b0fc146fe1e89240904f23444134841a37e2102941c765241d4a0622c848ea4ff21e4433527d81e200a293dc5490abd49e606d81eca4ef05e4301871d237949d60bd91bca4e71f64429527190d623543dc526f88f2123240bc8c7102e0c32936c8790f6948ce3029232a36f180c8db526b8b921d82934c20b0745499e340859ea4cb05fc8db52638e921d82930c4590911497e0bf81eaa4a70e8c92983a4a4bb1f9c41b83ba8f27002c4518792a4b7199432a5259833e06fa92bc083038149562a481750ac1494e0278230a4a3029c0e350db8c2a436a927c7d90f6d2236456888c8f7b216c3de487991be21e2926c04301591f1e02080f68387083c3e341bb838615d40dd524b8bae17340f55249a3fa2152923c5750ae60eea922c5490b4e05fc38e86030ac1159e2a68566a487036c2848140a22715348895241862e111a91fc58b0b3a1d82909c5a9242548f683a84b51e51043e0d3861d0402073c0e5810f030a489a40cc85b103148ee11b83baa473231c40b523782f607aa878d1e9037d1f3e30280db0f9e43c40f4418983220624014523583aa10440bc81eaa467036c0f45231894a17da917c17f0c061c748db522d8b7a)) (q (ReplayFast.packedGroup 6 0x2f0a9a4c5a326912ca630c861d1652041c5c154338d0e1bc2a18d4311c5e0b646b4543185860b346b6542f8dda360aa16c0bf28570bdc9bbd377066550a634391428aff00dc10a43b78c321874065806b024d0ed61db857f0769509e01890d4a84b01c403584faa8471acc164916ca6ef4ddc1445421811e213c3d34fad817a0bd41444f9b9f363eb41c290409f370dbc1b68f9aa4430f34910541f8b8618922cec5c303950f162ce87750d0e0f14128541d8e220d72a0dc041028e4f4aa0cc37f06d240d2671c51d19c5505e283850d19c9338e288852119c5505635686cc808f125c334804708e5504e2b090f3246547962d291e4a82316f404f818d0391503e79c9039057a426aa06c28f052a031417951558e164552a05c0470cd2125c23854098d6619c416786d081ff0b3402580fea2d345a407c5407875205b41b053eda80e4fb479982a51e3d4fb615593eca80f3d2482982a321055016a0282a7057240caa02cf3505423c8aa01c00f003e0652a00c00d003206529ffc4cf0a814ff602293fb8ce208c2971c5a325c54fe63de88aea7ef4b749b8c5a326e14fd620888daa7e7036c0a253f18a56188a117c675045d4fbe78182a11dfd4fb615e903085271ae414953eb8f9a1f640f350efa1de07b2970c7d925c14fa635c828ea7cf0a947c953e587964f8e11b8fd8a7c309dc1164c5b8bfe0354982483583ae20d462d50f1834216bc87853df803e0662600c77f18014f762d3922e8ebb1c743ae53db8ce208ba9ecc049033120d641a921f07f94bee30280df03dd07c634392fa83cf079c2e781f0a7af014401453d589d6172c31041198236046401453d3818203e29e8d32f18c94f3e02780530ad14f3631c86eaa7971fa443f87e70c2a041c23c87bf0ba3174427452d9a5b21f929e3c7e5278b036c30292d8a1af16dc30393c50e22435c9e353c986523c129e3c7370ce615a29e2d1f523e205b40288192a787003407c53c18d120942889c5b922254efe17d8fdca77b0124026856889cf1b8c23c84a309ce1dba9c2c04b27094eee0608120a3ff47fc90953b99fe23fd41fa8fde822b120408a84faa76f4a4c20053b58346316c0eb8839235607d2005c0d700150e2e922817f08220d241c550f182f217fc8789234a767010407c53b1894613aa500c77714014e6662d939925b945c628c84a308f245c29cec60927394ebe06d8ef6989305ec2d481d318914eb61a4922318b54eae2998628a753068c9cbc479272d2a7e0d0819f153d4e9e68686e118694e963bb8a04a747104463e53a190d612229cfc5bf0a7618aa3aec5a70eba158293ac603034249d29cec5390c514af62da80852579316e0d18c5aa737211c4495399a35620e29cbc10b26b34d640fa532186923e2a8f2c60108b24c82624c1a323ca436a446c47918910e2e446838aa72b1fcc3d6538fa71e4e5c9ca907905723cb29cbc299055e0ab4799539585420a8c79c538fa71e40e478c82a720594e3e9c78f17056640c29c9c29905620ab4841539185420a9484d538f853a0a6c78f538d809e4e2e33a823496ab1ddc5aa5389833e479494348e38dba11e44714c49810a31229c3c6010ac1124624c84910b3d19fe340867f0b3d4e0e28c91c498db180425f92b50ac131a663493830ef631c2634cc6d0eee31a29c2c67105ca08d29c1c77f0eee31b29c0c61d0c3610f20dfc1a1037d4dfe22c927aa6fb1c744eb41c385aa070a9bdc33505e522364468830a6f31c74548522183420d243a2928324420ee29bbc80910394dd67778eb1026e3d729a9c17926a54dce3ef8844a6e31f8c9a452cb8946042c965419b87de020c0dd4197833600440cb536f8d0609429b6c00f015d4dae2e09208a397067c0e985a902f6180c9548561110a223c88687e1239607d29b4c1f7237215829b3c7d903d503569a187d68017036c06a845b109e002a9b2c04b01ed4d8e0658028a6c30c840a1535f88622cc28a9c6b322a54d7699e8be8a6b72fb43bd8be8a6b34b2427653578bbe188a9aac7e723fa06f29a9c3cd037d495e1f79256a6a30314148534f90661f2a94dc06525354d3622a85f6a69719d439a53498bf618829a3c58709f14d16190810502854d0e88692dca68319f43338654a67f04140fd533d8efe2faa99dc1d703f14ce602582348d2f1a4434b8654a66f19b43568654a5b7041c96d84eaa66b041c0fa533390be116a998c08322694cbe37386e50ca94cb622c817f118d4cae0bf88d2a63b1dd436c931d09d94ca6014932783ba0464100532583a607da991c4830b3d4c862ae92b509814c7e3008881256a157298ec8830fda07e298dc7d7221a21e496fd2df03e94c6692186f7097d4c5e88681f8a1c3199c87086430e6d4c56339846ca62712a426f5311835202c2987c0c101ed4c3634090e0a61706ac0e7530988f613e2983c5d3097d4c160e981eaa607128c43253018b3a072a97fc67308e54a4623c9290a5fb11cc33784dca5f701ac12852f98fc6188297bd1b10d3d4bd605281c6a5e71d243ba52f1814a073a977c5870b360732976c6950ca94bae33b914ca5d316740e748ab90fe22aa973c1a7039d4b8e9718560a5cb49ec971d0f725c3229c31052df8afa13a296ec1d721b54b6e2ea81f4a26f16dc89b52d98fb207a296bc609220147fe8ff9202a38b116430091c524f5) (ReplayFast.packedGroup 6 0x19ac118800d04993516146828f001e35126b6c10916d5358e30c861d1ac5040610781009ad3186430d86ed000a228c6bc8dec838703140e146bf8d7e19526aac1532535354632082909a9b012c9fd4d458c7208c26a0c0c5051934f63358d35809608c22bfd16b0afd309e341824a96531e8c40549d18cd609ec4dac0450461213613a843a9097186c30b86c787f23372353c49b229117a624d80b088730f5c62444218d520a22002c61b0c3a00142118438800b10842f3831b0009179e30d86170b2f31043bd8c38884310849ff45858d0e092a210c00506c6186430d8617165210846d18e4306721bb474385851c660c144e845858c32186c3768e871cd60a5c16182c9058e380c35382571c3d10862f385e91ca2001440e8b291b32165c21f8253052e0d8c341824b049a019469e86c7286202ec016812b0b0a1082378c7610d39108621080e10b2b1ebc42645858bce17a47288e3f000a207430c85950c3616140f28db7073e39543b0875b1a4230f43718d108d8f45dc406884b083a0fd41de8e3a8bd3179c5948d990b2e001412986190c3a50cc3438e2f04960ef471d83f5196a30340858b528bcf165c594800506c6186430d86ed0d8e1bc46138e0f000a094c341824d003a186430d86ed041a17a42f3822b05b61a7435f91df136a35b2613cb291b1a0d8c002859706721b1c6138d2b860a374a4e2c6dd18551bc61b180050d8e084c37880050c32186c37687f90672094c341824d00ca34ac1328e31060a27141fa917d1cb134ae19c8d39060a27141fa917d1a811fe612987f91cf11b1e30c861b0dda0ce4129829705860b2416386c71cf2383c3fcc265076e3552363c6a70de6382a353c6190c2e34ac73a8d730d4e197401b821d0ff2230436384ad096a15047384d2b84a609941db86190c2e349c6a880370d4e197410e87f911821b1c25684b50a823532378c2531b3e364413283b71a55165e5948597000a186430d86ed0de20ce46f68d8d184f186430b89d193a21b743bd8c268de31bc45958dab1c560c0471b4b2b96560c1c1818d949657364c1828e108de30b0c16486f116561bcc7134b2b860e367c12b8d908de338ac73c82571c1d165e5948d991c2a165c18383011ca21bc471745978c32186c2cb86ed1ca1165e5948d991c2a017c002881d052e19ec59591772862165c6db81e515b5165e70a8e3f0b2a165c1c98e3b078e0eb46014b2b90161e3412183ab27012ca630c861d02460ce46eb49bb80d609224dac5e90c3618741ab843c93631a0c8a149a3808602c240fc03503ca35a240ec9a3103e38fc12b82651039268e1298df91bfe096c1338df3076e34d240fc25304aa09841318e1b076e351240ec2531c2a0edc69e459380ca093221dc06504910ede032810d8d060932002c00527fe164c2254005800a4ffc30c861d0672048c0868d8d16562ca2086c6190c361bb430e8123137626c44d189b5021a042c6d5410d8dbe1b745c14005a7fe164c00280d3052e0d8c10f937b066a0ba488283b7021a36ac37d8d98821b04342bf87f70f4a1ebc01b86190c2e02ec21d8dd7025a0bec17f80e31c5612b43828e9904ea14f46aa84850f670164047443b821a15fc3f8881d087e455c6eb410d9bf2383c6c882ff02190ede1db80cb087609fa086ce0f1bf210fc30c86170176455c096881f103620743c687a30f661eac4678df304ea34d40168059011e038c0868485095a140c29e8e069657186430e8109020a2caa6c3cbc31aff1dec5df4b919722233a6bcc6f31bd10fe63bd8ce087ef0fdc1fc4d6d849a007432a4d698f5e03826b3c05b2879357603286870499356630c861d029a048a002c0050b27108c9ff42418f061df468f421780b60902002c005042d10ee30c861d00c6049a10bcb3f1bd900ee3558288800b1bec00283630076085c3f7913f0b260b241638d7f0876359ca1986f31b0510ee16386190c3610ec6ac942f119f017c183943c88770b1c30c861b0c3a032c09181270672015c21d86ed0756360c33d82408b2700ec1b18005042e1fbc40386190c3618749ff83390246164c3768dec8b270a5c2c991771ab20b7c3798da68b2735a416f86f31c6900ee0029435052e0d8c30c861d1ada390c2c982eb1c5e00ec3f7913f100e2cfc72891771b320304093806b00ae3854181943c8b2735b416a85928cc301940144593818a393437786f31ca100ee10185930b2a165c2c28219042a458c723803b1caa13544678db6842f080c14b8219042a085c018803b0cc219746e282df1af2349c6ae94391b0d37166a88dc51d463a3ca1cc565008d358e0a48122800b50d46b194390009441633e86190c364412002c61b0c3a001421c53ff8c36187421c40059bea186430d861d087e108c0028339066a048c3768d911c1e0c1459489b0800b37d414b86190c2e18746fc82eb167e383c35582f9000a048c6c880bf26ee04d49ff8e06800b0be435582970c32187409480e926ee0ccc00280bf103e36443c6812700d637cca1ec67b047d2cfe30c861b0dd9274630c861b0c3a2cfc616810713a12cce3559376938b186430e8b33180e041c4e2543b8d921952a1cd4351ac60b1c6fc82d52872382aa19c6190c361ae4a195439a8721bc630c861b0d7219f437854398dee383aa1bc0cb0ddd50d610f94350ef6185c5df54358c36))) (q (q (ReplayFast.packedGroup 6 0x1e6c42b54758a0e2c6a96ac17525a9292e1ea83e107da292aa39c3eb07c22e4aa38c7bd111d517e251945ea8df39bc71e81351b3951b6337846ca8d708dc61c52618a324982a34c6c51e1d513e2df944ea88b51142ae5467a17e12dc7a3546588f2470aa31c3211489518603a9456a8bf1424274545d8b1e1dd2a2dc6c51381516631b86eaa2df16dc8b754578b7e11ec297849e88fb114c23e4c4587ce0f6c62254558f6a05023d5c1050f7638aa3d0c7ab0f41514e22c8cb6a8a3443c0a0529ba65e1dd22bbc6150946041c284929b03ea15dc44a87e4822b14cc08a544f8a5e188aa26c6650d35512e2518094970f0c7c1968b86a893141c08592e2a88f141c08581f525924b8aa22c87f1115510e31f86510e6d51060b084f502b550fe14a82eca87b012c9b44f9b9f36412485283731f65093e344824ea70718dc9c154398c8a193c3aa91948ed7193c32584550ed546068c0827e9bdb1914229864b08aa37b2a1ac0c12867018c08e52eb80a64baa536c6b30529226622c8a6c8f7f1efc44c543187ce0f6c625542f8c72190434e5417809e08ca1ddc8330775501e24d86a0a70f43dc9c353fba80e0e8a9f8c0c102394f960b6835ea7c30924125806f0d111306105820f05d112f625e85cb09814eb6848836f210d4dfe9bf83ef07b62e6a955c49525554e46082832102814e3635986cca7071904366537f94660f6452f537b820e13a2766c9d11d994cd6766900c9f6b19d416c8d349d9b3e4c0dc8ecc9f630ef41b04f9f833e4cd21e0cfb51f3e0d9c7d843bf87820efc2cf537985be1b4a9b8c63b0c921b329b4c67504654d8624084fea6a70914014533fa6f2294a990c1f5020613fa255c47b09554c1e27e84ff08f61512956d1f50b724ab2982c20b07414c0608281f8a5db0a0c20152e5865a0cc44dc4327863e0c9c51c52e38dc24ec2950c00d001e047294dc4a3020e07d496484e8a51317349835279818a00a292bd03d1c9a41ea8e2cc5d0e3a33627bacf811ed60a847ba51a9852218e411a519588a6153c2cf40ef81d203bc0144f3f8b7a061c9504ef99e7e156c77c517d8b124c028bbc211041a0f1a8b5c58f0aa20d7c1e3509fa12e427c2ad8fa6910f127c334914c8913018c02080b0812b152430088948127221c24440018126000404a516383564bc2882c3a907421c441b050f5921e244401450b5835202740e44fad8a66188c2c3858b09f617cc1004ea38c024dfa41ac34910693a7e0eb93ac9d33181493c4e8f83424d4a73cc5b524ad39d62d293829ce316948e246d18d661b42735c29d1f59396628894169cab0dac8aa4e518bf64b8a726c2992721387e0d1933e8a9717fc98241678a96059a339c61b1c3d0ffe33983fe9aab09c46aa4e438cfa465271fc60927e10f1603783c481ff031407f4e3b808a4f8210cc5c124c5080e10182189c6f0b244514e358b4617ec97245d78b6e175a719c39f271938c60d5859c9c5f128c87a4e2b810a4d82713c1a7039e473c9134e1f8a9e114c2e487490b3d386e85c8f41096e42d270ac91d0d8a25ba708c6450c7a1a72707c45108aa4a22705c5b70c0e47c2703c45108a6191431e85bf0a76127c054869c9bff0ce46fcc423089537d630486269be71b749ac476b8ed617da6f6c6e909fd37a613b82309bc30ce42254ddd84264fb415d94049baf1f840f74dcfa81a0baa6c8c6031b21369e30d854f08a636563a98d949ad317ec877934891b719546b18d690f061dec6d388da9b8b09e49294db784f234f26d3c98312c6261c3a491a112ea369c2e485c511fa25a42908db7086224426dbc5fb116e25326d3c975129a186c3a4854f004e114c00e859f24c61c5c21889111b4e17ec2d18d9f128e4b743f2910d21ee22942b0862102ea148429381c712d2029c4794dab8a4e4fda6d3c42f0369368e0ea88d691b735a43c186551ac6236c4b14d9f8b92153c229874d1b2b06ac2cf48db8ef600542a7802708a6260c4a1898712121d2430d85ff06be253420881d511b616ec2cf8d9502ea064c0f581ab034e1f5c4a393431221365630d854f0e92114c013835f129a242446d85bb0b3e250c228801d0ada15a42f084311b460f140bc842f11fa251c6ca893d25ea4f9448c48db921207544a18411002a009c0cc89750b4605fc7c58d9f11b5368e2179321128d367e1b58f8c9b3310440ea81ea9b2b114448888f31212253439e894703a617fc208856925ba182c3f2896f0fb249e26c9d37103ed36460bf81d326d1360e20a8d828da30b243684d8d82f623626c1c17f0c0646a26bcc5c924c535a64bf86549ac71dfc4bf495192a211644aa44ab822212ac27d4d61a82a1b3435787749ab311e42d9817b11a5175e303856887ff159423943fd87fe175c1fe4d398d1e4bb246bc5a911ad34c60658d2b8d720a425e5c10b03f111d6026866f08e92f1e3bd8cc08ff301d40a245e79ad2374c2f393ff0ff2358c6c647f98ff235841538de08ff3001430c861d1b1a37746ac81231a620cec5bb825f22ea373a2f3c7f91ad200142f38b3f1a5638dc7438301054e0a841548e2b1b06383c74f826b1a992cae3bb8c368ff335a4002861b0c2e1fe45e5877b178d1fe60818b3f0ff20c145958e310d0609cc6b9824d16ee37d403282651a711fe671b83011c5635cc1398e0f0ff22dda6b9c68304d6) (ReplayFast.packedGroup 6 0x4b7e0ed8200a57f3e348f78ffe9f5b041c9ea94548e2b1c547514e1190f244340e994bc88fb14cc7d641138352044c1004055814e171c3058461222614dc02a849f030e11f407592be9baf072c98881c698030b8469e479582ca156c38581830f2a1c920c0c16503011d7e011801501f51cde333875f0e6d006600c801f02410d666eb888e82df0d648f7816f03912b3619c80a721f2069460081a92942384407792df038e2b34a54800f2a39528605381c721f206ac0d28acd0b8e5284a408221033154766ff8198a6371dfc5e04f3f8416083413f4acd959a3006053833904160834323863f04fe1a72566d31b159a192c32786450c7a236a566c0a71e7e2b3407781a924512b8e3028d0495c3032c14a4acd814e0ce40b085310a7614040ad810328ee43e40e392df033a06ac0ba818f0896101ca8e95211802547c57e81d7276a2b34570944715c5547e0e992e11872343ca238d04a5c316b42ff92e10a9530066008c9315ea547c6475521987a34445928d072a3f074ca23551d96e61dfc5b8551b83ae511a9fcd3f90281085e89f87d5042e18c41a9473384161ccc1195519808a545e3358232aa2b1dfc635551387ea0c22a4cc0cb0519505e2a9854d033142f6388835aa163069c8e7820102be076c91350ab83ae526282bc39f282d413e922817f111e1f840f34f1f801e0482156c2ad1e3d411e2ba857d09190db61b6904721620de4855436d86da415c1b390bc86db0d941b6904eaa230d241e59066aa1f0f2c11b834920cd54362938e50aa0308dc186448189f213f4240811ca3530e34165950106be007c8d440e1806a0794070540f8176038a059c06504da02ca156d50d281e0ab41578f48a81f543479e82b9281d543615d82bd05623ce278fd50d1e3e3c6415f940e9e3f0ad478f550da07a3c8c1599052a6471a249914a4b887e292c52846bb8d760a3aa85c17911b14b7e0d390f8a48721e488692de89d7128c284810909d649b4921550982d6064aa83c54d0aa21cf2715c5251c5554163a183d92475540e3a982950d761dd27d6c1171f5a177c2f184fb0b36080290bd2170edd4c662518509020e181406d81d303ea52743f287e910e61eec98c55018022003c16582910c920d7aa7fc35906b600643218250a9fb04a4a658525198d4fd60ea93f4821f043c0ed8e26a9f705ec9c4534ba6960e92a7cc06504e20932a7bc0fd24214c860ce859b264153d60d5874d22ed53ce1e484468d271a4c34691faa7ab21e488692da8ae31fa49ea887f0ae213b2a78c01b00420472885c72d22151eae3d587e8a21716ec88552e38a0e4b8a751c5a51d4512260a38488a16b171c85a48238072208a6f9c1a31be5504e301941291a7143446953cb8a1e4f2a273c50309cd4cae2d2932aa587169496151d38b52474a996c5a526594aa62d492a89ab3141c6ac457b8af61dbaa77c39529db1c4439e54eb820e0414614549d820e52742754817820a0c6411b88170fd153a61398342a9cf1e0c66c54e58f0633522e7c10b0b9d538e3bd8cfaa9c30f7c1e68c84a9bf444c67b4f1f856e3c7a234d38b08d208d2a6ec5530aa20d72a6dc77b18e5230e1eb88c2a9b31dec54c4a978ef62a5aa6bc77b1a2553563bd8d20a6c312949b054d38a22042c37093d503f533162908cc48383020c0e054d18a4e4cc22b5c5bb0ad544d6044913483830f5c0e052af90f2443408381fb03f215f49574c45833e07ea52ccc45149e0f3c52c44ab8a6212aaa67c31902854d362a7934ca99b444c541534ba6960e82a65c5210a4e2792a64c4df09b612942a1530584224c12a63c3ed14ad531664a871d189548c603a81cc8ad31864918446b88d615a2a61c10b13f54b6e08392db0afa13b2a60c1051c5552fe0eb93009157129429493088b9f1dd436c93d503f2173c2ea8621115613aaa5ec4a325bf041c96f53d58fd2443443f88a527a933162888cc4a9770e740e352e98b124ba2a5cc41317a952de0bd8560a4ef067c93b54a781a6529a93bc3e724ed52d62099450a29b148428e8cc28cdf19bc8a654b3854a3f92a58c0310cba086aa57c04f03310ffe02883fea95b140436b54ab857a3fe2535c45915dd11ce33b84729133226453554a982b60584298812680ab171c0c68054a94f056c0b081030a0213a2a52c25d1acd528e88691c6a8ef14dca3b54a1843e5202245c4790a06122aa32c4a328c948ee0d1923aa4bb068c86d823724b9527e0248194a93b220c3f681f4a92b143423c810b2929526e10f833705e5477629691dc99d714842888ceaa933068c0fa54978c9a1b3aa4ac6e126b11cfe23c873ea927067c87381f4a92314dc23084d8a91f018c014548d89fa324aa45c19f0346298aa44c0db08b2231aa43cb1f161e116458a5453995a514c658548593fa27c422c89f4a5fb4bf426c5483863e0cc44e75481814a0cdc0e7827f03524dba2e5c5cb03d951fe050818b038d51f67628cfaa8a3181406f81eca79f30ac08389cea77b51440fc47338c7a00a22b7c73308d311a42b75123894a14b426e4a0b865a2ada504ca0b043e2822233c0d903d901562339123277a4f3c02a52918a064a424c5c331063e262aa3dc4610b7211f404c849ea8f3042c275547781e6058298dc53b0dad4c5e20a8afca3eb4c5c428517b8ad245ec8fa4857820e128c98d81ec8f37)) (q (ReplayFast.packedGroup 6 0x1fdc07e80f70436007c25483810332135c2b18fee871f01240ab80fd01ee12b4266801f0332064c2aa85bd08be073c8f8886303561fdca0e821b06ce3f820b4c2132b920994360808b2b9600c403a82a5057a3c0c1588fdf0cba52cc14b836329621fbc3fa87f7107a232c43195351fd2055c2b2845b08be12142aa90f91f0e01241ce838f01ee408c7f0801f02d20654974912704e63f4c1d683f1087e0d02893d26b0d4143e61b191511fde199c1c88fe102ca085c7e98f5b84e6482a2b2c297095a03f20b5c1290292055c7ad8fe900b25084a9a408b8d820a94aea808b02d64f9c0dc8fe282d70a5c36094b305620a9415e8f032baa022c026803100ea3f7c32e821321f2086c3f787f5119657240b48fef073a15920b4c7d5036e451c1c78fe1224e15540ca801f02c605ac0b480f72a3e557c1d584490869449e3859126a28f06dc0cb81930aaa058c0b68fe10e16451ca8f408b854a0af4781804d006201d41588fdf0cba1b0414b95d31f0e574487c821b0fee1e94ae7808aa1f30d8c2b2902307023f8a2b2c04d0aca0ffc0cc8197034a43e2ae9c2a5057a3c0c1588fdf0cba574c1b195ccaba7013401882972ba6086aaeac2651fc5574e3fb87a52b9e022cae8c129009a03f498784c91eb604cc7f455cf80b23d6c8c7c0c1231d573610995c903720dfc0ba8075038e294aae5d01b1f9557267e382a51fc55706ae08f0b1e060aa478755c79f823f3c1548fc8a0473fbc1529022ab8b37441528de6a037406c1528fe6a7cf4f9c7c354b3ab8a0aeca5955c59fd60a8480a4de9808a37a2ae1d5c31f820ae47f255c3854e0a8c7e44a87896e156c543442b889210aaadfd5bf01b2037458955c1ab823fac1539014ab830afc1558fe4ab7f27cc06f899eab7b56f478182991dfd56f6157829d1f8156ee14b86d2ab730a5c07e538b87364e2aadbd5b7056e0aac7ef55b79fd60a747fc547f9e0a3c3c14f8f02a48702948714325820e074c06c83250282172e3da87b724861f642e55329834e51fcac681cf039614fc04d8185265149269248446a6af16fc29793572611568ead18ea28f73180c0bd840d11b107ee2929345020a1ed43dc910d10d6411c0fd55b58e9a17248afd15f0ec1529e23c84a3294e2202ad9c33b014a056aad8c4790a1e13b2ad7c5ed25e556b640c8882ab571d9462955a99c7a38e41d68e12ab4f05ec93d55a58b76498aad1c88510f24a42ad0c603296d31b62ea8c6ca82705ec2d49412ab3f1cc42b5559d808202bcacdc01701f15666301817b03d1565e2e29262ab2b443499255938b92043aac8c49b038d45f68be926aaa13199c988c67f0d3d489e0d391cf2622489aa48c0752309215e0e980db0a12215aa3dce110fad11960be9388831317143a492630e5e1cac349929a81e303c42f985e30a6e444ca48805502d65424075947b031103c62f985e30a6e119407884d8ab1f1294875847b09b2051c24f511189ea1bb282bc67520ad124e2cf8493039d228689f8807222218bc45046cd8cca1b32a76c74d0b921d8433394ecab1b02ac87c558b86325402ac4c31b0dc20c32ac3c1a5030a4762ac2c77f19bd45f68be92e92b0705d403a8e70ab0304ac0de557faaea2d22abec6a12af709f40e3557993da0c84609557786423052abacb730e3a2db2ab9cf0502563b0aab8d11b01c9365630d8d9480cf06a4033556daada3f0aab7c2ab2059462631b9188aadb3f7c1518f04a6fb280c9be89fca38b471466f556b8356069c21a55698e9a4682ab3c5b302f606f43e8886d24dd55963f08892aac7170c8b155618d764fa43ba51878d3e1a743a69186aabf05241004e4daabe4e4c7269078aabf40e4829829f206155762d4819f03a605fca85938906fa3642959c1a7039e389c0a692b2a1cf020c2d490e7016d07760ee8200aab700441b0555984be3b22aabc42d06c1409e132825f204d555633e86ad11b5554e839825720a155461c39040aa9f0dc41b6554daa9a0dac1c09042aa9b41241ba90a4aa9709e4902554984f21a7aaa3c51b25871164961535988f2143c0839358aa8b199c6bc54a38aea528c3eb525f8c06497aaa1c5c90e92069c30e921b0bba17842f1859f25e601b41004e3b85ae38eaaa0d1d12546010c0cc523b879648ea949c0b725264bb2718c5c903561d3430b936b1c62486c89292a3072e177424886670cfe0f1c13a869ea5db075420992ecaa7f0bbc1cc82ecaa7b01c4126553b8352027487c55398f26203a3f5c3c90fd6436aa9bc5910b06073207ac17d079a1c52076c0ed01ea00a2a5cc40d29711afe2a785510bd617b435f4383aa6e3e3c80c8383200d54dea9b8f8d06fa3e52a9bc37b0712403a393c65f0e4d54d6258848708b554ce24a846c90b7201c42d51258b8618aa393c55b22ca449439355318d520a2a9dfc7990e452e465c8821a9ec354c47fd93bf1ec154c6a9882ff060e3f52a98cf5d05fa3d62a97cef70f2a3c1aa96c32b176954ae07b80c3040154a600b800f0161549e16789d0aa4b3fd412a8fda952f1dfc54b4a0194021de45025523802e003c0565405881a2f4a9f6d3ed280a0afc1548f16aa4305940c1551f8e160d4aa8ec0170499085e1d68216a97b095c10d41bf87a606fa90ac5b3242952a644a88e10edd07be9b981eea943018c9dd5455834e073c7139311829e) (q (ReplayFast.packedGroup 6 0xcec97a864908960e7439e49a583a604147fb4993a50a1c5c26685c12562189c2f085f90c122fb4218842f25e619f43338bc91482133489b89a515362b045628a9f1592075ca238ac70a5e14cc5618993010a1e6a4d2c4cd226e2f9c26685a9296e221488692bf134a4e7c34f833b0896101c9558b30934b269486e89bca57f472c59852ab83a6235a942c4cd04322fb2820d04104aa421a936c1d30a9648968d281f6a447126c2a251f58e8a1d94941884190821dba849d1ef210d41be1cb83c6a0cb09d41db504baa720a2281dc39b045d40a6814909320de09548255029a0ca40ec12d9028a0cb095c1309064899b13349ad5165a3d206f2461c1a1118543c61e690f09b8b37141d151479d8e10ec7ec51279ffe48648034fe78182434a715d10f1c550e2e38e83cf07153f8605392292a76071c0d293d697d30d240be83cd257d13365f484cd1fce4d7c893933d17a6246c48e85110a422f8c5ec85c503121a645e49263179a2ddc2178fe117a1449e5e99349114a443496e842f17a113362668bd5085e13345ea935f17ce449c5e68bd115962f4c214841127320d245f590010e92467c394835aa24f2f9c8d1935ca1f30f347ff50678bfe074c97c90daa0bf0f4c811505ba74221f2811c1a120374a148f492129ffb511c283857d26393fde19080db2779064e3988192836b007401381b523293fbe04284790212143c0a1926d09d93fa692492149fcf13345ea4fe3a04e3b627f0d0bd1f9b0eac11b8fcb87960d246e990669f8307d445285750c413e1e1a483cb214d3c0e29b84dc9d832f445e68bd315962cc420481d50fd53af68318f79060241e26e9c61b0b0a56bc9f04d8da0b6418c1fa905e9aab0144237471582fa1c52600c1d30b5253ea465c5af038306840e04857a4460ed241cc839235642aa3fac023004e077c9a6475d8e861d723efd28303aa104442287df24bd1d760bf875c8f371804aa3475d8c061d723cad1f5088d19660eb94928bfb180c6c645658f022faa2b1c60510ad134e042956681eb021407a44cd8f062fa2254c1d32711120637195a288e715cc9124469979a29045ea8bd1063e2b2c0bc8415088e2144429883f0fb2492c9078bd288571e6c22343f18bfa18821c7c6e309d5060e19887ea82d30daca8f40fb8d5a4642032c4810245014e03281690556014c77f80fb1f960a7c7e18297071e0fc2029c0fb02d20aac14f829700a63fdc6db8f0c80a710ac0b4829f052e19dc0299117229e08d41298363071a11a47f98f891fe2059413d826f1d863f540dc802f042e016c3cf87c10122060c242855508e5127626492aa88d30a5c890442b81f605a414f82a9052e40448908ff4871f055c26480fc81f7019407d8169071e0a5c14f8fc30892109a046c1b7011903ee07d8033071e196c0b482ab053e1b0414b866b229e10aca3f8f091dee552c0dc836307360e34a978f1288570a5c335914f0066196c0258d3d26724e2c13c8363071a3fcc7c48ffd1fe206e43ca40fb82d20aac14f829701f6022c7618db71d4d03ee0328ebd00ca0a5c0b4829f1f860aac77f80fb09360fc637f8fcc81f709f407d438f82d20a7c15480650d82571c7fa82790d8201941c795c682d70a5c69e416987e23f9c32d8169090a01947e0829702d611a4215920488d31b040328fc102d60e3e14b8d3d2b8105ae0328fc102d60fc47f3865b02d212140328fc1052e10acaa580651f820fc47f3865b02d2121421586c1052e56dc1c7947e88bf00f48b2442b88560e6401e8f8687e301947e0829707e2274476043f19fc601947e08297222e0fc40328fc100a60a5c33b823506c6445c1298169090a016c22f8f87005e06e4048879f042e3f841c6816a842f059410b445f80ca3f0414b91170cee453c0b5cfe5056a09e47ef416980ca3f040b5827902d110ae1cc839b1f0e3fbc215916482d305ac0b48ec100ca3f043608297222e3f9c32d80330cd6552c69e82312b823c0c027839b096e3e1c7f7915108570e6c7f7855b071a3f843c38fe282d701947e086c12b6e3f7ca3f82b51fca300414b80651f823f7c15a8fe502d619ac8a7416b84a60a5c0328fc10d8256dca3f804b1fbe0ad47f281691d823e1c017816b1fce44b423984d30aaa11a41b1838d1fc23f8c0b281b903061f0410b83f184de3f4a1c7c66b267105ae017829700ca3f0436095b728fe012c7ef82b51fca4e2c7f786590cd608d47f18363071a06e43ca8fe082d301947e0808b852e2742032c2b1054a3f7c15e8f0301163b040a980410d820a5c032803f203603dc13e84972a5101960b483630426572415882a51fbe0af4781808b1d82054c0208dd30cba1b04ae2829700ca3e1c07b801704fa54a4a91849d02d6071433f88630fee52f41268fd280cb05d4032421b87560d8207dc153008254a407b40658cba0a941588fdf057a3c0c0458ec1042657240b4836300ca1fdc431815300821b0413e80fb02d6375c2e4957c82d70a940458ec10cba084c3608485092e126cae58fe90962116a07dc041052e02d4a918485092e03ecae584ad08b501960a98041043652f41298fd3109a01946aa81ab016212740e5416985620a947ef86c129660a5c215408b854a0af478182b11fbe19743608213052e01d4018808b2b96572413281692b9a3e1c024838f1fd254d4243886302d6) (ReplayFast.packedGroup 6 0x40ea116c04f073208b2492c67529dd248e1618de892431aa473549138862244c620491f8822483c0bf924a92271dec61c81878862061c3bb8c40830f061c48986091d8a440460d49139226247c89b8c30923f47246194913886230340c38c41085a15246018745187a1d94309910125622b6c2fc8c1d184614bc0ea8c2b0dba128ca5448df90ca247243ac71722f9061e21881871881219e2958628830f303443381870eee273c61e85252202170456d860918461ccc52481a723b2560c0e74867a26e30ca3efc12d1d4d1e5e06093c327751de60cc800d1e3d1d5643a84ba8e6707542d9845901b605ec463448b831e48b20edc6110915061e2188c4103b6061c61c448b8a0611e42a4860108b21e5c448858110e6219c43f848a830f184c0c3842d08fa44dc9cf939d180630ac6198c1d184606843a285490b52180423c84590f2e43dcad38ada830f061c52445f3a4d2494a0c3c18703b71dec2188c40830f10c40ed8c3b03b6061c59541db9276061c0d3842d086218742e194390be5061e49d8187127a564a0c3c1870aaa069c216843112761ccc5e885c923b248a40ed81cf23de027c21d87790fbe51545ec92b3022e237c3aa8b7a91bf237c3aa8b7891bf15241a48f8720d639848538b8117062aa45c683b30762169423c939b25051f7e01381988ef3069c0e7843b013e24945be945525661d56a8b90288e6730342168c03127610c43998c3f0ef624e42f98c368e672fdc0c3838b15b5061e3aa8431030e30d439985c90ef230c2399c187126224cc604842d17fe076c0d392f10396043ca2a8b8523de3e1c5fa418783b6069c8e7842d0c3a1534a0885bd25e2072c0e793e1031e061c8f780970e6624f446f89211246244c48f8f872a220d241e5815920811d563aa87df226e4e7c60b47df8eaa069c9148c188eab069c8e78755126a24dc46f8c2e8eab121430e8431085a069c2e187df08fa073c04b85f30c8e19444988483220647243aa47df92664724a1c45f3834e170c0e792272249142e102867b1171076e5f381a7239e48a40ed892b0be6237c2188be3125e10b4496850b17fa301c6128ad50fbe24a45f9492d8be624ac2168bfb180a305c56987df17de24a6ac9877917bd17ce494850b1259076e28081a70862045c10085f303b613ec27e858708a611fc713864d0dd12f9e61c8be38a024492497cc1f185a142c61d492b9256142c4974bdf9836142c6144bd9a8aa4acc8584bd3a6de09fa5e8c1a724852f2643f92908f571eac70f4b3188f24caa565c1a10692475a563c18f0ad927060c7959e937b02ac871491d90e212fa48dc5c3137a498a46ec04923f206522b2c0fd1e19139e04285b1033e4b4a245c48b00ea529a1a0c3410eee15945f64341958e0d045f544e391ba1dba266c74509cd0d061a09109099a170431385e3085a1824958850115960d045ef891b123a2f443a284e328aa069c4e08201039e2f4c06d810300ea1d945e483210dbe290609f876f11ba1ed2271c4cd0b82189c89b8be70c122f7c9588501159629042718be30a6614bc4e08bd917920c8454f44e3899a1704313860917be44dc56583410aca138c36e90090a76270407e80db0dda3c42563cbeb158e2cc25e6c717263d2b1e56384cd179a2b2c30289c12202474c30392b1273e14cc26692b10a020d045f38bd917c611642d2917d22e21c5ca2251d395961334880860725624e7c299900994822f9c5ec8d5917c52f365659009033e074c5e687e526492f3606d84ad0fb23a649199599080e05d40bc84cd17ce2f3430387312559402680491d31482133429785012b2205d45658be303a651ec91951d3a5621332884c77d17a940265ec8129095a03f456580db148212b4266913726223c3422c8be6953716cc90345658eda0d0454d856517a92a6e3b6834117d644244e084cd15362f248048ec517be2b2c07e80db1e1140262188b31221227040828a9b17b216c48048a41010a524c0e98acaa0132f642668a9b243644dc3048be717be116480451098eda0d04266939f23a629042e1921b0bc21a848d8833b014a4bc41e29108a623355495c81c6a3a713349cf8bd9226e2f9c9ce8bdf08622cc454d91d3159540268a09008a3a7067c8e94e2b833e041471581f4a5ab071c96a87e4a57f16243ba4a9b95361db41a08bea95372f2495f84cd08622cc42178bd107b629042e19125159638fc280853315354afe2668bc908622cc45f1842f17a62f440eb81a307b6511c5208bdf250b182490d4eef81b63bba808c53322493cde30192369d83170c71f4ac99802110c2fe434195960d04563c4cd25ae2f7a4c9d14b264511a611b83d120c1024e2d284590a0611e4049434193260d045f68bd508d20c7c5e44469899a086430289c108d2468c5f384ad17aa13342139405273e2f6498a8459202111a62668bd5043217043a48667179a541c5638433273e2f245e8954308d12b1e5e68415099a185c598950b1d8229040d59563224a12449884469879211a21a0c993095a04a406d8bd5066203f4563844306823cda563cbd5095a04a407e833101b60d042138f38953f05ec0428ea328e24fca4c9d28513262a7c5f64ac3825253da54fc4cd2562140490d860908622f244de8acb16622a6e5ef89a5138126f6958921b0bc24bcc8d89545226e4e7c299869f0dd6))))) (q (q (q (ReplayFast.packedGroup 6 0x429c1e38e2504b60eb45cd50a784f619ac905506b8cbe15345d99151199621743c388071c7a39cc18b8420a09715442a9835ea0830eb463e503b875a2f3a80dc4ad25d5402617289d09fa7087c1a04a09837228223fdcfd305fa09743fd4fed84b60eb45cb4fdd8a9a154ca574791809e1e42176c15902aa0bb27e9c2fd29493ece33e8fb29f83156c25b8bda9f6715442a786ad24b53e7e35686ea9f0f0164098808e9e470bb41a04f1f8092505a237c5eb0a9a1774237449d85e20d02237d2fd08dd0136026849c9e2f01042a785530182523a788cdbd0372351a786cd37037236ca77ccdb5037234ea777c29b1e913a9e7538eef1e5a0aa479c4eef857e0aac83c4ea79e7a41ec153909a85630ac415782b7053a40ca158c2b11e460a6479a42b1853e0ac478b4e8b855e0adc7044e61986626945b64e27896e3a2a70fc6370c721ba2707c4b51d19047600e80230239381e2d2921c9bdb1df469047e38fc652fa32cc0850cb1377661e89a58a3e2692226ccc908b233621b6c44d2a9a0db26dbcc6f0f023172226d54f0899369e374919b22f10a1e18182869acf1824a0a4d4d8d560c0c6a64d638d560c0c05e8d4d9ace44e41444c47805a04e4047427184e2357261fcf4b20aa0af48644c3b877a53fa4e5c331063e272a61bcef91e7530c6ade956c985f4f3c08294c2985b11647a744bb865212ea393c03d0e4d30a6301955c91a711e44694ad385362b4a049c601012522362d9888c983f16a4ad34bf58aa62fd25efc29f17bd306e167915298331ab48f94c17828e50d239bc5a92b41117e32f845e81670114059470f8e1e1cda571c5ff15c530266f68078980f0b646db4c0585ca35325ffc60b22152ff6707807897f7458ca40400b889e002a469c5a511a52fd62c8916a97e73d74a4c8fde97df469474c4467a7020944037914a864b17fc1924417882e119a574c041261d295652a817b15d12fb615682f385e60d025f5c6a917cf218c88f4be3886e244c21e4bdf85ee02fc2104bd985620adc77f446b8c1611aa5e4c53f1bea150a5c6c65d284d028e2e380a3039106d61b981b4970b2e147ee82f91fa52e1617e82f51fd92e0610f869e96f318ec94b4ad385f21aac1fa828693032bc452f8c47032e05e420a8fb280fb038c03e913a92ef1724973447388220d240eb81a3079a542c25485cd08e525c661c8fcd177d2236287888c897703640a041e18e8606844484095a52221ec43986050946184422c95a3012a078425d496b8b52180c3f290f70bae52da4b4c1d303f101e603c894c92cf05d4918490b82f606fa289c5ff03a6144c083857127aa3f022edc1a31b2501e603c85db130523a62ff92368bb723a403c89711ac6176c4849137002a009c0ca864f0c7a23f439a897502f63e543ad8f8c8bb7191431e85c3243618242ed8777121225bc48889871b4e251c0d1931911e6381c34d45db8bb610c4216890a9293067c8734935834e48a2474c07911d2258a485c1a7287123a63c0898291cf075ca4a47ed810a1a644a7476b8212533a36dc1d50bfe480c06c841321dd19ce398856681af041c3b2851501ad15ee0eb8f9e8aef0d04276cddd27d911361b6844d2aa25532226c36d06fa5532192d2f9264906d61bf8ffe83630294053869e823f047c4bf407980f224ca08fc5ff121101e603c89630362486c304896f0b8206c4892921b0bc606d430b8d9f12e218442518325023e246c569890903aa02543f2867325ba251a08fc97103621704892921b0bc606d43048015004e008c00e80f9023e43d448488f3020e3bba192d13712e906d6011801d034e4b9c100814f024106c60c98975036a00540138023003a43d44b8807912c606c448485c108622b4c49a84a30c22075404a88e1130e251c36e87450edd06d603c89710362258c47e844d0c2e0c940f981b4864b008c01381f303be075c2a78ad30ed617e419288f2889b064c0f9939f036a2b4c47e844d09d906d62e08617036913b648589771ab225aa226c4a303ae184405b87e50fd2025443f917112cd0c960cf8576836b1d2421781b483634b5c4b740d78fda239c3f4887f0dba15ec2764079836223f403c89330c2e367c4a3407992e206c44c08673126623f44a481a30b82185c0eb844d11d224244b7840d21ba507c3048ec523161f943f488f30fea25a4280921f0f76041c19883250ec64d642018401277a050c37086db069a02f406b8079209525265bc921b224a14ec4a489090bc225a486e92f30fd21b645e44b798346242498c88f295a71d944c34981836223f41f889498efa261a339c01d0046005401390f487e3069c33941b18c9e194c31e864b0c8a0fc40d888da8a0b0d247d741b1836e064c0d889750b8224d45c041b18c3e06740d08ad30e921df40d843f1836e24441f8819312121ee44ba43f1816e4434452819f12e225fc2d783f112de242420687b90bfe49b44ba950b02ea567c4a143f18a0a0fc20d8c981129206c45bc4b838bae235a5c0c94712120f4c80d45d78e2e08620c9c451002a009c2eb81931c152dee0e991eb24b12de63a68ad2965716ec398856c958f1cc42de8ac695a7185c2e09194927309eca8c4937a966571a49ac74d0c3a06c48ca49338c9e194c31e864b0c8a236a498c1d3278e4c92497d3f90c4124b620984669257108c1a0492985ae) (ReplayFast.packedGroup 6 0x22d62c18591039a153471e8db51df24452390c20b1f66197c22780bd06c619ac10382e305b6390472786ab142e0e4c71c83f50e160a2c40588c9116a19e4390869c942f38f4720854d0b22160c0e68db51df2156c0f28a16950f01ec11f8dd115e22a1c63d8d4e950f08fc03d8af101a6177422b85eb09be37442a685910b062e640e68b3318ee38f47258ef9150d31de2ad82d718f615347408e7303ca06e450b4b99847e01ec5788dd1017a0d8c335820b07320e4c5cc8e811ce6398c1fa8c770d0619f47128e9d04be353263bc70b1ba215442a786550d7e1a94145880b104e0d4472a83ab0b0a38925cccc7b1ba12cce63d8dc295e319ac2c8858304622ddc02781cd050e21746dd8db511ab097c6b98db290bb034c2ee84570bd6137c2a6855b147e2f6c0dc84b71ce50a1e06985dd08ae17ac26f854d1a9e3f04696407b847e115c069866b1ba217ac2a685dd061e0a7403d84df050e21746a784b711aa08c45ed804f0ab634b246acd4f096e034c2ee84570bd6137c01c8dd1017a0bbca9f838d084634b446a8d3e90bb034c2ee84570bd6137c6e8829d061e15342c88583026e2174177953f071a108c0e68af104ce2ccc6e1855b037228ca599c29d007202f425b80e3174e1ea4403831f08412bc606985dd08ae17ac26f8039017a39cc6dd8e57096e23562ad906a90bb034c2ee84570bd6137c2a6823116ee013c1338dbb1f8239ca143cdd1043e023614e834080f7374414e823f0cbe113c05e820b0a9a16442c18fb300f6094c137821f011a0a1c0ba855b039a28fc0dc8d2e850f09bc1298dd1053a02f414383991b8e34b46a68db2850f09bc1298dd1053a02f442e86ab007620441438d2d1a6e0e4c285870b1a7d0a1e14e80bd026e0a1a42ec21f04de37442c785911b8e3a147149265072639941fa903a850f353459984411c3902366a18e771a9a386203dc20b1f66374414e823f0cbe00e422780bd06c619ac103854d0aa601ec143885d1a8636ec7348e77026e013c1c986ab0076395c40583f50e16209c3d188b506aa19e4003869f090a02340ca485d847e374414e820b1f6601ec14380bd10ba2bc409b88d5072636f46e384411665235611f820b1f66374403d829d050e217457881370cbe00e422780bd06c62e642208e851cb600ec6a6870b1016387441387a30d0623548f08485011d2e66335820b0aa2153c2c7859116663a1473283f50e162e6435286550d060f1c71483ad17292e66599820705164ddca15880b05ea36a445a8e290cf2450a599c2f916652bc66e88d531a5a351c17c83931a7e0fd45be485d84163ecc14e865f017a0d8c335826704b6354c6968d3700760e4c341880b1a7e1a74464870b0e431d5c390428787320b8c6dd8d2d04ce2dda03dc29d0e2e00e422780bd0a9a16442c181750ab60734143838d05c628fc5bb807b04ce34ba03dc2071a86395c73b807b02ca54e401d42878b0616440ba81cd053a02f42a683a5050e079455b8a1710ba350c73b8137007644bc070485d8a9a099c12d83d71a6e0ef457842878b0616440e6854d1cd2351c7888267146508fe6e880bd0416274413d8297173231dc16d8fb3047e0a1c42e84ad09662b5c6ea8e7e95af156c6e880bd0a9a079456b80e10f52201c6654ad7956e0c6456b4ccb807637aa42ec039017a454442e884f100e1ec401d80e503ca3a12143c717007239040f282872ae24542143c58f0b0612cc6658e48847f082c63b8fb313a20b6c5cc829704f6197c2278dd1017a081c14384ad096608fc7278e411b6a39243558393093638e48f083f50e1619e489e828a847f274414b827b0e2e374405e82071b161aac01d880b047e36f473f83930936396c8f0870b0cf222d211fc9d1052e09ec022823f072637046eac49b2706478211fcdd1017a0edc01d880b0f1a204435582f9040e3754318870b1cae385c72f844104b6126c9bb823f0252015c0584dd5916a142c33c8e23093647826c5c20b1f6609ec2c785831d2e332e3b09406850f082c63b8fb313a20b6c5cc829704f6011432f803908ae374405e80d306c617ac2ee8ccb21ce0e4c85884d9093647843418d8b0f5a1ea44138807050e00ec73b8e651c520fd48aa403b85f200ea143ce4f1c72384c35583f5050d362e07181290162018c6ea812d1b15439e01c80bd1b8e36d417c86ab0512202c407885f0f5e116c0718485025204b405880631b1142c66e883931962429e1fa8dd89997082c7d982db052e197c227866b040e36f47208e8507260be43558e5b05121c2c405885f116a116c33c84850d3d31de5cc89d104f637446658c7718f712dc14b865f0e2e00e42c7858317d6116c24287610d4131de06985dd08ae17ac26f8dd10a9a163c2c88e811b8639cc1c990a71cc60f1c71283f5075a31ec63c8459096631dc24d8e949997177406984570bd6137c2a6855b19963a040f28b1e9997156c2a68bb3896e340a5ccc27b13a2115c06985eb0a9a177416b8399071a0b8c21184df214e2e6472b8e631b72385c71c84b70ab6096c5d94b998b1e164485383c701a6177422b85eb09be09ec665855b1b7636d46e184b71b66096c1d68b98a14f09ec1db4ccb81a6177422b85eb09be274414b827b0072374405e854d214e2ecc665906b065a36d2853c27b0a9a163c2c884b3096e392c74a8e730936)) (q (ReplayFast.packedGroup 6 0x12cc7074007800208447d98006800300046ec405780263eca003c001000e015c1c68dd880af000402b86fb1cc9015e0038057053a02f4140854d072a023410f822900f636ec73b8e7b006a079401d880f0f5e03942568ad725d639b203dc057000e08a4046821f00f6371c71481e505ea096c554407b80ae001c1148395053a02f4140854d0076203c3d7821b1b6638b401a81e500f622e4072421b853a0be405e803b10161e342a885530cf6096c10d4229872a0a7405e82810a9a38747428e891cd2096c6a68d4700f6011c73e42259cf6156c736400780ae00041b18007053a02f47328e171bf600ec12a857e800f0a7405e83630aa2154c0038e0d1bfa37c417c803b04b619ec405878d0435001e14e8037044a1fbc37880070429089614e80bd0aa2154c89f8807007639dc714826105ea39ac317821b843608f202bc00100ae01fc14e80bd05020d8c7328e5b0076202c3f98e570de237ec1cd8e67041a1a0c137866b00f61afc72e82e3222d015e341800100ae15442a9822505f23ec4732422583ca101c14e80bd05020c3c069807f1cca00ec40787af01c204dc69f8abf044e0ba203fc5510aa63ec202bc0010aa2154c7d88db8800300041fa807f00ae07c637d8dc680af0004069840705020d1c98283a5053a0c3c33e805702d30bbc1a0407f880e0a7405e8281061e034c1b181e515820ba410f8aaf00fe0c6418b80e10b2a106a03fc29d017a0a14468880f0656207a003c2551c3100066ed800104260d1c1d38363053a1bc43f7913f100e02f4003820d00760a0418780d31bd61a1c79180578aa2153c99b4007847602f414e82890c5e08a46e6400186c6376c0038db102ca00046f882f5075a200441483530c6618c47359139045100060038db1006a376c1a383a7053a02f41b1854d00ae383401d880b101e1e8c3e187af20ca34cc09b8267037200040719521090a12b422c93151c09015e106829d05020c3c0698fb31e45001e6ed8347053a0a0418780d30aa2153c2c88583041601fc003822500ae0e9474286750d0e195411386ad039a3c441778a3880af376c03f8007044a0d8c2c88583073605a40f88687044e073402b422784da164a02bc363044a0e6c0f8872107561a1c14e822700ae09140dc8dae848b04b414e80bd1aae34b4385803502ca0d4c415882d0faa20a43d78799103620348b08333051205ec1f6862d0e45015e1cd80bd040e0d8c129826707d209346ab8d2d001a015c385803502ca19ac1188353084620ac4938792844f28e42118445148907c6096829d017a15346e38ea5006a1c2c0f882891016203c46487af01c612b49758e910cbe156c39241f18d5219b474e41699bb601fc00382250f0a0e6c1a3829d017a081c6c48da91b5a00d40b2868703e20eac0b48829101a1e3c2108289048a1a94113422584160a7405e8281040e034c2f785eb0a9e154c17b81f1075619e41cd878501a236246d48dad006a0594343816910521e3c11293528f1f36242c88583049a164c02b81cd1a521e3c13381b911e91e166f5829d1fa650a233cce85113a36820f8c67903e237aa33ccda91fa61612003c00704770bd46e6422b8f860602003cddb068e163c2c883c700fe0d8c115825b075a19e43c288011052547c00381650476370c3fe880912412006400880d045218bc73547858cf20eb414e8281061e034c1b1878507360bbc5e24785875a372475081651242202c413878d06a618c41144679875a082c1a3829d06c615442a786710f0a235435686550cf208a43fe8825101239ac319835302ca36f41cd8dc891ab3a141cd8ea48f0b082c38b83a505c63ecc4e88dc72a6e354c0dc8a3a84570a7411f8e1d0f0a0a042a687031c4601ec7108495225101fe6ed829d017a0be401d880b0f1a01fc1158e1d0cda1bdc71248b9a0363882115c25b075a19ec11e422984b60eb411e407f817a0a7401d880f0db209bc03f822b04521a0c10580bd0502081c2a8854f0a9a195435f86c905c619bc6de8e7d006a0594227879300ae093203fc26f053a0a045bb911704ce27446a38d4b073601fc6ab48b58dee39ca44ec26f28511f262f6945c8f0f08ac1a047859c4a19b61718340844f15442a7820d0d0e093432a8227074e19b4704472184de1612378c03704c2085211fce1d1c5a0e6c6f8407f8cd637442c78591047e01ec03f827904de087c378914f24ca0e4c7208e392b520a9c1fa8bce8de338f42a6858f0b22160c0e68a171b6a3be41c6855b2b520f1c52f407f80f608fc38b8dd1017a19ac103858f0b061c8414b8231009e01fc3e4867d0de101fe2c18591039a197c01c844f06c6153469d8e3d142e36d40dc838d0ab628cc71c81650f0e548422f87c100fe1e123e4c297054e197c01c844f017a0d8c45a855b0f920e346ef47c98b0616443358231009e07342a6858f1ae60f1c44e8e191e1a385c9bf95210e164efc3e4489d840e22e46a18e771cae016c355867b0e16059444e48b9840e235412f8d531a7e1aac33d870b02ca0eb445c882d02d123562a68a33173606e41d68d3e916b19ac118804f1a5a36ec6e38dbd0d560e346dc870b1ae636cc02d83ad04be142c181880304751c8603d823f0e2e37443358a870e4208c45bb804f116a28fc2ad8d2d11aa36ea51fcddb0b0616440e6854d147e163c1f7876117c9) (ReplayFast.packedGroup 6 0x10bc64c459388622dc22bfc77f197910860d592288837149c9a443dd98a62b9c0ea8941128607c462e85e1085e10c45fb8b4907ba101c21089d7297e4434452857f18c24b3c20d457f87c231ac90d8e2b14a5108662585e1084231842a78c6b226e486c63385fd14a5153e0d184838b56148419244219282250c2f086a308371a4c1f943ed8efe31ba1eec42f0ed20f744eb83ed08950fcea8a8c6e87db314c5fb876308622d24a5f87e5243e4bb41a0910d114a1f9c41b842f189625044a185e1066a2e4ca828c6f22021a4c6358c6107c317fc45843dd97ee312c629844b06760ce45c98341051e08dc2098283184e41720f8c1f1087e36dc0f8878318d60ef62f09100871b1a2423343538cce0862199c61b29ea367c10942f387be401a142c6850905091e2de917a8447476c86e41f183e2088c49e893b0ece1da43c08d391879088e3b98222844b243c4888d3916e5088e21f842501c20894803844503e21da41118ae1048e405c7f283031fb609ac61d8284848f427483c830320c630ec844836704de40e2111c435084a1d9c3b482f3213a3de4182830720f2418c1079503051e0ef41238023211219541b3822320710bce21a84250ed2405c7af8305060e3f947ed828f05860ef4142cfc906ce40020f8c22503e2038421f8425050a0bcc5974285887e1d8c2f6861b03a60ccc1428b8b07ba1dc421a8353088e2144429910d107e1f6405b91c703a2497c524819d068e30cc1e385bd0d1254f46ca435383a60a141968b8a850b0c7c19987eb06a60f741ef82851232245c5cf8213146d0d4e3b18795088e1dcc42890bb107e0c142014333974a0bce1ee900685d30c04182907685a70ba4165d38f06810a1e1758e4d06810a161ee9473178109867478573159508fe3c18c98844b038421f84250866089463e83c9200d08963c181f103aa1d9c219835b01c210fc21285e120020d2464c910119360f8464d921b226e298c4c094c511ad085618383031ef62b8483e41f18bc21e04592910103e1084e3b387690bda186c0d585c90d2634e433f95b483e31e0c59140e188124c5a05cc5c9241102361a490a480f701ec7138e9480ff01fc37b87031d2d01fe74e86fd1d2900061098225061e034c11f82f3047e01fc0f883630002374403f808d044a084c0b48261042a1acc3fb87af220e0a5405c8285025a038437d8e84850b01fc37d8da8847f08940008dd1047e1c0403f86fb1d3909b6334953284c3084c03f86fb1c19089610980011ba20a5c4518e8a84370adc74042179b863a842ad8e8c8427023403f80011ba2034c1b185eb0aa216442ee8583042608f426f821b059646a41cd89d1039a085c15b8b7704de089437b8dc6844b163c2c883c7044a352c72e8e6d04c23882112c54d096e2f6c51e855b044a06e46ab42178b0616440e680d3047a15346e18d4f1d1a398c7508e73006a156c0dc952114661f0413782171c49086e0698213047a023403f826d05660a1410d807b03ca0b4c746833304f60a1a199cd4f2a6e282473942d3896e1bdc748428580fe0234109826d0566034c2ee85eb047a137c14242878a9a2adc25b84591d2a126c5594285850a07946e386f71b850a1655a821f158909b674082638dee3a12130c1b9075a28ea109c0010413306c6e8408d8002374410482130452023211fc2d306810236046825504b637f2109c08d04b601fc45a8e768413023412d82b71ce60a5c046825d04aa096c1298dfd27fa350a046c08d04a600046e885511b6608241098261052e0acc15b91171c3a08fc7128e2123521acc3388e1710463862130c08d04c2389403f86f71c51098610480011ba208a61678340841302346f882611c310236129807f000237441b1854d045200d410489b10d060234745826d04c2098c6a180471ce61af437b87f71b523a443d780bb025a12dc071426d8d06023470686f71c11023610785510a9e0232122ce0104c239a2104c683044e08240008dd10d0608ec129824504da351c6a78d5705960adc88b82871a9509b6104824500023744341823b0452094c2c8858304ce39a416591171cf607347398e6d056e2172122c39b1a8e099c734420980023744341822904a601fc10481e5041e54741228d5322862b6c17f8d28848b153c2a980450cc1082611d825304ce09140f282b3006a034c1ca8e57041205944d8823d1b3a39b405d805922c2113c89d42458bba034c2f5854d047a137c7368e73044a2eca11ec5eb0a9a17749759129092a137211dc20f0aa2153c35986710ca908a634183630002374411482271a5a099c6dd422984a6083c2a8854f0a9a05a46d882af04c634b44d88683008e36246df80bb025a198c10e87f70f5e038c10d808d8d66496a03fc07f045200046e8820f05660c3c06984071f660bca03fc07f000237440468e6905a61c04739407f80fe08a60008dd10d72083c2a8854f0cfa19ac32a407f80fe094c12d826704c237c46ae8d3280ff00046e8808d052e08a41d385510aa60d841d5943706c601fc222823b07e61d6c6f7423b907620f43f888210de2363c6f882fb22ad01fe114807f074d08a60008dd10d72083c003421b9b8612dc6df408d80024fa46e840078aa2153c9a0400180020a74140830f01a602341c680071e4505a601b80351b61023614e8281061e034c003816880f7))) (q (q (ReplayFast.packedGroup 6 0x486090836f86de0dc480087f306f20df47e2905720090dc61b3836b06ca0da480c8fc920ae3e3a1b7d0071ffe449c1b783711f1a415c8074801a4323ffa3f9cfff20020dec7c547f18dbe47d21c2c64322b10e0e1c190071f920dfc7c7438387063f1c1c28f8c87070de41bd8f8484674804119838706fa3f1a119d00f06f23f42090c2330706446400881208467013c9f2863b04651f8e3bb8bc08f9f17749f047638ec62e4a3e1cbbf146e26e45cf8abb0b5e1eb629390668f534c6c5df409f813e071a3d1c5f10ee613fa3d0c1d123611e665f790dc8ec72aec5d28b2f177e2e7c96e841121e2068c11187e9146e174c3b1876524da21fc5e1817f177a246448b8d790cce1ca49798b8b265e1b645dc87798a2251e22b6c60b262511c6238856c8e270d6c85e871324d5006600c87788cdf558c05285c325e20cec97a81a9034a2f4c32ec04f226e06641cc844a8caf05ec3e79212893b12948e6446f8b8238fa151c2b1207a41ec1518f3c88db04240828b6a87d7264c1e343818cb62f9c088437583a64f72162caad07d62bca10ec21d058a423c1b3903e858b0e041b59034843b425481b8375210d084e70591e722dd05268798ea282430e549b441118cb600e422d405781960482028c051146228b451a405180a22e5c1ed8baa80a30f4c5168b9c8057167c3e181110b3e0534015805700a2073c2a6879880af05440a485eb0bba137402b816985b6448202bd175029a34bc0b485dd029205442f584dd2846374405e84ad0252084c02b846f090a373402d8151025237946e5821d04b20a2607187a1188d084e256821d1b9a05a405e80e30f52201c1448dea805704442cf8151029205342a692eb093a004c01582131a5e37946e584b51bce508c6e891751f6602f46e68deb04b23532109c54d25d60872015c59f022215349758213005608766e582a3057a3744a118de6805705240a8814d093a01440158129043a508c23687ad01ce37946f38daf03ca1bd46ef8deb058a34c2236c14902a2053424e802b02521fcc3d18d2f0a9a4bac8ba8dcd08da372a24ec54d110e11ba10ec129029a15349758dd102921274337821c88db016c12c808f21aa121432b846c843b02f46978dcb1bce00b432e80e30f5a1fcc10e8363084912766e8854d25d61274337c0bd0a9a4bac337946d002600ac24291751f66038c3d687a90f46201c6e682891aa6383402d8259011d0a2635583030511084e2a692eb0672084ca118dd108920d0415182a71c01084e109854d25d6379c15e8dca822305442cf8de50b3e1f0c0a481510bd6177426c814d093e188c0888d2f1bc6121c2598cc30f063392088c59f0f8605240a885eb0bba13640a6849f0c460ce46978de3090e12cc4b28bd719ca338c08884f91a56014c7d98de68f8705246af47998aa606522b4c60b0ad107fe335954880d3167c03481fe8f2b19ac13c869c8f27171424f478f98721e163c18c148ee31a1c2c2824d00e2461a392ca47134a263a378c7010de63fea33cd1910d9e19c41b646698cfa199460c83350d3d18b6987800d2775183e1e58349046e215a2d6c7e307c1165607984dc8af307548d394be8a9f05fc0bc8a788227044c94e44e5ab0a336a046c3cd01191016290913487bb05f458242258efe2c8a10ac3e702fa1c747db41f182122b6a0e8c1d10ec60f7457e821514361dcc3b381f1161610bc1ad8af515b610c455381d706920f3494387e50fce487c41b8405076a0c0c854421583a2241c4848afd03e22c2c1ee87670ed210c4553842f06b62bd456d9399164a172469c8fcd1575084e19c834083a3084c21883dd03e232a420884250b2a084c0d387730ece1da43b185ed0c3610cc1ad8c85069242bc3b881d1182a08544219069106e0e341da85c9079e337a109c21303e20f742ca822519ba178490d42258ece1da43b185e1085e486c1ad862d193232ec4bf897b0b9234e44b842138b2a0f740f8876704262d7c217835b169a2d4c59e87670ed21dfc5b982250b923f3459742478cd2199c8f842138b2a1dcc1ee82130ece1da42f887630bda178430d842f09ca091c2e495450a9e25144a386790caa322433f85ab0a420674192454f8ec6088c4a6894b0d26153c65645758a42419a123c247082215fa123c1d30a96497c0ba82471a3232dc74f8c9489cb074c2ff87d70fb244344538969264a436c08185751806188408585012919084e0e985ff0c1e16543b983dd03e21d9c2f887630bc232a44b089630822088c642821319be16b49178cd9048e05d42a592e124da1f5c2808579221a21944b484e5020613f466a459587ba07c437887250b2a17fc3c28ca916be1e36208950a8f0b165439286f107ba16bc2ff8179085e1e1425488d9079a4e8a3c2cb530b4343c45a645958e4a0f7437881790f0a16842ca8cba8b4310bc39286f107ba178488091370c4e065c39c85a10f1a0f9c1e68c9a8f1b05e425495751f6d1e161ee86f102f207c42128ca919ba10447c79137032d1c9637883dd03e210c42128ca9082210cc654876706b63214a70808c8e4710c4390c43319091bc61ee81f114fe1bc42188a2a8de329c43b1842f0446298a35ec77f15291a1629086208cf325144a386928cdb1dfc64d462d99762dc468e862d193118c63bf8d188c5f1dfc5b9462d88223a7a2cacb7108e6) (ReplayFast.packedGroup 6 0x44947188533192e2afc9d48d0c87070dc450b86691a0611ec892842f0a662db46198c950706342a23dc371142e19a4681842f1a2a2db428e863112ea25cc6198c950b92419c0d185ab288e33c468580a708f614c4255893c86e30dc458f4ac1801a566a48ec0db0c0a128c708891c8f6f4f143db4abfa74e1b7436f8c24956f14bc3154ab386821b4c07e89c58d8a48424c7c0df28d10dc64c78ab7152232dc21889c51a3619a4681842d192a48846338abf13fa036c5598df906e20cd40e5823718652afe2168c950862346c23e939f1a1633c42668c32956f263c5488cb716da19a46818abf15822db40cf939f256233c42998ab71a152afe5b6819f0cd2340c55f8ac193fa26946194abf9a3219a4681939f19e2146455f8d0b0a664b1480f875b20152afe5b68ab791ce30ca559c6d301fa51a41a04aad8e9219946b04a1783a607545a74541a60e15024c7cb1f196e2a4468a898f086225924c7cd15131e19a46818a17221a2294554c51d2405297e1908912947b4dcc97648c383824d3c4614a3b83aa52d2334c4ad0cd228ec9428d1494772a4451d92d7147a297a543c1091471297e5b68431147d28f651d939d13fa1824314852b25ae3b1451e8cf0948f3b146784a3f9a321ddc68d4a3d9a16139c68c4a3b895a19a468a4a398a4a11e4ad892d110f928d60bc8a9a94670f6492e4981a49e05124b8c6bb25e519a658f849d893a539a2a5c61d29ea367cac940ab8156071a24ec971196e340c31889651af210c4aa2842f0cd22db450b87e5221a1f64452849d13fa10c45b68a17221a22941f08cf10d321fa491c8c9512e625d46198bbd046e062408295891a1512762ff8dff0682104c2a5817524a24bd404f8cf10d3e4bfc2d586412362188436785e1093a33aa334c965085e55142188d790e92172430f81d113021cf4a8392f32362192423386eb0cd227f450b910d114a0f8467890eb0d3214a495087632a2e28cc8148449202528ce29389fc8cd3172429681b1039e071c2cd81a521f64f6426d87930cd20582516c83f241d285e64a92dd16d924b60ea892c9413068473c4971a9ce263c4b849c58eca346a4c7c42f12c926062088c6692e332dca738631192a30cc4b28a9121e2319c0d085ff12e210c45b6497192ea25cc2d788b729a61484685818919e11cfe085873e8ae314442b8496989fe01e24b2c77b1a3503ae075927c927b3f8424f44e78a1e139a49dc0d91ded249e29281052982443c95b42138c0e16dc8708247042524864908d130dc23102490c6df138907262e181a7039124664a58907081a258248bc54f18b923d602595168a9f2b9c2068c5287bb153c1ee8a1291ab055441d48d1a10a0bfc7b942999f923f9414c8ff489f3114c22a84f900f123261a088b99c9a22e4464829b056a40ca464d03d055240b245cce4d27260aec92b484390860d0245ac34921f122763008e069133226453448878fca1f64acc48658e6e46e48ce485d8c22512a28bc5170649215e42e88571f4921769d6885790ae0dec1b4908890af3e9c1b28fa290873a9c4218857053a3bba42bc84321060acc79a4843856a0adc14f8f32907b0bec82e483b85460d02239c17908e51bc683283c685273fe402982930de10d660bf860306b24912416c053201912f628c8459097920ae029882d10563fe2416c0531fd520ae14c8fce855f20ac5ec8fcf055e3c3a415cfc329563c12158c04115d254aa151c2b10545209614694991047033410048218d5a45ca151c2a310420af4ab748219e320a94796481f8eca075c9db80b690371c5c90443739036207c7d28373210d207e1bf83671f45206e81b94191f2d007e00f801101ed202600793de8fc719d499c47c388b2145c71a469d8cd61a723d5c5270465162e5248c03167a30cc21c8ada8abb4afc9f043978b4a021c94041cb81060f5c8a3417182e210bc2188339066a0dc40e587c28467067c2d7832483970dc41cb823302e210bc218833503962efc55d877f0aba468c5de85a3103515765d18b89165a16b45d741cb82e210c419a8abb165e0cd41cb83710b8e15745df81cb033a071c03a93250fd21eec5c58527268915761b88335177e08cc0c78175072e05c42178431066a149c3bf855d0e2e35e45968ab9173a2eec2d190668abb149c7288bbc870b072c0d2910486e30dc419a817108622cbc55d833517160e5c0b8842f0862269489b8a37173e2ef45da8c4907b618241c24371872e05c42188335243618241b84171904605c42168335165e0cd45e18335174a0cd41cb81d717161ddc082930101ae15743f192b10a022ed47fb8aba8abb182431491010a562eda0b8c8211046207c19c8335061e26e43bb8171070a182455d8b2f134a2ed21c2d21b259e18a48808501165a28d45d787ab173905c63bb86df0aba486c31392cf0c52440405a858b146a2ebc5ce80851d9e0e142c291111d7e08040b895568abb1b7c89b85f90c122aec40487e3173e2ed45de8ba525621d1428f87650a5e1dbc5d888e10b4a116439990f70aba21d451b482390420cd46bf4821866a2f0a40fc3351715206e55d8b9f0f5a2cba3e1c7c3165d203e70f914490132ed455d8bb90fe71b842754397866a0ce44dc43838346511a1b8cb2f15762ed44d28b8a86df05fc498423388920cd45c9812186de048411983970705)) (q (ReplayFast.packedGroup 6 0x2dda5c1cddd1a0d2dde0df8c9b123a2b5c2e181bf16ee2e0c5018cbd16e60cc40ea90dd03461f943f4910d0fb2487c43f88511d32111c6838ec5231638fc67b85011a22169423c93cb26f60ebc2e98400970724740df81a72436178c3048201020632f45018d0703aa3a6492790de96ef2b5c48e81bf283e404490d9125273e178c2808b6f16e6341c6888cf721ba169422c847927421f9a5b7c5c3034e08040a792e6969f1694a444af1881a32f2574c6cb28752b5e0df8abf8f06347251cc31f06622732286c10b08f2143498e491d837e2a540df8a39086606fc48e8a948e7f143439f491d837e247251ccb730f7232f248ecc9b07a6326c8118cbc91933de48fb9078904754fc1a047718a122472321c6ef286e208a236c1092b151056175943d05dd0ece17588c8874f229c3ec8d98804b08440098025041606541d343338dfe42620dfc1bf07661d2421f833303a21dd42aa87f90b92186c20a8425086a55ac05c94ed06a6190c39e9507078e11b471f86e526e253a43b8826f0f435034143464384321cf43d08ae08afb05fc469446d84321e848088ae10e79105e3218ae086671fe42e4861b087e180c10c83530e562afc2be8331066619f423681d3147206aca7a8d9f0caa4cbc35c86ad185e07e43f287e90fb21eec20b90df06822b149de814301a601d48c28af1073e0bc2562c5010a2a462c6804a398ff213ae21f843488db10fc3fc857d06661b6419882190e561c5c1a98b3d121e2d4c48881d5081a4cbcab58b6b08da28e42758b611d8a2d92199d2f3066610d22bec43f0ff22afc10c872b0e9217241a989af03a610d456488f111e61dcc562932f0afa27ec617931d0a02141c8c589f495930ccc9794ac58db223cc47889cf265e27eca2389f51d8a462c4f88501272d2afe1a9921b0bc246c40d892a308691fe63a4861b034e550c892921b0bba12422c0d1d1086911a68fd92f287671e0c1d943bd82ea07943fc9184876716040df85c90e92186c21f855508d2272c1d981ab2a824a8c8e8855302da29041e38689084a53e47fa43b3877a10cc52089ff197631ac64c8331076511a62c081bf0c0611a455f91d1061a05d461c89ff197615e45b84abf887e10d4234c433047e0fc40d385c90e92186c23492f30ec225ec2f6876924ce477a234c9ff13960c341f881a70b921d2421f86d90ec230e465d897b0e2e1cbc39581d5265e343c0848a3919ea1a642344a398b4a46dc51c8175292111a61a1858508d22efa4dbc331065a26da2c0c7830b01105621f8415122d264e2e4869904e609bc4c98e3d1c720d9c6fb498b8bde08024b2cbd1126a4bda49ec5e3040116060df8581087e29042128cbb18d605fc49e843516e221de05c871710ed24f66358cbb187217245e884331ba62efc11f8349046e41a48f78fa0877b0ef45b84581837e17243a4861b087e16043b087170e5e0c345b88cbb2ad621dc0ba81cd036246c42f6867e90ef074c30181eb294646da42cc31f187120660ac84da8b0317245e883f1021e24d431f86470d3d0ef664c8d8318d50ece0ea8ac8861b103465d41bf927a25940df830d076344043048a2b149226444d28a8a861b06fc2198a49157e298c5388877061a05fc529430d837e10cc4c58a4914c6264455f874904321cbc395830d077a1dd2186c8fd11f2152436c932f151e184408484eb15163b1454185a52b6211e4441887f10b22064223830d07620ecc2c048778c0647b43ed87d91112214c8df8a3704321c5c34c85610b4a2a0a0dfc8770866520c0df840d088631f42eb9274837f06fc63e81d5170506fe0bd85a907a649240df496592ca2b12564d25f24e653ca4b2c78315ae2b245b8493d92ca2ba42e0847d273e189431591010a02178497986d9127a2a3c5418a8b16674a4423c85a508b2416a176c2ed04fd24f688085e125e61b640bd893d165b32d465695a319612bc61ce821895d325943c18ad715252b8632486ea95af1e0c2198cbb20be326251fc11723b925964b28a3f0b8218945b285c10c4a2b245454a3f947e2b2e3c18b70947f28fc562c783152528fe3c18a3e957f10345384a41882a31aa51fc7b91975259643b8a2b10ee1e0c549896503a628fc538840d087e15540cb842514a605fc7c74a3f91f223f42e0874904320d4c38b872b147e4bcc2f086930c462a0c2998093151d28fe47c88fd0ee64cbc5478a1782163ff24b2ca4910ef21dc3c18b7116a624f60ea840d170521de3c1919d0f7225ac65d48158a0213f22e8d327023600a20f0c6110b6a4af428784790f9621e42e881e090270424ad847f3881a32da3b6c3210fe518c61b886308cd3141c9d8463199b21e0468c447b8b6a0214937437186e22c7a1c1c6c50681027e0c5809e86e332dc3348d030c6227f428f80db06e20e0c0d3847b0eda1d943bd8a3f1a2a440471889770bc6325403a818704021d1436f832102062902318c6310eda0dc41c1877b147e25d44b98d150b8251549584631870611ee2188d1a870719a468183831cc227f21c1ccb707061d941b886691a0611ec9cf8631256238c42998d0b19e2325436e91710e8a485a318c76d147d11ee3bd8d148583037c20986c505060c541608813102a20fc43b928925d90e0e334838313fa3984681438386e2285c3348d0307062dbc61a89651a2e4e7c6798519147e) (q (ReplayFast.packedGroup 6 0xc8418f899a956f16fc55b46c7834e1b1a58ece5919da146467e4ad5820a041c56a4add95ba1b8458e4b05962e11645884af18b8a482256bcb6108b22db2565c3410d8a2c52563c3831a092b1606c80df13e92b0e0368605199d21ee65080850a4a21ea55fc5c32365296e02990148d1340543448fc8948f037c7a44a41852e10a251cc81d0a95272e34195b4932708dc79249818d8a2a2a4bac56319a125ce3628cce92cf1b4c362867292cb469c95b493d83561d3498594ed0de123664f78149199119a636e866891670f6c5a0456b82ea05ec2b5837090f7411c54d485982f60522429ca0508fa4e7c6898d5919f521468fe8e8e90630c6ca80481ba02e0c0c7f248139dbe42642439096822f01e408b8c0885d70e5417543b5846e0ed2401ca5b08b229723fcc6030c0a340a3f9d2b91aaa07223f5c17b12cd1f7e1ea94c68fa7142c40147b7a43644942f18b6e8d8f24f490d416d82da1fa22a7ca392af10386070854e848309043634111896e0442396c603183d1b8e1b88b04831b16f40c6469b93024ca2339c4ad1585171e2e3849288cb16a423244eb8cca555204ac50301291276298958e861b4dd4ab981310fbd060e889839d0acd05b643f830c80db1e040c1816d00da18c20c1d137030511c6a758b3b02122da20a2c0850a1e0512123c2470d3511b63f2887b25b511ae371881287fb22c4a6f430d89460c321efcfe505ea3f6a1c6c45308aa25a2142d0bb20fe0c147be418380da2afa0b7c2f30b920d6c85e816f23de18ec053856b08e101b6036913703050986303921a80db060c2e0806d02da0ff43a6838d03562db40e98261050a27f46198e612602340c3f48ec51c7e21fc678873f1a150e363f98b6d03a61d342e08a9112e609841c68cb7016e236488683df10a208641a9872b12ea30cc18f844707d22ef434c868f19e247ec2868775265e342a1fec06d09d50f7e548817918cd0e362fc8626839b19946b341838f0607340c1838d148210fc21289cb1fea0d0c803827d25462a4c1ef8c6a83071e0c1c68a4100da073456581d3047e27fc0c18c6a861b140c95d42f38e620c320e6c783039906360c6846a839b0bcc1c6849d00da29041208acb0e9207440e9877504821d2430d85bb0a9a31ac4bf897b10b21fac11f81ab1b2a02e434087290e5a06c499781cd27ca0f1c4c9854a85e70e343c1843f1482109454982f318d50e3624e91a304810c3691f842a80db01b40b6830d226e1fe4130430d80da4724186431d907e4a0a0c8c24703210c360b6838d00da27f45488c33063a0c3465b81d50fe60f4c0d0844710a621543ec91fd1d3248545238d02861b325421982618efa346a055c6e308d901b624e82410f0601b42198c9880db0c343a485bb0a9a187421f8261034e167c21584250f6e32ec61c8c6b06920f24a79885110a620cc41f87d9076a483c1fe823724960c0c1808bbf02ea02ac85d806d1ef909863e9830d071a272c65d8a9303aa0f4c0d0844710a2214c42a88330fb247f474c8261242a3414635867319e91f4e1c689fe893b05b43e9442b9382063c563940b23090e363be838d226e05b424e838d1a3611f4219939f226e550c6818c9515220f4c3a491010bc21dd436c91370fe633c46858c3325220c7c215438d848212740b6838c881b308c647823717690e363a48ae30fa615342dd91a308661e0c11f843f084a2b1430e8cbb081a2a4c0d38bd1071a206c7ed440d87a630e4635831f02f21032417c7831a091f4e21f94e71a29141627d8078893b05b496b824125ae12745ff91a303a225943c1843f086608fc2128ac5152632ec3e9856b217a14140bc8c6a8a0b141463547d382ea569438b8c6b116620bc41888330fa60982562c7830619127696b84ad09391ac635886ce893b127468a49678c06259a0dfc0db265905b63be816d037e348254fc51b153d29560bf8a3d8dba568a4c0c0a525cd2476308930287430e841d1490b83a607545a8414981b6052243bc12b1e811a2615e8f0a8ba3069c30e93270ba21a24014481ba8d62efa0a4c14903cd103620692411b311ee638b91e4898b131407e47b793962f445c344d3947a24b20fcc981125906a63db93f2812f06a404b81ce82db07e40b681bf09a61df421f8437243644948e892a30c12140424d817500ea34247388cfa89a706fc3dc877d081a07542e08a99140a134c46b881b193d1ee60df877d19811a264c58066894f0774014446395d2136c26e8463094d157e28f85a5010e11649f99271091d0e8692a83a08a97167c344953c89a7242c3e687d9034205ec2e081e701b6342471f8ec51a262b142698cfa87d705fc52a416d837e15542af81f9283e2bc40d591d1254605b4914817500ea2b5c1f5840d10ed0fae6588e75195905b630b847d034e17243a6854b23a2550449a855302da0faa2afc77d03f217040df860319822a643dc85a916ea157c23e8d130c4a342422c850719f61bb4490891c95e310fc21b4ad796ca39d45b04967a36a3a8a485c5a91215247629d901c83f309040dfc91d15e22b5c2198753035606fc301828516ee28e465e8b73170607542e1918b1c7e1404a7581f90fca1fa43ec87bb23da259c0a14b77923a2bc40d5875315ae2ddc142c5c30c3648a490d9011039e17742f080970b3e0a143ba4b77837e280a578c1bf15e2) (ReplayFast.packedGroup 6 0x11641e8ebc808301149b440078082001c5db82551726371c6c387a118760bbc0698d3d11ea468c1b88431165e074c5df8d690a4e37fc4dc42558f520106003804120c61c0483a40418082096c6234041800e0954020909b06662d045cb43338666426a12ac00704aa0a568318ba91db1038e88d80e284ab001c02bc05704ba2eba02bcedf04be4242020c00700822e7481c404184ae0954848400780ae01040038529052a12d424c82f102e2274224cc497093112d63d482958a520a540ac80410672274437442958a52015c020800713460a5402295172346011c523897309b612d4217840c948f0ba45bb429585e21ba46e782950dde1da497949a38a523704a038be71aa914a602b8041000e291c294833906821ea424b95c08a53291c020849982e20cfa24bc7490672558202bcd831b0e0554294815900ae0ba60228b410936150c0588b5126c1015e0aa80071b0e360c29481591b3a0bc424b849b1b9e17242a184a50932268c17484a500ae13fa4d1cd2b134613fa294cd5d170e1bcc5f28db10a521bb26c1c15516ee2ef25f2d0772176097c7754bbd948e361a5c3d0751dd2097c85c4a479fb655648034973a0ea1bfc83946a79d923c2c09c901285d319f46d341519f923f6c12b900680830104353834312e6445c161878f02aa14dc0a88db105d123362f088cc92e70d0c3538d7f0482010400384db0d6e14dc6d892f28d6f178496646a7848235fc02080070d4e0d0c0ac8151170e332c417806d0d6e0d0433582c30f1e0ba48a485c524c6415c0e38bbd14fd1ade0368973148d1a9e6bf8dc70082001c41784b50ffe4bacab4878f047e08dc91e907289130f745274155a0261bfc80a40418686371c6e586e8803705346ae40078202001c00d833917c9006e003815317ca0b646ae8dc6800f0cfc16c83431b06001c244941b294214a43748170800f360c19f83430d4e186c02082d902e2370437487490936055405a8bb30a86006c6ea8d790dca001a353c6a705d2165a353ce1f0d4e1ada6c1c33f06860b646c14dd980de461a2a0cdd5092a12442ee85eb09be15026eac54326c215126e7c49b2a5108fe11f8c849b9b1da43b388da9b9705646ae4dc7975a1e0c5df4dc18dd2501c6ae4db78d0e093400b86ee9b6319ac8a444979aba02d424d84969b5353645494d9d9b3a535468e4d9d8eee1dfc68f4c699d061bcc743455d9e2239a224cc5990d02457a1e1c42f0ab90b46341810d184e1264168806f0a960f0c1b683a318d1365635b8d8f885e1612374c6e90dfe414c83a825721711ba6aa990b68d6f19f437686e91c3e1adc96091489b17280c3bf89fe9b1330f43bf8c389b0735740b84d7f983e34743c08cdc9ae725843c1897a9acf4fec1ad4d5d9aba3f8c8364d5d9aba096481390489abb3b5412b8ee09aab355486386f32189355637c86ff2191354e252942499fb3b7467e8eea854b415415290849aa33b9c756812f1d6934ce76a8ee9054a3b72696cd2920860da47ce4d2986ce0dfc7d7468b8d1643122bbcf4b1e520c0c79944b5896a43142bb8f48857b3e0477982bd1ed1346e124824b002e354268bc6bb0ee934566178b3c9a1b3da41528f729a173b7477583051d6933f61818ed89037206c7ed457789664302178c2f10aed12d6a3384b509623d12174c2e920ee41741828f7085d333f417483031f0533f684283071ee51a2e84082a520a10a1e345828699e72c94678c777164d33b635c8ceb8cfa1baa672c77d14fd325e55d8c9715b5332e5918cc38f062c2a5dbcbb71fe9325e11b8af4992b1b9446d482f905e333a640c4b716d131ee0998f7898ef082c107828689571ae487e84ab0529312669e8dff11e9311e38090b8987719ac8a4867d04161ae487e8295001e008c0c49516986b1ca48cf4c33a26e1cf25dbc44b0e0242e42228b0a827b04f45db4c2597261e863d08286936f1e046f649b3936e1e143c1831b064226ca17ad08105ea41ca3d0c6b90f410f1630d827f17a60f148a5428f852e0a3a60fc7832b092fbe380870521892f9e3359144977b2ef470d4be594b60d025edc017052120f641e8f7305ea3dc241ec2f7107904f609e81371e8d2e6e5cd8ee7026a3ad2468c8d11ebd2f660d783c697af2a7456a8994979f3c0c1ff4969823a25a25e2c0011ae92ef65e281b917792f167dd8efb096e3ee25e0cb0115fe2c0c04986e2977b3ab477484b71dc92ede756813b1d95210e5db8ead025a3ad2177c2ef10852eee09b80e6940328045014bb7826204dc7794bb3816202d42e48066975f096c7704ba984ce41b25d1ce891cfa156c6de48d182623b2217cc8d105f20bdc7c14b9d84b641224b4c45312d12e6e09e81311efd2e660dc818097272e4c84d8b978de642725c9c7010df6432224bc49709b5039605e82ab01c92e2635c88aa9347054419f48ab858e4d4202bc27d029a018c065943300ae22ac4d180b1016a46ec8e0940696a3018c5a84b4189362d02345c6b91b9e1a2a5c3c49522592dde24d8b3482ab01040aa85e896df19c416d8de896d300e4ab8845a81cf00e415b84b70222446c0734b51829e02c25a0c67d04f64a3259ac1590a89269e4d3832116692cee6408c11046e2ea20edc5a503b52b4627a90fc936f26dc198832f175126de4db89ea868b0a5c1a2431f863e2b441988994863f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xce460c42fb8da61b3c2969458853317f41b841df803e077a144d30523bd00de01b8f3884ff1c1417d9072805b04bc3a4803f000e13ac13f8c3520c641e476f8f39213244a405e802d00b6204c144427f8e0a0bd2066c61b0ee6033212acce3163904be0038821007d04b63329414815f02bc096812e835b06b496f413b88a6115428240af84aa3bca01fc0af089600fc0038c1b000e00fc883813b000e00fc359820f071a09fc6bf92f3050f1d9c69c427f815e0be46e3412f9ef204bc84c42559e7204d47a34203802e4db209dc241015e112a01bd039050e3de484b803704064e54a07412d827604b47bf40af800e1994898803e80af1a64057403f807e001c02b8b6f0896095202bc529098e001c01f86710f92186c97985e10bea1ac412a80571bfe074202bc4c70a524bcc3b380070d5e17c412a8431007e082c02b89691a71015e003803f0a52131c33887c90c364bcc2f085f50d620b9414b827f00ae0a645c58cfd0aee04dc4dc44c784aa112c01f827917790cf6502877b13fd0a668319079213a3b7c6b18f38852b0b9406092c6850f425c259909884ff0b6c338861b0f924bcc2f085f50d61058e5e28e40828f112c6bf413d9df63d142ad8f4c80af015c14a4139827a3b7c79c81392131019603282d2807f00fc0b1844a80cb03cc032403f807e058c169833d09b6051c13f406585320d0201fc16305a60cf41298007050e0194218827f182e13bc26784d5007d0196143806525e61d9c00386af02c60b4c19e8d73155a133c27c8d3880cb0a1c0b182d3000e35fc29884c7099e362402280c108620192298c163050e35fc1698d89008a03042189168850f058c143859689df502c911803f807e1be4382909c850f2e141434163867a001c0b18255066a13bc294c81b1b1113be97986650d5e1b3a0b1c81b0b2d00fe87f907320a242048638f7f217e42dc33d86ab119e017c05f844f007e198c3fe8b91112e1e241b183670e12058c1af90ac898b133c556433d82a2206c5c54303ab863c2a17cd5251f910a1e83190790606427212ac81b0f1d09160368cca806319ac19e8c26800f001c018824505f20a1c5c9825504de19ac8a4853118924a941774499859a350217cc031000e0a1c1378dc70f1e0c6c7fa428780623092122c031000e0914177828717d90a9621788ac850f2e4c1378db6848b001c152826f048a00c414342d185f22322152c007048a0b442c2842f000e0914343824d158250a415242d1806226cc7fa424580622e4a0aaca39048a3902099cb9b098a3b7a018c00704e600c2071c4991d9102ee0998d508063001c0188db7000e00c40718e811d06055416883391a3602ec19ec683021a01c46ec42d1800e00c4163c10d184e005ca81824082ab038c7408e83000e00c4270833f06860b1c3419175021a309c038806f085e461c6aa86670a82375416885892411038e00380311b6e038c0038031021a309c00b950302aa0ce41204155800e00c4613810d002e540c037917501c60b1c27086f318d2355474285411baa1d3416840e3800e00c40868017051902ee31b863917b60932018c0bb1d023a0c003803105e209ac341879503fe17140aa8585021a1d34037854a8177001c01882f104d613bc34394290b0a0934038806f067a0a5c2a18b3f03fe14a4242823d1b4235d473e8111017604ac01684b701c5150e003803105e209ac2778687049a01bc038858504e235246a385298cd6461a19ec00700620bc413584ef0d0e09340068231067a363c70f451790ee3df2277c03105e2001c0aac20d0d0619ac35f826b021a309c006807100de545c2f3918680634054003803102aa09cc8ba8585021a36540ab8ac1085e0a9670f86ed21d645220aac031000e09cc8ba815506820ce40868c2700de10bc6ce86f318d235543a68e85092237520aacc070de60a92018c00704e60d0c0ab8154800f001c018844a86ff03141669364811f16ac28b40078062001c1bf8bed04f60dfc6bf803105de2edc0368c77000e2e4c12a86b90cfa1a540478ad111b615443278c350482212c67691fb09de0334306852d00da27bc25ac8431fe903362fb80cd0ddd0dfe018800706fe2e4c13d87a086ff00c41bf8b9304aa052c25a852901e614b41a08ced14b514a601880ff09b701143c7437f9afe00c45db806d000e2e4c12a86990a8613d41bf89ee85f70bec7bf44c598f6426225ac007006209fa1bfc8d11fe9023e3a48240809b0b649b240319fb64054003827d04f20dfc1a083370de601341788ec900b600c40aa90170cfa2b42018c00704a6055424c8fc9171a1fdc3d287af0062023c7af84850a8a12b4a078f0a809b1bcc003837f068209f413c82c7009a055480b8337066a13d42a186991afd013637f800704a601341298fe51ebe3f2445087ef1719013676a8eb51dba3b9c450804d0fde080c77244999e1604ac7af413382663d1c0958f7e826704e40998ef286ff001c13c829706fe0bc437993e9187d0dfe14b800704f21bfc379837f29320a5c345849905490dfe003827904fa1bcc25a86c30d8a0a5c1298a5b041e2e240628d55071a415485d8157009a1314018874f21863ef40dc837f29621fdc431845b22a2121486685430cce13fc340930d25de11a46d444b59a662e24775449982ae13d43164333826250b212acbef0665) (ReplayFast.packedGroup 6 0xbd40a2818706e210c476284070a9216d44fd89f1135e184423c81d3255601c40cf8f370eb255920c3c18706e23b1418281970e72085463243058c06108c67785250609061e1b8817b08623b1420381870846065c39c842f1f2a1c741ef4187830e0d021f9c21507bf2d24a188070830f03640f387db0fba21ac3dd851508f612ec0838b60828b061c0a28d108787074c0cf827e828b44dc0c38a0305ea092c1b881871d8a05141e18cbd1a4231bc910842d19350f0e20383c2828b0dc40bd840708460d0406c81e70fba1eec67b832902890f0e1e1888f0fc2242c79b43c382f61cdcabf888d19ed061e17a8187071b1ddc6894305868233bc65a8329010a07e20c3c18727490bee2fe89ae830f092c17d8187226e0dc217cc77716e9061e287808508f2101c17c87db10fa3cdc2ea81d509d204240c384e716a90bee76282fa86071d6c03842fb8eee33ea17cc5b510d649ba17aca1b164a092c17a8cf313422c6c21884e7154d0bd67628b0e85bf0f4c0d08fe884971824762840705be0bd429584a50dae18c4213824b08ae2c2c53f817b0e5a222c447886d0f3a1f8479b81d510f6277217ac2df1d8a0bd489b863114fe0be44f7817b19aa33244468b5e85f32bfc509899b16122c0c2738aa085eb0b7c53f82df19be0b3c16f8ec513de3354664852508f621bc3ce92bd0e410b7e03682d58f022c92167c9b719c226dc3bb8cde84e715ec8878272859345dc3308bd8858f32d465b86dd165902ce05983c6854b1d94201428781b6328a142c5a902f606f213fc5a91e6e05ec8b242738a2a46b2126c96112c61d5c2e1869b280d07e606c81f88497135c17384d8841b2774036899883872d5c0368aa2826750c40994155832e0852096c17b025a3e4a0a8ca950bfa2dca0a3d311290a3d3a09cc5c3261504ce52983cf14c504be52c8a50825b237478740fb836e227c1eb8c82817718fc3238f3f0d3d02be29c89ee80e3067c0e9860302f647ac909406f82f64fac909406b96ba003453e406581be141c86881571ea900de6808ec519dd00b60ea8ca88037227c028400d8b864b9a003c01b001a45d4003801b13620032003c147003609d400d800d00d6001c016844b006e4604120910705a610cc9f8402d800e1994006803723021d34016910700ca358201bc26f0035003600d800d076e006c13a800d8036001c006917f001a01c4037801b1b1236746bf82a505a1003601b8071071a01bc006801b000e0cfc16f82c905b602bc6c38597067a342c07d82650a2d02be05792f280e301bc0038e4300de006c3438585000e1ab4006803722b60d0a037c01b04e6001c03781c301760b446c4800701760e3400d820d00e2001c03781c301760b442cb40bb800e01bc00686ad006e362c09984cf0d9900de225803680e34bcc357828680df12d400680cd000e006c25a800d067a10bc341826f04a20b4c00b8a6c806f00340038241019a04cc26284b4801b001c00d8037001a01bc0ab81530d061994086869f22fe01c43c984d526f101be0038037001a301400d81c301760b445c58d890d0619940868c270d3e01bc3a685c502a902be10686830cca1a4c34f400d817600dc00d8007015e00340968d7f25e60e3410686930cca3d6a096c7c90c360ce421783c3049617842fa86370d610036006824081f741547b48305206100360578339017600dc00d80070cca228c07d85971b0e1b3c142864123320934685800d00e201bc13282311c02380c8c340fb806e309c00d40af817600dc057878f05a20b1c00d40af815e00dc00d80070cca419407d40af8176001c9c180af0b2e19949c682d081f7057429b920a8177006c3438007006e3e7c12680bb0a5a354a05dc12d000d00de01b8273003500de01b838d005a006c1068007017635fc341803e8177006c01680370d0602be217838d00360834003803f04a2362400b8a6d05a100fe3328468806f006c00386870d5a1994a0a86cf01e61bac296827502b900b622582408037006c07d802d068600da00dc0fb005a371c003803f0d5a19f436691e3183200dc16d8f9f003643aa01bc007005a03ec6e3878f05f2306c17a402d800e00fc356802d006e0b7c8f94037800e04bc07d8d7f005a00dc26280cd007e306434c82d50f1e054412294fc806f00b4003803f0d5a1b340798c18805b03ec003803f005a00dc05780bb019a09f435340bb800e508c356833706821b3c3388302806f00b407d8007007e00dc09c80cd04fa02ea09cc6ad066e47ca01bc03f01f600b40038037019a09f407140cd93de1e0c4ff40378d5a0cdc17d402d807e00dc13f803f000e306414b86ad0d9a12b407d8d7f0d321e3c0668d7304a6306c13d8139005909fea1b82d2819b00dc003803f015f1ab427a8cea806f001c01f8c1907be02bc09780fb1ae6094c003803f0d5a0a5c275867d0d9a1e3c375804504fe1294167803709a203321efc007007e1ab48f98007025e03ec6bf8aad0986132c01f86ad0d961e3c02280cd19d635cc3738c94819b154406642f587be3fd20a8c2f5213103ee003844b02a20b7c895803f0d5a1b3c31e80fb08a60cfc31f8d39025e1b3c338912b085e359c9fd867907e50546225845308aa0cfc00382db02a11156003844b066a00fc35686cf068219c422a415182a205c222ace370605114e003803f0896)) (q (ReplayFast.packedGroup 6 0x94407a8a1b09c60d0207ac47d00f203d2128d39f2562027c4bb86c717a22d4207ac96d021e2a2a05ac5490b5202d407a817b0682037c12884591d46145c152c88b0baa1d52128cc1d058232b207ad1371596141205acb150c2634046118c8f19d20d04658847905061d140d081d51126211c1524019853210b489b837101ea006405a825105fa27644eb89f102fe0c767518885063a278a128c0b5003203d414c8155226e0dc49588501028a101c211825105fa27c44c8917d073a470217ec145016a27d2128d13704a20dc2173c9bf13be0b044e4425193ea521428789e2816b03d40a2829902aa170489b8371220210b400c84d325622f2405a866301b6177430b82e70d8e069c3f984571226112427984f50236167c3a582510cce11647a88f3b05fa3caa333cc6119121fc465642e79492298c52986df05cd198e6118c8f18c61b7c8fa8cb0816b03d420384d300320a64216913706e205140db817b032e199c331817b036e19e40428eb7016a0cd452f8f888cf3317c64392211955199e07e893b0681198e06d817b0b5205240f38c61191221443ed431381b20c4a269c14502aa0a6421180fd01ea44042fc83410da6271426944e394e20b0452444d3868205146588c230eca134a00cc155053244dc33192b10a5e006427180f5085a27644eb89912442278a331c29908460d040aa814509c603d4958850113c627d4160891289c7055414c913709c64ac42978019032e03d42168371028a198c16e8a63151e294c36e82e7a3ea29c216ec17b275e03f417382dd1f261c047c44663828a323c545866198c6488465844e385320554958852f01ea440421685f9028a108c07e86d3068227146808c8f09c632c207ac9a102aa0a6407a8663256247040ba897700ea13a489b83710a0239c458740f594360a6489b86610cc613a42168371161e2bd407a8ae68cc7055414c8661226e4ac42978019085a0dc450d8afd15ea2fa4573431386263c12330c1450532108c07e83410da62b2c58a86419e1e03744d0462d8642303a271c6dd0eca24b43a284e30fad0a66125806d05323382306c7d7034656522cec53b22490646398859d032117d625285e7934a305221bc97513f90a662128299086d064639881908b9701b466741918b82051430381908b3b1b5c24a8e0a8af71a642bbcbad07ae3212143c06d028a333a106c737111e1f840bd806d080e235c0f381d5050e08321c8c06d11b10a660aa85c10e9a1d841c8839d053206ac378928a853305542e0824b080e3394ab4806d05323362281c4a308f2140c44888710971152e90d85dd273e170430b80b90356558ca84450596362c3ca4386dd0a0914c60178b9889df449424d800c89131c5c3cd41ef8eca2bf20aac531091233cc0f7913706e24e7c0aa84ef0a962a548088d2119ee31bc52a8d108a9713bc298814519e612240f791370ff20dc49cf8155084615246908a9519ee32f41a0901108b207543b280df0a823442277c531091233cc0f7913706e24e7c0aa817b0a9606dc0cb8d2119ee13bc29985191f21152e2988cf3091207bc89b8371273e05542038423068233dc28b81d5197914c60a281551a0d07be0aa81ef1405143e1a084d183aa143a244ccf300da055466f438d8aaa01b40bd848882ab33cc0a284d10a624e7c89b83710ff21ddc0aa9125202214041c685a71a1233ec251845908f24cac8e18c730d8a24aa0aac777028a33cc2688531226e0dc49cf8d0919f62a642a5873902aa31ca2a5c407084633041a081d50a2d150e42092ec8a83140c48e8871110114c60f793a48a53065c39c82148a2f1164287c17b0e5a43cc97d44ef952a13bc68c450588f238ba277cc6f02fa344451e8cf683df44dc0f744578b86051436381a72836073a0f7c4ef059e05142038b250ff20dc422b8d211a0e449406d850518de05fc2838b73085a32f464d81d503de4a0a283c0db0ac6074c9968d110a5e33da282c1450a0e341a22bc2cf09de2c941b881450ff2101c28283710ff22a546838c6f02f616a406d81e70fb647f44448e8f0e6e49ec64d84570a1e10b4abf450f82f6052467b85630786518468845058a920b3c0a28423152a34846838cbd068228ec3b281d50e661f5c67b891d156e344200cc6c7034e00642ce44ef859e0dc42038cf109de036c28785048a2b07541ac450f859e33c427781450a0f108c4b383408a0b413c3bb8c7289df05143bb8d0889d3051458a44d1936e1342273c06d1951136e3a681ab078d11ae23592c9179513560368b5e8977041c0e980d90b9612ea268c77719c1051694281448997286c263c06d14fd131618192aa828b4e740a244c3964a01b466f44b58f022c2a254cb1b00da3352252cb5f00da2a9a0c3c187152911ee39f92c9267505163049101028911561e684a888a70c843708fee87bf01b44d0430580da2c3a17acce515010a66036874d0ec232a438b8da284972c2c3be8b26828b18244338145152a092c0a28990849744dc0a282f504960dc414c8305032e10bc099c73914a64cfc099817f1f6d0c16125829908620bd41b88603028a3b142118a83151e28ac53883410a1e24b495787d6853305140c3c7771531051617a824b080e05142188187060a26b489b8298860b44dc17a824b06e205ec0c3814508623b1467b8d11111a2dca0c3d1370496) (ReplayFast.packedGroup 6 0x640e98a05037e31ca00cc019006e2dd2042c0f50532055489b8371012a4ac428080370032101c21180850a66051c5ba82dd08b2169468983411532037c0f74147828a00dc6844085806e281404a8299226e0dc407a808508b2121406d8148810b0a6421180f5028a025489b87f902aa0dc401b801916ce27dc0428cb317c22a344968e310fae4d0c64840f5806e03d40a28095006e00642038d0916ea28142b18d13156e33ea07ad39f19f502565938037880e03d40a7829902aa44dc1b88191006e0b74958814702fa17040ed8533012a31945478cb502fe24f43b28ea3192628b444240958dba234c04a817f2b5507be5e6917c83b726444eb893d02fe0c744ec403782aa4ac4203803701ea05f40a78147053244dc1b8819113e214cc30285c1028a33bc63086dd02fe0b1ca8591f5150624f464441918532055489b8371256203d40a3814f006e00645b081910a662d242be8b6a832305f400c89ae828f053c0be80f5006e055414c8407084606441b88549256214040ed81d303de0b740a3853308b21524302834101be09448be87170d8a4792128ca8f04a229c20a3c40701ea053c14c815503220dc40ed8145006e05f4211854903de0b7407e86d313220d04562945b028d0b760e987ea84a31d942a041ef83a64ac428086050682037c4f885330c2633bc65686c509461d9446f41db82aa4ac4280829903220dc401b8423029e05f407a801916c2076c515834122fa1b1406f87b883b71164396888510f226bc299917116d5053e0be80f502aa0a640a28407029e076c0e981ef13ea44dc1b885fd226e4ac429985010b822a2c680893d08f2323c6f9810b184507be07a81db029e05f40aa8299028a101c0c883710a92169495885fd151638c430989f5191e32c4299874503461d944718d0082fb03d40aa8299080e05f40f780db0a3609440e98e990fb6222416e913706e2216444e8875265a294a16ec0f503de05f406d8129006e055414c819106e211640a4425182fa07bc28d80f501b604a401b801902aa0a642e08407226e0dc422c885904a228ac5a4917d127a1c5c5a691e50de60b72128c299028a108c8a086d301fa0e0c7a741ef82fa03d40aa82990b820514203913706e202140ed825103a62a2c631893d03de497a128c0f503b605f414c8155226e0dc404281450ff2108c5458cb1068238c449681ef8c1a323a0edc019028a2d920bec0f5006e055414c85c1080e44dc1b8814f02fa074c3cc8c8924121c5c8e58a8323a20e7449e417d806e00645b0414f806e05146744149a26e0a640a2842322821592042c019028a101c04283c316c903d601b801902aa0a640a280f502922c3c58a91010bf244dc1b892b10a02268450d8aa70a66152c58d850515ea2b2c3a281a30672076a0a4c149028a055414c803701ea2c5488085f9226e0dc49588501134214cc58d85050dba2b2cad1842302fa2b9a0a4c037161d03d627481490532055489b83712562140401b8019028a101c5878a1b154e521c988917d0e2e2274442883f01ea108c0f78afd1c622b9c0eb840106922bd207ac12901fa1b4c1a08acb01e905262748155053244042fc913706e204a401b8019028a101c5878aa7010a067c037842315fa2b9c40f817d0e2a0dac954406f81fa1b4c0a74037956e055489b92b1029200dc037939f003217040a289f5132227ec4d781d304a224f44ec81a3288e273a0a4c037273e268201bc14900de00640aa8145080e2adc01b82fb0ac6269461542fb80322adc0a4815500de44dc95885c114562dac36e8251169224f45a682dda3ea2d4a01bd1370ff24ac42808ab7090a2d94545803703a6564436e817526ce11b2128d591073a1d8424d92e88293184c00c81550532051458a92b1226e440455b850106e217e45538b1b0a92128c08386dd276221fc0f78afd03ae1762037c2510532052489b837100de06dc9cf814505f6065c16e42fb853201bc0a4939f028a108c5594251829201bc9cf86050032101c4d782512a16275a128c01902aa0a64203819105f60dc20a4d39f134205549588501156e01bc00c8148829f2b2c320834082932a9c58d819f09461b74a4e81d715f901be274801905320514203806f289e43b42fc860702060dc40bd8b65016b074c4b2406f89d24e7c00c814513ea34045b28107256e035c658401982aa006403780b5029e2a6205ac29904a2052405a806f003244dc1b881451532281467d8c4108ae1fcc06d84590642112479d425180de00642778a98829302d4037801902aa0a6489b83712562140450e8977238201d40ba84ef1ce22c42037c01905320554203806f016903d606e8f4e80df10b489b8371164e327c42981a102f6036c0a4806f19f60f5c34c8bc2816b00640a28d0880330a640aa913706e24ac42e08019273e11f405a80f504a2053c17e8a5315062a3c524817f09010bf603c82fc829f4ac44bb814f0d8d0bf650d890728a9094605a8299226e0dc42168019273e11f407a825102f606dc0cb842906721bb40a282fd08b245047d486fb1f7d0bf63338c1c84a307bc5878af51636133456d40f5816a006423e80790532055421685c12562051407a86631206515450a40f5816a0a642168145162a198464740b5803211f40aa829922024e7c216913706e217e495885010b8205142038423016a))) (q (q (ReplayFast.packedGroup 6 0x101c0a8412d80d603549cf8147080e006401b806b010a10bc89b873906e210c40cb83f302650476683842f226e0dc421881910cde2ed46318c8f07ca1d72042c06b006e44dc1b8814508460474042812d224a14041a08cbd058230f2096c3410d8a0d0436980df025a2a52042c06b01aa4e7c2038145003200dc211811d010a051e33786a0810b1b4c1a0913706e24e7c218842f010a2d4c5158ad709a1021689b939f06e20494a4581d30c2a1b1489b83710b4e15243fc939f08b2145c0428a8f14c61d0c28141258bfa2a0a08ec06b006e035489b8371273e00642188145080e04745b18caf19ce17f454481252022068c67f88e71841047606a811d00d600642179011273e10c40a28cb116ca33a46808c8f0346239c611411d80d600dc89b8371003210c40a28407151613145b240d5803201ac01b8407023a44dc2e1862b028e053c06a8a0308620dc45b9850718dd03560a7806b226e051c00c842f006e0dc40a287f901aa275c4f1838b13b103560358019086200dc20380db01aa2d2428a8b5281ab074c1ac81ed18a60354625414f828a341c0a3801900d600dc89b8371086205142038b6506ea318a0a3c06b023a170c3158501006e44dc1b881450846051c2979311029e0d0436980df0d8a03f47a784590ce60b9a0a3c145006e01ac21180fd0da604742e1862b0a020064218840706820554adf9469028e2d8a0aac06b023a108c0a285c30c5614fc1a0803701fa1b4c0a780df0d8a3d0c3ad8f57093652ea0a7c14513ea01ac2118145068200dc22480d901fa4f2208ed1370239051e4f98cff09762f7208ec01900d610c401b8145080e0dc408e8197085e051c0a785fd02661c920a7c1970e7255fc515817d16e5051e0c88d06823b04740a2803700d6108c07e86d3131e0d0208ec06b006e0dc40a280190862101c5b285fd151503d60368a2316da2d646ac81c280d710940a7801901ea01ac90d859d0bc2130c979821906a645241ce92f480d703d42e1814f006e01b400c81450c2e101c03581f303a6051c3a491a304320d4c39585cb023a06dc4fe815512aa254c74c932f0fae1f249798469221a17c49909266836f086438b81d300da27bc0368e990fb6222444e8cc8823b08640f9868d036e4d5c87686e5023a53c48ef41b78e92074c0368079036e23b44f48693142e271a0dbc5630951051e0e9806d199a27b406d851f1d321f743dd9391182501ae07a803700da00640358219073a47045af406b8b8606dc0a7803700da00640a28ccd12b627b45ae895d00d6036c21991250d8e1a6c21d854f18260d0c641941b13262eaa07ac1db006e03d40a7806d0032101c0a38a7f03df175c955414780da17f453e40f581ea053c01b806d0986051c5af40f5806e01b40a2840701ea074c89b81ef1a0629e44fe819f244a3a620f7c06d03de17f44c689a5148907be03685fd14e903d607a81db829e00dc03680190986468c66c40f583b6053c01b806d080e12942618a7f13de03d40bd8ca9190a0e440ea81a10d3215dc32b41db829e00dc0368019028a29d466691a31a06175c106414f8eae07bc10a803700da076c0a790110b3a449428085a70aaa12a40378cc90de62cca0a7c1db029e00dc20381d300da27bc06d8e990a3e1f743dd93911829085601b814f080e01b42fe8a7e829f1d5c0a781efa26e18c20a7c03700da053c5af87b7273e11f401b81450b9601b42548a7f1ab233220a7c03700da2d7c01b8145029e0034892806d0499053e0ed8019086600dc036814f14fd076e143803682fb1d5c0bd817d11663eda0c8c1db03222a2a0edc757168a05f451241bf821230520a7c03700da32a40ea8c85029e27ba0c8d27718c505f60db85550a5105565b6806d086d053e0d083db0cad04962178c8c806f04940a79137006e00640e8814502aa4bcc958853306a6086439e91b115c1055689b8371273e05548088ae7162a2c3c592871d01262c6a0aad1370e720dc40cb8ae714360854592412593420064092814f006e07442178145164a4bcc224913725620d4c10c873d217a46c413686490dd62adc57a8ae715fa2b6ca4383490642422a0a7c037084904964d08019096a10bc2188af5024a2bf455393b5020a2b6a092c03715cd01be66c844d199233543009464806f44dc274801900de4e7c01b91012562178429992f30db22c7c5878b1b012b169423c929124fe498201bc4e9226e00dc1b88601028a108c56586d300de4e7c00c8b25161e521c2d38519010a519458d40858a324eac29985e1219e46c4092406f828a0214211806f09d10216585808503e613a400c82d50e920254935839d0b01025689b809482930b141e883d5157102561a982190e2e1cac483890914362bf458f8adb033e075c05b94470fca12a487b932f113a4d5c5874085810a02545538147a56214cc9cf81450b8200643a491010bc21dd455691b10bba10c4219842708ce43f437586390d3e0cdc10f82ec812b02145538019028e550c04a414789de025600c8431012a2c2a07ac4330031025600c91a3080e268458f8a1b0b520cc42198af507a60b7c2238b0f10aa1a648fe81c1157502165538b25003210c425a4037896a130a00cc14502aa0a6401b8095256244dc1b880f5010a342400c853318e615f46894019812a051414c803701ea0214684913706e2) (ReplayFast.packedGroup 6 0xdc21180171af20e741cd82f306e201c4092843102390496abd833e823b108c20391d9038e067403a81d50bf60d0408e81f70fca1f640f680d31862228c157411d967a26bc18a852703f101c601280370846005c6bc839b073a55143a485c925ea49448af91492312345c0a88340806f006466e9585004a00dc3a9807123a103567d590a10ab6428a01bc435086632a4012814507e2006406a89571822564c01b8343167630444f58321184e3f5201bc025034e00641f889572b2627ac2158037004a1d2434a801912ae1a3c34c8cc70b4a49ac234872b073a1b6464a918519a601d454340d5804a05141f881a70e9210ac01b85fb0b46172430d840701aa25845d68c8516163054ac9823703aa0c6c1a189ef0a4e4d2445388a9115e1f6443587bd03d605d48c2807508761dac7098cd50b3e4a5423b848d199103560128145034e10ac01b85fb080e2f4458589ef03aa149c9a488a70fb207ac0ba91d880e30e749354037803200b6a738cd6804b00b421780d5005a00dc012814f14e2468c1b88407174a2bf463e807116a50356016842f01aa00b4012814f00322a4c01b91a306e200642038c99177e2c8c0388b7081ab00b4217814f005a00dc8d183710b46009406a8a4911f223f45318a2b1436419c0d194d30a422a3c0c48a8281ab00dc8d183710846101c1a080d5023a04942e292631ba61c5c9558c9708920c8c7ea414f886200b2092c5fb024a2bd42028b0e824b075c0cf8125011209fa08ec5fd157503562038b4d165e2a9c0d083d703aa0472016c01902aa00b406a8cdb14f6053c5ad8b070032101c2fe956919ad05560168407029e561453f8b0b094a55a42fe8cd8829f10cc016c019005a3372096d3e912e100b653f8145004a101c2bb8c85161606848d18cd9005a0472038c3d700e10096012842f0259051606a801909c904b601280d5003204b466d895712b229ec653868f0d321a5423491fb198e10cc0a28c1116b632540cf88e719a504b601295850d3255a465494e7086629fc00c8407199604b43eb87d9221a229c05b92030a422d5a0a2c72b06ad00960128145006e468c1b88019080e10c40a7890d120a17f447b414f806e1a543478423068200646e692f318324fa400c815515250516012801919b900960a2814f086200dc8d18371080e009438b88f9121e4aac483414f886200dc34c91a306e2053c5158a1b1506522c0e98146829f108c00c868f0d2a053c9f48c19068205562118151105a014c1cc8ecc82a31124415414f9b9a4bca0a2c1451951051e2908d92828b56140a28a7f234600642038699190a539c66581a1025a075413f87d70fb61f648868889114e4b743969349090e2d5a0a2d58514fe468c00c81450e2e332c20381d511ae539a0a2d1a30032101c931869929ce332c2c3812d0fb2229c9a494cb198a28fc8a64133942229a4510857514ad04b60ea88e881fb03f466e40d58eae035208ed21323d223a207ec06d164502160c7808481ab005c00c8d7e802f108c1a08017025a005c2178c9b164a32f400c8d1d0bfe00dc20392dd03461f94886926d0fb222940ba892d1406494467b85ab0d09005e00c82250efe006401b80d508622dc42178c39062a112400c80fd25ea029400c8c391932068c65d8423073246045e995b302be005ca9d91970a5a33d44738d0e81fb30e464c8bbf07b208dc613906081ab00642c9801913fe036465d81d5080e10bc64c92dd0fca1f6490f81ed0b9a4bb461c4037806e2c9400c8224806f108c1a080d5006e03f408e812d88622dca07ec0fd0bfe101c2fe83710efe32f445b851d0a42341c0c18cf6823b1dfc07ec0190b26006465d8c3903aa108c203819f252602dc2e687e50bfa1f641b8945103da341406981830c1633d44738d0f22464624a26403788460d0401b80fd152900de07e80370032280c68e8cbd0a3e1b6a07ec423006e12b406f80fd0efe12b43698019158e3c3a042c60b0add00de2118341006e021406ac01901a9021600c8d8b010a00642c980191976075468e8423080e04748c4944d030604b41b8411d86520364224811c825b0c0c46b411d85263c1206ac6bd1525021629386db0afd01ae39b8370806f0064682877f1a0d00660358019010a1d242e08431006e051430b8aad01aa074421792f3089244dc88092b104320d4c3fc83710bba140438b90bd23621cf432486eb0a6614bc27891490b3e067408e812d038e01d449c81332586051c630836f13e1051e5a18b37028e26a2099c13313562d1459c814786420dca099c13302fe0dcc38083c08267275462f81fb17e104b60d2842f038a19741e2411d810a17040358019006e035488085dd0e924ac40e892f3236244dc10c83530e7a1924375852f229213d42998449085e10a40a28aad086204741e282e1061a278c4d789d913ae11cc4c8411d8406567449c943e81ab02140a285c100322ab4035842324c60e6c06a921b1236178407e92f308924fa441d40d5810a01ac00c803723460dc42118145155a10c420380d501fa0d045629469151607bc5b240d5810a01ac2e0801924c60e6c1a984230e924e7c88092b10bba1784224842f25e645249f488d507890216035803701aa44dc1b8939f00320514042811d025a04cc80891250a0231bc67b8b311a2104ce096806b003200dc89b83710862)) (q (ReplayFast.packedGroup 6 0x5c04f8dff25ea08c40e140b580b207448d8800b0c3e1cf432886490c9e1bac4d78b490362104404b8007039e11240f581a501de510202ccbc706e205142ff861f0ef61dfc0898059140231c40bf8d990fae1f6488688a725ba4d2414a852119f2108405b8a9680b3044c3bd85a30bfe0164a6d817f27ea366438b87d70fb202e491f910d114e4b749a489db0a4248a4645405982261dec2d185ff07d6536c20893f51b321c5c38f87d70fb61f648868889114e4b7493d93490a4205445bd83c3016a0f8c0198059284229820a8ca6515e22a12089c77b0225051630f80770682187c6ff833c8227002c5ba4067846e09a2005c00b00ce139a04dc1a70225002e00580670c3e01c400b8919000d002e30f806700e2026c30f806700160bcc6bf409b8c3e019c04d8070822f423438090b28137026c3ab8067183d026e04d80670c3e005c00394b9001601b426181170b92258c09480170c3e0fe434992630d3210cc97991b10e56477c3c283431ba6371c11f84eb0d720c8411b82eb1b19045e036806719b205dc1f088af0f7a148c00585c90c3e005c0038067034e01b41fc92630e2e1e1472883210779026e033861f002e001c005806d013627ba087d12907fe07b2050c211041607b204dc06d0986246420885c918ba258c08740678862002c0d3861f022e04a4033809b066a11244128341000e0364209814512ee274415893ee8137187c6ce800b00ce112c00b82c70142026c48981a7022e10b430e85c923821c4ca0b93c1064209ec0a842c78016069c30f90e31b39019e1638117085a002c0d385c9238225dc489821d00ce47bc49c832102a2112409094da82a33f0c7f98fd51fe20d9c1d6815080cf002c0d3842d0b9208744bb91c10086045c094861d09160abc1b891c102ea149c9a48e51115e1c5c3de824d0416244c4bb80752382010c2e481a70c3a149c19081430206302410080370bde0274033874b03fe040c7ea8f610602190c7ef4117822e0b1e30f8d9c843b18744dd898b27c1045e00591c112ee010c2e4842d034e187430f833d248624d408b85971b0e0b1c8f7941729b624e40be812122be07ac387833906360872163c0171bfe564c00383410826252a157c5510e8e2ecc2e4874709250a563bd877f193907e629392a682a31dec62641458ef6054203bc1f9028900962a685688017002c21880248017002c30f807180da076c0038917007f1044654402580da0fe421694d90016536c3bd8c9f21e23302005c0250c3e35fc012803f052a10cc3a4861f00da17fc53f8ca9058a03342d781d50342257c2939203114e22a48d087d921ee47f4a73872d02f61584acc8071153606f432f8077001500fe01f8025183d0a660368cd8852701b45d6417780da332201fc2af05320a4c0128749007e4684a73403f80da10cc64281a102f600fc667851d0f8647fc2bd8cc8807f01b401f85210a22332490694e4807f03cc0bd806d0c3e10cc64281a1002e258c6b98e5123fe1c5c2bb9263043e0cdc0bb868f0b0e0b4c01f8a3f21f90b160368c84855f009414a4299804a131a0bbc017293501c60bb8070852b01b41fc429380da00945ea80170c3e001c143c06d082632a213fcba518fa230c4f1426d87de0f6c5cf41ef98162df45048bf883bf0d1c0f740258862187c012403184de00c2061c0c303bd09462d29260849b005c9fd4215802e44120ecc0170be501c60ec807081f70fa407d412f949604ba106c14b0529080e1bc8d2883f3005c52041f78e8e30d20f7c017074907b600b83a283d7005c21441db802e10920e5c0171c7507161d581ca838746bc1c241b7802e37120c8c32f0abd060e00b83a082fb1d2c933416785562faa0afc0172695055625b838082430d8c090414980da05220a8c77f197d053e1ec83b4804b053c2ff83411bfe36a46ce833d0ef6149c95388a7115243dc8fe842d193e0684a688bc3043e009400b83a90d3205d454d8cfa829f005c0038413178d05162098006824b1dec64f411d821611ea035cce100da2c9a01bc1a72b0e129a012c7170e6201aa00bc019004a32ec00c80170482006401280371932005c68f84230682049459140378032009408e8a93002e00dc6ce411d8032005c6ce8019004a2c8c2118341002e347c08e8c99024b30e43a287650dbe150a08ec019004a2c8c203874d085a2dc42fe91a106e101c61a68166804b005c00c8241002e00646ce8071004a005c20382f3006e0dc42d1877b164e2dd464f81a324da0c940ba85270a4228149288cfa80e3005c00c8d9d004a069c2118341002e17244bb877b130a2c9c4c3810f140a0ac448984490625009600b80191b3a108c1a08017080e04743bd8b27153233045ba85ff004a01c43eb87d9221a229c96e92a7193e148490485c519f504762118341002e101c3bd8b27153233042ff802500e21f6445392a70a4e148428e8511140a33ec684920d29ad01c60ea8a3b03d615ac6844037835602e41ce91d8804b1c5c3988da306e1005e00b806d087e006466540178032047465d8025006e108c00b8d79023a0e7403884310682049400c8145187227fc18a8283020a2fca0a2c01916e1047601b8017004a0bcc1b885a3085e10c4038811d15fa2d4c63e87ad13c504760128037002e0bcc1b88071085e10c408e8aa715ea36ac4d0411d804a) (q (ReplayFast.packedGroup 6 0x10bc0128cb118a6303463e81a321b6023c3f38cad106e1a645d2851d079608dc923906680ab2f1c02c802500aa044c04f82f30e260754a6d812508224b7411180c90fca1d9450287d91d32342204fc11300aa027ca6d812508e6536204fc11300aa016430f8731234201dc0fb87410682093410f948b0c3e0494a6c8d8725ba0f5c3f391d5106e05d40ef83b880ab0164ab4877b004a342430f81ed0226027c02a8a05134a165a02ac1ab2ad216ec2a68054813f0164ab482e680ab0ce4a0880ba804b009405a857e804b02d404f8055004a0164305800b17fe05bc30d81d125e61fd436c8513129632d4293932f04661ca46bc8a7082df02d45e34145833e28d205ac145013e015401280590bfe02d41f6842f082219b49cc92dd0346443493688a502ea0ff20a2c05917fe16ec04f8055004a04a4305800b0bfe05140c681f7016a186c0e8842f25e61fd438986d90a2603c40cd8175222606d46eb81c704f63f141b48fc6816b0154a6d841100b2027c01285ff0c3e02d404f80250c3e538c2d68596828b015404f802500b217fc173842f29164c9488688a511620514208819b2a1605d4a6641458f56294a078c94127a102d688981750af2165a04fc00b16a6002c317805500162d24208861f000e009416380b503122d346bc834908922cf485e808586423fc202ac017004a016430f8007028a0b74209834100aa027c0c791131b1216b4042409f8c3e367400b800708260d04217866d25ba1f9c8fe8837089605c46c488cb2a0a2a52042c77f19ed0156ab482de804b009404280590c16002c30f8d8b067a2ffc30d81d1085e07dc3fa92f30db226bc47889d903a64cbc86d89fb185e15c2012c61f010a009402c800b013e0fb402a857f1b3a18bc217866d2732068c2418cf6813f0094042861f03da0ce402c818d0b7a1534005809f0896536c20380bb02de2f1c064c00b016a187c092834903463ffc93683cb02ea4bd46c340bb8356458c21095b51b0e545c40e817c813f16f404b8bff067203cc305861b03a235e43fa92f3236206c40ad94772882049c05d80c90d69021602c80250b7a187c4e08085031e027c6c5402585620b542ff802513c626443c689d6804b00945388c530b5e05e43bd8cc1085e115463e402580b2182c00582e70c3607443fa842f04d20b9c0e8842f2916074c02c85ff17fe1d2497993250fca1f6401292351b3223e45248175222607dc541932f0a1a2a3a012ca5312822fdc2d7823329a614846328c6101e200920f6c1eb03da0b4a173c5ff29b61e34a6c42b185aa016430f82dd0562362c8d1833c85bb15fc8d18bc68563016430f807706820b7416f877f0c162a5411985110a4234441588cf685bf00142a685bb17fe1cc42b381f7247e19fc5c0824c85bb55a42178d9c85ab002c5a9814503120b1e21780b4828b01640058145234602d202ac56728860152158c5b908c2127214ac5670d1a14dc394846283db0a54003419b9b3210443eb8579221a4b746014059858e066c1b1805906e20b74158871d0afe535421781ec85630dc402c819b05ba1c5c2d182d50b92498c90482b085bb05fca8642d5858e0dc40cd817f05aa10bca458c2924da104453842d598525362163c371033605fc02c800b0bfe149c9a483a716a50ac600582b10169066e0cd800b169201641b885a329b610bc293906718950ac63d6812483370b1c0cd805906e2168c15887ad18f90ac6163819b03a601641b882b11806149c2ed42c7885e066c02c83710c3e165c5e382b1a97e4434452841a8337066c30f8017000e002c05a8b3d0c5e002c487891100b20dc42d185ff1af255143a487170e56149c19093491ca222bc0f287bd125e0ef408181090b362dac3d1929a8337066c02c83710b460b1c158852724050b1e1638a5285a70d0403b8c52858f005c0cd861f00b20dc42d1844b058e05c4169817b033e4674041935485a70dc402c85a329b210bc293906714c50b1e0e9834101b201dc538888723390ac645491fd114e1f64452910d03a605ec0cf92b72b0256620cdc00b1692066c02c415196e628ac0a88b4d0b1606843e58743046e0eea0cdc0170c3e002c22580070bfe02d45a9842f0826149c5a68a2b06824cc40b8415196e6066c51541339492298c92e8a36816b1dec5ba40679506023c5454059816a15fc05a805902a20dc4158842f0b46019c6bc871718a636440d18c7c80cf074c2d1800b058e05fc6148a570266290c0d190db0d32419c9368d910fce28bc382837d070e201403342c78b46310c5269067087214845c7869918a10ac605a800b16a50a5620c8340816b01640a8842f06e202d40a281ed87da19b40bf841118b502d60f6805902a2074421783711af2551438b91b1016a168c9fa85ff13ae312c0d892d525b902d60f680591af205440e892f32a8a172405a41ed80b205440f6842f04d31dfc13483ed0cda11cc54a426980162d1c51490f1169507b60a8805906e210bc2d1800b0bfe187c0c4948b264a0c943f285210fb2487c0e1891f14a6318421c86990ec5070e5319235189506260058b490b4228aa0a8c05906e2168c0a8857f00162d4c217894b18fa419c4a685110a4232d40c48cac82a3187c02c83710b4601dc1a08dff1b16002c21788f1135e23cc4ec90670a2214844fd818913e10516005862e813f) (ReplayFast.packedGroup 6 0x17045388a99151607543b287450dbe1dbc47088e510ba48e454788310a5e040c5418139010e122202acaf5000a0152087c063000a10c489b8371021e180c0b7817b02e227640418189193609b409941898c2e1d2488092b10b8208642ee85e10e2e46c4954915f033a12420c1d401249905c61b88439135e071411b858a82df298c218816f0e92440495885c10bc2374c8d892f322be48ac55b8991149208dc50f8f5882df26445388a9514920704515410f95ea043c89b837108620f5c0b78237038a26820b7c995153a2524567410f886226245088a0f140e28340d181d70382041450c81f522021fa42f0923925e61b64418406380c602ea06bc0d717c5018e0318c99004a2bd2031c00500c62a4c61c8237038a27fa06bc2370389018e002802500ab286c4d08c97038900160028171044a02ec002c055000a38c400280552562035c087843d157e0034363804300c617a209cc7610b321d2c34f8e1f09fd043e88085dd0c2e17249f092b10bc24b5c1a9843124c61d2497991b10d3e1b649158ab72b22126c248817520ae06740878b3d139e24c4611410f82722d945a68b6b135e0424087958a8273077c61782371ede3d8c1328eb281af015400292b101ae10f455f800d0d8e010c24d8b50821f56b497140d780aa001488085dd0c2e178496b835308621d248d8869f156e171c0ce8aa715b62bf458a951b1635001602a85c9000a06ac8e892a30e9a48241db906e815704845914037885e0482002c05501ae00140128cbb03aa326400b8c6b1976101c2e48c39046e183c3b28d1f0e263f2a002c0d700aa009408b82f306e2009464c89ff065e045c09c8d1f0e8a184c301854905e6561c002897f12f6172461c82370dbe05bc5b881a7238225dc10e8cbb03160abc0ea876506c21dbc47088e521ee225491c84a1015620c41858d0f02060a042e88037040236342cc874b2a76178c27d8b3519ea043c57485a529920b640c1416f902e437209cd5871932172493184311ba632ec3958b7118720d84a5f8237020a1fa47ed8fd72472544a06bcb2315ea015456d80d7002e2b9c57e8713184e543a06bcaf501ae04863bd8b2681af268402a852708622bf455381d7034604846c98ae705e60dc202ac05502de170c09c842d085e33cc65e8d2116e630f45018189297e38fc06b8d10827301540b7813900ea10b421781910eee06345ba4191885e33ca0c6ca051882269468481fb28f905be6ce842f00ab05bc00c821f031a326c02a816f031a2dcc2188913197a348450187450eca1b7c3b788e52472562c08186c6831b05bc2e18191034e10c4489821d03da06320f7d4ad06e107b61ec93e2832301545a6805502de06445a983d90b86006430b921b226e1774304844b06e24f841c58b3d135e2d245b2823701b63c9c5bc929905b209320c8c191086233ca0c8c055154d05be04f8055004a2dc42188d9c80ab0154060c171044a02ee5df80251575015605d805501824a140f740c180aa02ec4cf8af315f6068c0eb9285224a44dc589850106e22b64a238105163242ac55b87e7161a21ac1cb40558176170c30b8223250a486c89b85dd06e24f840ef81a307b205bc0f981c125ba3f643f3840d106e036c98c81911e12015460e81ed018243b20f9c1a303a6273c4fa944713f62adc350416f83e605ba112c0190895088e57e89a115b6070457a40bb8176027c0128d1c8177027c0e98d8901761d0c519421f82e2112a0f7cb83140507b686993b3038d077e6478c03134a27620e1cd1d19764e6464c41c1aa0a041441c41b588e62dc20c6c777193d054629d880f261104ce129818d036a05ec0e0815103aa04ca0e0c1d5026626ba0dac1d5026628aa0cdccc1181a29c42d4827e826730045318a950e8604ca0c6c9e316a631f40e9825321b61f9c8fe8837031a07bc0e0857324b906365379505148506265c18b7282df278c5a98cb1134a3032092ccbb1a3e326463592211525045e0038cbb082231aa089c4fb09fa11fc8cd40f1a4b2439495b40c9863204147618f5d2a4650ca05dc66d193102d618d832f1385027e1128b24811f0be45b940679f2a40640f28f1280ab30aca828bb8804b0154005862f013e019c02a8025017602d404783ed273219b2047c06703aa01540128d07193631bc96e81a30822023c3f28cf70fb228ec74c8341159a280a05dc77f017601640c7809f00aa00946838c9b0346023c67b92511bba280a05dc09f00ce015401280b58cda4b7488688a50efe341c5548a94813f1dfc02a877b085e3482033c57f00ab009402c854d0016187c2dd8055234607443a492f3085e019c5b2890f12222d345a98b49167a06241a495450e2607dc8d8932f155a119c28e82c12a1e0d0459783350d3214f408b4067813e015402c91a303a210bc97980250c3e2ab403395450e2607dc05a81d303a210bc979874901761044003844901920d2480187011fe103264a2894718064cbc50b8c9281774bcc3a4894301e2285c5fb40b58db2318c647896d12de308c11192dd265e174c3f48d0110fe1de2033c09f00b201548d1842f004a17fca4593250fca1f640e180b50a3a17fc02a8059234610bc04f948b264a1f943ec81c3221a22943f38837004a002c30f82330c42019c5248a530ae61a6491d8762816b318c2398a8a813f074c02c80552346))))) (q (q (q (ReplayFast.packedGroup 6 0x32ea08fc0050da501e603c80f792c201b448340dd81f20bc206bc0d71a590366107820b09820b2a03cc079015b00140f54079928201e40028341000e1064483407992821944105863f042230cc1b640678c6e4f3202cc0151a71015e00a820f26c5009e62e802380da2b9a00ec24d03b2556c1184015802a007403c8645126616dc36b86070a5e091a00ac13912c6001400a89330c9618f40114015802a23cc02b8963000a0d04327801d0c7a1cd432586d512de1d7c06e8e151ead005602b8963000a24cc00c864f003a18f439a8079002a009c29990112756242409d81950c1206cc033405792c600141a08933003201e400a864b0c7a015c29993ab027613e430481b31a621b54ae0405791e6258c0028341003a260c499864b0c7a1b3c5fe8e1512de1d7c06e875b1e85008e3678bfc803b24cc00e80790a664ac200ec05911fa008c02b801d121205d4228806d02f605e44aa8b2b127d015e475806d11dd0076011805900f2114400a86450c7a007402b80ad01b2240447f83e9010606ec8fe88a901ee515c34f40f792fe047c0fc40d9803a005402c8057015a008c325864f0ca6191431e806d122a020c06c405780b2005400e80570046192c32786530c8a18f4484806d0fda036646d802300b201e42288015004e064ca2b8195129e3ae429289510a563aea011c023000a0a3400a80f70c9618f436780d903d604cc13c833e81b300141a080150c7a0bbc151801704690166098814300b200142e480790c96191431e80191c7e089436a8ab703fe04ca02cc143000a0d0409880790c32367c00a864f004e008c00e890912fe23cc4a380590016036417990f51e120d744a181a31e0e10641b4926c8287258c09cc06d121104ce325802305220bc2098c0150046172407c80791c7e24ca093c4cf231504966528ca108b2328a090c60910cd026e0fe809a81e30cc44fe40c9955603c403680c8821f14442e740f19562102455740c988222e8205cc2a91ec902d605a8ef1057e3daa05ac2bb05723bd2052c0a505760ae478740a59dfe0afc7e74037804a00da040d1890cca06c203ec2ad1a8222e2002c00502520a5c07884070032005c0528125016a347c5b88b2312f625fc635897912fa32ec0e980b91b521d94a8580c91b3a05e48ce819f0c0a2b8c1b887e50fce207c09087d9243e47f41a58cf503ce100c2d980bd037a020403e40b9814a03c400c8d9d021e001421081ab01710496216810e824303cc305829481734744921874d0356272c83780b8821f02940788017003202d468f8b2318d6326465d91f50dbe165a05ac0a501e2006408740a5885e10c4078801703a2006405a8b71164631ac64c8cbb08e62a4c61c8121014a4bca090c0f1003232ec00b8c6b19322c8c5b8847315260d2420380050672347456683cf276a20d435082f721264bd205ac0f1002e0064012809f15fa2a9c57a8ae703ae048450d88b5079a02d423285bb06e1048607880170032027c56d81d125e62b9c57a8afd014b029438980bb0b0a543a052c699002e0744979800506724bd40528d7907fe17240e781a5038e025c00b80190d322fec17182e1044251040b0815b033214f42b68126822f074c96c919c820b1a8c2ef815081e3378400240d79f36080c1bd83651f3103065eb8ad502122a92043cc6d2825018e32d8c80800b00140608062810b05e42da83e701e1018e0438005010a018c0828b2318d627fc65d8a9301ae1a6467a8117085a2dc208bc0b721ca051206bc0d71b39041606b810480c7021400280d71b3a1d3405c85c900c50416012812081af10bc042c08501ae0414087c025015504160928b2281af021400280d708621a64082802518d6326465d81b5152504164d08af516462b9c57e8a1b15b62a9c58785af079a041432c4085810a043c0128c6b193232ec68f928323ea21148d590dd16e21b7c489410f81560216002833503a2035c21892f30e26043c0128c6b193227fc65d8c3906920212087c9a115ea2c8c5738afd154e2b6c2938349020a0c847bb922b2119035e087843101ae070c5b840d7804a035a087cae7004a31aa06bcaf5164a2b9c553939915f903265918c291525030619a8df8816b0d6c85e9182811f04c49be40878032001419a844a80c706ac98591af04ea41ba008c011042901562378aac800b030402a800500c6035c043842d0032165c0128da9067a020c5b884490191021e06b805500c600142168087226e0dc4301810f02f6045c041813907de04cc04780b5187904ce30b874d256244042e0936b0bba1c5c954819d02fa12448af411782f616a409989af25ae4dac8ce89f50e2e4e1c3f2410f8762061a043c42d004a045c61c8d9d067a55a41b88da9010632ec5b894bf033e021c3f340d780c6015400280d7003202aa06bc44b085a0c3c5938a1b13422bf45538adb01061dec0eb8e2b04e62c8c5878ab7163502d60cf80830632041495b87e70fd247f43dd828503de050a043d1fd0509018e217805580c6006410f8055021e018c002808701ae02d489b837102f62764041813907de326c96b92b10a02066c64781d5035104e676381831f19035e043810f00c60f5c5f182370272035c09941398c2e44042e087cf1fb104ce9d28a02810f00145318055021e018c0028187132244dc96b910125620dc45f185df030e) (ReplayFast.packedGroup 6 0x37441c980030356005c2f585dd09be03b433880a084ff000c14f85370bd617741bf84df04fe06de348823a81db03b46ba829b1ad503b6153829d1c81000e2f585dd0006137c10585510262001414f85350d1a35fa019c06d00163372001c4ad090a082c2a9859101da06dc04e8a27000a061c6e881890306064c2a685530b1a163c2c8858327b20e4c7e982a10006391c73e8d4b006639b2001c65b00050a867258e731a9e3a04019c26701f5000e354821f117622f4403885f08b6000c019828b1a8e0fd469f41b7830e37440c9829f0a6a14dc25684850a9a154ca4f81b71bce378c6d78d2f0cb600bc22d8863117e087a14fc5eb0b1a17742c184d709b2402424f42978046293a14acdd1054e357a132c265185e26ba029c05326690a461c993e4851b570400242899bc636bc2ad8dee80e716442c6855300e502e67ba8d0d057602e47ba4287926e001213fc671009e05c212bc257000906f61128757037a4e7c04f41bd800a56ec00295b9003202920b0c0cf037a46340b040b5816a0af213dcea3256a12f2121c7d30485030609480c084eb50341d9427386d214c2108c16b0009026e107809a841b012c106406584221c4403241b784f60ba2050c0a1036d04ce00b813282db01b421f8b1514362c6c1348adb021605b4622426d88e227e44d6810b139906fe03681bf095107c60f884a8845f37440f3c1e705360aa472541e79c820a7c7404149888203ec11783ef098503ee2208bac80a30bbc0f383b2803701440a4801b01f629f2134c177161d09960948d15185e35b2039c0730051096686c81e684af006449b4009900e1f541a78351001218cc14542559cc60da46e1424d9a4a349c2fb409b8cfa026a124c9fd13ca11644f34247a8c6263211ac0970bed08c60568231002e3172118c06d002e2b9a117c4c7142508b656f806d189d088e20f806d08390886338919284070a1c101421f8cb6459a101c203161508562098cba8407102c57e4153852e054a00ec2970039080614b915c82730a5c09c41fd8b2a0d02076c0ed068100160028340825b0a5c09641fb852e46220fcc2971a2d07d614b89b483e70a5c69a40c3852e030a0f7c2970e9d04c6098834083db10541a041eb852e1f8a0f3c29726c9007e14b801e83bf369c1a041dd852e08b20edc2972409076614b918e839f0a5c6f441c7852e4a7a0dbc297036d071614b954a83870a5c11741c1852e4ce20dec2970d7506ee14b9498836b0a5c19340ef81de0d020d9c2971a8906c614b93e8835f0a5c9ed41ab852e38ca0d4c29722d9069614b9116819f0a5c067419b8d920d020c9c2e50681064616d8340831b0b5c1a0418985c20d020c3c2cd0681060e16c834082eb0b0c1a04171852e08c20b7c297067d058614b828c82b71b2c1a040e981d20d02079c0f3068105660ee802882a7054c3e3413d827a0094592414d8d061a7209eccb908262c8206ac13d01aa0acc15a8f4f1eae156c77e40d581aa0afc61b413da13e04f415b8fbb2182156c865409b8d72019200ac015013503b600a80ec8233005408c4145802a0b22099c015051104c600a8ae88227005434d40ef802a03ba082c015035d03ae00a86968177005499740a7802a477a04bc01523f5019600a8654805300540144049800a01249ce86d280934e7c112833b0d4201249cf8225014e1bb419d800506824ac496b8159124240843628ce9176a02247674049844a029c3768097009200141a08a8f12422a643bb8a9525ae1b4c4c080651515029e112833b0a664ac408285332562089404fc33b0d41025e04b8533256233ca04bc2250dda4e7404f939f012e01240028acb0da633cc958815915b61b7c7768a1b01122c3a04fc22506762aea04bd39f226e0dc40248a1d0b52089419d8abd061e00141a08b1101124e7458b8b050c021464362848f10d221ac43988c509721c1c25086d915ba14cc9a3862a810351d458a404980920cec0a840498092025c89b837115764e7c89b941f262200143698019089644940ab8080812f012405d4081a83e4e7c19d8049000a0d045da8bb10d8a037c6164049800a0d0412980ad0102027c2e492a3012e073c0e38249034a1e446ae80490226029c00a80050682357415c82a1026603ac8f986b31d56099479840a7802a044c00283410102027c2e48097038e4a8c1298249039e06943c880ad1aba012409980eb014e0a9c4518130826718fca4b41319da2409412f902e822700141a08081013e172404b81c72546094c12481cf034a1e440568d5d0da6012609981310092044c15f904d2056097c76b4133857604cc77182571db504ce132825920e104c600a8133029a097c8268145055204c4817414d802a40ac15f82a9014e04c48124133802a3b5c15f82a9014e3b44098c20f24f1044e05382bb1d5e09947a140a79d523c5412f8f1c813f02b4129809f0b3a1a8204fc0050682001c04f8413026101de04f80770261020612980a70d42054405680a702b2449408980050101044e00289d1029a05640a9834109da001c0678497022604cc0ad8254826704cc15d82bf1e41056e0ac815302b61374305804682b7054c40c4151815a112a03ec00500fa0d020a2c2bb057e3c720a1c0ad03b504ee722928f1b6904e600a91890d9e193435684688267416415c8f52814b029434441318afe)) (q (ReplayFast.packedGroup 6 0x18c05486750006357c15f829f1bcd02b615482a71af9022e04780171bbd018e0478099002e12140318e7d1c82060c0ba81911aea374474086a902a9018e0478fd3000a02a42c8805d144e02641ca836300c603fc7da8dd11c7a36d471c8d3b1df20fd45338a2f00da0f44086827280c7164402e8a270132000c0318175045238f46da8e451c9635ac77c84b703ca2852031c5dd0bde023c7e980050152164402e8a2701320e541b184850bda17ac6e88063032204ec6b78d711ab609341fa802f0372131c09a40639c7a36d471c8d6b1df20fd40f28a1080bb026404780a9072a005c1b1805d16de38f46da8e451c8238e401e808b1fa608a40c98dd11ad601861fa81e50269017604c80a90cea023c00b805d039e3904725822f057e03fc6b5405d8132023c05483950cea005c1b18003090a00147e9806300ba37440ba80ff1c7a36d47228e391c9635ac0f28035096e044455a8b0110c20fa43e2818080bb12140478017015219d404c8fd300c60e541b1820b0a8e081c0568fb51e2e38f46da8d231c8a38e47258d9702ca00f422783f50cb602fca98880b104e217c3c5889b06aa117422d806100ba0ebc38685590aae12bc3df81e3026902b600b80ac826b001409a413b800a0d8c05e813b1b7e3a347368e5d03ca00d435483f505162bdc557880b07d208aa09dc017000a0d8c01c80ef0412370c7398e6307ea04d657b8aaf07d20f440c0810d80121f02077c65b096e059c08840639c82060c49180631ba1026604780a9002e12141058553061e03bc09d8dd1021a3c5c80481e70132126c09a8dbd1cfa36847408e7f007a196c5ef84b12666202a09ac08f002e374418781e7000a0e54001818907ea39747318d9b1cbe395c25881350882279a0c4c08f002e374418781e71fa600140018189088239b4737946f1ce612c44f0418997420cbc4ee410d811e02a41ca8017027637440778001061e000c2a6858f0b2235bc6b881631ab60bbc07683f50882047c7e98ca515ee2e840bd829d14ce0f1c04e810c827703bc0478001015219d407f813b2a4e35f209dc55101361bdc6c040ef811e000418780030bde17b42f585910bba289c07780ff1ae2058c6ad824d04ce11040dc94091afa0ad40028fd3146103be0478591144e160c2c6849f00020c3c00b8003041603bc6ba855d027608bc08f8fb3041a0b440da8a448277005c6a38e6904ce15742c88a27000a3f4c2228a3081df17b42f7808f01520e546e88591144e00042f585dd05363f4c0778d6f1ae2356c12683f504ce06e451740ef811e005c6e8829b03263f4c14d8005061e035638082a0815303bc05480d501fe3744729808f002e3a2414d8fd3000a37242c8813b1aae289c73d826703721104518413b81de02a474980d501fe3744729808f002e3a2414d81931d42196c6e4803d090a082c78b8dad17be202c42f845b0962126c74d40ef980e0352054c0d501fe023c00b8003090a03bc09d8db51c8a117c01e884f0f4e088411795b9180a04a40c482530152052c69d87b31b2d08860028db506c6153466c87810e4d05ae972816b065e2eb2077c08f002e03bc6ef41898416154c2c68583093e022c04c40ef81aa03fc6e8829b051203ba0b5c9b9065a27ba07fc00301fd03be0478fd302d5026604c80ee82d700142a6829904fd035606a854d06e20a6458f40d58cd6023c001848501aa0624001808f0cd6088409d801717460a7c064817502d50356110813b002e2e8c6c2829f0192035410b429f8da206441538dd084430c3c11080011b090a760008d7104b621346b24163802e058a110c13b00020622104cd7d1d0207946e141db893601ea06ace931b0a044432d84b70002059c09d81751ba1032606480d51746085c0ed82bf1b0903562a68b1e8193153406481db06e203520edcba3042e0afc0c4cd5b0ab635da06ac54d0531023e49c808e819337246c281e51d11023e0a1808f000a0322047c66b1fba062404780030aa215340ed80ed0d32374439d940901aa18c2064c66b2a0e3f742c88a2702860a740648ae7025f04bc6e4837b1cf504be1be83891b75032604781891fba050c1108583090a15342c7806d019208243b091c4819301b47ee8591144e0a742a682291ba20324137869917ea04bc8e28e7a853b15345d1855d1521032603685510a9a154c1af80c9053a0a5c62c822d02f60fd46dc429d80da153420883dd14ce0f8c6dd427f94161b8a110c54d1b6a39046b5813b1ca60e240f28ae4841337246ab8e931b0a3a8474481e5177506be6ad8d8506ee35ba0c4c54d0aa652bc04781c5031a05d40c8816b9ba202b624280639abe379c6f18ddf1b5e02f40f28062811f3c7c60393850096000c105858d0b0624e424f95170cd609bc34c81c10312023c0a580e900e5023e9e9854d0aa21cec05687010a9a3a846d2808f1a9d02b62a68db51c8204ec729838918cd000e001816b015a19ac0e040ad82d6000c14f85350bd6177426f81af038a1a6410480ad1afd05ae001829f0a6a14dc2f585dd04fe05ac26f8017041617b42a6858f0b22022c7d9820904f20d1460d800706e21dd46e882a70442356ca1780ab230a05ec6d4420981da08220b5c01700060a7c29b84cf02d609e414e42639d02098c720429d86fe08ba13fc01700060a7c13f829d099e301c117429d84fe) (q (ReplayFast.packedGroup 6 0x2001d4832aee27ba000c54d00064bac33b820b0aa216440008047092a00bc00280090e7a1cd41cf8fd30d1a461409880d5003500be00186770aa20694031827900b6026c131802f011e392a017c2b500fd00262a692eb0bd617740b4818309b9000600080090a9a000c975820b0aa2154c2c1804705220d7c945802f02d211d47d9816300c600147e9805d0262006c6e886830d1a05240884063800605a405081a4805f000c11e8499000608f460385dd0b06154c004855100020d7c2a6804705224a2c24a92eb0bd608bc0028fd303fa05ac00dce3d1df2132a000c0090a9a000c2c894dd0726011c513802f000a3f4c0008063012100062a6800325d63f4c0028591008e289c10585510002022c23a81311ae21a3400d408b800615349758fd3092a022a048ce3d1df228dc53183d114fd022e2ee85eb03fa00140b5405d830e08a411e402f801253741c98591000615340238a27092a154433b848504160694129869904de03ac34882790d4a022c017805b0476017202dc54d1ba208bc23a80ec805f15346da8e531c2634ec77c820500b600bc0488a9514c623ec548879f0e361c6431a82391491022e71e8e690a9a0ad404c84751ce500ee64283db14fd0026004830f011600ec06882291ba2153400192eb04161544098819b08ea011c7d980eb0d0603fc3ff40d18a9a000c975808b0076082c2a881310b1e164434183c68077034404580051cd2395c07d818700763744036813a81f708f400140d1800608f404580050012061c6e880d10882429c65440d18a9a000c97584c9001203ec740408b80120c3c001854d25d60344045807f056a35d426480fb8e0639fa068c003034a002418780a18a9a028204cce69056635c203fc003061e153497586770aa208bc0458d7d0992017604d807e8013000c02e8009038e0264001805d001206942a68e4b014311d407681b71ba1002600280631ca638f47208e391c960df41148dd107ea314c65482231fa621245d283d10011018e0b4806280bb000c360805d1c7a018c0018099038d0176001805d038e0264047c0030d82153497586770aa208bc0458d6b0992392404d86f51c9d0176360805d000a000c0478e411c7208f40c3813b1ba1023e031800280bb1b04001805d00c7060c11e405d8886390201dc1871ba20fd457e4003890a000c0478363002e01741c98063000a3f4c050803b01f603447228e411c72039c25b8d6b030e37441fa8ca9174a088c1e880091091039e667806d162903462428003011e0d8c00b805d0726018c7e980a1007603ec00280e7030e3744068810d975a01b455d40d1800a099c0868ccf026e034472e8d3f0962126c72f41379cfa351c258849b1cfd04362208dde81cf1214086806d088239f46ba84b72a5a039a086c6c1199e2eb4133810d1aee076c6a5410d896212dc6bd849b1a4903ee0028e691c7a39b472b80d11ba2061c6b884b7199e2ed4036832b01cd034600283f519522e94111831710b6212201dc06300763744114808f00ba163c2c8839301f60f1c7e98db71d3a05340508063007637441148e4b011e017473980171d0211041c980fb0b1e16441e38fd3000a1a344d882271b4a353c17f826716fd00ee047805d072603ec1d580a100c60e7c00b83630416034401d8e691cf639cc72b870b07ea0d447d988291cee203456940d19c8238e41fa80091092088a01dc08f00ba0e4c00b80fb00c63f4c02784850416043474081930502163c2c883c70bde17ac2a98fb30d06450c068814500750436027820b088204dc73181930502163c2c883c70bde17ac2a98fb30d0639948a186ab01a2051408641378882001409d40fb8142023c031800500ba0e4c00b81371ba203ec0c98e811c9639cc731844102770fd465441378142023c0318fd3000a01741c9801704523a047258e731cc611046138fed1c4903ee1058003011e01741cf839300c63f4c0508c2701f5043669f8d9b04ce0cca01dce7d1aea351c7428da1007202f4133803b16523e1a07dc281104600147d980ff093603ec6b88e3d1cda39ec72b8e191cee02f4227865f0e161aac2858811007503ee00b810d027603ec09b8d64827738e4ad483f5058a2baa09bc44101f6385c7108e2307ea12cc65140fb84b603ea086ce411d0a1bf473f40ff802e044407f8e411aea38746a3810d1d0904466b88e3d1c32350c73b810d817a09746a640ff800a043407f8d6e821b0fd4086806d088256a4575410d974231d4ad483ad04ce34da07fce391a7e385c732813708821fea050c08f00c61e1c7e9805d0726013c00b8003090a082c2c78591030605d40c88dd101fe0f1c0508e811ce6398c6be8e2507ea0eb463c8b9500f6097c24d8d4e81ff15342a985830d061afc1388c2726160652050c0050b1e16441e380a11cfa39a472d8d751c3a196c05e84b7075a2da4054c06d18fd02862c78591078e028405f80ef1ade02a46b240bf9cba3884054c3f5208102866b880ef1cd9026633580a08117022c10d8e4081170acc15f8e4a80c70174027854d0aa6164433581712b1a065202ec08f002e000c2c78591015219d41ca809900ba289c031808b017e03fc60381f31ba208bc71e8e3904de1a6408f8ef907ea0f1c53787df14cd02fe04580630132023c00b8003017e35ac07682bf1ba2502472540bf8116) (ReplayFast.packedGroup 6 0xa449c910100421784979867d0bba006c00980190c36008c17790fd005e00ac036830d13dd00d603684a5182a333c4d289ee8057008488085e125e6181c00c8023002600a400d8219063e00aa017c4f7019601a2015cae705de2494377880910ad008e014826f0d3244043038609002600a402580f910120864492801906fe034c2fc801b0056550c001885700462b9c14b8c5513a6315c54f8c58805710d426d802b063e00bc036838d048e045c4d3402ba772215c1164029804244042f092f30032005a010d1010bc20734979401b800a006c332813880370014004812d0862004c10c80190c3601f4177822f00a219d410895b90186031c34786090469004e0109137044a17043128aad0042086400c861b00364e7caa1847d220218ac2ee85e125e6105c033873d002e0e7c676803100262d041778fd30296080c02980451491005e00b8274803717043128aad0042086400487490032006c80885330c46177c2f085e3022a4bcc37386e5014e065c21a8275124a00ac177804b03d603a4014810502e500ae13a84ab093250dc0ae84fb0b3602ca00dc01b0a9610d200dc5c10c4a086438b80090c3600ac03680350bc217b43b481d1259e029c0be819d003600e4992896b053100e607a8b64806b00ac0368b5f00da170431282190e2e00d4681886514e900d60e9806d0e9200d48ce87e912d621fc607944919a100d65228a1714ed00ae50d85c10c4a00ac31185e1154e1d240cf8b1509522b6c04092ca805714ec2e0862504321c5c5e0816d154a2d94551809316d900862e08625155a4ac400c81570a7614cc88085e125e6105c033867d013607fc178401b952229d4539809314ed005e35c86ad0765004e00c92f32292478c6d8863904e9002600c80091d8a4e7c0094009841e082c2e08019001203641d98127155900262e08019001203da009c20f0416004c0108aad01b9002603c864d041e082c01086470c7e1d2400292630272457c09982f1067607ba000cc070b061774313854d000244a400480170bd6177426f8d03003617942c6858f0b22160c2a2853d0056011c27f401b80f635dc6be84b11af5005e0c8800103f607fa004c01b0012005c0e281908037301c2ee80090322160c31380071c6e0a52004c54d0aa6002400d80090a9a000489485eb0bba00f401c8395174600d426f80c9000a01046bb8dbf1cda079488e404184d2521c22c85ca806b00f42a680012252002401c8395174600d4105804b03060aa46e884e1018a01040e7805c8083031427081830096082c31c81a902a601ca01cc03d006a153400091290082060c01c81c1174618e415488ab1ba101062a68001225200f40208925001101060648ba3000a04bc013403d8012005c8254035801215340009129006a249410b403983d6060a01ac54d0aa6006e02783930331002601a8e731cc60024118818d04aa0dac0d58ea0801300d47318e730a9a00048948e8d0bd6177460384df0b1e1644740801b1ba213841e38e25075a00241048a6b15d900262708e251ce605d42a6800122523a3422781ab0012197c38583ad036206ec74e8da50cf60c1c02f82430d4a0a3a00dce811cc639cc2a6800122523a342f585dd09be006c1fa80050886049201ac5eb0bba15340009129180e137c01a826b09c2374401c801b007a02f402086a91cfa397473683f506ca0a2c89982228083001425b80e6807b15340009129007900e6118818d03ba24a415581ae806b15342a98035009e00e400b8198807317ac2ee854d000244a460384df008205d46e88039007b35dc6ba8d6f07ea514a01cc1751ba2163c2c883c70bd617742a680012252137c01c8e7d017e39b201cc039096e00f2023c2791b6101062c78591078e17ac2ee854d000244a460384df00c601fc04583ad00820afc73e84b7191d01062a68001225235dc6478459191100f600285cb01ca1ec4460821e806b17ac2ee854d000244a460384df0112072c13b80470cea01040fa892306c6374401e8d771cfa36fc72e8e6d006a018201ec0050b1e16441e3803d096e016c7348e5b1c3a023c1d680a880b7163c2c883c7012236ec72b81e500b50246047806d03ca31fc6d983ad1b71023e55a8b0107a22bba01ec0050a9a35c46ba8d5b1ade00f41fa812500da04d2044c5eb0bba15340009129180e137c2f785ed2a6e023c0ba818d1ba202246bb8d711aea356c6b7824d07ea06e444c4089980e17ac2ee854d000244a426f808f031a011c38b81751ba2163c2c883c7012202246df8d4b037239b2044c1751ba2001425b80ef04f2153404c8ab516022bbc04483d11a85026603687f902f631fc8de8ba68123177400295370bd61534000912909be024414b8fd3013212dc50a806d14e9026673e8e5d1a96388473683f504be28ba048c67506c6541a047c08f002e0712047d5370b1e16441e385ef0bda17ac2ee806300fe022c1d6808f0aba0afc6ad81b90499023e2a680012252283c52e880301be35da045cd71057e39a203fce5b057e35ba031ce1d057e359202ec1d900e5011e2ee854d000244a42f584df019200140ba80471ba1016e1fa8af8808f1534000912900b601b46678cd919521134023405b8a9a00048948b1f290e2bf4023cba307ea3972017c9fd01e218b200dc0ad1d020aac6ba40099b0a0afc75040018286)))) (q (q (ReplayFast.packedGroup 6 0x1cc401a85010a6e00bc00d87730d6e2b2497f9129002100d6000802501e62334017403380020074011400f80020094079800f005d0096000882f004a00b428e8cdc804f00cc0024025805a0094013402d80020912014c0010899001e0008007195222dc5af4027800a006e00084c7003603f2012c001048200940008027005a20bc6bf8241159208fc07e851d00524fdc6544027800235fc01182f3003900963b9802e800f00043c18a7e800b2c2c000c007000a00040244005800e00dc01a8025006a00dc00280392b72009a01cc6090c2e00140b085830c4d00de003811f000a07ec76292d7289900d6002803502de054201ac27902a100c60a19062804b050c14340078286001c018802515f900c60a18035000e0014209840f15ce2c8c55d803715ea00e42188aa715b6325c96e828306221f9c3f4910d106e48e4452950506120c2c018810302161b648d18b1b25e62c7c2f88815269100e60a18007000a104c05540358286001c0028413081e2c8c01b8af515ce01dc055843123462a9c58f869903ae068c0a38b0e804b00140128214806304f4002401d922e038400e402f848235cc6bf80fd0e924bcc661802900e200ac398872b0e5e539c05d85a30952043c3c7402b81fa330c01482411afe1d24015823324d6131a015c0fd1afe0904290959704d100a6661800b09a9009e0a180a48047050c0034017802e092a010c7651951007e66e852719ba2c2c00584a503a6068c1198d9314fe0bcc66c401b801608cc25240198012130c00c86d70036336200cc0090986006400d852b0a5e084c66c401998ba12a400c8cd90012130c5859245110a05fc280801f094a008495789ee804314e429d8ccf11a6332200fcca907161c8200cc0090986098400f875718ba2c2c53f81790b6a0f9c00c8433094a2dec0108ac30a5612a2010c3e70b6a05e45bd80851586041c057401998ba29fc00c8c8521ae0234654401f98ba007601f8b0a8037169c62e871d16164fd465440178482004e036801313de4e7c03682cf0b82004c4f78625199e44dc66c80191992169422c8017202214cc23e82f50c4613540bd872d0bbe074c0cf8885111e231c886879d01a6037c95b8285020601d427d815d09fa11fc0ff81de802f01b489b8cd9059e170400989ef0c4a333c03584a922e211e443e886b04a1004e036913719b20b3c2e0801305ea05ec00b8cc9003e333c71f84a908a6305200bc06b00da44dc66c801305ea05ec1678ec5199e147c55b84a9002e1c5c0108701071e305200bc4a90946180c036801700360a140d0936b1909006e06d851f0f9a1f4443987bb097e1c049f9401780da020c00d401380d60b3c036913719b2004c09485c101ee005c00e921b2382449436392e70c12010c5e48113023602c200ec06d0039005e03682cf1d8a333c2fa85c1224a126c973401380da31740118cc91d8a333c06d851f02fe180c09482cf0b82338400b81a70d8e2adc4de810309522eb4334801311061ef409f807525cd005e90d85df00da33847628ccf01b6147c09482cf09aa074c00b81e909521f7434c90e90f762eb408180130281008e0bf806d00464a1466740238a4a036c3028b4f1d461164152402181b616a4043401f81b62a7c380827a803b129400e85e7199d00760e982cf0b8201b47628e3f199212a42358c1480371a645d6401781b61b743b887011f59004e196832f13dd003e2f885e1179e1ada000c00900021d44007811f1d8a5132007c013001e00042cc858f0b1210c400280090032186c03e8017019e06ec0b08101036213fc30480b5037a09b200bc00500320bc46fa95b8802700042c48df5001e00642258279000a56e400c81b32b810006000800f844a4e7c004809e8003003c31c801b002e095c00b8019001e18e400d80052b82001400092852b7100060078225226e10bc31d80050002002430d95b9009a007c304836121b2004c0e8401b851e001200bc665001f0064007844a8027500c0af400f800a006c0078013002e301c00e40178ee6003c00980050002182400b801b0032186c9ce800504b20a3200ecec50eea1adc89b91288027005c002801b0032004c178401ba32608043b487748027003c30480170862001400c939d0c5214ac267812304ca02e2007c00f023e006400b8286801f004c0074017800a06c40fc4013800a07cc19d95b8801f003c2db80050012004c3ba842f0ece1cd40e882790039003e00286270c5617843ba800f0027006400281b1023e5702007c1572b71002600c8013001e0024002816f025a09e41a9813905e24b5cadc4009a56217040048013001e0d0c00b92f300360d4c05d81f71c7e1a648a082190dca1b9c053805500ca09e413e84f5004e0064010819710121b1c95190d30046038c01a899b132e26741e48e1a804720041b283791da63c6c8228f670256110c124402181ae3e6a00dc013001e0d0c2e0862b0d322f2200bc7670ed20162007c0130432002400c861b0036008488085dd0bc2182430392f3001e1cac39780bb002e24941cf802319da00c4177804b2b721e5c07c8fd300564704219952300520bbc3cb831f03e2325c7b6402b886a136ca918029063e03047ae4029852606fc26380831d61008e1ef89ee801f44042f092f30042086400c80290046070c9b481ed001e1bba011c5c10e92) (ReplayFast.packedGroup 4 0x9e0368027034e011401c81c9216a028c025941b008601b401381a72b1a002c2df803701b6357c1278f01046e007a025c1ad02b10006004800080630f7c0254017846e00c2000c001002d00860008020809b00040b5404b800227ba024c00101ed011e000806a808b00042e5404380020b12020c001053100fe000806e807b0004254403b8002129201cc00112310076000801c806f00049ff403580020d0a019c001190900be0008cdc805b000466c402b8002333a00fc0011829006600084c28007000400f8b0b0002007c60a8013000e00ac00189ef0012337c00c80f7086644dc6428631005a12a40908ccf153e29fc2e1912502261a82016c0010dc2042404a81e1199e4a1453f402b8002002423e939d226e12a46678c150c621b8404a401f8f02007a013c001004d00960008a7e80470004654401f80da006c592806d00122c8a00dc61f000d004e182800119910046000803a801f0004009400b80020432003c0011afe000400382030045001e000802b004a001c0ad800f000200b400280fd001610d2007c001005a00141208d73005e03f43b9809715921a3400d852102ed001e0008241005a001400780cd002208fc219802f01fa1dcc29385ff1592001a008c001019a00b400f8032801f0004016800504820094079800f0066)) (q (ReplayFast.packedGroup 3 0x269408e802b1d8200f2005cec500550016000806d0e46000c094800100da0eac0059285000a0034013400b800201b401281a10756002400c80110006008c0ea8ec50056195c3188607289e00f43b6801e800b0eac00185bf000201b40d3958d0016013410e8035002e007a000c007000a1e040008018801b1b1c00e81a72b1a002c0028ec5008a063c02086030a92062c0c2802303aa01240818015023200c47f3801f007a036c18c8509001a01d4019813f00321ed4004891d0042011a019c0310a12128c308801f0632040c2df861700ea027409f80570f6a20cc43c891d07ee517c1fd814f1e5e11dc6e883bf0065) (q (ReplayFast.packedGroup 2 0xc01d8009003216c40028031005a00a40088025202200f401f86f301290046036802d0e5a221488680b70045003600580030076000403680050062507c012819f0026008c090803d11ce007a005c005273e00c2002c00d000a00ec000806d003e2694005400d800a00ec000806d003e004c49380250046) (ReplayFast.packedGroup 0 0x100da006c017800f000e44dc000806d0016004c006802b0a32)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32068 : (runProg 6 (evenMask 217) (s32068,get4 s32068 0) p32068).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6511 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h16 h56 h62 h64 h78 h80 h87 h92 h93 h95 h116 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u31 := (R u95 Z1572 95)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u116 Z2628 116)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32068 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3503,(R (R Z7344 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R Z772 u80 80),Z4897,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1489 u31 31),(R Z5527 u87 87),(R Z1489 u31 31),(R Z1489 u31 31)⟩,⟨(R u45 Z2334 45),Z6314,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z156,Z3686,Z7599,Z156⟩,⟨Z1042,Z5020,Z1042,Z1042⟩,⟨(R u107 Z1828 107),Z5667,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u116 (R u113 Z2604 113) 116),Z6586,(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩⟩,⟨⟨(R Z299 u78 78),(R Z4152 u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1160,(R Z5149 u78 78),Z1160,Z1160⟩,⟨Z2049,(R (R Z5821 u62 62) u126 126),Z2049,Z2049⟩,⟨(R u64 (R u56 Z2855 56) 64),(R (R Z6918 u16 16) u80 80),(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨Z480,Z4708,Z480,Z480⟩,⟨Z1322,(R Z5331 u87 87),Z1322,Z1322⟩,⟨(R u43 Z2225 43),Z6090,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u64 (R u56 Z3282 56) 64),Z7141,(R u64 (R u56 Z3282 56) 64),(R u64 (R u56 Z3282 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3548,(R (R Z7392 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z921,(R Z4926 u93 93),Z921,Z921⟩,⟨(R Z1545 u62 62),(R Z5563 u87 87),(R Z1545 u62 62),(R Z1545 u62 62)⟩,⟨(R Z2457 u16 16),Z6374,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z181,Z3738,Z7669,Z181⟩,⟨Z1100,(R Z5063 u78 78),Z1100,Z1100⟩,⟨Z1890,(R Z5708 u93 93),Z1890,Z1890⟩,⟨(R (R u116 Z2679 116) u120 120),Z6694,(R (R u116 Z2679 116) u120 120),(R (R u116 Z2679 116) u120 120)⟩⟩,⟨⟨(R Z349 u87 87),(R Z4374 u87 87),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u56 Z1211 56),(R Z5184 u78 78),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R u56 Z2066 56),(R (R Z5872 u62 62) u126 126),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R Z2968 u62 62),Z6940,(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨(R u43 Z522 43),(R (R (R Z4766 u62 62) u78 78) u126 126),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1354 u92 92),(R Z5363 u93 93),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2242,Z6134,Z2242,Z2242⟩,⟨Z3352,Z7206,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3591,(R Z7434 u92 92),(R u65 Z62 65)⟩,⟨Z960,(R (R Z4964 u62 62) u126 126),Z960,Z960⟩,⟨Z1636,(R (R (R Z5586 u62 62) u87 87) u126 126),Z1636,Z1636⟩,⟨(R u113 Z2511 113),Z6458,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3817,Z7778,(R u65 Z221 65)⟩,⟨Z1119,(R (R Z5091 u78 78) u93 93),Z1119,Z1119⟩,⟨Z1969,(R (R (R Z5752 u62 62) u93 93) u126 126),Z1969,Z1969⟩,⟨Z2734,(R (R Z6766 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4462 u62 62) u126 126),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R (R Z1251 u87 87) u120 120),Z5235,(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨(R Z2099 u120 120),Z5988,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨Z2999,(R Z6992 u92 92),Z2999,Z2999⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4811 u62 62) u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u95 Z1399 95),(R (R Z5415 u62 62) u126 126),(R u95 Z1399 95),(R u95 Z1399 95)⟩,⟨(R u107 Z2274 107),Z6210,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3412,(R (R Z7294 u16 16) u80 80),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3637,(R Z7502 u92 92),(R u1 Z101 1)⟩,⟨Z1000,Z4999,Z1000,Z1000⟩,⟨Z1768,(R (R Z5623 u62 62) u126 126),Z1768,Z1768⟩,⟨(R u49 Z2531 49),Z6511,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z268,Z3882,Z268,Z268⟩,⟨Z1138,(R Z5119 u78 78),Z1138,Z1138⟩,⟨Z1995,(R (R Z5788 u62 62) u126 126),Z1995,Z1995⟩,⟨(R u56 Z2797 56),(R Z6839 u92 92),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R Z405 u80 80),(R (R Z4582 u62 62) u126 126),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R Z1306 u93 93),(R (R Z5283 u62 62) u126 126),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2178,(R (R Z6040 u16 16) u80 80),Z2178,Z2178⟩,⟨(R (R Z3101 u92 92) u128 128),(R (R Z7065 u16 16) u80 80),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z676,(R Z4851 u93 93),Z676,Z676⟩,⟨Z1426,Z5487,Z1426,Z1426⟩,⟨(R u109 Z2316 109),(R (R Z6260 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3458,(R (R Z7321 u16 16) u80 80),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3519,(R (R (R Z7355 u16 16) u80 80) u92 92),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4905 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1520,(R (R Z5536 u87 87) u93 93),Z1520,Z1520⟩,⟨(R u109 Z2357 109),Z6334,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z161,Z3710,Z7634,Z161⟩,⟨Z1065,Z5033,Z1065,Z1065⟩,⟨(R Z1858 u52 52),(R (R Z5678 u62 62) u126 126),(R Z1858 u52 52),(R Z1858 u52 52)⟩,⟨(R u113 Z2616 113),Z6594,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z310,(R (R (R Z4184 u62 62) u78 78) u126 126),Z310,Z310⟩,⟨(R Z1169 u31 31),(R Z5154 u78 78),(R Z1169 u31 31),(R Z1169 u31 31)⟩,⟨Z2053,(R (R Z5837 u62 62) u126 126),Z2053,Z2053⟩,⟨Z2893,(R (R (R Z6922 u16 16) u80 80) u92 92),Z2893,Z2893⟩⟩,⟨⟨Z495,(R Z4733 u78 78),Z495,Z495⟩,⟨Z1326,(R Z5337 u87 87),Z1326,Z1326⟩,⟨(R u107 Z2229 107),Z6102,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3319,(R (R Z7176 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3559,Z7405,(R u65 Z34 65)⟩,⟨Z926,Z4934,Z926,Z926⟩,⟨(R (R (R Z1570 u78 78) u93 93) u126 126),(R Z5569 u87 87),(R (R (R Z1570 u78 78) u93 93) u126 126),(R (R (R Z1570 u78 78) u93 93) u126 126)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6390,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z186,Z3760,(R Z7694 u92 92),Z186⟩,⟨Z1104,(R (R Z5074 u78 78) u87 87),Z1104,Z1104⟩,⟨(R u109 Z1925 109),(R (R (R Z5715 u62 62) u93 93) u126 126),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2688 49),Z6716,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z353,(R Z4386 u87 87),Z353,Z353⟩,⟨(R u56 Z1217 56),(R Z5194 u87 87),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2076,Z5958,Z2076,Z2076⟩,⟨Z2975,Z6950,Z2975,Z2975⟩⟩,⟨⟨(R u107 Z547 107),Z4775,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1359 u92 92),Z5377,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u43 Z2246 43),Z6158,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3372,Z7231,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3598,(R Z7444 u92 92),(R u65 Z66 65)⟩,⟨(R Z983 u87 87),(R (R (R Z4977 u62 62) u87 87) u126 126),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u95 Z1653 95),Z5595,(R u95 Z1653 95),(R u95 Z1653 95)⟩,⟨(R u113 Z2515 113),Z6470,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3845,Z7791,(R u65 Z231 65)⟩,⟨Z1125,(R Z5096 u78 78),Z1125,Z1125⟩,⟨Z1982,(R (R Z5759 u62 62) u126 126),Z1982,Z1982⟩,⟨Z2770,(R (R Z6770 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z382,Z4512,Z382,Z382⟩,⟨Z1255,(R (R Z5245 u62 62) u126 126),Z1255,Z1255⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5996,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u107 Z3031 107),Z7005,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4817 u87 87),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1414,(R (R (R Z5429 u62 62) u87 87) u126 126),Z1414,Z1414⟩,⟨(R u107 Z2278 107),Z6226,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3420,(R (R Z7298 u16 16) u80 80),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3653,Z7513,(R u65 Z125 65)⟩,⟨(R Z1011 u52 52),(R Z5003 u93 93),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1774,Z5644,Z1774,Z1774⟩,⟨(R u116 (R u113 Z2551 113) 116),(R Z6534 u92 92),(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩⟩,⟨⟨Z276,(R (R Z3966 u62 62) u126 126),Z276,Z276⟩,⟨Z1142,(R Z5126 u78 78),Z1142,Z1142⟩,⟨Z2018,(R (R Z5794 u62 62) u126 126),Z2018,Z2018⟩,⟨(R (R Z2835 u87 87) u120 120),Z6852,(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4616 u62 62) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1310,Z5295,Z1310,Z1310⟩,⟨Z2203,Z6052,Z2203,Z2203⟩,⟨(R u109 Z3145 109),Z7073,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z693 u16 16),Z4861,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1430,(R (R Z5501 u62 62) u126 126),Z1430,Z1430⟩,⟨(R u109 Z2320 109),(R (R Z6280 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3464,(R (R Z7326 u16 16) u80 80),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3525,(R (R Z7363 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4910 u78 78) u93 93),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1525,(R Z5546 u87 87),Z1525,Z1525⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6352,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z165,Z3716,(R Z7643 u92 92),Z165⟩,⟨(R Z1091 u87 87),(R (R Z5045 u62 62) u126 126),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u116 Z1869 116),Z5686,(R u116 Z1869 116),(R u116 Z1869 116)⟩,⟨(R u116 Z2664 116),Z6642,(R u116 Z2664 116),(R u116 Z2664 116)⟩⟩,⟨⟨Z330,(R (R Z4248 u62 62) u126 126),Z330,Z330⟩,⟨Z1202,(R Z5164 u78 78),Z1202,Z1202⟩,⟨(R u56 Z2057 56),(R (R Z5850 u62 62) u126 126),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u113 Z2928 113),(R (R Z6929 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z505,(R (R Z4749 u62 62) u126 126),Z505,Z505⟩,⟨Z1340,Z5342,Z1340,Z1340⟩,⟨(R u107 Z2234 107),Z6112,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3324,(R (R Z7182 u16 16) u80 80),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3569,Z7414,(R u1 Z38 1)⟩,⟨Z932,Z4942,Z932,Z932⟩,⟨(R u95 Z1608 95),(R Z5574 u87 87),(R u95 Z1608 95),(R u95 Z1608 95)⟩,⟨(R u49 Z2496 49),(R Z6412 u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z190,Z3765,Z7703,Z190⟩,⟨Z1108,(R Z5078 u78 78),Z1108,Z1108⟩,⟨Z1955,(R (R (R Z5730 u62 62) u93 93) u126 126),Z1955,Z1955⟩,⟨(R u113 Z2713 113),(R (R Z6732 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z359,(R Z4398 u87 87),Z359,Z359⟩,⟨(R u56 Z1221 56),(R (R Z5220 u62 62) u126 126),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2082,(R (R Z5968 u16 16) u80 80),Z2082,Z2082⟩,⟨Z2988,(R Z6961 u92 92),Z2988,Z2988⟩⟩,⟨⟨(R u107 Z557 107),(R Z4785 u87 87),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1368,(R (R Z5388 u62 62) u126 126),Z1368,Z1368⟩,⟨(R u43 Z2250 43),Z6174,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3380,Z7244,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3614,Z7455,(R u65 Z70 65)⟩,⟨(R Z988 u87 87),Z4988,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5599 u93 93),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2519 113),Z6484,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z244,Z3854,Z7837,Z244⟩,⟨Z1129,(R (R Z5105 u78 78) u87 87),Z1129,Z1129⟩,⟨Z1986,Z5768,Z1986,Z1986⟩,⟨(R Z2783 u120 120),Z6780,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z389,Z4560,Z389,Z389⟩,⟨Z1276,(R Z5265 u93 93),Z1276,Z1276⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6016,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u107 Z3042 107),Z7019,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R Z4825 u87 87),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1418,(R (R Z5452 u62 62) u126 126),Z1418,Z1418⟩,⟨(R u45 Z2306 45),(R (R Z6242 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3436,(R (R Z7305 u16 16) u80 80),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3671,(R Z7527 u92 92),(R u65 Z130 65)⟩,⟨Z1021,(R (R (R Z5010 u62 62) u93 93) u126 126),Z1021,Z1021⟩,⟨Z1780,Z5651,Z1780,Z1780⟩,⟨(R u113 Z2555 113),(R Z6548 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z286,(R (R Z4042 u62 62) u126 126),Z286,Z286⟩,⟨Z1146,(R Z5132 u78 78),Z1146,Z1146⟩,⟨Z2028,(R (R Z5805 u62 62) u126 126),Z2028,Z2028⟩,⟨(R Z2839 u87 87),Z6886,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4668 u62 62) u126 126),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1314,(R (R Z5305 u62 62) u126 126),Z1314,Z1314⟩,⟨(R u43 Z2212 43),(R Z6062 u92 92),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u95 Z3250 95),Z7086,(R u95 Z3250 95),(R u95 Z3250 95)⟩⟩,⟨⟨(R Z697 u16 16),(R (R Z4874 u62 62) u126 126),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1434,(R Z5513 u87 87),Z1434,Z1434⟩,⟨(R u109 Z2325 109),Z6294,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3489,(R (R Z7332 u16 16) u80 80),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3543,(R (R Z7368 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z906,(R Z4918 u78 78),Z906,Z906⟩,⟨Z1536,(R Z5554 u87 87),Z1536,Z1536⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6362 u92 92),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z174,Z3724,Z7654,Z174⟩,⟨Z1096,(R (R Z5056 u62 62) u126 126),Z1096,Z1096⟩,⟨(R u116 Z1880 116),(R (R Z5700 u62 62) u126 126),(R u116 Z1880 116),(R u116 Z1880 116)⟩,⟨(R u116 Z2674 116),Z6664,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z341,(R (R Z4308 u62 62) u126 126),Z341,Z341⟩,⟨Z1207,(R Z5175 u78 78),Z1207,Z1207⟩,⟨(R u56 Z2061 56),(R (R Z5860 u62 62) u126 126),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨Z2949,Z6934,Z2949,Z2949⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4757 u78 78) u93 93),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1350,Z5355,Z1350,Z1350⟩,⟨(R u107 Z2238 107),Z6124,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3328,Z7191,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3578,Z7425,(R u1 Z42 1)⟩,⟨Z954,(R Z4952 u87 87),Z954,Z954⟩,⟨(R u95 (R (R Z1622 u87 87) u93 93) 95),(R (R (R Z5579 u62 62) u87 87) u126 126),(R u95 (R (R Z1622 u87 87) u93 93) 95),(R u95 (R (R Z1622 u87 87) u93 93) 95)⟩,⟨(R u113 Z2507 113),Z6450,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z194,Z3774,(R Z7737 u92 92),Z194⟩,⟨Z1112,(R Z5085 u78 78),Z1112,Z1112⟩,⟨Z1964,(R Z5744 u93 93),Z1964,Z1964⟩,⟨(R u113 Z2720 113),Z6757,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z366,(R Z4412 u87 87),Z366,Z366⟩,⟨Z1241,(R Z5227 u87 87),Z1241,Z1241⟩,⟨Z2090,Z5980,Z2090,Z2090⟩,⟨(R Z2995 u126 126),Z6973,(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨Z579,(R (R Z4797 u62 62) u126 126),Z579,Z579⟩,⟨(R Z1383 u31 31),(R (R Z5401 u62 62) u126 126),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u107 Z2270 107),Z6190,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3394,Z7258,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3619,Z7475,(R u1 Z89 1)⟩,⟨Z992,Z4992,Z992,Z992⟩,⟨Z1742,Z5611,Z1742,Z1742⟩,⟨(R u49 Z2527 49),(R Z6496 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z261,Z3868,Z261,Z261⟩,⟨Z1133,(R (R Z5112 u78 78) u87 87),Z1133,Z1133⟩,⟨Z1991,(R (R Z5777 u62 62) u126 126),Z1991,Z1991⟩,⟨Z2787,Z6797,Z2787,Z2787⟩⟩,⟨⟨Z398,Z4572,Z398,Z398⟩,⟨(R Z1301 u93 93),Z5270,(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨Z2173,Z6032,Z2173,Z2173⟩,⟨Z3056,(R (R Z7054 u16 16) u80 80),Z3056,Z3056⟩⟩,⟨⟨(R u45 Z637 45),(R (R Z4847 u62 62) u126 126),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1422,(R (R Z5479 u62 62) u126 126),Z1422,Z1422⟩,⟨(R u45 Z2312 45),(R (R Z6250 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3452,(R (R (R Z7310 u16 16) u80 80) u92 92),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z148,Z3680,Z7569,Z148⟩,⟨(R u116 Z1028 116),Z5015,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u43 Z1789 43),(R Z5655 u93 93),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2575,(R Z6560 u92 92),Z2575,Z2575⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4114 u62 62) u126 126),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1152,(R (R Z5140 u78 78) u93 93),Z1152,Z1152⟩,⟨Z2043,Z5815,Z2043,Z2043⟩,⟨(R u64 (R u56 Z2848 56) 64),Z6905,(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨Z471,(R (R Z4701 u62 62) u126 126),Z471,Z471⟩,⟨Z1318,(R Z5327 u87 87),Z1318,Z1318⟩,⟨(R u43 Z2218 43),Z6076,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u64 Z3270 64),Z7109,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R (R Z748 u16 16) u31 31),Z4886,(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨Z1473,(R (R Z5521 u87 87) u93 93),Z1473,Z1473⟩,⟨Z2329,Z6304,Z2329,Z2329⟩,⟨Z3496,(R (R Z7339 u16 16) u80 80),Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3506,(R (R Z7349 u16 16) u80 80),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4901 u62 62) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1490 u31 31),(R (R (R Z5530 u62 62) u87 87) u126 126),(R Z1490 u31 31),(R Z1490 u31 31)⟩,⟨(R u45 Z2336 45),Z6316,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z158,Z3688,Z7601,Z158⟩,⟨Z1044,(R (R Z5027 u62 62) u126 126),Z1044,Z1044⟩,⟨Z1833,Z5669,Z1833,Z1833⟩,⟨(R u116 (R u113 Z2605 113) 116),Z6588,(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩⟩,⟨⟨Z300,(R Z4158 u78 78),Z300,Z300⟩,⟨Z1161,(R Z5150 u78 78),Z1161,Z1161⟩,⟨Z2050,(R (R Z5826 u62 62) u126 126),Z2050,Z2050⟩,⟨(R u56 Z2856 56),(R (R Z6919 u16 16) u80 80),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z483,(R (R Z4724 u62 62) u126 126),Z483,Z483⟩,⟨Z1323,(R Z5333 u87 87),Z1323,Z1323⟩,⟨(R u107 Z2226 107),Z6092,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u64 (R u56 Z3284 56) 64),Z7142,(R u64 (R u56 Z3284 56) 64),(R u64 (R u56 Z3284 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3553,(R (R Z7393 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z922,Z4927,Z922,Z922⟩,⟨Z1556,(R (R (R Z5564 u62 62) u87 87) u126 126),Z1556,Z1556⟩,⟨(R Z2482 u128 128),Z6378,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z182,Z3756,Z7683,Z182⟩,⟨Z1101,(R Z5064 u78 78),Z1101,Z1101⟩,⟨(R u45 Z1892 45),(R Z5709 u93 93),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R (R u116 Z2680 116) u120 120),Z6696,(R (R u116 Z2680 116) u120 120),(R (R u116 Z2680 116) u120 120)⟩⟩,⟨⟨(R Z350 u87 87),(R (R Z4378 u87 87) u93 93),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u56 Z1214 56),(R (R (R Z5185 u62 62) u78 78) u126 126),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2067,Z5907,Z2067,Z2067⟩,⟨Z2970,Z6942,Z2970,Z2970⟩⟩,⟨⟨(R u43 Z531 43),Z4768,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1355 u92 92),(R Z5370 u93 93),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u43 Z2243 43),Z6136,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3353,Z7227,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3593,Z7435,(R u65 Z63 65)⟩,⟨Z962,(R (R Z4968 u87 87) u93 93),Z962,Z962⟩,⟨(R u64 Z1638 64),(R Z5587 u93 93),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u113 Z2512 113),Z6460,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3823,Z7779,(R u65 Z225 65)⟩,⟨Z1122,(R Z5093 u78 78),Z1122,Z1122⟩,⟨Z1972,Z5753,Z1972,Z1972⟩,⟨(R u56 Z2747 56),(R (R Z6767 u16 16) u80 80),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4464 u62 62) u126 126),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R (R Z1252 u87 87) u120 120),Z5238,(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨(R Z2100 u120 120),(R Z5990 u92 92),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u43 Z3009 43),(R Z6997 u92 92),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4814 u87 87),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1401,(R (R Z5417 u62 62) u126 126),Z1401,Z1401⟩,⟨(R u107 Z2275 107),Z6218,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3415,(R (R Z7295 u16 16) u80 80),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3639,Z7503,(R u65 Z115 65)⟩,⟨Z1001,(R (R Z5000 u62 62) u126 126),Z1001,Z1001⟩,⟨Z1769,(R (R Z5630 u62 62) u126 126),Z1769,Z1769⟩,⟨(R u49 Z2532 49),Z6518,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z270,Z3883,Z270,Z270⟩,⟨Z1139,(R Z5120 u78 78),Z1139,Z1139⟩,⟨Z1996,Z5789,Z1996,Z1996⟩,⟨Z2807,(R Z6844 u92 92),Z2807,Z2807⟩⟩,⟨⟨Z406,(R (R Z4584 u62 62) u126 126),Z406,Z406⟩,⟨Z1307,Z5289,Z1307,Z1307⟩,⟨Z2200,Z6044,Z2200,Z2200⟩,⟨Z3105,Z7068,Z3105,Z3105⟩⟩,⟨⟨Z677,(R (R (R Z4857 u62 62) u93 93) u126 126),Z677,Z677⟩,⟨Z1427,(R (R Z5492 u62 62) u126 126),Z1427,Z1427⟩,⟨(R u109 Z2317 109),(R (R Z6266 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3460,(R (R (R Z7322 u16 16) u80 80) u92 92),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3521,(R (R (R Z7356 u16 16) u80 80) u92 92),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4906 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1521,(R (R Z5539 u87 87) u93 93),Z1521,Z1521⟩,⟨(R u109 Z2360 109),Z6336,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z162,Z3712,Z7636,Z162⟩,⟨Z1067,(R (R Z5034 u62 62) u126 126),Z1067,Z1067⟩,⟨Z1859,Z5679,Z1859,Z1859⟩,⟨(R u113 Z2617 113),Z6630,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z320,(R Z4188 u78 78),Z320,Z320⟩,⟨(R Z1170 u31 31),(R (R (R Z5155 u62 62) u78 78) u126 126),(R Z1170 u31 31),(R Z1170 u31 31)⟩,⟨Z2054,(R (R Z5841 u62 62) u126 126),Z2054,Z2054⟩,⟨(R u49 Z2902 49),(R (R Z6923 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z499,(R Z4737 u87 87),Z499,Z499⟩,⟨Z1330,(R (R (R Z5338 u62 62) u87 87) u126 126),Z1330,Z1330⟩,⟨(R u107 Z2230 107),(R (R Z6106 u16 16) u80 80),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3321,(R (R Z7177 u16 16) u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z35,Z3560,Z7407,Z35⟩,⟨Z927,(R (R Z4935 u62 62) u126 126),Z927,Z927⟩,⟨(R (R Z1571 u78 78) u126 126),(R (R (R Z5570 u62 62) u87 87) u126 126),(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,⟨(R (R Z2486 u80 80) u128 128),Z6392,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨Z187,Z3761,(R Z7695 u92 92),Z187⟩,⟨Z1105,(R Z5075 u78 78),Z1105,Z1105⟩,⟨(R u109 Z1931 109),(R Z5717 u93 93),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2694 49),Z6718,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z354,(R Z4388 u87 87),Z354,Z354⟩,⟨Z1218,Z5201,Z1218,Z1218⟩,⟨Z2077,Z5960,Z2077,Z2077⟩,⟨Z2976,Z6952,Z2976,Z2976⟩⟩,⟨⟨(R u107 Z548 107),Z4776,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1360,Z5379,Z1360,Z1360⟩,⟨(R u43 Z2247 43),Z6160,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3373,Z7234,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3602,(R Z7447 u92 92),(R u65 Z67 65)⟩,⟨(R Z984 u87 87),Z4979,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R (R (R Z1677 u80 80) u92 92) u128 128),(R (R Z5596 u62 62) u126 126),(R (R (R Z1677 u80 80) u92 92) u128 128),(R (R (R Z1677 u80 80) u92 92) u128 128)⟩,⟨(R u113 Z2516 113),Z6478,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3847,Z7792,(R u65 Z232 65)⟩,⟨Z1126,(R (R (R Z5100 u62 62) u78 78) u126 126),Z1126,Z1126⟩,⟨Z1983,Z5762,Z1983,Z1983⟩,⟨Z2779,(R (R Z6773 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨Z383,(R (R (R Z4546 u62 62) u93 93) u126 126),Z383,Z383⟩,⟨Z1260,Z5255,Z1260,Z1260⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6002,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u107 Z3033 107),Z7006,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R Z4821 u87 87),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1415,(R Z5430 u87 87),Z1415,Z1415⟩,⟨(R u45 Z2299 45),(R (R Z6234 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3432,(R (R Z7300 u16 16) u80 80),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3654,Z7516,(R u65 Z126 65)⟩,⟨Z1016,(R Z5004 u93 93),Z1016,Z1016⟩,⟨Z1775,(R (R Z5645 u62 62) u126 126),Z1775,Z1775⟩,⟨(R u116 (R u113 Z2552 113) 116),(R Z6536 u92 92),(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩⟩,⟨⟨Z277,(R Z3980 u78 78),Z277,Z277⟩,⟨Z1143,(R (R Z5127 u78 78) u93 93),Z1143,Z1143⟩,⟨Z2020,Z5796,Z2020,Z2020⟩,⟨(R (R Z2836 u87 87) u120 120),Z6853,(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R u65 Z437 65),Z4620,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1311,(R (R Z5296 u62 62) u126 126),Z1311,Z1311⟩,⟨Z2204,Z6054,Z2204,Z2204⟩,⟨(R (R Z3153 u93 93) u126 126),Z7078,(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨(R Z694 u16 16),Z4863,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1431,(R (R Z5506 u62 62) u126 126),Z1431,Z1431⟩,⟨(R u109 Z2322 109),(R (R Z6282 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3465,(R (R Z7328 u16 16) u80 80),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3527,(R (R Z7364 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z883,(R Z4911 u78 78),Z883,Z883⟩,⟨Z1527,(R Z5548 u87 87),Z1527,Z1527⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6354,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z166,Z3718,(R Z7646 u92 92),Z166⟩,⟨(R Z1093 u93 93),(R (R Z5049 u62 62) u126 126),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u116 Z1873 116),(R (R Z5691 u62 62) u126 126),(R u116 Z1873 116),(R u116 Z1873 116)⟩,⟨(R u116 Z2668 116),Z6646,(R u116 Z2668 116),(R u116 Z2668 116)⟩⟩,⟨⟨Z331,(R Z4258 u87 87),Z331,Z331⟩,⟨Z1204,(R Z5169 u78 78),Z1204,Z1204⟩,⟨Z2058,(R (R Z5852 u62 62) u126 126),Z2058,Z2058⟩,⟨(R u113 Z2934 113),(R (R Z6930 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4753 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1341,(R (R Z5350 u62 62) u126 126),Z1341,Z1341⟩,⟨(R u107 Z2235 107),Z6116,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3325,(R (R Z7184 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3572,Z7419,(R u1 Z39 1)⟩,⟨Z933,Z4946,Z933,Z933⟩,⟨(R u95 Z1617 95),(R (R (R Z5575 u62 62) u87 87) u126 126),(R u95 Z1617 95),(R u95 Z1617 95)⟩,⟨(R u49 Z2499 49),Z6416,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z191,Z3767,Z7719,Z191⟩,⟨Z1109,(R Z5079 u78 78),Z1109,Z1109⟩,⟨Z1956,(R Z5731 u93 93),Z1956,Z1956⟩,⟨(R u113 Z2714 113),Z6734,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z360,(R Z4400 u87 87),Z360,Z360⟩,⟨Z1222,(R (R Z5224 u87 87) u93 93),Z1222,Z1222⟩,⟨Z2084,Z5970,Z2084,Z2084⟩,⟨Z2992,Z6962,Z2992,Z2992⟩⟩,⟨⟨(R u107 Z558 107),Z4789,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1369,Z5391,Z1369,Z1369⟩,⟨(R u43 Z2251 43),Z6178,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3382,(R Z7248 u92 92),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3615,Z7457,(R u65 Z71 65)⟩,⟨Z989,(R (R Z4989 u62 62) u126 126),Z989,Z989⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R Z5606 u62 62) u93 93) u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2520 113),Z6486,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z247,Z3859,Z247,Z247⟩,⟨Z1130,(R (R Z5106 u78 78) u87 87),Z1130,Z1130⟩,⟨Z1987,Z5769,Z1987,Z1987⟩,⟨(R (R Z2784 u120 120) u126 126),Z6782,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z391,Z4566,Z391,Z391⟩,⟨Z1278,(R (R (R Z5266 u62 62) u93 93) u126 126),Z1278,Z1278⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6018,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u107 Z3044 107),Z7023,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u45 Z622 45),Z4828,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1419,(R (R (R Z5462 u62 62) u93 93) u126 126),Z1419,Z1419⟩,⟨(R u45 Z2309 45),(R (R Z6244 u16 16) u80 80),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3437,(R (R Z7307 u16 16) u80 80),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z139,Z3672,Z7533,Z139⟩,⟨(R u116 Z1022 116),Z5012,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1781,(R (R Z5652 u62 62) u126 126),Z1781,Z1781⟩,⟨(R u113 Z2556 113),(R Z6554 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z289,(R (R Z4044 u62 62) u126 126),Z289,Z289⟩,⟨Z1147,(R Z5135 u78 78),Z1147,Z1147⟩,⟨Z2029,Z5806,Z2029,Z2029⟩,⟨(R u64 (R u56 Z2842 56) 64),Z6892,(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨Z455,(R (R Z4686 u62 62) u126 126),Z455,Z455⟩,⟨Z1315,(R (R Z5310 u62 62) u126 126),Z1315,Z1315⟩,⟨(R u43 Z2213 43),(R Z6064 u92 92),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u95 Z3252 95),Z7098,(R u95 Z3252 95),(R u95 Z3252 95)⟩⟩,⟨⟨Z724,Z4880,Z724,Z724⟩,⟨Z1435,(R Z5514 u87 87),Z1435,Z1435⟩,⟨(R u109 Z2326 109),Z6296,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3491,(R (R (R Z7333 u16 16) u80 80) u92 92),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3545,(R (R Z7379 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z907,(R (R (R Z4919 u62 62) u78 78) u126 126),Z907,Z907⟩,⟨Z1540,(R Z5556 u87 87),Z1540,Z1540⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6364 u92 92),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z175,Z3733,Z7656,Z175⟩,⟨Z1097,(R Z5058 u78 78),Z1097,Z1097⟩,⟨(R u116 Z1882 116),(R (R Z5705 u62 62) u126 126),(R u116 Z1882 116),(R u116 Z1882 116)⟩,⟨(R (R u116 Z2675 116) u120 120),Z6666,(R (R u116 Z2675 116) u120 120),(R (R u116 Z2675 116) u120 120)⟩⟩,⟨⟨Z344,(R (R Z4362 u62 62) u126 126),Z344,Z344⟩,⟨(R u56 Z1208 56),(R (R (R Z5176 u62 62) u78 78) u126 126),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2062,(R (R Z5862 u62 62) u126 126),Z2062,Z2062⟩,⟨Z2960,Z6935,Z2960,Z2960⟩⟩,⟨⟨(R Z511 u78 78),(R Z4758 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1351,Z5357,Z1351,Z1351⟩,⟨(R u107 Z2239 107),Z6126,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3337,(R Z7192 u92 92),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3582,Z7428,(R u1 Z43 1)⟩,⟨Z957,Z4954,Z957,Z957⟩,⟨(R u95 (R Z1623 u87 87) 95),(R Z5580 u87 87),(R u95 (R Z1623 u87 87) 95),(R u95 (R Z1623 u87 87) 95)⟩,⟨(R u113 Z2508 113),Z6452,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3810,(R Z7738 u92 92),(R u1 Z195 1)⟩,⟨Z1113,(R (R (R Z5086 u62 62) u78 78) u126 126),Z1113,Z1113⟩,⟨Z1965,(R (R (R Z5745 u62 62) u93 93) u126 126),Z1965,Z1965⟩,⟨(R u113 Z2725 113),Z6758,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z369,(R (R (R Z4414 u62 62) u87 87) u126 126),Z369,Z369⟩,⟨Z1244,(R Z5232 u87 87),Z1244,Z1244⟩,⟨Z2093,Z5982,Z2093,Z2093⟩,⟨Z2996,Z6975,Z2996,Z2996⟩⟩,⟨⟨(R Z586 u16 16),Z4798,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1385 u31 31),Z5405,(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R u107 Z2271 107),(R Z6194 u92 92),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3395,Z7261,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3620,Z7489,(R u1 Z91 1)⟩,⟨Z994,Z4993,Z994,Z994⟩,⟨Z1754,Z5614,Z1754,Z1754⟩,⟨(R u49 Z2528 49),Z6498,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z262,Z3875,Z262,Z262⟩,⟨Z1134,(R (R (R (R Z5113 u62 62) u78 78) u87 87) u126 126),Z1134,Z1134⟩,⟨Z1992,Z5780,Z1992,Z1992⟩,⟨(R u56 Z2790 56),Z6802,(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R Z400 u80 80),Z4578,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R Z1302 u93 93),Z5272,(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨Z2175,Z6034,Z2175,Z2175⟩,⟨(R u64 Z3065 64),(R (R Z7055 u16 16) u80 80),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u109 Z657 109),Z4848,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1423,Z5482,Z1423,Z1423⟩,⟨(R u109 Z2313 109),(R (R (R Z6254 u16 16) u80 80) u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3454,(R (R Z7311 u16 16) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z149,Z3682,Z7574,Z149⟩,⟨(R u116 Z1031 116),Z5016,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u107 Z1815 107),(R Z5657 u93 93),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2588 49),(R Z6562 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z296,(R (R Z4115 u62 62) u126 126),Z296,Z296⟩,⟨Z1154,(R (R Z5145 u78 78) u93 93),Z1154,Z1154⟩,⟨Z2044,(R (R Z5816 u62 62) u126 126),Z2044,Z2044⟩,⟨(R u64 (R u56 Z2849 56) 64),Z6908,(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨Z472,(R (R Z4702 u62 62) u126 126),Z472,Z472⟩,⟨Z1319,(R Z5328 u87 87),Z1319,Z1319⟩,⟨(R u43 Z2222 43),Z6078,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u64 (R u56 Z3272 56) 64),Z7119,(R u64 (R u56 Z3272 56) 64),(R u64 (R u56 Z3272 56) 64)⟩⟩,⟨⟨(R (R Z749 u16 16) u31 31),(R (R Z4887 u62 62) u126 126),(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨Z1475,(R Z5523 u87 87),Z1475,Z1475⟩,⟨(R u45 Z2330 45),Z6306,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3498,(R (R Z7340 u16 16) u80 80),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3510,(R (R Z7351 u16 16) u80 80),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4903 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1492 u31 31),(R (R Z5533 u87 87) u93 93),(R Z1492 u31 31),(R Z1492 u31 31)⟩,⟨(R u45 Z2338 45),Z6322,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z159,Z3707,Z7602,Z159⟩,⟨Z1063,Z5028,Z1063,Z1063⟩,⟨Z1837,(R (R Z5670 u62 62) u126 126),Z1837,Z1837⟩,⟨(R u113 Z2613 113),Z6590,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z308,(R Z4170 u78 78),Z308,Z308⟩,⟨Z1164,(R Z5151 u78 78),Z1164,Z1164⟩,⟨Z2051,(R (R Z5830 u62 62) u126 126),Z2051,Z2051⟩,⟨(R u64 (R u56 Z2860 56) 64),(R (R Z6920 u16 16) u80 80),(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨Z488,(R (R Z4730 u62 62) u126 126),Z488,Z488⟩,⟨Z1324,(R Z5334 u87 87),Z1324,Z1324⟩,⟨(R u107 Z2227 107),Z6094,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3317,(R (R Z7173 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3555,Z7398,(R u65 Z31 65)⟩,⟨Z923,Z4929,Z923,Z923⟩,⟨(R (R (R Z1568 u78 78) u93 93) u126 126),(R Z5566 u87 87),(R (R (R Z1568 u78 78) u93 93) u126 126),(R (R (R Z1568 u78 78) u93 93) u126 126)⟩,⟨(R Z2483 u80 80),Z6386,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z184,Z3758,(R Z7688 u92 92),Z184⟩,⟨Z1102,(R Z5066 u78 78),Z1102,Z1102⟩,⟨(R u109 Z1918 109),(R Z5711 u93 93),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2681,Z6702,Z2681,Z2681⟩⟩,⟨⟨(R Z351 u87 87),(R (R Z4380 u87 87) u93 93),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1215,(R (R (R Z5190 u62 62) u78 78) u126 126),Z1215,Z1215⟩,⟨(R u56 Z2068 56),Z5954,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R Z2971 u62 62),Z6947,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R u107 Z542 107),Z4769,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1356 u92 92),(R (R (R Z5371 u62 62) u93 93) u126 126),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u43 Z2244 43),Z6154,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3357,(R Z7228 u92 92),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3595,Z7437,(R u65 Z64 65)⟩,⟨Z970,(R Z4969 u87 87),Z970,Z970⟩,⟨(R u64 Z1643 64),Z5588,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u113 Z2513 113),Z6466,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3828,Z7783,(R u65 Z226 65)⟩,⟨Z1123,(R Z5094 u78 78),Z1123,Z1123⟩,⟨Z1973,Z5754,Z1973,Z1973⟩,⟨(R u56 Z2750 56),(R (R Z6768 u16 16) u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4506 u62 62) u126 126),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1253 u120 120),Z5239,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R Z2101 u120 120),(R Z5992 u92 92),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u43 Z3018 43),Z7002,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z593,(R (R Z4815 u87 87) u93 93),Z593,Z593⟩,⟨(R u95 Z1403 95),(R Z5419 u87 87),(R u95 Z1403 95),(R u95 Z1403 95)⟩,⟨(R u107 Z2276 107),Z6220,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3417,(R (R Z7296 u16 16) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3641,Z7506,(R u65 Z117 65)⟩,⟨Z1003,Z5001,Z1003,Z1003⟩,⟨Z1770,(R (R Z5636 u62 62) u126 126),Z1770,Z1770⟩,⟨(R u116 (R u113 Z2549 113) 116),Z6522,(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩⟩,⟨⟨Z272,Z3884,Z272,Z272⟩,⟨Z1140,(R Z5121 u78 78),Z1140,Z1140⟩,⟨Z2000,Z5791,Z2000,Z2000⟩,⟨Z2827,Z6849,Z2827,Z2827⟩⟩,⟨⟨(R u1 Z414 1),Z4590,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1308,(R (R Z5290 u62 62) u126 126),Z1308,Z1308⟩,⟨Z2201,Z6046,Z2201,Z2201⟩,⟨(R u45 Z3121 45),Z7069,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z688,Z4859,Z688,Z688⟩,⟨Z1428,Z5496,Z1428,Z1428⟩,⟨(R u109 Z2318 109),(R (R Z6270 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3462,(R (R Z7323 u16 16) u80 80),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3522,(R (R (R Z7358 u16 16) u80 80) u92 92),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4907 u78 78) u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1522,(R (R (R (R Z5540 u62 62) u87 87) u93 93) u126 126),Z1522,Z1522⟩,⟨(R (R Z2381 u78 78) u126 126),Z6338,(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩⟩,⟨⟨Z163,Z3713,Z7637,Z163⟩,⟨(R (R Z1089 u87 87) u93 93),Z5035,(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨(R Z1862 u52 52),Z5684,(R Z1862 u52 52),(R Z1862 u52 52)⟩,⟨(R u116 Z2662 116),Z6638,(R u116 Z2662 116),(R u116 Z2662 116)⟩⟩,⟨⟨Z323,Z4234,Z323,Z323⟩,⟨(R Z1173 u31 31),(R Z5162 u78 78),(R Z1173 u31 31),(R Z1173 u31 31)⟩,⟨(R u56 Z2055 56),Z5842,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u49 Z2911 49),(R (R Z6925 u16 16) u80 80),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨Z500,Z4741,Z500,Z500⟩,⟨Z1338,(R Z5339 u87 87),Z1338,Z1338⟩,⟨(R u107 Z2232 107),(R (R Z6108 u16 16) u80 80),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3322,(R (R (R Z7178 u16 16) u80 80) u92 92),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3561,Z7411,(R u1 Z36 1)⟩,⟨Z930,Z4940,Z930,Z930⟩,⟨(R u95 Z1604 95),(R Z5571 u87 87),(R u95 Z1604 95),(R u95 Z1604 95)⟩,⟨(R u49 Z2491 49),Z6394,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z188,Z3763,Z7699,Z188⟩,⟨Z1106,(R Z5076 u78 78),Z1106,Z1106⟩,⟨Z1943,(R (R (R Z5723 u62 62) u93 93) u126 126),Z1943,Z1943⟩,⟨(R u113 Z2708 113),Z6722,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z356,(R Z4394 u87 87),Z356,Z356⟩,⟨(R u56 Z1219 56),Z5205,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2079,Z5962,Z2079,Z2079⟩,⟨Z2986,Z6959,Z2986,Z2986⟩⟩,⟨⟨(R u107 Z551 107),Z4781,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1362,(R (R Z5380 u62 62) u126 126),Z1362,Z1362⟩,⟨(R u43 Z2248 43),Z6162,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3375,(R Z7238 u92 92),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3603,(R Z7449 u92 92),(R u65 Z68 65)⟩,⟨(R Z985 u87 87),(R Z4980 u93 93),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1678,Z5597,Z1678,Z1678⟩,⟨(R u113 Z2517 113),Z6480,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3848,Z7794,(R u65 Z237 65)⟩,⟨Z1127,(R (R Z5102 u78 78) u87 87),Z1127,Z1127⟩,⟨Z1984,Z5765,Z1984,Z1984⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R Z6775 u16 16) u80 80),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z385,(R (R (R Z4548 u62 62) u93 93) u126 126),Z385,Z385⟩,⟨Z1266,(R (R Z5256 u62 62) u126 126),Z1266,Z1266⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6008,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u107 Z3035 107),Z7007,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z615 u92 92),(R Z4823 u87 87),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1416,(R (R Z5441 u62 62) u126 126),Z1416,Z1416⟩,⟨(R u45 Z2300 45),(R (R Z6238 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3433,(R (R Z7301 u16 16) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3656,(R Z7522 u92 92),(R u65 Z127 65)⟩,⟨Z1018,(R Z5006 u93 93),Z1018,Z1018⟩,⟨Z1778,Z5646,Z1778,Z1778⟩,⟨(R u113 Z2553 113),(R Z6542 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z283,Z4010,Z283,Z283⟩,⟨Z1144,(R Z5129 u78 78),Z1144,Z1144⟩,⟨Z2021,Z5797,Z2021,Z2021⟩,⟨(R (R Z2837 u87 87) u120 120),Z6878,(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4642 u62 62) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1312,(R (R Z5301 u62 62) u126 126),Z1312,Z1312⟩,⟨Z2205,Z6056,Z2205,Z2205⟩,⟨Z3211,Z7083,Z3211,Z3211⟩⟩,⟨⟨(R Z695 u16 16),Z4865,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1432,(R (R Z5508 u62 62) u126 126),Z1432,Z1432⟩,⟨(R u109 Z2323 109),(R (R Z6284 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3467,(R (R Z7329 u16 16) u80 80),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3533,(R (R Z7366 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z904,(R Z4913 u78 78),Z904,Z904⟩,⟨Z1531,(R (R (R Z5549 u62 62) u87 87) u126 126),Z1531,Z1531⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6356,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z167,Z3719,(R Z7650 u92 92),Z167⟩,⟨(R (R Z1094 u87 87) u93 93),(R (R Z5054 u62 62) u126 126),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R u116 Z1875 116),(R (R Z5696 u62 62) u126 126),(R u116 Z1875 116),(R u116 Z1875 116)⟩,⟨(R u116 Z2669 116),Z6658,(R u116 Z2669 116),(R u116 Z2669 116)⟩⟩,⟨⟨Z333,Z4276,Z333,Z333⟩,⟨(R u56 Z1205 56),(R (R (R Z5170 u62 62) u78 78) u126 126),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u56 Z2059 56),(R (R Z5855 u62 62) u126 126),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨Z2942,Z6932,Z2942,Z2942⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4754 u78 78) u87 87),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1342,(R Z5352 u93 93),Z1342,Z1342⟩,⟨(R u107 Z2236 107),Z6120,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3326,(R (R Z7186 u16 16) u80 80),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3574,Z7423,(R u1 Z40 1)⟩,⟨Z934,Z4949,Z934,Z934⟩,⟨(R u95 (R (R Z1619 u87 87) u93 93) 95),(R Z5576 u87 87),(R u95 (R (R Z1619 u87 87) u93 93) 95),(R u95 (R (R Z1619 u87 87) u93 93) 95)⟩,⟨(R u49 Z2505 49),Z6436,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z192,Z3769,(R Z7734 u92 92),Z192⟩,⟨Z1110,(R Z5080 u78 78),Z1110,Z1110⟩,⟨Z1959,(R (R (R Z5736 u62 62) u93 93) u126 126),Z1959,Z1959⟩,⟨(R u113 Z2718 113),Z6739,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z363,(R Z4402 u87 87),Z363,Z363⟩,⟨Z1238,(R Z5225 u87 87),Z1238,Z1238⟩,⟨Z2086,Z5972,Z2086,Z2086⟩,⟨(R Z2993 u126 126),Z6967,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z559,Z4792,Z559,Z559⟩,⟨(R Z1381 u31 31),(R (R Z5395 u62 62) u126 126),(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨(R u43 Z2252 43),Z6186,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3392,(R Z7253 u92 92),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z87,Z3616,Z7458,Z87⟩,⟨Z990,Z4990,Z990,Z990⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5608,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2521 113),Z6488,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z249,Z3861,Z249,Z249⟩,⟨Z1131,(R (R Z5108 u78 78) u87 87),Z1131,Z1131⟩,⟨Z1988,(R (R Z5772 u62 62) u126 126),Z1988,Z1988⟩,⟨(R Z2785 u126 126),Z6784,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z392,Z4568,Z392,Z392⟩,⟨Z1279,(R Z5267 u93 93),Z1279,Z1279⟩,⟨Z2155,Z6020,Z2155,Z2155⟩,⟨Z3047,Z7031,Z3047,Z3047⟩⟩,⟨⟨(R u45 Z628 45),Z4830,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1420,(R (R Z5471 u62 62) u126 126),Z1420,Z1420⟩,⟨(R u45 Z2310 45),(R (R Z6246 u16 16) u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3439,(R (R Z7308 u16 16) u80 80),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z141,Z3675,Z7535,Z141⟩,⟨(R u116 Z1025 116),Z5013,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1782,(R Z5653 u93 93),Z1782,Z1782⟩,⟨(R u113 Z2557 113),(R Z6556 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z292,Z4059,Z292,Z292⟩,⟨Z1149,(R (R (R Z5136 u62 62) u78 78) u126 126),Z1149,Z1149⟩,⟨Z2032,(R (R Z5809 u62 62) u126 126),Z2032,Z2032⟩,⟨(R u56 Z2843 56),Z6897,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z459,(R (R Z4688 u62 62) u126 126),Z459,Z459⟩,⟨Z1316,(R (R Z5312 u62 62) u126 126),Z1316,Z1316⟩,⟨(R u43 Z2214 43),Z6066,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z3258 u128 128),Z7103,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4881 u62 62) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1471,(R Z5515 u87 87),Z1471,Z1471⟩,⟨(R u109 Z2327 109),Z6300,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3493,(R (R Z7334 u16 16) u80 80),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3546,(R (R Z7385 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z908,(R Z4920 u78 78),Z908,Z908⟩,⟨(R Z1541 u62 62),(R (R (R Z5557 u62 62) u87 87) u126 126),(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6366,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z176,Z3735,Z7657,Z176⟩,⟨Z1098,(R (R Z5059 u78 78) u87 87),Z1098,Z1098⟩,⟨(R u116 Z1883 116),Z5706,(R u116 Z1883 116),(R u116 Z1883 116)⟩,⟨(R (R u116 Z2676 116) u120 120),Z6690,(R (R u116 Z2676 116) u120 120),(R (R u116 Z2676 116) u120 120)⟩⟩,⟨⟨(R Z347 u87 87),(R (R Z4364 u62 62) u126 126),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1209,(R Z5177 u78 78),Z1209,Z1209⟩,⟨(R u56 Z2063 56),(R (R Z5866 u62 62) u126 126),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨Z2962,(R Z6936 u92 92),Z2962,Z2962⟩⟩,⟨⟨Z512,(R Z4760 u78 78),Z512,Z512⟩,⟨Z1352,Z5360,Z1352,Z1352⟩,⟨(R u107 Z2240 107),(R Z6130 u92 92),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3339,Z7193,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3585,Z7430,(R u1 Z44 1)⟩,⟨Z958,Z4958,Z958,Z958⟩,⟨(R u95 (R (R Z1624 u87 87) u93 93) 95),(R (R (R Z5584 u62 62) u87 87) u126 126),(R u95 (R (R Z1624 u87 87) u93 93) 95),(R u95 (R (R Z1624 u87 87) u93 93) 95)⟩,⟨(R u113 Z2509 113),(R Z6454 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3813,(R Z7739 u92 92),(R u1 Z200 1)⟩,⟨Z1114,(R Z5087 u78 78),Z1114,Z1114⟩,⟨Z1966,(R (R (R Z5750 u62 62) u93 93) u126 126),Z1966,Z1966⟩,⟨(R u113 Z2726 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z372,(R (R (R Z4416 u62 62) u87 87) u126 126),Z372,Z372⟩,⟨(R (R Z1249 u87 87) u120 120),(R (R (R Z5233 u62 62) u87 87) u126 126),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨(R Z2096 u120 120),Z5984,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R Z2997 u126 126),Z6978,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z587 u16 16),Z4801,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u95 Z1397 95),(R (R Z5406 u62 62) u126 126),(R u95 Z1397 95),(R u95 Z1397 95)⟩,⟨(R u107 Z2272 107),Z6198,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3399,Z7262,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3632,Z7492,(R u1 Z99 1)⟩,⟨Z995,Z4994,Z995,Z995⟩,⟨Z1755,(R (R Z5615 u62 62) u126 126),Z1755,Z1755⟩,⟨(R u49 Z2529 49),Z6506,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z263,Z3880,Z263,Z263⟩,⟨Z1135,(R (R Z5114 u78 78) u87 87),Z1135,Z1135⟩,⟨Z1993,(R (R Z5781 u62 62) u126 126),Z1993,Z1993⟩,⟨(R u56 Z2795 56),Z6809,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z402,Z4580,Z402,Z402⟩,⟨Z1304,Z5274,Z1304,Z1304⟩,⟨Z2176,Z6036,Z2176,Z2176⟩,⟨(R Z3076 u52 52),(R (R Z7056 u16 16) u80 80),(R Z3076 u52 52),(R Z3076 u52 52)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4849 u93 93),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1424,Z5485,Z1424,Z1424⟩,⟨(R u109 Z2314 109),(R (R (R Z6256 u16 16) u80 80) u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3455,(R (R Z7317 u16 16) u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z150,Z3683,Z7579,Z150⟩,⟨(R u116 Z1034 116),Z5018,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u107 Z1819 107),(R (R (R Z5661 u62 62) u93 93) u126 126),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u116 (R u113 Z2602 113) 116),Z6574,(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4116 u62 62) u126 126),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1155,(R (R (R (R Z5146 u62 62) u78 78) u93 93) u126 126),Z1155,Z1155⟩,⟨Z2046,Z5818,Z2046,Z2046⟩,⟨(R u56 Z2850 56),Z6913,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z475,(R (R Z4703 u62 62) u126 126),Z475,Z475⟩,⟨Z1320,(R (R Z5329 u87 87) u93 93),Z1320,Z1320⟩,⟨(R u43 Z2223 43),Z6086,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u64 (R u56 Z3273 56) 64),(R Z7128 u92 92),(R u64 (R u56 Z3273 56) 64),(R u64 (R u56 Z3273 56) 64)⟩⟩,⟨⟨(R u95 Z764 95),(R (R Z4892 u62 62) u126 126),(R u95 Z764 95),(R u95 Z764 95)⟩,⟨(R Z1487 u31 31),(R Z5525 u87 87),(R Z1487 u31 31),(R Z1487 u31 31)⟩,⟨(R u45 Z2331 45),(R Z6310 u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3500,(R (R Z7341 u16 16) u80 80),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3517,(R (R (R Z7353 u16 16) u80 80) u92 92),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4904 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1519,(R (R Z5535 u87 87) u93 93),Z1519,Z1519⟩,⟨(R u109 Z2356 109),Z6328,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z160,Z3708,(R Z7633 u92 92),Z160⟩,⟨Z1064,Z5030,Z1064,Z1064⟩,⟨Z1850,Z5672,Z1850,Z1850⟩,⟨(R u113 Z2614 113),Z6592,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z309,(R (R (R Z4182 u62 62) u78 78) u126 126),Z309,Z309⟩,⟨Z1167,(R Z5152 u78 78),Z1167,Z1167⟩,⟨(R u56 Z2052 56),(R (R Z5835 u62 62) u126 126),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u56 (R Z2863 u52 52) 56),(R (R Z6921 u16 16) u80 80),(R u56 (R Z2863 u52 52) 56),(R u56 (R Z2863 u52 52) 56)⟩⟩,⟨⟨Z489,(R (R Z4732 u62 62) u126 126),Z489,Z489⟩,⟨Z1325,(R Z5335 u87 87),Z1325,Z1325⟩,⟨(R u107 Z2228 107),Z6096,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3318,(R (R Z7175 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3557,Z7402,(R u65 Z32 65)⟩,⟨Z924,Z4930,Z924,Z924⟩,⟨(R (R (R Z1569 u78 78) u93 93) u126 126),(R Z5567 u87 87),(R (R (R Z1569 u78 78) u93 93) u126 126),(R (R (R Z1569 u78 78) u93 93) u126 126)⟩,⟨(R (R Z2484 u80 80) u128 128),Z6388,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z185,Z3759,(R Z7691 u92 92),Z185⟩,⟨Z1103,(R (R (R Z5071 u62 62) u78 78) u126 126),Z1103,Z1103⟩,⟨(R u109 Z1924 109),(R Z5712 u93 93),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2682 49),(R (R Z6715 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z352 u87 87),(R Z4383 u87 87),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u56 Z1216 56),(R (R (R Z5192 u62 62) u78 78) u126 126),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u56 Z2069 56),Z5956,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R Z2972 u62 62),(R Z6949 u92 92),(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩,⟨⟨(R u107 Z545 107),Z4774,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1357 u92 92),Z5374,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u43 Z2245 43),Z6156,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3359,Z7229,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3596,Z7442,(R u65 Z65 65)⟩,⟨Z971,(R Z4976 u87 87),Z971,Z971⟩,⟨(R (R Z1646 u16 16) u31 31),Z5592,(R (R Z1646 u16 16) u31 31),(R (R Z1646 u16 16) u31 31)⟩,⟨(R u113 Z2514 113),Z6468,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3830,Z7784,(R u65 Z227 65)⟩,⟨Z1124,(R Z5095 u78 78),Z1124,Z1124⟩,⟨Z1979,Z5756,Z1979,Z1979⟩,⟨(R Z2759 u62 62),(R (R (R Z6769 u16 16) u80 80) u92 92),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z380,(R (R Z4508 u62 62) u126 126),Z380,Z380⟩,⟨Z1254,Z5244,Z1254,Z1254⟩,⟨Z2102,Z5994,Z2102,Z2102⟩,⟨(R u107 Z3028 107),Z7003,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z4816 u87 87),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R Z1410 u92 92),(R Z5426 u87 87),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2277 107),Z6222,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3418,(R (R (R Z7297 u16 16) u80 80) u92 92),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3652,(R Z7512 u92 92),(R u65 Z118 65)⟩,⟨Z1006,(R Z5002 u93 93),Z1006,Z1006⟩,⟨Z1772,(R (R Z5641 u62 62) u126 126),Z1772,Z1772⟩,⟨(R u116 (R u113 Z2550 113) 116),Z6526,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩⟩,⟨⟨Z273,Z3886,Z273,Z273⟩,⟨Z1141,(R (R (R Z5125 u62 62) u78 78) u126 126),Z1141,Z1141⟩,⟨Z2017,Z5793,Z2017,Z2017⟩,⟨Z2830,Z6850,Z2830,Z2830⟩⟩,⟨⟨Z429,Z4600,Z429,Z429⟩,⟨Z1309,Z5291,Z1309,Z1309⟩,⟨Z2202,Z6048,Z2202,Z2202⟩,⟨(R u109 Z3143 109),Z7071,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z692 u16 16),Z4860,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1429,(R (R Z5497 u62 62) u126 126),Z1429,Z1429⟩,⟨(R u109 Z2319 109),(R (R Z6278 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3463,(R (R Z7325 u16 16) u80 80),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3524,(R (R (R Z7360 u16 16) u80 80) u92 92),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4909 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1524,(R Z5545 u87 87),Z1524,Z1524⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6340,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z164,Z3715,Z7641,Z164⟩,⟨(R (R Z1090 u87 87) u93 93),(R (R Z5040 u62 62) u126 126),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨(R Z1863 u52 52),(R (R Z5685 u62 62) u126 126),(R Z1863 u52 52),(R Z1863 u52 52)⟩,⟨(R u116 Z2663 116),Z6640,(R u116 Z2663 116),(R u116 Z2663 116)⟩⟩,⟨⟨Z328,(R (R Z4246 u62 62) u126 126),Z328,Z328⟩,⟨Z1201,(R (R (R Z5163 u62 62) u78 78) u126 126),Z1201,Z1201⟩,⟨Z2056,(R (R Z5845 u62 62) u126 126),Z2056,Z2056⟩,⟨(R u113 Z2921 113),(R (R Z6928 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z501,Z4748,Z501,Z501⟩,⟨Z1339,(R Z5341 u93 93),Z1339,Z1339⟩,⟨(R u107 Z2233 107),Z6110,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3323,(R (R Z7179 u16 16) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3563,(R Z7413 u92 92),(R u1 Z37 1)⟩,⟨Z931,(R Z4941 u93 93),Z931,Z931⟩,⟨(R u95 Z1605 95),(R Z5572 u87 87),(R u95 Z1605 95),(R u95 Z1605 95)⟩,⟨(R u49 Z2495 49),Z6404,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z189,Z3764,Z7702,Z189⟩,⟨Z1107,(R (R Z5077 u78 78) u93 93),Z1107,Z1107⟩,⟨Z1949,(R Z5729 u93 93),Z1949,Z1949⟩,⟨(R u113 Z2712 113),Z6727,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z357,(R Z4396 u87 87),Z357,Z357⟩,⟨(R u56 Z1220 56),(R (R Z5206 u62 62) u126 126),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2080,(R (R Z5966 u16 16) u80 80),Z2080,Z2080⟩,⟨Z2987,Z6960,Z2987,Z2987⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4782 u62 62) u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1364,Z5387,Z1364,Z1364⟩,⟨(R u43 Z2249 43),(R (R Z6170 u16 16) u80 80),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3378,Z7239,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3613,(R Z7451 u92 92),(R u65 Z69 65)⟩,⟨Z986,Z4981,Z986,Z986⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5598 u93 93),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2518 113),Z6482,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3849,Z7819,(R u65 Z239 65)⟩,⟨Z1128,(R (R (R Z5104 u78 78) u87 87) u93 93),Z1128,Z1128⟩,⟨Z1985,(R (R Z5766 u62 62) u126 126),Z1985,Z1985⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z6776 u16 16) u80 80),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z386,Z4556,Z386,Z386⟩,⟨Z1275,(R Z5262 u93 93),Z1275,Z1275⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6014,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u107 Z3041 107),Z7018,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R (R Z4824 u62 62) u87 87) u126 126),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1417,(R Z5443 u93 93),Z1417,Z1417⟩,⟨(R u45 Z2301 45),(R (R Z6240 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3434,(R (R Z7303 u16 16) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3660,(R Z7525 u92 92),(R u65 Z128 65)⟩,⟨(R u116 Z1019 116),(R Z5009 u93 93),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1779,(R (R Z5650 u62 62) u126 126),Z1779,Z1779⟩,⟨(R u113 Z2554 113),(R Z6546 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z285,Z4012,Z285,Z285⟩,⟨Z1145,(R Z5130 u78 78),Z1145,Z1145⟩,⟨Z2025,(R (R Z5800 u62 62) u126 126),Z2025,Z2025⟩,⟨(R (R Z2838 u87 87) u120 120),(R (R Z6885 u16 16) u80 80),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4644 u62 62) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1313,Z5302,Z1313,Z1313⟩,⟨Z2206,Z6058,Z2206,Z2206⟩,⟨(R Z3237 u31 31),(R Z7085 u92 92),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨Z696,(R (R Z4866 u62 62) u126 126),Z696,Z696⟩,⟨Z1433,(R Z5512 u87 87),Z1433,Z1433⟩,⟨(R u109 Z2324 109),(R (R Z6286 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3488,(R (R Z7330 u16 16) u80 80),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3540,(R (R Z7367 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z905,(R Z4915 u78 78),Z905,Z905⟩,⟨Z1533,(R Z5553 u87 87),Z1533,Z1533⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6358,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z172,Z3721,Z7653,Z172⟩,⟨Z1095,Z5055,Z1095,Z1095⟩,⟨(R u116 Z1879 116),Z5697,(R u116 Z1879 116),(R u116 Z1879 116)⟩,⟨(R u116 Z2670 116),Z6662,(R u116 Z2670 116),(R u116 Z2670 116)⟩⟩,⟨⟨Z335,(R (R Z4306 u62 62) u126 126),Z335,Z335⟩,⟨Z1206,(R Z5171 u78 78),Z1206,Z1206⟩,⟨Z2060,Z5856,Z2060,Z2060⟩,⟨Z2946,Z6933,Z2946,Z2946⟩⟩,⟨⟨(R Z508 u78 78),(R Z4756 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1343,Z5353,Z1343,Z1343⟩,⟨(R u107 Z2237 107),Z6122,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3327,Z7190,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3575,(R Z7424 u92 92),(R u1 Z41 1)⟩,⟨Z941,(R (R Z4950 u62 62) u126 126),Z941,Z941⟩,⟨(R u95 (R (R Z1620 u87 87) u93 93) 95),(R Z5578 u87 87),(R u95 (R (R Z1620 u87 87) u93 93) 95),(R u95 (R (R Z1620 u87 87) u93 93) 95)⟩,⟨(R u113 Z2506 113),Z6440,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z193,Z3773,(R Z7735 u92 92),Z193⟩,⟨Z1111,(R Z5082 u78 78),Z1111,Z1111⟩,⟨Z1962,(R (R (R Z5741 u62 62) u93 93) u126 126),Z1962,Z1962⟩,⟨(R u113 Z2719 113),(R (R Z6748 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z365,(R Z4404 u87 87),Z365,Z365⟩,⟨Z1239,(R Z5226 u87 87),Z1239,Z1239⟩,⟨Z2088,Z5974,Z2088,Z2088⟩,⟨(R Z2994 u126 126),(R Z6972 u92 92),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨Z565,Z4794,Z565,Z565⟩,⟨(R Z1382 u31 31),Z5400,(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R u107 Z2269 107),Z6188,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3393,(R Z7255 u92 92),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z88,Z3618,Z7459,Z88⟩,⟨Z991,(R Z4991 u93 93),Z991,Z991⟩,⟨Z1731,Z5609,Z1731,Z1731⟩,⟨Z2522,(R Z6494 u92 92),Z2522,Z2522⟩⟩,⟨⟨Z258,Z3866,Z258,Z258⟩,⟨Z1132,(R (R Z5109 u78 78) u87 87),Z1132,Z1132⟩,⟨Z1990,Z5774,Z1990,Z1990⟩,⟨(R (R Z2786 u120 120) u126 126),Z6789,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z395,Z4570,Z395,Z395⟩,⟨Z1284,Z5268,Z1284,Z1284⟩,⟨Z2170,Z6022,Z2170,Z2170⟩,⟨Z3052,Z7032,Z3052,Z3052⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4836 u62 62) u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1421,Z5473,Z1421,Z1421⟩,⟨(R u45 Z2311 45),(R (R Z6248 u16 16) u80 80),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3451,(R (R Z7309 u16 16) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z146,Z3677,Z7536,Z146⟩,⟨Z1027,Z5014,Z1027,Z1027⟩,⟨Z1784,(R Z5654 u93 93),Z1784,Z1784⟩,⟨(R u113 Z2558 113),(R Z6558 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z294 u78 78),Z4102,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1151,(R (R Z5138 u78 78) u93 93),Z1151,Z1151⟩,⟨Z2041,(R (R Z5814 u62 62) u126 126),Z2041,Z2041⟩,⟨(R u56 Z2844 56),(R (R Z6901 u16 16) u80 80),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z466,Z4692,Z466,Z466⟩,⟨Z1317,(R (R Z5325 u62 62) u126 126),Z1317,Z1317⟩,⟨(R u43 Z2216 43),Z6074,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u64 (R u56 Z3269 56) 64),Z7107,(R u64 (R u56 Z3269 56) 64),(R u64 (R u56 Z3269 56) 64)⟩⟩,⟨⟨(R (R Z747 u16 16) u31 31),Z4882,(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨Z1472,(R (R (R Z5519 u62 62) u87 87) u126 126),Z1472,Z1472⟩,⟨(R u109 Z2328 109),Z6302,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3495,(R (R Z7336 u16 16) u80 80),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3547,(R (R Z7386 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z920,(R Z4923 u87 87),Z920,Z920⟩,⟨(R Z1544 u62 62),(R Z5558 u87 87),(R Z1544 u62 62),(R Z1544 u62 62)⟩,⟨Z2435,Z6368,Z2435,Z2435⟩⟩,⟨⟨Z178,Z3737,Z7658,Z178⟩,⟨Z1099,(R Z5061 u78 78),Z1099,Z1099⟩,⟨Z1885,(R (R Z5707 u62 62) u126 126),Z1885,Z1885⟩,⟨(R (R u116 Z2677 116) u120 120),Z6692,(R (R u116 Z2677 116) u120 120),(R (R u116 Z2677 116) u120 120)⟩⟩,⟨⟨Z348,(R Z4370 u87 87),Z348,Z348⟩,⟨(R u56 Z1210 56),(R (R (R Z5181 u62 62) u78 78) u126 126),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u56 Z2065 56),(R (R Z5868 u62 62) u126 126),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨Z2966,Z6937,Z2966,Z2966⟩⟩,⟨⟨(R u43 Z519 43),(R Z4765 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1353,(R (R Z5361 u62 62) u126 126),Z1353,Z1353⟩,⟨(R u107 Z2241 107),(R Z6132 u92 92),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3351,Z7198,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3589,Z7432,(R u1 Z45 1)⟩,⟨Z959,Z4960,Z959,Z959⟩,⟨Z1625,(R Z5585 u87 87),Z1625,Z1625⟩,⟨(R u113 Z2510 113),(R Z6456 u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3816,Z7776,(R u1 Z206 1)⟩,⟨Z1115,(R (R Z5088 u78 78) u87 87),Z1115,Z1115⟩,⟨Z1967,(R Z5751 u93 93),Z1967,Z1967⟩,⟨Z2731,(R (R Z6765 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z376,Z4432,Z376,Z376⟩,⟨(R (R Z1250 u87 87) u120 120),(R Z5234 u87 87),(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨(R Z2098 u120 120),Z5986,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R Z2998 u126 126),Z6980,(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨(R Z588 u16 16),Z4804,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u95 Z1398 95),(R (R Z5410 u62 62) u126 126),(R u95 Z1398 95),(R u95 Z1398 95)⟩,⟨(R u107 Z2273 107),Z6206,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3405,Z7275,Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3635,Z7501,(R u1 Z100 1)⟩,⟨Z997,Z4996,Z997,Z997⟩,⟨Z1756,Z5617,Z1756,Z1756⟩,⟨(R u49 Z2530 49),Z6510,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z267,Z3881,Z267,Z267⟩,⟨Z1137,(R (R Z5116 u78 78) u93 93),Z1137,Z1137⟩,⟨Z1994,(R (R Z5786 u62 62) u126 126),Z1994,Z1994⟩,⟨(R u56 Z2796 56),Z6820,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R Z404 u80 80),(R (R Z4581 u62 62) u126 126),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R Z1305 u93 93),(R (R Z5275 u62 62) u126 126),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨Z2177,(R (R Z6038 u16 16) u80 80),Z2177,Z2177⟩,⟨(R u116 Z3080 116),(R (R Z7059 u16 16) u80 80),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R Z4850 u93 93),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1425,(R (R Z5486 u62 62) u126 126),Z1425,Z1425⟩,⟨(R u109 Z2315 109),(R (R Z6258 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3456,(R (R Z7320 u16 16) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z151,Z3684,(R Z7588 u92 92),Z151⟩,⟨(R Z1036 u92 92),(R (R Z5019 u62 62) u126 126),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u107 Z1827 107),Z5664,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u116 (R u113 Z2603 113) 116),Z6578,(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4128 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1158,(R Z5148 u78 78),Z1158,Z1158⟩,⟨Z2048,Z5820,Z2048,Z2048⟩,⟨(R u64 (R u56 Z2854 56) 64),(R (R Z6917 u16 16) u80 80),(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨Z478,(R (R Z4704 u62 62) u126 126),Z478,Z478⟩,⟨Z1321,(R Z5330 u87 87),Z1321,Z1321⟩,⟨(R u43 Z2224 43),Z6088,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u64 (R u56 Z3281 56) 64),Z7139,(R u64 (R u56 Z3281 56) 64),(R u64 (R u56 Z3281 56) 64)⟩⟩,⟨⟨(R u95 Z767 95),(R (R Z4896 u62 62) u126 126),(R u95 Z767 95),(R u95 Z767 95)⟩,⟨(R Z1488 u31 31),(R Z5526 u87 87),(R Z1488 u31 31),(R Z1488 u31 31)⟩,⟨(R u45 Z2333 45),(R Z6312 u92 92),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3501,(R (R (R Z7343 u16 16) u80 80) u92 92),Z3501,Z3501⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32068 ok32068)
