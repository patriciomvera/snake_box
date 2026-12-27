import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s36844 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408145) (lf 5239505895649074839560) (lf 90117)) (node (lf 10478164980977407000588) (lf 13087719478) (lf 13153992772) (lf 10478164980977407000588)) (node (lf 55531042054213) (lf 918839882200645660) (lf 55531042054213) (lf 55531042054213)) (node (lf 1925283) (lf 9372062982216054931510) (lf 1925283) (lf 1925283))) (node (node (lf 40133852209157) (lf 3326271) (lf 10738565132) (lf 40133852209157)) (node (lf 31339370061863) (lf 94567663894544) (lf 31339370061863) (lf 31339370061863)) (node (lf 13893197963) (lf 7822239229252087496734) (lf 13893197963) (lf 13893197963)) (node (lf 1117024664621465800) (lf 9127485448) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 9961376916589078724614) (lf 3309933) (lf 1062930883168305172) (lf 9961376916589078724614)) (node (lf 16308936883) (lf 94568200765464) (lf 16308936883) (lf 16308936883)) (node (lf 1728595) (lf 1144026463994478632) (lf 1728595) (lf 1728595)) (node (lf 62129722695729) (lf 14966489108) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 83418980840616371454885892) (lf 1144021517937393688) (lf 11006312484) (lf 83418980840616371454885892)) (node (lf 35737953542169) (lf 8855301930079440338968) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810643) (lf 116561118134336) (lf 1810643) (lf 1810643)) (node (lf 66528306077753) (lf 122607358312496) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 1335435) (lf 3375389) (lf 1044923083607834632) (lf 1335435)) (node (lf 8191210140077751713934) (lf 819754091852234787) (lf 134156391448686) (lf 8191210140077751713934)) (node (lf 8412670172896167502018) (lf 1008919572671741980) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241477) (lf 8265096213702441074752) (lf 15638241477) (lf 15638241477))) (node (node (lf 110511187435657) (lf 3424585) (lf 104463000387596) (lf 110511187435657)) (node (lf 1400875) (lf 819734300642836496) (lf 1400875) (lf 1400875)) (node (lf 130305886871749) (lf 9150539910550412492830) (lf 130305886871749) (lf 130305886871749)) (node (lf 15772246187) (lf 1044957718492545036) (lf 15772246187) (lf 15772246187))) (node (node (lf 9346855575561) (lf 3449251) (lf 792727003643379754) (lf 9346855575561)) (node (lf 64325255864341) (lf 6715326495137909162008) (lf 64325255864341) (lf 64325255864341)) (node (lf 134705007206549) (lf 17047060606) (lf 134705007206549) (lf 134705007206549)) (node (lf 132507124957360) (lf 1310803) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 2080579607) (lf 116559171977244) (lf 107763280150566) (lf 2080579607)) (node (lf 137451705548954) (lf 954849988058529820) (lf 137451705548954) (lf 137451705548954)) (node (lf 794717) (lf 116562057658446) (lf 794717) (lf 794717)) (node (lf 1007723) (lf 14160625720) (lf 1007723) (lf 1007723)))) (node (node (node (lf 9463472261) (lf 3211559) (lf 8560081958509419560968) (lf 9463472261)) (node (lf 303139) (lf 918839888039215168) (lf 303139) (lf 303139)) (node (lf 44535120453701) (lf 954849988058611742) (lf 44535120453701) (lf 44535120453701)) (node (lf 6912794663) (lf 9372026969911710318676) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476787339) (lf 3391829) (lf 91268994875406) (lf 11476787339)) (node (lf 130304007577741) (lf 100065222246416) (lf 130304007577741) (lf 130304007577741)) (node (lf 61028197523471) (lf 15033172008) (lf 61028197523471) (lf 61028197523471)) (node (lf 1080994218402152620) (lf 122605076414478) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 97316511015053) (lf 3506559) (lf 134151156957240) (lf 97316511015053)) (node (lf 34638441930791) (lf 810742501127651352) (lf 34638441930791) (lf 34638441930791)) (node (lf 1728711) (lf 1080976072298594380) (lf 1728711) (lf 1728711)) (node (lf 7852564565) (lf 1062965521542905892) (lf 7852564565) (lf 7852564565))) (node (node (lf 12282159239) (lf 1080971123556745246) (lf 107763951239216) (lf 12282159239)) (node (lf 12953575583) (lf 98967589650460) (lf 12953575583) (lf 12953575583)) (node (lf 778271) (lf 8264961099116549947444) (lf 778271) (lf 778271)) (node (lf 14093884496544902398014) (lf 1062965523690389572) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 4764852231) (lf 3227955) (lf 134149546344456) (lf 4764852231)) (node (lf 1026915284114751620) (lf 1144026468625399884) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128106595131529) (lf 105563719991326) (lf 128106595131529) (lf 128106595131529)) (node (lf 66528037642281) (lf 1004399483054063624) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 95117487743109) (lf 3490145) (lf 10738630676) (lf 95117487743109)) (node (lf 11216124835161333628944) (lf 7084369458605781860368) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 53331750412361) (lf 900825483422728232) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203773485263) (lf 1004399483859370004) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 82814444134824463330082835) (lf 1080971122617221136) (lf 747687701855387684) (lf 82814444134824463330082835)) (node (lf 1107989974220161190) (lf 136349643374616) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510288921) (lf 123157382692916) (lf 6510288921) (lf 6510288921)) (node (lf 8523817079) (lf 14161330214) (lf 8523817079) (lf 8523817079))) (node (node (lf 87971199107208) (lf 1409059) (lf 107757508788280) (lf 87971199107208)) (node (lf 106115624206496) (lf 819754091852234780) (lf 106115624206496) (lf 106115624206496)) (node (lf 876645) (lf 9372062981116543303732) (lf 876645) (lf 876645)) (node (lf 3285391) (lf 1071984268823871592) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 548883) (lf 3391763) (lf 7231754255613330292744) (lf 548883)) (node (lf 10551960982613777399830) (lf 13087801408) (lf 1071984262045827152) (lf 10551960982613777399830)) (node (lf 97926681115941660810297348) (lf 1080969471201902620) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876069) (lf 8265042170506912530496) (lf 1876069) (lf 1876069))) (node (node (lf 40134926016521) (lf 3522881) (lf 90169349013516) (lf 40134926016521)) (node (lf 57728185999399) (lf 864770297587531792) (lf 57728185999399) (lf 57728185999399)) (node (lf 59928551710789) (lf 7379562407478526738462) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315742795) (lf 950340894631034892) (lf 7315742795) (lf 7315742795))) (node (node (lf 87420906365063) (lf 3457393) (lf 134150351650836) (lf 87420906365063)) (node (lf 16308920467) (lf 864774695634042904) (lf 16308920467) (lf 16308920467)) (node (lf 1745107) (lf 1080980466318344232) (lf 1745107) (lf 1745107)) (node (lf 13577312605488510992432) (lf 122606956314666) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 117110136283283) (lf 286748) (lf 11006509092) (lf 117110136283283)) (node (lf 66524279119897) (lf 8265096191712208519192) (lf 66524279119897) (lf 66524279119897)) (node (lf 2056415) (lf 139650862661696) (lf 2056415) (lf 2056415)) (node (lf 113643491687329514818043960) (lf 1098994319367241776) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 7158066364012550996100) (lf 3359007) (lf 738665109437841416) (lf 7158066364012550996100)) (node (lf 106113677910161) (lf 1116991671687872547) (lf 106113677910161) (lf 106113677910161)) (node (lf 8412670172895966150788) (lf 1117009263874179100) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676901) (lf 8855446067257749012544) (lf 15906676901) (lf 15906676901))) (node (node (lf 900803497552822404) (lf 3342667) (lf 1062926485121794060) (lf 900803497552822404)) (node (lf 1342130965958639626) (lf 927820693310341136) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 130305886822541) (lf 9150666011339979096094) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315742797) (lf 1098994316951322636) (lf 7315742797) (lf 7315742797))) (node (node (lf 44531361898505) (lf 3187075) (lf 96767761121328) (lf 44531361898505)) (node (lf 99517816152213) (lf 8855148807692109463576) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098999269653364884) (lf 1116991675178090548) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577896691) (lf 1004393987374891044) (lf 16577896691) (lf 16577896691))) (node (node (lf 3691175955) (lf 139651063988252) (lf 129753513033766) (lf 3691175955)) (node (lf 532533) (lf 1144001175226662940) (lf 532533) (lf 532533)) (node (lf 6241820701) (lf 123159530176596) (lf 6241820701) (lf 6241820701)) (node (lf 17114816747) (lf 129756532932664) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 10000375941) (lf 3195179) (lf 1071931485487300616) (lf 10000375941)) (node (lf 1351843) (lf 1080971125838446656) (lf 1351843) (lf 1351843)) (node (lf 57729796874309) (lf 1144001175226744862) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257831) (lf 630578720192692232) (lf 15638257831) (lf 15638257831))) (node (node (lf 1155085) (lf 3539285) (lf 78070694739982) (lf 1155085)) (node (lf 1062946280693907596) (lf 116557896908816) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 100949364644900102929432590) (lf 819754091852234792) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1957999) (lf 1062972117136277518) (lf 1957999) (lf 1957999))) (node (node (lf 88520417976457) (lf 107214597963811) (lf 1071964474192019524) (lf 88520417976457)) (node (lf 34638307581975) (lf 1008900884732313624) (lf 34638307581975) (lf 34638307581975)) (node (lf 2023647) (lf 1080980470345105492) (lf 2023647) (lf 2023647)) (node (lf 136905641320629) (lf 1004399485067329574) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10330428896601853558792) (lf 548904) (lf 11811815472) (lf 10330428896601853558792)) (node (lf 140200686117023) (lf 139649520484380) (lf 140200686117023) (lf 140200686117023)) (node (lf 1826975) (lf 7379562419573154644020) (lf 1826975) (lf 1826975)) (node (lf 140204310388927) (lf 14161576004) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 10134560903) (lf 3359031) (lf 639588118269378572) (lf 10134560903)) (node (lf 10847144904496058220550) (lf 1080987068958376032) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 127556839325832) (lf 116558836432926) (lf 127556839325832) (lf 127556839325832)) (node (lf 108807456308923179341512744) (lf 950363984107126792) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 774698310208405636) (lf 3195235) (lf 90169885884436) (lf 774698310208405636)) (node (lf 132504104607889) (lf 9371765723749927010320) (lf 132504104607889) (lf 132504104607889)) (node (lf 53331750412305) (lf 1008911876090232872) (lf 53331750412305) (lf 53331750412305)) (node (lf 1080995317913796814) (lf 950363984912433172) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1220629) (lf 107212584583192) (lf 91270471270436) (lf 1220629)) (node (lf 9076653868811560468630) (lf 9150395792063801491480) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761931) (lf 105565330604086) (lf 761931) (lf 761931)) (node (lf 8523800631) (lf 122606955659306) (lf 8523800631) (lf 8523800631))) (node (node (lf 1946378259) (lf 100067101294627) (lf 130849266335800) (lf 1946378259)) (node (lf 106115624206496) (lf 954862082686615580) (lf 106115624206496) (lf 106115624206496)) (node (lf 106994141370981130044981282) (lf 7822284278442500816950) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3350935) (lf 15571083368) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204357) (lf 3293461) (lf 720657313366704136) (lf 1204357)) (node (lf 88521357582479) (lf 13826023502) (lf 15972810832) (lf 88521357582479)) (node (lf 112713432342661) (lf 954873077803057180) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258149) (lf 7822338327135587500096) (lf 7047258149) (lf 7047258149))) (node (node (lf 79791760605864921497911300) (lf 3260741) (lf 792710505600253964) (lf 79791760605864921497911300)) (node (lf 57727649128485) (lf 1080943082922541072) (lf 57727649128485) (lf 57727649128485)) (node (lf 59929625501773) (lf 8855301933377975222302) (lf 59929625501773) (lf 59929625501773)) (node (lf 16040960235) (lf 950350790235832332) (lf 16040960235) (lf 16040960235))) (node (node (lf 113810124955783) (lf 3391859) (lf 90170691354660) (lf 113810124955783)) (node (lf 3557187621) (lf 954846689523630104) (lf 3557187621) (lf 3557187621)) (node (lf 1744981) (lf 12081004596) (lf 1744981) (lf 1744981)) (node (lf 132507192107241) (lf 14966587448) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 117110136283269) (lf 100066497314844) (lf 792724797640802342) (lf 117110136283269)) (node (lf 66524279021593) (lf 9150666008041444212760) (lf 66524279021593) (lf 66524279021593)) (node (lf 1728667) (lf 136352864600136) (lf 1728667) (lf 1728667)) (node (lf 136905708437736) (lf 116010422566962) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 2483101701) (lf 3490079) (lf 6494001586253917896712) (lf 2483101701)) (node (lf 123705863905425) (lf 864791194952532022) (lf 123705863905425) (lf 123705863905425)) (node (lf 13893181639) (lf 1117024657037197340) (lf 13893181639) (lf 13893181639)) (node (lf 9003074085041038983332) (lf 9372026958916594040896) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 2885787659) (lf 3457357) (lf 129751768203276) (lf 2885787659)) (node (lf 97318390292645) (lf 1143993478645350416) (lf 97318390292645) (lf 97318390292645)) (node (lf 1062970472097464460) (lf 136350985551912) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 13429734148749317144652) (lf 950340894765252622) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 44533509398541) (lf 3416479) (lf 1098975076840013872) (lf 44533509398541)) (node (lf 99517749035156) (lf 819738698689347608) (lf 99517749035156) (lf 99517749035156)) (node (lf 729111) (lf 1008906383632629814) (lf 729111) (lf 729111)) (node (lf 9224480056519836713138) (lf 950363985986175012) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10268893331) (lf 10940039198) (lf 97868346441776) (lf 10268893331)) (node (lf 1564735) (lf 109955994943516) (lf 1564735) (lf 1564735)) (node (lf 15101305045) (lf 131956428636256) (lf 15101305045) (lf 15101305045)) (node (lf 1007733) (lf 679992) (lf 1007733) (lf 1007733)))) (node (node (node (lf 13221666949) (lf 3326251) (lf 107761266884616) (lf 13221666949)) (node (lf 1351717) (lf 918844288233209928) (lf 1351717) (lf 1351717)) (node (lf 99135754527527676485877828) (lf 900814494077878302) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577781927) (lf 1004384089891045384) (lf 16577781927) (lf 16577781927))) (node (node (lf 9887580933094851559428) (lf 3359067) (lf 9530114062) (lf 9887580933094851559428)) (node (lf 35737416572945) (lf 139647641436176) (lf 35737416572945) (lf 35737416572945)) (node (lf 999912930287337614) (lf 1116991671687872552) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 69826438324303) (lf 14966439950) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 720655664502898824) (lf 107212047712272) (lf 134151156957264) (lf 720655664502898824)) (node (lf 93696104730989123407855638) (lf 100065759117336) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2023575) (lf 1117024660526923888) (lf 2023575) (lf 2023575)) (node (lf 136905641074869) (lf 116009617457190) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10330573028832560971784) (lf 105564055535656) (lf 8781713125362212110384) (lf 10330573028832560971784)) (node (lf 140200551833759) (lf 13422362652) (lf 140200551833759) (lf 140200551833759)) (node (lf 1585320401457348696) (lf 8855301945472603127860) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1148553160883421374) (lf 130856044576848) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 11208351879) (lf 3178813) (lf 81373255860236) (lf 11208351879)) (node (lf 126456052375714) (lf 684626310882066448) (lf 126456052375714) (lf 126456052375714)) (node (lf 7181279307) (lf 139648580960286) (lf 7181279307) (lf 7181279307)) (node (lf 136905372803301) (lf 1044951121154342920) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 918828891447050372) (lf 3342691) (lf 97866467393556) (lf 918828891447050372)) (node (lf 1466419) (lf 9150449830861283524624) (lf 1466419) (lf 1466419)) (node (lf 44535388905489) (lf 918844280247222312) (lf 44535388905489) (lf 44535388905489)) (node (lf 1974385) (lf 116008409497620) (lf 1974385) (lf 1974385))) (node (node (lf 15944596496389) (lf 13087473688) (lf 8707655926492527198244) (lf 15944596496389)) (node (lf 66524279136309) (lf 8264961083723387158552) (lf 66524279136309) (lf 66524279136309)) (node (lf 680011) (lf 116560447045686) (lf 680011) (lf 680011)) (node (lf 16712130743) (lf 14966669354) (lf 16712130743) (lf 16712130743))) (node (node (lf 10671579283) (lf 136350985551907) (lf 15838576696) (lf 10671579283)) (node (lf 581699) (lf 864791188308672540) (lf 581699) (lf 581699)) (node (lf 1876163) (lf 9371810780636921724982) (lf 1876163) (lf 1876163)) (node (lf 3227913) (lf 1099008066416705644) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1204359) (lf 3424537) (lf 738678308946083848) (lf 1204359)) (node (lf 8191075032088930599054) (lf 15033983072) (lf 130857453863016) (lf 8191075032088930599054)) (node (lf 125908377247941) (lf 1008918473160097820) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852564517) (lf 9371864829330008408128) (lf 7852564517) (lf 7852564517))) (node (node (lf 110511187370119) (lf 3293511) (lf 1062926485121597452) (lf 110511187370119)) (node (lf 31339370061833) (lf 86871082516496) (lf 31339370061833) (lf 31339370061833)) (node (lf 100344237589254090412032012) (lf 9150485867354883948574) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846282987) (lf 950367282910494732) (lf 16846282987) (lf 16846282987))) (node (node (lf 927828394321764490) (lf 3252619) (lf 792724804620124198) (lf 927828394321764490)) (node (lf 3825639461) (lf 711652306692849688) (lf 3825639461) (lf 3825639461)) (node (lf 102762089264516544363790356) (lf 13825835086) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507124990184) (lf 127558315409512) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 954862087049461892) (lf 109955994902556) (lf 1044926379994841126) (lf 954862087049461892)) (node (lf 16845889707) (lf 819741997224149020) (lf 16845889707) (lf 16845889707)) (node (lf 9224371956932425629850) (lf 123158993305676) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16712106216) (lf 14161428530) (lf 16712106216) (lf 16712106216)))) (node (node (node (lf 4630618117) (lf 3227941) (lf 91268592222216) (lf 4630618117)) (node (lf 1008894837821472912) (lf 954870335600754742) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 13893165191) (lf 819741997224230942) (lf 13893165191) (lf 13893165191)) (node (lf 7047274535) (lf 8265096221399022469198) (lf 7047274535) (lf 7047274535))) (node (node (lf 10403029131) (lf 3457359) (lf 87970460336142) (lf 10403029131)) (node (lf 130303739125925) (lf 1080958478233501712) (lf 130303739125925) (lf 130303739125925)) (node (lf 61028331806735) (lf 13422362664) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507057823917) (lf 1004392886386851854) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10035389090457605750792) (lf 3383707) (lf 11946688562) (lf 10035389090457605750792)) (node (lf 134152566636692) (lf 1080947480969150488) (lf 134152566636692) (lf 134152566636692)) (node (lf 974919) (lf 1080973873275338824) (lf 974919) (lf 974919)) (node (lf 8121131109) (lf 116009483239460) (lf 8121131109) (lf 8121131109))) (node (node (lf 10671546515) (lf 878307491057238046) (lf 1098975073886732336) (lf 10671546515)) (node (lf 69823216672799) (lf 131948911853596) (lf 69823216672799) (lf 69823216672799)) (node (lf 1826911) (lf 139654083887216) (lf 1826911) (lf 1826911)) (node (lf 1711434936395595868) (lf 1099000917376532542) (lf 1711434936395595868) (lf 1711434936395595868)))) (node (node (node (lf 1006706695) (lf 3260721) (lf 9127460872) (lf 1006706695)) (node (lf 10773348927598900822020) (lf 927853686511222860) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 99135754527527676485861384) (lf 1116987276192055326) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66528037642343) (lf 1004392885984198664) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9887797112474236461060) (lf 3375457) (lf 801728704534691860) (lf 9887797112474236461060)) (node (lf 1369129474381381648) (lf 7527082309176361648144) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 44535523156041) (lf 954863182198259752) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507192090831) (lf 1004392886789505044) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 792721505079361672) (lf 878307490117713936) (lf 15839002732) (lf 792721505079361672)) (node (lf 105015642841239) (lf 113259898847256) (lf 105015642841239) (lf 105015642841239)) (node (lf 8120901717) (lf 109963242962996) (lf 8120901717) (lf 8120901717)) (node (lf 1117027414004367540) (lf 1062965521677123622) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 88520954912905) (lf 116561319460904) (lf 127555295051826) (lf 88520954912905)) (node (lf 4362592305) (lf 15033171996) (lf 4362592305) (lf 4362592305)) (node (lf 123709958095008) (lf 9150485879449511854132) (lf 123709958095008) (lf 123709958095008)) (node (lf 3195139) (lf 1728592) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7305658333200028598407) (lf 3309885) (lf 882793497290637324) (lf 7305658333200028598407)) (node (lf 26940786663461) (lf 7822104113566684741648) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893214411) (lf 9371756724247253647390) (lf 13893214411) (lf 13893214411)) (node (lf 9150666052579048063176) (lf 1071972718918615048) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 17043571204103) (lf 3342697) (lf 9932570644) (lf 17043571204103)) (node (lf 12282405043) (lf 9150539902853831098384) (lf 12282405043) (lf 12282405043)) (node (lf 62128917192777) (lf 927853678659469352) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856913489) (lf 1062972117538930708) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 46731190509573) (lf 918841536568459288) (lf 1044925280483213348) (lf 46731190509573)) (node (lf 31339772715033) (lf 7527136356769936703512) (lf 31339772715033) (lf 31339772715033)) (node (lf 614427) (lf 139650191573046) (lf 614427) (lf 614427)) (node (lf 17114783927) (lf 122607358115888) (lf 17114783927) (lf 17114783927))) (node (node (lf 1269899) (lf 12080144436) (lf 12751339582) (lf 1269899)) (node (lf 1663171) (lf 1008906378532012060) (lf 1663171) (lf 1663171)) (node (lf 1892547) (lf 9371846809433940754486) (lf 1892547) (lf 1892547)) (node (lf 3244301) (lf 15973638254) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 155653) (lf 3457297) (lf 6051162634893771505672) (lf 155653)) (node (lf 1302559) (lf 12885426211) (lf 127556503011396) (lf 1302559)) (node (lf 46734143692805) (lf 927847081589604380) (lf 46734143692805) (lf 46734143692805)) (node (lf 1990851) (lf 7527172407557188288576) (lf 1990851) (lf 1990851))) (node (node (lf 40134925950981) (lf 3350935) (lf 738667308461096972) (lf 40134925950981)) (node (lf 26940786663433) (lf 9663905808) (lf 26940786663433) (lf 26940786663433)) (node (lf 8634004080183119200394) (lf 8264961087021922041886) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1117024664621449416) (lf 14161084424) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 9961593089371192508422) (lf 3162479) (lf 9932767252) (lf 9961593089371192508422)) (node (lf 133602810945683) (lf 10200776728) (lf 133602810945683) (lf 133602810945683)) (node (lf 696403) (lf 1080977167783411752) (lf 696403) (lf 696403)) (node (lf 62129722499121) (lf 122606553661476) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 83418980840616371656237060) (lf 107212987154460) (lf 107763145932836) (lf 83418980840616371656237060)) (node (lf 66524816023605) (lf 9150449835259330035736) (lf 66524816023605) (lf 66524816023605)) (node (lf 1810635) (lf 123158187999296) (lf 1810635) (lf 1810635)) (node (lf 13872496543863466164312) (lf 1044957720908464176) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1597579) (lf 3391773) (lf 10738532360) (lf 1597579)) (node (lf 88521357598865) (lf 819754092724666420) (lf 88521357598865) (lf 88521357598865)) (node (lf 7822338331541218279556) (lf 1117005965339246620) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241445) (lf 8855392024062220468288) (lf 15638241445) (lf 15638241445))) (node (node (lf 684626317392527492) (lf 3457353) (lf 882782498147827724) (lf 684626317392527492)) (node (lf 163830118498314) (lf 864770297587630096) (lf 163830118498314) (lf 163830118498314)) (node (lf 112713566560397) (lf 9371900839435329765406) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224444023324234301610) (lf 1062965519932293132) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 26939175854093) (lf 3473785) (lf 93469226237994) (lf 26939175854093)) (node (lf 3557072917) (lf 7084261376612771282968) (lf 3557072917) (lf 3557072917)) (node (lf 134704470204565) (lf 819754099771097140) (lf 134704470204565) (lf 134704470204565)) (node (lf 132506990739632) (lf 1728672) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 1677910023) (lf 116561319460892) (lf 1044926379995037734) (lf 1677910023)) (node (lf 137450900242586) (lf 1008893184392282140) (lf 137450900242586) (lf 137450900242586)) (node (lf 6510321693) (lf 123159127523406) (lf 6510321693) (lf 6510321693)) (node (lf 8523833459) (lf 14965932088) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 10000343173) (lf 3227943) (lf 8707655911099364409352) (lf 10000343173)) (node (lf 319523) (lf 918841539252813888) (lf 319523) (lf 319523)) (node (lf 57729259987013) (lf 1008893184392364062) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040927463) (lf 9372063005305799114848) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624270987) (lf 3424597) (lf 792711603501269006) (lf 13624270987)) (node (lf 130303739076749) (lf 105562780467216) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644900102929465414) (lf 16107044904) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1080994218401956012) (lf 1004407180038225934) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 88520417992841) (lf 3539327) (lf 1310776) (lf 88520417992841)) (node (lf 34638441930775) (lf 819749700382408728) (lf 34638441930775) (lf 34638441930775)) (node (lf 2023635) (lf 1117004869317623884) (lf 2023635) (lf 2023635)) (node (lf 7852433461) (lf 1098994318561935396) (lf 7852433461) (lf 7852433461))) (node (node (lf 6715326495144419672198) (lf 1144021518340046878) (lf 1044931877553176624) (lf 6715326495144419672198)) (node (lf 17114341567) (lf 109962706092060) (lf 17114341567) (lf 17114341567)) (node (lf 1843423) (lf 8855256909476329340980) (lf 1843423) (lf 1843423)) (node (lf 14093884496544365527102) (lf 1062972120760156228) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 2617434119) (lf 3277107) (lf 720654015100207116) (lf 2617434119)) (node (lf 1026919682161262724) (lf 1008922877850550356) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 127556839325892) (lf 109961766567966) (lf 127556839325892) (lf 127556839325892)) (node (lf 62129453998121) (lf 950357387037261832) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 112709673787525) (lf 3514795) (lf 6567779561946705330196) (lf 112709673787525)) (node (lf 106114751766673) (lf 7379517363785671557136) (lf 106114751766673) (lf 106114751766673)) (node (lf 62127843434569) (lf 918839882200645672) (lf 62127843434569) (lf 62127843434569)) (node (lf 140203773452495) (lf 950357387842568212) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10403094675) (lf 1144021517400522768) (lf 747687703466000420) (lf 10403094675)) (node (lf 1107989974220161174) (lf 139648178307096) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8120901705) (lf 131953475846196) (lf 8120901705) (lf 8120901705)) (node (lf 8121147447) (lf 14966636582) (lf 8121147447) (lf 8121147447))) (node (node (lf 87971199090824) (lf 1409187) (lf 1062957271447273528) (lf 87971199090824)) (node (lf 12953567408) (lf 864790088797028380) (lf 12953567408) (lf 12953567408)) (node (lf 942181) (lf 7379562420672666271798) (lf 942181) (lf 942181)) (node (lf 3293443) (lf 1099005866588143720) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178773) (lf 76974940848136) (lf 77978150488493595035746308)) (node (lf 10551960982613777399822) (lf 13422362659) (lf 15570108496) (lf 10551960982613777399822)) (node (lf 97926681115943859833552900) (lf 1116998268757737500) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315726437) (lf 9150485886046581620800) (lf 7315726437) (lf 7315726437))) (node (node (lf 40134926082057) (lf 3547567) (lf 91268860657676) (lf 40134926082057)) (node (lf 57727112241161) (lf 900799095143366672) (lf 57727112241161) (lf 57727112241161)) (node (lf 42336231399437) (lf 7527136360068471586846) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742763) (lf 1004384090159480844) (lf 7315742763) (lf 7315742763))) (node (node (lf 113809185431687) (lf 3482023) (lf 747687708834709540) (lf 113809185431687)) (node (lf 8929043885775664726162) (lf 900803493189877784) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1728707) (lf 1144030862041055272) (lf 1728707) (lf 1728707)) (node (lf 13577312605488510795824) (lf 116010289201200) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 99516071190661) (lf 1335324) (lf 127554355527716) (lf 99516071190661)) (node (lf 35737953443865) (lf 9150539907251877609496) (lf 35737953443865) (lf 35737953443865)) (node (lf 1826971) (lf 112163608428616) (lf 1826971) (lf 1826971)) (node (lf 13872496543862660726840) (lf 1099000916437008432) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 1089541) (lf 3408159) (lf 8560027915313891016712) (lf 1089541)) (node (lf 123705863954577) (lf 1116991674574110772) (lf 123705863954577) (lf 123705863954577)) (node (lf 1630279) (lf 1144030862041055260) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 9150593972437638709312) (lf 16443547845) (lf 16443547845))) (node (node (lf 900803498022609030) (lf 3375437) (lf 1071933684510752780) (lf 900803498022609030)) (node (lf 11611234443) (lf 954842291477217296) (lf 11611234443) (lf 11611234443)) (node (lf 1062970472097464516) (lf 9372026940224896368670) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7584194661) (lf 1099000914021089292) (lf 7584194661) (lf 7584194661))) (node (node (lf 44533509398543) (lf 3219847) (lf 96767761317936) (lf 44533509398543)) (node (lf 134702322573477) (lf 9150296712871999160344) (lf 134702322573477) (lf 134702322573477)) (node (lf 1098995421161226388) (lf 1144013272942362676) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16846332147) (lf 1004399484933111844) (lf 16846332147) (lf 16846332147))) (node (node (lf 2080563207) (lf 107212987236382) (lf 130853024677926) (lf 2080563207)) (node (lf 532509) (lf 327708) (lf 532509) (lf 532509)) (node (lf 761933) (lf 131955623329876) (lf 761933) (lf 761933)) (node (lf 2089211) (lf 130856044576824) (lf 2089211) (lf 2089211)))) (node (node (node (lf 11074117765) (lf 3244331) (lf 1098953083654176776) (lf 11074117765)) (node (lf 1368227) (lf 1144019866924613667) (lf 1368227) (lf 1368227)) (node (lf 44535120437257) (lf 11544018974) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577847527) (lf 1004379691844468744) (lf 16577847527) (lf 16577847527))) (node (node (lf 15944059559947) (lf 3359063) (lf 9529917454) (lf 15944059559947)) (node (lf 1062944631225090188) (lf 123154966773776) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 131405532717199) (lf 864790088797028392) (lf 131405532717199) (lf 131405532717199)) (node (lf 69826572574827) (lf 1071979316391034894) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 97316510998665) (lf 107215269134371) (lf 1098986071956291652) (lf 97316510998665)) (node (lf 65425170161703) (lf 1116987275789402136) (lf 65425170161703) (lf 65425170161703)) (node (lf 1826967) (lf 1080987067414872160) (lf 1826967) (lf 1826967)) (node (lf 134706483601589) (lf 116009617260582) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10330573011789929414664) (lf 1597480) (lf 8707908134668730171440) (lf 10330573011789929414664)) (node (lf 12819292319) (lf 12080021532) (lf 12819292319) (lf 12819292319)) (node (lf 1843297) (lf 7527136372163099492404) (lf 1843297) (lf 1843297)) (node (lf 1148555360443678942) (lf 127557509644368) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 11208302727) (lf 3424567) (lf 78074720927756) (lf 11208302727)) (node (lf 88859811120682653817520134) (lf 1144037463741677664) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 127556839309448) (lf 123155906297886) (lf 127556839309448) (lf 127556839309448)) (node (lf 136905372803303) (lf 1004407179635572744) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 918813498284261508) (lf 3228003) (lf 6494001592850987663380) (lf 918813498284261508)) (node (lf 131954281685164) (lf 7379562399781945344016) (lf 131954281685164) (lf 131954281685164)) (node (lf 62127843434513) (lf 1080969471201902632) (lf 62127843434513) (lf 62127843434513)) (node (lf 1144046262788374734) (lf 1004407180440879124) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 15944596496403) (lf 94568200822808) (lf 792723698129174564) (lf 15944596496403)) (node (lf 35737953558581) (lf 9371756720948718764056) (lf 35737953558581) (lf 35737953558581)) (node (lf 1007709) (lf 109963377180726) (lf 1007709) (lf 1007709)) (node (lf 16712130803) (lf 1044957720505810986) (lf 16712130803) (lf 16712130803))) (node (node (lf 1946378251) (lf 107214598930486) (lf 655416) (lf 1946378251)) (node (lf 12953452704) (lf 1008905279020367900) (lf 12953452704) (lf 12953452704)) (node (lf 1892581) (lf 8265006136212335362102) (lf 1892581) (lf 1892581)) (node (lf 3514795) (lf 1071986467847127148) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335429) (lf 3326229) (lf 666607515399782408) (lf 1335429)) (node (lf 105014166282391) (lf 14227767331) (lf 16375513168) (lf 105014166282391)) (node (lf 125908377215173) (lf 1117002666804314140) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315693637) (lf 8265060184905422045248) (lf 7315693637) (lf 7315693637))) (node (node (lf 79791760605869319544422404) (lf 3293509) (lf 96766418878476) (lf 79791760605869319544422404)) (node (lf 31338833158153) (lf 1116971880478375952) (lf 31338833158153) (lf 31338833158153)) (node (lf 59928820162573) (lf 9371810767442782191646) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846266603) (lf 1004393985764278284) (lf 16846266603) (lf 16846266603))) (node (node (lf 711647915559436422) (lf 3424627) (lf 1044925284241702948) (lf 711647915559436422)) (node (lf 3557187605) (lf 1008889885857382424) (lf 3557187605) (lf 3557187605)) (node (lf 64327403610181) (lf 12215222326) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507192107185) (lf 122608298491966) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 810731505810817156) (lf 107214597963804) (lf 792724799251415078) (lf 810731505810817156)) (node (lf 94300641436780481642561560) (lf 94568603435036) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 2056395) (lf 139651399532616) (lf 2056395) (lf 2056395)) (node (lf 16712122612) (lf 1004410480989077554) (lf 16712122612) (lf 16712122612)))) (node (node (node (lf 4630585349) (lf 3522847) (lf 747672308692598792) (lf 4630585349)) (node (lf 123708011454617) (lf 878307492667850806) (lf 123708011454617) (lf 123708011454617)) (node (lf 15503794375) (lf 1144050653250650140) (lf 15503794375) (lf 15503794375)) (node (lf 1892455) (lf 9372062987713613070400) (lf 1892455) (lf 1892455))) (node (node (lf 5033271307) (lf 3490125) (lf 130851279847436) (lf 5033271307)) (node (lf 97318390292621) (lf 11543904272) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854107422429315212) (lf 12080021544) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057873069) (lf 116009215311886) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 44533509398537) (lf 3473789) (lf 11812470832) (lf 44533509398537)) (node (lf 134152566751396) (lf 864774695634141208) (lf 134152566751396) (lf 134152566751396)) (node (lf 680007) (lf 1080963977670688822) (lf 680007) (lf 680007)) (node (lf 2007157) (lf 1004407181514620964) (lf 2007157) (lf 2007157))) (node (node (lf 10671562903) (lf 13087522846) (lf 96762392412208) (lf 10671562903)) (node (lf 35738356211743) (lf 112155286634524) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101305037) (lf 136354475212896) (lf 15101305037) (lf 15101305037)) (node (lf 1007725) (lf 1728568) (lf 1007725) (lf 1007725)))) (node (node (node (lf 13221798021) (lf 3178801) (lf 1044909887320621064) (lf 13221798021)) (node (lf 10773132748219717271556) (lf 927851487487967304) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 99135164195684672269221896) (lf 918828892587393054) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15503777959) (lf 116009215262728) (lf 15503777959) (lf 15503777959))) (node (node (lf 9887797105876965343236) (lf 3391835) (lf 129751902421006) (lf 9887797105876965343236)) (node (lf 62126769446953) (lf 6715425569931664982032) (lf 62126769446953) (lf 62126769446953)) (node (lf 1071978770998050958) (lf 864791188308672552) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 69826438291535) (lf 116009215361044) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 792713258540826760) (lf 13087408144) (lf 1310800) (lf 792713258540826760)) (node (lf 93696104703966975552176150) (lf 105563317338136) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1108007568218308758) (lf 1144046258291196016) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 134705544077493) (lf 122606687223846) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 88520954929301) (lf 107215269134376) (lf 129754184122416) (lf 88520954929301)) (node (lf 1144019871287656606) (lf 13690830876) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1585320401457348688) (lf 9150449850652492824628) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9408965512754617893054) (lf 130856849883216) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13355835527) (lf 3195197) (lf 747685508469276684) (lf 13355835527)) (node (lf 126455045701766) (lf 774702708455309328) (lf 126455045701766) (lf 126455045701766)) (node (lf 7181295691) (lf 6715425577628246376478) (lf 7181295691) (lf 7181295691)) (node (lf 132506789388489) (lf 1044957718224109576) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 918828891648401540) (lf 3211625) (lf 882786895388934164) (lf 918828891648401540)) (node (lf 11289650596080848748562) (lf 9371810759746200797200) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 62128917192781) (lf 927851479636181032) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856946281) (lf 1044951121959649300) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 29139004497941) (lf 878301993096364056) (lf 96768029491236) (lf 29139004497941)) (node (lf 35737953558569) (lf 9150404799263056248856) (lf 35737953558569) (lf 35737953558569)) (node (lf 1007699) (lf 123157516910646) (lf 1007699) (lf 1007699)) (node (lf 17114783987) (lf 950357389721616432) (lf 17114783987) (lf 17114783987))) (node (node (lf 10671579275) (lf 136350985551939) (lf 16375513144) (lf 10671579275)) (node (lf 614467) (lf 918834384642424860) (lf 614467) (lf 614467)) (node (lf 1876131) (lf 7822320307239519846454) (lf 1876131) (lf 1876131)) (node (lf 3293449) (lf 15839420524) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335431) (lf 3473689) (lf 747685508200841224) (lf 1335431)) (node (lf 8191210140627843104918) (lf 16107724912) (lf 134155988795496) (lf 8191210140627843104918)) (node (lf 117111747289221) (lf 1117004865827602460) (lf 117111747289221) (lf 117111747289221)) (node (lf 6778560549) (lf 7822347334334842257472) (lf 6778560549) (lf 6778560549))) (node (node (lf 84122371432581) (lf 3342663) (lf 1098955282677432332) (lf 84122371432581)) (node (lf 57728186064937) (lf 7379409277394614468624) (lf 57728186064937) (lf 57728186064937)) (node (lf 100344827885064449117683724) (lf 9371846796239801221150) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040943819) (lf 1004410478438940684) (lf 16040943819) (lf 16040943819))) (node (node (lf 927828394321764486) (lf 3375481) (lf 91270202982438) (lf 927828394321764486)) (node (lf 3825639445) (lf 774706007527112728) (lf 3825639445) (lf 3825639445)) (node (lf 102762974726248130400632852) (lf 14228488276) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1085498367919587504) (lf 129756533358700) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 954862087250813060) (lf 109964249595932) (lf 1071947978161717286) (lf 954862087250813060)) (node (lf 104465551409306) (lf 900806791724777500) (lf 104465551409306) (lf 104465551409306)) (node (lf 1810525) (lf 131955086458956) (lf 1810525) (lf 1810525)) (node (lf 2056315) (lf 122608297689144) (lf 2056315) (lf 2056315)))) (node (node (node (lf 2483200005) (lf 3260709) (lf 792708304966385672) (lf 2483200005)) (node (lf 1008911880453079192) (lf 1008913531129298998) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 15503777927) (lf 900806791724859422) (lf 15503777927) (lf 15503777927)) (node (lf 7986864231) (lf 9371900865823608832078) (lf 7986864231) (lf 7986864231))) (node (node (lf 11476770955) (lf 3490127) (lf 1071944681774759950) (lf 11476770955)) (node (lf 130303739125901) (lf 1116987275252531216) (lf 130303739125901) (lf 130303739125901)) (node (lf 61028197556295) (lf 13690830888) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507057627309) (lf 950350790370050062) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10035389090457605734408) (lf 3408255) (lf 127554087092280) (lf 10035389090457605734408)) (node (lf 1499191) (lf 1116976278524985368) (lf 1499191) (lf 1499191)) (node (lf 581655) (lf 1117002670294368328) (lf 581655) (lf 581655)) (node (lf 8121131093) (lf 122606553006116) (lf 8121131093) (lf 8121131093))) (node (node (lf 12282159251) (lf 900827138461597726) (lf 11811618864) (lf 12282159251)) (node (lf 1432179870104207390) (lf 136347495235612) (lf 1432179870104207390) (lf 1432179870104207390)) (node (lf 794719) (lf 139654620758136) (lf 794719) (lf 794719)) (node (lf 2089087) (lf 14161526846) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2617319431) (lf 3309873) (lf 127552476479496) (lf 2617319431)) (node (lf 99517413499013) (lf 954875284275494988) (lf 99517413499013) (lf 99517413499013)) (node (lf 128106595147973) (lf 1144008873956327454) (lf 128106595147973) (lf 128106595147973)) (node (lf 66527500754985) (lf 950350789967396872) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 95117487743115) (lf 3408225) (lf 87970862792724) (lf 95117487743115)) (node (lf 1369155863667154984) (lf 8855247882485865283600) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 53331750412365) (lf 1008906378532012072) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203907735783) (lf 950350790772703252) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1812111379) (lf 900827137522073616) (lf 15973220462) (lf 1812111379)) (node (lf 135802505322675) (lf 116558433779736) (lf 135802505322675) (lf 135802505322675)) (node (lf 5973385241) (lf 112162266251316) (lf 5973385241) (lf 5973385241)) (node (lf 1103514964915290292) (lf 1062972118746890278) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 720660063086346376) (lf 123158389325864) (lf 134152364916786) (lf 720660063086346376)) (node (lf 4362543153) (lf 16107044892) (lf 4362543153) (lf 4362543153)) (node (lf 123709958095008) (lf 9150539922645040398388) (lf 123709958095008) (lf 123709958095008)) (node (lf 3227907) (lf 1826896) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1122313) (lf 3162431) (lf 87970326118412) (lf 1122313)) (node (lf 31338833174565) (lf 9150269686876188377104) (lf 31338833174565) (lf 31338833174565)) (node (lf 15772262603) (lf 7084369466302363254814) (lf 15772262603) (lf 15772262603)) (node (lf 1117024664621465828) (lf 1071979315988381704) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 43432789811215) (lf 3178861) (lf 882786896194338836) (lf 43432789811215)) (node (lf 100617462112403) (lf 9372062961325334003728) (lf 100617462112403) (lf 100617462112403)) (node (lf 53331750363153) (lf 1008918473160097832) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129856913457) (lf 1071972719723921428) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 46732801187861) (lf 954870333587488792) (lf 1062939679261130788) (lf 46732801187861)) (node (lf 66524279136297) (lf 7600923333064909127704) (lf 66524279136297) (lf 66524279136297)) (node (lf 1007643) (lf 109964048269376) (lf 1007643) (lf 1007643)) (node (lf 16577781943) (lf 1004407182319927344) (lf 16577781943) (lf 16577781943))) (node (node (lf 1946378261) (lf 13087703092) (lf 129755123646526) (lf 1946378261)) (node (lf 1613893) (lf 1116992771199516700) (lf 1613893) (lf 1613893)) (node (lf 1892515) (lf 9150512902146787754038) (lf 1892515) (lf 1892515)) (node (lf 3293453) (lf 15973736558) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 155655) (lf 3522833) (lf 6493884492663606050824) (lf 155655)) (node (lf 34636696838159) (lf 12886237248) (lf 129755526299716) (lf 34636696838159)) (node (lf 46734412128261) (lf 954868679756480540) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990819) (lf 7600959383852160712768) (lf 1990819) (lf 1990819))) (node (node (lf 22541666230281) (lf 3375425) (lf 738667310071709708) (lf 22541666230281)) (node (lf 57727649128487) (lf 810727101253779472) (lf 57727649128487) (lf 57727649128487)) (node (lf 1679437) (lf 9150404802561591132190) (lf 1679437) (lf 1679437)) (node (lf 1925227) (lf 14966390792) (lf 1925227) (lf 1925227))) (node (node (lf 87420906365067) (lf 3285391) (lf 127553281785876) (lf 87420906365067)) (node (lf 12282388627) (lf 810731499300290584) (lf 12282388627) (lf 12282388627)) (node (lf 942163) (lf 1117005965339246632) (lf 942163) (lf 942163)) (node (lf 62129454063665) (lf 116009618112550) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 99516071190675) (lf 13086556188) (lf 1044925280483409956) (lf 99516071190675)) (node (lf 31339638497305) (lf 9371810764144247308312) (lf 31339638497305) (lf 31339638497305)) (node (lf 2056413) (lf 131954281152576) (lf 2056413) (lf 2056413)) (node (lf 13872496543863466164280) (lf 1062965522348212272) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1335443) (lf 3440925) (lf 6125057697579801018376) (lf 1335443)) (node (lf 106113677910169) (lf 878307492533633076) (lf 106113677910169) (lf 106113677910169)) (node (lf 8412634141899923931268) (lf 1144027563506122780) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443613413) (lf 9150539929242110165056) (lf 16443613413) (lf 16443613413))) (node (node (lf 7379382255801213173892) (lf 3490121) (lf 107761535320076) (lf 7379382255801213173892)) (node (lf 163834346430498) (lf 900799095143464976) (lf 163834346430498) (lf 163834346430498)) (node (lf 130306960629957) (lf 8855446048566051340318) (lf 130306960629957) (lf 130306960629957)) (node (lf 1941613) (lf 1071972719187050508) (lf 1941613) (lf 1941613))) (node (node (lf 44531361898509) (lf 3506553) (lf 11409817642) (lf 44531361898509)) (node (lf 7852171301) (lf 7379409281792660979736) (lf 7852171301) (lf 7852171301)) (node (lf 1098999269653364932) (lf 1008905284121002036) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7852679219) (lf 1826976) (lf 7852679219) (lf 7852679219))) (node (node (lf 3691192343) (lf 123158389325852) (lf 1071947978161913894) (lf 3691192343)) (node (lf 1126004372394033306) (lf 1080950779503951900) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 6241820749) (lf 136353267253326) (lf 6241820749) (lf 6241820749)) (node (lf 8523833451) (lf 127557509644344) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 11074084997) (lf 3309863) (lf 96766150443016) (lf 11074084997)) (node (lf 352291) (lf 954870336271843392) (lf 352291) (lf 352291)) (node (lf 40136939708425) (lf 1080950779504033822) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577798375) (lf 116007604314120) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624500363) (lf 3473749) (lf 792711605111881742) (lf 13624500363)) (node (lf 792728653582860428) (lf 109960827043856) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 100948774286038799349235726) (lf 16643981352) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1067481769849749676) (lf 122605076611086) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 97316511015049) (lf 13086556195) (lf 12751994942) (lf 97316511015049)) (node (lf 65425170178103) (lf 918828892184739864) (lf 65425170178103) (lf 65425170178103)) (node (lf 1728663) (lf 1144026467081896012) (lf 1728663) (lf 1728663)) (node (lf 112434528969722038816768052) (lf 14161313828) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1253401) (lf 327715) (lf 1062946276331094064) (lf 1253401)) (node (lf 106115691372703) (lf 112161729380380) (lf 106115691372703) (lf 106115691372703)) (node (lf 1827023) (lf 9150404814656219037748) (lf 1827023) (lf 1827023)) (node (lf 14093884494345342271550) (lf 1098994320709419076) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 4765048839) (lf 3309875) (lf 6493893502061884063756) (lf 4765048839)) (node (lf 10846928731713944436742) (lf 1080980471888609364) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 110514207752328) (lf 112160789856286) (lf 110514207752328) (lf 110514207752328)) (node (lf 66527500509225) (lf 116007603994632) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 112711552868493) (lf 3539297) (lf 738671706507608084) (lf 112711552868493)) (node (lf 132504104607917) (lf 7527091316375616405520) (lf 132504104607917) (lf 132504104607917)) (node (lf 44535523123217) (lf 927847081589604392) (lf 44535523123217) (lf 44535523123217)) (node (lf 9372026984762366017742) (lf 116008409301012) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 12013707411) (lf 107212584484888) (lf 8560036937906308562980) (lf 12013707411)) (node (lf 1107986125593821334) (lf 6715425574329711493144) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 5973286937) (lf 136351522422836) (lf 5973286937) (lf 5973286937)) (node (lf 8523800691) (lf 122606955462698) (lf 8523800691) (lf 8523800691))) (node (node (lf 1269787) (lf 1409091) (lf 13153894456) (lf 1269787)) (node (lf 12953567392) (lf 918833285130780700) (lf 12953567392) (lf 12953567392)) (node (lf 876647) (lf 7527136373262611120182) (lf 876647) (lf 876647)) (node (lf 3318163) (lf 1099005867393450088) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1106053) (lf 3227925) (lf 720654014831771656) (lf 1106053)) (node (lf 10551960982613777367054) (lf 13423370312) (lf 1071986461069115472) (lf 10551960982613777367054)) (node (lf 117111747322053) (lf 1144019866924613660) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852597349) (lf 9371846814931498893376) (lf 7852597349) (lf 7852597349))) (node (node (lf 79790579942186610048679940) (lf 3178821) (lf 792710503989641228) (lf 79790579942186610048679940)) (node (lf 31339370061861) (lf 918813493921284112) (lf 31339370061861) (lf 31339370061861)) (node (lf 59928820162629) (lf 7600923336363444011038) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449960523) (lf 116009215295500) (lf 7449960523) (lf 7449960523))) (node (node (lf 113810124972175) (lf 3506545) (lf 792723705108496420) (lf 113810124972175)) (node (lf 1482805) (lf 918817891967795224) (lf 1482805) (lf 1482805)) (node (lf 1990867) (lf 1144037459110920232) (lf 1990867) (lf 1990867)) (node (lf 13577312605488242360368) (lf 122607358967856) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 117108257235077) (lf 548892) (lf 134151425392676) (lf 117108257235077)) (node (lf 66524816023593) (lf 9150593950447406153752) (lf 66524816023593) (lf 66524816023593)) (node (lf 1728715) (lf 116561655005256) (lf 1728715) (lf 1728715)) (node (lf 13872496542763149099064) (lf 14161412144) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 872488965) (lf 3440927) (lf 8781388844198808289288) (lf 872488965)) (node (lf 123708011454623) (lf 1116999922052169780) (lf 123708011454623) (lf 123708011454623)) (node (lf 5302198343) (lf 1117015860944044060) (lf 5302198343) (lf 5302198343)) (node (lf 16443547813) (lf 9371954901322555981888) (lf 16443547813) (lf 16443547813))) (node (node (lf 900803498022609028) (lf 3391821) (lf 9395896332) (lf 900803498022609028)) (node (lf 15772000427) (lf 1008885487810969616) (lf 15772000427) (lf 15772000427)) (node (lf 990904631520952460) (lf 9372062969021915398174) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7584194637) (lf 14161117196) (lf 7584194637) (lf 7584194637))) (node (node (lf 26939175837705) (lf 3375485) (lf 1044931881311469616) (lf 26939175837705)) (node (lf 134702322573461) (lf 9371657641756916432920) (lf 134702322573461) (lf 134702322573461)) (node (lf 729159) (lf 900819992575541302) (lf 729159) (lf 729159)) (node (lf 16443662515) (lf 116009483042852) (lf 16443662515) (lf 16443662515))) (node (node (lf 3691241495) (lf 94568940027934) (lf 134151559610406) (lf 3691241495)) (node (lf 434205) (lf 100059182333980) (lf 434205) (lf 434205)) (node (lf 6241755165) (lf 136353669906516) (lf 6241755165) (lf 6241755165)) (node (lf 2056435) (lf 130856849883192) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13221601413) (lf 3260715) (lf 9127264264) (lf 13221601413)) (node (lf 1400995) (lf 1144019869408149568) (lf 1400995) (lf 1400995)) (node (lf 57729259970569) (lf 810742501530304542) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911047) (lf 1004380791356112904) (lf 16040911047) (lf 16040911047))) (node (node (lf 15944059559941) (lf 3408215) (lf 107761669537806) (lf 15944059559941)) (node (lf 1062946280693858444) (lf 131951059927056) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 131405532684431) (lf 900818886352863272) (lf 131405532684431) (lf 131405532684431)) (node (lf 69826572574823) (lf 1098994317085540366) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 97317584773261) (lf 878285499884830736) (lf 13154648132) (lf 97317584773261)) (node (lf 93694038668630720082395158) (lf 1144008873553674264) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2023623) (lf 1117015864433901664) (lf 2023623) (lf 2023623)) (node (lf 136905641205973) (lf 122606687027238) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10330573028832560988180) (lf 107214463729704) (lf 8781695110963702595632) (lf 10330573028832560988180)) (node (lf 17114325175) (lf 12214255644) (lf 17114325175) (lf 17114325175)) (node (lf 12986944728738600517712) (lf 7822284277342989189172) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1148555360443547838) (lf 129756532932688) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 13355786375) (lf 3506487) (lf 666609714423037964) (lf 13355786375)) (node (lf 127005875298439) (lf 1144046259834699888) (lf 127005875298439) (lf 127005875298439)) (node (lf 1663051) (lf 131951999451166) (lf 1663051) (lf 1663051)) (node (lf 132506789404873) (lf 950367282642059272) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7527046280383705464964) (lf 3260771) (lf 792714902036152340) (lf 7527046280383705464964)) (node (lf 131953275011216) (lf 7527136352371890192400) (lf 131953275011216) (lf 131953275011216)) (node (lf 53331750395977) (lf 1116998268757737512) (lf 53331750395977) (lf 53331750395977)) (node (lf 1144046262788341966) (lf 950367283447365652) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 46730922074131) (lf 94568939978776) (lf 792723699739787300) (lf 46730922074131)) (node (lf 31339772813353) (lf 7084369463003828371480) (lf 31339772813353) (lf 31339772813353)) (node (lf 761883) (lf 112162400469046) (lf 761883) (lf 761883)) (node (lf 17114800375) (lf 1099000916034355242) (lf 17114800375) (lf 17114800375))) (node (node (lf 2080595987) (lf 112163273670732) (lf 1099005860212703288) (lf 2080595987)) (node (lf 1597507) (lf 1116991671687872540) (lf 1597507) (lf 1597507)) (node (lf 1925349) (lf 8855301946572114755638) (lf 1925349) (lf 1925349)) (node (lf 3547567) (lf 1071986468652433516) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3375385) (lf 8781316786604770230280) (lf 1597573)) (node (lf 105014166282383) (lf 14227767363) (lf 8781713156148537688168) (lf 105014166282383)) (node (lf 117111478853765) (lf 1144024264971190300) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693605) (lf 8855355995265201438784) (lf 7315693605) (lf 7315693605))) (node (node (lf 84122371432583) (lf 3342661) (lf 882782497342423052) (lf 84122371432583)) (node (lf 57728185999397) (lf 711647908646338576) (lf 57728185999397) (lf 57728185999397)) (node (lf 59928551661581) (lf 7822320294045380313118) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726091) (lf 950356287794053132) (lf 15906726091) (lf 15906726091))) (node (node (lf 7600770206283894702214) (lf 3228021) (lf 1098968479770247204) (lf 7600770206283894702214)) (node (lf 7852171315) (lf 1116976278524887064) (lf 7852171315) (lf 7852171315)) (node (lf 64327135043605) (lf 12886310976) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192074417) (lf 14161281104) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 954846693886673028) (lf 105564055535644) (lf 8560081975002093977638) (lf 954846693886673028)) (node (lf 12819259563) (lf 10603446300) (lf 12819259563) (lf 12819259563)) (node (lf 1663131) (lf 113263388508236) (lf 1663131) (lf 1663131)) (node (lf 136905708437736) (lf 116010422763570) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 1409392645) (lf 3178789) (lf 8560036922513145774088) (lf 1409392645)) (node (lf 123708011454609) (lf 900827140072210486) (lf 123708011454609) (lf 123708011454609)) (node (lf 13490512007) (lf 10603528222) (lf 13490512007) (lf 13490512007)) (node (lf 7449944167) (lf 9371900862525073948744) (lf 7449944167) (lf 7449944167))) (node (node (lf 2885804043) (lf 3359055) (lf 81373390077966) (lf 2885804043)) (node (lf 130304007577771) (lf 819749699845537808) (lf 130304007577771) (lf 130304007577771)) (node (lf 1062970472097415308) (lf 12214255656) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 130307900154029) (lf 122606285078542) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10035389073414974177288) (lf 3506557) (lf 97867272749106) (lf 10035389073414974177288)) (node (lf 134152566751380) (lf 954846689523728408) (lf 134152566751380) (lf 134152566751380)) (node (lf 778311) (lf 1116992774689718326) (lf 778311) (lf 778311)) (node (lf 8121131123) (lf 950367284521107492) (lf 8121131123) (lf 8121131123))) (node (node (lf 10268893319) (lf 819744752982736926) (lf 1044931877552980016) (lf 10268893319)) (node (lf 69823350956087) (lf 116553870016540) (lf 69823350956087) (lf 69823350956087)) (node (lf 14832804045) (lf 139653010145376) (lf 14832804045) (lf 14832804045)) (node (lf 958573) (lf 1826872) (lf 958573) (lf 958573)))) (node (node (node (lf 7231862348606289805445) (lf 3211569) (lf 1062924286098538504) (lf 7231862348606289805445)) (node (lf 10773348927599102173218) (lf 954873085252239432) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 99135754527523827993837576) (lf 1008900885134966814) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 9076870068535266164902) (lf 122606285029384) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9887797112474236461066) (lf 3440987) (lf 130851414065166) (lf 9887797112474236461066)) (node (lf 62125695639569) (lf 7084360451406527102992) (lf 62125695639569) (lf 62125695639569)) (node (lf 1071978770998018190) (lf 918834384642424872) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13503521126143666995278) (lf 122606285127700) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 792721505079378060) (lf 810727101253836816) (lf 15570567272) (lf 792721505079378060)) (node (lf 93696104730989123407757334) (lf 109961363914776) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510288981) (lf 100067638165556) (lf 6510288981) (lf 6510288981)) (node (lf 1117027414004498644) (lf 1044951123167608870) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 84122774184073) (lf 109964249595944) (lf 130853695766576) (lf 84122774184073)) (node (lf 1581121) (lf 13825064988) (lf 1581121) (lf 1581121)) (node (lf 1585320401457315920) (lf 9371810779537410097204) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3162371) (lf 134154579509328) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208417415) (lf 3244349) (lf 792721504743063564) (lf 11208417415)) (node (lf 1035927981061849222) (lf 83572547584016) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5302214667) (lf 8264952079822667284510) (lf 5302214667) (lf 5302214667)) (node (lf 136904835899593) (lf 1062965519663857672) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1171471) (lf 3228009) (lf 81369229623316) (lf 1171471)) (node (lf 11289920813158069854242) (lf 7527172381168909221904) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 53331750395921) (lf 954873077803057192) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129856946257) (lf 1044957719029415956) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 46731190542357) (lf 878307490654584856) (lf 9002812838871671652388) (lf 46731190542357)) (node (lf 35737953558553) (lf 9371765728147973521432) (lf 35737953558553) (lf 35737953558553)) (node (lf 679963) (lf 131953610063926) (lf 679963) (lf 679963)) (node (lf 16577880247) (lf 1004400585250062384) (lf 16577880247) (lf 16577880247))) (node (node (lf 1302683) (lf 12080021539) (lf 882809985938522174) (lf 1302683)) (node (lf 1614019) (lf 927841584031383580) (lf 1614019) (lf 1614019)) (node (lf 1925351) (lf 8265042165009354391606) (lf 1925351) (lf 1925351)) (node (lf 3178765) (lf 15839518828) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1597575) (lf 3490073) (lf 792721504474628104) (lf 1597575)) (node (lf 8191210140627843104910) (lf 16644595832) (lf 130857722298476) (lf 8191210140627843104910)) (node (lf 125907840311429) (lf 1144026463994478620) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906709733) (lf 8265069192104676802624) (lf 15906709733) (lf 15906709733))) (node (node (lf 110510650499205) (lf 3375433) (lf 9395699724) (lf 110510650499205)) (node (lf 57727649128457) (lf 7526983229984559317008) (lf 57727649128457) (lf 57727649128457)) (node (lf 100344827939109294114947084) (lf 9371864810638310735902) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943787) (lf 116007872626700) (lf 16040943787) (lf 16040943787))) (node (node (lf 927828394254614662) (lf 3408249) (lf 1044926383753330726) (lf 927828394254614662)) (node (lf 7852204085) (lf 86871619387416) (lf 7852204085) (lf 7852204085)) (node (lf 134705007206597) (lf 15033794656) (lf 134705007206597) (lf 134705007206597)) (node (lf 1085498367919587504) (lf 129757338665068) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1237015) (lf 112161125400604) (lf 1098969576328593446) (lf 1237015)) (node (lf 137451705614506) (lf 918821190502694940) (lf 137451705614506) (lf 137451705614506)) (node (lf 6510321749) (lf 136353133035596) (lf 6510321749) (lf 6510321749)) (node (lf 1040507) (lf 116011630624824) (lf 1040507) (lf 1040507)))) (node (node (node (lf 4630683653) (lf 3309861) (lf 7010555456314998652936) (lf 4630683653)) (node (lf 1008911880453079184) (lf 1144021519950659638) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8486430125394151096454) (lf 918821190502776862) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449927751) (lf 9150593983432754987092) (lf 7449927751) (lf 7449927751))) (node (node (lf 13624254603) (lf 3539279) (lf 10738581518) (lf 13624254603)) (node (lf 97318390243469) (lf 1144008873016803344) (lf 97318390243469) (lf 97318390243469)) (node (lf 43435743043599) (lf 13825065000) (lf 43435743043599) (lf 43435743043599)) (node (lf 130307497500845) (lf 1004399483456716814) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 79724190736521) (lf 3441023) (lf 129753110380600) (lf 79724190736521)) (node (lf 34638441930803) (lf 1143997876691861528) (lf 34638441930803) (lf 34638441930803)) (node (lf 974871) (lf 1144024268058640456) (lf 974871) (lf 974871)) (node (lf 8121131061) (lf 1044951123033391140) (lf 8121131061) (lf 8121131061))) (node (node (lf 10671546503) (lf 918841536971112478) (lf 855780691592855600) (lf 10671546503)) (node (lf 1432213955031851062) (lf 139646432772124) (lf 1432213955031851062) (lf 1432213955031851062)) (node (lf 778319) (lf 7084369478396991160372) (lf 778319) (lf 778319)) (node (lf 69826975227967) (lf 14966833214) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 4764803079) (lf 3162419) (lf 129751499767816) (lf 4764803079)) (node (lf 125906229502117) (lf 1008918479804039244) (lf 125906229502117) (lf 125906229502117)) (node (lf 110514274869385) (lf 98966650126366) (lf 110514274869385) (lf 110514274869385)) (node (lf 66528037642341) (lf 1004393985495842824) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 112709673787531) (lf 3440993) (lf 1071944682177413140) (lf 112709673787531)) (node (lf 1369155862660448272) (lf 9150395787665754980368) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 62127843434573) (lf 1116992771199516712) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192058063) (lf 1004396185324437524) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 3422724115) (lf 918841536031588368) (lf 16375873652) (lf 3422724115)) (node (lf 135802505322663) (lf 123155503644696) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510288969) (lf 113261777895476) (lf 6510288969) (lf 6510288969)) (node (lf 1117027413064843444) (lf 1071972720931880998) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 87971199107220) (lf 131954482479144) (lf 104458973855800) (lf 87971199107220)) (node (lf 1441187619047669808) (lf 16643981340) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15101313184) (lf 9371954894725486215220) (lf 15101313184) (lf 15101313184)) (node (lf 3252619) (lf 1062977069569114216) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13745036271623) (lf 3211583) (lf 1062937482385784844) (lf 13745036271623)) (node (lf 22542605918217) (lf 711647907975233552) (lf 22542605918217) (lf 22542605918217)) (node (lf 13758980235) (lf 7379517371482252951582) (lf 13758980235) (lf 13758980235)) (node (lf 1080992019110461640) (lf 1098994316682887176) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 43432789794827) (lf 3195245) (lf 8707745989688981749780) (lf 43432789794827)) (node (lf 133602945179827) (lf 711652306021744664) (lf 133602945179827) (lf 133602945179827)) (node (lf 62127843385361) (lf 1080976068271767592) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129856716849) (lf 1098994317488193556) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 83417800140907063963435012) (lf 1008913529116033048) (lf 1071946878650089508) (lf 83417800140907063963435012)) (node (lf 66524279136281) (lf 7822284261949826400280) (lf 66524279136281) (lf 66524279136281)) (node (lf 104576584825608356753915930) (lf 112163071557696) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9372063017957968363702) (lf 950367285326413872) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1946378253) (lf 12214255651) (lf 130854635290686) (lf 1946378253)) (node (lf 46734412161093) (lf 1144014369366392860) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990891) (lf 9150593966940080570422) (lf 1990891) (lf 1990891)) (node (lf 3162383) (lf 16376291444) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 155659) (lf 3358995) (lf 630578718380752904) (lf 155659)) (node (lf 10551960965571011592206) (lf 12885450816) (lf 1062977062656868432) (lf 10551960965571011592206)) (node (lf 97926681079912863791333380) (lf 1008911876090232860) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8929278100447367282850) (lf 7822320312737077985344) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 40133852274697) (lf 3440961) (lf 9002749775282748817420) (lf 40133852274697)) (node (lf 31338833174537) (lf 819734300642738192) (lf 31338833174537) (lf 31338833174537)) (node (lf 59928820162635) (lf 9371765731446508404766) (lf 59928820162635) (lf 59928820162635)) (node (lf 7449976939) (lf 1004380791624548364) (lf 7449976939) (lf 7449976939))) (node (node (lf 113809185431691) (lf 3375473) (lf 130851816718356) (lf 113809185431691)) (node (lf 16308953267) (lf 819738698689249304) (lf 16308953267) (lf 16308953267)) (node (lf 679955) (lf 1144027563506122792) (lf 679955) (lf 679955)) (node (lf 13577312605488510992464) (lf 122606687879206) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 117108257235091) (lf 13087637532) (lf 1062939679261327396) (lf 117108257235091)) (node (lf 66524279119913) (lf 7822320290746845429784) (lf 66524279119913) (lf 66524279119913)) (node (lf 1810587) (lf 136352327729216) (lf 1810587) (lf 1810587)) (node (lf 13872496543863466033208) (lf 1062972119417978928) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1597587) (lf 3522845) (lf 6493992579054663139336) (lf 1597587)) (node (lf 123705863954585) (lf 954870335466537012) (lf 123705863954585) (lf 123705863954585)) (node (lf 8412670170696942895236) (lf 1008922871206674460) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676933) (lf 9371900858127027437632) (lf 15906676933) (lf 15906676933))) (node (node (lf 900799099506311300) (lf 3162443) (lf 1044912086343876620) (lf 900799099506311300)) (node (lf 1342130965958639626) (lf 918813493921382416) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 121509793800333) (lf 9150593953745941037086) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584194667) (lf 1071979316256817164) (lf 7584194667) (lf 7584194667))) (node (node (lf 26939175854089) (lf 3539321) (lf 801737501433020464) (lf 26939175854089)) (node (lf 7852171285) (lf 8264852997332330070040) (lf 7852171285) (lf 7852171285)) (node (lf 990909030104334484) (lf 1080962878159061044) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 111830139851395719213236274) (lf 950350791846445092) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 2080563219) (lf 131954482479132) (lf 11140726822) (lf 2080563219)) (node (lf 4362510365) (lf 1116979577059786780) (lf 4362510365) (lf 4362510365)) (node (lf 761941) (lf 139651802185806) (lf 761941) (lf 761941)) (node (lf 17114816755) (lf 127558314950712) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 13221568645) (lf 3162411) (lf 1044909887320424456) (lf 13221568645)) (node (lf 417827) (lf 1008913531800387648) (lf 417827) (lf 417827)) (node (lf 57729259986953) (lf 1116979577059868702) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257863) (lf 122605076635662) (lf 15638257863) (lf 15638257863))) (node (node (lf 7453250302387237781643) (lf 3490133) (lf 96766553096206) (lf 7453250302387237781643)) (node (lf 1062946280693907620) (lf 112159850332176) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 100949364644900102929465358) (lf 17046683688) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1080994217999302828) (lf 1044957718626762766) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 97317584773263) (lf 1597475) (lf 107762877595716) (lf 97317584773263)) (node (lf 34638307680279) (lf 954857689203769368) (lf 34638307680279) (lf 34638307680279)) (node (lf 1827015) (lf 1008922876307046484) (lf 1827015) (lf 1827015)) (node (lf 136905641320661) (lf 14966620196) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 31337759285257) (lf 1335336) (lf 1071953475720052784) (lf 31337759285257)) (node (lf 140200686117047) (lf 136350985551900) (lf 140200686117047) (lf 140200686117047)) (node (lf 2089183) (lf 9371765743541136310324) (lf 2089183) (lf 2089183)) (node (lf 140204578824383) (lf 1099000917779185732) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 9597689991) (lf 3326259) (lf 639588116658765836) (lf 9597689991)) (node (lf 10847144912192706764834) (lf 1144030866671910996) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 1044945627757707400) (lf 113260301500446) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 108807751488355205487820840) (lf 122604673761288) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 112711552835717) (lf 3162467) (lf 9002749779680795328532) (lf 112711552835717)) (node (lf 132503030833297) (lf 9150404794865009737744) (lf 132503030833297) (lf 132503030833297)) (node (lf 62128917192783) (lf 954868679756480552) (lf 62128917192783) (lf 62128917192783)) (node (lf 1144046262788374758) (lf 122605479067668) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 7748434236364146507923) (lf 878288798956634136) (lf 8781397866791225835556) (lf 7748434236364146507923)) (node (lf 1107989974220062870) (lf 7084360455804573614104) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8120901657) (lf 139650057355316) (lf 8120901657) (lf 8120901657)) (node (lf 8523800679) (lf 1004410480452206634) (lf 8523800679) (lf 8523800679))) (node (node (lf 2080612379) (lf 1597612) (lf 129749620490296) (lf 2080612379)) (node (lf 106115624206496) (lf 927840484519739420) (lf 106115624206496) (lf 106115624206496)) (node (lf 942187) (lf 7600923349557583544374) (lf 942187) (lf 942187)) (node (lf 3326211) (lf 15570985064) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1138821) (lf 3277077) (lf 6493893499862860808200) (lf 1138821)) (node (lf 86441664369572064459407374) (lf 13691805772) (lf 15838576720) (lf 86441664369572064459407374)) (node (lf 125907840344261) (lf 927851479636181020) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258181) (lf 7600977398250670227520) (lf 7047258181) (lf 7047258181))) (node (node (lf 79791760533807327459983364) (lf 3227973) (lf 7010555458514021908492) (lf 79791760533807327459983364)) (node (lf 26940786647049) (lf 1008885487810871312) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535388872717) (lf 7822284265248361283614) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449960491) (lf 122606285062156) (lf 7449960491) (lf 7449960491))) (node (node (lf 113810124955787) (lf 3359091) (lf 801730904363253796) (lf 113810124955787)) (node (lf 3825639475) (lf 927825091356753944) (lf 3825639475) (lf 3825639475)) (node (lf 1728659) (lf 1117024657037197352) (lf 1728659) (lf 1728659)) (node (lf 13577312604388730732592) (lf 14161281080) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 117110136316053) (lf 1597468) (lf 93469628776486) (lf 117110136316053)) (node (lf 66524816023577) (lf 9371954879332323426328) (lf 66524816023577) (lf 66524816023577)) (node (lf 2056403) (lf 131954818023496) (lf 2056403) (lf 2056403)) (node (lf 136905775554793) (lf 14966718512) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 1409359877) (lf 3473695) (lf 90169080578056) (lf 1409359877)) (node (lf 106113677861009) (lf 1144021519816441908) (lf 106113677861009) (lf 106113677861009)) (node (lf 98531217785703672605851654) (lf 1144037459110920220) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15369543845) (lf 9150666030031676768320) (lf 15369543845) (lf 15369543845))) (node (node (lf 1006739467) (lf 3440973) (lf 127552744914956) (lf 1006739467)) (node (lf 1053936882281627786) (lf 1080943082922639376) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1062962225558880396) (lf 1409064) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7315693645) (lf 14966423564) (lf 7315693645) (lf 7315693645))) (node (node (lf 44531361882121) (lf 3391869) (lf 1062946279820984368) (lf 44531361882121)) (node (lf 134702322458773) (lf 10200875032) (lf 134702322458773) (lf 134702322458773)) (node (lf 974937) (lf 918834391085056054) (lf 974937) (lf 974937)) (node (lf 16577880243) (lf 122606552809508) (lf 16577880243) (lf 16577880243))) (node (node (lf 3691175943) (lf 107213927727134) (lf 1044928579018293290) (lf 3691175943)) (node (lf 173727132581916) (lf 105557411561500) (lf 173727132581916) (lf 173727132581916)) (node (lf 761885) (lf 139652204838996) (lf 761885) (lf 761885)) (node (lf 2056427) (lf 134154579509304) (lf 2056427) (lf 2056427)))) (node (node (node (lf 11074183301) (lf 3309867) (lf 104462731952136) (lf 11074183301)) (node (lf 1466531) (lf 1144021520621748288) (lf 1466531) (lf 1466531)) (node (lf 57729796874249) (lf 819749700785061918) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911015) (lf 950340894362599432) (lf 16040911015) (lf 16040911015))) (node (node (lf 42333143965709) (lf 3424599) (lf 1062927584633421838) (lf 42333143965709)) (node (lf 1450033) (lf 136349106503696) (lf 1450033) (lf 1450033)) (node (lf 1071978770998051014) (lf 1080962874132037672) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 69826572574799) (lf 14161133582) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 97317584773257) (lf 107212047613968) (lf 129753110380624) (lf 97317584773257)) (node (lf 93696104730989123407855654) (lf 98966247473176) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1630359) (lf 1144037462198173792) (lf 1630359) (lf 1630359)) (node (lf 136905641205941) (lf 950367284655325222) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10330573028832560988168) (lf 107214597963816) (lf 127555160834096) (lf 10330573028832560988168)) (node (lf 17114325151) (lf 12885426204) (lf 17114325151) (lf 17114325151)) (node (lf 12986944728738600517712) (lf 8265006135112823734324) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1148555359906676926) (lf 129757338239056) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 10134610055) (lf 3227961) (lf 7231790286609372577804) (lf 10134610055)) (node (lf 100066766635142) (lf 684626310076760080) (lf 100066766635142) (lf 100066766635142)) (node (lf 5302231115) (lf 136350046027806) (lf 5302231115) (lf 5302231115)) (node (lf 136904835915977) (lf 116007604191240) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 918828891648401546) (lf 3309923) (lf 9002812830075578630164) (lf 918828891648401546)) (node (lf 131954281685136) (lf 7600923328666862616592) (lf 131954281685136) (lf 131954281685136)) (node (lf 62127843418185) (lf 1144019866924613672) (lf 62127843418185) (lf 62127843418185)) (node (lf 1144045712696983758) (lf 1004410478975811604) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 46731190509587) (lf 94568201084952) (lf 8560081973902582349860) (lf 46731190509587)) (node (lf 31339772813337) (lf 7822239225953552613400) (lf 31339772813337) (lf 31339772813337)) (node (lf 778315) (lf 113261912113206) (lf 778315) (lf 778315)) (node (lf 16712130791) (lf 14161362986) (lf 16712130791) (lf 16712130791))) (node (node (lf 2080595979) (lf 123158389948512) (lf 15570108472) (lf 2080595979)) (node (lf 565315) (lf 1144013269854748700) (lf 565315) (lf 565315)) (node (lf 1990885) (lf 9150449851752004452406) (lf 1990885) (lf 1990885)) (node (lf 3211529) (lf 1099008065611399276) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138823) (lf 3408153) (lf 81372987424776) (lf 1138823)) (node (lf 105014031999119) (lf 14228676692) (lf 129757942218856) (lf 105014031999119)) (node (lf 125907571875973) (lf 927853678659469340) (lf 125907571875973) (lf 125907571875973)) (node (lf 7852564549) (lf 9150503900445091135552) (lf 7852564549) (lf 7852564549))) (node (node (lf 110510650499207) (lf 3211591) (lf 76971183112204) (lf 110510650499207)) (node (lf 57727112224777) (lf 774706006990241808) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344827939109294114947140) (lf 8855337962174994251806) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726059) (lf 116007872430092) (lf 15906726059) (lf 15906726059))) (node (node (lf 927820697673220230) (lf 3277173) (lf 11007164452) (lf 927820697673220230)) (node (lf 64324987412501) (lf 1143997876691763224) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762974726248130400632900) (lf 13423181896) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507057856689) (lf 14966587472) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 954862087250813074) (lf 107215269134364) (lf 96768163708966) (lf 954862087250813074)) (node (lf 12819194011) (lf 810734797835190300) (lf 12819194011) (lf 12819194011)) (node (lf 2056347) (lf 116561923440716) (lf 2056347) (lf 2056347)) (node (lf 16712122600) (lf 1062965522482430002) (lf 16712122600) (lf 16712122600)))) (node (node (node (lf 2483134469) (lf 3195173) (lf 8781397851398063046664) (lf 2483134469)) (node (lf 864779649745617040) (lf 918841538581725238) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 15503843527) (lf 810734797835272222) (lf 15503843527) (lf 15503843527)) (node (lf 7047274567) (lf 8855446071655795523656) (lf 7047274567) (lf 7047274567))) (node (node (lf 9597722763) (lf 3408207) (lf 792721504877281294) (lf 9597722763)) (node (lf 95119232770189) (lf 900814493138354192) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695823) (lf 12885426216) (lf 1695823) (lf 1695823)) (node (lf 132507057823949) (lf 950349690858405902) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10035389090457605750796) (lf 3359103) (lf 1098976176351641650) (lf 10035389090457605750796)) (node (lf 1098977826827436180) (lf 1008889885857480728) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 778263) (lf 1144014372453990454) (lf 778263) (lf 778263)) (node (lf 7852679253) (lf 1004410480049553444) (lf 7852679253) (lf 7852679253))) (node (node (lf 12282175639) (lf 878301993499017246) (lf 1062946276330897456) (lf 12282175639)) (node (lf 69823350956063) (lf 123151745089564) (lf 69823350956063) (lf 69823350956063)) (node (lf 123160135106764) (lf 136355548954736) (lf 123160135106764) (lf 123160135106764)) (node (lf 958557) (lf 1062972120357503038) (lf 958557) (lf 958557)))) (node (node (node (lf 1105927) (lf 3244337) (lf 1071931485487497224) (lf 1105927)) (node (lf 10773348921001831055364) (lf 1144024269602144328) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 99135754527527676485877768) (lf 1080958479173025822) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1908841) (lf 950349690455752712) (lf 1908841) (lf 1908841))) (node (node (lf 9887797112474035109892) (lf 3318163) (lf 792721505279934484) (lf 9887797112474035109892)) (node (lf 62126769446929) (lf 7379508356586416799760) (lf 62126769446929) (lf 62126769446929)) (node (lf 8781650092016033906830) (lf 927841584031383592) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203907735787) (lf 950349691261059092) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 792721505079378056) (lf 878301992559493136) (lf 1071986464424575084) (lf 792721505079378056)) (node (lf 105015642841255) (lf 112160387203096) (lf 105015642841255) (lf 105015642841255)) (node (lf 5973385289) (lf 105565196386356) (lf 5973385289) (lf 5973385289)) (node (lf 1117027414004498612) (lf 1044957720237375526) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 88520954929289) (lf 112163272884264) (lf 11945836594) (lf 88520954929289)) (node (lf 4362592313) (lf 14227767324) (lf 4362592313) (lf 4362592313)) (node (lf 15101313244) (lf 8855337974269622157364) (lf 15101313244) (lf 15101313244)) (node (lf 3187075) (lf 680016) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13356032135) (lf 3277117) (lf 87970325921804) (lf 13356032135)) (node (lf 1035927981061849222) (lf 6715299469142098378768) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99740291179273090748661770) (lf 9150395795362336374814) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136905372803273) (lf 1062972116733624328) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 17043571204107) (lf 3309929) (lf 1098959680723943444) (lf 17043571204107)) (node (lf 11289920812058490978322) (lf 7822320286348798918672) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 62127843418129) (lf 1008916274136809512) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129856946225) (lf 1062965520469164052) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 46732801155093) (lf 900827138058944536) (lf 97867541135396) (lf 46732801155093)) (node (lf 66524816023607) (lf 7379562404179991855128) (lf 66524816023607) (lf 66524816023607)) (node (lf 1007691) (lf 136351656640566) (lf 1007691) (lf 1007691)) (node (lf 17114783975) (lf 116010288349232) (lf 17114783975) (lf 17114783975))) (node (node (lf 1269907) (lf 12080930868) (lf 107764890763326) (lf 1269907)) (node (lf 1630403) (lf 954863182198259740) (lf 1630403) (lf 1630403)) (node (lf 1990887) (lf 9150485880549023481910) (lf 1990887) (lf 1990887)) (node (lf 3195149) (lf 15972810835) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1204363) (lf 3522841) (lf 87970057486344) (lf 1204363)) (node (lf 8191210140627843072142) (lf 17047249022) (lf 134156257230956) (lf 8191210140627843072142)) (node (lf 125908377182341) (lf 954876376337989660) (lf 125908377182341) (lf 125908377182341)) (node (lf 16443580645) (lf 9371873836529263165504) (lf 16443580645) (lf 16443580645))) (node (node (lf 110511187370117) (lf 3408201) (lf 855760900383555596) (lf 110511187370117)) (node (lf 57728185999369) (lf 9664004112) (lf 57728185999369) (lf 57728185999369)) (node (lf 100344827939109294114897932) (lf 8855392005370522796062) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846250155) (lf 1044951121422778380) (lf 16846250155) (lf 16846250155))) (node (node (lf 1187857) (lf 3424633) (lf 11141382182) (lf 1187857)) (node (lf 31339638464533) (lf 6641539518842936737816) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510330671253) (lf 16644407416) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507124990128) (lf 130856850292846) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1677910035) (lf 112163272884252) (lf 11140530214) (lf 1677910035)) (node (lf 137451705614490) (lf 927828389891653660) (lf 137451705614490) (lf 137451705614490)) (node (lf 6510321741) (lf 139651667968076) (lf 6510321741) (lf 6510321741)) (node (lf 1007731) (lf 5570691128) (lf 1007731) (lf 1007731)))) (node (node (node (lf 4630814725) (lf 3162407) (lf 792708306576998408) (lf 4630814725)) (node (lf 1008911880453030032) (lf 900827140743299136) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1646665) (lf 927828389891735582) (lf 1646665) (lf 1646665)) (node (lf 7449927719) (lf 9150666041026793046100) (lf 7449927719) (lf 7449927719))) (node (node (lf 10403045515) (lf 3375445) (lf 90169483231246) (lf 10403045515)) (node (lf 130304007577765) (lf 98965710602256) (lf 130304007577765) (lf 130304007577765)) (node (lf 61028197556239) (lf 14227767336) (lf 61028197556239) (lf 61028197556239)) (node (lf 1080994218402152652) (lf 116008006647822) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 88520417992845) (lf 3473791) (lf 130852622024760) (lf 88520417992845)) (node (lf 31339772796967) (lf 11543969816) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038938879508502) (lf 954875282731991116) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 66528305913909) (lf 1044957720103157796) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12282224791) (lf 954870333990141982) (lf 104465416306736) (lf 12282224791)) (node (lf 12953575607) (lf 1409052) (lf 12953575607) (lf 12953575607)) (node (lf 1040479) (lf 7822239241346715402292) (lf 1040479) (lf 1040479)) (node (lf 14093884496544902529118) (lf 116011630723140) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 2617368583) (lf 3195187) (lf 130851011411976) (lf 2617368583)) (node (lf 1026919682631049378) (lf 1080976073842098252) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 128106595147913) (lf 100066161770526) (lf 128106595147913) (lf 128106595147913)) (node (lf 66528037642313) (lf 1004396184519131144) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 112711552835723) (lf 3473761) (lf 1098966279941685268) (lf 112711552835723)) (node (lf 1369155863667154960) (lf 9371756716550672252944) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 44535523155985) (lf 1144014369366392872) (lf 44535523155985) (lf 44535523155985)) (node (lf 140203907735759) (lf 950356288330924052) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 3422740499) (lf 1008913528579162128) (lf 6494001601647080685604) (lf 3422740499)) (node (lf 855784546461073558) (lf 131951596797976) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8120967257) (lf 116560312827956) (lf 8120967257) (lf 8120967257)) (node (lf 2023543) (lf 1098994318696153126) (lf 2023543) (lf 2023543))) (node (node (lf 84122707067016) (lf 139651063988264) (lf 12751192120) (lf 84122707067016)) (node (lf 106115691323553) (lf 17046683676) (lf 106115691323553) (lf 106115691323553)) (node (lf 843877) (lf 9150666023434607001652) (lf 843877) (lf 843877)) (node (lf 3260675) (lf 1062977070374420584) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13745036271621) (lf 3244351) (lf 1071944681640542220) (lf 13745036271621)) (node (lf 57727112241189) (lf 79167521783824) (lf 57727112241189) (lf 57727112241189)) (node (lf 15772278987) (lf 7527091324072197799966) (lf 15772278987) (lf 15772278987)) (node (lf 1117020816129425608) (lf 1099000913752653832) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 43432789794823) (lf 3244397) (lf 9002893894868871446548) (lf 43432789794823)) (node (lf 12148170899) (lf 83565568294936) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192721) (lf 1117004865827602472) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129722695761) (lf 14161182740) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 83418980840616371656237074) (lf 1080971123154092056) (lf 1098968476816965668) (lf 83418980840616371656237074)) (node (lf 35737953542185) (lf 8265006119719660945432) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827037) (lf 113262583201856) (lf 1827037) (lf 1827037)) (node (lf 2039929) (lf 1004410480854859824) (lf 2039929) (lf 2039929))) (node (node (lf 1946329101) (lf 12214362166) (lf 1062957271447371844) (lf 1946329101)) (node (lf 55530505183301) (lf 900825483422728220) (lf 55530505183301) (lf 55530505183301)) (node (lf 1925315) (lf 9371954895824997842998) (lf 1925315) (lf 1925315)) (node (lf 3375377) (lf 16376389748) (lf 3375377) (lf 3375377)))))))
set_option maxRecDepth 524288 in
private def p36844 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x824419c88b106517662d985d8a6ff0c948bb486b924221aa9bec5a30ac24ce40e6937b91ba4de64908818a6ef1d0c99453758ede1dac303532592724c9291dd23b267939260678565010e10b472481cf0a7e205449c88caa62b4c5449b4915923224529b9c6df099d4d4e9a98828a6e31ea43d38606a6df14343d387308a571424295536d8b8e1eac1e787d2a6d7043426853698a1216d429453678a1214a29b2c40d0a494d8e2848524a6c3238c470523fa47e07329afc1bd015b10d42a940ab81560034056531f8ce24c7a9aec7490e9e181a9adc7970c3e1d6a9acc2f907354d5e17c839ea6ab1b5c36d8606a6a316fc9a8535392722362992c5bf26494d462e888d912724c96414893726494d3e0f9810504314ca62ad850326514d3633b8796a6574cac460534b8f3a48bc99e934991b24d1e49c8936a68b048410053438ee206fc9a0c2f906c54cfe2df8769076a1f02998c17b26614cf62df876907721f0299dc3cb037e48d299cc5610ba14cde2188468a66b24c4497533388b2230444fc931113d230e49088c2a66316a4997c5030aaa146c996d25f245d4cae498893aa653146c0e69327918224c440b5325841214f43e053238f561db4990c5c707861f32927d24f125d4c7e3b685c70cd6181c3d486d70f954c760db81dc9063238c418531b87620822411c93110454c6647088e312494c5e414931592722212989c1b70ef20d8a988c1b324691b1e2e186c6a61f1db4986c7510f254c2e0f9821a84af00fc12b53098b6a10342935307871e159c0e7530589024912981c0bb25054c0632986510aa54bfe34e86e6a5fb1eac97dc7790f9909d6125865304e94be649292f791c6207297ac61d0cf54bce30f867aa5e3188422d867ea58b192496240f38c9e1b9a077c0ef001e03ca25ac64f0d3a12d413b52ef8e2e1874324867aa5db1db43ca52e18c561d5a424c69105950a9e34782a690831924953483f80be090441f82690bbe179412a92e1054d20fe120883f108224a44958835109209542f082a6a5d7044c974c06f0aa521de4828876a5cf190c37342a7816a0a9a972c5b10a514b8e06082ae88170fbc24a840aa5c3211c41a52df801a044a449c8d711254b762538598a5b7191430352d9886a00a296bc0b101ad4b561f7851508114b4e34782a4a5a3090430c832504a94b3e057812301a14b3637886bea5971bc433d52c98c3e19f213ac07704e9498e028926291eb246447a52c783f207dc01452c580e209da961c24507b221c23fbc92b0fed4b062fe86e68fab1f5400552bf83fe2efa95ec12305b14aee0fb839e8fb31f6400552b98c521b0210bc21702254ade37d8666a56b246447f442987ea12a421452b3894a12842cc485d9252217240fc1cf0fdb1fb440f52b18b2612c2957c3f508514ab6321867ca557190c33d49179122241448b52a5a54a23f2954c2d5196d23c6345824511e14a9e0388272a54b24ac42a52a38bd2210449588e8a54313342a95281925220fa478c0b1092a4a0415448438492014c31782628fbb1f7442147e98bd21fa4478529f87ee01cc266864d08794a7635f86930d2a166294dc83f1252214a94cc607005209b430380290ef607041b3529792562122947c249252e09842f585ed251d4a5e006800f04e617d415752958d2e0aba431c15d05e51f863f0886290e307fc05883af0546211c4385293908e1fd2948c3f500a618bc212481187ea014c31784268fcb1f9440848479252211a42fc8411256217a947c273096b005c15744af896a160c25747fb91ae1fea3ebc03503fe0fd4058824502ba0aa442387d70fea202c06b8181090a1444214528d9232223a945c24900a618bc130528991fe20e648c8838a50f185401d825891d71f7447585e8a50b0304941c69d055d4a063588847125223ea363c5b10bb11b0e36185ed0d8d49fe122805f04d1046e49c88288233046400b811aa4fb0e341bb838f166149ee1bd839116d949e61eb91f895f32b743a18af8a4ef13bc32f92069a77016c31c8268996332c43318d3a9933030c2cc4c978c9e1a443774c3b8ec21e2c1ee891f1242221a341c683187632643308c96a4eb242c45146838d06311c32f8c448d07198c3328ca88d031a0c2f58680a4e7170c938c5090aa549be14282792055176e2e185daa493170c92452478b8a491a22dc45b0aa549b634e86e88d3f1a7c157526b874649a63d787ad0c0d499e91c822124cb07cc014526387ea148c3158428a4c31a6c34c8598a4bf236c92ec9311181496e0f980c6a4b316a428c92578402495646189211049494e2d182010b9e4946411924f9262236a45dc46f09311fae3f588baa49b170c92285830bad14de29e85370f81492e2e28431249311e4268524788621352922c4310b861342921c7ab0f9d49062e185b30bad1bb6818903b05124102375c6ed0bea1baa91fc8291272205291ec7c1247720c44718940873b1a842cc439b873a165c1cd5239837207c411052378b82079c918523583ea086a516c3ef09f213cc2034a2b945a28ac30352338ace0df43c35231876648aa917c5bb0aaa16742e8522da45e48b46f7836f1ba548be5c18b7306d62da2916c38106ea3712915c1ad041148a62dd84ff0ac2175205ec5610b9902e605c80bd0b310a9612282a4a44f059418552258482095a911c04901d5) (ReplayFast.packedGroup 6 0x225e4548476885f22642174809912e10ba403c89b085d058640381608fcf20240b0400b8fce002a3efc7df00151f6e3ed800a84d7090c13545cd8b761732a37c1ad04131704104546d8ac2173e2dd85cea6cb16d49b2546b8366086a3e2c5bf0f8948ce3b19232a4631704918530b8b924c2aa34c2350bb54c462e49310a58b092c96242a7848a0a9a971c24d25c54a9e12592a6a607093498154678c9e49b234fc24d0d3d490e2e3924284c70924131442187ea1082213c3f5084d1cc6286873082cf143c0b3425f8492097a130c24904c109de125827684e7092c1394271849609c2137c24b04dd149e284852689070fe4241442387ea108a212c3f5084913462e284d08bbb170c2ee443d87ee10f2157c24d055d134e2e284d2899f171426744d58b8a135226bc5c509ad1f4e2e387d28f97171c3e547cf8b8e1f3a185c24f0615489e1279226a8cb06dc0f0421f8b92087a10cc5c9043148d62e492348437172410d421d8b9208723e6c5c70f991f462e387d0a7bf0f2c9ef536f8ee64dba420c24b10814a3e158928ea473172491c42218b920882a31c6ad23e151861d8942ca8bf10cc2a9545d89e61ab4907545b840e15e42625459834a02f62b085bb039e4dec05e545788f212c240fc81f11c9515633b8790a8a74eec3c354518c3e1d54a27c5f70cf514963328524a89b17142188552a8971ccc3ca544983ba07840c393c0a69f17249a7544788be154aa22c3cb037e0d8aa21c379034a4ca29f7c5151f1117662e185d8a70716ec1bc93eea56b0b54386488fa56a223a99cc1e7247522ce47188b2918f231c49a489f885a22ec229889f1159248e311867c91c306dc0ef48a38eda1e4c3cb8749263d20662dd933911c223744718921124a2064a0c481d8b764e0a292c5090116159c1c889230a7a14e40e7881b103a242c47188a3124a11543c683fb0e6614923c4d3c30f115106082810900514f2e2b385af279550662b3839101161994a0c543f88d6119430f86470cf550f60d9939e8ba316ec2e8543b8142076c2a78468a8730dec3b18786924714242b383910cca50dc3c5853b1246249448588e31146207422a81c907f605a429354378ace0e440458665286b073c97c878aa867089c99d543185f20cc2a17c18f263950b62e081a10411504e2709412a85713e43865429a62a0f72a13c16926cd50960b481dc91432484450488ba6f60722413c88b104d2ade0458ab6a83350640e74937927216fc49b87c090c324644305423a6321e2a9a8d3510a6214bc91e54218ee21e5a9b5c5c908624daaa0fc37b283b1d8c3c552fb8b920f4497d489d916a2272a0dc137053204d2071c0e3005114662818518a62f170498b54198a7a1e2aa0bc661239d34e633086651a71505633191cea82710b422b53db8b5a4f6aa08c24906654f963b6879290530edc3b0838d0b8206842b393e510511f8e00588d70fc54c4e1e69312a81f168c0f393818b824e02a06c1f925070934941540b8342073298dc5c1263550260fc847d0b314c6e3af853d26360d8aa03c38d2285501604281cea8072af40678d44a8032ad40678d2ea7ff0be4199522b8b820ee491553c98b8e4f229fec29f205d4fee28181690a354dce2189372a52b11942a781da918f238c46348059116201245ac9391169074612692948393074429881c8a7f313a42d185bb08de4fd43ff88031272242c45a88df098a14b42e753f78a0615640bd873f0b52146a9b2c50926c94fd606784df026d4c262849308a7e719942b18089085a139422b4909921624229f8c5510f254fbe0d2937ca7db19843c5531385f24c4a20ec41d00a94fae2e3876d0f994a163bc928526d94fa644283dca74f156c9d353e783661724111821903c2077408293e68ddb465414f86eca7cf06149e053e59272221448d881507ba1e2c14e81ce925f06941a9828b039d14a6284852886c30d8449752858f560f340fa928527bd48f62df923ca7ab159c9ea53e3a7861e1a9e5c50302ea4f2a9f0c191031200a29efc5c9037e07d411053dd8a9e15341b153db819e08029ecc4790b314f5e3c3832703994e862dd85a10f3a4e82414c829126e08242bd87c09183169c46053d5839a4be43c352fd877e170c97e4361926224721afc35f0aa20d82460c79d0ec2140c2ac873b11814f4e2d4817527a306849945391a7221e0a91ed23d04114f3e2c28587073d4f3628193cb8e76146a99dc5c926754f261e692fca62f082498b83dca78f0f349a053c581420782460c51b1182231c49888e3123a24ec49a87830f7e1bcc3dc53c3a4ba24729e0c09b012a00a29dfc2e907d521a649c8868a77b24743c353bba68e246a9dcc42d119724e4465853ea76f1dcc3bb8606a76b15ec99e45d78b86175a9d9c311222122264458888a76324fc45cc90b11714ebe0ba93ad8e764ca29d5c6ad019e12729d4c087039d4e9e0ba81cca47717041dc923aa74b033c83e53a38abe168c2e853a18f824d242e85285a50a0e829cfc5c9079e48d2294c18f0a514e762b1939b8cbe1e2a9ccc2f9066917362ae84f90b994e5e2868598a72b192433e53938dd63c7a9c8c53908ad4e3e3b88792a71b1e7499e538b8a76072a9c4c08703954e162e49384a4771e7491d922aa70f157427d85cea70b0f0491a53838b464ce2972c50925c94e0699c81a111ca)) (q (ReplayFast.packedGroup 6 0xe6aac5c8cd1126101aac4c2f92b0f1eac1cf55858f3a1d843dc87830de61efaac1c3910cc21e32a92c0fb2a4a131aac0c0fb026955fe07d82069a8f0a3c8dd4b47aafe2d1c2b08d46aaff156c2aa8b48aafb021492c557b8dc61b84303557987fa05ec487557783e6043c10c522b83ce48aaabac1e7041110f621e8552aae70ff4902557181f652faab7c5a51176528c28b48b391662502ab6c5172ad74f0c3c1552baa56081aab4d3f50dee1272ab3c5f70ead55963158420aac71ab485849279066249a928d2510ba11cae3958756aac30dc43c3555f8862133aa24d34f289155762da93690a4e1ccc1fd880aaab715dc24e5559a6c2174aaabc46f112d55563b58730aaa7013421155518aa20772aa7c595096155362169470aa9716742aa84ed07fa5282aa4c10b00515296a52851aaa8f109c31384b0aa8b01c413b55438cca507a9c8c0890cca4e42aa0c76d0f2d54fe09f84d0aa7b4d4c2e7553b8eda1f2aa9cc3070e6154de2a781deaa6b1da4a4d48839106002aa99c19d040d54c631792aeaa5f22e446f552d83660782a95c53b098954a626d9470aa4f1b3c26484c70a7654962bc8206aa4753d440b552190460802a7ac0cf29e9547e0d2837d274d54761fd8498aa37190c374533387fa16949998518aa334f8c28d55178d921efa463c8c70f714ec626193b10f7d54562a8821aa8e751cc28d538b9142114a22cc45908ae14549c55513893a15dc3dc55118b4e05dc3a1851aa9ab53549d3550f80ce0292a7dc79d0ec253eaa86c0ef2a0f1ab4a83550b879e54263d587ccaa0f033c8585505917220ba056c06f0159540e3ce94b4aa0305dc99453fb8e664feaa7fc79d0f7d53f61c481cd0a7a1e1aa7dc6cf0f7d53e62a68796a9ef011c02084aea9eb16b441188ad040215e424c54f3a7ee1cfc9f142fd8eea0bf439854f18aee1efaa77c57b0f8153b620a8464a9d720549dac11b268e4ed491554e98c0e539e23f86d9099d53960fa82f927be0e7c1cd87af25c5538e343860b0cd21ac4479c8e711e5538645c84c6a9bf52ec90054dd8f3a1d843df54db88861e0a99ed33d277648caa6cc50308d211ac21583fb1132497428b52f9a9864be4a0e54d783ea0882a6ac7ed1285534e2fb8754a92306eca48528381824a0aa68d4c325f248caa67c6ab0f7152d61dc94b5267953363b087c0a84f1ccca1354cba4c2132c241541d86fa5072a64c43109a1531e1fe94b0a98b11f425654c3834a0df40e754c18ec24e82a5fc42d098952f633388a911e552ee0238422a97311ec2cc54b78a9e1342490c1c1124152d64a08831041952a6a5488bea4af16bc0ba9257279552ce0d081e7040d52c62ce873b245e52be92f8516a95b168c2e881e729572364a54c11b040d529e28c94a5a4ba236c2e854a391622312a50c51924ba236c2e747eb8fd62432a4ad4950fa5527e0dc8028a93b1d84a4dc79d0f8152660fa8218a92f1ab438554958d921322a49c6570f29524617d8166a91f18ac212548da786145a3aec479099d1d663ae85ef0eb14ef62ad873b0b4e146c994925d0a7a4ef2a45c7630ab6140c39d85a72466246c48e88cb24ba111428b548988de1312a43c579098952162ce873b0b9e497c28d54838372059aa40d2610dd151fe9488338a6bf16b40ba93a707fa4d7aa3ec7e3119951ee3bc87cca8f3111c46554778ace05d49e59473a64e072a405d4730f051f563ea880aa8eb1cec91954738a721142a38c46f0985516e17c835ea8b315343ca53a387624e829c3d28701a54df623c84d0a6bf4c9c28c532f8c421082943c7db0ff149ee3b8879482db00bc0b680910fb21fba937c43108c5499e033806d09a149661bc9458a4a71ccc3dc4d3b8086011c2934939838224c60368552925f10649b1492b8e6605a429549298b62175a490c1bb0051247e1bc892e8faf0c4c3eb49198b7a516a489c5bb26f921c6122887092231724933490f8a064962485c5bb24a524162ce932e920716ec9c342578c36095a47ec5bb274523e62e4935e8817184c20544b5849a12d2477c38d24f523b6141926e90c7091c43148e9851634ea471c241250d082e2e0820a84cb090c13245d58b76175217ac24705e90bde12382f685e7091c1794269848609a2133c24304cd0a8e12282a285530914154440787de101a204c3ef08110956120825484b3090412c44c58b7a131228dc5030a35145e28185168ba716ec2e947c18b7e1f02107c5c1041d081e2e08206841b170410647c38b7e1f0a3dfc5bf0f7d13262de84c8898716f426144c78b7a131a129c24104a5229647188a48fb724643ed480d923220323f8c9190fe121be48c886e915324ac45447d992561f62439c92b10e520de495883691cf24ac47e48b1921622c2401c90b10051c9e49087268a7f248429f48d39242247a468c93111a1226e498889a8fcf24c43f348ad926222b2453c93911a5225e49c88a682c324e40b048839106225a403c883100d235e44188f8912b220c44a442f91ae10ba3f9c8d70fe5203e482880e919f24a44674477925211da3eac9290fa92356494890290f724a443d47fd92521ff2393c9130e4d234e487872691a3244439345e991da17a2467c8e70bd1233647785e8915323a42f4457d91aa15f2453c8d10af9226e469857c8a7f233c29f4899919a14fa23bc8a708ed) (q (ReplayFast.packedGroup 6 0x25ac99449ad8e7627ca412d24101de20946278a9718a6033c3cc8677195e02ac1bc8085200d0cf61dc8d12833f067c19e8d1f271e1ccc4f88c5b135a26bc4f449f1904e2af219ec19f168a067c5a18a72833f0cf468f819f18ae1ccc4f88c5b135a26bc45149f1904e27c20cfc1750b52067c6278d271899067e0ba85a903424c8c0cf433d82ea0cf2699d257189d315e2ad879924824f9433b8d4518b634dc6578d3d03420de49af4ab9845a08d455c8c57104e1ccc0f38b431aa24e3c9f28d332476354a942c7712699497e49b88d89a9f497c9fb419b872202140e44197833600440cb4d2d85d21972694c391195d34961e083e298ab13d4067890a968f05d44894895977e01f468a8895167d2d0639d8786912b2d1c44a8c54914f19dc2314895968e2d0469488a711292d065a38b411a5a225644a83ad1a4922561df88951a9708e469ac2e907c534b65a38b410ee205d42d4922f11b6497428d87330f252d065a08d1c9a4f06943a195be968305d42d4922f1a6a236c46e8b4124ba22849bc851b0e661e6432b8677195e4e0c55a8d2d09f6021422c4c5582ea16a46a58c55245e0eb446d8d2724ba146c3998d4f2b8a34ca453d22f1a6a229a92bc1a506fa4eb20cfc19f26ee34aa6a6d46107c534d61018d351a630ba411c4c559a6235425a0c2291682315269ad5af281d229e45388da9a632d346a54d299a3e1e846988b4da45e497c9e54b4b82ea4ef203ec07d1a352d2618382f90eb527a63bc83c70f9a1e9c9ad407d9a2a2efc03e89e9046a1bc45a448278342079c2ad81750b5251cc28d88bf1192046c4139345040d2d261df82ed07c52d1697e8c5a957b27c455d4a73a5fa2af24f4c23513d2490453986f10d8654345a249f1a6462af24f4c175045a08d44f4833d93e22d0c19e8c4e968706840f39257279651dc09094a893e31dfc4b593bc93d308b411a89f113d127ce99c8d3493e320949208a970de21b0c077950718a520962ad81750b52079c0d089f113e60804a06882493e7079c91d9241280127c691d8ab493d308d437889e91576490436180ef2a0e350a4f4c6f126464904361940301de558c6a2496f809603a24b6c0c1005125ae55a837d157519761df83e2833f34ac1b78d3682c318743cc407d968e2efc0b0819f0cba346a005c7e900fa002a32ecd150cba25ac5a48c551a9a05d4453873b123a205ca7e88951a4925ae68a922f11b2236c46e934711a64cd42d488a712da2c6c5a5873b2b0a4a145a648a7a4ba4f2ca888c591a5222561e294e48cbb19745a48d311a9a1e860ba833c8cbb48bc46e88d311b64cd492e88ad11b24d1c2d48503112a25ac4b78b1b16962d0c114873b296256143b18a730a362d343c184ff02f20f243d5865f0cba19640fa839f05e2229c2bb879f0f42233c44689e8914f1ee445386ad0d4e562a44ad22f11be242446e937911b6497445688d90b7616a428181752796146c28c8c5913e227cc69a87370e8208a40d28abb039613fc03f808700fa225448580cf025a1ed43d884070e161c3c44b888d0d1a18d446748958af207a40f5800b112a27a69d58406833f346c0cf8b3e91531ab424e419f82c22d1c5df819f1a3a345440e88db11524974a888771078a06fc1b182f91a2122a62d4817524ba146c39995112b8a31320cfc161168e2efc68e8d151682345499185a902ea207446d925d0a361cdc28c861707de208c46c93470b76140c454820100721ec444b80b31a9e27a455a8d372b8614f40cf81a30f7e1f8c36686cb11995736467888c915316a40ba881d11b6497428d87370a32185c1f788d9268e15ec6a789e9156a34dcae1853d27421efc36686cb115221f41dd55c382ea207446e940da6f2072c0428cae9a9f05d4ae14b4182ea08a4ae18c4e82c32d1c5df82030472353c68d811f1a2a16a40b08b4916960eb439d922f1682236446d88dd268e4cd44699585169a0f0c3d5938716860be4a065387a87232ba0b0c161270e3472ae3c2f90f565036ac48779073650343e95387834205d42d481e70b821bc4a07881d12260ec446c88db1046497428d8519063a0fec39981750b520804064850327961ec4694889705f211b4245839b279e0ccc6a184b325731a5c95c416182ea05846988d4d067b0df49de4161834205d42d481e70b82503c40e891311b2236c46e811b104649749bc82070402146c28c81cb015e00cc02c83ef02ea16a428193cb0f6227c469a8897067a122c0b093869a9f346c5df8b47167e34546a78771077e571c1d68d252b970be43cb835f06c6572632481c104e5571e0ba85a9075a207446d925d0a361ccc68895c58ee20be43ca83350666013c31182609a9f34549918d4f2672344a6a7c1751a9e34dcae1d383195d5706a8284c8ab7f0dbc99455bd8b06175aaddc36f039950161c89404ab7302ec15755b7a76a2362adac047255d56ce1fc8598ab6318b43aa55af87620f8aad6d361245d51d6a3a95aba63248baad4c0890271569e0ce8362ab4b0fec25655a391ca201409c55a18b3a173aacfc6df099d566e9a9922ea6b71de4acd935b27c9567639d94d0ab371dc49f283c70f2e1f343e8874f0c864dc2accc5510441565e043865f25f11ea63e687d127ca1e5c3d487a72b2b190c30f8606ab271d843c34807900e002aac8c6252b1f1a44303558da51e) (ReplayFast.packedGroup 6 0x190c11c867b038a1dfc1c94f1d8b86172478e823aacc30f647de4f1d8b1616242a581df1e130ca41d14e8f8b8a170c5568aa909b62a9a4f9c9f305b10a9674782b705860af47848f1d1e1a3c441ed82a51e3e3c3478883db2cc10a9634586f705495986345965f054b0b6c42988470549597e2e285c72cbb1bc43754fa78c9e4a9a7c1c03704a53cfe2e285c9018201c408e434f869e3e9c7bc82911e5d0d3e1a78f83052a3caa1a7c28d05363cfa1a6c34f0a7a0d32b2dc3330a460cc2b2cc07700e21342971c697056a4b8a912c615244a595e94486b0a44b00dc91249f393e60aa2b2ac05f0c724a6e16e929b04d1177e2ef85e50d61594e11885d8aca310b427084c4ac9f08cc0ee564d8e5a0c2aaf8c041027a57c2b25c6910d7d0c7e8709117063e450ab10c06903aa5882b24c6dd086e133ab23c5b508f21adc20c84aaac8b10ac36484d6ac8711843108047084d58be0c793692c5e14aaac0c4df2b01495628d925527b5590630e86250f2158fe2ae84e10b9d58f60b180bf005158ee2ae85d4ac7301c4af2563789ce1b3cb1a87bf0a5e14e42e7952f098558d649f894111724d84261852d0b9d58ce04d818d03b558c62ae84f91a5158be3b881b72c5b1e540ef962b808e1884230842499ef198432f8cf681e30adc02580f0ac5305242565627ac4e0db41b78b3aac4f2da41bc8cd0ac4b0b9415795ceac4705d49c1502bac4645e48b282872055588eb11827b052640d2b11d04704fa4662b04c90911bd40c621f8678999f0934127839a999b333c32f8ccca04f409c1488285053a4092813d027052e09fc8185027ac12409a96fd2df01d5354656680cf1b3534e6810911d04fa444a658ccaf1a7232c46a85621808602a2b0fc3d505c608bc03e561d82821342b0dc00d00320652b0cc01b003a4edab0bc62904c1585640288e4ac27089410d4dc39b8a33243308dc2ac23033c09d560f86f6581ab06c2e307c5097e316825eaa7b048c098953d040d2d0e5a1878aac170a5c14e96098516457ab03c55f0cc2508c2e840e98172499407447898e7e1e22b02c049033155163279544ac0719143be560180a200a2affc55f0ba157f626395fb8ad2173aafcc59f0b9d57de2cf84f30b9d57d6088810f005157ce02695f1816e03aaaf7c0bb01d557b62b084fb010e17549bd94c2abd7013c0298526abd317e42ff86e8abcf17b437455e584ee1ddc32787d2957706b43b1855f07722aecaf1d5b70ba11f56017942d041a15d40f381ef03da016429f818107e21f52a13c8d326f2509a54bd36526121ccc0b48a96abc334f446d45718ae21312a90d5211055577e2b381ccab2f159cacb54278ace509c91955dd8aee130aa13d4270399576e9a387be916711bc367849d11661efa54bc763152d57663128756aba34d8cae89366abaf07d411c55d58eae18ac29355d3a6ce4d8c0b295d180a2064aae7c5850b0e0e829ddc79d0f0e4eec3df55cd819e13c409a5239a472573411089110b2a10e426855cd8a9e06f42689441890200a2932c049009a149a10ec65f243106e60dc94410372087c10e81bd24c922a605b8116885f13dc454405d8ae211bc23888cb119a017421755c5893a127c23895cd0811570e2b085d0ab831ed424e55bfa39204b485653218f564c82addc22907820f9aacdc5930955562e1e081f5073d558e0fa821caa33153c2335515ab3651baa86d23326322072403c43902161342221c4430c6e201a9ebc5d111ba234c9bc93d6aa0f1da49d041b983e206e410d54fd8e862412a52c59d2949520e0f89482a9e70f0410e48f78cd202443f988f6935f06944d754e583e21662a54c1a51225527e02080eaa8c311bc2635453819e0ff483754438e664f52a06c55929e54ca60bb9328a80707dc1855401837a527a91fc1750ab6079c91f53e38ab2158c5c353d1834a06845cc53b98ec61d845fe53ad8bb6161c2c283c92a2a0f243e6537f8b7a4ee299ec73b26791e262ac87890a354dde0f3942ca6b7159c04394c2a68b01ec232533da7c6145a107d5c1041d4cce2d393d0a653169c994523f835a48fca3752978ec62ad292fc8390ff12e262af8b88a4af014495751dba692173a5c4c5590ace2e228c6c6470c8a154a71ec59d0a352e2e5c585611c7934f6456849c9a6f169424e94a30a352ae655c831526fd2ae655c918c9a671da4694d25f0b9d349e0d281cc98b71d8455a4c599fea1ed47ff4c5787fa1462629c3b91ae131463ce873d2679313e39e8c4d8f3a514c3e04b458f0e2d0e98c85ce957b1cb4913469f873e1a7c1cd41d18576074255dc56d0ad648f255cc31123b52ade1568606956b156439d85a72a312a5e0d293d494e71cec6e249f3a52e21524f8c4ff0ba501f603e8d1a93d356d423149af82e6244a4d6c0cf213925ae0b995ba80fb01f459f4895819e0ff485248258cca416a0cfc3bf05f24f3a03ecd15112a08b411a8bbf00fa2ae468a8175033e20944b589ad18b234a49de49ad82ea16a40d089ad104e4ca46948aba935b1cec68f496b8ab605d49c7877124821ccc9a687970cae32bc4b58a9718a6314404284f1266525ae2ad81750b5206844138ab728e520960ba85a912d6209439989ad189e510c65749ad82ea16a42ad851b117e046c413922b156925ae0ba85a912d634cc62c496b82ea16a40d089ad104e)))) (q (q (ReplayFast.packedGroup 6 0x2a547258e478b1616241d04a9584da000c2e285c7056a3c944ed82e70dd62a52153c2a7196d340e3678ffa9563157470342a78b16162455882a7073d33c663883b31af1325e92f80d0956315242a583631c9615242a5836510de2ac47da83db1f1d2ac61368003056a2a567ed8f471fea3fec24986f50d0e48924edc5c30b9208f2153c5c70b920f4a136c58b0b1209b472583a084db2a5465b825b0492170c2e4857f05620aac136839306520bfc17c839526ce2ac411d823d192e071408f8029054e273c4ed89ab2696276264bc5c30a96172411d823d012a077a558cf0d07b23c4a1c9c58b0b1215242e3854b0b920e7c1b283d284db162454a82b905560ab41588cb704ba096c124858b0a92171c2e185c907260e7c19a873107a62ab42fc826d0052061411d8f24955b09cc00e860687270e54b308392952b32dc001830d0b1616242a485c70a961724195832f07460e7c15883d306760d9479f85c30b922a547ba8f0d1dc23af40ae82f3047a00d40ff80af10ca047c3fd80d0952b0f6c773883f83fe2eaa2f1c79d26a112461368364854f171c2a58ab1167a277c9e081de854b016c679426780d609563278272816b0d04133403b816a0aa2001c2a7000600ec1868aad0062094c41b885504aa0b74b2f8ffa84ab17142e48a948077000c15382cf155a0a94186803b058e0b1412a8e7b1a06178c7658fd3025612422f1c5c50b92391a12ac5c50b9233c412a8f6b1ce6178c7238ec68bc733c42e285c7107e325c7ab42558b8a171c3088255106e21542f18e5f1cee393441f8c971cb939de2e285c72cba17142e482dd1ca3047c08c45e38b8a17242f18e470c22095441b88551ca239dc16d4e518c22095441b88551ca20b7473bc7051ed23b1441f8f528bc717142e38c968077000c556830d00760aec7538cf11d42184412a88352502178c4378e928bc717142e4863904d2015c02f8e870182047201dc003054e2ab4186803b106e21542f14d078b8a1724033811c9a07052478f45e38bc60b6cb2f8fed0e063f4a67ec5c50b8e1baa2f1c3d90b920f542a485c70a960f6c7cd83d3072a3eb4437836480072ab41538eaf061a341c00182bb0bc6340a01dc24104ae094c12a92d10076184430a8cfc9ca30f6c7d1812b1d81178e08f85e305b9340e55682a71d5e0c3468380030576178c16d82a70b8617241ea83db047a3c4254ac11f024e04cc54a45e38dfa1bdc7e74003861a2ab41538eaf059e0a941638003106a211c2f146198d1e0aa22f1cd0725a63da437e82db07b63d92001c30d04a6000c12a402b823e03aa001c6190c22186c2f185e10c120c340158001000600c401d8d030552212c4308e511dde3f1c19682f71f25394625484251ca2498c7f2962b1cfd394672884611de9341e120885710a620e4423825704a609540008031007618242f086110c32185467e82bb0552340e7b38edd1eda12a4291925699fb340c7ef42a79f1e0a9c1598eae854f3e3c6838fbd061a2ab467e8835108e17142e385c91c960b8c17283df02324e4c7b882a71da1392e2e385c91e3a0f4a723c13d0231342e035802880130bdc00487e89a0f162c2c483b1073e0be4682c5c70b92340665a8c350772331a67ec24104ae094c12a80310076184430c861519fa340c1608e9b1c963a2c6808eaa9a0739dc77c8ff11f863406291964299ff017c1344cfd9fbe0b047504cfb85ce33e608c8ed099e718fc1344cf18b8a171c38886ea99af17142e385c918e2369c07d8ad093e71a3c4f94cd58de2592a557c6b50c0d2ab61528f469553017c31c826890df17142e3869d10dd0a9615282b71d5d16e60f385a3040112462e285c315522ab474784e70d762aba152c2a51d5d121e0ef823a854b0b0c15e82a50726162c2c483a287273e1c19587b51f150a9616182a50726342c24384911e3a16e261fc32b07452a5608c8ec48923124454a85c50a8e06b41dc8abb041a20bc08d88b911b2335c66a8aa91a0a33e40a4813f1d923b1438184ed1a0630fc6794cd781ca4ce453f4cd599aa2a9c747859f08de173c29684c499ab151c0a4813f1d923b1438184e109b633c467f8cfd187f19dc23444918b8a171c6838ab101ca04fc2488d00952b17142e48c3f152a039409f8491187916e62e28aa119ae039409f8cd50923136c76244879a160e4c16182a50b72171c2e185c91a1a310c55680e5027e33ec5db8ec91c8e3b14243849103ce3c7466d83b928de20ac3ce889a9e3b162c2c496649a170e4c6858f1cab431e5c3c9866b26b949fe3a8962e9eb71554ad04d0b8b8a162c2c485c70b8615fc7ad8d0d1a0e13a41d183a105f20ca419583b119be4d9c0d6927f1a153d6e2c585890b863d6c1d182f919b6540e0d695029eb7162c2c48f5b07620e827adc5c50b1616247ad853d0ed2083408d88d92cc6335cb32c2f90745598e29784e90ba93d6e2c585890afe0e8c17c832906564d9c7ad527f8aaa56849a9820c9eb71e749d085310aaa52d466c4f1d8b9230d21c9c2a50726052454f85e58b8a172461a80fb19790e4e7b880b505860a942e285c71e3a0f541c9811f13e60b6434285e50d161a3c42b8fed0fba49fc7ad886f8c9e1bba1c9c2a51ee23c741ea80b50586097418685c30b922a7c0938e671cee1a2c154884b108e21bc42982db0de21bdc3808e7b1ce6) (ReplayFast.packedGroup 6 0x23027b8c5550b3a52827a9c1b31ea53db611693ac9ed70c049b74f698b5e4eba7b3c1b72c9d3d9636795dd0f853d8e26a84d3087251027abc5cd09f2237c484870e9ea708949c24f4d8eee1dcc9b893550f9d030e2cc80c329953d263bc93c69e8f0ce4198872d0ea93c0627a849f1e023d6a79fc223036607849a793c09e7711bcb284f378a160fdc3b685529e671da4b184f2f92764cd43dc48b389ba22ca795c5b126c53ca61fa83f70bf217c433d84629e3f0fd430185f10a4e4d8c0c7875683ab07542a94f1da40e470c37b92089e331b9c26b4f1394363bbe3678a1e91db409c77788ed22ca0a3c81a4f11abd254ea786c53d04113c1e17183ea9e070e5c2cc4a59819e41ba529ca5909b613b45294a5994b213845284f019162237a77cc3f507ee02842324ef587f20fdcacf4eefa04e41048b7827d2329229e1fa83f7114d3bae28583f70ee206dc2a94ee7837e0d9a770ca4307fa291276eca6114ae0ff45334ed9871e577a765d269073d3b26083848109a13b1eb2586bf0d261f2a463c5a7118e146a762c4f7292d3b0e2d885268a47148c2134eaf8c861a6430347a98eda1ea268cc5c50b92312c7578d189d83157ca424ebd83ce4d4275cc5a303ce178a75ac5d326a6082a757c0fb15653aae2b5857b270110a6026862708513a9e676873b19cd3a6e006800f02390cf674d833d1d363ef219ec0030b8e17246258d2118b20cf2750c329073d3a6e79283df1d0b000c1c98d149cf7093c12683a283a302ec0e84e5f80be4a6a474c24311d139767b18f4704fa3a1272cc04b2c2d276e311804b04c1121e0a4823c87273c9472e839307aa276c74d8e7b090e39647bd83db1f3539662c585890b8e172472c832907463cfc72f83d29cb339ec0018e59195d3a6e76083db1d79276e1ea89db07263a6a72ec3931e4a39742e185c907aa08f474dc1471da13a4e0a381189d1f19241384e8b8e4a0bda726c3d3073d392e01b8c968973005c157439387aa393472583d500060e4c2e28ffb09723f6a743c62310dd121e2e1854b0b92121a437c04504c10e4e2c4858b074621bc1c94e7f85f20f4a726ce4d1f791fce3f9883c897312e468c4e679e063c1c13d8f109cc311bc3ce96369cb3399c72c8f2b0526398272cc299051a3962733cf791e5e0a3c7334c97992e096273dc14313b539de1bc923e9ce7323c1fe8c8891e3184c4784e6b8c9201ac13b4e5f8a92152c1b383651c970e547254e55834250d2726c3d71f69391e327827099f70614a484cf99d823ae414a82931d8e21cc7264b3d8d9e2f521a7c07104dd09b618087308007000c136834f167a17242e28cfa967b0d3c59e82ef1da2051c7924b3d8b8a17241718cf8869f2cf41a78fbc9a0731846bf80fb158521d634386b0869f0d3c59e85c70b92316443a8d0318e235e41d98d889a07335c63083b518bd335e1db83b91ad121d62e282e319ae21d41dc8d6f01f62b0243ac5c50b8e0b9437582e319ae17246338d0318d90d3e59e8e47000621d41a74c598b1616249ab4b3d967a3ed472588751c96000c2e485c707a60be472a854b0a920d947a382950526316272ac00313b621d41a7814f1d0a0a4c7a34d058c922ab262cce5510e63c621a7c34f18b234147bc827b052639aa62cc34f1cbe3caa59ec003167a3164167834f1a0a397e797828105323ca44398e589a0b09e4146828f1e9a21cc7334c59967a000c6828c591ce6397c79583df1e0539ce7bc83df1e21397e001827b052639ac17183df1e0e15241ab83310666189472a806b008609cc72f80a29cd70d3c7a488731cc131660018fb51e8e31641718f8e98b331642a4827b05263d8c1ab83311d0a01ac0218273014617ac72fc5f70c921e5c0c787549a0f01ac1394d059a0a0f7c7888f03052a09ec1498d069a0b0d3c7958f790cae09ec1498d051e91341e7838d0584e209bc324806b1ce530fe035826e967b000c59e82bf04d92cf643a858b0b1230fc62c487580060ac4136c26d1ec63e3c7da829905363a1403582730c923fa2439c06b0bcb1924139426d9f1e0a047da400384da21d42f283d5000621dc42c82d91f1d000e13683d5061a0ebc43a887300060ca41978fff10ea21cc2c585890f6a3fd415c83a28007000c0ff8f008bcb17142e4811f0bca33e243ac87504da17142e482e307be046454f85e51d6921ce43a826d07aa000c06485c50b920b1459e811901820474683811f072a341416c8057023e0f54186885710aa20e43f888731f0639641d7802d011a02440ff81c51db2586c1998f3b0a46112c79b4d0580ae047c1ea830d1e56398401b8f83107620f443b87f3075e023404881ff038a3b84b0d83331f02148c2258f7e967b000c136830d167a0f547c792bd10ae20e47c18f46967b0f5475c8ebd1f0620dc42a82d902623b1243ac26d07aa000c2c585890b8e170c2e4839f05f2341473b87ef10ea397c7358d0d1892503c59e48758b12162c1cf82f91a0a0e8413683d500060c341d7887510723e0c79982b906563edc3da8fb89cd707142e285c903fe3c4c775822f0652076408c8f331cd63b0c01b812100b2023273bc30d106e21cc7c183af1e6607fc1948eea9cbf16242c5839f05f2172454acc35196a4ce45d542a78df60b6a136c2a7000603241368a95058a0e5465b8fbd1cbb0f641eb8f78952b)) (q (ReplayFast.packedGroup 6 0x5bac46d925d0b420714186817f2cda30aa0bfc86302ba21943f2817f02fa00f47c357198bba2f62983c815260d18463088258ae2f45748aa878122855c561d58bd6ae270aac1d157118d5a1cec8ac835b22b95c3e1d58bd2ae075c0c1c79142ae1b13745ea570b87662f32b84c07102255c1e93280eaad4f125cb5387b8ae0b105469d92652bd60152b81c3ab16055c062eb86df0b061614267854d0f95553626c954cadff2364b76923cadfb157cb7556fb8b4e59b2b7cc843095d5bde3328784adeb1034050846aade30e3c5a7538ba7162372436c763035a0d44436936110625bc2b79d6a31236249408d93612de348c4b76c56d0ba11cae3ac85930b0a1cac20c96ecaddf164c2c29365081a1cacb76c62509555bae2d085d0968b157c5a247eb8e1a1fac26456e982ee4ef2970c52725c24d9ab73c3a92dcb0eac5e556e397560b44541480b89de202ab70c175169d5b7e39e915cadbb0ddc1c1838f16c95b6e1c69606adb30e3416883dca913136ca4446a1870e1a82b6bcdd5070e33bab6acdc9070e3382b69c3fd2d995b466f1837b19c15b3e6f6837b19d5202e2d283fd0cbe202ab66c5590b4a145ab5bc0fb08de5ada076c2b701d95b2e3bc83cd0fa15b2631384209017158c40556c788aa01ec0f14b3585ce2cd2b62c43120dd55b62ac956cad6f0834a8296b69017145c462925d24ea247440546a18cc21e12241c6a1090522ee26f88baad8749a42cc56c18cae49bab5fc3b729395af61fd8450ad771b243e856b98e7657e2b5bc4df098955c6278846f2ae15ad632f87e6ad671cf439d8d5ead631cf46b156af8862119296cc3f725b1544e45693352a255ab61c4837d1b795aae1fd8ec293d310c44f493368fef189c30e84628fdf1fdc3f74887910e0f72a77c38f0ace1d841db94eead5314cc44d5355a6aa1f2ab53c3fb0e663caab52c3fb092d5a8e3b183770f0d5a7e30e86789db3221c435c38f11a64de443587e724663b64983835106aa1c940ae969ead4336c41698cc0ad3f0bdc42f88e89e8f0ce43128f469cff0e8c73f83a0ad3b1ddc3e947d5871e06842b385c10ec20edc3ce87c126de24f44a0891b102a20c43c39307039a1cec3ea536f82364d1c9b7569b8be65a663028756ad2f022c0e756958096532aab3c5eb2acd5a4e191917ead2317c43018756ad1f09dc21b864f09ad59962f59664ad1b17e4301877d25f13c662fc83f70bfe0fe478c568b8be617ec33d568986f63702b43c0b72d055a1615a86c2ad07019c0894b358142056253ccb35011229e2a98c0532a615a061fe808b20a159fe29f857cacfb013c13154ef8f0e246c08d934729de50b272ac0851ca959ee05b8112acf31cbc3be567784de09c403a930099b309cc03a8362893f092412682c48937126c2b4849e96df2dbc1c8837d19b159d604286611f2559ceb3586270b321ebc35f56718de21984666566f82ca0e7ab36c559279959ae31386950d7d59a63148262848300fc30d8409112620f412056678d2e1afab32c5f50d7d598e17283eaa42f1ed490b4b6f966a0dec5b7566186fa4f52b2ac5ed0bfa1d5ab27c0fb098958beac695d8ac2f019c05155f98f3a57e2a3dc3c728f5584e15980eca98f18ac02692ae86b75634a63435986b60d642a9560f8ef21f42afccf2f2939577639693baab1b17bc2fe86beab1348249e05583ac6a1f12ab0c4db2bf1556e92e93cc989f0dc462740ed817603b2aa4c1072a91544617483e8a9a30aac1d054cb8c5a098a627c761189d531e3128754a9870df43b188d310d648cc1a8873305e20cd2a5ac43909ad49c62e2843124e13fd633285a507fa3fd2a58c3c3248552be1c38786a78f1dd430293c6a94310cc32a549785ca0f8aa46c3c707c5521612d82cca89b1acc303544187860f92a1ac3c307c550762188ec8a80b1d8cab04489a66a49742d585590e76145c2448ffea7c713b41fe94af0b9d4f1e218944d1d9224829ddc62d0ead4ebe1df82f907c60d7cac68330891312243dc53ad84920cc29cdceab0f814e4ea05937b2b854dce006800f022530ee1db88850a6230ea98bc46f01f6081ca8284c48ad715acaad49378ef610dc93948858ec20edc1ee9317110a15ec49b536fa99a15eca1653538ace0e3c3c54e558ace39521b0c3610f714d2e3b187611be14ca639e873b1b993fae7c28fdd0df63faa97cc3f70a16154a969c0db01c200a27fac5591fe94b4617f9256a53717b42fa867ea4af06c40b3523f8a8a0772912c1b500f14826127824b06c9479628a91e4a0df11a423290278c424aba7ffc5030b4a226a4d0c9a1134600a24c8c993132200a23c2c7850a5e1e327fad48d0f1926d64da89b700513fc63bc877306153fb62d583fd26793fa62df9347119615cca664c578b4a315a556c24b155934161258d049fcb0a14b2a4fd38b46578a7e7c7632c1d3f1e3b093ba9f871d0c994496b834a25aa7dec56728093ee62b394d09f6f1574a634fad8ace560a7cdc55d27353e4e2b392f89f1706b4a5a4b8b97122e2a7c3c55529613e061e695888fcf159ca0e47278ace530a283c5070fcd1416282872691a31414468447787e611da404c3f110113cde2e38f368a4718ac2914f7f8f3a4cfa7bdc1b32c2503c605d80f09ef3159c9f14f758ab6544212bc5c726e509061208256881700e420548c18b7e) (q (ReplayFast.packedGroup 6 0x5cec45088d30ac61e0c29c96c694634c240c6818f146126561ad965302fe360c0bf835b285e26543bf81b72c6628c455a856318125bac46e88d3279233ac33296bc99d71e143c187612dad30262da873326c6210cb958d1517031aec17382cc94634d94b7a8a310c3e5a6255ac995285e05fc7644995836e58cca17835b0efe16d478f85092ca605fcb9a899517c62ebc2d0873d14622ffcb7b892526c258fc60185c508f2591cb2492690b32201c9634a318b6a1424984840d01425bbc0c384650a8e4b6405c847d2e0527461d68dcc86b717741ad478d885a1364229435bae621e344e8817f0abe16845188ab506b6300470a8e110e760eb4b758dcb11b2236c46e9347266a234cac28e192626338c7e78de486b727443c68a31156a1dfc2af817f0b822e040f396eb11ba234c6048ec122ba0d6c8ac86ad1bda50e46754ec182fe1cec6c04c09981236f605094649813157cb7588db0b424f24604873b27c612243ce8e0c9813388cb4f8e0697033014b918c09014213cc760816903c52ad63bf817f16f22e04b888b7c9463157c3c6817f0b825c9c5188ab51802379470881ad0ec6140c39d8f872dd6236446e8fb71196234ca6d8e02956b157c55a96eb1b7a3ede46d925d11b2046c0f385a10abe0284b9496df01ea05a410393cd035a37a26dec55f2dd6237446985a11b021cec9f18de32872338255acc052e462fc40508763156a0dec5d74a31ae4e157c3c6817f036e28c46008e1103ce1cec1d696eb1b96236446e811b11a60be49e2931b1c061e0c3328ce2946305fc3bf8a310eb24ca48ae4a31836e157c0bf93c52dd623746de88d3146136f66738fb719c128c62af817f036e4f14b9196eb11b2046c0f38a3122860be498d915d0f060a5414d829f222e44cc811862d008a0b9c1304a3182fe1cecb978e068f1b05fc3bf943b14625cb4a57878d1c26373c356873d22b258bc8ae478d8b5e27440bf855f2dd62374469973f0f1a36f48a18fcf06e2332a6dec3ad1b791e360db93c90f1a4f14b8c96d48f1b1e3433096bcae7f0eb45b354af93a228c4a57817f22862d4c0c781e301425c64b6857398c4e18949b1572d94625ce2a99c9d102fe157cb7588d911ba046c46995332e5928c6518943b02fe5cf61d68d56aa67079cb9e80a1278a54ccb94573dae7a1cf4a028cd32dee378ab9ecdc91996550c6de572d96da2d9c39e9404ae430eb46e756bd875a332a3c6c78d0f161cf4b904ec9875a3722518d43b13a205fc2e096bd295e5cf42af96eb2e5a23749a58f212e7e063c42f81dd03c65b7c0ce854f2da214fc2168a311fa60dec6774a31946228cc6f38ec927815cfe5b68fd317095cf66f5837b19d15cb64e8943b2d7a52bc0f3817f0abe5bac46c811b116a5c9c0c781dd2aa25b7c0ce96d104120ec43e886c90dbe5cb41bd8cb6ae5b3794aa68de6ae4f2744b9656bd82fe360c4e8943b295e079c0bf855f2dd6236446e811b11a65af40d68763040e1e2c07a97271af65cee3328cb6ae4f5ca40508b52ad7b157cb7588dd1142234c4e8817f16da37940c78cd32dbe378c27686650f1a1e2c39985392d7a14aab6fc8d90236079c050972903b654ce07a9532a95f05fca178b52a87727440bf877f2e6a2c24600855f0b425bac46c88dd116a234ca1d8c090d5a4564a578be32c5e5b7aa57d42f175e3f3c5f8543b8abe50ec5f1873d280a2fc45d794af2e4e14e43af83cd0fa21b2436f9529180550eea17818f175e2fc4a0f95430cae50ec5ff48bd917a20cc103573982fe3612b9bc5b50b315cc60bf8d8293a35c940bf89d10d8e5cc40d08f691b0127460bf89d11b055cd60bf8c0693a305fcb9281e7103a2744b9581a111b2046c10380f511ba4de42b3815100f6073cb98c391196d5cae0728d1493a305fc6be817f13a2450c1be8d6893a35c940bf973113a2450c1c88ceb09e6454a4e8c1e70abe5bac46c811b0342081c07a940f07620eb446e937902fe5cacb94839100f6027404b81cb199627444e992c702d20be4a4893dd22a600a426d8ec919c95a7e356969f2cca4562b99d7191af55a7e3bf86ad0cbe4564b4f9154ae6305fc6bd972f89da454ab96c17f16a55cae0f381a1040e03d40e7807b2e53055c1738d14ae4f1d84606572582fe2f3aa8ec46f2a395c8e6028fb717fd5c863b08dd4ae331dfc34091550cbe19946755295ae32249255ac5a10abe2ad499e816907f64a52b8fc93d2e3b234c3c156f7870e5bdaac4c1b703c65544ac4571ba93a4cacb7d5719a6c25bf2b81c40d09594ba603992e8ad7f1d2c17e53818b424e02b36c2e307c14e4e2d09392aa8f019c0144b418ab22d02405c73b10153fb62b18fecaa87158caa152d18ab21ceca1c4c27819e41da487c0cf07fa243a42fc1f725a11f961ed91428fab551c25643558316078a0bfd6e707aa080c2ee817f0f760edc8a283ab07a65afc4a093612dfa24ec92e8355285e4c740b496fb184d0d56b5f894126c25bf418682f92272091c3ea8b1282ff0eacb8c817f07560d52134c55f2dd6239444488dd11a62364434811b0ec60ddc134435586aa0ddc5e64355adce0c342af96eb11ca222446e88d311b221a408d8bcd0ec609a61d981ad10da5bcc91883550f160f74106873503da017c31c828505ee217c134417fae065b9c19d942f26260be489c83ab0abe) (ReplayFast.packedGroup 6 0x2acc68e922f1f0e529446c88dd02de05e408d88cb11a6081c3c180fb01ee03e4221575b8e761564288877f036e0eb468883bf05f20d7c1b187750ef65d641198d1d294a05a4ad8d5b106695d6668381e0aeaf1cecbab85dd1a395d5e2ac922f11ba234c9c35755877e0f92ba9c5a30ba15c762d0855f0ec2527469495f9127a1bfcb8e53a581de4e9266cc35f0bee1dd466c575183820d8a29bc3b70a6d5d160db8771241114de9a3811b0a6d5366106820b0a625362ad4c8b5023657f2a1fc2d12b5114b6417943f117214b426445698ba617542b49744ac9f16842e9453b8a762364b27401b80360084089492f8e9a24bab35c22b0bb538f62aa8e3ca4af07dc92b45178aaa145aa9cc7752a71315e250966a8adf155c62b405d8ade01729ebc56127ad55762b1955ca84f0df4a1344598aca1162004c247001149562d4925481d3142407453918ac64e42a45c1a529152a5e1be8a96ab3b1564ace535f8ab64d7aabcc5572af151ce2ad9472913f136444f55338aba13ec07d953288f711ec351574f86565d36396875aae970b54331813908ae03d4a8bc42b0a72545c26b5749840e03ec6d34da581f63692ba3c64f25fd5cfe0d69558ac9f03ec274973f0baa15b42b4852d04165414b27570981825c22ba2c53111795d0e2b685d2917b03ec45e84c6aa4b03ec274973f0ba60ec446c87d3023622d4364952499eb4ed467a5533885a54ca992c3b7264915ee274853a8a6f082c106857b0a6d5d0627d963aae7f13a42e9853b11b15cee337843308c55cd633b87988d6f1adc391491989d203ec2ae8903085a2364a9988b512313d5e3318f5699eb23642e94aab9556021c67a57338ede19bc3cb5731a6f6072a862c6250eb541a6834812d21893d963e285391ec95cbe3998904ae4f20549bc811b11ba5c9ab96c43709a152d623c94b4ae470214b91572b89fe55f2b94d36110625c9eae1856d28595c962b081a107721da4af18eab0ada48f2aacc76924794e4e2b09392a71b16849c684ff2ab2250292cc08b24b15c8e1bc81ce919b1cdc3a088cca90f007401183f70226134229dc8b5023603ec106820b0a76521ab90c1a104195c662b096eaad5b5ab45b3837116d95bfe75581a10abe1d849b796feae2319ccb8840ed809603b2a8cd51903bd5c463368606ae0b1e6c3dc570386ee0ecc1ee56f788fa031ab7acac909fe36aaad9c50b2b655bce36f952aade31aec25855b1ab620cc2b77c4ff0ba95b7e57584e91c095b5e27d84e115dd495e1829256a75b093c9d6486d8132077a28bc59d0a2d09a64368268adab01ec0ef56c787121d842af85a127ad54ae23c84d2a9b714242e284792c92536a9ecc5c527b115de27480fb116a046c2bd85772a555b0e20d8526ad3f0b94157569985ca50d2b29c4370ca9549e07d9526ac8f4c249b2944382d2510ab19c7b5241d57ee2a68078aa4b57ec2749524abfb03ecafe562f8722581aae2c6ad09360fbcae255fdaa4a57ee29d84c890ff23ac43f55898e761e0aab5c4792abd556e0438138aa6720bc08d88b911b257ec26255298b8a59249cb54dbac8e5b0a9cbc60724d24e5aa6cc56d0b9d52be237948f81f654aaa1fc82f023622e446c95fca78711e4acf47858e7e4fdc9e18784a8770c140b3538b89c24e2cb1f5053a0a6461413e91a2a857197c7ab52518b4649442dc53e3aad6146a9e6d365081a50fa9d1c4370aa5353e6a7922ea547463433d4cf399e618fc95146a1a6321a8298dc661283d3ede0d8818503b53d360ba851a9d9307fc24d43bd90f60ef2760c7332b2538a61d887d29c47122c7ff4e219e9a1f3270ac627255d332e6658b33070e2d9a665c3890722332a708c165009e06623f2c7e52265148e02885229c1313e42ea4e078cbe50aa6f6c527291e4d9a6e7c42d2c76236445a95289b7b0e341c78b2e87070e0cb784ceba046445c13e911e90bf061442f4c3b835a0ecc1064c09831a5c12518c2d30cc230ea4cad6090e1924760bc947c854b0a0c152486d8706157c1d996f3062a21b2220c0f524950d6e0bf85c106b62654b93965314623024714891d1bd606b43b196530ab21cec2d3850319d6382432f87832ada246c465844122a533ae2ac873b0b4e0284675491d86b65c9cb29817f18125c941d68dcf06b65c9cb29817f1462302471489950e765c946de8e090cbe15646f6891d0f061d849898e2c98130d6cb9289950ab2169c0bf8c08946305fc1ad899514625c9cb298d829bdb594c52385590b4e49749e6816910be562406e8ab499d7536432b878303c624740b4955a98135bac46d925d2e564f3455ac1ff210128c67c383fb2e5612bc35d8d14932b0d6c0bf97272ca626547108c050abe079cb7588d902365cac5188e23156a381c59ac4f922a52ad6050815101ea081c0ce93c4946305fc1ad97272ca62654710855f2dd65cac46e88d31462381c55a8de92a86339a55ad727132a05fc60289d12e4e06dc4ca817f06b6594c7108c050abe5bac0f3972b1462381c46c934702364c4c17c8ab51c4e4c6c2a691530f3a1efc27086c90eba386a55ac1b726260be4713836326364e8a518cb351a2926563bf835b146226540bf9732932b0d6cb29817f2e4a2ad4b908ab5132a54ccb924ab582fe0d6cb29877f146235ec2da818f26ce149c1fd8d830e66158c0bf96eb11ba))))) (q (q (q (ReplayFast.packedGroup 6 0x31ba96ac03d25a93a2e0ae8e8a95eb123c0978af4a84f17f43ad49438e7a2a12419c18f25c920be0d29426898f20cc4a1882f117203ec36784c6b02b56f4aaf581384665102005c07f0015604611f823d0366535ac07c5090aa60d9c3cb8647254d6036a008552ac2b1de41b3538ba7163d6aa1fd615287d602e00e8023022d31362ac873b0ec231327f0c6f70e023f82c04c7b51f11601e0ba851886b708ec1ad41a380b2068c0e558058e765292c01c76d2a11600617197ff84520f82bfec2e32b755fee2d48f4cab03033ca5787ff2b015fe63a89368afef010405297f5802e03aabf9c5a902ea0802bf8c4e5297d5fbe2d680cf11755fb63b6950aafd74f849b3421b83ea06cc111821aafd306cc1119498afcf1d4429457e5826e174abf1d4af10415f860ce81dcafbf23e4014488583420e3c4424887a6f2221abeec6210f215e8e2f586432f4535360f38d4caedb18b4bb6839b2b9e0cac39688432ebd4a8e31192a2afb718b4bb651878aa6117c0f05085849e092c1af49e58c1e2792829d053230e0af4854505385820afc842425184a2458c145905284a3094414b9052ad6f0edc0d096b6afb31d843e2569d84e2391cb4e57d78c3a1afabeac5b5081a12aabe9c1b1030a0772445c88b0ba15f4617c83bf28b60e6c19997cfa51e0f82be6d28b26c54ad633092b4af9704840e557c985ae2b3abe3c7b50e1d5f060da8930992f185464b4af995f24ca639d8ac89c4b4ca471287431ba5347668e97c1167e17745df82332f895f06be08d1c9cab19841c88e54af835f045df4d278aca349a9a1c3cb26855f06be097c587563452be1c77126195f060e285dd07aa24a403e5773aee65a4e1e781f50f560e82aacc67b0ee2154a90dc3c32ab11e9e38a87a6a42f485c90d55599b6a2f643ce83b107820efc6358d73035a079caac49e193c20c9cb4957bf877e489abdec099013e534601492c729a15eee36c955e841f10b427280fb041d5ee6111943caf6f089c2ee55558c0e19ec934874906025552749c2151d2553ce11694f2af6b1b3c275879d1d8a241cbd9c8b5268e51c4bd8c5390f7d5ebe3b883629a931ab46a457ad8ac24e82765c3bf268206dca2d877105f24e3c1f287970e9e575c3248ecaaf5713cc2e957a9a63a51940218198af4f1dc41df81b706c64e3ca10861f16915e962f586492f471d6c3ca570384720f92b1ec76b244d4e761be939c843f58f410f54c18cca13845a14ed98abe53021d9c1a107661d8cb8183a91db128c61c68a30af4352e430353418ee24d02bcfc07704e51e9e98f87a72a754e2ebb488d8a5eb06d404c81e0839b06941be81cca51315140ef4ded8aba10b49c54b879a7637b257bc0df01ce00a2555caab21b60c7486f4aab86360c9c8a04a7994f22aac045808515ed29e653c8b8680771a2c01d49178a2a4b5448b8744a2eb1aec25750ef8e2e4bd2871d28904b10c8e00b800f014d0c468718323064a0c4487750e3a1c60c4c1939174a1c7438c18a90e6af3b005c00780a2af371bdc43a57998dea21d2bcbc7290e5e0cdabcad5f32be21192bc9c5970441349e1ba8d26af23188433f578f8462176a9d4c56527515e3696c802901321192454c06711515e2e17c945b06c6194495357898466176aa57c8b50236079ca5754c5836a088c0848218981302842da840d26123024232818725b20374a62517782ba05f2878c27d051e465a874d0f121d20c4c8bb50f186460c448785787865a489abc2d66525e952ae0f394ab0ba55e0e62286ad18792d0e2af8b42af030eb463a577f8b4616e441188db0ba55df62d595e0aef759dc9125779875a3582bbbc55f29593ad60f38eb4aeeb08bc78355e188de136c35695e10ba559aeaad8137ac2a04da886d66b22195dce1e781f52a12490c2a8928304414c662af865f0b9a4c643c1563d83c2077403380432c795dc602296718c46098a6ebc50f0a120662666d671199a19946eb576faede473c37c91c8aedf1bf437d920aaedb0cbcb3e576b89d2593ab1cd3e125c9566600781168187030cacc55e589e2416278bd5e52c7206f41104d11875a34420c0c1ff030102d614080b49a3f3474221cd131a3e110c6254f159e2a3c5c2cc5769916a4d1c2634fc387023f0aa77c73b29dd5d9e1e283e4abab16d4aea9368aecb1a5c34983a0aec7133c269843902255d8600b8272aebf149c3ad575d806a07fc068575b815e034aba1d16b22f20a148b0510da21a444414d9112adbb07fc5e2566bacd60a44146913aacd744b414a9128aad30f54b6e922caab7167c27a85d282c7058c0c954f18a1214343ad4533844e06cca4c44c989f6556a25dc5330976226a263c4c9098e14e4a7854d9821a59ac11585830b0e13442a78218a7cf23743b081a5076a21aa2b4c4e92b522364ba18568a1ef13a42bd852d21cb2364a6c48bd88de137c07d85ad019e079c10388bd105620bc45688032ad13cfe3d587ca93cb113420349e1a1ee0c9487241f1a7ce07c479f444393c22efcb7e88db24ba34442218b3f2796346c46e9379035a234c3f38abb1a420f0c46c88690abe1d8ca1393cf05e2247c6574443977e5bf446e88d30886346c0c789e50e665d5e19c9387a51614aa4f2c55f270d27861d68bbe88875d6c68997572eb6344c3b181ad0e76079c2e085590a0627844f2822f0466) (ReplayFast.packedGroup 6 0x284400a80270046007408a989130fe08e40ca84e1114e26ec4c189bf02ea26d476a876d300a070a4ddc0fb217913862b084e90b9e236408d8015004e06542e58239003a029427081a12afe24640f3899a89c326ec4c189bf010e13824dcc6cf0ed21efa270c17520210e9e4c784e1137206dc3b885f9074e0efc11794651a0e0d9a1d3c4e10ee226e477581b7002a17e42f8801d04e60d9417c82631a2e274c1d389cc9a2f15fc1fa83f91cce58a472e49b99422263c00a802730fe06544dc84e71a2e3bbe4538a1a9373285c4b88175220526d64e18a110bfe17e4372988513811386c6285cb142200540138023003a624427089b5312a26a44c883b90ed21e74694855d317d26d627081e7318a287c91d8a0089c3172cc4898c51dde28442de8015004e008c00e8983138626d43b498c713721e74c6489c1114e0ba44dd842d0aba1384b1f8d291fae23641d888cb317606944b358c98d9e53fc4a09361103a17344b38ef91375631e3b483b5318e3be44dd855d2741631e4c1896730fe06941ba8b47137d61fe1fa8015004e16d49b1987f1e6f16d4293420983ce08240ce8f36b18b17e42ff87ab2a761ba44538eef30060ec42e5989114223cdc0ce89b3131e55d408d88d92c7e2832c5dc22f07d13bbe50898bb2fda4cec50098c1131e3bbc5278f53130228bcc61d38313bd3bbe3b4879d14120f047a98971103a23649a387bf1dde60b450d58c18756263ac5fc99b0ac23be44b258bb8bfe17e4c5d98bf0eda1ba49b658bfb17608a450885ff0bf21b94c608a4f1492139cc5f58c1b17a0eacc4a89a7317f1b3c90858bd875626a2c5dc3f522ea08a468a83f522ea0eac4c35887b10e25cc4c095a991b253ce9a38f7e945f05ccc3c8a2e8a6307d4a79452d8b46079c27480fb0a5a56a429858b980460074c5bc11727bd62d611a86c6b0d70e44c3558b38e7608cc8ae58b1895612b407286c0b15f0fd41fc85b5095962b64d18ac914aa021ca7d58ab8e76299ac54ceef14d9629e11181b32789629611585d8b14762744b4517581ca45d2c50c0a308c9627e35d97d4af270f4497d81bf2f256276043808513a9626e08b8220a02f05d480b5899942217fc2fc86f10d9e1b94908587987ea05a40ba987914cd625e69a95e8b12b1384273899b114e269ac49c4e112b562462d085af1349623e14c8287232d623611385d8a0c703ec831588b948608d44ae588987ea00540118a6d307e490445386c712c629840758edd019e41e2c43d63f0ba625dc27388a712fd49d60d98f36933f00540138023003a26444d0894f133e266c0d283750ab64ea404383fd10361e3693a878ca7eb49044ae4453885a13849fa81cf08a6183c1c594bcb10b1b3c86e58838e664f92c40c3f5002a009c7618f2b30ff1d440c9587d8ee261cac3dc77125f161e63a8852ab0ef4f24a8581c2b0eb1d44c225805abd25b2abe8c55f30093d9e1198015004e3d9cbe88198b0e7170c97c58718bf20074139586f84526162c36c7710b9206fc97c54138b1e16242a953f58aba504a3ffc0fb0ffe4fd2a26c6b9289961ae2d196070a7a244aba7c62d2e9d61a610a9682b0cf0ac4437586587863882c31c18f261156262ab865f2b1161865e88bd307fa2f5aaccc00d2b3122766cf8d9d2e36365a262c42d07fa11bc3c6889d0989617e458849896ab2d54597808719712d56042808916a957fe0d2837d2bbe4decaff5661831e0772a76c1a50ed2598231fc3792285090e121863f0fd14e1635d871e9a2f28342708a1093c70dec5e641b98782278c7a98caf0452279c0dc8b3f06f206949c2854f177e34742b0881d168e237468d9379039e01ec04594ed1a2d61761469196b0b71d8c1bd8b42b0b30f041f258578d9e5eca9c5c4e70d9e4e2aad6d5ad1281221e0d28886b0ab0ed40d293a91fd22052c29c19d29ad221e043856506ea221c0e753e985ae0ed47b293e8b0a324e469d80a2b09f065c87c584d84f646d2c25c3fd2381612637591d4a8f306943b187e728f21c9ac23c775060e0d8ac22c18f0a55610e6758caeaeb30be4a2d83630ef65d62ae3c3c32b8d5aa60c797f89ecb4d1c45a86cf09d63d92ac0d28701a153ee26f9580a7631e743b084dd08de53ec36796a927616106455849cad535aa449d54e1871e2d2a459d4fb08de1b3c45997b5127e048ca7048c182ea2302c1fc22b0bb915d62ba853eafc7079cbf193daab6b175c33b934d0b621e642a695b4a71315949c456b7885a5adac1ec3d12c1d60ee2d99788a0c7033c83158398e66209ac1bc5cb1a3956d623184690c5656d2c1ac54d0ed653a2a72c50f29c90e761ce83a4af0f1cb4bc355338b0a1a8a872d11d052a442a2bdc0fb2a6615ec87258338ede19ac3cb58318ede1dac39195910e4160be80f8c3f22354ece9d99134b05b0ba4bff5601816e488a9dfc22f277d279605093c525ea078c0d89600806700cc4f246b78ce61ada0e1c01d004e070c97c582ba3320a448c858298aae146aa88c22f2a2114c610388d90a62173a44fc3fd113d609e2e38e472cee163ca9d58258ac225aac11c56130430694b9154db8b6a536a328c2711c8e19443e8581f8c3e1d54c0ec5f70cfd1e260bd8788b03713d4abe47898b521e22c0cc2310bb9083e0f3820e91ab5d8c08c408f838a023a36ac8d50da9605e9258da59b4a)) (q (ReplayFast.packedGroup 6 0x70e07f8a1d038607b41a3840112ea082400a8027132e6204522819502ea13821a3c959002a009c011822712ea62040ca8997148a05d492080eb1486033c838420987ea0054011801d2482229c07581ed12b2290c51f8997019e08241138975310202940438ee1201108264ac8a43019e0fd43638ee120f107b6011801d022e14c20e1c081148e0f040e194970102269450e932314d63d4c4be80ff12be284400a85ff004e17e453486e50d9e0d1c0f680cf041229721a3c9a51ea625f400a8027004603ac104d87f14c606540ba910683db02044af8a1114d213ac85541c3810227ba07fc081307e286205eca190103287404080bd2fda287a05eca1d03860d1c0408a0f1422136c2cf846f017a07b43b495830ed202f426d859f0b7a1b3c1048561034a173c69488d90ae6232c21680fe841308242ae84db0b3e173c46c88b51e7603d4bf48970841325c477c8a0c83db61b450040bdb0da0ec40f68a01076a02f20f6c4db0b3e558c988897101ea15842e788d9116a5da479d86cf01ff3bbc50640bd84522822040c1c3141e28741a38081143602f44d9811f26461db450895e92d961f441d886ad09b6167c23783ed0ba6578446c88db023622b410484971412251c5008039187648c407f80fd03da560205eca1b0bfe17e43728a1f14221b3c50884db242102064d98a11143a070c1a388a714a61414201852f0f82020450f81c3143a229c52980bd14a228d42cf8cf4817b229c529963b11b24ed450040818f82229c3788393141206840408a6114ae277c2cf808b071602f2040c1a10ac20fb436986d1076e3aac2ea97292e4e236446d88dd128214dc99288ad11424e6c07f80fd098212fc2b681ed0eca15ec4eb89d5128a0e9c229808128fa0ffc228457b8716073c0458a0c872728244b88eeb13960e4c7d1837f13f514be99188a7141a1574507956111b2046c29782e9143e263c4b8922b31760efc500452f85d206844c795af2ae9100e2018dcf141d141650788a714a628443648dcf0807229c5064347838628745088953068e1414201857b0d922844274852f0eda54241d890f7137a5184a97976a8a5f1b2450884e90ad226f44e1879d0a5d15ee2bd8a1f0f831db479f457b880613a43ce89b32c9e3e2c46c88b5141e55c45009285141914be2cf846f2c6a5ecc3df88d90a5e173a29dc8e5100a04d2282c01d00460454508895309d217fc2f886bf0a0a1db43d58403219e14ec4e08a5f0b3e549229dc4e90af614ec2b483b12d7515ee35689bc8a0b17c42ff86bf003a008c08a8a1109d215eca2e90d101f627021a3ca1d03860d1a1d3d4bd0c1e182c24b43479422254c2749153074e28444a984e90a0a4c8c2bd8a1b0b420d1caf080cf1351141628283a71422290c52483472fda293a282c5050b960f5411f457b94be626453045058be217fc1d386bf0b421724508895309d20fd400a802324ea3d4c7759201241e174c07588d9215a4d1c24a857b148510060d98023003a10021d3c3a7141228444a985a109d25fb42e988d931724d1c2bd8505310e1f0451e981b13bd1f0627485a10ba623649a38f7f14011416bf681f50b9206cc97c875f0a0915ee5308f7f146d14160d98023003a045c11083b12936287a1d3cf531422254c4b883c10b4213a42b0946d11b622b492e83a7142e15ec282949713d9141623785048af7525c4c34505819e5704bfd43a787823d4cc3683a707ea17fc011875107c658949b143a787ea0054301802703260c2c9e78526868f167c73041c3943a0e9c4a98a11143a0e9c2e581c3068e14143e0887f312225244d4852d315213a42fc801d114e295c2bd8919076206740d68a3d0ee209cc1b34949874e0d1c43f801d0046045450880fb09d214ec76883b91dd6280243fc34713651f06991823c8a0b28441a38403003a0e9c01181152179100e07d89b2868f0e9c5088023003a06cc1a38401822e52621a3d275143e49d47a984e90b9662442e988d9268e17240d992f90ebe61b41fa879d0f821efc1d886cf3022261407a88a7068e100499f8997148a3cdc0c783ad1449100600a802700460074200434789d200540138023003a0d1c200c991075628ca1a3c5550a061e742e598910ba623649a387bf0da61b443e088b511ba16f41f6933f129628fc2169651119611d41a381a9035e10047b88ded02d25b52200c40108061f8ca3e88cd0a09070e4b88a1d10fe0e9c00e81c3004662dc508987f074e070c00a8027032a00740528023129228d44c88a39010e405a4a4c56109d2172cc4885cf11ba4de446c85bd002a009c011801d034a25244d0899b0a0610b4bf688cb0ed226a24a4c1a50ac216f4c12894902ea2954513842d010e5fb4c3c87691d02232a4a4c1a52e464e244ea487f943a070c2b08a1109d2172c453986d3122173c46e937910fe35d40d2972313b921fe2b08a1109d228742e581c330da260cc4885cf11b6497446c9347074e08fc99183d530fe080c4da8f650d9e15841f68015004e008c00e879d29fe26e4b1b87670eca26444a48a39077611ccbfd874110fd26d653389a9147a05d4c6149859aea29b499f8a489307070cc3688a70ac2284427485cb002a009c011801d312261fc2e7819511ba4de427089831322608c4c2498382ea28e4c1189d889c32844bf695e91e2643720e1c3a70b96) (q (ReplayFast.packedGroup 6 0x13a4c49445388066164114808108a613842634403b0b208a4011801d316e616411483c103ea083c040877f07ea008c00e811729ae1544a8584030a0a14bc29344038bf217fc3778403142114bec2c8229078207d410785c9010228441fa85ff004617e400e811729ae1544a8586ef12e214bc9b184038b0a16d42018a531e264842297c7330a5d09069b1832f0a4d083e040820f04821dfc2fc85f10cf614c617495ba89831cec52d424187ea0fdc231420f8982090439980810abe28441fa8015004e008c00e98b90a624d94295936302d2166c2b685cf11b6237445688d326f215cc1078991146e11bc06795c08ae7157c0e689568adb13a426d895c8a6309040408a110a6213a499445318982090400a80270046007429889a10102157c2ea88dd26f262e41fa899306fa47940e64531b17213041208081103a23749bc85311592547c4ab45318b4662e4040873b147255f44ec44c1848202042af8a11129a130439d897a898313a4399936512ca25e42d0846f2ac2033c46d87b51a790906040877f098214144b883c103ea0fd42ff80230482558cc05856d0ae614c42934573865a59b434f456d87ea17fc01193630a63573cb3682ae848302041e081f50abe172450883f5002a009c011801d045262e4120852f2612149c075859b279e174419588db11ba22b446992331322255c51b84e908de033caf0849d13d635d435282e5059914be3bf8169065a0e7c3d5968d033a14bc4c994ed135114bea8689130722273a120c511087e157c1fa8015004e008c00e93650a564d8c07585850b363a842e888db11ba22b446992331322255c51b97ef019e426c8438391048114161fa8015004e064cb48852a898302045088971098208a427098b9098d1386040855f08a248bc46e98b911a648cc4c944c18abe4cec263859d08a213044c9894f0ec60df42748b44898f28e4a8689a289830f04ab183f507ee11940a295ba88a702044bd855f045248bc46e88d3317225cca1c896888a305d4a524401875626421f6ca4f14ce26a4a708980874f630450443938e7629521a3d8112ac5083e919892b039908261e781f5004600740d997b9313507b652a899b146a547c4bb411585f256c205ec3f5002a0fdc00e85dd08ca08d411980a2810302044d98a1d017a170c50898c104120454527876d30063cfc0f6987330ee0ec436488a7033a60644cb8a3f041e256208ac209318202f450e8a11264626a40f38393022a49044538a61074e295c2169317068d04561048a1d264602f408a8393833a06b4c3e8a3c822b28749918209017a26a40408a11002a009c011801d072651a4bc4811512c62604c4080fb145e065485a439394da16cc53088bd068f0ffc4b14209b18202f450e8a110bfe17e42f8801d0f760d1c2d885b307260e9c1f68401041208cc26084530dca19f413b87990e66114436789a714ca2584413897e88a3005400e80a520ae47a48d2828708a113062d886030be24e3c0cf875a88a70d1c1c9820907da100400a801d017a08cc05280230b6603ac0408115142263041d385870b0a100c1ef905908a2114c4a680fb20d1114ec4e808b12b51146c518950880717fc01183e32d3e0e82104c0bd068e005401185b3080203ac00e8081022a2844104895320c6263a200c0bd07fe0e4a1f6c0bd07260fb41ffc2350bb90fb605e83470be217fc2d98a1d114e1afc3dd85f90dca0e4c0408a11002a008c00e811501d60fb41ff86cf134e297c831896087ff0fd485d9157229241fc07d849512b90fb61fa801507ee007411998a0874f0fd400a83f7003a177411a823331420e9cc4584e514a10e9e26f84d912b50e4e05e83470b66630450e8a1114860e4c26e84d91492229c51f4393b18202f41a385b1148a140c2cd899703ce28442de879d0b66290c237857d11863ffc49d88b7143a0e9c52488a7072628fcc0c8ee10aae601c4ba43a78d9e51c429c94fe87272844c60895901f600740408023022a02f450e83f5072649044538a3f1dc243321c9c7bb142217fc2fc8a490dca1b3c86a43478bae02f2105c55b0b5220ac92e98831e9908269208a0e83db28742ff85f90eda1ba479f41c383ce082a07fc4eb098d02060408a19038603fc50e8a11002a009cc3681ed044e62040ca8347072608241d383ed2fda29b21f6d86d142200540119241114e03ac4cf97ed07ea298476e8a2f14b10e9ebf68980841361b4113839331020fd400a8023041225944bf897b2482229c0758979112a25da104d88130da0e9c4d3924104110e9ec368393002a009cc40819507ea008c1d38d7514724904453817501d628dca298a34874f61b41c9988106ea06941f683a714c90fb60d283750ed262042de80150046007492088a701d602941f68a5b1c9229521f6c1a506ea0e9e9d394f310290e4ec408957159225344a7896127ea0dd40d288a726be256a1a3ca1d03da089cc40986d038603fc50885ff0bf21bc4bf686e5317a1b3c1a38957159225344a783b50ed20dd40d294d50f890d1e3678015044e009c0ca910712e20e9c4c98175147107b60e180ff143a07b41a386f1317a176c2c28f10868f07b42ed986d14221004bf69889068d07b60f6986d142210041c982d72f6a17644bc8a37074f0dd49f443938bb60eac1a3c5b30b62269c4b28209914e267a0f6c3ab129d) (ReplayFast.packedGroup 6 0x263cba994ad11b214f4aed45f98be228640668965143e02041fc83f7099e1b242af94dd12824d84ba9898e802b03344b28a1f01020fdc1fc84cf0d9217c450c8015141a229c50e80a58abe5bac9a494dc802b254c2f88a19002a13ec8a94015928a08944b8898f0be228640668965143e02041fb83f9099e1b2440e88d9268e005450688a729ba287200ac5f1143225c44a98015003a10fc27d8087014a41622f8c5dd3182282411a822d12890e9e39d96d2819b03342f88a0f0b66176c04080cd0be2283c1fa83f90b6612b41fb9249099204fc4a28f6d074d17c633c85f9099203343b698730bfe28342f88929142d17fe04083f507f2008c92296af0422050cb4145f194361ab42f885ff090a1afc1fa95728cf3286c3568485134d17e62ee80cc899302041fb83f90bfe17e426440cd819a02041fc83f70cf226cc08684d08cf3033433c89a9141d19e62f885ff143628640668679141a13e4b1d88df1212121435686bf01020fd41fc83f709a2133c8a791ff0d92050c383844d20a919e604083f929923be407a89710ac20684a56898e89931b9c26743e7877e0f9a066ca1b01020fe41fb80cd141e268c26740cd874e25142fc85f10bfe286c50c899f141a24ac46e937911a626d407a89a10dce033450e86790cbe13241129154899328344b894191395033650c8953141a24ac4728805131e23749bc88a111b6497427f8015004e00740668f5312e20294c3f8087142e06540ba897b202a1bec22c40cd8272132403d80cd12e126861d389a1264628724d0ca1b133e283450c85a112a626944d0942a934b1a944d249b587ee02041fc84d093471ab44d1499f9436254c4d08a1912a6286c27f83f507ee26d407a9891133e23944029345027126d650c8953143602049258a0f2ab6237c484808107f20fdc26b924b0d923b1450749a981020fe41fb84d1021a26cc2fc85f10bfe286426786e701ea0fd4c58898f0b0e16d450b8555075a52b44fd81ad1f0228024d3ca1d143602041fb83f9099e17e42f8964b141e3ca433c92771419269650c85a101020fd41fc83f709a2259407a8a1b0d5a283c4f384ab095e03944c785870b6a03244a98945142e13fc1e7964f2fca236c4cd925d26463dec50e93cb12e1268e3648953143213fc2d0899f11be242438589a185aa272a4cfc5d31431266e5048a1b05ae254a29ac037192d12ee29a84ba830300d40c049978b4652aa4c9c79d2e3925262d3894888a3155422841cd8ace07324c8c0c130d1261e2cf981a930b06dcb0a49838ab6601a4c0c2b9257125fe18b8e8a92fb04f4b43497b8ab65fea4bcc47f2f7525de30b92d4928b0fe44a249759e3202024b9c2bd13b525a61618e5889070314241492f8b6a24ba4b2cef501010fce2d595c480bb0fcc02e4963834a530a4b0c38927ad257e842929892bb14349e3495b89d6549a4a7c55927c525363b08fe89297167c78049498ab24cf24a3c0e517012516a4380809257157470443838706332a48cc76f0c921e5a48bd13322860a0488f491389ea59aa481d43f120522565b5817517dd21fe3d695388d171a2c058886b911a211c15446eda2f20a2c8b046e5882a10442db469f8b6a5b0a2bdc57b0d3e45b414291848d3f09fc13c91c28af7468c8c9829122c515ce30b89168adb15b42b986ed05360a6481a45738ada40cc8c8829d233115b62b6857305060a1482345738ada40ec14591b48adb0a041448287208114be2b6852f2e860a04144916e8adb15b4c15828d052a46522b6d16122be0a6c8b2452f84f209fcc264505a09a09f48c044e18bda509a263d14f092a451a260c09f03b5114e8ad91530dea4562201c5ef289d08262d18eb483db4e7c2a8936c819b0894a9640bd8b5203340bc820081036304504898f0806020422981ed131e079c91d8a1e81030e4c05e8a3b0102114c10481ec88a7114c0f68a1129621b242b4895329620f0cc4b4453817a2862201c3ad13f50e4e1df85f9003a0be4139835e817b180c2f880810efe02f44948754817b02f41fa8f2b03da263c0f3808114220e4c7b38403147248ecc098a66880702040f6898f142262cc1c9c3f51e5600540138195080625dc1c98a5502ea209c86f823512b5100e1fa8f2b0806114c92084c088a70f542299241002a0fd47958027032a25e40ba88273116437a229c3f51e56490452d440387ea3cac7bc84d90806114c4bd98ad046a4542229c4d9002a0fd47958027032a0ff4ab7914b21fe033c11a81751299100e39d84d912f662b411a915288030df49e9420994022aec50f41ed83da26cc011801d04124cec22993de84271cec7e34209810226cc1048403042617721f6c5512a15084e2a8819d045a084c263950907da0eac4b243ed87ea0e3c20083ed147a3b0c79587632885100600a802700460074200876107520ed47bf886b1279131e11683f512ea28cc4cb876306fa3da45228ec328863caa201c9b30046007420183cf273e535c229c22b022d100e4d985c901021dfcb46420993661724040877f036608240f694332d1907b60f68a18841308244d941ed93660e9c7a981ec841f1d8c0d288ca83db083c040855f0b922844011801d078261641148403098e175446c88dd26f2045c9ef94d708a607b40ce855109c20204c3b98aa89c310b42af85bd0ec2232c2818a16898f)))) (q (q (ReplayFast.packedGroup 6 0x23d43ee87f10cce09ac1be808c881720fc7588ef308163bda05ac28105363d52047c0051ede1a7412682cf01920b6419c82cd06b20a9c319864f0a5e0cc40028f6f061a0be41ca80b5011e3b5c7938f3103fe0d045d640b5906a20ec94088770a0202d425a8ee88a033b6c25ac3db03fe0eba205c1230e023f9216cc0051ede1a7412682cf06620ce417c84b505b20d66286850b2b290b662978cae801300dc01a8ed6800b3bfc0ff80c90b020a841678009059216342588bc5048a0c3428482d908160caca9883591f963f540028fbe86b3123c1ac440b806a02c4284840b0262123c249975d1e823f047ee87f92c8620e473a828f04a5102e2848fcb1f9a3ce429a8495025a3efcb218e6e85b303242c082a1059e0024164858d09622f1416c8fa909263e8216cc29b195d00267ec8245001207fc0588035026203443fd885b0ff220e412789c301920c342a182d9081618447a2832b1f661e5c4e98ffc8817093c4e18fe685b3093c4e1869105420b3c286850b058a0974303864f08163e947aa83db05020b62205c70505ba0a1414d8f4a848b14047cc415f850a2eaa004c2a10b22163c1d1815f0162142419580091dca3eac7d7803503fe186442787fb01ae121420595311f39002628980091df63d740ff828117550026289815f07b60cac05882a10a12186442788470ff6214c004863b1db63d7c7aa803503fe001412280d68c770f6c058830d050227cc09888711de1057e15082cf01920b140af92bf1dad057e289830d006e057c41a808f04a609e47a5415f8162057a289c5010a260f6c7728f9107b63eac0ff803507b602c415082cf0192142430c884f0ff6035c242863b065654c47d7840b1f3918ee1628bbe8a2702c428986490c763bec7798619108e214c0048ee48c770c344384513861a21c42808ee305f209c2280c58f0b220a8417883a285ef08540a18236854f143428595908547085411d424593aa3d3a121c2851e79057e42382a2811f00dc146825280130a6c153400584860fec06486230b1a14242c082cf000a12cc0048e75092a023c1308d3f009e1454727408f81920b22004c0c9059e0b24064858107f61634259850904c232bc02782991dca26f47d440058492270c7b782430c2e00e41f780b1061a188c122850d0a161424287868b001239947728fab025a013c194868f0c3209847c8884b0e4a21843f888eb05ee18cc002944d0cfa10fc04781948013090c7b7824913861a2c058800902be04b428083291df60f6c4f945018b22163c1d1415f8b22163c7848e4e801309244e18617007202c418686230a1a142c28082990502391473c8e4f1cb61a3c30c804f065219241ed884b10a221341308e63289a19ec430928d122a21dc392867d0efe0ebc17b80090e8a10fc3db87b103fa057c31e863b0a26101c245967e8d171ccc28a854502d2077c058830d0a120cd40ff92c3176a2c443458e651f5604b430c92932eb91a2e284829913460a041bc8e5b06ae2fda121c2430817145428481ff17ad090e205861707de1a2c24789d904860ca477842439ede02c4439861910a21a3c12187251f29090e1218f5093b309244e18fd08d17092420589c31d0e0afc02286171ede1a2c01c80b11df63b7c34782a91096213c94687fb080e034c21f89d7823e048c05380671d611a2e2c8858f1e11102e7b7840b0f6a16442c78f091ded102e7f985150d16102a4eac4852a61274e3c08bc6867f0a0419f8cd2939f050cb0b49cd8a8211a24e5c0471c29270e32189ba937b145424a8d3e93771434285861d2b1d26ce38989a98d221ba24d3d61b04e51f562c685090b021f5421149a58082142c28780b72a8d268e77481c71cd1268694897db26c5267e1c58cd0913b17ac2f686e686b3124c7e0401d803a008c0894031806208540a383df1d2608f4b8082ee8063051c10a83df046e08541ef83d31d2617140a381b7047a175c2c085850b0e00c40ef8991113a10c41ac83a2913b019c9b980a6889f25c48528093a402124c902403187be051c10a823d0bae161c2c285830b023a4c920892907a606dc0499421038a24ac9b9819903b20be499b803100e6044c06083a28897112c57a403187a624ac9b9819905f20c340b485c50762154c267835d0746584c9b9842307460304971928302260ac402b803112e22272018d1a12402414490191830516113c018498fa3d60c74909497192e2483c24790b092e3123424a90ac92a7234c9bc941887bb0f7498a87c281270f7c7498147042a21040498715046e08f4b808929302a0f4c2eb8583099e5d8c2a681b712564dcc1b282f90332254a4a2d097128a42624a9c3232a6d251624690949257006400f811290931b9c97f88488fe7278418d8319063a439a049c3df028e0bba018c03104a61fcc04945e18bc20aa2453c5b32c9519e63b8876d07a517fe1cc8f028bf31dd496d45f182ca065229bc1f52b0d108621095652fb9033636f87c0802b17c450c80cd002a17e450e88a7141a13ec2ff8952802b03344b28a1f0be2286400a8a0901020fdc1fc84cf0d92134407a879d0cf228744538a0d2c7623649a385371efe1f0c4d98a01076206fc9a083a913f519e62d0855f23b6537200ac0150bff02041fc83f709a204344d980cd12ca287c26786c901ea17c450c879d0bf228744538a0d0aba) (q (ReplayFast.packedGroup 6 0x195222dc75f0f1e116c19c87f30f6e2d3a176c6210cfa5f54af9420d8e2a190410682ec8ccf16d4a2b420d81260f0432080bf023200c432187150c42177490d80f5076219f42308667109208349f88793271e07843af845b0f6e2d44a818b628f6f1584b90811b11b25baa22dcb1d2f5a31c2106c101108611842e283fb0e661e3cbed875108b6078ca98819d28ae166c3db820d18d22c742288b948f6f20ac08d925d11b2145c5ad96f528d9195654f8b2f186a2eac4138cbe817f04642e2801b0c421c54321869113761b9c3e387c90cfa02b408980bf25665f5a320c031012621040a282e32516610a049c0311082024c2668655028a132cb0e84650c861c5449186410cfa18742578ceb19751c6e963892128751ac610b85528cab190c38a86550dce199e1e182ee842f01bc10b46558126133438a86430bda195417783c112fa119433e46558e36195438a84af0d6200c4333471b8c861c5434886e70e364c8c17747458c4619ea38dc03122a618ec1e0865510821c5401886b10e3612bc4b9897d19d6184238dc64321dd199e26386668d631ac427984ff158d1ac656684f51b351a2e3458d9b09f2362a345c4ed09ea2b12333cd9b158e13fc8a94655806219542ee921a8cab00c42ee86338c66360a320c485089e1a44beb463b8e2a0bba319c3ab17b1024e01886430e2a1ba42f685dd1366195c36480f5059e18cc08c81450282024c33e842b08c918ce38a83cf0dd5131e263907a812712bc84080930c663662049c971012518ce6cd8d9509ce1faa308ccc309fe2a7a29ac75326cd144e970850b97162e242aa855b171914065b78dac896b1aec07284b084a75f6c129417382f605cc5be4369a6020da2259c55f0e7a4a54a02440b82ee30121d7d24f0f710996132938e85c309949f842d98c42187c9b142a78c4212aa152d4b704410a4600880a684d71db49f282658c3e1e5a129c8430c5a5d7a121c04f2ce1057e7d3960e82073c34a4d408f863a0c6c482408d9ec23d1413e8e8280bf185487186b080af1854b2b88e28013150c2a28362800b015c186805f011a002404780051ede163c2a187cb04a620f43fd883b10ee20d442e8eff03fe4b3c76783af07aa0f647918fbb042a0f4c1ca833b10c63e62047cf45011b023c02f8057000a3dbc65782b9011a3bcc7ee81ff1fc2057a046c05700be023c08180051ede32bc15c824302be07fc77d8ef704ca18d4305808d11e64ada0afc2cf02bd09962848efb1dee3bb431a95311022121421f94e284870b3c3808fea82bf1c6c5dc410380be32bc12e877f011e14342848755107e3bcc77e87811dc902d677b8fef0a2a3f02047c0b50192023c0808103008a03242c0808f0b1a0404259805f00ae2ecc0ff8efb1dee3bb47698613011a00e447f8901251a1fec203843f13ae2a9c0698143015e3ac205ac0c90b02023c2c681010966017c05a8e4f1cda39d40ff8495176502d6064808f020202d4081cfc9092a3fca05ac0c90b02023c2c681010966017c02b8bb303fe3bec77b80b51dda184c04640b5805a04b447d890125021fec15280d31db602bc32492a71d61023e0028f6f057232bc02fc057000a3dbc2a0854300be040c141808f02be02d415c86551d0e3a0a0afc10304f23d12047c103050609e416780c90b1a14242c0815f1dae023c72b8f412c8612cc79a8495059a5b720afc103050203242c685811dca3ea40ff81010966090c7ce410380be3d82046c6f70d0e1254358405f80be023432481031e7a0a6c7964103851a0a447d2408d80be341c0468e5705323cb2046c28d051e399202fc0051ede023405a805f049a03242c6858103fe040cbb0815f1cea04042598e6d048712545e9415f8a16143c0228d0a82bb1ed47f14103816a0a6414e810303fe00d4064832b1f223e94123815d1082040475f815f1f39040e0818fae82bf02bc02c92cf07de4a1a081c7b51f5104062c685090b0212c4a9840b5849a143428586970c52181a046c649011a0a6414e8fa4811b19240468e7105363992046c0051ede17ac02282610a16143c126806b055600a202fc05f0c923bcc14d8ee480bf341c72782991dc9015e77f80051ede0934046805725060b3c06482cd00be270c0ff8f611756023e13c824280bf193c153833880af07fc02f8057011a00147b782cf0192023c16682d8811f09344e18339054e193c79382911ea9015e046800900ae0c3475f92cf0ff220e47c18f2c80bf00147b7808d0012093434e805f1d6e4b3c3fc87dd011e3cf41428aa8811f270c1ac8f410f6a3d0a02fc6c9061a09e41298835107a20dc94087fd0ff6215476780af0246017c67f92cf01a60b7495e82650202040c320923708de1374a8284c2811b00147b7824d0d3a023402b8fa51dca143428581ff177e0974303864f02be3d2a046c50d0a16190c311860680af023c0028f6f0d3a0934286850b00ae193c303862d2732391a02bc08f000a3dbc34e824d0a1a142c02b860704ba188c05a8cae80af023c0028f6f049a0c34285850f0c8602d402b8edb1eaa14041ed81ff006a21e443b87fb10b24b3c75d80c125060ae412d8f5900521c0403382e1025a396a02bc643016a18cc0478caf016a00147b7824d0a16143c15c825b055600a402b840b00ce2eac0ff8ef31dee393c1ed87010c1604b401682e110ae) (ReplayFast.packedGroup 6 0x4541c981691b5a157c92880c91a360ab4303825d0d7a0ccc31584ae945f5e9c50dca2f144e286c51e8d70947f1c3c3da8782947b168c6d78a39159215a46d6855f11fa23744698dab263632fa2b4d4b10d921b7c2b48da0947328cc51bcdad1b563f3c65f4a359b5a12cc6af4a3387865442517cf53144a31a2513cf5318d128960f38a1fa47635c250dca1b0d6d2876c18879894373d4c6348a178b46079c50acc530bc501665eb80590a01284e7de853d2c5d283e273976880b301641df8a0f037e4f7cbc58a08942317ac5a48798941f01641df85cb141b0f941f1961f047128261d68d5e937f352c1f240599b2e01644df4a018eda1f4a4dfc50117ad038e06e80e28a030eac6c040599ae201645eb40fd89ae153ca6b405996b6016428080fd103a23749bc88d311b221a42b086b71b5a1d8c3f38cbf2636247c5048e408d6f4c8c6d74501903a23649a385a30ed21e743df86c901fa36ac4dc8da12ad6363427c9259197d03f640e88dd26f20f04c168ac9304632fa02ccb5b103a23749bc88d311b221a40d285611402140435b94ad01ea36ac6d78a13142a4c8c6d6876306fa4e74aef8d8d02e2016492580fd1b411ade2d18c9f19464c8c6508fcf18811406506881d11ba4de446988d910d206942b086b7295a03d46d78a13142a5bcc9918da11b5a140407e95df02e2016235bcccf26f2234c4df8ca326463284a8487fd24863104a0c87270a9a325403d80bf0d6d28361d883c3281e328a504c2f108b527ee50089fb19012806b928c6893f7314ca07498f931e47ac18c831b23125f6c88143ed87da4e7a061c7ab03ea17241e7950b0186490a4f5d33f06ea50a24d0c9eb1341216e340885a93e709fc81949ef859a0b14b9c966693db120c2ff49eba52209024f3c6cf0f3a16ac356846f2f6622ac49696a6934357ac4d094cb26cd076e11381b303b527962d993d88817012cb38417382e6102c58449e189da58ea4edc9db133d277e4ef838106d62cc24efccd306de2cca4eec9bb0a5d124e249894493b70e0c1c0837f1675222e2b0888a933f0e0c5b4899f1ba5276604085c52b65275e3b18b428f931f24394877c93ab17bcc0e48f7a2b2420489288f1229918e602d863911ed0a36146918b205e0a748b949d38b06161c06349c78b0e0e8a4ddc9bb051a39ac4de91bb04f2467a4dec27b30b926ee8c0917305320a048178e6b22d126ce146918122e60a64817428d93664134146904493670a4c6a343f787ee0fe4267808093470bfc95d49858d3a1bba398c9cb08c50986157800f04c10d7638f86430e4500960098025032a4eb21abc35d06ae1cc468241d59bae07524b8c4ef07fa126a4b1c55f0b9d0fa61e283e8924711e4b244915adfe2c12480c6910e224b9a47ad18d0cfd23ce14c917a91d323a4841828f200d23a614682992005238e0ec8043032521e6adf905890ef0b3c099812720d121d62f594d290e34c8c1e1867b25561ddc3e8486d878e261242dc85b21ca446a431c3791aed216e42d913b04f6444a42dc27f0512444242cd01904fe406a42bc3e507860f941df8cc707ca0f0454a485589fe568c914413789fe04dc9144851836e5d6241dc83b06bd213ea2d96cb05f220ee327883a909b13fc3874849a602341a422c65512790c4e1878313108a2aac008964c86270c3cbdf97870bde59f441e430f86260c3c4248319063a443cbed9136862744d49d98313062a436cbed9140909344d418d90d8908b2aaca65831e907f17dc960483d907a0c9418e9110907b450418c9114907709c413987792ea120de2f78262906b1eaca3d47e1845e026c0f147df836a21b210fc1b3043e51aa28dc17b0a3501663b1950d06fa1f9c0b5872700b21f7c3f187e1108a25fc4748352904f49744bd47fd8f5638823fdc3bf045e0f923f5c7592d6645723eec8dd11a6236c92e855d0a2e11343c147d7876a34ca29dc53b1eb51f1e0ef81e3036608f23dbc5150f711a1607a89968cab4de44b1864182d2073231dcbad071a2fea061c543018514e63af8539292914de3b694548997150c930937488b70f3c29b43038656532a176c6f310e90bae3098039080d085e37994e2841b030408b41418282416485c8127225505060a0812b026640320a0d01d025242da05fc71508d1024e15f928a811b1c54046809302820bba049c08d0126188438a8643002a00c405f82eb0cf60834124805310860afc08082b10006085c1768302842f1b9c37586990d36552410b81f70b310c0e124864327ca4c3c9ae95310d3612c2176c84300a6092432186210cf6161417686e90dce181c9ae95490f920c0c39842ed8c42014c321867b10861a1410b86eb27ca5f6c1959081224a43843eb9138842f161c2c2810d0dc239fa106c715017e05144208031041a177410b82ed19d6330a176cceb22a6139c65e420d8126188438a86430cfa19ec04682eb017e05144208031020e043433c820d10921b8400a879313ca4d746759143196e2cbc1c08cb2842f33ac660420d99d6271a05fc08d0c7502b62da93d8811b024c31087150c8619ec01886430e2a024c31085dd24360f0400a83b1041a050405b8119003602fc10b81130b8a132c33e82ed011a1f24abd850d015902364be87150c8619f40f08141016e044c4b988412c3604642e280f508b602b43c98733011a))) (q (ReplayFast.packedGroup 6 0x49a4a5c4d8d882a14aa6c5c5092e724a726b8c4ed24b1357e209852a9a970394082847d0556496a519ca330bb513162ab84d9098935262d996f09a8f16f4aab4c5398a60cca556c2f926b20d7c00482ad26022ab2248c2ad0556181c014877b092134fe0c5825b066134f699c8d72928f1aec173894722ea1c7433b88109a670d94a788c409a374dd4ad04d178ede1daca264d0b875a31e2684cc4106cd33fe99c8b5099eb00540144ccba48256d265fc6d10da61fa2651d44b08a132867bb96772321327e1ea83b519ae317a52bc771036e295a64bcc4106c932560428cb4990305a498e4c69836a02540f04c53a7f60cc2620c55326025e7a61dc1cb01ea614a5e2d4930e1d22560bd889497171e4c96487968ca74b1c0db82f910be0d940148d070556194ca0983a29713070449092c72e252e063568d6c96df1b7c923405f807e017a487c557121d2abe35e8aae96b7089ca1e4b49af9236da598d50b16622a523e6c1bf1e910f46c1e81bf07a21de4555864f254e1f341104b3b8b524e9c993898296631ddc9364af587da08fc0a38a6295571de41e88ee6955308fc1f64a5f94be4db254ac3cf2485298ea858a5f879e1544a6b43a5879e07d41d246b789be1ada191c041064603aa205c2c708160b2221ec019036210f252dc2c72d2a0b2251cc5c72e8a3bac4514a1f8bee287a51bd3712a7528d698092a69467161c10c4a2782f653f250fc5fd0dd1285e086952a942b04349be484f8dd21a4425743cd879a213a504d577022200a22b8c5bd0ace4d6c272842d102a22d42b8820e910f0ed444349fb879e0d1a428c22b07d915a61d583ff80fa360215dc47f0d4501f65eb82bb144e01f21c9c29d283d0aee15d807d14b6365c1c989fb0b5a1dfc0f38a1507fd0e4e52d8d9700fa0aec4288393159227ec0f38569143d0e4e03e8a5b1b2e0aec42889fb14660e4a4fdc1b72f4e1fec56480cf09ea5dfc0b48a09077e0be408a877506c52146504807d1ea631a44fd8851142e0aea4fdc2bb14b6365c9918a3710a301f452d8d9705762144564955b11ca201427a80cf1ea60efc9ac945b07c627ec9d782cf2d0a4a3c1598169027642c4844909d2efe0a4cbc1485180fa3d4c6348a3914b601f415d8851142f285c6d748519b2e21449918a351ae128e63fd807c90a33d4c634822f10a216b450b8daf045e21449918a391ae1261e8ac82c121010aee4c38a5f00fa3d4c15d4a61abde0b1a52fc07d302636a24c3d75500fa08cc6d447e183161f82459c76109ee1ab43ce85ab116501f65eb8b5b130e229c4c3807d0bb90aee5308c6880fb261c52d8235057601f42eb84310b0613449b9961720dd01f64c3823500fa0f7c1df83c314b62a546cb8ac9019e298c56497f714be2aa2531d05909e2298a54acac9010e298e5318c948577261c11a8ac914b6365c15d8cbe94f310cc37742bb810a2bd203ec07d130e08d415d8a5b152a29e42eb84310b06573c26882ab26e65a0c8374a7994b629e40558ac91b2e41642788d8c952b333c17282351b2e02045558b310bae1614ae78a9503a20ab4c32871f06ba1bba598c2351592365c53c8af598d253ec6d04aab82320b9456480cf1553424c835812b21592a5635c86730e45289600697f48577261c15d88a7845a177235bc0cf0b5a11bca57984085770aec5ad43ff8d6e36b215dcdab14b6365c1ff8ac9114e261c3568a95057631a41d68d5f1b5e4ce42ed819f1ae1229e6d58aab07fe296c6cb898700fa31a456486ad057606846d78a2515920efc453938f0ee209943cb8b4907360d7c66c88bd855a3412453c8bd0d5a13dc6c68aa90bae6054907889d114d2aa65548e3a85770f0c27b80cf0bae483c85682bb2b9d2aae1ff8a5b087e2aac5988af5075a36bc634843f2672357c6b882f9077e1dc4132835f272a1e5a57aca5b1b2e0ffc6d5807d1592021c21f80cf0d5a2bd41df83e301564174160900a96630ffc4c3932325fa4c843af8af5193e38fc0d094371a112bd65648dad2b2e35c2554c1e70b8216b45544ac585c60f9a1ffc3ff130d2aae6cb8ac9019e021c84097f720452aa66d693b11b412a9e172948c94d31db4b208ec680fb0f5403e49fb9b2e1b0c0778d492161261e4c38bd69227033c489498796b6296c6cb8da914d227ec1e08d1b30022b244c38d70952b2b2452d8d9707aa1b0c6a4807d2749261e4c38cbe94db18f402e4a6993f62824506c1bf27be0f04bc549fb96b628345348da913f636ba535c5930b2a0e7a506c3bf141929a66d49323075a4f245348ddb1b7e5acca864a699b524f2499187ab0786207446e937911a6333c53494b12d3a1b7c04087fd1ae236b468f8cbf0fce1c9c172825d2c1529a652d8da927924c8c6cb8a378b5a28dc6b843e984520b8c1f44a678762525a532c7990ed61d6a531ce35267237ca530c1e7143f287c6d74a5ba482296a428c3bf10a1297e9b9950e94bb486c1f24a5b890a296602c8da894af1e5452ac1df10e60d9a4f8c5a313e1294e2c28593095929461129766949f1aec8ba96430e45292612d8920948f1d84b17405980b22f5a522c22326751f362cb87cc947b0f1cc014a2f81ce521202cc0590a01286e311862d0f290e4e6b88dad157636ba02ccd9700b23d4c6348a2f14360efc84281b714120be4a2d800907360d8c62c93010eea) (q (ReplayFast.packedGroup 6 0xd6e101835a9d9f1ccc39d8ecea0330a6c8aa4ecf9d9e01f280bc29b0502447280ac37b23dd40460c88d8c86e31d8c1b8500d875635a25ddd50117ad18ee31d837306ee2eea805c09f03bd4026494807ca00f23142bc985e97c3033c356897087034cbcb64872286d70e04582836b160d227e2ab889e87030dd41c08be081a3071404280d09f0714441d581751f0522ce5cf88b317512e1e0ec8b86a0071dc40db8364a0030eac5614c298ad230a27e8d49d2a6a37ba6a3c5a71fa1323e6a388be9483156c0ba81ca933b29041d5899c9913323c1d58ba0973732241d58b9a8f0344c43c0912c91df5ab49164207838a23bc1bc8dee8387079c0e182070762569a7f5d5a513051076073841c9fd33bc46c4412d825a04cc84f473f95e22b2439f8ad49fcb4a0cab14ed7a83a3b5a08ec9e50239313e1dc8c4e9fc7335c0f3923c913f169444f4fe1a37a423c097903c9faf0eac5ca4fd18b56365a7e6c3ab17bd3f2e095813120013f1e09790649deb3bd45a94fc387562f727e0c3b717293efe1c596969f770eac5e64fb387562eaa360c3ab17a112e634b82b509721b0215cc2b925153eae0d08561295935c62cf8d7081e71a4407946c58c520b0c36248a98d2e0ae43148260827b04f44544fa58b8e17fa7d1c0ab2c2e011c2314fa180da118a3eac461008e19f43ea96212319058631281609f3b188c03bce8f00eb19242f2807700e912e62f585ed097209ca019d28d00653e662a895fa92df02ec15b896e9f2b2b0c7a1c3ab15053b9e7738bda926301a4498478f808a532a048c78f288e3d0a02dc05b01213e462c292b09f0705cc5b34f7b8b0e553a251c4a325b929e6234933714f101d603a95589ef33d3c9754b838706182c1c28b829ee31a74a8d4f6783ae154a796cf2d17b53d961248d1a9ec75b8c5e74f618b6a0b627aec6430c961e5a2fbc5f72f453d560d08fc29ea309249ae96949e9f1724c064f4da80208827a5c64b0ddd19fe32186230cfd0366490836481ab3c4c5ca400181aa000406c4091805a02427a4c9292a613d1603480a29e87029cbe080aa9e8310fc2124f3d823e044a79dc03725ad3ce615995b8807f5e6401f8e73911e101a06bc0b11ce6035a72fc2b72605177e10a897c85bb1c0c0958e5f05ba4a942ef4f378c520afc4374cf185624a0a068ca7f15fe021c5d840af815e04840684c9f993e33c279ad6a11b0513665e98bd509b22f4278ccf1916213cc6585808915fd3cb65e782d715052cf659e8bde9df73bec6da4f27989a306a78ccb15189a2c5a789ca8301f62f5254dc3fd15353c4660e83fd18293c363568c8a9e0711bc7814e73a5261862261c46f098522de7398c8a898713742df889b116e24ecbd884c29e07170444d882b116e523a0b1c19302c659ba780c28322d13bee3678da29df30f14bff4ac59b960ff46e44351aba657440dd97ae864308bc5624317862e0c841a84ef787725cfa734c5091cd122e61d58d7a81ff03fc367957f12b614f445c893f29fd3bd6043808519c13bce579808519dd3bc66c286cf1afd2d269348b489ddf05a40ba936900f9279e26e89e69ddb205c9c44eeb8eea0c1ca224ee9905e24f2093c12708ad3b9e1d58d849dcb06dc97093670eea1cb41b14ee38756355a770c3ab1b0d0dc61b8940c9dbb0eac6c44edb87562d4a76bc92124e13b5611f933a929b1d8c1bb878a80cb0284234406380ca018c4a642fb810204344da40ef830a0beca4140e981de16d40744ed18b462b347e78a9e9d9f16d4294467b85b219ea763d3692521283e3678a0e9d8b2d447e78b2e9d7f0b9c07281589d77298ca858a952d2604343bb82ad0dd13ade4fd939f03da06f436f820c9d6b16a42d68d969d634804aa990ac9d5754747614b49956e0e82481c4fb1205276e26f97e292bb2d246c34573807a15ca301c60312b90fde1fb8f628f93192c3e4460b87aa276a176c60b05d909963b882649d27137ca5743a58f560e92175c49505d509b63d6826c85c315441704e8b865657724c8c1431321260e2d48982980b01f46024e878db61b5c36f80810c0d3a0e2b394789d031dc4c074e79999e5ef2738c5f72f4939be3b79834841f159c107425180f6094210bc635042d398e3bd8e629cdb4b642344e6981725c1a733c1f50b62170c28482f9037e0f2c66783691ccb1eb4b5f4e638a9a1dd4a74439d8ace61521b4c39d0ef60da2241c1f50f560f3c2d885090b86166424183a0893305a4b5584989cc316c40614e5d85fe520a72dc2310d8d1a7e0c8869e830f061c92b4e59844606cca2442bb8db20ab415d4e578b8a1dec9d1447d88fa4c2420681872f1938862378e209c9f390c724cdfd2672329a720c753083e611271dd50b14c62a543bb810d24da5a4a3a3c76d1c761d1c7204e45821a491a720c76d0f564d521ced269073a181a71fc19d039536a69638da89b5b1d440c796a930ea078caa88dac9c771d3433887909c6b02042e2987a9c431364a5f4ddd875a37726d7c7511b5d38260c6869e9be70e6ca0183a09bbb370499c8ddc9bdb0eb462e4ddb8aba2c926d7d3f11b5d375e127941093d70ed44f54dd38a1261426e7c7512fd536fead4955a9b5f1d440c798752d52077cb1587989b571d440c78dab30e936b6b1587949b575aa4b164da98a1224bc2da8da1a4d25e826cdc76f26ea) (ReplayFast.packedGroup 6 0x237446988d9268e0eac6b48d870fce537432b86c90e410da617d80fd14f607d44e2807f0b920f2c0df93df05f2333c0828109279e0e7c2c787ad07e615a49f094910052096c19b875306d10fce40e88db24ba0eac9e58d8683fb01fc07e8a7b103a23749bc88d311b622b41d581fd154215a420d8a4b1be238cc718950d0fce0734b5a86590e721cd40b88e0d152e07fc70c84f307e5106e40e88dd11a623649a383ab1ad23b84a6e8d850d923bc4b5a810d248e35ea0fec2fb01fa29ec0fa89c500fe17242e583cb037e4f7c99d82f9199e04140848143028e04fc08693cf14d60e7c2c7879b03fa4f84a48903504b60b3402a841b2ce507f640e88db24ba23641d5856908a2260c39983fb095a3a9c34f81fd1c311a7e375881d11b24d1c1d58ef10f7e612482f853d05322d1a07ec9c501fa4d0c53d807f154a0eac40e88dd26f22acc0d2875105f615845028d89196e1a7ca83938306f235f41d88169039e35c49b3807b1af64f3cae786771b1a0bfc1558e6c95674d0c6b44aa5a01a11161d58d8102ea4e0c65b40fd94f601fc1d58445140a4d0c40e88d9268e15841d580fd1ad107f61d58e310b4616ec3758e1f08fa3fdc910846f2efa1ec40fe889681fb0bec6c48d852a0e1da43ce89b9076253fc6bf86c9021a03f2222d34314f6207446e937911b6497446c856100fe16ec80681a5268e0eac6c48d851b021e743b489b9088a53fc6bf8d7b0d92391234fc7510a1207d42e48d4b26d224bc2da869f154a4f8431d843b1e9d2abe0a1823e830303940c04aab85f62562552c7510a1216d4497863b04da3682550c3ab1ad2547c6c34a7b80fe3b6a4e2c07f2f89255e9bc982285db255c3dc82ed0f05255e39c8735197d01fe4ab807f1a4a0b944e28caf05ca207446e937905d2608c55949c580fe34941728a0d1a2507b639387e703da0a2c8cb495780fe34941728b3e92a3033c27a855f12260e4c09a48f9939e3d32114d6fd11ba234c46d93350abe168c2dd873b2fa21ee43c181fb09120bb20f6c3930e4d06e61e09496826f13d4b08407f80fe04dc0fa8f811aea06e45af881d11ba4de4c118cc2837301fc09b81b9155e2b320dcc07f026e0f240f68229159905ae3a98191067101fe47c816b037204dc1e483cd09fe593c46e937911b649742d1895114264f2c2b48cb50e4e01fc04384ff2c9e236c92e93cb0b4623749bc8a1311a622b44e28cb516aa0734a8687e7152e07fc39c87350cb20fcc65d495192a20b54662495189fe593c472880511ba4de44a88085198925462b084ff027621540ff8c3a82bf0f24555815f2f2523e647c85a3026e1f3476248f996c206e653d813682d704dc0b581b9155e207446e937911a60f242d18ac70f9a2b3c667969308b60ab415582ff11f23f3ca8f81cd2a1a5ad44a8856902d21ccc55285091abe36349db97de91f3207446e88d311b649742d18aa112ae58bcc3589531f5a4f2c3af816915c61ccc2b48d8d0a1223e4a008910958f1db483f8792955f0f24c0041b9aee604da0b5c137037229ec53a816b16c106e609b8a7b0b46571c1e481ed045206e20f6c1ed1fca5a4a53dc3c93005034608f80d0949f1374c2b447d8de23fa21c4c3892dd10fe61fc847c936b26d491c4a3f87565c2a4e4c2e727090dae1d5836a840f0e2c10348efaad223ba4d0c5b1134102be01680ae85771ebc15d46cd80fa3222248c24d092118ee2a18d9a873b0ddc1ce435786ae3a3a189c30d062511f6704847c887b143c21e4639851618e20eac04303a9132e2a484ca8bd31dbc73843e985ce293a0dec3ab0c7506e653d8a711f9e29da07ed4d701fa06f42c184811b9d060655782cc82d7168c1f48ec4826f04dc1678d24826f04dc0b58b5f103a23749bc8561141a35d45669821198505ae09b82292ece35d489982e3037104de506986f147e04dc2d18ac716b213fc3ce881d11ba4de446d88ad11b24d1c2d1830d192a06943b4972b0f7e33144e289c90d961b34460950d2bda1ce439a837d0e4e07342f4807d1972591c03f816b101e32ec0c083f2992b35dc5238cb496b32b3c3b0962f153d04de83f85a3268604dc563cd7915a25cac66341378f320f049f894d7258a03d440e88df121223649a38ac709fe325409b95351c7e07fc1a094a8947f61bc5ac8a7516c62d8427f89f10abe1d8459788dd11be19844698909147d2d66c378b589c7f1e648d686572f8d2d669a18b58992b325427f83c1103a239440288dd26f2158442a961101ea35b4a6b8eef1c7d2b1e5608769153e207446f890911ba4de446c88690ac24e0c0b48eef066a2b1c17884f30d5a247c3874b598782168c53a8b5116c613fc4f887690f3a236446d88e5268e22b440289b90f7e2d64364908701fa03d4841508788da11e49d58b56a107244c09c8b572ad62d521a7c34f04de06f4a6b507f8e661d44228807c888b140c0ba8983119611140e550798d7603947bd4c9397520eac6495071836e4d02835d039205e09ec826506589d2383a831c27113b9415e117942ea08f0e449f650418ac22c0a558c555156138a63648e292a290e96127824d07492446126896d1221116604584f90cc6116281ec509188140ee3a8927aa06b24440148105047e4c2a17ec74905f9282600a9370898306cca4184c1141140ce27d84f51c05406e603817f1745)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcc0d7811f0b96081c03f805d07561ff41d68ed907620d1c07a81fb043604440878d570366172442f818f03e25a34805802884375bf446c934729ba23944028761023e081c02e85c907563bc407481358b460eac6bf8d7d196e13a406793f9026a506c14e8b4283f7081c3fe83ad075607ec6ab82070b96047c76c83b1068e043c08880f52dfa2394402805d10be085e1d580151af600a47048d7d196e0224ae641fb840e0eacb7e88dd114235fc6bd93f3196d05e62d185d111ca201446e88d311b64cd42dd97d10e762d040ff81fb0f721e0c29d941b09121f7410b403380fe00cc21f82070b4616ec3ce87fd0ec25bf446c88db268e4cd4a6e85011f0e5f4439d817903f61ee411484890c2639ca019c07f035e168c2e5820707562ac42e888dd11a6236c99a88d9268e047c2dd879d0ffa1d8476c94dd07620d1c07a8033096e140428197d10e7608a40fd87b90f06561447d88970d1218d436a40338b460eac55885d111b24d1ca6e87610f3a237446988db023e16ec6c088351f0e5f4439d822903fe07ec3c188ff0a76122401941f18a1206cc9ef83cb1cae07c2074d86301d106be1d58207155601740d78e59158507c6953945a835f081c03f805d03660eac55581af1c662bcc71381f504464d3c52294c51be20dc46ea885f27820d5401441af835e081c02e83ab2b5a2b0c10d8a4507623f420d7c2070a0101fe03f81a9840e106a03fc2fb00ba07c4201807f040e3b7203fc05d040e06cc2e485a3075606a4284818f1b561d44c3a97e72d52215403f8d5f0ebe1dac19c83f52516160c2c28587289a4dd47378b49055a0ec435186c90f8a25049b0955b20ca174a0d4c79d268607d402e885f040e06cc2e583ab002a36046b485552b5a1da4a8387bf07621b241a380f5035235fc088810f0052062c0ef834f008a0cc419c8d1506021d3c5a4876f0cd6594a0d4c2070756360491788db24ba01740d984e90da61b4444082070756360491788db104623642aa93431ad2541c3b48a07140606a41d597351af506a645a83b10a064d0c9bf97f1035e06a41a183490af211d405e87e3119a0d3c8ce48818e6638f40ff872b82d25b5429d4403840e0eac201973c89770eac6c08a271aad100e02e82071b5e0eac20185551b01100e02e9343080607c42d182070756174446c934700ba217c2e58d85002a36243b495071a2a53fc1d8847d068e0444087802904b60bbc13789dd196d0bee02e82071f2a07c617d81f087f30b9c25d40e98b6a10349b283f9095a1cacc4f80e890fb3794a1c8ce290f705bc48e4855831e1d44c3a96a928fd20d6b6b96de90333794671837b1c0637946718e0f0ec653023fec2071dc11ce61d587388eab07740ef955d170d1ce69fb8d568e6b081c80046f394c20b32222c5cd09f2198c4ca4403840e40321f9cd67096635e21e4d143223e3c8c14491550d02100cb01918686d31bcc8e342db956a4382103cf5300b905c612785f3049218143aa833280ff1dbca2f405d8756017403f8369103a05c42b0820682e3172c222805d1da901fe1f9805d875a0da403f881d0e72017446e93790ff9017603f82db0792600c1b4881d0e7223749bc88d311b622b446c81f50f5611142d185bb15a62b743f39233039a1c9c1be860d15f205c402e86f11e2e3ec48cf8e830c71017603d92330e6a1f9c30686570ec606944aa856115b65ad432c8ad7152e2b6423586ad09e60174b524739906a0b6a28dc01516910eee03892a70bca2842176c08505aa215216dc3ad05b601fc6b342db875a1ce428d881906d2207446e937911b6497403f8d65279601f43fe881d11b24d1ca6e8ed90ec227dc4fa801513f21bc43ce81f511ba234c46d93350ac2080c2d183ab06764f7c1dd80f510fa220443d88e710a60b6c6ad94db05da357216dc81d11ca20141d580cf09ea244c09a808505b5206639c851b06d2207446e937900fe168c6b28d63142632ca28dc3ad06d2207446e937900fe146c3fecd55304632ca28dc3c10b9206fc9ef87711d020d9c03e80710a36114239cc44500fe1a7e1d68abe8a371ccc28d40ad8a1202b21b4c3ad06d1146e2f287988a1706fc1e285c909971dc481e8366840f23749bc8206897719dc3914445b0de01fc20dc3ad1dc50fce03f8ee287db168c2e5807d0a161d0c28d436980fe2d3a103c96b1ad107f61d68b4e839f0b9c4b286bb01ca45d4391835d093e5e4420783cf0ff903f62849079139224bc2da84cb24c2568203fc07f0b9603f4b4981fd039e08fc75b41cf8b9603f403f81fd15ea5fb44e29693055a0aac22d83010f561f340fa83cf1e2e0eac1d28a7b103a23749bc88d30ac2168c4b283ed06d232dc0d28207039e01ec045856d0cae5c44a0f8e0a86d337bc66988191bc65c44297856d04b6050c7a641fd81fa01fc2e58aa9138a3aec07ec5cb00fe03f411f933b14f6207446e9379075607f479083691be238cc779872686d3207446e937911a623649a388db0b4616ec1d5900d1dc2543410787e7039a1c9ca6e8e830f62195c0fd807b1af612ec99b8d7e83fb01fc1d58d8900fe172c07e823f267629ec80685612a0e11141d8875127e248d207ec1fd00fe03f453d881d11ba4de446988d910d215844e283ab06d20fcc6f88e330ec654343f381cd0e6605a419a82f1123e33ba1f9c2e7103a) (ReplayFast.packedGroup 6 0x31220e0c5550b46174446e937911b24d1c0198b1d2a6a4e840ba907f0ebe14f40e58c3928aa022c63e40ad80fa02b49918ad1026a168c2aa922f038209867e98ac083870efc83840ad868602b403e8555245e236411785a30382070c0f3826104ae5452130c5a300fa155491781c1264635e20e1d3470236079c7e98103076259b468941a990c206a43ed40ad80fa0d0c91793230aaa168c0e080ad1aea578c6dc40ad80fa079c991803300fe35e4a8a8b6302ea4e0c680407fa45e236c99a925d1046236408d81e70aaa140c2d185bb1fa61e744ff89fd16a2017444b81a108a252ccbf989830e6e1ed401c848b00fe5d6c25e84730ff202b446541c191b649741b888d902364c8c17c83bf28b61dc41cd81c318a64d0407a8a1b038225d413985f505f609821a1c07d06860d2411797d3264600cc1a38c71006631b41178c690fc215541aa4371849e092462943558ed21e7401985a3136200540148371076234a4b1884e706aa318a1b8c03307c20b8c6254355a83a319a1a4c07d06864c8c0198b1d02ea0d249c18c490aaa00cc680950686930d0c1a3c03318bd0d0e03e85550066168c17c83bf210a0e6c9a090710ba2236c92e8c5306860efc17c800918b21dc4a2d8f9d19450d0e4b38b1b05f70aac52442298ec24d1c2aa85030b4616ec39d97d129ba3e1c3ce878302de18d4307889704521a3447d885d119e0bcc468425787620f9210dc87504e5085e0198c5c841b198480a41a985ea141a09ac0331531043e0198c6e81d35cbc9c740ad8ece23aa013c22f18d25d14bd48771263a007c008802702ca03642f4827280ff11443a0922f11b649744c181750f3a237c48488dd26f2208c46c93470aaa140c2d185bb112e5fcc01c80b301a61fe43fa928d08ee28b420386cb29fe1c1c29e844d039501763a094ce806700cc0d44059875a2b52019c05d00b202b410385cb031e06bc1d2885f2f7227ecb4980f5018201fc36f811126da00cc08788fd11ca201410b897904ae25949db85830a6900ce02e81af0f5601fc10397b9079e4c4c42f83ab00662bc44ac8ae10abe23f446e8aa311a6550ca0f8d1515d6195c73c933680ff081c02c805d035e172cbdc89fb01ea1eac98981f5075617242d1807f021e23f446c88b5041a04d4074850919c25fc4710846d2e6e206209ac05900ba06bc10385cb2f7227ec07a810f11fa01fc10688dd11424c4c0c793f3043603a62e4805d00b202b40d797b9040e0e9401980e90b9627ec07a810f11fa236445a87ab079e01fc10684e90a7204d210dc8fd11ca201446e88d30abe168c1d58de3287225443999369103108361d5820719ca0eac02c805d035e4c4c1038de7021e23f4472880511ba234c03f85cb2f7227ec07a83a5015a00cc2e4954312a238140748e0e80ff081c02c805d035e172cbdc89fb01ea5a4c3d5931303ea0eac1d2818f015a00cc2e48af115c22bbc2af88fd11b2237445a88d304362bac0748aa315da50e426d94610e6634543648d5f041a0ab4b0c936c80b3081c25d807f040e172c02e81af2f7227ec07a83ab2626043c47e88dd11ca234c40282fb00b237a44a88ce685f70bec02e81af040e172cbdc89fb01ea01fc1a180ad0dbe4db42a693c30756043c47e88dd11a6236c92e855f0ebe4c4c01983471d4e338c7c38b410f060e9c1fd96c12da10d1e47e88e5100a2374469855f07561cec5a0887d019e506a17dc05d036606bc10385cb2f7227ec03f8343015a1b7c9b6854d27860eac1d2885f0f5607d42db89d92bea043c27a903300b2027c17d4343840e0eac6c082070b9601740d797b913f65a4c10682070b9601740d797b913f6019c0d9810f05f75f440b481de821f00cc3fe407f840e01740d797b900660eac5788ac900fe157c47e93130e76237457088d328722a8a056c34705f606bc3d581f5040e0eac9e48343015a0d540878d7509663742087c1af00ba0d0c17d81f50f5602b41aa88fd11be242446e88d30b96081ca8597b913f603d4087837107560e9454a86e1276e4f24aa286c90ebe15341e784ff256a47e48d383491172104c3fb9795089e338a1a4cf9b068235a21a3c2fb021e081c0d785cb00ba5ee44fd80f50f5607d41d2885f08b65a4c1808a95166202b41b8957b1c8257d217dc033040e0eac2b482fb1c5e0d1c6a78dd0868f06bc02e83ab040e00cc2b482fb0b4615542e888dd11a638bc9898d750ec65b3c5a042fb85f60eac103810f09fe00cc2b485550b46173c46d925d0e72361a17dc3ab040e06bc2e5805d2f7227ec0198d15074a217cb49834706920bea1b8c3ab1336244c5214355821e081c0d785cb00ba5ee44fd80f500660eac4ae89131c2d0d262188111055a1eac1e781b32a163ca473c8911276e105c232432d865a1f7a1a3c1af079e1eac1d5820700ba043c27f85690aaa168c2e781f526263c5c46e88d3068e0f3ca85875f23f2469cac48de306822d021a3c207035e172c02e97b913f600cc2b483ab01ea043c27f85550b46173c472880512ba382c09c808919d90d0e0d782fb96625a4a10dc5092ca23884236973715d9043e02e81af2f721cd2019c10f040e0eacbf68a4d006507ee3a7833883e31af4a7b841c826b23944028134835f081c1d58a050065043e10383ab140a1eec019407f840e0eac5648ad50e7e4cc2019c2071dba)) (q (ReplayFast.packedGroup 6 0x15542e888db24ba0704af18d750376140c2dd889b08da236408d88b512b64d1c0818d6f01d235ac6b6956b24961b2407a810f0f7d06ee2aa85a30ba2236c99a80cf0d5a252c3db8c5481d3002427f879d0b4601f42aa85d111ca201446e88a111b24d1c01980e91a0106a62d1807d0aaa174446d925d038201f42aa85a300121744472880511ba228446d88ad11b24d1c0198c5f18e231b40dd879d09fe318c4dc8c67035203a461a41bb8aaa168c2e888db115a23649a3803318be31c4636879d0ed213fc4dc87bf18ce1b240d484312ad6135c63280f512260b5461a41a98066168c236847927563192074c0892e95023e03e85550012023c91780e9169e168c03e85550012172c019811f047248bc07488db24ba095c0d488dd11a62d8439d885728722d420d4d32316c6578c5a8410f8a7a52b2074c8dd26f2236c41188d90236079c0ba81a129665f2cbf9408f806631742d1807d0aaa172c0198009023e08e42e888db24ba095c03e803300122c740ba85cb023e08e40478856816754d462f408f8066013e9c18c5e804f00cc625400980fa009c00480b31a9e2b3a004c04f004e002403e80330b46043c0bd8905011e1ccc18a80e90f2643e4b1e91d6821f4c8c2aa85cb15be578c56983bf0ee25d5411c80e9036e50840b48a548167009c0048abe804f01f4513802680ff0efca4b4027804e01f402780090aaa02cc087822f00fe1dfc3f541a3a45e237446988db11b2079c2aa8fd31442288c114407f80fe35949918d66821f48bc46e9379021e1dfc0d1951f169d068e5b28a7308a1043e17481a3035237145b48175021d06a691788d902364c8c6a68b6a834748bc46c811b0aaa3f4c6a68b6481670efc69a8027804e289c03e4027804e0024059807d245e237446985551ac6355498d8cb2804f00240138d64826b37847e98dc4821f15540d694ad01ea4944064922f11ba4de45b481cb00f6054a059c7fb004e01f491788db24ba0fb419d802700fa013c91788dd26f2236c46c811b001215540879251120a168c92e85550a3200e41f781e70a0616ec39d87370f6228a45b4889b034252cc24580b303465d6c0d487f8821f0024b70807c81a7038406d871b25a5009e004807d004e05ec482808f064a0c54c27822f226a444470890da804f009c991807d009e00242aa80ad9ace01fe7e98d54804f0cec991807d009e48bc46d925d11b2046c0f380090aaa140c2d185bb0756009c03f889516d649444828519281e52cc3d880391136122cbad83bd0fe901fe91788dd26f2228446d85552dc2494448285a324ba155428c80390c2e079c28185bb0f3a226c24580b301a61fe494684071ac62d3c22c8cb2809f01f40048033144e3172004c009015a01f42aa85a3009e4f24990875f0ba223744698acf1582106c54f404f80fa00242d1804f245e236c92e807f15a21554130407f8aaa0702027c135001301fc05682e9286a01f4027922f11ba234c46c811b03ce0ba42aa810f001208bc3fd83e1076251bcaba819d0a7a4f140dd8cdf1bf21cec33287828377046c9a381028013043c027807d245e236c92e85a3001206ec9e58b62837748bc46d925d0aaa3f4c20b410f80fa013c91788d9268e046c0f382e9021e08bc3fd83e10762040c201410f809e01f42aa85a3001236ec7e98d7680130efc004404f85d250d4174807d021e013c11787fb07c20ec476c8033190e1cec2aa8c492b5650e2027c10f00fa00cc39d84511639002603e855505f2516c62c80090ba2236c92e8c5319b20454b0d804f04e606540dd930080ff0dc403f8ed100fe01f41a18ac086e302b403f8ace8693062c1d281e283830be41df81c084af0be41df945b26b25f3c629407f80fe02b41b8822f00fa0d2491788d90236079c12b822f06aa35e41e183e105c61076019844288070ec41e195151c01095e12b946e86e302b403f835500fa0d2491788dd26f2234c1b88d75035a100c3b1951f1672106e1bd8b408807343c2018b9086e301f491788dd26f2168c1b8841b1f9e547c597441b86e20d5403e922f11b6497420bd3cb16a10dc61a4807d06aa0dc40d68b61198a100e1bc8b4686e348bc46f890911ba4de445088d90236079c2aa85030b4616ec5b98cdd02ea068422894b328161ec40e584590f6a03d444b8299053e37dc384846d097e53246fd41c1a8b607049ac4349806631b41a484170066043c62f822f0b460fac1718fcf195d0d2620b807d00660dc41a48ca928ea2ca21a4c34900f90dc60198c85169a2c821a4c403069200cc2d1873b08a20dc21a4c0330691100e0198c851642100c61c441780fa00cc3fd8417079a32aa20bc033079a31246568b2d080705d4c3543a5808a010c19c43719f9e2c621aac07d068715542d182f9077e516c9ac922f11b649740e0cc53251e0f8a03fc0ad00fa15540e083431fa635d42d1879d03ce4d441d883e5045e01fa1a1c55500660d0c11783e50762541c6ba8c850e76264a1a4cc472c462caa1a1c03306862c74a3a8c6e868735d464288c1164107061df83e52c3e0f8a056c07d015a4c8c56885a30aaa04d491788db24ba0dc42e58fd31582005476540ad815a4c8c03e82e9277e0f8c1d883bf03810bee9a68677143907062aa85a30ba2236408d93470382079ca07951502062dd20e0c03303822cb464381752706) (q (ReplayFast.packedGroup 6 0x1a0443885eb03450d0e330855f07862b0416a84ff0e1a213436486ad0fa235b43af8ecf0f050cf600480f91b5e000c0c78315198a06b41e187ab2d3a2b3c6db89f105aa13fc46c88e502362014aba834321da32840ff813b00f609f42b6833d22d50d0e1a090eb03fe04ec03d82930ada457c19ec62310e10c560048daf1aed0a4600480ff1b5e063c01985a3275e5dd414883b107c60b3c68083151b7635e47e78db8862b168c99c8d75158235dc33089f10abe236446d88dd11be4d1c99a88d3121256144268ecf17010a460f381ab8b46178c6dd96fd11b2046ca378d7881ff0a4403c80ff0066172c0d594351a625102148c07903ce00cc2e59381076226fa130d67703d908a61148b2e80f3172c0198079047203fc2d1826103564c8c114885684c3172c01980790472079c1f283b1270108a65b08b511f9e2d7a10bcccf29a1068e43892f31abd05be2b081a1103e570a03cc0ff03ce01e41d883c302dd01e603c80ff0066172c0d183e2840b0e4443141c3a612070407080db25b2052423441c1858a0b3415686be837715840d097312b85069e1948ec70a55068e1718d1e80f301e41d8932301fe05e60f3816fa70206aa03cc0090ea20f8c17181a707c60b8c07f80090a120cf4b3b87511bae4c8c18081790672064498683e527e215343b784c9029e051c03c8da90d8605bca2e81a2835733fc5b141a98e963daa0d3d3cf2f9a0cca0d1cd752672354a0bcc329270d05be69793391a8903fe01985cb077e5c0c69680fe826b0e449c9412785f20d7cc389359055a0aac17c8e65022a0cc4199819103121d4c4af4115a6b20aac62c8ccf04b609744908aac821f12ac0e884ac81ff00cc2e59755047203fc9e496fd11ba234c46d933511b24d1c2af80092eaa0efc17c835f26b2168c1f1928f029a0b8c25c83332cb612bc22787331a8256146a240ff801203f41df82f906be4d641f283e3251e053425c82e32cb612bc2278d4281fb0efc17c835f18b214243a8903b1f3a0cca07dd335115a15ac92980e881f3063c47081b70a12171c3bc886d12724c0413940f78e5e0cd2074c8ad02d214ac1fd8ec881970394001849f0d7645d4c5780fd0e460d742069790817b15742b08b24811f0dec8ef405d80320a42013c9950ba1002603e8a270012017401380e9011e0f0c3d587cf0d921b7c2968d5c811f01f42aa85a301d2079c02e8027011e02f4065813503460fca065c33b1ace079c2aa85a30ba2237446988db11b227e44fa82291ac902f62aa85d111b24d1c08d97a7017a525c1d895150206371a05ecd232bc634aa02ec02701d203ec02e8d6300fa00240f3812709fe009c99185550b46174446f890911ba234c6b28d5b017a35540d681a9295a11046ac40bda6463594b6586c9256a32ca02ec0fb00fa15542d180270ba2236c07488dd11a64cd446c9347015a358c02e8d650e7656146b3405d811e0efc013800900fa079c09384ff036e12dc2aa85a30ba2237c48488dd11b64cd446c93470236140c2dd89f913ea359c6ad879d020611e405e80f501f203dc10295170a7e1d9c3b287bd00ba241492887b52a7a1c2a02ec05d02d221ec52b86a724a502f62aa85a30ba223640f385bb0a061e7444b812709fe236c41180bd268e52b429e81ab034e53fc34680ff0196220a07fc5550e56242a07dc07d0aaa168c00480270ba203a40f388d9116a046c07f83c30f564c8c6ae84e92bfa03ec2bb853902f2359207fcd5d1ac603fc6b340e9842e009e04780330b9603a40139323262650d41728d1e804f168c03e80e9004e079c1aa85550ba2236408795e32a2a299c690410fa68e046c68994970762040c6bc402781d2023c03e80330b46043c03e855500660d1c01394970762541c638410f8aaa174446d925d05f20efc0e18cd9022a05a4b7d8c6e81d3023c07493132646043c6ba807d0aaa168c2e888dd11a636dc39d94391985043e0dd81e7011e03a498993230f560f0c42f800900fa155401985cb09fe049c7ad88dd11a607040d694ad002a347c0b78e79021e03d4c0b8d9c82df002403e8555035a52b407b80f909fe3d6c46c811b03ce55fc46d8823017a237446985030b760984be8873b1f0e1d8c0d4816f07de1e0c4658a0b0fb21964404426180fa15540d694ad01ea00cc00485a303ce13fc7ad88dd1142049c6c88d9d1b4a11e4662825789fe0b5412b41c180fa023c074931326461eac1e1885f038210746bb97d11f0e05a41fd80151cf254dc23241c180fa00249918d770e7613fc7ad88dd1142234c6b59391196906ee0198c6d00fa15542d1803301d24c8c2e888dd11a6023c98981bb068d043ebe8873b1f0e1d8c0b483fb021e1e0a0ddc55518de4c6c61a41a98ec65622087c6572a3103a60d480e9021d049e27f85550b46174446d88ad024d043e6dc85a300fa155400485d111b649740e088ad11b2046c0f384ff021e35e40d694ad2afe03d46d3924b1b3e049e06786ad0ad606ea087c00903ce01f42aa85a30ba2236408d810f09fe236c46e88a1115a140c01985bb1af206b4a8a94ad1b2603d45f08d9f08f2098409386c903963402130c4ff059e331c12bc0890cc61114b22845683970b54222412788f203d445094b509ae5a3c215853f06960d148c8919b0df6049a087cd79035a5d22074c1a900fa00240f3879d0b46) (ReplayFast.packedGroup 6 0xef45ed426f86f62ff20b8cc5f18da31941bd836080470fac15e82e504de008c12785f30bf6180430281712d365a2c55c9717145509be13783ea8a770ee4560426f944a09bc15e851310ad14e686590c104f642fa289d11f222e100e13d914281030f0c3d58016804760ec040802283ef100c52e408181020f941d8851303ee002490d41f79db22f62040c3eb057a0acc42b82e51ea60f0c3d5969d074207dc040885b25ea59ec925408181022bdc97a885a8a5b0a2488c452b974a2e744598a7c8a4f4c14a4f452183ce1d843ce923c8a27144c5ef451f8ec21cecb8f949c8a2700246da45078b3e2d121b0c6ad06c114062af866128465bba274c02100260924126849f01d61aec16344d78ec239521fad37b1425009e27f802687df01f41f783f4888716842218b14858716542c384ad058612aa1fac78507ea1d8c6e044bfa16607fc88344bd89a2134c21b92fe8977027404b821689732b2c16a8db088e712e45ed446d88e611b48788f0089730b545414477889e2a32109c559042511d61d68ade88b305d42ad845888e711b48178279207111b682290f122e51166a05881502362b449158ac088af4edca8444519ae636cc6d89675159511362d08a832e562f6a221cbfb18625cac54944418f1e45ca1b0c7610f3a1cec1b08b40884b2e545ef8bcd2e4a2c0a20fcb2d190e26bc63c441d87722f3220dc5a115062f345ed972b1605105e1d68cb287e731ac69e8db4860b2aec5e642d99a1a310c66d9339176d08a619a8c6e83833774bc040ad91fa237446980ad0ec20fca056c55f0f0e1cf42af80ac8047100c6d940178046005a00fc2d90451005e00b800f003e085a0c6c30503820632201c00917b90fd65ec87891ac10fbe3308db087db0eb45ec43bd8b423f3a1b8c2d5158103a627980e886ab0dc42af8355034212ccb638bfc86e330bc5fc8c5116250d5658b8c4f160d0c86a9181cc860b5c1c4f741c18b6a4f3cae7964d0556004407586f30c4a070216cc8432fb6532c29380112c9a4f3a0c6c5b5279e0b64295818d244e563437942d985b2107c02681c085b303ac3798627038108a642193630a564f3c0c68837244d061e00480d304ae142401981b7030e0c841f181630452007416c834507ca0d2cb2a95d90eae18ac30f83051e720d5477281d9075a12bc235837086ab16142da852103be39e4345898f06a90c1606982570012573c1658ee5019205a41d683048697058c0db8ccf09961dc43a6858b06ce24645a4401d803a25d216cc00904ae034c1f182d9036e070c0b18321030e0d2c15582ad056a0ef49b1936700a2257c209862108320eb41b843bd801206dc0e181630642061c66783bd031a147c4af86312f1a1a021dec5b50b0a1fcc29581df2c5639e41b8c68b06ab0dc4905434b8012095c06983e305b214240db81c307ca058c0c38ccf2b9e4d8c9b3805102d207641d6830501920b2c313834b06aa07e44af86b51cda10921aacccf07422d242c4877b26020d9a1a5c681081a5e12182d2510abe359216cc8430562573c9b14229836e171c3bc8c4110d9070e0b184cb0ee215fc2c4858b0f2a0d9c1d082d91179034e06982e5286a0d0a0b1c30719b1034e1a180d30786172c019970281a70d0c1e187ab04ae0b8c1f080d30386058c00883bc83870f0c3d5969d2646095c00485a30346070c1148733075a0c142978cd12a1a3322182c3ad0f1e15b465941c38f565a741d683550a5e32ca069c00904ae0d0c1e182e307c2333c99187ab0b961de4b65883b060a0c1c1de81c32d22559cb2a93bb2bb21ba416680e101a63b5c40385830a265bac46e88d326f20eb41a58b4e877b058c471804903fa3eac07a81528387002412b834307865b2c41d830505c60f8499181a303860ef43f98b4e877b0d5400441c3999e168c1d695c311ba234c9bc835503860d2a1b8cccd19a2377c3318dd88387357c0e14355908614aa1a5cd65196650646ac4343867a172c0198343068f08e4baa434585625db21a1c315067b0eb412b81e7015a15845b2923b16d50c56171865c84af002407f81ab04ad0a460c782f9033e2384198853510dd06ae00480ff05220c541728daf286a079c19e83b103550cf6a4b8290866b35dc99c8dba834f217c0c78529308a0ce419a858507ea096c0d387df042d0c561df81268523002407f80f904af063c9d78009083a063c3a8975681f303fc148833d059e00243d583c310be063c0b596fd11be242407c95092962154436481df002a330c73c8e07197103e60b596fd11ba234c2af8009031e0f0c3d582e310be03e498d9543287200546c787330fbe404410b40f9adfa237c48488dd11a6002407c83431ae905ae0048daf198a0f0c3d5800901f20b8c18a81ad2d3a0b3c6d787ab10be00cc2d18015159e36dc4f884ff11ba23944cb88a1100a03d46d2816b00f639e409b8d911b3a157423c8256867b03fc14883eb078608bc00480f90f5636bc42f818f03ce168cb4e833d0abe5bf446c88dd0236234c45081a3068a06b43b19777002a03d41a38cc3153e1844abf8cbd02d6075c73c8cb90cbe4c643aa8733279e069c19c416b8f56063c9d6885f2a6e077c9128551042e1f4469f825b02d60c04abd4347802a4c6caa1856d1cf2363a1a2c009067a5bf446f890911ba234c07c8d75196a002407c83428347)))) (q (q (ReplayFast.packedGroup 6 0xdeca0f8fb5050a59dc8cf402586e235d200fc02304720034b4c8091003e00946d9816b18dd0096011801f29621b2499087770ebe0b3c04883c30f565a74b4c80250472003406c837b1aea19846b985a30abe009a06cc85f01b2140407c8c6c81b3467c50c8db10cc247bc34087451cf2141200fc09107861eacb4e9699004608e4006801f001212e46d980d906f635ca06cd69907861eacb4e8a1910be46446d88661236a21c4340825d1cf245ac13e904c81230f0c3d5969d2d3200940118239001a0244167932129621d7c3b986c91be60acc158817101b206341d68dc4831b0db46b240d981b20ef20b8d19f2302427413e81ff209a076487c40d991fa237446980d906f60e1c6ba8dc3079103662af85012d621e1a048c3c30f565a74b4c80230472003400f80091b6600241de83ee804b0034b4c8acb0d3e03e454c401f8a120f0c66796990f56171c00f81a7031e1d4c0d1856d0a5e096cbb68e8b055a4f3c1cf8f1f258e4edcbe0401fad320f0c040801f031a05c4297400d837201fc011800d045a08cc2e181b901220074239831305da1dc49c797c30f2e0994012839307be3e348dd8075311e26f482291732f3a096c19580d887270c4c0dc80230122003417687712b950d8613d902e86bf4d04ae4945a865b2c0c1c88bdc85db08cc5418b0317ba0214116823307220bb41af904c8627008c00681b9065a0c4a1afd373139d0cb623982330b860f7c7c691bb065a1dc49c7879704ca01d4c4789bd08824112196c39316050c4e0118091001a2a0c11985c303720c4c3b8938f07c61e5c13294f100ea0d7c396875b068a16c46e98b03010a41aa189ca83045a08cc581808506264dcc4e7839320990c4e1198b0315062f74176c085045a08cc1c890cb209a02ac920924d1e2614aa006c0230372003411c8313078a525c5ec8239078a17240df8a83065a1dc41b38b0317b60bb407a82210b223102196cbd90b422c0c5ed8a4717b900360dc807f004602440dc8225062606dc00e865d07be0d843b897af28424e3c1328367272a179400680190fbe0cb41a5819886c300745ec85a117b62f743b096fd0abe581c46d838724ba07545e5431381222f7a0eac3bf02c6049c17c811518a601f20dcc0910372008c1168233179a2a0c5ef8b0306f24f443ce8b95276a3e2c40a80f51e264ea49268bd08373008c0ea8bd9083606e411c41d58046089404881d5083a0b942748a83172a2f345ec8bdf002a4ed446c82fb2e822f420eacbdd03aa2e52048c09125fa0244011831302be08e2189c091154e0c4a19ed18b23de0a4c82d431388e628f498996cb0d920cf45ee8bdb06262f6219eca8f1526157c19e409180460d84b4c82331eda171c239853b0eda4f943cb982730060f7c8dd8f8d1376623c82280451e8a024229dca83179a14ec3b18bdc8a772f745ed8b031caa2e521b0d69926460d845ee43e583420f9441644d79ac6135c6b2451390ea269a226c391024e2d2c03e4023aeaa008a221cdb507eb0d0c63843e5a6f229021f0cb8f06862cb21c9c391070a2fb219eca8f15222a4c54296eb12861a82189c66107910c3e1bd8b608047177401141f796c64ce458e4079aa0e30e2011c857004601e46b98bcd0066034c62f407980f2008c31f8b5c82f336d41dc8c6a80f301e4011966302f200cc0fb881d067a23744ab8a9883ef00cc0698b1c82f311345814079a6466164a2081f7004601e417283e107620c3c0bc831316e505e60bc83359bfe0c7e69e8c8282f305e419a430f861e393c0bc8c6e861f1d8c1bd83f32252157c47e88dd11a61e2c1c98285305d01e61f29143076201e46ba830f07220c4e6fe940f19090c3e53b830f16e101e61bd83792c4e2cac03c8b8c861f16bc06989f1190a0fd459041f7804651045ec81f705ca0f841d88bdf1db22f720fbd441061e0f941e081d503ed0c3e2218c2c8047215c2ee802284df4ab43cb4023aeaa008c289826f26463d4c1f9426f8046144c0048dad264614ec18983e104de3554187831f157a20f2189c207076214f475c831318e514f61898dc68a77081c29e93390a76317229ecd670a770db48a145138046598c9918f53083b2f7c5418b9517b22f349c68bda8793157c2d0802686c30d845e643bd870e5a22011d75500450cd676c8c868047598c01142db9c8606ac6f041d597b22f3455d8bde8047215ca20802307d60b6c0ea8bdc85b7008ca2083eb066a07562848f25228659dc289911f07920af4143854f0aa20b6c811818f03a90cd64f1914283ef2e8c2d081f684df0d140d3801e82e33d844384023aeaa3d4c0118c6f004601f47a983eb05ca215ca208b950b5209bc63885d902e109be5ca800918d507de5d28a7d17322e8c33084ff30b5008e0119441066a2f72011d66303ee008c03e83bd10ae510420e88570a7a09bc29d83b91aea35b406784f720f514f639d81e70ab2367c29e8d7515d20eb435680cf1aaa495483e8169057e3d1a29ec37b184e2b4220ecbdf083a09ba1dec07d07c20ec41e183bd0a7a079c663923b196914f65de8bb31772351c39d86ad2bf10ef61de853d04df1564137453d83ce156439d8d792872249ca3743bd8ab22f7c137cc4d06f635d4330851e83ef09bc2ec81f684df215ca20826f001260ec52e426fb0762f641f283b11db209bc8a1436197b2) (q (ReplayFast.packedGroup 6 0x7b462240e998be23f446e937911a6236c2d18fcf2466073461e97830e6603a2116c8d30d061f9c61c895318f908a625d93cc81ff008c1128203001a0b8c1f5822f01fe2c72112c00d043708d4783420397ba080c5ec42058abe195441688dd2dda51ba101c203079a008a101cbdb0b422f347e78baa83ef5dd40064023801a0b8c1f183b107d608d4117820303fa008c1028bec80470ec40118c75077e3772011c1f7281e008a102cb9717d624545f74203801a0b8c1f58235045e080c0fe83ad001a0b8c6168c33174e2c54b92865d17f5080e0fe83ad001a0b8c1f183b107d608d4117873d040619741aa4203974a2ea44c98ba283fb0034171943483ef034c58f41c98ec21d8c6bc41c38ace411a0dcd1430512447a0d3c82d285906368cf9039052645a20c3c6ad075e57da0b8ca650f2d05ae7fe8fc90a2a3bfa08ac31b2211043e535810f073503ee93492c700520e7c1848b48815b0694a394081883e31741b78c8680ff0d0c6f640278b5e05ec3a19828804731dc76c8c78803f0ce40b28332803b236c92e8bcb1eea2c0a006c02700fe009c00e87710f2e003400f8417077e0d7a00ec00d0046009c040801f25fa08b4119801d165e2a7c1df80ad188a311c62483ad118203ec61b40ad877e058c0568416810304540068080822b007c013800d077e33040c38c34811f2114a664027801a32d40478023001a007c013822d186a4ce46634027803e023c013800d26461eac65a8a9f0b860694662837d1ed201f492085b11cd226b465d408f801a009c0e280230472020600f82071981009e0068023004e08cc5974027801a008c00f8081001a009c61a4081844a081c59b40278b5e003410181e7004e0b6468085e3198d009e0069323004b330465a8cc5035612cc659401f9756003601380250046007c11985c3077e525c0478085001a4e3c3b8879704ca0f8c1a2816306be1d6ca7885b11ba601d4835400d822a023c00f8025077e525c97e8027004608b4119800d02c600740b580811bd905ae1df8163015a0eb426b4115804e023c00f8025077e525c97e8023045a00341df801d022a32b42268d0a822b0efc0b183ad1ace02b617c8127022a01f4c1c8332811f007c01283bf004608cc006808f0ee21e5c1af81fc811f007c012800d004608cc97e83bf045a058c1f182e5003a07f417c812728b604549d7961b04360cca013c025001a0efc01387710f2e0d7c34f4027801a007c012802725fa023c17283bf015a2b3c56683ad11822afc07dc12700f902b61df8afb089a11d2047c65d0049020608a82f9024e516c19985132b61009e011823314e90096011801f045a08cc00680812646009416782e5004e023c04280ad1aea317c2d781e7248235b406784f70d5a04ec400882327b65fcc07d807c815b0214116823306f24134bce9241293e42740ff80cf03923194a758d9e804b0f8c1d88027004a49046659833015609c483189a12a6201f40b58085015a05c4140903882d705ac572968115c505ae0d283791cee2cec54d8a9c804b023c05682d5004a31b499c8db8815b170c8dd8f8d2cee2774c4790452f3a5a0c0229241218e03ac8e4812521250206011801f045a08cc00680ad05ca0204013808f02d635d46bc8d77118240220b5c085045a08cc1bc904d01565e740d340818046003400f80ad05ca08b4119808126421ddc0b5818d1aee2b046ba93210ebe395462f418d845a08cc0d28379031a021482680ab034f5a0c920924d2196527c6d2909d2cea35420c6cacd159e19847b491ef00fa16c433d416b96a20c3c5b08b5f0cc247bc920978528c62d5a056c22d046650d4013816b015a02141028171a09a5e74b4190cb025647aa0b5ca9902d61164804416b87220de457340ad815a35dc1c891ba815b0de48dd408f95822a6499c8ad0804f07dc5a8401f803e023c01385c9078a06fc265877106ce5ebc1dd93de804f008c047800d040e007c0138acb1ae60f0411295d7002a2d740428379209a02ac0b59733015905ae3a782e129ae0e944e740ad8782333c9348b490602562a047c01f004608e4006808f015a0efc8389778815b023c00f800d26460fca048cd73267231aa047c01f004608e40068009011e06dc1df81c31c6a0d2a047c023001a007c11c80091b5e4c8c1d68c5d1aaa4ce46b3401f801a007c04782071b65023e006801f0122023c00f82e509d200341038023044a0f04aeb834f16ba009c5658085002a35cc7c98fb90cae1ccc2b683a52f3a23e2047c00d003e081c0118225011e0034048c207141a5de2047c45116b9009e1039778803f023c6d98023004e0f7c00f816305ca024400e808f047206dc006977900060be49d78aad024e04541b193dd02d2076403e83330ebe16a439994510c56253c23386650cc238da048d3c9003d023e00f800d004e0b941df8009024e37b41df8186804f197400fc01f001a008c01383df0122393c19a8179011d024601382e5003e0034114816b18be02441c380ac82d7168c7e7837b012231b2013c01f001a0fcc006801f07c60ec411480230472002428488fd0abe2374469816b004e35e475c8c5e82d723f44728805001214247c791bb2cee0dec8cb89dd311e2b041449045026e473c0ec81d72ee2188c47a81ab261231fa06ccc6f07720b6a056c1ab1aa902460d580ac804f) (ReplayFast.packedGroup 6 0x347c68a415f835a0ee42904135977e0eac68a80091a3904c61c591ea81ff1ccc3da8bc481fb00cc68e40e99dd23dfa012c2cf004a013a06cce1307563062069c4e709e6365205ec24d156d0216bb791d524321c1490840799f6632da03ac0752386472c37a91cc80eb01d437f86f923a101d61b491c4809f3c7437e87032429009637d87052419007600e81230256425a00ed0c90262419a006c25120b1002600e8009001900760018caf004a013c03a82e91df2415c00e82f9033e01e41988169010a2f1c5c981351601021600182571895013e012801d0b42000c657804f040e29440af8bc715022f24580855f010a0e442e8888b11ba05a44698ec12ead0206894829d203d01d603a8207001901d6012804f003a000c6578509077e516c62c975505f2067c03c93dd0666596c1f1875300ea053c2318cb1067901e69458240809f013c2e58346809f000c1488024803b142c02797c3250a000c00e8bc117262f0c65780791602022c0b74079809e06dc0408003009e5f0c3b8879304be60cc1df8078810308bc17483e6803b5f0c00e40798ee20d9c65784cb254e346467c404f81fa0096006801d80063442006cbbf0007003418a80d302c60034171801d286a0f8c1d88531277e02040018225009e0b640598249017a1e74635933903ce068451d923d00f21d7c6fa930d0116009403e40bd801a0b8ca1a80030179034e0408003044a0034171943501d2034c6da8e4901b205e418f40d98f3a068ca6640d381d2003417194350102000c11281f7009d02f61128db481030204001c0e9000501e600e800d05c60bea001c00d05c60f8c1df801d02c6003400182e307c60ec49df80ff0012034ca1a8751261a032c3cc875f0cee01e405e93a080f3321c5968c9d189235c464d4003801a0b8c32e800d05c650d40fb818102ee000c0698163061a08945958c850ac20364a83400381a600242af8b1d00f2317cb7e88dd26f2234c2af850902c6000c00682e304c105de0c0817717b906061fa8bde82ef0c145ca416f8b4206ec18d816e82c7058c1128d6102c608941f6416382c600cc0fb80d318ba0eb40b1c00d003a14c400682e30cba03fe0fb81fd084903e68ce91b904f20a0c142917f20965dc48f640e9affa0032059c9dd187e26ca048c5b526c5007600697fd0039023e92e88232fe6388c4c1407f83ce54849bb402389ba293c36789070e0d007600680e9046a01fc63580e9001a08d403f8db101f2079c048802301d2003411a807f264600742d780ff0f3a023c6cc80fd016601f477d8da30a06130a059c3bf05f24d64a2d93dd14d65d1c267409181d2003411a80f92ef201fe01180f900124c8c00680e9045e0d0c048807f01fa03fc40e88d9268e003417180b281ff03e40119323001a03a41178235088501fe07c802326460034074822f00fd024607c802326460034074822f01fd020600680e9046a2f6200ec00d05c61974011932301d20074040800d046a0fca047c1e7011d013e0278b26811f3bdc6b9404f96e24ce45c7401d81020074074802300124c8cbfc875101fa4d940b4800d045e0d0c11a80911a02013c58e4081801a03a411a8bd90b4200340748081003a08bc2648b030ac25bac46d925d0ac2075404740ff86862c7207cc00d01d208d45ec8081001a03a41178b03001a0b8c32e808f972a023c5ef4081a646008a00ec0ff00464c8c00e85b5001a03a4117987f05c6039424f823501020efc0b183510e66094c16681810d4a05dcbbc85a3001a08bc1a180f90f3a1ee449a9361103a376cb75408181fe008c991800d01d208d40e080ff00464c8c00680e9046a08bc17183430102073440e88d9268e02ce1f183b1016501e66808078839b00341178b1c81ff008c991801d0b6a0034074822f05c6039411a80ff077e058c1a8873304a60b343528bd90b422f7c3ce87b9126a4d840e1d0412dd505de206973a81ff10945ec401d801a03a411a822f003a0024bbc401d80fa00749178beb176e2c4c5d18743070a05dc999401d803a01f2048c5a30686110c3ce809101fd02061a1808107c106ae2d18ebc83472504418937718d50246048881c81ff2ca45928f33164103e61a18d0a81234d24059408fae4a2f32012c3e526ed008e0fb8091011e0094011800d05c6068c03e98b501fe03e41f1865d0ac235dc1d89507281e32b20d1c091011e00942888009044a03e600682e3194e390c32e8d3c8123089400682e307c60efc00682e3004a0f8c1d8808f001a5dd42218ed90121023e5ee800d043603e40128023001a0b8c617977507c61e7458983b1011e0efc5fc40f9804a008c00682e307c60ec40069775077e2e5476c8bfd040a2c5a012c0250046089410180f9044a36ca07cc0f918dd03fe5c680f91655009601283c72c1a0032074cf07001900960748023044a080c07f802519060df40d28f6900fa320c65287ab0786310c3308f9300f65a740d14025802a08946b987ab07865a740d089a3001a08941be8f6900fa36c401281ab0976068e3b1800d05c6070c2b6892503464bdc32041ab86fa0034171868119ee46d48cc8f930506009207fc225001a0b8c1f5822f16b903a601182250406168c07f81ab01d226dc4e08fcf135503a60d583c30f56268c47e88dd26f2234c3d583c30012157c00682e32d3a08b411480e91aea))) (q (ReplayFast.packedGroup 6 0x10c47d1933681d35c0407482270366623451985db0d8e161ca358fc30762089c1d5824d28660e545eb83ab277206cc0878bfd06ee4a5c4a4816906da3c42087d4252e3503a61d58bdd2e02043c93e80e907562f5c5ef8bcd076a3132074c3ab0b622f7c58180e91799043eb80824d27be0304088810f2dce0b8c0f8c753068d043e1e583ab07aa5c546de81f10ec20ea4109894903761b241fd82f9279e29ac087955f30c107c66de873b27be04441e581f50756093458b8389277a2fbc0b482f91cba0ab49e78a6b03822ef416c825b03e20cdc6cf861f0c563fd49378c1486df3c9c6cf412982520dba112c225133d11ce11b874b106511668fc91f7209e112c8504457ab7a134a179c929032d0aa60198bae800f211c42e82f305ea001c2f382a888a309e41d14441888221dc82c444d981600cc71544439fbe3f742cc444190ee3f2a05ec643017910966f5803317e108961868b830449107e31087d487f35f6c3c781de87df0fbc37e870324390fbe90786f724210fae6c48d69267231821f3c43f01510f368e08449239106be6cb8ac909ea137c71c412b825604948024129825206ba1b7d06902663f1a1b5c3ab17f90d761d58b16839f0eac60941c3885652220dfc19f00f106be43b906902424242071c7ef00b503761b58b0917c60dbc5f840cb827e051c0bb404f8196013c0d7810d08f22854403936b086e12f437380dd0d221a6407185b51022039425741af809e032c375404fb0de62940658015009e0eac0d78e2d037e039425f97db24421ed490e8f35057e47520dfc6c90d9e285c70e404f8196005402786c9142e2cf2027cbdf30de2f3c3ce80cb002a629412481f5009e153c0d981bf142a2f642d08b0317aa2f342b084e70fad013e00a83cd0b420f9c46c85cd0386088c10c80f5021a1bac1ae804f039e4842027cc09009e48420e1c01507ce23640e143e78f3a4d1c3e183b1044203d40868a0f17a90f36c528bd886bb4e2cc538c0e839f13e42738c0e80eb1c3cb0485d4809f139c60f402580ea0094380804e81970b9c1e48843039e032c40841cf81ca0b9c1e481cf02a610341e640dd81ba07ccb7b41cf8782041408482490792014c67a83eb0b6a204431780e505ce0434421841f02ee0f9c0e782e707de0d744c243e7a8aa0f9c34e831487d710941fc83c90b26210c4d18e5d042a06241e683ea884b0414084824919ea014c1e4441f865e5d3ca4140e38b9253941248cf501c6014c256441da65a145a20dca1b0e9e0cca20bd35905560b1a00ac19f1dcd002600a800881f703ec00442c3858600220f8c1f100110e1e1c38008881728bc00443f9896a0022065c0cb00110fd6379800887e70fe40044017802e002210bc2170011049e0938008839f073c00443ef9392002215dc2bb00110fb628d800887d73afc00443e99a7e00221a1c34300110cf619e8008866b0cd40044325864a00221f3c94700110f964c3800887c7352400443e1881600221efca5b00110f361f48008861f0c3c00443c9a2ea00221e3d05300110b261648008878b1ad400442bf857e002212dc25b00110ade15b8008857b0af400442c185820022073c0e700110ac61588008856b0ad400442b385660022156c2ad0011037e06f800887871acc00442e785ce00221e0c6bb00110b361668008877f1af400443bd8d72002212ec25d00110b16162800881b7036c00440e181c20022155c2ab00110eeeae0897a877349747f540e581ca00221d7c3150f290e963248744872719c411a40bd8d3a08d200ac015017903ee00a80fa870f005457b4383802a57d21bcc01508ad085e00a821686e30054488421f802a087a1b6c01509810da600a8f7886c700547b24361802a3d421afc0151e990d5600a8a3686a3005468d434f802a36821a5c0151cc50d1e00a8e66868b00543a34343802a124219ec0150ca50cd600a8d16864b00545c4431f802a18ea18dc0152b41038e00a80e2862b00549ba4313802a17e2187c01528990c1600a8e6e85f70054aa442ed802a5002174c0150f4d0b9600a955485c70054b1c42e1802a5c4216dc015272d0b6600a952885970054a6d42c9802a4b4a163c01512410abe00a8eae852300543d44279802a4b1a132c0152af5098600a88a284bf00549ae4257802a4c7a129c015276d094600a9268848300549354235802a181a0e9c23507d507362d396b883270cf40c98295052e41320c9d3fd230105e631081cc80070c3455c87f30326012400792270bfa074c0bc80030aa20c343c988ef23020c948f94193861a1fcc55c816503a6064a11cc9df06da0dfc1c28b6c83a7074c3f9423399160eac5ce422f887e19f2014c0150a96151403792c7193200a20e9c1d3107908b600a85531e9e084492d42298c4a5d32112c3830c1633b210dcf7d27de3b7a103c2bd251506360c68505050e0d82102c2030756262a101c19f140907f6075816e83ef127c00441ed858e00220eac5eb2bcd07362c2959a83830054126896c83773b8c5e541a3a06e466c1499166833f000c0044187a6560e9a0c0c08f105505e6157816e82ef0b24004416f859600220b1c74f14360ce209ac3b1308d03fe2aa859d030d03f607f87b8801334745df803318962efc1d58d150012344c5df81e70756345407e93232476348207ecbbf01fa2efc09a98370756) (q (ReplayFast.packedGroup 6 0xb6449483ab07aa490408784d930c247e490086790841043e3dd8929248219dc17383f30e420f0c377864d0e6229e2030c0611e8660fc7eb4061821e3f0c03083b7125260641d587bb1e320e3457f410f87563f0c0308a6f021e3f0c03083ab14de490454683b70de224a409d8ac880c31d841db936f12364d4c32b838f03422054aef815f00f622141678929105216fc1d587210d925f6449e894110620e24b90942d08560fc4030844703de11a44cc816d1821048e2628123113d057e0d083b726de4c1a0adc585138d04ee3ce949d127624fc401893d24ba1d8418681c50b7e0eac281855902be1cec62681cd0a3e12241d396cd02d20e341ed86af02b61014246849502fa204c46b86690c6e14fc0ce97e103be08c403d813b14fd043e0e283ab07520c6c542817f1cb62e5c2ed8be90366161c08783b128d5073e1d58c1b0f76073c1138b9d076e0dbc1c68bb2839f057c0b483ab07aa05fc98e823317e606cc1da810e830f0eac9208bd282bf5c6c1eb8c5a82bb0eac5ea8bdd17a22f7c58193df085a1d841ce8bcc826b0eac1c58b02825b047cacc412b839e382a094cf590f6a3d7a081c58f0b1a057422140e9a0c21ed482e405d9c3213c47064011801e229c49480d101d217749208227032e00442a68431084201740b9810282230eb460041038862440c08183ad1511040e1d68c0109e22ffa02ec19717c62b546e68dcb1b922b147c184f121f50046494800f01d2177411381970bae160c2c09241114e03442e1824d29ce134410882150222154c9e787710ed60c1419a830b0ce21c8c008805d1e72108c0dd8173047243d4879906d0896404a074c00f114e24a406897b7032e0ffc3ac8e2501d205cc88440e997c63e0c884401d803a423486181252365003e92080d1033e003c6c080d1033e2f3c068819f18c216c4b8080d1033e03a46c493391ad206dc49b973d031e399429a8008801f067c0688103001e332c6c3400f833e03446be8103033e003c0689701049a04a46498c0d15e638cc70681e7019e175cabc85831baa5924a7c879929ce097a094c19f01a22b0c0cf80d118c2040c288819f001e0344b808d87179e35ec06784f107fa50841e98cd723ea554c84f410381d2067c06897011b121d843ce8ac318c2040c5e7819d036e3f8a081c79d0b7e1cec2ac877f0a2235f45e783ad02be079c0dd8d690912495417c882b127605a4ad88135020503b603381c081d3067c11b85dc801f067c007871508ae175c060858311a9003eb8080e9001e03049b983f512020e02007c36d01d203b42ee82370a9e0fd400782cd293e01240ef40edae02240422b40e981d2188c12680ed008a5dc4094812b249a19fa095d24700ba0fda076c0ed01a2044c5614129849a115c34e8350822704a482c8441025503a6060811300e6539c9b996831152188c126967101d204b405e871e825b188c1b189d481d30b8483784730d8d03462eb8187058e084c06880c1045203a4089806f2e124dccb4184912e020b641ea824d0b065d8c38a83f50c463d24b5783e3025a0f4c1ca834b06c9061e163821301a2030411480e9022601cca73937312565a0c248970105b20f542e1824d266e175c2c085830b0a161c2d896490846061c391836928420ac43b583051c9a18c412f830a830f0f8c2d8933707565c0422c8187183611dc609418787560f540bf8c9304662e845cd8187293911de27884c688b34cdc391803108b10f8e1d58476825b0eac7f0812d17a257945e942c784260304068822901d25c24b4182b511520b1c1c0d5bd11a90b1e1d583d52e02240499b88ed12520e047b18bb31762612c5da4229892211e41f140e985ce08a424f8929265e1244b808213049a60642ee814301d2175c338866b060a160c2c382c70d2e22a4480830f099e153c25a81970973097c13644b580aa0bec259c30902cd0b1e338932f09220b3438f869d06c60eac22783a917c903a6b8080d101d108a649482e7045222a439142298966124406882130182093415685dd05ce0b341ea97010b86050c11880e90bae0cd439085810b0a161c3c886dd099a097c2a982f3045201541638e4c8967127c948849105ce0b3449496c8893f084c0858491018203441ea824d093e050c2ee449f85ce25e4b8093372d5e1884170866d093e014c16689013029127e07d860307a51246920821301a2030496f8475827e1772109c3ab2e02084c5ef43898342159c2ba942c825704ac8074213ae02034416c821306da10c41d58bd117ba527449d925d125249045eb83a717a50b661d58fc117bd084e22b86c906da10c410985dd0a9a0344b8082d907562f7c1ea879d0f8624f49bc807907562f445818b950aca06847df42d9925249041c083ab07aa08c47b182d9151a2b24c258a8a84270db42a7854d0b861504b8084570e2a24a43cb86c907560e245eb8bdd04262f7a1c4cc41037a0d9c1ca8c9686db56f4268431b960a08c454240e9875603a458142e3810e13c41fe94df20b103a61d58bdd17be2f5ca778b9481a353641d5970101d2177411382e3042208540888f4301a23f341da8bcd07524d045e540d1875602ac0688f31209d034605580d1209d0b8e07485d70b0624a492094d907560934269924509a21a742a682d907520c6c54242d988420eac5e98bd130c213c490041118cee) (ReplayFast.packedGroup 6 0x287c0ea8797017a05bc0c1d74f074505ae3b685d70b0a54ec05a826b04dd04ce1d5844f161904a605a8249049a4904534816f03da04a40a685dc825309341248013004229a40fe41019a060eac78940b58eda1eac3e086db0dae02d40808103875a06ea080c76d0f564c8c3e086db0dae2f3c1d481bb016b07342eb85871cf6097c12b92ec807b0ba4aa0403b80ce33d201ac771036e077cba282f92862400c022806b0679001600285910b1e210c01d82b91e121424002803b085200d417b8842807700d4002819f00a61424a9885910b1e163428785810076039401e9643016a04040ca823f1e2a3b4c7298f0b1e1e04cc0e3829914e104060028509007a590c01d82b7108616442c78f09251102d60028509248254c201ec00500761424a9882490a1e0e1c0728035033e12144e689a500d6026401e9241047d00f62c8858f0b1a160478a8f051d663c2c78d8f0f05020b7201dc101000900d600285092a6216342c08093040e12c2002c30b000a0cbc01a803b30120c2c002832f007600f435285910b0202d414d82990502040c09486491a0e1ed473e40b580760c2c0cf800506520cbc17185910b1e02d46718337056e0e8a05ac30b000a0cbc01d83db007b1ed47d7403b806a0c2c0cf800506520cbc28485430a8a00ec1b2803d1ede22a47f78f851f520f6c05a94551d4e0a6c14c8fdd10e639d205ac035007a3dbc4548f85061600147d483db065e3fbc2a18545065200ec1b2819f0a1202d4753829b074a3f7205ac035007a3dbc4548f85061600147d483db065200ec2a1854506ca067c19787950cde341c73a8299196d00f62c7859106160014194803c80770c2c00283290b22163c1d180350616067c002832911523e147d48f9707b600ec19f8f58807715047478c3f08cd00d61858005065216442c782b107450016185803b065616442c7800511520e8a002c005061600ec195830d05c610fc0cf80b51ede0ac40d78f771dbe3df47b98f851d2a07fc01a849505d62ecc60088910716203c8bb40b5861600ec1958244807b0a841d14005861600ec19585910b1e0e8c1858005007618b40d78e89007a22a4751403d9d3200f421f850d0a82184c2318e9d017a12347528407111e5e6a01dc183016a3e240cf8efd0a8a00ec73e81df1f5e0a640e383db166500ee05a8fc502d606bc7b789691fde184c77e803d087e09244d28ecd0076212c9468407091a3f520c1c2bd02d502d60b5896903061ed405a41af85c603c20c1c16b05c609242c6850f063626940c194c90a1216042eb81af1fb1060e04b82c882d71504232830b087e05ac79b831f0306086c19980051d51060e2848c051e6e060c00283db1d2d060e2848c05061a3a547c48edf1efa25dc01a888d11222174407897f03063dcc17c8f7706ea2fda18fc30b02d63cdc0cf85910b1e14241d5831f066622a467383a305f20ce474a81ff1dbd0ce60028e9705360a0474f8e6b1d210cce10d8005066505ae171850902d6365c7f98337866e12543da8fc4866f1ed475443339d12145474c431f9dfa07fc754431b8a821192188cbdb05a62f3a185c54108ca1504bb8846285ef3e340028eac85c716342c084ab12d212b203ec07d16fa0eac58842e1ab9e175a163c24f003e059455c81ba85770cdc18881ba830f17d42f58186849f0ce43f981ba84730ccc0dd42378f6a4502114d6f719e9084eb728be2825716b40f386b70f6604aa0c0c1e703024dda0ddc19f037507be2cf97aa839f4f7c557933a839b181425c4187840a0eba06ac11f01a905f616c8bce817b093405e416d87860aea0aec24f0e5a08d209dc5ef06c504ae26f8f028247333c1f641218a920c7a08cc64b0bed043e59e801480370eac581810f00360184920811907562f4408f83ab010e221cc308bcd0ee2108405590508233061c08c801b00c20eac5ea8bd117ae021c0914119875649045e983ab00362f4492083ab00c2006c068812b0bba047c1ea808709e2048482c927907b65fdca5d82f72392113c3898456821f006c03083ab2482043c068811902572c445868b0b07fa13c4758920101925b240be412189e247aa08cc01b00c20f549208187023230a4171812a8233061c00d83ab0ec20e3c0908bd0821f006c03083ab248204640878bd307562f443dd80872d6e3f5c09d8c29098a03d40ae413b87561d841c781219fda2f5a087cb11161a2c2c58a83fd0aae043c1d3411980360eac9208c0f183e305c5878c230ec20e3c7f6401b875604645ea83d500c2047c2ee801b024208da00dcccb075205b42ee822702320eac378801b183e308c5cf8be7076e04ea00dc5dd044e1e742eb85830b02018408f87bb07560f5492085c301a249144bc84312abe592416c8f6300364dccbca86c920de0f747b381bd0eea0b84187926f02fb54c40b7416da482365c66581ce82331774030924102da089c1d584b7023e035408c817d21a105b692080610bae0f5408f85dd046e05b41d581cd07962f341d58b030f3a047c1d583d51ec627aa0e6c3ab23f205f626f8bd282db0eac1ea83b1076a2f341d493cf05f206ea0afc3d9239104862eb8583248a03442c385850bba08541d0410f918a1e3446288b1117e22d41fe85a511760484710406187562a0c030983f0bae043c06885870b0a1eec1ea83a91cfe06ea087c7bb307e))))) (q (q (q (ReplayFast.packedGroup 6 0x4904a5d80470bba49340a195f100ce05bc0e0801f00210fbe2f585ed0dde24a492083ef0c6201342118431249a57c483743ef8e2a07b411c80bb1252093c9208049244660642f841339a720a5c09943edac66484a1f5c19f1afd0016284800510210f8e67a827905920aac06340a181420c721f0c56d037d0f7e143829923250f76235831c8727067c1f542fd84be1e6417e839287af45548a9844922990f565b780c287933f0c1cc43bb83ea0f2c9ab43b78bae161497d43af9d261ffa1d3c479074b557c18e439d8a5e06fa1b0d415037d0a460cf927d084a0df4148426f929a3eea06dc2e70e3d030e13780db06de0e747a193c904de036c1b7839d06c20eac5ad831d16062f34043959d17ae16c4061439daa16067c5618b5b004e0f3c0fa85510a861de4a6b80f507322f3c0cf87ab063a35a477a8b5326b615c440d8d7f10062794ae68d7c8733067c6c34389811206fa137c0db033e214431940db81b638ec0cf80db00662f3c0cf8033079e490c79686c9063a0d84b7e88df1212381c77340db81b6067c13740db863a0d841c483cf199e1f443bb80da87130d8418e86db079e333c06dc19f07560ea4109969308b60c04004825d079e1f343d589a30b42172c18780db01ea0e24b7e88dd037e234c4819543150d0e26173810905920b3206dc19f079e07d44fd956305ce036c1664311833e0c421b0d7ed1f850c961ac82f907320bf4192834286b3105c9a0431d8d820c721a2c5c126ee060441587b1104d0c760cf8d7a82bf057c8fc423f833e08fa175c38b037d0986130803c85c716bc45588bf077509160ba824484fb067c13e42a182ba09020b9c19f090d04560cf803d037660fc494811502e506be1ef83e10f2105c6bb88170822b067c17540cd85c60c7408a403d807a08143b680270b8e06ec06687c130061b6c36b934d2a821e4c388833306b20d140d7819721d2210c1b084af07c216dc4f641af8f260ccc21e81af21d2581416641af833e1e4c150824306c2532c0d78e9b02a61f1a01ec20500790e0629b86db0dae097a1bcc19f1ad106c60cf8bad0756334a0c2c1b1030a077a1b7c19f0c6501e60cf80151f9a28c403c430b833e2f3a14eca95079e0c2cb49428b85160a0c14e91a28517470c145919286db47848f3849512890da6936816e86cb1e643cb876f04bd0d8e23c972c86a311ec11a434b88c2590cb1597f90d0103767a1819f158502d60de844d01ba02d219fc3cf06bd0cf6156833308b50ce6bdb80aa866f10fc29143338c3e0572197cda309ba3662193c1b51262077a11ccab90471016602c902b064e27cc8144327852e1bb218fd2b31c290c461888baa85db0bb4a4c409181220662020c64b2cf100ee02080b7007500960128014863719c4ba68d32809f08ec027823e86171a741bc40fd920e24b407e42f7a4be0962175c3ab003630ac58b8f5519250ba6136823485c747cc19390f885bb2ebc1bd8bf0852b0bfc67a428f852a0a3c4794295a36e0a4c8b8413f86523842017c02f0c7103864a2848f0926478a02cd02b052a016206dc13f01b603841af42b988320f22154c19f196d0a860d983f885232c240198b7e84fb360c137c033179d09ae13e90488417137c10540238f3a1ab4011426587de474c8ea86f52391091606785ad121e15bc1fe90068467528c4c1421b849209340f640c3a482030a105c5ad019e276c749816911563aaa103c7230cfe1c7a0fed0e9066206ea0e9d0bd024a42020e6d0af211209fc84541c7808a02ac7d080a2833b06ecb2690e8832b094c3e5416b8f22528412f41338516442a094c1df0aa21e5208cc5832a6503761bd8424816b0aa4674405985120a7c8124027a646016401380b505dd016601393e5025202d43b680dd0bae16142c385b30b624faca9d80590e921d3c13281192e9e1e5c7b883a282330b340f680bb072a488c19840598eda04cc0d785d70b6203742c2953b02324fac2c09323004e02d42e3816b02ee49b40ca819d0756044c02c41afaee21e5a0ced32304260ea45e74195899a0304358416b8bae16c4013813327ca5d3c2c2858712de0e8a099c0dd0bae1614a9d85b102324fac2d99323004e4f9405a82cd03da02eca63949f244628941ca926d27925abc13b81330c3e4ab2099c8ed02665af45d74133a1d25b9206ec0b5248229a2013c16b1252074cbf693c9025206542eb85852a761b8c9f286e104be177405a924114d205ac3b6826b2e9a056c01382cd027e49345c54027a7ca04a40ca85d70b0a54ec37186e104be1db43cb98190b36160405a924114d205ac39985c72a6203c4bb896af02a613342a9819d004e03741098bbb02662c22013c195303204a42eb85852a761b8c9f286e104be065c0d783b1016a490453483ab004e32443668f0d116e3e0c87e4027875655d4415925d004e082c4e84027875601f45bb802716cd065605a924114d205ac9f281290eda0654bc785871e7e287c0ea87971eba02f40f6974f048106563d58195075602d49208a6902d64f94399953b143e07543ad81c704662c8c6488c8d0d9a3c3423784dd02ea156c69b910101920cbc16641c7875606bc1d88b5326ee082c6c041af82520a420cac0b5248229a45e98ee70d5a5c34907416ba48202d453493e5016a1db449485dd0bae051c0a685830b0a161ca9d816b2992) (ReplayFast.packedGroup 6 0x3441269701248253641649819017e268c17f83b10332059c17e816901e20ffa05fc1bb05e6059c19987f2816f012c07c80b7059a02fc2eb85dd0b0654fa05fc0f9009602dc166924101525c0406d86dd0556488c00780110db2170c2eb85dd0e4616042c184d1067208542a993cf2f2e0ccc1f780bc816f036c05486dd009a1b64494824d01f20b9c00880eb01d2097c05b404d81b624a402580f9248210c4b57906f017e013416640db8bae036c2ee4115831633d2088c335078609146cf40db8b06557c18e96490b36161405480db001e004406e892901a2093407c97012482089c38c865702222d54074816d04bd04461ff83c90e760ffc1e4811107761122088d56d129e0ff41eb817506ad036e07c80da81e30f24b8d83350786367c1a2846c815324a402580f902de49040549553009a5b1202fc68700bd03ae06e8389063902a605496af063a012c07c81ed02de490417380dd144a06fc04480b70bae160cb24827301d61c5430f845702320574b0081fc81d71c6400686d909e2116412f81bb0752044205bc1bf063a0f24c0f882481535abc18e804b01f207b407482e707120372025c0f901d60c7405480f101ba06fc04480e90bae16c402585870b0a060a025c2b101e2037405480eb0096175c2c196490b0203e42e1811302ee1c8c38f8011001e1b6419c80b681e3606405480eb063a012c07c81bf05ce05dc391871f040e034431180bd0db204ec0dd8243022a0fd40458385202502a62eb858301e2134421c80a881e3019c054c04501d602a4c0c80a681d7012c92085d70b6254c42c180f908625324b57955f08c6019c02287152ee217740bb89cf10be0702025d2410bae16c4a98858300965324af896ae8097012c23a804b248203c417385d70b06134c36c94d92c92161c2c2824901f25c040b88722816f092431181af0469012e92080f1009603ac15e80b7033d05c63118170835f04ec47a419f8bae160c268854d0a9e134c36c96490b02092407c87230c4608d40cf813b035d067e31185c311e9013e0cf804e816b067c05a42dd833e0b72239c19f255104060cf8100839f067c0e74213833e084a088c19f022101760cf805c81b3067c06c417d833e05f2236c19f192511ae0cf901a86b7067c1ad4467833e11f222cc19f13390a8e0cf82a2889f067c33c444d833e3932225c19f1cfd11260cf934a888f067c7424443833e335a11ec19f047911060cf8a06887b067c50142ef833e0bba11dc19f047510b60cf8df08853067c70c4425833e3792210c19f180510660cf8e1a882f067c70f4405833e2dea1fcc19f19190fde0cf8de687e7067c70e43d7833e2de21e9c19f16d90f0e0cf8b84873f067c6034357833e300219ac19f18190c6e0cf8d56860f067c6be42e1833e360a152c19f16a509b60cf8c7a8497067c6304225833e2c8a0ccc19f07a5065e0cf8d8882e30cd411a40f9833e065c0b887110bba115c10a970107a624a415280f93032175c49593730496066447040f9833e05c438885dd032e5c0422b821504da0a94494875907a621fc0dd98150c3a1c5c94d82251a0a0f240df873d01f10a960cf826d032e05c438885dd08ae0854b8083d3302a24a430e871705f20a94a7384cf0b2616541d189911152607c1ab846d037d0a960b8871104da605430e85c30a9e150447a426d833e065c0b887110bba115c10a970107a624a42eb85830b0a161c2678e7b0a9e0a941368e7e854b1dc433585c3063621fc1874197840a065c2eb824b02e21c442c184cf08725924920981512525b2422b861d2b9e074445480c100aa03ea136c1710e22133c2a696490c3a1a5c12f826c832f05c438885d70b06133c2a696490b0e161430e819730320a9417941978bae161c2c281972f6e003c1d0419782e21c442eb8583099e1534b2485870b0a24a430e8197054b0e8434b826d02ba4f3a136c26d0011092e0b8871108ae4904af885dd0286160c2678439302a1c5c05380ab008a5edc00782c482e305c4389845725c6177401882e082e305c439085d70b06092c0e3965904a9092e2eb85870b0a05c412582a50e421b7434892410c5222a436282352e020cd4a6c80dd022608542ee424b849609240e342a58bae161c2c282a50e421b7473d830e854b05c499b87210bae0a94ae793cf03a2003c454830702a655140e342a58b0e161428697010b860a9494f83390aa61dac3ba8041073d0ce610885dc854b161c2c182a4848b13c41224335833e0e8c1d0830707a5071e47681be82e305c41de833882e349040b883c3077a24a44f481c7015617742eb81d90b06093c0fe964902b9071e1de9241125227a44e5817104923cdc02288a90e421b7418781c70bba175c0eb81d9066a019c05343358b0e160c022824913a6134421c84b319e905c61de981912521a94b8083351e6e1c84348817100363f320b8c7210dba1b24a6c9819049208d4494807b2e020fcc09d8170866b24a492089e929b260644e5807b0d4a5c041eb8143029e115c0fb82c50d9203441f983350f2d0fd60cf83ad16110fce0cf83ff07920fcc1fa8c9287e70fcc1fac7610e76169c3ce8f2f29fd0fce0cf8c0d170a0684a3b43d787ae0c7219cc33907e305242ee4339925249044f48322803f24a49208723003e18c44f4833902de052c191433985ce0ce4007401f9252)) (q (ReplayFast.packedGroup 6 0xc344548c3f224202c4022833b05020c0cbed912721ae001c3fa975c850344a43c08081a4f60f22035d019221a0a04054913b0102028c4b490771152448c058806b2276095489f86fb0c32211c42987e505bd02a6054901722760a1488d40a9a25a14b489440a3a21a01ac02280a305360a0416882d512d200541e080a906160c1c0678e8c85374434022806b01463c2c054cc3f036e02a2144c281225a44a414f901d0512109488c428185020a6c1428081084a446a140d13b05320a04810911d084b01ac139864f0049108e07282e70476037220bc0f1070910561b4801488270d4c1f7441181e2567a207c3c11f210fc61fd805a878711e408f4381808e0f0a107c6a507e1064639d85030ec648cc7dc8949123601eca4583fb041e10ac1c24055a4ca064469d95eb07020152206c06b014d0dae4988553014e0daa0fdd53103f64aba0aec15d02a5101607280dc87f30f0400a43f783fe428a082c10519e90fd631583d287e70cbc2a943f181ca12ba1f7c32307110fae07884d485df0c748138384823f03c426840a7823e029a051c11f0145045e08f8116847b047c11e423f823e0bba0acc11f047d03760ac80dc82a3054406e415582aa03720abc15701b9027604e80dc812f025c06e40a181420372072c0e501b905360a680dc828f051c06e414f829e03720a5c14b01b908ae11580dc8213042406e410b82160372086c10d01b9041608280dc8293052406e4095812a0372111c22301b9026e04d80dc820f041c06e4143828603720a2c14501b90b9e17380dc87c716aca8942218b5a0882099c07b02650d666678358867f07d419f433d867a5a4a0cec19d049d06062e0818080b7155402d43d780660192136c58104d9029e21f80a687a710fc21343c3887e108a1dcc43f0d010c76234831c8713118c18e438588ca0c721c0c41506390dd6206831c86db104418e409d813a0c721b5c45d06390da633b831c86bb19b418e435b88260c721abc40f06390d56339831c86a719bc18e433988be0c7219ac67506390cce230831c812f025c18e409981320c7204fc09f06390cbe21a831c864710cc18e431f884a0eac5f9422587a60eac583417182e2089218dc40507562c3a17ec3f707562fd217dc42907563072179c35d07850ba61b5842c859310f41d58988857311041d5898c840733f4a404101ae3215840d28375103d01960328102815713cc00740658756092c0f382c906f206b4101839303520ba40c782f30792157cb7e977711b2237408d88b511a651bc1d882fb00ca1f4436486df1d0e05b408082b90ea6003c6af80aa80cb03d42a681bf2a86507c18e865716de019408042fb8792168c00a8fcf037d0bce174818f10be0eac16485cb0726111c1258379035a080c28498752d5236b4bf3876d04c2005442a86e5001e08f42c1832709e61a141f142e985920eac1bc824b07261eac0df85cb07560a9440e88dd26f2503c1d8982301ba0d6c9f583c885930b241e496fd11ba4de415d85cb07560eb418d82e9054a0d6c0d080dd1f7a06fa174c2bb03ce168c1d59313032e049c1d885e285935f0c08142bb8756092a13dc661037d09ae6848231192d068e0d1826b205a0a1c8be426b84f609aa146c9a906d1009638e80248227044c0a9c15301b9043e08780148507171c3bb855284db163400284aa84c7014c13c831e84bf11a4408425d89c605b2121c42109ce0e7a119c723002908c617c8198807b1db401e82610f2e28e412489bb037d032e06580dc80ff05d42d4937700fe20ac06483b88443033c11988ba843b06ccbe981e103ba010c1c1420784620372061c25d059902de01e80b70185076e12f831505d103ee66780fa836344cc8a9870522a906be14681be833f191c32184d483072e641d5826c82e30eac57e40d784a2112a02dc59d294d00b601680010ff21fc402d918f01ae46aa02dc28300b505b65ea83ab07d5043e08783ab08cd034e069832e82d70fcc1d58c2082cf0b5c239415d85f6037209dc3db2279046616696670589044699b831c81ff0afc25740f98f3e1cdc07f40f188620c72075c38d06ee06c2070c4ef0749036e033804701f503461fc83ab173d02fe0c788e08177172c4708169031e5f4452c40b78cee14dc3b6982707021d3c0b585f506a900be1a9860d005d02aeaa6831c8153011468388490bd6111c131405d802a08741e4404d961a0eac1eb404b984a0eac20b401f81c20db2007d70f060d003607c804b001a003c06e82e707e20b32007c04d063a047c006804b01f2490402e816f001e5edc00f405d88625e54293401f809a0c7408f800d009603e4920979d293e0b3400f87153029007e07c804b24820034494804d063a10c423189e90c56007a026c43f023e003402580f924820044191816f2f6e003a008c43f023e02aa006c04d063a036c36e86d9125202a4068824d009603e4b809241016e153c21c84cd01761c542eb858700220b9c06e800f01d606fc12a8221001a0ec402e80bf04be03a205fc3c90ac6199428f83fe802302ec05482e7002102ee05480db01f2012c16686d9017602dc266854f009a0c7436e892901a20934b8092410bae1c8c2c285870cae02fc06e8011001e488c0ed94d707620e5415d825f07920ffc2b1851f022102fe07c87230152036c02582cd0db210e42a786dd1252) (q (ReplayFast.packedGroup 6 0x3e439980170b62490400683ab054a0c1c1bc816d034a137c067846f06fa1d8c41793d5115e1262010c3c901f20eac2b482a50f420de2009c021002600ac0fb4129802a04a400b8929002e00341d5816d24820a9418383ff04420ff41fd836907b904a600a801702521534920801112520da43cc8389008e498c0fd41298f2e00441b440f9a68603e208ac6f1047d03e61e480f907560a9400b811507fe05d49e588c926761fb4115819b055104561e4801703e20eac00b85b101f20a9408a8525037d045600b8f2b06b60d1a07cd433002d02ee0da809503c1026ebe98cf50316026c0f140818142101202dc23d014100ce0da83f2802f0eac17081b907560b8413e824b03ce03e41838a270376005c01982a500b60de41c995150762217c3d58081047a025404d8216810308140f38a2703760eac1bc951507621eac08a83c904c2005450086c9026e020409480ba826f217c2d18043042e025404c81cb037d04a63b687ab10be0ec4223923f064e07fc10b89050e660d2208ad22f11ba234c96881be81770eac1bc84471d1a59dc839834120ed020651381bb245e217c46d8823040a03242dc8169070e01a40ee405b87560b8413e824b002e48bc46d882300660a9402d80c902e632042dc405b87560b8413e80f9060e005c91788db24ba00cc152805b047a4c740b489052df61ccc9c783c880b7289c0dd80a1013606fc02d8081000e0b9c59a80148103026c04a820503b2050c2579431058622a467d822880eb17ac30e86291a0e0e7202dc51107f60f4cb218f870c56020200bc3ab04fa0b8491788d900660a94125805b047a005c0cb93b528ca0de200bc1e7040a0eaca328379075a54540dd83b11f6e07843d5801703c606d408a405b87560b8413e824b00660a9407c8307026e016c1d680e5037601d40cb83930f3a06ac05d83b120e20f2203ac3ab05c20eb40dd922f11ba234c07c8033054a01d41cc80bb06f2550c0df407587560b8413e83ad037648bc46f89090496079c10282610eda005403a89050e661ed497693c90f56195c1bc8e290e0d01d601983ab054a08141308015030a09f4170824b03ce168c0b488e103be0de40df81b52a2a0ec40ff87ab1402085c364825b11d2111202dc3ab049604dc91788df12121554072805b07ba0e142578a530cae153407883230d4a0f044d4801500ea1c1c167810f02a61f4c07a83b10411016e1d583ad0376092c0f3820507f60db41ab805b083a3e1c0b487330792238409481df06f20e4c1a98185036a54545048cf50762005a09bc1370a2213e400a82e7075a03941e081bb095e0b34205862f07a504de0bd83fb00b604dc0b49537063905ee1c280f102da039427383f9095d04de2aa82050756016c20e816902f61ccc0dd88e106f206b47e994ad032e03d439d8f6b07860f240b6825709ce005207cc03307560a9417080f909ea13cc27684db014200540b680f1070a0c741fd836907320f5c7c383fe81f306fc09b807b07560b842d1827d0ba6236c92e88230496079c2dd8033054a0f5c1ff855501f20804482851909161ec47ff40f987560f5c1ff85550b46174c46e88d3049608140b481ff11c20de47e980f9032e005413092d1073104de1d582e10b4609f42e988e5100a08dc11e8137059e001a11bd05907560b8413e8033054a0f5c1ff9153090a02840b983812a960ff41fb40f98b46174c46d88230b7205ec4568fcf0d5a03e424d89710ae60f8a019c1c506de00cc0e9c23b00c906e61eb83fe82af13f41f584eb02d9034e27d816a81570c8c18e408d8c8608ba032c06b0bba0dbc032808d02ae00fc8a984ff09ea00541b480d3060d019604681570bba454c173801506de139c279830701ca4204185803303fe05b41e180f100ca051452c83f10709023601f81570bba454c046801506d2034c3f2836f05ce13d4007408d807e0eac1d4821302ae454c03581b909fe139c0df80ab02da0f0c078875d028a041c0858fa7063a33ac19a8353011a096c07d40ab8156454a0dcc5dd06dd055e2ee8045a2a6011400a84f906dd024e11786470c861d72022c5dd22a601ac17384fb06dd00fe0358045002a024c8a987170e2a06fc8ac915b02ae445c0dc803f229a0ccc8118293228500fe30a848d007d06e602280150126454c0ab9117037e0b9c044902310e6100c88f4157802a1c5c8ac82e7057a0ac484081d3224a04bc4789023229a011c03380a70665024e022809301a700548aa915307821c6439182e7037e034c81182670371034e14b812f222e0af4840409380d6011400a82e722a6003c27a84df01260eac170800d02d9024e022801501260e7c0068420812706fca0383c8808b1bc41e48157008a024c955845281270f240ab80450de2024cb2597d70d2a034a049c3c902ae011403584850d4a1bc4977823701264534955915b057e0ad41f29117224a00e430d868f016221ac20342378de20ee2049c333012633ac0df415784f64552069c4530bba1bc48a980d32cca133c0ab80f0808b187430f804482af1774378915309fa13e4277903101b21874310820f22b105060f684a9058902a620f834a80d706fc003c007122d01168ac87b522b9001e003887300d60112051c237227901ae4208006808b05040ab4007a21a02a4035912d22520a7c80e804501460a244b4966920ea) (ReplayFast.packedGroup 6 0xab41298552818b111c00292b30189020e223800500224acc03480e500a6020c062c1770117051c032408381ca0ac415581c101ba0bfc4d1845b023a0a8a034c1bf00d205140a1800680d3020c0458069012b0394008844700a618bc00282490142217c04a83d3042e33d403685b5018a17fa034c0110106039404580530c5e0924034806d30ce0aac0aa833f248208ea036c4512dee0a52034c447000a014c3178249012e01a403683d30b6a06a4141834e81170394029862f049207d413c8f7b012e01a40368095057e0f141e9815504a649cc11d40838116014c124808304f2019c04a81208107039422380a9049200140298011011616d407492b3010602e2090c0e51ef60afc0aa8929009d03a69ec847924ce09e2045c011088e014c317800504920f4cb21809704f2098c04180b90786050c032408381ca09240a781450562112cb7b82ec802316142eb8011010603947c882bf037a2604317824904a20c8c3d687ab0b26121404582af0c920ccc267810f005b475482f802d2165022e3d58083037a00440728f91057e0054317824904a20c8c1ba825f0142013c0d840838c5e0924128801101060f041ae840f057a1c8a041c5850bae00441ba862f01060054317824904a2004419183750f5a164c157833306a6133ca2881bf05aa022c1f684ff09d605aa045c969057e040c43c4083802a092412887af0106022c0df83c905aa19848e782bf037e0f2433092168117165c2c2824902421e5a041c24906ca21d2008c0530c5e0f4c0df801101060f040de808901d25f6c3a8904d079206b41bd838d11c20de2041c0110c5e014c1e9824904a2020c322930d0771020e0df80150cc607a41248251037e1214186905b23b20224041808b01ca42bc00087f9101a060488297db031e47bc0c381ac83d30cac1949368802318bc02983d3000a092412881e9002206f6072840e802306fc2238011014e5aa40da83c91262463433291ef0ef606f40d541e98c5e014c1e981bf049209442238005002a198c0f48011014e5aa41dc83c9126208348f7877b037a0de20f4c0e5037e005433184471f2202a415f819b239d079e3fc87f51072211c2f0825883b70b4403f41cb82ce0392042c0850029002e0058e4a8373002c121402d801600b20d6c00b065906ae00582dc8337002c18840d5801603520bec00b02f9065e005846a815f002c057418980163cea0c0c00b22ed0006005800082f7002c5e6417580162c0a0b9c00b17bd04de0058c2e825f002c5eb412b80162e52094c3690221040e849812f2089034e005821307520c2a056c2bd2df1027e27280d2813313e40b5408f82b2019203fc30b0017002c0814017878605b2006c09f0131002e00b9241001606fc00b800d00fe02b4094808f0a060eac183812b02d904a600b800b001a01fc1d58307041605b2047c017001a0eac20c8d97011e137c09583af05323e7a005c01500fe0eac094801500fe06fc16a800b239104a627b830681f30c7418a92a28017002c00b83ab24820c1a005c00b0756092c0948017001a03e2094c2cf00fe0ebc0b640f9847e01fa047c017248200341d58d9729f6106203fc0171252005c047820701f215a41e4800b0756092c152807f0e7610049e4837880ff005c047820701f215a41d582a50016092c0f3817b060e0f2475a807f032e140c9e5879d191d03e60bd8eb5002e01fc2de808f040e002c1d5802704960a9418383ff032e079c23783450a06156c3ce84430afa0ec417c88c306b2096c62940cf9cf6076a05cc6eb004901fe00b808f040e0eac15280b9019e023c00583ab049605b41ff81a100fe03d40a194b3105620b492e9379130629041fd8417011606fa03fc017001a0eac005824b03ce065c3ce923b06f203e41d88181060e16cc23c807e81f30be49ac8a6b0979033e00b8027079202b40d080b90ad23da41c881be817324a400b40ad80160aea047c5dd002d015600680148017002c00b822b0bb9008611585d8801705ec1d58307004203e40058017015a05ec37885c309ee1ab40fa85690b6201546c580b90312023c2c98017075608140cb89e702da03c41c184d0811f005c2d8850903ea1ab406784f70b860eac2cc819713ce05b4240808e8173005c2d88509019e16b42e18ec325ca0fec399849b216222c401589332e0a02e207cc00b02f615a47308016811f00ac854400b82f6003c056802101f20eac0b982b9087a0de40d28129032e1da42df855b02ea033c27b85a90a061ab43ce88c70e6e1d04047857903d207ac171842f268e232c45794ff0c7a4de4365800b1481023e3ce85bf0ab616a428197f3011e208440b893b1132225c5208a6d29fd04a600b80270f420f22056c17b025202b41d582a507fe091418340ad815a1ccc01084fd02f604a407c80170b624d9c795816907f60eac1528379060e0694a7a8eec815b05ec094802101f207d405683ab060e005c2d886f10b86362c35681370ea2487a056c17b025203e475a83ab054a0ffc0ba83ab054a0de41ff8087015904de09b83c8830b0e0c1e1417ba482005a0b9c12907560a9209bc3ab054a565c1bc4129802e089c01086f1037e08fc0034099813233d2010c0212f6e005a010c017002a490400680f9075604a41e48021026e4b94795816907f60a94183837902da137c19041378b5e)))) (q (q (ReplayFast.packedGroup 6 0x25c05083a900de06ec3d582ab079e02da019c033029e0192045c00501fd00ce0df803307ba00140c9403381160e9c17380e5006600141ab80c702de01de0df82e700ee043c15680c4818f0e9c0df83c5018a043c03bcffb1ff201dc0d140c59e7e094c3b6968a806712bc52980b9057e0e9c0df83850a9e15342a38c410f9600ca045c1bf05ce039404580b507ba0014146864f00b102d60ea8a1f0c8602f44d480b5095d0276072809d06da190c427408b81160f0a05fc0a1070902e62c0858d095902de4d18cf4810b021425740b5800a05ba04cc4e3013102a61e691ce81470f0438f409d813a0db41ee40958872042c2684085800a0b32041c0d9074e05aa040d189234e09fc90540738152034a035c35d002901a6390808480bb47f48df86fd23f1009631386210049016e51f812a80a70e540f6404f800a06ba01fcd3902662162016c02d037d00ce08781a2805b09cc02c40298182019c08b40119fb63e3c37e8ffa800b210c008953100ba36bc01f80112a6201746d783c9037e02040148005017e00cc11e82e7002a19840164033831e06cc0ef4005802254c402e808100520afc31780531e82111c00282492c56075c050805b06d600cc11f818f00d236bc15f87190c96013a034c74b01ed013e027877c80671dcc11f8e870e3100a60089531125201a402e80112a6218bc0298f410052195c19980bf079200b603f836f0abe5bf446e88d304dd00a6035802900ba0044a98862f00a63d04223800500b602fcb3b83e080530044a98805d031e18bc0298f41088e001412481b3005a1d2c28e802903ba077c00682232c560dac0f98073004a1c8494e402d802254c402e81b3031e18bc0298f41006600b419981de806701740d980112cc254c2016c005088e01a402e81b30066017411180112a6214a42c181b3031e014c2238005005a03dc2238053000a0dac0ef4069802254c46d7805d80fe02040088069037e54c43a880950106056402e82bf01450256a98838b06e65f0c1124083802201a431780532a623d040408249001e020c00a81bf05a646ec15f945d06dd020e0df82e706d201bc81d80b7010604dc17982e9020201ec094831d009609d426d828a810705d40bd83b50ed25eb41b7408180223d22034c01100d202047a48158810306fc0d6914280e74984325823480d30044a98862f00d101be11d800680d306fc0d69143049201a4494823a80d306fc0d683c90456013c034829d0392477c0df807f07b20dbc8dd85a12db601b6173801480d30f241d883cf06de3b640b9404f8796049a019c3c9037e0054951819b0cc2473c15f9216805b0924391872112d222a4187864d0c9608b2014d7db0656520a00ec06919e90046029862f000a09240088029005a007415e82b10066160c2c3815b0b6a573c19482f907a608fc42f84472cee013c063806d00d300347cc8326809f00c40ee81b3089610447284033803a0ac4016885f0c5e014c0148011088e0014124940919ea01bc0da9241047a07d41d1832b065214a40ef83d300190076016824900a6217c0028447002201cc67a81b500de18bc01481bf003a005416a808100d20ab4041804f00660c541e492a3282d020e0df801505aa09240ec800d06965052040c85f00de111c00284a7094607d42eb823c80d300740df802d0492014c42f8005088e00440398cf5036a18bc0148177078a0204089804f00d1020600a82d5088e003405484fd0cc6470a039c1f901be0aac9598176803b00b442f83c1003a01bc06f82ab02ed01be3178053049233d40da81e1001a59841e9401da482014c1e0802d10be18bc0148011088e0014124823d03ea128c0bb82ad055633d41dd885f088e0924037893101da0c5405a801c80df01bc10a811280df06cc0fa8ea103bd01a6974807301f101760ac8006809f00540df84fd01124162016c0292482023a014c04f005a0b9c014814300d500a601480e500a6013c01683c105ce05dc15592410022092406e805d19ea0a8c4d1405d8052013c01692410212108a014c01101ca013c016924105ce014c1e0817700520ab47bd84470c5e001412480a110be02040e0822300e64ba418e825306ba0c4c11a872f089900a6029862f04920f4c2da805d10be063c076802903bd017602e80dd054608ec4d1821102120dc202ec06707cd013e0728053049201740aa815300d20f049208f7b02ee0254155823b067e013a02ec0e50022111c029862f04920b9c15f82b100d23dec1d083a300da054417c805d0b6616d41e9832f00de08ec1e7804e80df0014bbd405d9ef60e8c17c83010492014c03684470c5e00141a7843b2ef63dec0a8805d009e08ac225405dad2602e2016c06901ca0044242844700a618bc00282490106217c062814702ba01bc2c382791ef600a403892e913020f141298f4b021e0c5422392a300ba00b2037c01100d203140a3885f0c5e014c0728447000a09249598177055a0704037825325d1031607280dd057e0ac47bd83a30652078a041c06901ca020c2c381f51ef60afc06e80b98bae08ea041c0690022111c029800504924acc041806f01720e8422882ff020a08c205cc0e505620aac0e080dd1346013c10a811c80df111c317800504920424037810b08960ac415680b9231a0b92041c0e50022111c31780050492020c0378073018a) (q (ReplayFast.packedGroup 6 0x6fa01dc21b04720b1c02983831369002600b80a28007005c0048003014649040008485004a00ec002809f241e462490880f707da1a1c19b8057220500ee9208001013e00942578973090a483c8c49211240203dc02f4009802e01a4321805d043600240bc82508013005c034805d0436000c0fa80090c46187c31082cd03da08e4163824f01be039c1ca8217012206fc1af80b300e2516a004c06900ba190c920821b053a07d42e48001130a1bbc12081ed0bfa09b41a7809f0b6a5d3c1f6400383ea005c000806b082a031c00485851cf60f240df800300d20a744c281db074246ec1e580eb0355000e0fa85851cf6005c063806b0005002600b803b002e031c0358009040a0942004c017018e01ac0fa8e7b0007028c01280091dd609c400182b1056612bc1ba964301f5000e77585fd0a1a005c01280c7082a01ac0fa85c905420904180872f061206ec056819d000605bc02492f10121002600483508077031c03581f50b9201a402e821b053a261437781ed04da498200bc00101e613f42758017008600ec000806f2cba5a4c728406f8002010c102803b01e613fc03780010b0e03cc27f85d706dd01beb2f864300de026c01f89010132048c07c926104da07b40188f2281f316cc1b7406f88f20004b4987ab0dc201bc2d98083847a0192037c6430b320b6c4e182a6808703cc00084fd090a13fc27580428077000407984fd09d613fc242803b00874904041403b8076010c00288a9095d010e00080f309fa190c03780f1055a00fc01d82ab049a03fc19e80f9049e0db4021838481ff00040b384fd07863cf403381150206000201dc2ab055a093400080f309fa039c15981d1056e00ec1328643007e01bc1e180f91e7a01c407dc18d037d03e600080f309fa03e40c2403b800203cc27e803b074e04f40ab403b856e0ab4126800101e613f4321803f00de0f0c01d897d01f3116c19e8165049d03ce07480f281ef47ac18c918881e70004076c167239103a608a800081530eec0bd40218de2008200ac0a90029028e051801481cb1bc411740dd8252005206cc9230029034e378810e818f0d5400a403d807a0052062c6f1023101e63788078817f0f5400a40bb8de2066a030c061002902e6c1980148037006c00a40b78de2362a05ac6f1135102763788a6881371bc444e40998de220fa04bc3050029025637897d681271bc4bc2408d85960052042c6f12cc901de3788c5680e71bc4ac6406f8de249b2034c71500290176388801480a31b7c00a40478db2005201fc6f10dcd00de38f801480671c6400a402d877a0052012c717002900868c6822e802302ec04d40018066004417380150042000427c84e3005a05aa000c01105ce005400080250cae1a9416780330e1e24349b0963b06de00b601280010c3a00441738033045e19240df80e5004202d401682bf0b66009c2ed810f029e068a016c2e70771009603f802100220b9c00a803304ba000400882e70066039400a8485037e022c15a8663230a46bc8538037031202c41d481e6800300cc00882e700420094072807f002a06fc331808b090a097490390a7230a1aac00083a9006e0bda012c0e5095e188400882e70116034c0b7844700e60044173803301ca022c04680770043008400882e70066039401284af0c42024a012c02100220b9c019861d0125008623c801105ce0054167803301ca4904010820f095a166c0df8f5706dd0086920847900220b9c00a82cf00660394010814f028a011ca9584d10d92153c2a681bf004a3deca2b86670432166c1fa8445032e1e541e44025806600441738015004206fc3318479028a54ac268842b0d9201ec1fd9241059e1a94384890d114a11542ae836e804300840028479012a00940df8255007d009607281510b8a1d742a78541037e28d401f40218022051c1b18479012a00140164011a482008404e80e5016e00540fb803300ba09940128011013202e425284a12a5602543ae810703a600142a78541086e0b142ff80db01f601440ef405d816e027401080e5010a001405f4021813a039405b8033095e0084480806e804302dc04e802100d2005405c817d00b90086034809d01ca02dc2d98021095a05f423c86eb021e47f2034d24101ca025c16284af077e0f14529809d016e00cc1cb80bf00d202643ae84372062033c06940bf81e624041ce40b9816e02740198099021a54aa04cc015021e0264908409781ca12bc1df80b7013a00cc04b8901033608bc8ea86470eba043a04ec09d016f0394054c3c1010902760198015013a066c1b0409d81ca02140fb83bf078a094c019808d1e7d025e002806f833602a2019c0970f56025c0728033010a01bc1df83c503ee065204bc0e5006602141e0819b00de0e9c0728033010a0f0408791d480df03940198085078201bc2d98097017212b42ca8479040602d41f7409781ca00cc04283c1000a050404b80b528ce0e7204bc0e500660214250836d00de17642d983c119fa0efc1e281f7078603c40858143063a09e432182da80df0394019808507820efc0fb8097078611e4078810b021a041c03780a1017e0c74002814106da129432189c312023e9407d406f80de06fa04bc0e5016a0054019819b037e025c00284af1352104ca0b83c8812f039405a86eb013a005401981f7058a519c2bd81c70372) (ReplayFast.packedGroup 6 0xc00080b680a702d4001405180020274001404f9016000a026c001012a000a025d7b50005012600180010125011e00180010109010e03b8002808300040398002807f000c0008cd4807b1984001403b85ae000a01cc6cf000500de3568002806300049668002805b1374001402b89de000a014c4f30005006e27b8002803313fc0014017a596000a00ac6630005003e3868002801b00fc001c07f002a0dbc001817300ca0034113892900350036000800f001a00541b7805502da137c06a8e5121a100560008015001a000c0078dbf02e500560bd96e7002a0f242e582f9002e4ffc19887330ea205a4482812e802f00349a1823d000a06fc00382b1057a0afc47b4015802a0e340df4015801a005449293612ab600ca00ac017001a00ccaad88d9268e00547bf817a802f0064123855f001a0cec01984f50b3e556c46d88ad002e1c9400a87610e7a0ae43c582f50c1a219443381bf1126199432d87e90d5211c439d8497093a00e42044019802e003400c80290066556c47288890e7a06ec17c81bf05a25b641d89359056246c2014c0170abe000c0e4878b0c1a000c0e480290029006600b800d0006006401984f50b3e00540e48b430c1a00a600680332ab6239444488d9268e21a42cf84f50abe05ec15c82c9076a1f5c1a696d900c61f143d287a319e50066399873d27fe06ea00bc55f0006564c0b9401582e6000e0008003040a00a40068a6308b65a4c1e78a95053a54241558051022e04b400c802b002a3fc2001c0030002003c014800d09ea556c472888907a2005c1e4807f005200340df96d9076219445319693152a33c40348080802f5fb4014400386de00a40068055000624a400b400380522d6c01483b702f6009c1e48029076e000c0068763005a00c40438027079256740974031800201347f6807c805b00040148055090500a60148083001900a602a816d001a015472880d50002003486884df001d005e0008a632d26542c09680290a9a0bba006c07f001a01b43f2400d80fe00b4111803102fa00dc00683c91db2005a01bc173006300b41118017001a0f240958269005f4f240bd402d8002003c01780170b9608ec01689e111b222d40188e212a9a03d43648a5f02e500c600b85cb005e08ec0b9816d021a02fa017c0170b9608ec00683c9005e0a440168761006613b428389e111ba4de446c88690ec205d40bd8d27034a0ed418b93e6805f000401680170b9608ec9ef80f5021a003c4f088d9116a38840b6402d8002005c2e5823b00da00b4018802f07964f2417d84db02bd00be000800f002e00341e48031005a157c2cf84db2ac2236446e886911a64de400b85cb04760a440ba817302f6116c3b181a52bfe275c919872705e200ba018c02d002e00341e4855f0ec200c4019859f2ac205d40bd81a512c24f9a018c02d002e172c11d806d079600040af84db001d00b60b680170b9608ec00683c9021a02fc1f586c9014a05ca006c02d02ea000401b801700da088c01e817d033200ec00682fb009600c427691bd07b64772006c223025600dc0bd80170b42578c2ae800c807700042d08173001e136c2e9812b2b6e05ea01bc017005a00cc0ba800d2dce00d493f81692a9604ba006c06d01421054027800c80670004007403181420372016c001001e005c2e581c504765fb40168031002e172c0e2823b27be04340b64031ae3223649a38030805b005c2e5971911b24d1c45a81c504765fb40168e2101ea4f7c018c17b1efe05ca016c0170b965c6446c88b5038a08ec0368415005a00c4006831d015600141978277038d00c603d810102f500b62e593df039e03d40e1831c802f01fc1b78061002e00760138172802f0f2403f836f00c205cc03f836f040e08ac03080172792000c4948175025e17040c8817a802f01540b880d108da16f49e48027030624a41e4837703221b3200ac02d0185003620a83dc801308ac1b74003a4fa0a941be83788003005c004800d002a022c1fc8003000206fc0c994f7014e10340338030802f002400683f9095e0d5c00a80170116000c0df8065003a00c413381928063002400680150116000c0008081039a049429c401d801a0fe40048015011605bc00b824d095e000c0008fa7018200c402c80db01b200a200bc00d07f2000c019400d8002005c07480ec8013000c004800d07f208ca006c0090396005c8e44009a482000404780e905820af40018033001200ec1e581bf003a00242e480650006064c1e480df03b2081412781fd0f921cb401b885f070e003449886651fcd00ee00182bd01d206fc1608033056600740c98267001206cc2e48ccf073600eca6b9693027a269402092a08077333c0018081032600240d980df00020d9c3ba821f03b2093c01b80ef06de13ec0064037abaa1d6200ec003037e50847238059010201fc00187990f2e1ca405c80090b920ea40fa81bb0e9e217c09180650a86037c073800103b2177c102801d012e027a012cc4107bd005e00084ff24820dba001c0032482002604180008007005c00080030012009403483a70eba54ac21c8841006e06fc0c694f7014d00de4b9808a8013005c1fc8017006e07d400180090492005c06c862304a202340238235002a397c1d182a1027e0c0406681ba8013005c00183f903da0b3400480e70076187c05e8eeb0166))) (q (ReplayFast.packedGroup 5 0x6ec00982d902e650b43ce923d02361d7c3b083c9004a0172009c07f001204ac00e80272d960f2402d817b0caa069a001c07f001e004c01886970c02011c00e80090256000c1038175075206ec12080d705f2009c0bd83c900b20eca001c07f001204ac34b8693008200740bf83c9004e0e84225844f0332000c3ca85b109c1004e019865700621a54023801d0092004c01383a502e6008c0b6402580fe0f6c8f5402180fe04ec897401d80660074010876d27923cfc0148035006601fc01b802523e20f6c019803723e2474c0a68147029e391c858920f21a641748d4802b015e0a1c071403580fe00cc00e80370076014403491d2805300cc00e876d1e7e00dc012915880430194019801d001e0084004823a804300cc03f8009006e00a40cc8c9f004247ec8a291df0b2a058401f83db23fa46fc036814709a500a603f83a9037650849c7861f036e1dc49048009088e217c01a82f90e92062c1a19003123231042c880d6804300cc03f8009006e066464f91fb2eca0082012c161007d0026007802500120192012c07f0002172c014822303660092014c03300fe00a40ba8131037d01168e9804387b647c201cc0330056006c2fe847f00c6047c01f80bd019500be155844a804b078402280a080430584018401d86de01fc1e4801d04d200bc02f401d805216ac01b83c912c6157c46d88dd266a234c095801d0f721e6c03f83a92d4602a40dd401d87921cec39e8733005206ec03f801d02ea0e3c8f5401d825e61140c78005049d002e8d790a7230a02c4005400f800201fa003c0f10711000e2e18055218a49ea000c03300d20004001800f0b8600ec0038027003a008416c91be8043066422781b7075206ec42f823104d60fa420d858f0b220c94225401d80760074025816d0006003c299822700d2000410e96e6803b000c00e8007837e0f241c680068033189c021803f0749003e0ba81bf0716001e01d8006800700ec001800780d246ea001c1bf0006195c1c683c906e61e5c3b8817a8007001c0ac81bf071a0f241bf81bb06e608f40d985c906de006401d802100f6076400781631fb23d9c00180692385000e0018338801f00642a687710eda0ba4033805711ca237c40289090272003c07a86c90072135417e4021800e05640df837f037608f40d9836f003200ec0ef818b031e06fc2e48021011201ac2a6854100d20092010c069207d001e0df8069000d000e01080028027039400140018002004a036c0d3000501ae00082ee80d30454001406780020c7a031c0e10005018600180010189017e03c800280bb03f400140598176000a011c0230005015e0f7800280ab) (q (ReplayFast.packedGroup 4 0x6c1038003000e0024166800502ea0bac00f400980fe00cc000801b00560ea40dd802d029e051c0b6811f07d6105c08885930b2a1a6c310819f019e005a003c0330002006c015802d000e053c0b68019082d001e01980010056006c0048143001600641f580070c3a00fa005c033000200b40b640098066000c000802b005a0024002841702d90026030861d035d000e019801d0002006c103802d029205340018969035e1874026803902d9000e019807f006e010c019807f000200ac0168037208646dc0df828f0716001420b831a8003000c004800b006601fc01b8001029a0112005c03300fe0024064803700060004010814b078e479c82a8293037d002603f8033006e000c1d481bb001e0924005801d0012000409581bf02fe0f24013800d02ea00440fc802f0b0a176a006c00d00fd003e019807f001600dc00183a9037605bc12682ab000206fc0088175001b0e2c89e400b806601fc0018037003a47c41ed91d300d2081c09a81be8007011c001803f0d22014c00686250c4e187400e8f2b025e001c019801d004e013c1e4400380fe000c30486290c4a189c30e83a9001601d40d7400b80fe000415a82c1037e002c01e8015079251641c44003800607942c3800f003a176c019807f001204ac00e85ab006e081c0ba83a90342) (ReplayFast.packedGroup 0 0x1d0bba00cc03f801d0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36844 : (runProg 6 (evenMask 217) (s36844,get4 s36844 0) p36844).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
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
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1957 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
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
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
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
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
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
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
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
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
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
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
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
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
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
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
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
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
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
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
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
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [40, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [6] [40, 46] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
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
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h23 h30 h62 h64 h78 h84 h87 h92 h93 h104 h108 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := (R u93 Z1466 93)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s36844 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3393,Z6713,(R u1 Z4 1)⟩,⟨(R Z693 u16 16),(R (R Z4376 u23 23) u87 87),(R (R (R Z7822 u64 64) u104 104) u128 128),(R Z693 u16 16)⟩,⟨Z1745,(R Z5149 u78 78),Z1745,Z1745⟩,⟨(R u113 Z2517 113),Z5706,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z156,Z3612,(R (R (R Z6931 u16 16) u64 64) u128 128),Z156⟩,⟨Z994,(R (R Z4753 u22 22) u78 78),Z994,Z994⟩,⟨(R u109 Z1931 109),Z5252,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2679 u84 84),(R (R Z6025 u64 64) u128 128),(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨(R Z321 u23 23),Z3816,(R Z7279 u104 104),(R Z321 u23 23)⟩,⟨(R u93 Z1287 93),(R (R Z4906 u22 22) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2102,(R Z5396 u84 84),Z2102,Z2102⟩,⟨Z2853,(R (R Z6232 u64 64) u128 128),Z2853,Z2853⟩⟩,⟨⟨Z484,Z4120,(R (R (R Z7452 u64 64) u92 92) u128 128),Z484⟩,⟨Z1425,Z5017,Z1425,Z1425⟩,⟨(R u109 Z2314 109),(R (R Z5545 u23 23) u87 87),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3067,(R Z6472 u104 104),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3451,(R Z6774 u16 16),(R u65 Z29 65)⟩,⟨Z776,Z4421,(R (R Z7852 u64 64) u128 128),Z776⟩,⟨Z1778,(R Z5173 u78 78),Z1778,Z1778⟩,⟨(R u113 Z2551 113),Z5774,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z185,Z3654,(R (R Z7015 u64 64) u128 128),Z185⟩,⟨Z1042,(R Z4787 u84 84),Z1042,Z1042⟩,⟨Z1975,Z5300,Z1975,Z1975⟩,⟨(R u113 Z2726 113),Z6084,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z354,Z3861,(R Z7320 u16 16),Z354⟩,⟨Z1323,Z4925,Z1323,Z1323⟩,⟨Z2200,(R (R (R Z5430 u22 22) u23 23) u87 87),Z2200,Z2200⟩,⟨(R (R Z2891 u104 104) u128 128),(R (R (R Z6289 u16 16) u64 64) u128 128),(R (R Z2891 u104 104) u128 128),(R (R Z2891 u104 104) u128 128)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4166 u78 78),(R (R Z7551 u64 64) u128 128),(R u43 Z519 43)⟩,⟨(R (R u93 Z1516 93) u94 94),(R Z5067 u78 78),(R (R u93 Z1516 93) u94 94),(R (R u93 Z1516 93) u94 94)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z5566 u23 23) u87 87),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨(R u62 (R u45 Z3113 45) 62),(R (R Z6546 u92 92) u104 104),(R u62 (R u45 Z3113 45) 62),(R u62 (R u45 Z3113 45) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3500,Z6824,(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4558,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1838,(R Z5202 u84 84),Z1838,Z1838⟩,⟨(R u49 Z2591 49),Z5859,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3708,(R (R Z7094 u64 64) u128 128),(R u65 Z232 65)⟩,⟨Z1137,(R (R Z4814 u23 23) u87 87),Z1137,Z1137⟩,⟨Z2015,(R (R (R Z5335 u23 23) u84 84) u87 87),Z2015,Z2015⟩,⟨(R Z2782 u126 126),(R Z6132 u92 92),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z382,Z3885,(R (R Z7360 u16 16) u92 92),Z382⟩,⟨Z1365,(R Z4953 u22 22),Z1365,Z1365⟩,⟨(R u107 Z2232 107),(R Z5484 u22 22),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u62 Z2963 62),Z6334,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R u107 Z558 107),Z4240,(R (R Z7672 u64 64) u128 128),(R u107 Z558 107)⟩,⟨(R u93 Z1601 93),(R (R Z5089 u22 22) u78 78),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5593,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3234 u64 64),Z6638,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3557,(R (R Z6883 u64 64) u128 128),(R u1 Z101 1)⟩,⟨(R Z932 u84 84),Z4648,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1879,(R (R Z5225 u23 23) u87 87),Z1879,Z1879⟩,⟨Z2646,Z5984,Z2646,Z2646⟩⟩,⟨⟨Z285,Z3762,(R (R (R Z7187 u16 16) u64 64) u128 128),Z285⟩,⟨(R Z1227 u22 22),Z4839,(R Z1227 u22 22),(R Z1227 u22 22)⟩,⟨Z2054,(R Z5373 u84 84),Z2054,Z2054⟩,⟨Z2827,Z6188,Z2827,Z2827⟩⟩,⟨⟨Z429,Z4036,(R Z7401 u92 92),Z429⟩,⟨(R Z1408 u92 92),(R (R Z4976 u23 23) u87 87),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2249 43),(R (R Z5516 u23 23) u87 87),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u43 Z3005 43),(R (R Z6398 u64 64) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R (R Z616 u92 92) u108 108),(R (R (R Z4313 u22 22) u23 23) u87 87),(R (R Z7748 u92 92) u104 104),(R (R Z616 u92 92) u108 108)⟩,⟨(R (R Z1672 u92 92) u94 94),(R Z5115 u78 78),(R (R Z1672 u92 92) u94 94),(R (R Z1672 u92 92) u94 94)⟩,⟨(R u49 Z2491 49),Z5651,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3324,Z6678,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3403,Z6724,(R u1 Z16 1)⟩,⟨(R Z747 u16 16),(R (R Z4384 u23 23) u87 87),(R Z7834 u104 104),(R Z747 u16 16)⟩,⟨Z1755,(R Z5153 u78 78),Z1755,Z1755⟩,⟨Z2522,Z5756,Z2522,Z2522⟩⟩,⟨⟨Z160,Z3619,(R (R Z6945 u64 64) u128 128),Z160⟩,⟨Z998,(R Z4758 u78 78),Z998,Z998⟩,⟨Z1949,Z5268,Z1949,Z1949⟩,⟨(R u49 Z2687 49),Z6034,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z331,Z3829,(R (R Z7292 u64 64) u128 128),Z331⟩,⟨(R u93 Z1299 93),(R Z4911 u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5404 u84 84),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2862 u64 64),(R Z6244 u16 16),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z495,(R (R (R Z4133 u23 23) u78 78) u87 87),(R (R (R Z7478 u64 64) u104 104) u128 128),Z495⟩,⟨Z1429,Z5042,Z1429,Z1429⟩,⟨(R u109 Z2320 109),(R (R Z5550 u23 23) u87 87),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3076,Z6486,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3460,(R Z6783 u92 92),(R u65 Z34 65)⟩,⟨Z811,Z4457,Z811,Z811⟩,⟨Z1782,(R Z5180 u78 78),Z1782,Z1782⟩,⟨(R u113 Z2555 113),Z5779,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3670,(R Z7023 u104 104),(R Z191 u84 84)⟩,⟨(R (R Z1067 u22 22) u29 29),(R Z4792 u84 84),(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,⟨Z1988,Z5307,Z1988,Z1988⟩,⟨(R u62 Z2742 62),Z6094,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z360,Z3866,(R (R Z7333 u16 16) u92 92),Z360⟩,⟨Z1341,Z4933,Z1341,Z1341⟩,⟨(R Z2204 u108 108),(R Z5440 u22 22),(R Z2204 u108 108),(R Z2204 u108 108)⟩,⟨(R u113 Z2921 113),Z6296,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u43 Z528 43),(R Z4188 u78 78),(R (R Z7563 u64 64) u128 128),(R u43 Z528 43)⟩,⟨(R u62 (R u30 Z1532 30) 62),(R Z5072 u78 78),(R u62 (R u30 Z1532 30) 62),(R u62 (R u30 Z1532 30) 62)⟩,⟨(R u45 Z2336 45),(R (R Z5572 u23 23) u87 87),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u109 Z3145 109),(R Z6554 u92 92),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3519,(R Z6845 u92 92),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4576,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1849,(R Z5207 u84 84),Z1849,Z1849⟩,⟨(R u113 Z2605 113),Z5953,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z247,Z3715,(R (R Z7131 u92 92) u104 104),Z247⟩,⟨(R Z1145 u94 94),(R (R Z4820 u23 23) u87 87),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2021,(R Z5340 u84 84),Z2021,Z2021⟩,⟨Z2787,Z6156,Z2787,Z2787⟩⟩,⟨⟨Z390,Z3926,(R Z7380 u16 16),Z390⟩,⟨Z1377,(R Z4961 u22 22),Z1377,Z1377⟩,⟨(R u107 Z2236 107),(R Z5495 u22 22),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2976,Z6356,Z2976,Z2976⟩⟩,⟨⟨(R Z586 u16 16),(R (R (R Z4259 u23 23) u84 84) u87 87),(R (R (R Z7677 u64 64) u104 104) u128 128),(R Z586 u16 16)⟩,⟨Z1608,(R (R Z5101 u22 22) u78 78),Z1608,Z1608⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5608,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3255,(R (R Z6650 u64 64) u128 128),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3572,(R Z6895 u104 104),(R u65 Z116 65)⟩,⟨(R Z959 u23 23),Z4696,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R (R Z1888 u104 104) u108 108),(R (R Z5229 u23 23) u87 87),(R (R Z1888 u104 104) u108 108),(R (R Z1888 u104 104) u108 108)⟩,⟨Z2651,Z5998,Z2651,Z2651⟩⟩,⟨⟨(R Z294 u78 78),Z3767,(R (R Z7201 u64 64) u128 128),(R Z294 u78 78)⟩,⟨Z1247,Z4848,Z1247,Z1247⟩,⟨Z2058,(R Z5377 u84 84),Z2058,Z2058⟩,⟨(R Z2836 u87 87),Z6202,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z459,(R Z4060 u84 84),(R (R Z7410 u64 64) u128 128),Z459⟩,⟨Z1412,Z4988,Z1412,Z1412⟩,⟨(R u45 Z2299 45),(R (R Z5522 u23 23) u87 87),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u43 Z3018 43),(R Z6428 u104 104),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u45 Z625 45),(R Z4321 u22 22),(R (R Z7756 u92 92) u104 104),(R u45 Z625 45)⟩,⟨(R (R Z1676 u92 92) u128 128),(R Z5121 u78 78),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u49 Z2505 49),Z5666,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3328,(R (R Z6688 u64 64) u128 128),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3418,(R Z6748 u16 16),(R u65 Z21 65)⟩,⟨Z755,(R (R Z4396 u23 23) u87 87),(R (R (R Z7841 u64 64) u104 104) u128 128),Z755⟩,⟨Z1770,(R Z5159 u78 78),Z1770,Z1770⟩,⟨(R u49 Z2526 49),Z5762,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z164,Z3637,(R Z6976 u104 104),Z164⟩,⟨Z1002,(R Z4764 u78 78),Z1002,Z1002⟩,⟨Z1957,Z5273,Z1957,Z1957⟩,⟨(R u113 Z2708 113),Z6046,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z344,Z3835,(R (R Z7297 u16 16) u92 92),Z344⟩,⟨(R u30 Z1312 30),(R Z4915 u78 78),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2155,(R (R (R Z5418 u22 22) u23 23) u87 87),Z2155,Z2155⟩,⟨Z2867,(R (R Z6256 u16 16) u92 92),Z2867,Z2867⟩⟩,⟨⟨Z505,(R Z4142 u78 78),(R Z7502 u92 92),Z505⟩,⟨Z1433,Z5051,Z1433,Z1433⟩,⟨(R u109 Z2324 109),(R (R Z5556 u23 23) u87 87),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3099 u108 108) u128 128),(R Z6494 u92 92),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3465,Z6794,(R u1 Z38 1)⟩,⟨Z821,Z4474,Z821,Z821⟩,⟨(R u107 Z1815 107),(R Z5187 u78 78),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2574,Z5785,Z2574,Z2574⟩⟩,⟨⟨(R u1 Z200 1),Z3675,(R (R Z7033 u64 64) u128 128),(R u1 Z200 1)⟩,⟨Z1122,(R Z4798 u84 84),Z1122,Z1122⟩,⟨(R Z1993 u104 104),(R (R Z5324 u22 22) u84 84),(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨(R Z2757 u22 22),Z6102,(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨Z369,Z3875,(R Z7341 u16 16),Z369⟩,⟨(R (R Z1354 u92 92) u94 94),(R Z4940 u84 84),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u43 Z2214 43),(R Z5449 u22 22),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2942,Z6318,Z2942,Z2942⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4198 u23 23) u87 87),(R (R Z7642 u64 64) u128 128),(R u107 Z542 107)⟩,⟨Z1572,(R (R Z5079 u78 78) u84 84),Z1572,Z1572⟩,⟨(R u109 Z2356 109),(R (R Z5577 u23 23) u87 87),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u62 (R u30 Z3165 30) 62),(R (R (R Z6565 u64 64) u92 92) u128 128),(R u62 (R u30 Z3165 30) 62),(R u62 (R u30 Z3165 30) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3525,(R (R Z6868 u64 64) u128 128),(R u65 Z70 65)⟩,⟨Z883,Z4592,Z883,Z883⟩,⟨Z1858,(R Z5213 u22 22),Z1858,Z1858⟩,⟨(R u113 Z2616 113),Z5964,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3733,(R (R (R Z7162 u64 64) u104 104) u128 128),(R Z268 u22 22)⟩,⟨Z1218,(R (R Z4825 u23 23) u87 87),Z1218,Z1218⟩,⟨(R Z2044 u104 104),(R Z5349 u84 84),(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨Z2801,(R (R Z6168 u64 64) u128 128),Z2801,Z2801⟩⟩,⟨⟨(R Z401 u104 104),(R Z3988 u84 84),(R (R Z7386 u16 16) u104 104),(R Z401 u104 104)⟩,⟨Z1383,(R (R Z4967 u23 23) u87 87),Z1383,Z1383⟩,⟨(R u107 Z2240 107),(R Z5503 u22 22),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2988,(R Z6378 u104 104),Z2988,Z2988⟩⟩,⟨⟨(R Z591 u16 16),(R Z4274 u84 84),Z7682,(R Z591 u16 16)⟩,⟨Z1617,(R (R (R Z5106 u23 23) u78 78) u87 87),Z1617,Z1617⟩,⟨(R (R Z2458 u16 16) u64 64),Z5613,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3262 u128 128),(R Z6662 u104 104),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3598,(R (R Z6916 u64 64) u128 128),(R u65 Z126 65)⟩,⟨(R (R Z984 u84 84) u87 87),(R Z4735 u84 84),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨(R u45 Z1898 45),(R (R Z5234 u23 23) u87 87),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2665,Z6010,Z2665,Z2665⟩⟩,⟨⟨(R Z298 u78 78),Z3774,(R (R Z7247 u64 64) u128 128),(R Z298 u78 78)⟩,⟨Z1254,Z4865,Z1254,Z1254⟩,⟨Z2062,(R Z5382 u84 84),Z2062,Z2062⟩,⟨Z2840,(R Z6210 u104 104),Z2840,Z2840⟩⟩,⟨⟨Z470,(R (R Z4068 u23 23) u87 87),Z7430,Z470⟩,⟨Z1417,Z4997,Z1417,Z1417⟩,⟨(R u45 Z2306 45),(R (R Z5526 u23 23) u87 87),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u107 Z3035 107),(R (R Z6448 u64 64) u128 128),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4357 u22 22),(R (R (R Z7765 u64 64) u92 92) u128 128),(R u109 Z657 109)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5128 u78 78),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2509 113),Z5671,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3353,Z6696,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3434,(R Z6764 u16 16),(R u65 Z25 65)⟩,⟨Z772,(R (R Z4404 u23 23) u87 87),(R (R Z7847 u64 64) u128 128),Z772⟩,⟨Z1774,(R Z5167 u78 78),Z1774,Z1774⟩,⟨(R u49 Z2531 49),Z5767,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z176,Z3649,(R Z6997 u92 92),Z176⟩,⟨Z1006,(R (R Z4770 u23 23) u87 87),Z1006,Z1006⟩,⟨Z1965,Z5282,Z1965,Z1965⟩,⟨(R u113 Z2718 113),Z6074,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z350 u87 87),Z3854,(R Z7308 u16 16),(R Z350 u87 87)⟩,⟨(R u30 Z1318 30),(R Z4921 u84 84),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2177,(R (R (R Z5424 u22 22) u23 23) u87 87),Z2177,Z2177⟩,⟨(R (R Z2887 u104 104) u128 128),(R Z6276 u16 16),(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4153 u78 78),(R Z7526 u92 92),(R Z510 u78 78)⟩,⟨(R u93 Z1507 93),(R Z5061 u78 78),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u109 Z2328 109),(R (R Z5561 u23 23) u87 87),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R (R Z3104 u92 92) u108 108) u128 128),(R (R Z6530 u64 64) u128 128),(R (R (R Z3104 u92 92) u108 108) u128 128),(R (R (R Z3104 u92 92) u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3491,(R (R Z6805 u64 64) u128 128),(R u1 Z42 1)⟩,⟨(R Z825 u78 78),Z4492,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u107 Z1828 107),(R Z5196 u84 84),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2579 49),Z5838,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3684,(R (R Z7062 u16 16) u104 104),(R u65 Z225 65)⟩,⟨Z1128,(R Z4809 u22 22),Z1128,Z1128⟩,⟨Z2006,(R (R (R Z5331 u23 23) u84 84) u87 87),Z2006,Z2006⟩,⟨Z2773,Z6112,Z2773,Z2773⟩⟩,⟨⟨(R Z378 u16 16),Z3881,(R (R (R Z7352 u16 16) u64 64) u128 128),(R Z378 u16 16)⟩,⟨(R (R Z1359 u92 92) u94 94),(R Z4948 u84 84),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u43 Z2222 43),(R Z5477 u22 22),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u62 Z2957 62),(R Z6326 u104 104),(R u62 Z2957 62),(R u62 Z2957 62)⟩⟩,⟨⟨(R u107 Z551 107),Z4216,(R Z7650 u92 92),(R u107 Z551 107)⟩,⟨Z1591,(R (R Z5084 u78 78) u84 84),Z1591,Z1591⟩,⟨Z2382,(R (R Z5583 u23 23) u87 87),Z2382,Z2382⟩,⟨(R (R u62 Z3179 62) u64 64),Z6624,(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3548,(R (R (R Z6873 u64 64) u104 104) u128 128),(R u1 Z89 1)⟩,⟨(R Z908 u22 22),Z4624,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1863,(R Z5219 u22 22),Z1863,Z1863⟩,⟨Z2633,Z5972,Z2633,Z2633⟩⟩,⟨⟨(R Z273 u22 22),Z3758,(R Z7177 u16 16),(R Z273 u22 22)⟩,⟨(R (R Z1222 u22 22) u23 23),Z4830,(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,⟨Z2050,(R Z5357 u84 84),Z2050,Z2050⟩,⟨Z2816,Z6176,Z2816,Z2816⟩⟩,⟨⟨(R Z405 u104 104),Z4012,(R (R (R Z7394 u16 16) u64 64) u128 128),(R Z405 u104 104)⟩,⟨Z1398,(R (R Z4972 u23 23) u87 87),Z1398,Z1398⟩,⟨(R u43 Z2245 43),(R (R Z5512 u23 23) u87 87),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z2995 u126 126),Z6386,(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨Z602,(R Z4292 u84 84),(R (R Z7726 u64 64) u128 128),Z602⟩,⟨(R u30 Z1627 30),(R (R (R Z5110 u23 23) u78 78) u87 87),(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R (R Z2483 u104 104) u108 108),Z5622,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3319,(R (R (R Z6670 u64 64) u104 104) u128 128),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z139,Z3603,(R Z6925 u16 16),Z139⟩,⟨Z990,Z4745,Z990,Z990⟩,⟨(R u109 Z1918 109),Z5246,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2675,Z6018,Z2675,Z2675⟩⟩,⟨⟨Z305,Z3800,(R (R (R Z7256 u64 64) u92 92) u128 128),Z305⟩,⟨(R u93 Z1281 93),Z4891,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2066,(R Z5390 u84 84),Z2066,Z2066⟩,⟨Z2846,Z6220,Z2846,Z2846⟩⟩,⟨⟨Z477,Z4092,(R Z7448 u92 92),Z477⟩,⟨Z1421,Z5013,Z1421,Z1421⟩,⟨(R u45 Z2310 45),(R (R Z5531 u23 23) u87 87),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u107 Z3044 107),(R Z6456 u92 92),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4371 u23 23) u87 87),(R (R (R Z7807 u64 64) u104 104) u128 128),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5133 u78 78),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2513 113),Z5679,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3375,(R (R Z6706 u64 64) u128 128),Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3395,Z6716,(R u1 Z5 1)⟩,⟨Z724,(R (R Z4381 u23 23) u87 87),(R (R Z7826 u64 64) u128 128),Z724⟩,⟨Z1746,(R Z5150 u78 78),Z1746,Z1746⟩,⟨(R u113 Z2518 113),Z5753,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z157,Z3613,(R Z6936 u92 92),Z157⟩,⟨Z995,(R (R (R Z4754 u23 23) u78 78) u87 87),Z995,Z995⟩,⟨Z1939,Z5253,Z1939,Z1939⟩,⟨(R Z2680 u84 84),(R (R Z6026 u64 64) u128 128),(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨(R Z323 u23 23),Z3818,(R (R (R Z7282 u64 64) u104 104) u128 128),(R Z323 u23 23)⟩,⟨Z1290,(R (R (R Z4907 u23 23) u78 78) u87 87),Z1290,Z1290⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5399 u84 84),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2856,(R Z6236 u16 16),Z2856,Z2856⟩⟩,⟨⟨Z485,(R Z4124 u78 78),(R (R Z7473 u64 64) u128 128),Z485⟩,⟨Z1426,Z5018,Z1426,Z1426⟩,⟨(R u109 Z2315 109),(R (R Z5546 u23 23) u87 87),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3073 u64 64),Z6476,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3452,(R (R (R Z6778 u16 16) u64 64) u128 128),(R u65 Z30 65)⟩,⟨Z808,Z4423,Z808,Z808⟩,⟨Z1779,(R Z5175 u78 78),Z1779,Z1779⟩,⟨(R u113 Z2552 113),Z5775,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3656,(R Z7016 u104 104),(R Z188 u84 84)⟩,⟨(R (R (R Z1063 u22 22) u23 23) u29 29),(R Z4789 u84 84),(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R (R Z1063 u22 22) u23 23) u29 29)⟩,⟨Z1976,Z5302,Z1976,Z1976⟩,⟨Z2731,Z6086,Z2731,Z2731⟩⟩,⟨⟨Z356,Z3862,(R (R Z7322 u16 16) u92 92),Z356⟩,⟨(R u30 Z1324 30),Z4927,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2201,(R Z5431 u22 22),Z2201,Z2201⟩,⟨(R (R Z2892 u104 104) u128 128),(R (R (R Z6290 u16 16) u64 64) u128 128),(R (R Z2892 u104 104) u128 128),(R (R Z2892 u104 104) u128 128)⟩⟩,⟨⟨(R u43 Z521 43),(R Z4168 u78 78),(R Z7552 u104 104),(R u43 Z521 43)⟩,⟨(R (R u93 Z1517 93) u94 94),(R Z5068 u78 78),(R (R u93 Z1517 93) u94 94),(R (R u93 Z1517 93) u94 94)⟩,⟨(R u45 Z2333 45),(R (R Z5567 u23 23) u87 87),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u45 Z3117 45),(R (R Z6548 u92 92) u104 104),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3501,Z6825,(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4560,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1840,(R Z5203 u84 84),Z1840,Z1840⟩,⟨(R u113 Z2602 113),Z5867,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3710,(R Z7108 u92 92),(R u65 Z233 65)⟩,⟨Z1140,(R (R Z4816 u23 23) u87 87),Z1140,Z1140⟩,⟨Z2017,(R (R (R Z5336 u23 23) u84 84) u87 87),Z2017,Z2017⟩,⟨(R Z2784 u126 126),Z6140,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z384,Z3886,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),Z384⟩,⟨Z1366,(R Z4954 u22 22),Z1366,Z1366⟩,⟨(R u107 Z2233 107),(R Z5485 u22 22),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u62 Z2965 62),Z6342,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z559,Z4252,(R Z7673 u104 104),Z559⟩,⟨(R u93 Z1602 93),(R (R Z5093 u22 22) u78 78),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5594,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3235 u64 64),Z6640,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3559,(R Z6885 u16 16),(R u1 Z102 1)⟩,⟨(R Z933 u84 84),Z4676,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R (R Z1884 u104 104) u108 108),(R (R Z5226 u23 23) u87 87),(R (R Z1884 u104 104) u108 108),(R (R Z1884 u104 104) u108 108)⟩,⟨Z2647,Z5986,Z2647,Z2647⟩⟩,⟨⟨Z286,Z3763,Z7191,Z286⟩,⟨Z1241,Z4840,Z1241,Z1241⟩,⟨Z2055,(R Z5374 u84 84),Z2055,Z2055⟩,⟨Z2830,Z6190,Z2830,Z2830⟩⟩,⟨⟨(R u65 Z437 65),Z4048,(R Z7405 u104 104),(R u65 Z437 65)⟩,⟨(R Z1409 u92 92),(R (R Z4978 u23 23) u87 87),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2250 43),(R (R Z5517 u23 23) u87 87),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u43 Z3009 43),(R (R Z6400 u64 64) u128 128),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R (R Z617 u92 92) u108 108),(R (R (R Z4314 u22 22) u23 23) u87 87),(R Z7750 u92 92),(R (R Z617 u92 92) u108 108)⟩,⟨(R (R (R Z1673 u92 92) u94 94) u128 128),(R Z5117 u78 78),(R (R (R Z1673 u92 92) u94 94) u128 128),(R (R (R Z1673 u92 92) u94 94) u128 128)⟩,⟨(R u49 Z2492 49),Z5663,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3325,Z6682,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3412,(R (R Z6730 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R Z748 u16 16),(R (R Z4385 u23 23) u87 87),(R (R (R Z7836 u64 64) u104 104) u128 128),(R Z748 u16 16)⟩,⟨Z1756,(R Z5154 u78 78),Z1756,Z1756⟩,⟨(R u49 Z2523 49),Z5758,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z161,Z3620,(R (R Z6958 u64 64) u128 128),Z161⟩,⟨Z999,(R Z4759 u78 78),Z999,Z999⟩,⟨Z1950,Z5269,Z1950,Z1950⟩,⟨(R u49 Z2688 49),Z6036,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z333,Z3830,(R Z7293 u16 16),Z333⟩,⟨Z1304,(R Z4912 u78 78),Z1304,Z1304⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5407 u84 84),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2864 u64 64),(R Z6246 u16 16),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z499,(R (R (R Z4134 u23 23) u78 78) u87 87),(R (R Z7482 u64 64) u128 128),Z499⟩,⟨Z1430,Z5044,Z1430,Z1430⟩,⟨(R u109 Z2321 109),(R (R Z5551 u23 23) u87 87),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3077 u64 64),Z6488,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3462,Z6788,Z35⟩,⟨Z812,Z4458,Z812,Z812⟩,⟨Z1784,(R Z5182 u78 78),Z1784,Z1784⟩,⟨(R u113 Z2556 113),Z5780,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3671,(R Z7024 u104 104),(R Z192 u84 84)⟩,⟨(R u93 Z1076 93),(R Z4793 u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1990 u104 104),Z5309,(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨(R u62 Z2745 62),Z6096,(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨Z363,Z3868,(R (R Z7337 u16 16) u104 104),Z363⟩,⟨Z1342,Z4934,Z1342,Z1342⟩,⟨(R Z2205 u108 108),(R Z5442 u22 22),(R Z2205 u108 108),(R Z2205 u108 108)⟩,⟨(R u113 Z2924 113),Z6304,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4192 u84 84),(R (R Z7565 u64 64) u128 128),(R u43 Z530 43)⟩,⟨(R u62 (R u30 Z1535 30) 62),(R (R (R (R Z5074 u23 23) u78 78) u84 84) u87 87),(R u62 (R u30 Z1535 30) 62),(R u62 (R u30 Z1535 30) 62)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z5573 u23 23) u87 87),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6558 u92 92),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3521,(R Z6846 u92 92),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4585,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1850,(R (R (R Z5208 u22 22) u23 23) u87 87),Z1850,Z1850⟩,⟨(R u113 Z2612 113),Z5956,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z249,Z3716,(R (R (R Z7136 u64 64) u92 92) u128 128),Z249⟩,⟨(R Z1146 u94 94),(R (R Z4821 u23 23) u87 87),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2038,(R Z5342 u84 84),Z2038,Z2038⟩,⟨Z2789,Z6160,Z2789,Z2789⟩⟩,⟨⟨Z391,Z3934,(R Z7381 u16 16),Z391⟩,⟨Z1378,(R Z4963 u22 22),Z1378,Z1378⟩,⟨(R u107 Z2237 107),(R Z5499 u22 22),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2982,(R Z6362 u92 92),Z2982,Z2982⟩⟩,⟨⟨(R Z587 u16 16),(R (R (R Z4260 u23 23) u84 84) u87 87),Z7678,(R Z587 u16 16)⟩,⟨(R u93 Z1610 93),(R (R (R Z5102 u23 23) u78 78) u87 87),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨Z2435,Z5609,Z2435,Z2435⟩,⟨(R Z3258 u128 128),(R Z6654 u104 104),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3575,(R (R Z6900 u64 64) u128 128),(R u65 Z117 65)⟩,⟨Z960,Z4708,Z960,Z960⟩,⟨(R (R Z1889 u104 104) u108 108),(R (R Z5230 u23 23) u87 87),(R (R Z1889 u104 104) u108 108),(R (R Z1889 u104 104) u108 108)⟩,⟨Z2659,Z6000,Z2659,Z2659⟩⟩,⟨⟨(R Z295 u78 78),Z3769,Z7203,(R Z295 u78 78)⟩,⟨(R (R Z1249 u84 84) u87 87),Z4859,(R (R Z1249 u84 84) u87 87),(R (R Z1249 u84 84) u87 87)⟩,⟨Z2059,(R Z5378 u84 84),Z2059,Z2059⟩,⟨(R Z2837 u87 87),Z6204,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z460,(R Z4061 u22 22),(R Z7424 u92 92),Z460⟩,⟨Z1414,Z4990,Z1414,Z1414⟩,⟨(R u45 Z2300 45),(R (R Z5523 u23 23) u87 87),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u107 Z3028 107),Z6432,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u45 Z627 45),(R Z4324 u22 22),(R (R (R (R Z7758 u64 64) u92 92) u104 104) u128 128),(R u45 Z627 45)⟩,⟨(R (R (R Z1677 u92 92) u94 94) u128 128),(R Z5122 u78 78),(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R (R Z1677 u92 92) u94 94) u128 128)⟩,⟨(R u113 Z2506 113),Z5667,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3337,Z6690,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3420,(R Z6754 u92 92),(R u65 Z22 65)⟩,⟨Z756,(R (R Z4397 u23 23) u87 87),(R (R (R Z7842 u64 64) u104 104) u128 128),Z756⟩,⟨Z1771,(R Z5162 u78 78),Z1771,Z1771⟩,⟨(R u49 Z2528 49),Z5763,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z165,Z3639,(R (R Z6981 u64 64) u128 128),Z165⟩,⟨Z1003,(R Z4765 u78 78),Z1003,Z1003⟩,⟨Z1959,Z5276,Z1959,Z1959⟩,⟨(R u113 Z2712 113),Z6048,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z347 u87 87),Z3837,(R Z7302 u16 16),(R Z347 u87 87)⟩,⟨(R u30 Z1313 30),(R Z4916 u78 78),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2169,(R (R (R Z5419 u22 22) u23 23) u87 87),Z2169,Z2169⟩,⟨Z2870,(R Z6264 u16 16),Z2870,Z2870⟩⟩,⟨⟨(R Z506 u78 78),(R Z4144 u78 78),(R Z7506 u104 104),(R Z506 u78 78)⟩,⟨Z1439,(R (R Z5058 u22 22) u78 78),Z1439,Z1439⟩,⟨(R u109 Z2325 109),(R (R Z5558 u23 23) u87 87),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R (R Z3101 u92 92) u108 108) u128 128),Z6508,(R (R (R Z3101 u92 92) u108 108) u128 128),(R (R (R Z3101 u92 92) u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3467,(R Z6796 u92 92),(R u1 Z39 1)⟩,⟨Z822,Z4476,Z822,Z822⟩,⟨(R u107 Z1818 107),(R Z5191 u78 78),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2575,Z5787,Z2575,Z2575⟩⟩,⟨⟨(R u1 Z201 1),Z3677,(R (R Z7035 u64 64) u128 128),(R u1 Z201 1)⟩,⟨Z1124,(R (R (R Z4799 u22 22) u23 23) u87 87),Z1124,Z1124⟩,⟨Z1994,(R (R (R Z5327 u23 23) u84 84) u87 87),Z1994,Z1994⟩,⟨Z2764,(R Z6106 u16 16),Z2764,Z2764⟩⟩,⟨⟨Z372,Z3877,(R (R (R Z7342 u16 16) u64 64) u128 128),Z372⟩,⟨(R (R Z1355 u92 92) u94 94),(R Z4942 u84 84),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u43 Z2216 43),(R Z5450 u22 22),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2946,Z6320,Z2946,Z2946⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4200 u23 23) u87 87),(R (R Z7646 u92 92) u104 104),(R u107 Z545 107)⟩,⟨Z1578,(R (R Z5080 u78 78) u84 84),Z1578,Z1578⟩,⟨(R u109 Z2357 109),(R (R Z5578 u23 23) u87 87),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u62 (R u30 Z3167 30) 62),(R (R (R Z6566 u64 64) u92 92) u128 128),(R u62 (R u30 Z3167 30) 62),(R u62 (R u30 Z3167 30) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3545,(R Z6869 u104 104),(R u65 Z71 65)⟩,⟨(R Z904 u22 22),Z4596,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1859,(R Z5214 u22 22),Z1859,Z1859⟩,⟨(R u113 Z2617 113),(R Z5966 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3735,(R (R Z7169 u64 64) u128 128),(R Z270 u22 22)⟩,⟨Z1219,Z4826,Z1219,Z1219⟩,⟨(R Z2046 u104 104),(R Z5353 u84 84),(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨Z2804,(R Z6170 u16 16),Z2804,Z2804⟩⟩,⟨⟨(R Z402 u104 104),(R (R Z3996 u23 23) u87 87),(R (R (R (R Z7387 u16 16) u64 64) u104 104) u128 128),(R Z402 u104 104)⟩,⟨Z1384,(R (R Z4969 u23 23) u87 87),Z1384,Z1384⟩,⟨(R (R u107 Z2241 107) u108 108),(R Z5505 u22 22),(R (R u107 Z2241 107) u108 108),(R (R u107 Z2241 107) u108 108)⟩,⟨Z2992,(R Z6380 u104 104),Z2992,Z2992⟩⟩,⟨⟨Z592,(R Z4276 u84 84),(R (R Z7684 u64 64) u128 128),Z592⟩,⟨(R Z1623 u87 87),(R (R (R Z5107 u23 23) u78 78) u87 87),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5614,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3263,(R Z6664 u104 104),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3599,(R Z6918 u16 16),(R u65 Z127 65)⟩,⟨(R (R Z985 u84 84) u87 87),(R Z4736 u22 22),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R u45 Z1904 45),Z5235,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2666,Z6012,Z2666,Z2666⟩⟩,⟨⟨(R Z299 u78 78),Z3794,(R Z7250 u92 92),(R Z299 u78 78)⟩,⟨(R Z1275 u29 29),Z4867,(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨Z2063,(R Z5383 u84 84),Z2063,Z2063⟩,⟨Z2841,Z6214,Z2841,Z2841⟩⟩,⟨⟨Z471,Z4076,(R (R Z7433 u64 64) u128 128),Z471⟩,⟨Z1418,Z4999,Z1418,Z1418⟩,⟨(R u45 Z2307 45),(R (R Z5527 u23 23) u87 87),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u107 Z3037 107),Z6450,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4359 u22 22),(R (R (R Z7768 u64 64) u92 92) u128 128),(R u109 Z659 109)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5130 u78 78),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2510 113),Z5674,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3357,(R (R Z6698 u64 64) u128 128),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3436,(R Z6765 u16 16),(R u65 Z26 65)⟩,⟨Z773,(R (R Z4408 u23 23) u87 87),(R (R Z7848 u64 64) u128 128),Z773⟩,⟨Z1775,(R Z5169 u78 78),Z1775,Z1775⟩,⟨(R u49 Z2532 49),Z5768,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z178,Z3651,(R Z6999 u92 92),Z178⟩,⟨Z1007,Z4775,Z1007,Z1007⟩,⟨Z1966,Z5284,Z1966,Z1966⟩,⟨(R u113 Z2719 113),Z6076,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z351 u87 87),Z3858,(R (R Z7310 u16 16) u92 92),(R Z351 u87 87)⟩,⟨(R u30 Z1319 30),(R Z4922 u22 22),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2178,(R (R (R Z5425 u22 22) u23 23) u87 87),Z2178,Z2178⟩,⟨(R Z2888 u128 128),(R Z6278 u16 16),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4156 u78 78),(R Z7528 u92 92),(R Z511 u78 78)⟩,⟨(R (R u93 Z1513 93) u94 94),(R Z5064 u78 78),(R (R u93 Z1513 93) u94 94),(R (R u93 Z1513 93) u94 94)⟩,⟨Z2329,(R (R Z5562 u23 23) u87 87),Z2329,Z2329⟩,⟨Z3105,(R Z6540 u92 92),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3493,(R Z6819 u92 92),(R u1 Z43 1)⟩,⟨(R Z826 u78 78),Z4496,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u107 Z1830 107),(R Z5199 u84 84),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2586 49),Z5842,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3686,(R Z7065 u16 16),(R u65 Z226 65)⟩,⟨Z1131,(R Z4810 u22 22),Z1131,Z1131⟩,⟨Z2008,(R (R (R Z5332 u23 23) u84 84) u87 87),Z2008,Z2008⟩,⟨Z2776,Z6114,Z2776,Z2776⟩⟩,⟨⟨(R Z379 u16 16),Z3882,(R (R Z7357 u16 16) u92 92),(R Z379 u16 16)⟩,⟨Z1360,(R Z4949 u84 84),Z1360,Z1360⟩,⟨(R u43 Z2223 43),(R Z5478 u22 22),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u62 Z2958 62),(R Z6328 u104 104),(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨(R u107 Z554 107),Z4220,(R (R (R Z7651 u64 64) u92 92) u128 128),(R u107 Z554 107)⟩,⟨(R (R Z1593 u23 23) u29 29),(R (R Z5085 u78 78) u84 84),(R (R Z1593 u23 23) u29 29),(R (R Z1593 u23 23) u29 29)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z5585 u23 23) u87 87),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3211,(R (R Z6626 u64 64) u128 128),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3550,(R (R Z6877 u64 64) u128 128),(R u1 Z91 1)⟩,⟨Z926,Z4628,Z926,Z926⟩,⟨Z1866,(R Z5221 u22 22),Z1866,Z1866⟩,⟨Z2637,Z5974,Z2637,Z2637⟩⟩,⟨⟨Z276,Z3759,(R (R Z7178 u16 16) u92 92),Z276⟩,⟨(R (R Z1223 u22 22) u23 23),Z4834,(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨Z2051,(R Z5358 u84 84),Z2051,Z2051⟩,⟨Z2818,Z6178,Z2818,Z2818⟩⟩,⟨⟨(R u1 Z411 1),Z4016,(R (R (R Z7396 u16 16) u64 64) u128 128),(R u1 Z411 1)⟩,⟨Z1399,(R (R Z4973 u23 23) u87 87),Z1399,Z1399⟩,⟨(R u43 Z2246 43),(R (R Z5513 u23 23) u87 87),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z2997 u126 126),Z6388,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4296 u84 84),(R (R Z7732 u64 64) u128 128),(R Z613 u108 108)⟩,⟨(R u30 Z1636 30),(R (R (R Z5111 u23 23) u78 78) u87 87),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R (R Z2484 u108 108) u128 128),Z5640,(R (R Z2484 u108 108) u128 128),(R (R Z2484 u108 108) u128 128)⟩,⟨Z3321,(R (R (R Z6672 u64 64) u104 104) u128 128),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z141,Z3606,(R (R Z6926 u16 16) u104 104),Z141⟩,⟨Z991,Z4748,Z991,Z991⟩,⟨(R u109 Z1924 109),Z5248,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2676 u84 84),Z6020,(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨Z309,Z3810,(R Z7272 u104 104),Z309⟩,⟨Z1283,Z4902,Z1283,Z1283⟩,⟨Z2067,(R Z5392 u84 84),Z2067,Z2067⟩,⟨Z2847,Z6222,Z2847,Z2847⟩⟩,⟨⟨Z478,Z4100,(R Z7449 u92 92),Z478⟩,⟨Z1422,Z5014,Z1422,Z1422⟩,⟨(R u45 Z2311 45),(R (R Z5542 u23 23) u87 87),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u107 Z3045 107),Z6464,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u30 Z677 30),(R (R Z4372 u23 23) u87 87),(R (R Z7814 u64 64) u128 128),(R u30 Z677 30)⟩,⟨Z1731,(R Z5135 u78 78),Z1731,Z1731⟩,⟨(R u113 Z2514 113),Z5690,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3378,(R (R Z6708 u64 64) u128 128),Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3399,Z6719,(R u1 Z9 1)⟩,⟨Z741,(R (R Z4382 u23 23) u87 87),(R (R Z7829 u64 64) u128 128),Z741⟩,⟨Z1749,(R Z5151 u78 78),Z1749,Z1749⟩,⟨(R u113 Z2519 113),Z5754,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z158,Z3614,(R Z6940 u104 104),Z158⟩,⟨Z996,(R Z4755 u78 78),Z996,Z996⟩,⟨Z1943,Z5255,Z1943,Z1943⟩,⟨Z2681,(R (R Z6028 u64 64) u128 128),Z2681,Z2681⟩⟩,⟨⟨Z328,Z3823,(R (R Z7286 u64 64) u128 128),Z328⟩,⟨(R u93 Z1292 93),(R Z4908 u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5400 u84 84),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2859,(R Z6238 u16 16),Z2859,Z2859⟩⟩,⟨⟨Z488,(R (R Z4128 u78 78) u84 84),(R Z7474 u104 104),Z488⟩,⟨Z1427,Z5020,Z1427,Z1427⟩,⟨(R u109 Z2316 109),(R (R Z5547 u23 23) u87 87),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3074 u64 64),Z6478,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3454,Z6779,(R u65 Z31 65)⟩,⟨Z809,Z4432,Z809,Z809⟩,⟨Z1780,(R Z5177 u78 78),Z1780,Z1780⟩,⟨(R u113 Z2553 113),Z5776,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z189,Z3658,(R (R Z7021 u64 64) u128 128),Z189⟩,⟨(R (R (R Z1064 u22 22) u23 23) u29 29),(R Z4790 u84 84),(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R (R Z1064 u22 22) u23 23) u29 29)⟩,⟨Z1986,Z5303,Z1986,Z1986⟩,⟨Z2734,Z6090,Z2734,Z2734⟩⟩,⟨⟨Z357,Z3863,(R (R (R Z7331 u16 16) u64 64) u128 128),Z357⟩,⟨(R u30 Z1325 30),Z4928,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R Z2202 u108 108),(R Z5438 u22 22),(R Z2202 u108 108),(R Z2202 u108 108)⟩,⟨(R u49 Z2902 49),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4172 u78 78),(R Z7554 u104 104),(R u43 Z522 43)⟩,⟨(R u93 Z1518 93),(R Z5069 u78 78),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u45 Z2334 45),(R (R Z5569 u23 23) u87 87),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u45 Z3119 45),(R Z6550 u92 92),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3505,(R (R Z6828 u64 64) u128 128),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4568,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1841,(R Z5204 u84 84),Z1841,Z1841⟩,⟨(R u113 Z2603 113),Z5875,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3712,(R Z7112 u104 104),(R u65 Z239 65)⟩,⟨(R Z1142 u94 94),(R (R Z4817 u23 23) u87 87),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2018,(R (R (R Z5337 u23 23) u84 84) u87 87),Z2018,Z2018⟩,⟨(R Z2785 u126 126),(R Z6148 u104 104),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z385,(R Z3910 u84 84),(R (R (R Z7376 u16 16) u64 64) u128 128),Z385⟩,⟨Z1367,(R Z4958 u22 22),Z1367,Z1367⟩,⟨(R u107 Z2234 107),(R Z5487 u22 22),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2970,(R (R Z6346 u64 64) u128 128),Z2970,Z2970⟩⟩,⟨⟨Z565,(R (R (R Z4257 u23 23) u84 84) u87 87),(R Z7674 u104 104),Z565⟩,⟨Z1604,(R (R Z5094 u22 22) u78 78),Z1604,Z1604⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5595,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3236 u64 64),Z6646,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3560,Z6889,(R u1 Z104 1)⟩,⟨(R Z957 u23 23),Z4680,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R (R Z1885 u104 104) u108 108),(R (R Z5227 u23 23) u87 87),(R (R Z1885 u104 104) u108 108),(R (R Z1885 u104 104) u108 108)⟩,⟨Z2648,(R Z5990 u92 92),Z2648,Z2648⟩⟩,⟨⟨Z289,Z3764,(R Z7192 u92 92),Z289⟩,⟨Z1242,Z4841,Z1242,Z1242⟩,⟨Z2056,(R Z5375 u84 84),Z2056,Z2056⟩,⟨Z2834,(R Z6194 u92 92),Z2834,Z2834⟩⟩,⟨⟨(R u65 Z440 65),(R Z4052 u78 78),Z7406,(R u65 Z440 65)⟩,⟨(R Z1410 u92 92),Z4979,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2251 43),(R (R Z5518 u23 23) u87 87),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u43 Z3011 43),(R Z6412 u92 92),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z618,(R (R (R Z4315 u22 22) u23 23) u87 87),(R (R (R Z7753 u64 64) u92 92) u128 128),Z618⟩,⟨(R (R (R Z1674 u92 92) u94 94) u128 128),(R Z5119 u78 78),(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128)⟩,⟨(R u49 Z2495 49),Z5664,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3326,Z6684,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3415,(R Z6732 u16 16),(R u65 Z19 65)⟩,⟨(R Z749 u16 16),(R (R Z4388 u23 23) u87 87),(R Z7837 u104 104),(R Z749 u16 16)⟩,⟨Z1768,(R Z5156 u78 78),Z1768,Z1768⟩,⟨(R u49 Z2524 49),Z5760,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z162,Z3632,(R Z6972 u92 92),Z162⟩,⟨Z1000,(R Z4760 u78 78),Z1000,Z1000⟩,⟨Z1955,Z5270,Z1955,Z1955⟩,⟨(R u49 Z2693 49),(R Z6038 u16 16),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z335,Z3831,(R Z7295 u16 16),Z335⟩,⟨Z1307,(R Z4913 u78 78),Z1307,Z1307⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5411 u84 84),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2865 u64 64),(R Z6248 u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z500,(R (R (R Z4135 u23 23) u78 78) u87 87),(R (R Z7488 u64 64) u128 128),Z500⟩,⟨Z1431,Z5048,Z1431,Z1431⟩,⟨(R u109 Z2322 109),(R (R Z5553 u23 23) u87 87),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3078 u64 64),(R (R Z6490 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3463,Z6790,(R u1 Z36 1)⟩,⟨Z813,Z4460,Z813,Z813⟩,⟨(R u43 Z1789 43),(R Z5184 u78 78),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2557 113),Z5782,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3672,(R (R (R Z7026 u64 64) u104 104) u128 128),(R Z193 u84 84)⟩,⟨(R u93 Z1077 93),(R Z4794 u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1991 u104 104),Z5311,(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨(R u62 Z2748 62),(R (R Z6098 u64 64) u128 128),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z365,Z3873,(R Z7338 u16 16),Z365⟩,⟨Z1343,Z4936,Z1343,Z1343⟩,⟨(R u43 Z2212 43),(R Z5445 u22 22),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u113 Z2928 113),(R Z6310 u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4194 u22 22),(R (R Z7566 u64 64) u128 128),(R u43 Z531 43)⟩,⟨(R u62 (R u30 Z1538 30) 62),(R (R Z5076 u78 78) u84 84),(R u62 (R u30 Z1538 30) 62),(R u62 (R u30 Z1538 30) 62)⟩,⟨(R u45 Z2338 45),(R (R Z5574 u23 23) u87 87),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6560 u92 92),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3522,(R (R (R Z6847 u64 64) u92 92) u128 128),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4586,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1853,(R Z5209 u22 22),Z1853,Z1853⟩,⟨(R u113 Z2613 113),Z5960,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z258,Z3718,(R (R Z7157 u64 64) u128 128),Z258⟩,⟨(R Z1147 u94 94),(R (R Z4822 u23 23) u87 87),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2041,(R Z5343 u84 84),Z2041,Z2041⟩,⟨Z2792,Z6162,Z2792,Z2792⟩⟩,⟨⟨Z393,Z3976,(R (R (R Z7382 u16 16) u64 64) u128 128),Z393⟩,⟨Z1381,(R Z4965 u22 22),Z1381,Z1381⟩,⟨(R u107 Z2238 107),(R Z5500 u22 22),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2986,(R Z6364 u92 92),Z2986,Z2986⟩⟩,⟨⟨(R Z588 u16 16),(R Z4264 u84 84),Z7679,(R Z588 u16 16)⟩,⟨(R u93 Z1611 93),(R (R (R Z5103 u23 23) u78 78) u87 87),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R Z2456 u64 64),Z5611,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3260 u128 128),(R Z6658 u104 104),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3578,(R Z6907 u92 92),(R u65 Z118 65)⟩,⟨Z982,Z4720,Z982,Z982⟩,⟨Z1890,(R (R Z5231 u23 23) u87 87),Z1890,Z1890⟩,⟨Z2660,Z6002,Z2660,Z2660⟩⟩,⟨⟨Z296,Z3771,(R Z7228 u92 92),Z296⟩,⟨(R (R Z1250 u84 84) u87 87),Z4860,(R (R Z1250 u84 84) u87 87),(R (R Z1250 u84 84) u87 87)⟩,⟨Z2060,(R Z5379 u84 84),Z2060,Z2060⟩,⟨(R Z2838 u87 87),Z6206,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z463,(R Z4062 u22 22),(R Z7428 u104 104),Z463⟩,⟨Z1415,Z4992,Z1415,Z1415⟩,⟨(R u45 Z2301 45),(R (R Z5524 u23 23) u87 87),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3031 107),Z6444,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4340 u22 22),(R Z7761 u92 92),(R u45 Z631 45)⟩,⟨Z1678,(R Z5124 u78 78),Z1678,Z1678⟩,⟨(R u113 Z2507 113),Z5668,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3339,Z6692,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3432,Z6761,(R u65 Z23 65)⟩,⟨Z758,(R (R Z4399 u23 23) u87 87),Z7843,Z758⟩,⟨Z1772,(R Z5164 u78 78),Z1772,Z1772⟩,⟨(R u49 Z2529 49),Z5764,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z172,Z3641,(R Z6994 u92 92),Z172⟩,⟨Z1004,(R Z4768 u84 84),Z1004,Z1004⟩,⟨Z1962,Z5279,Z1962,Z1962⟩,⟨(R u113 Z2713 113),Z6054,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z348,Z3845,(R Z7305 u16 16),Z348⟩,⟨(R u30 Z1314 30),(R Z4918 u78 78),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2175,(R (R (R Z5421 u22 22) u23 23) u87 87),Z2175,Z2175⟩,⟨Z2873,(R (R Z6270 u16 16) u104 104),Z2873,Z2873⟩⟩,⟨⟨(R Z507 u78 78),(R Z4150 u78 78),Z7507,(R Z507 u78 78)⟩,⟨(R u93 Z1503 93),(R (R (R Z5059 u23 23) u78 78) u87 87),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 Z2326 109),(R (R Z5559 u23 23) u87 87),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3102 u92 92) u108 108),(R Z6510 u104 104),(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3488,Z6801,(R u1 Z40 1)⟩,⟨Z823,Z4480,Z823,Z823⟩,⟨(R u107 Z1819 107),(R (R (R Z5194 u23 23) u84 84) u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2576 49),Z5806,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3680,(R (R Z7052 u64 64) u128 128),(R u1 Z206 1)⟩,⟨Z1125,(R Z4801 u22 22),Z1125,Z1125⟩,⟨(R Z1995 u104 104),(R (R (R Z5328 u23 23) u84 84) u87 87),(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨Z2770,(R Z6108 u16 16),Z2770,Z2770⟩⟩,⟨⟨(R Z375 u16 16),Z3878,(R (R Z7343 u16 16) u92 92),(R Z375 u16 16)⟩,⟨(R (R Z1356 u92 92) u94 94),(R Z4946 u84 84),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u43 Z2219 43),(R Z5451 u22 22),(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R u62 Z2947 62),Z6322,(R u62 Z2947 62),(R u62 Z2947 62)⟩⟩,⟨⟨(R u107 Z547 107),Z4206,(R Z7647 u92 92),(R u107 Z547 107)⟩,⟨Z1579,(R (R Z5082 u78 78) u84 84),Z1579,Z1579⟩,⟨(R u109 Z2360 109),(R (R Z5580 u23 23) u87 87),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u62 (R u30 Z3176 30) 62),(R (R (R Z6568 u64 64) u92 92) u128 128),(R u62 (R u30 Z3176 30) 62),(R u62 (R u30 Z3176 30) 62)⟩⟩⟩,⟨⟨⟨Z87,Z3546,(R Z6870 u104 104),Z87⟩,⟨(R Z905 u22 22),Z4600,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1861,(R Z5217 u22 22),Z1861,Z1861⟩,⟨Z2626,(R Z5968 u16 16),Z2626,Z2626⟩⟩,⟨⟨(R Z271 u22 22),Z3737,(R (R Z7171 u64 64) u128 128),(R Z271 u22 22)⟩,⟨Z1220,Z4828,Z1220,Z1220⟩,⟨(R Z2047 u104 104),(R Z5355 u84 84),(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨(R Z2810 u23 23),(R Z6172 u16 16),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R Z403 u104 104),Z3997,(R (R (R Z7391 u16 16) u64 64) u128 128),(R Z403 u104 104)⟩,⟨Z1385,(R (R Z4970 u23 23) u87 87),Z1385,Z1385⟩,⟨(R u43 Z2243 43),(R (R Z5509 u23 23) u87 87),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z2993 u126 126),Z6382,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z593,(R Z4280 u84 84),(R (R Z7686 u64 64) u128 128),Z593⟩,⟨Z1625,(R (R (R Z5108 u23 23) u78 78) u87 87),Z1625,Z1625⟩,⟨(R (R Z2460 u16 16) u64 64),Z5616,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3317,(R Z6666 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3601,(R Z6920 u16 16),(R u65 Z128 65)⟩,⟨(R Z986 u84 84),(R (R Z4737 u23 23) u87 87),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u45 Z1905 45),Z5242,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2668,Z6014,Z2668,Z2668⟩⟩,⟨⟨Z300,Z3795,(R (R Z7251 u92 92) u104 104),Z300⟩,⟨(R Z1276 u29 29),Z4868,(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨Z2064,(R Z5384 u84 84),Z2064,Z2064⟩,⟨Z2843,Z6216,Z2843,Z2843⟩⟩,⟨⟨Z472,Z4084,Z7442,Z472⟩,⟨Z1419,Z5001,Z1419,Z1419⟩,⟨(R u45 Z2308 45),(R (R Z5528 u23 23) u87 87),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u107 Z3041 107),Z6452,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4369 u23 23) u87 87),(R Z7797 u104 104),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5131 u78 78),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2511 113),Z5675,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3372,(R (R Z6700 u64 64) u128 128),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3437,(R Z6767 u16 16),(R u65 Z27 65)⟩,⟨Z774,(R (R Z4412 u23 23) u87 87),(R (R Z7850 u64 64) u128 128),Z774⟩,⟨Z1776,(R Z5171 u78 78),Z1776,Z1776⟩,⟨(R u113 Z2549 113),Z5769,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z180,Z3652,(R (R (R Z7000 u64 64) u92 92) u128 128),Z180⟩,⟨Z1008,Z4776,Z1008,Z1008⟩,⟨Z1967,Z5291,Z1967,Z1967⟩,⟨(R u113 Z2720 113),(R Z6078 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z352 u87 87),Z3859,(R Z7315 u16 16),(R Z352 u87 87)⟩,⟨(R u30 Z1320 30),(R (R Z4923 u23 23) u87 87),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2198,(R (R (R Z5426 u22 22) u23 23) u87 87),Z2198,Z2198⟩,⟨(R Z2889 u104 104),(R Z6280 u16 16),(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨Z512,(R Z4158 u78 78),(R Z7529 u92 92),Z512⟩,⟨(R (R u93 Z1514 93) u94 94),(R Z5065 u78 78),(R (R u93 Z1514 93) u94 94),(R (R u93 Z1514 93) u94 94)⟩,⟨(R u45 Z2330 45),(R (R Z5563 u23 23) u87 87),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u62 (R u45 Z3108 45) 62),(R Z6542 u92 92),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3495,Z6821,(R u1 Z44 1)⟩,⟨(R Z827 u78 78),Z4512,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1833,(R Z5200 u84 84),Z1833,Z1833⟩,⟨(R u49 Z2587 49),Z5854,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3688,(R (R (R Z7067 u16 16) u64 64) u128 128),(R u65 Z227 65)⟩,⟨Z1133,(R Z4812 u22 22),Z1133,Z1133⟩,⟨Z2009,(R (R (R Z5333 u23 23) u84 84) u87 87),Z2009,Z2009⟩,⟨Z2779,Z6124,Z2779,Z2779⟩⟩,⟨⟨Z380,Z3883,(R (R Z7358 u16 16) u92 92),Z380⟩,⟨Z1361,(R Z4951 u84 84),Z1361,Z1361⟩,⟨(R u43 Z2224 43),(R Z5480 u22 22),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u62 Z2959 62),Z6330,(R u62 Z2959 62),(R u62 Z2959 62)⟩⟩,⟨⟨(R u107 Z556 107),Z4224,(R Z7661 u104 104),(R u107 Z556 107)⟩,⟨(R (R Z1594 u23 23) u29 29),(R (R Z5087 u78 78) u84 84),(R (R Z1594 u23 23) u29 29),(R (R Z1594 u23 23) u29 29)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5588,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3229,(R (R Z6628 u64 64) u128 128),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3553,(R (R Z6880 u64 64) u128 128),(R u1 Z92 1)⟩,⟨Z927,Z4632,Z927,Z927⟩,⟨Z1867,(R (R Z5222 u23 23) u87 87),Z1867,Z1867⟩,⟨Z2639,Z5976,Z2639,Z2639⟩⟩,⟨⟨Z277,Z3760,(R Z7185 u16 16),Z277⟩,⟨(R (R Z1224 u22 22) u23 23),Z4835,(R (R Z1224 u22 22) u23 23),(R (R Z1224 u22 22) u23 23)⟩,⟨Z2052,(R Z5360 u84 84),Z2052,Z2052⟩,⟨Z2819,Z6184,Z2819,Z2819⟩⟩,⟨⟨(R u1 Z414 1),Z4020,(R (R (R Z7397 u16 16) u64 64) u128 128),(R u1 Z414 1)⟩,⟨Z1404,(R (R Z4974 u23 23) u87 87),Z1404,Z1404⟩,⟨(R u43 Z2247 43),(R (R Z5514 u23 23) u87 87),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z2998 u126 126),Z6390,(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R Z4300 u84 84),(R (R Z7742 u92 92) u104 104),(R (R Z614 u92 92) u108 108)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R (R Z5112 u23 23) u78 78) u87 87),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R (R (R Z2486 u104 104) u108 108) u128 128),Z5646,(R (R (R Z2486 u104 104) u108 108) u128 128),(R (R (R Z2486 u104 104) u108 108) u128 128)⟩,⟨Z3322,Z6674,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z146,Z3608,(R Z6928 u16 16),Z146⟩,⟨Z992,(R Z4751 u78 78),Z992,Z992⟩,⟨(R u109 Z1925 109),Z5249,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2677 u84 84),Z6022,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z315,Z3811,Z7274,Z315⟩,⟨Z1284,(R Z4904 u78 78),Z1284,Z1284⟩,⟨Z2068,(R Z5393 u84 84),Z2068,Z2068⟩,⟨Z2850,Z6226,Z2850,Z2850⟩⟩,⟨⟨Z480,Z4104,(R Z7450 u92 92),Z480⟩,⟨Z1423,Z5015,Z1423,Z1423⟩,⟨(R u45 Z2312 45),(R (R Z5543 u23 23) u87 87),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3047,Z6466,Z3047,Z3047⟩⟩,⟨⟨(R u30 Z679 30),(R (R Z4373 u23 23) u87 87),(R (R Z7816 u64 64) u128 128),(R u30 Z679 30)⟩,⟨Z1742,(R Z5137 u78 78),Z1742,Z1742⟩,⟨(R u113 Z2515 113),Z5699,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3382,(R (R Z6710 u64 64) u128 128),Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3401,(R Z6721 u92 92),(R u1 Z12 1)⟩,⟨(R Z746 u16 16),(R (R Z4383 u23 23) u87 87),(R Z7833 u104 104),(R Z746 u16 16)⟩,⟨Z1754,(R Z5152 u78 78),Z1754,Z1754⟩,⟨(R u113 Z2521 113),Z5755,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z159,Z3616,Z6944,Z159⟩,⟨Z997,(R Z4756 u78 78),Z997,Z997⟩,⟨Z1946,Z5257,Z1946,Z1946⟩,⟨(R u49 Z2682 49),Z6032,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z330,Z3826,(R (R Z7291 u64 64) u128 128),Z330⟩,⟨(R u93 Z1293 93),(R Z4909 u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5402 u84 84),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z2861 u64 64),(R Z6240 u16 16),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z489,(R (R Z4132 u22 22) u78 78),(R Z7475 u104 104),Z489⟩,⟨Z1428,Z5023,Z1428,Z1428⟩,⟨(R u109 Z2317 109),(R (R Z5548 u23 23) u87 87),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3075 u64 64),Z6480,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3458,Z6781,(R u65 Z32 65)⟩,⟨Z810,Z4448,Z810,Z810⟩,⟨Z1781,(R Z5178 u78 78),Z1781,Z1781⟩,⟨(R u113 Z2554 113),Z5778,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3661,(R Z7022 u104 104),(R Z190 u84 84)⟩,⟨(R (R Z1065 u22 22) u23 23),(R Z4791 u84 84),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1987,Z5304,Z1987,Z1987⟩,⟨(R u62 Z2736 62),Z6092,(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨Z359,Z3864,(R Z7332 u16 16),Z359⟩,⟨(R u30 Z1326 30),Z4932,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R Z2203 u108 108),(R Z5439 u22 22),(R Z2203 u108 108),(R Z2203 u108 108)⟩,⟨Z2916,Z6294,Z2916,Z2916⟩⟩,⟨⟨(R u43 Z525 43),(R Z4176 u78 78),(R (R (R Z7556 u64 64) u104 104) u128 128),(R u43 Z525 43)⟩,⟨(R u30 Z1531 30),(R Z5070 u78 78),(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z5571 u23 23) u87 87),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨(R u109 Z3143 109),(R Z6552 u92 92),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3517,(R Z6843 u92 92),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4572,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1847,(R Z5205 u84 84),Z1847,Z1847⟩,⟨(R u113 Z2604 113),Z5882,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z244,Z3713,(R (R Z7117 u64 64) u128 128),Z244⟩,⟨(R Z1143 u94 94),(R (R Z4818 u23 23) u87 87),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2020,(R (R (R Z5339 u23 23) u84 84) u87 87),Z2020,Z2020⟩,⟨(R Z2786 u126 126),Z6152,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z387,(R (R Z3918 u23 23) u87 87),(R (R Z7377 u16 16) u104 104),Z387⟩,⟨Z1372,(R Z4960 u22 22),Z1372,Z1372⟩,⟨(R u107 Z2235 107),(R Z5494 u22 22),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2975,(R (R Z6348 u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨Z579,(R (R (R Z4258 u23 23) u84 84) u87 87),(R Z7675 u104 104),Z579⟩,⟨Z1605,(R (R Z5099 u22 22) u78 78),Z1605,Z1605⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5597,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3252,Z6648,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3561,(R Z6891 u92 92),(R u65 Z115 65)⟩,⟨(R Z958 u23 23),Z4692,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R Z1887 u108 108),(R (R Z5228 u23 23) u87 87),(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨Z2650,(R Z5992 u92 92),Z2650,Z2650⟩⟩,⟨⟨Z292,Z3765,Z7200,Z292⟩,⟨Z1243,Z4846,Z1243,Z1243⟩,⟨Z2057,(R Z5376 u84 84),Z2057,Z2057⟩,⟨(R Z2835 u87 87),(R Z6196 u92 92),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z455,Z4056,Z7408,Z455⟩,⟨(R Z1411 u92 92),Z4981,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2252 43),(R (R Z5520 u23 23) u87 87),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u43 Z3016 43),Z6424,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u45 Z622 45),(R (R (R Z4316 u22 22) u23 23) u87 87),(R (R Z7755 u92 92) u104 104),(R u45 Z622 45)⟩,⟨(R (R Z1675 u94 94) u128 128),(R Z5120 u78 78),(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R u49 Z2499 49),Z5665,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3327,(R (R Z6686 u64 64) u128 128),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3417,Z6736,(R u65 Z20 65)⟩,⟨Z750,(R (R Z4392 u23 23) u87 87),(R (R (R Z7839 u64 64) u104 104) u128 128),Z750⟩,⟨Z1769,(R Z5158 u78 78),Z1769,Z1769⟩,⟨(R u49 Z2525 49),Z5761,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z163,Z3635,Z6974,Z163⟩,⟨Z1001,(R Z4763 u78 78),Z1001,Z1001⟩,⟨Z1956,Z5271,Z1956,Z1956⟩,⟨(R u49 Z2694 49),(R Z6040 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z341,Z3833,(R Z7296 u16 16),Z341⟩,⟨(R u30 Z1308 30),(R Z4914 u78 78),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5412 u84 84),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2866 u64 64),(R (R Z6254 u16 16) u92 92),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z501,(R (R (R Z4136 u23 23) u78 78) u87 87),(R (R Z7500 u64 64) u128 128),Z501⟩,⟨Z1432,Z5050,Z1432,Z1432⟩,⟨(R u109 Z2323 109),(R (R Z5555 u23 23) u87 87),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3080,(R (R Z6492 u64 64) u128 128),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3464,(R (R Z6792 u64 64) u128 128),(R u1 Z37 1)⟩,⟨Z820,Z4468,Z820,Z820⟩,⟨Z1807,(R Z5186 u78 78),Z1807,Z1807⟩,⟨(R u113 Z2558 113),Z5783,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3674,(R (R Z7030 u64 64) u128 128),(R u1 Z195 1)⟩,⟨(R Z1091 u87 87),(R Z4795 u84 84),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R Z1992 u104 104),(R (R (R (R Z5313 u22 22) u23 23) u84 84) u87 87),(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨(R u62 Z2751 62),(R (R Z6100 u64 64) u128 128),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z366,Z3874,(R Z7339 u16 16),Z366⟩,⟨Z1353,(R (R (R Z4938 u23 23) u84 84) u87 87),Z1353,Z1353⟩,⟨(R u43 Z2213 43),(R Z5446 u22 22),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u113 Z2934 113),(R Z6312 u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u43 Z532 43),(R Z4196 u22 22),(R Z7618 u104 104),(R u43 Z532 43)⟩,⟨(R u30 (R (R Z1540 u22 22) u29 29) 30),(R (R Z5078 u78 78) u84 84),(R u30 (R (R Z1540 u22 22) u29 29) 30),(R u30 (R (R Z1540 u22 22) u29 29) 30)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z5576 u23 23) u87 87),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6562 u92 92),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3524,(R (R Z6862 u64 64) u128 128),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4588,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1856,(R Z5210 u22 22),Z1856,Z1856⟩,⟨(R u113 Z2614 113),Z5962,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z262,Z3719,(R Z7159 u104 104),Z262⟩,⟨Z1201,(R (R Z4823 u23 23) u87 87),Z1201,Z1201⟩,⟨(R Z2043 u104 104),(R Z5348 u84 84),(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨Z2795,(R (R Z6166 u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨Z396,(R Z3980 u78 78),(R (R Z7384 u16 16) u104 104),Z396⟩,⟨Z1382,(R (R Z4966 u23 23) u87 87),Z1382,Z1382⟩,⟨(R u107 Z2239 107),(R Z5502 u22 22),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2987,Z6374,Z2987,Z2987⟩⟩,⟨⟨(R Z590 u16 16),(R Z4268 u84 84),(R (R Z7681 u64 64) u128 128),(R Z590 u16 16)⟩,⟨(R u93 Z1614 93),(R (R (R Z5105 u23 23) u78 78) u87 87),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R Z2457 u16 16),Z5612,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3261 u128 128),(R Z6660 u104 104),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3583,Z6910,(R u65 Z125 65)⟩,⟨(R (R Z983 u84 84) u87 87),(R Z4733 u78 78),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨(R u45 Z1892 45),(R (R Z5232 u23 23) u87 87),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2662,(R Z6006 u104 104),Z2662,Z2662⟩⟩,⟨⟨(R Z297 u78 78),Z3773,Z7246,(R Z297 u78 78)⟩,⟨(R (R Z1252 u84 84) u87 87),Z4861,(R (R Z1252 u84 84) u87 87),(R (R Z1252 u84 84) u87 87)⟩,⟨Z2061,(R Z5381 u84 84),Z2061,Z2061⟩,⟨(R Z2839 u87 87),Z6208,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z466,(R Z4063 u22 22),Z7429,Z466⟩,⟨Z1416,Z4996,Z1416,Z1416⟩,⟨(R u45 Z2303 45),(R (R Z5525 u23 23) u87 87),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u107 Z3033 107),(R (R Z6446 u64 64) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4352 u22 22),(R (R (R Z7762 u64 64) u92 92) u128 128),(R u45 Z633 45)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5126 u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2508 113),Z5669,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3352,Z6694,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3433,(R (R Z6763 u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z767,(R (R Z4400 u23 23) u87 87),(R (R Z7845 u64 64) u128 128),Z767⟩,⟨Z1773,(R Z5165 u78 78),Z1773,Z1773⟩,⟨(R u49 Z2530 49),Z5765,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z174,Z3644,(R (R Z6995 u92 92) u104 104),Z174⟩,⟨Z1005,(R Z4769 u22 22),Z1005,Z1005⟩,⟨Z1964,Z5281,Z1964,Z1964⟩,⟨(R u113 Z2714 113),(R Z6062 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z349 u87 87),Z3847,(R (R (R Z7306 u16 16) u64 64) u128 128),(R Z349 u87 87)⟩,⟨Z1317,(R Z4920 u78 78),Z1317,Z1317⟩,⟨Z2176,(R (R (R Z5422 u22 22) u23 23) u87 87),Z2176,Z2176⟩,⟨Z2879,(R (R Z6272 u16 16) u104 104),Z2879,Z2879⟩⟩,⟨⟨(R Z508 u78 78),(R Z4152 u78 78),(R (R Z7511 u64 64) u128 128),(R Z508 u78 78)⟩,⟨(R u93 Z1506 93),(R Z5060 u78 78),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u109 Z2327 109),(R (R Z5560 u23 23) u87 87),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R (R (R Z3103 u92 92) u108 108) u128 128),Z6518,(R (R (R Z3103 u92 92) u108 108) u128 128),(R (R (R Z3103 u92 92) u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3489,Z6803,(R u1 Z41 1)⟩,⟨(R Z824 u78 78),Z4484,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u107 Z1827 107),(R Z5195 u84 84),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2578 49),Z5807,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3682,(R Z7056 u16 16),(R u65 Z221 65)⟩,⟨Z1127,(R Z4804 u22 22),Z1127,Z1127⟩,⟨Z1996,(R (R (R Z5330 u23 23) u84 84) u87 87),Z1996,Z1996⟩,⟨Z2772,Z6110,Z2772,Z2772⟩⟩,⟨⟨(R Z377 u16 16),Z3880,(R Z7351 u16 16),(R Z377 u16 16)⟩,⟨(R Z1358 u94 94),(R Z4947 u84 84),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u43 Z2221 43),(R Z5453 u22 22),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u62 Z2952 62),Z6324,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u107 Z548 107),Z4208,(R Z7648 u92 92),(R u107 Z548 107)⟩,⟨Z1582,(R (R Z5083 u78 78) u84 84),Z1582,Z1582⟩,⟨(R (R Z2381 u78 78) u126 126),(R (R Z5581 u23 23) u87 87),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,⟨(R u62 (R u30 Z3177 30) 62),Z6616,(R u62 (R u30 Z3177 30) 62),(R u62 (R u30 Z3177 30) 62)⟩⟩⟩,⟨⟨⟨Z88,Z3547,(R Z6871 u104 104),Z88⟩,⟨(R Z906 u22 22),Z4620,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1862,(R Z5218 u22 22),Z1862,Z1862⟩,⟨Z2628,Z5970,Z2628,Z2628⟩⟩,⟨⟨(R Z272 u22 22),Z3756,(R Z7176 u16 16),(R Z272 u22 22)⟩,⟨Z1221,Z4829,Z1221,Z1221⟩,⟨Z2048,(R Z5356 u84 84),Z2048,Z2048⟩,⟨Z2815,Z6174,Z2815,Z2815⟩⟩,⟨⟨(R Z404 u104 104),Z4004,(R Z7392 u16 16),(R Z404 u104 104)⟩,⟨Z1397,(R (R Z4971 u23 23) u87 87),Z1397,Z1397⟩,⟨(R u43 Z2244 43),(R (R Z5511 u23 23) u87 87),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z2994 u126 126),Z6384,(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨Z596,(R Z4284 u84 84),(R (R (R Z7696 u64 64) u92 92) u128 128),Z596⟩,⟨(R u30 Z1626 30),(R (R (R Z5109 u23 23) u78 78) u87 87),(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R (R (R Z2482 u104 104) u108 108) u128 128),Z5621,(R (R (R Z2482 u104 104) u108 108) u128 128),(R (R (R Z2482 u104 104) u108 108) u128 128)⟩,⟨Z3318,(R (R (R Z6669 u64 64) u104 104) u128 128),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3602,(R (R Z6922 u16 16) u92 92),(R u65 Z130 65)⟩,⟨(R Z988 u87 87),Z4739,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1913,Z5244,Z1913,Z1913⟩,⟨Z2671,Z6016,Z2671,Z2671⟩⟩,⟨⟨Z302,Z3799,(R Z7255 u92 92),Z302⟩,⟨(R Z1279 u29 29),Z4870,(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2065,(R Z5385 u84 84),Z2065,Z2065⟩,⟨Z2844,Z6218,Z2844,Z2844⟩⟩,⟨⟨Z475,Z4088,(R (R Z7443 u64 64) u128 128),Z475⟩,⟨Z1420,Z5012,Z1420,Z1420⟩,⟨(R u45 Z2309 45),(R (R Z5529 u23 23) u87 87),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u107 Z3042 107),(R Z6454 u92 92),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4370 u23 23) u87 87),(R (R Z7802 u64 64) u128 128),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5132 u78 78),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2512 113),Z5677,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3373,(R (R Z6705 u64 64) u128 128),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3439,(R (R Z6769 u16 16) u92 92),(R u65 Z28 65)⟩,⟨Z775,(R (R Z4420 u23 23) u87 87),(R (R Z7851 u64 64) u128 128),Z775⟩,⟨Z1777,(R Z5172 u78 78),Z1777,Z1777⟩,⟨(R u113 Z2550 113),Z5773,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z182,Z3653,(R Z7010 u104 104),Z182⟩,⟨Z1009,(R (R (R Z4785 u23 23) u84 84) u87 87),Z1009,Z1009⟩,⟨Z1969,Z5299,Z1969,Z1969⟩,⟨(R u113 Z2725 113),Z6082,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z353,Z3860,(R (R (R Z7319 u16 16) u64 64) u128 128),Z353⟩,⟨Z1321,Z4924,Z1321,Z1321⟩,⟨Z2199,(R (R (R Z5428 u22 22) u23 23) u87 87),Z2199,Z2199⟩,⟨(R (R Z2890 u104 104) u128 128),(R Z6284 u16 16),(R (R Z2890 u104 104) u128 128),(R (R Z2890 u104 104) u128 128)⟩⟩,⟨⟨(R u43 Z516 43),(R Z4160 u78 78),(R (R (R Z7530 u64 64) u92 92) u128 128),(R u43 Z516 43)⟩,⟨(R (R u93 Z1515 93) u94 94),(R Z5066 u78 78),(R (R u93 Z1515 93) u94 94),(R (R u93 Z1515 93) u94 94)⟩,⟨(R u45 Z2331 45),(R (R Z5565 u23 23) u87 87),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u62 (R u45 Z3111 45) 62),(R (R Z6545 u92 92) u104 104),(R u62 (R u45 Z3111 45) 62),(R u62 (R u45 Z3111 45) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3498,(R Z6823 u104 104),(R u1 Z45 1)⟩,⟨(R Z829 u78 78),Z4556,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1837,(R Z5201 u84 84),Z1837,Z1837⟩,⟨(R u49 Z2588 49),Z5857,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3707,(R (R Z7081 u64 64) u128 128),(R u65 Z231 65)⟩,⟨Z1134,(R (R Z4813 u23 23) u87 87),Z1134,Z1134⟩,⟨Z2012,(R (R (R Z5334 u23 23) u84 84) u87 87),Z2012,Z2012⟩,⟨(R Z2781 u126 126),(R Z6130 u92 92),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z381,Z3884,(R (R Z7359 u16 16) u92 92),Z381⟩,⟨Z1362,(R (R (R Z4952 u22 22) u23 23) u87 87),Z1362,Z1362⟩,⟨(R u43 Z2225 43),(R Z5482 u22 22),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2962,Z6332,Z2962,Z2962⟩⟩,⟨⟨(R u107 Z557 107),Z4232,(R (R Z7666 u64 64) u128 128),(R u107 Z557 107)⟩,⟨(R u93 Z1599 93),(R (R (R (R Z5088 u22 22) u23 23) u78 78) u87 87),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5592,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3232 u64 64),(R Z6630 u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3555,(R (R Z6882 u64 64) u128 128),(R u1 Z100 1)⟩,⟨(R Z931 u84 84),Z4636,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1873,(R (R Z5223 u23 23) u87 87),Z1873,Z1873⟩,⟨Z2645,Z5980,Z2645,Z2645⟩⟩,⟨⟨Z283,Z3761,(R Z7186 u16 16),Z283⟩,⟨(R (R Z1225 u22 22) u23 23),Z4837,(R (R Z1225 u22 22) u23 23),(R (R Z1225 u22 22) u23 23)⟩,⟨Z2053,(R Z5362 u84 84),Z2053,Z2053⟩,⟨Z2821,Z6186,Z2821,Z2821⟩⟩,⟨⟨(R u1 Z420 1),Z4032,Z7399,(R u1 Z420 1)⟩,⟨(R Z1407 u92 92),(R (R Z4975 u23 23) u87 87),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2248 43),(R (R Z5515 u23 23) u87 87),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2999,Z6394,Z2999,Z2999⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),(R Z4312 u84 84),(R (R (R Z7747 u64 64) u92 92) u128 128),(R (R Z615 u92 92) u108 108)⟩,⟨Z1659,(R (R (R Z5114 u23 23) u78 78) u87 87),Z1659,Z1659⟩,⟨(R u49 Z2490 49),Z5647,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3323,Z6676,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z152,Z3609,(R Z6929 u16 16),Z152⟩,⟨Z993,(R (R Z4752 u78 78) u84 84),Z993,Z993⟩,⟨(R u109 Z1930 109),Z5250,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2678 u84 84),Z6024,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨Z318,Z3813,Z7276,Z318⟩,⟨(R u93 Z1286 93),(R (R Z4905 u78 78) u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2069,(R Z5394 u84 84),Z2069,Z2069⟩,⟨Z2852,(R (R Z6230 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨Z482,Z4108,(R Z7451 u92 92),Z482⟩,⟨Z1424,Z5016,Z1424,Z1424⟩,⟨(R u109 Z2313 109),(R (R Z5544 u23 23) u87 87),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3052,Z6468,Z3052,Z3052⟩⟩,⟨⟨(R u30 Z688 30),(R (R Z4375 u23 23) u87 87),(R Z7819 u104 104),(R u30 Z688 30)⟩,⟨Z1743,(R Z5148 u78 78),Z1743,Z1743⟩,⟨(R u113 Z2516 113),Z5701,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3392,(R (R Z6712 u64 64) u128 128),Z3392,Z3392⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36844 ok36844)
